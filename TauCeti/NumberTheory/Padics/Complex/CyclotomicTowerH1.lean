/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Tower
public import TauCeti.NumberTheory.Padics.Complex.GaloisAction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree

import TauCeti.FieldTheory.Galois.OpenSubgroup
import TauCeti.FieldTheory.KrullTopology
import TauCeti.GroupTheory.GroupAction.FixedPoints
import TauCeti.NumberTheory.Cyclotomic.PadicTower.TraceOne
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.H1.TraceCriterion
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Tate's vanishing of `H¹(Gal(Ω / ℚ_p(μ_{p^∞})), ℂ_p)` for `Ω = PadicAlgCl p`

Let `K_∞ = ℚ_p(μ_{p^∞})` be the full cyclotomic tower inside the algebraic closure
`Ω = PadicAlgCl p`, and `H = Gal(Ω / K_∞)`, the kernel of the cyclotomic character, with its
Krull topology. Every continuous `1`-cocycle `f : H → ℂ_p` is a coboundary, `f(g) = g(b) - b`,
and the primitive can be chosen with `‖b‖ ≤ c · sup_g ‖f(g)‖` for any prescribed `c > 1`. In
the additive normalization `v(p) = 1` this reads `v(b) ≥ v_∞(f) - δ` for any `δ > 0`.
Consequently the first continuous cohomology `H¹(H, ℂ_p)` vanishes.

The input is the existence, in every finite Galois extension of `K_∞` inside `Ω`, of
trace-one elements of norm arbitrarily close to `1`
(`TauCeti.exists_trace_eq_one_norm_lt_of_cyclotomicTower`). The fixed field of an open normal
subgroup `U` of `H` is such an extension, with Galois group `H ⧸ U`, so these elements are
trace-one weights of uniformly bounded norm for every finite quotient of `H`. The trace criterion
`TauCeti.ContCohomology.exists_d0_eq_and_norm_le_of_bounded_trace_one`, applied to the dense
isometric embedding `Ω → ℂ_p`, then produces the primitives.

## Main results

* `TauCeti.PadicComplex.exists_d0_eq_and_norm_le_of_cyclotomicTower`: every continuous
  `1`-cocycle of `H` with values in `ℂ_p` has a primitive of norm at most `c` times the norm of
  the cocycle, for every `c > 1`.
* `TauCeti.PadicComplex.subsingleton_H1_cyclotomicTower`: `H¹(H, ℂ_p) = 0`.

## References

* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory* (2009), §14.3,
  Lemma 14.3.1 and Propositions 14.3.2–14.3.3.
* J. Tate, *p-divisible groups*, Proceedings of a Conference on Local Fields (Driebergen, 1966),
  Springer, 1967, §3.2.
-/

public section

open IntermediateField TauCeti.ContCohomology

namespace TauCeti.PadicComplex

variable {p : ℕ} [Fact p.Prime]

local notation "Ω" => PadicAlgCl p
local notation "K∞" => cyclotomicTower p ℚ_[p] (PadicAlgCl p)
local notation "𝓗" => PadicAlgCl p ≃ₐ[cyclotomicTower p ℚ_[p] (PadicAlgCl p)] PadicAlgCl p

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- Every finite quotient `H ⧸ U` has trace-one weights in the `U`-invariants of `Ω` all of
whose conjugates have norm at most `c`, for any `c > 1`. -/
private theorem exists_fixedPoints_sum_smul_eq_one (U : OpenNormalSubgroup 𝓗) {c : ℝ}
    (hc : 1 < c) : ∃ α : FixedPoints.addSubgroup U.toSubgroup Ω,
      (∑ q : 𝓗 ⧸ U.toSubgroup, ((q • α : FixedPoints.addSubgroup U.toSubgroup Ω) : Ω)) = 1 ∧
        ∀ q : 𝓗 ⧸ U.toSubgroup, ‖((q • α : FixedPoints.addSubgroup U.toSubgroup Ω) : Ω)‖ ≤ c := by
  classical
  set F := fixedField U.toSubgroup
  have : FiniteDimensional K∞ F := finiteDimensional_fixedField_of_isOpen U.isOpen'
  obtain ⟨y, htr, hy⟩ := exists_trace_eq_one_norm_lt_of_cyclotomicTower p F hc
  have hfix (g : U.toSubgroup) : g • (y : Ω) = y :=
    (mem_fixedField_iff _ _).1 y.property g g.property
  let α : FixedPoints.addSubgroup U.toSubgroup Ω := ⟨y, hfix⟩
  have hsmul (q : 𝓗 ⧸ U.toSubgroup) : ((q • α : FixedPoints.addSubgroup U.toSubgroup Ω) : Ω) =
      ((InfiniteGalois.quotientOpenNormalSubgroupEquiv U q y : F) : Ω) := by
    induction q using QuotientGroup.induction_on with
    | H σ =>
      rw [coe_quotient_smul_fixedPoints_addSubgroup,
        InfiniteGalois.coe_quotientOpenNormalSubgroupEquiv_apply]
      rfl
  refine ⟨α, ?_, fun q ↦ ?_⟩
  · have hU : F.fixingSubgroup = U.toSubgroup :=
      fixingSubgroup_fixedField_of_isOpen U.toOpenSubgroup.isOpen
    have : IsGalois K∞ F := (InfiniteGalois.normal_iff_isGalois F).1 (hU ▸ U.isNormal')
    simp_rw [hsmul]
    rw [Fintype.sum_equiv (InfiniteGalois.quotientOpenNormalSubgroupEquiv U).toEquiv
      (fun q ↦ ((InfiniteGalois.quotientOpenNormalSubgroupEquiv U q y : F) : Ω))
      (fun τ : Gal(F/K∞) ↦ ((τ y : F) : Ω)) fun _ ↦ rfl]
    have h := trace_eq_sum_automorphisms (K := K∞) (L := F) y
    rw [htr, map_one] at h
    exact_mod_cast (congrArg ((↑) : F → Ω) h).symm
  · induction q using QuotientGroup.induction_on with
    | H σ =>
      rw [hsmul, InfiniteGalois.coe_quotientOpenNormalSubgroupEquiv_apply,
        ← AlgEquiv.restrictScalars_apply ℚ_[p], AlgEquiv.norm_apply]
      exact hy.le

/-- The inclusion of `Ω = PadicAlgCl p` into its completion `ℂ_p`, as a map of `H`-modules. -/
private noncomputable def coeHom : Ω →+[𝓗] ℂ_[p] where
  toFun x := x
  map_smul' σ x := (UniformSpace.Completion.algEquiv_smul_coe σ x).symm
  map_zero' := UniformSpace.Completion.coe_zero
  map_add' := UniformSpace.Completion.coe_add

/-- **Tate's bounded primitives.** Let `H = Gal(Ω / ℚ_p(μ_{p^∞}))` with
`Ω = PadicAlgCl p`. Every continuous `1`-cocycle `f : H → ℂ_p` bounded by `R` is a coboundary
`f = d b`, `f(g) = g(b) - b`, with `‖b‖ ≤ c R`, for any prescribed `c > 1`. -/
theorem exists_d0_eq_and_norm_le_of_cyclotomicTower {f : 𝓗 → ℂ_[p]} (hf : f ∈ Z1 𝓗 ℂ_[p])
    {R : ℝ} (hR : ∀ g, ‖f g‖ ≤ R) {c : ℝ} (hc : 1 < c) :
    ∃ b : ℂ_[p], d0 𝓗 ℂ_[p] b = f ∧ ‖b‖ ≤ c * R :=
  exists_d0_eq_and_norm_le_of_bounded_trace_one
    (fun U ↦ exists_fixedPoints_sum_smul_eq_one U hc) coeHom
    UniformSpace.Completion.denseRange_coe (fun x ↦ UniformSpace.Completion.norm_coe x) hf hR

/-- **Tate's theorem.** The first continuous cohomology of
`H = Gal(Ω / ℚ_p(μ_{p^∞}))`, `Ω = PadicAlgCl p`, with coefficients in `ℂ_p` vanishes. -/
theorem subsingleton_H1_cyclotomicTower : Subsingleton (H1 𝓗 ℂ_[p]) :=
  subsingleton_H1_of_bounded_trace_one
    (fun U ↦ exists_fixedPoints_sum_smul_eq_one U one_lt_two) coeHom
    UniformSpace.Completion.denseRange_coe fun x ↦ UniformSpace.Completion.norm_coe x

end TauCeti.PadicComplex
