/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Frobenius
public import TauCeti.Analysis.Complex.AppellHumbert.HermitianAction
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Algebra.Module.ZLattice.ComapIndex
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.FiniteDimensional

/-!
# Averaged pull-backs of theta functions along a multiplication

Let `(F, B, β)` be a Hermitian action of a commutative ring `R` with involution `star` on
`V ⧸ L` (`TauCeti.IsHermitianAction`), with Appell–Humbert datum `(B, χ)`, normalised translations
`N_x` and theta functions `Θ = Θ (B, χ)`. For `c ∈ R`, the **averaged pull-back** of a function
`t` along `c` is

`P_c t = ∑_{z ∈ (star c)⁻¹ L ⧸ L} N_{F (star c) z} (t ∘ F (c) ∘ F (star c)⁻¹)`,

a `finsum` over representatives of the classes of the kernel `(star c)⁻¹ L ⧸ L` of `F (star c)` on
the torus, with `F (star c)⁻¹` the inverse `ContinuousLinearMap.inverse` (the junk value `0` when
`F (star c)` is not invertible). This file proves:

* when `F (star c)` is invertible, `P_c` maps theta functions to theta functions
  (`TauCeti.IsHermitianAction.finsum_normalizedTranslate_comp_mem_thetaSpace`): the pull-back
  `t ∘ F (c) ∘ F (star c)⁻¹` is fixed by the `N_{F (star c) l}`, `l ∈ L`
  (`TauCeti.IsHermitianAction.normalizedTranslate_comp`), and the sum over the kernel makes it fixed
  by all of `L`;
* if `F (c)` and `F (star c)` act as the identity on `L^⊥ ⧸ L`, where `L^⊥` is the dual of `L` for
  the Riemann form, then `P_c` commutes with the twisted translations by `L^⊥`, so by Schur's lemma
  it acts on `Θ` as a scalar `μ`
  (`TauCeti.IsHermitianAction.exists_finsum_normalizedTranslate_comp_eq_smul`), when `V` is
  finite-dimensional and `L` is a full lattice;
* if `c` and `star c` are coprime, `F (c)` is invertible and `F (star c)` acts as the identity on
  `L^⊥ ⧸ L`, then for a theta function `t` and `z ∈ (star c)⁻¹ L` not in `L`, the sum of the
  translates `N_{F (c) k} N_{F (c) z} t` over `k ∈ c⁻¹ L ⧸ L` vanishes
  (`TauCeti.IsHermitianAction.finsum_normalizedTranslate_normalizedTranslate_eq_zero`);
* consequently, if `c` and `star c` are coprime, `F (star c)` acts as the identity on `L^⊥ ⧸ L`,
  `P_c` acts on `Θ` as `μ` and `P_{star c}` as `ν`, then `ν μ = |det F (c)|²`, the order of
  `c⁻¹ L ⧸ L`
  (`TauCeti.IsHermitianAction.mul_eq_normSq_det_of_finsum_normalizedTranslate_comp_eq_smul`).

These are the first steps of the theta identity of a Hermitian action, which says that the scalar
`μ` is the determinant of `F (star c)` up to an eighth root of unity when `c ≠ star c`; that last
step evaluates `μ` on a Poincaré kernel, and is not formalized here. The theta identity is the input
of the criterion for the multiplicative norm of a torus with a Hermitian action at a non-archimedean
valuation of `ℂ`.

## Main declarations

* `TauCeti.IsHermitianAction.normalizedTranslate_comp`
* `TauCeti.IsHermitianAction.finsum_normalizedTranslate_comp_mem_thetaSpace`
* `TauCeti.IsHermitianAction.exists_finsum_normalizedTranslate_comp_eq_smul`
* `TauCeti.IsHermitianAction.finsum_normalizedTranslate_normalizedTranslate_eq_zero`
* `TauCeti.IsHermitianAction.mul_eq_normSq_det_of_finsum_normalizedTranslate_comp_eq_smul`

## Provenance

Adapted from `New.ThetaTori.IsHermitianAction.normShift_comp_inverse_eq`, the private lemmas
`averagedPullback_mem_thetaSpace`, `averagedPullback_normShift_of_mem_dualLattice` and
`exists_averagedPullback_eq_smul`, and from `New.ThetaTori.IsHermitianAction.sum_normShift_eq_zero`
and the composition step of `New.ThetaTori.IsHermitianAction.exists_theta_identity` (file
`src/Lib/Shimura/GoodReduction/MultiplicativeNorm.lean`) in grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).
There the composition of the two averaged pull-backs is evaluated pointwise inside the proof of the
theta identity; here it is the separate statement `ν μ = |det F (c)|²`, and the sums are `finsum`s
over representatives, in the conventions of `TauCeti.AppellHumbertData`.

## References

* C. Birkenhake, H. Lange, *Complex Abelian Varieties*, 2nd ed., Grundlehren 302, Springer, 2004,
  Chapter 6 (the Heisenberg group and the action of isogenies on theta functions).
* D. Mumford, *On the equations defining abelian varieties. I*, Invent. Math. 1 (1966), 287–354,
  §1 (the theta group).
-/

public section

open Complex
open scoped Real

namespace TauCeti

namespace IsHermitianAction

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {L : Submodule ℤ V}
  {R : Type*} [CommRing R] [StarRing R] {F : R →+* (V →L[ℂ] V)} {B : V →L[ℝ] V →L[ℂ] ℂ} {β : R}
  (h : IsHermitianAction L F B β)

omit [StarRing R] in
/-- Multiplications by elements of the commutative ring `R` commute. -/
private theorem map_apply_comm (a b : R) (x : V) : F a (F b x) = F b (F a x) := by
  rw [← mul_apply_eq_comp, ← map_mul, mul_comm, map_mul, mul_apply_eq_comp]

include h

/-- A theta function of the datum of a Hermitian action is fixed by the normalised translations by
the points of `L`. -/
private theorem normalizedTranslate_eq_self {t : V → ℂ} (ht : t ∈ h.appellHumbertData.thetaSpace)
    {l : V} (hl : l ∈ L) : h.appellHumbertData.normalizedTranslate (F β) l t = t :=
  (h.mem_thetaSpace_appellHumbertData_iff.mp ht).2 ⟨l, hl⟩

/-- Let `F (a)` be invertible and `f` fixed by the normalised translations `N_{F (a) l}`, `l ∈ L`.
Then the sum `∑_{z ∈ a⁻¹ L ⧸ L} N_{F (a) z} f` over representatives is fixed by the normalised
translations by the points of `L`: each `l ∈ L` is `F (a) y` with `y = F (a)⁻¹ l ∈ a⁻¹ L`. -/
private theorem normalizedTranslate_finsum_eq_self {a : R} (ha : (F a).IsInvertible) {f : V → ℂ}
    (hf : ∀ l ∈ L, h.appellHumbertData.normalizedTranslate (F β) (F a l) f = f) {l : V}
    (hl : l ∈ L) :
    h.appellHumbertData.normalizedTranslate (F β) l
        (∑ᶠ z : ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V) ⧸
            L.submoduleOf (ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V)),
          h.appellHumbertData.normalizedTranslate (F β) (F a z.out) f) =
      ∑ᶠ z : ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V) ⧸
          L.submoduleOf (ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V)),
        h.appellHumbertData.normalizedTranslate (F β) (F a z.out) f := by
  have key := h.normalizedTranslate_finsum_eq_smul hf 1 Quotient.out Submodule.Quotient.mk_out
    ⟨(F a).inverse l, (ZLattice.mem_comap ℂ L _).mpr (by
      rwa [ContinuousLinearMap.coe_coe, ha.self_apply_inverse])⟩
  simp only [one_apply, one_smul] at key
  rwa [ha.self_apply_inverse] at key

/-- **Pull-back along a multiplication intertwines the normalised translations.** Let `F (star c)`
be invertible. Translating the pull-back `f ∘ F (c) ∘ F (star c)⁻¹` by `F (star c) w` gives the
pull-back of the translate of `f` by `F (c) w`:
`N_{F (star c) w} (f ∘ F (c) ∘ F (star c)⁻¹) = (N_{F (c) w} f) ∘ F (c) ∘ F (star c)⁻¹`. -/
theorem normalizedTranslate_comp {c : R} (hc : (F (star c)).IsInvertible) (w : V) (f : V → ℂ) :
    h.appellHumbertData.normalizedTranslate (F β) (F (star c) w)
        (f ∘ F c ∘ (F (star c)).inverse) =
      h.appellHumbertData.normalizedTranslate (F β) (F c w) f ∘ F c ∘
        (F (star c)).inverse := by
  funext z
  set G := (F (star c)).inverse
  -- Write both sides at `z = F (star c) x`: then `G z = x`, and adjointness moves every
  -- multiplication onto the second variable of `B`, where `F (c)` and `F (star c)` commute.
  obtain ⟨x, rfl⟩ : ∃ x, F (star c) x = z := ⟨G z, hc.self_apply_inverse z⟩
  have hG (u : V) : G (F (star c) u) = u := hc.inverse_apply_self u
  have h_form (u v : V) : B (F (star c) u) (F (star c) v) = B (F c u) (F c v) := by
    rw [h.apply_map, h.apply_map, star_star, map_apply_comm]
  have h_riem : h.appellHumbertData.riemannForm (F (star c) w) (F β (F (star c) w)) =
      h.appellHumbertData.riemannForm (F c w) (F β (F c w)) := by
    rw [h.riemannForm_apply_map, h.riemannForm_apply_map, star_star, map_apply_comm (star c) β,
      map_apply_comm c, map_apply_comm (star c) c]
  simp only [AppellHumbertData.normalizedTranslate_apply, Pi.smul_apply,
    AppellHumbertData.twistedTranslate_apply, Function.comp_apply, h.form_appellHumbertData,
    ← map_add, hG, h_form, h_riem]

/-- The pull-back `t ∘ F (c) ∘ F (star c)⁻¹` of a theta function is fixed by the normalised
translations by the points `F (star c) l`, `l ∈ L`. -/
private theorem normalizedTranslate_comp_eq_self {c : R} (hc : (F (star c)).IsInvertible)
    {t : V → ℂ} (ht : t ∈ h.appellHumbertData.thetaSpace) {l : V} (hl : l ∈ L) :
    h.appellHumbertData.normalizedTranslate (F β) (F (star c) l)
        (t ∘ F c ∘ (F (star c)).inverse) =
      t ∘ F c ∘ (F (star c)).inverse := by
  rw [h.normalizedTranslate_comp hc, h.normalizedTranslate_eq_self ht (h.map_mem c hl)]

/-- **The averaged pull-back of a theta function is a theta function.** Let `F (star c)` be
invertible. For a theta function `t` of the datum of a Hermitian action, the sum
`∑_{z ∈ (star c)⁻¹ L ⧸ L} N_{F (star c) z} (t ∘ F (c) ∘ F (star c)⁻¹)` over representatives is again
a theta function. -/
theorem finsum_normalizedTranslate_comp_mem_thetaSpace {c : R} (hc : (F (star c)).IsInvertible)
    {t : V → ℂ} (ht : t ∈ h.appellHumbertData.thetaSpace) :
    ∑ᶠ z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)),
      h.appellHumbertData.normalizedTranslate (F β) (F (star c) z.out)
        (t ∘ F c ∘ (F (star c)).inverse) ∈ h.appellHumbertData.thetaSpace := by
  set s := t ∘ F c ∘ (F (star c)).inverse
  have hdiff_t := AppellHumbertData.differentiable_of_mem_thetaSpace ht
  refine h.mem_thetaSpace_appellHumbertData_iff.mpr ⟨?_, fun l ↦ ?_⟩
  · -- A `finsum` of entire functions is entire: it is a finite sum or `0`.
    have hterm (z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)) :
        Differentiable ℂ (h.appellHumbertData.normalizedTranslate (F β) (F (star c) z) s) := by
      have : Differentiable ℂ s := hdiff_t.comp ((F c).differentiable.comp
        ((F (star c)).inverse).differentiable)
      rw [AppellHumbertData.normalizedTranslate_apply]
      exact (AppellHumbertData.differentiable_twistedTranslate this _).const_smul _
    by_cases hfin : (Function.support fun z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)) ↦
          h.appellHumbertData.normalizedTranslate (F β) (F (star c) z.out) s).Finite
    · rw [finsum_eq_sum _ hfin]
      exact Differentiable.sum fun z _ ↦ hterm z.out
    · rw [finsum_of_infinite_support hfin]
      exact differentiable_const 0
  · exact h.normalizedTranslate_finsum_eq_self hc
      (fun l hl ↦ h.normalizedTranslate_comp_eq_self hc ht hl) l.property

/-- For `a` in `L^⊥`, the normalised translation by `F (star c) a` commutes with those by
`F (star c) y`, `y ∈ (star c)⁻¹ L`: their commutator is `exp (2πi E (a, F (c) (F (star c) y)))`,
with `F (c) (F (star c) y) ∈ L`. -/
private theorem normalizedTranslate_comm_of_mem_dualSubmodule {c : R} {a : V}
    (ha : a ∈ h.appellHumbertData.riemannForm.dualSubmodule L)
    (y : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)) (f : V → ℂ) :
    h.appellHumbertData.normalizedTranslate (F β) (F (star c) y)
        (h.appellHumbertData.normalizedTranslate (F β) (F (star c) a) f) =
      h.appellHumbertData.normalizedTranslate (F β) (F (star c) a)
        (h.appellHumbertData.normalizedTranslate (F β) (F (star c) y) f) := by
  rw [h.appellHumbertData.normalizedTranslate_normalizedTranslate_eq_smul_swap,
    h.riemannForm_apply_map, star_star,
    h.appellHumbertData.circleExp_two_pi_mul_riemannForm_eq_one_of_mem_dualSubmodule ha
      (h.map_mem c (show F (star c) y ∈ L from (ZLattice.mem_comap ℂ L _).mp y.property)),
    Circle.coe_one, one_smul]

/-- **The averaged pull-back commutes with the translations by `L^⊥`.** Let `F (star c)` be
invertible, and let `F (c)` and `F (star c)` act as the identity on `L^⊥ ⧸ L`. For a theta function
`t` and `a` in `L^⊥`, the averaged pull-back of `N_a t` is `N_a` applied to the averaged pull-back
of `t`. -/
private theorem finsum_normalizedTranslate_comp_normalizedTranslate {c : R}
    (hc : (F (star c)).IsInvertible)
    (hc_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, F c a - a ∈ L)
    (hd_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, F (star c) a - a ∈ L)
    {t : V → ℂ} (ht : t ∈ h.appellHumbertData.thetaSpace) {a : V}
    (ha : a ∈ h.appellHumbertData.riemannForm.dualSubmodule L) :
    ∑ᶠ z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)),
      h.appellHumbertData.normalizedTranslate (F β) (F (star c) z.out)
        (h.appellHumbertData.normalizedTranslate (F β) a t ∘ F c ∘
          (F (star c)).inverse) =
      h.appellHumbertData.normalizedTranslate (F β) a
        (∑ᶠ z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
            L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)),
          h.appellHumbertData.normalizedTranslate (F β) (F (star c) z.out)
            (t ∘ F c ∘ (F (star c)).inverse)) := by
  -- On theta functions `N_a = N_{F (c) a}` and `N_a = N_{F (star c) a}`; pull-back turns the first
  -- into `N_{F (star c) a}`, which commutes with every term of the sum.
  rw [← h.normalizedTranslate_eq_of_sub_mem ht ha (hc_dual a ha), ← h.normalizedTranslate_comp hc,
    ← h.normalizedTranslate_eq_of_sub_mem (h.finsum_normalizedTranslate_comp_mem_thetaSpace hc ht)
      ha (hd_dual a ha)]
  have hmap := (h.appellHumbertData.normalizedTranslate (F β)
    (F (star c) a)).toAddMonoidHom.map_finsum_of_injective
      (AppellHumbertData.normalizedTranslate_injective _ _) fun z :
        ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
          L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)) ↦
        h.appellHumbertData.normalizedTranslate (F β) (F (star c) z.out)
          (t ∘ F c ∘ (F (star c)).inverse)
  rw [LinearMap.toAddMonoidHom_coe] at hmap
  rw [hmap]
  exact finsum_congr fun z ↦ h.normalizedTranslate_comm_of_mem_dualSubmodule ha z.out _

/-- For an invertible `F (a)`, the kernel `a⁻¹ L ⧸ L` of `F (a)` on the torus is finite. -/
private theorem finite_quotient_comap [FiniteDimensional ℂ V] [DiscreteTopology L]
    [IsZLattice ℝ L] {a : R} (ha : (F a).IsInvertible) :
    Finite (ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V))) := by
  have : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  obtain ⟨A, hA⟩ := ha
  -- `F (a)` is the continuous linear equivalence `A`, whose determinant is a unit.
  refine ZLattice.finite_quotient_comap_complex_of_det_ne_zero L (fun _ hl ↦ h.map_mem a hl) ?_
  rw [← hA]
  exact (LinearEquiv.isUnit_det' A.toLinearEquiv).ne_zero

/-- In finite dimension and for a full lattice, if `F (star c)` is not invertible, the averaged
pull-back, taken with the junk value `F (star c)⁻¹ = 0`, is `0`: its terms are the translates of the
constant `t (0)`, all nonzero or all `0`, over the infinite kernel `(star c)⁻¹ L ⧸ L`. -/
private theorem finsum_normalizedTranslate_comp_eq_zero [FiniteDimensional ℂ V]
    [DiscreteTopology L] [IsZLattice ℝ L] {c : R} (hc : ¬(F (star c)).IsInvertible)
    (t : V → ℂ) :
    ∑ᶠ z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)),
      h.appellHumbertData.normalizedTranslate (F β) (F (star c) z.out)
        (t ∘ F c ∘ (F (star c)).inverse) = 0 := by
  have hcard := ZLattice.natCard_quotient_comap_eq_normSq_det L
    (f := (F (star c) : V →ₗ[ℂ] V)) (fun _ hl ↦ h.map_mem (star c) hl)
  have hdet : LinearMap.det (F (star c) : V →ₗ[ℂ] V) = 0 :=
    not_ne_iff.mp (mt ContinuousLinearMap.isInvertible_iff_det_ne_zero.mpr hc)
  rw [hdet, map_zero, Nat.cast_eq_zero] at hcard
  have : Infinite (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V))) :=
    (Nat.card_eq_zero.mp hcard).resolve_left (not_isEmpty_of_nonempty _)
  have hconst : t ∘ F c ∘ (F (star c)).inverse = fun _ ↦ t 0 := by
    funext x
    simp [ContinuousLinearMap.inverse_of_not_isInvertible hc]
  rw [hconst]
  by_cases ht0 : t 0 = 0
  · simp only [ht0]
    exact finsum_eq_zero_of_forall_eq_zero fun z ↦ map_zero _
  · refine finsum_of_infinite_support ?_
    rw [Set.eq_univ_of_forall fun z ↦ Function.mem_support.mpr fun h0 ↦ ht0 (by
      simpa using congrFun ((map_eq_zero_iff _
        (AppellHumbertData.normalizedTranslate_injective _ _)).mp h0) 0)]
    exact Set.infinite_univ

/-- **The averaged pull-back acts on theta functions as a scalar.** Let `V` be finite-dimensional
and `L` a full lattice, let `(F, B, β)` be a Hermitian action of a commutative ring `R`, and let
`c ∈ R` be such that `F (c)` and `F (star c)` act as the identity on `L^⊥ ⧸ L`, where `L^⊥` is the
dual of `L` for the Riemann form. Then there is `μ ∈ ℂ` such that for every theta function `t` of
the datum of the action,
`∑_{z ∈ (star c)⁻¹ L ⧸ L} N_{F (star c) z} (t ∘ F (c) ∘ F (star c)⁻¹) = μ t`.
When `F (star c)` is not invertible, its inverse is the junk value `0`, the sum is `0` and
`μ = 0`. -/
theorem exists_finsum_normalizedTranslate_comp_eq_smul [FiniteDimensional ℂ V]
    [DiscreteTopology L] [IsZLattice ℝ L] {c : R}
    (hc_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, F c a - a ∈ L)
    (hd_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, F (star c) a - a ∈ L) :
    ∃ μ : ℂ, ∀ t ∈ h.appellHumbertData.thetaSpace,
      ∑ᶠ z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
          L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)),
        h.appellHumbertData.normalizedTranslate (F β) (F (star c) z.out)
          (t ∘ F c ∘ (F (star c)).inverse) = μ • t := by
  by_cases hc : (F (star c)).IsInvertible
  swap
  · exact ⟨0, fun t _ ↦ by rw [zero_smul, h.finsum_normalizedTranslate_comp_eq_zero hc]⟩
  -- The averaged pull-back is a linear endomorphism of `Θ` commuting with the twisted translations
  -- by `L^⊥`; Schur's lemma makes it a scalar.
  have := h.finite_quotient_comap hc
  have := Fintype.ofFinite (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
    L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)))
  set D := h.appellHumbertData
  let P : (V → ℂ) →ₗ[ℂ] V → ℂ := ∑ z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)),
    (D.normalizedTranslate (F β) (F (star c) z.out)).comp
    (LinearMap.funLeft ℂ ℂ (F c ∘ (F (star c)).inverse))
  have hP (t : V → ℂ) : P t = ∑ᶠ z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)),
        D.normalizedTranslate (F β) (F (star c) z.out)
          (t ∘ F c ∘ (F (star c)).inverse) := by
    rw [finsum_eq_sum_of_fintype, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [LinearMap.comp_apply]
    exact congrArg _ (funext fun x ↦ LinearMap.funLeft_apply ℂ ℂ _ t x)
  let T : Module.End ℂ D.thetaSpace := P.restrict fun t ht ↦ by
    rw [hP]
    exact h.finsum_normalizedTranslate_comp_mem_thetaSpace hc ht
  have hT (t : D.thetaSpace) : (T t : V → ℂ) = P t := rfl
  have hcomm (a : D.riemannForm.dualSubmodule L) : Commute (D.twistedTranslateEnd a) T := by
    refine LinearMap.ext fun t ↦ Subtype.ext ?_
    -- `N_a` is the nonzero multiple `χ⁻¹ T_a` of `T_a`, and commutes with the averaged pull-back.
    have key := h.finsum_normalizedTranslate_comp_normalizedTranslate hc hc_dual hd_dual t.property
      a.property
    rw [← hP, ← hP, AppellHumbertData.normalizedTranslate_apply,
      AppellHumbertData.normalizedTranslate_apply, map_smul] at key
    rw [mul_apply_eq_comp, mul_apply_eq_comp, AppellHumbertData.coe_twistedTranslateEnd_apply,
      hT, hT, AppellHumbertData.coe_twistedTranslateEnd_apply]
    exact (smul_right_injective _ (inv_ne_zero (Circle.coe_ne_zero _)) key).symm
  obtain ⟨μ, hμ⟩ := h.isPositive.exists_eq_smul_one_of_commute hcomm
  refine ⟨μ, fun t ht ↦ ?_⟩
  rw [← hP]
  simpa only [hT, LinearMap.smul_apply, one_apply_eq_self, SetLike.val_smul] using
    congrArg Subtype.val (LinearMap.congr_fun hμ ⟨t, ht⟩)

/-- Let `c` and `star c` be coprime and let `F (star c)` act as the identity on `L^⊥ ⧸ L`. If
`F (star c) z ∈ L` and `F (c) z ∈ L^⊥`, then `z ∈ L`: first `F (c) z ∈ L`, as
`F (star c) (F (c) z) = F (c) (F (star c) z) ∈ L`, and then
`z = F (p) (F (c) z) + F (q) (F (star c) z)` for `p c + q (star c) = 1`. -/
private theorem mem_of_map_mem_dualSubmodule {c : R} (hcop : IsCoprime c (star c))
    (hd_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, F (star c) a - a ∈ L)
    {z : V} (hz : F (star c) z ∈ L)
    (h_dual : F c z ∈ h.appellHumbertData.riemannForm.dualSubmodule L) : z ∈ L := by
  have hcz : F c z ∈ L := by
    have h1 := hd_dual _ h_dual
    rw [map_apply_comm] at h1
    exact (Submodule.sub_mem_iff_right L (h.map_mem c hz)).mp h1
  obtain ⟨p, q, hpq⟩ := hcop
  have : F (p * c + q * star c) z ∈ L := by
    rw [map_add, map_mul, map_mul, add_apply, mul_apply_eq_comp, mul_apply_eq_comp]
    exact add_mem (h.map_mem p hcz) (h.map_mem q hz)
  rwa [hpq, map_one, one_apply_eq_self] at this

/-- **The kernel sums of the translates by a point of `(star c)⁻¹ L` outside `L` vanish.** Let
`F (c)` be invertible, let `c` and `star c` be coprime, and let `F (star c)` act as the identity on
`L^⊥ ⧸ L`. For a theta function `t` and `z ∉ L` with `F (star c) z ∈ L`, the sum over
representatives `k` of the classes of `c⁻¹ L ⧸ L` of `N_{F (c) k} N_{F (c) z} t` is `0`. -/
theorem finsum_normalizedTranslate_normalizedTranslate_eq_zero {c : R} (hc : (F c).IsInvertible)
    (hcop : IsCoprime c (star c))
    (hd_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, F (star c) a - a ∈ L)
    {t : V → ℂ} (ht : t ∈ h.appellHumbertData.thetaSpace) {z : V} (hz : F (star c) z ∈ L)
    (hzL : z ∉ L) :
    ∑ᶠ k : ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)),
      h.appellHumbertData.normalizedTranslate (F β) (F c k.out)
        (h.appellHumbertData.normalizedTranslate (F β) (F c z) t) = 0 := by
  set D := h.appellHumbertData
  set u := D.normalizedTranslate (F β) (F c z) t
  -- Translating `u = N_{F (c) z} t` by `x ∈ L` multiplies it by `exp (2πi E (F (c) z, x))`.
  have hu (x : V) (hx : x ∈ L) :
      D.normalizedTranslate (F β) x u = (Circle.exp (2 * π * D.riemannForm (F c z) x) : ℂ) • u := by
    rw [D.normalizedTranslate_normalizedTranslate_eq_smul_swap, h.normalizedTranslate_eq_self ht hx]
  -- The phase is `1` at `x = F (c) l`: `E (F (c) z, F (c) l) = -E (l, F (c) (F (star c) z))`.
  have hu_fixed (l : V) (hl : l ∈ L) : D.normalizedTranslate (F β) (F c l) u = u := by
    have hmem : F (star c) (F c z) ∈ L := by
      rw [map_apply_comm]
      exact h.map_mem c hz
    rw [hu _ (h.map_mem c hl), D.riemannForm_swap, h.riemannForm_apply_map, mul_neg,
      Circle.exp_neg, D.circleExp_two_pi_mul_riemannForm_eq_one_of_mem_dualSubmodule
        (D.le_dualSubmodule hl) hmem, inv_one, Circle.coe_one, one_smul]
  set S := ∑ᶠ k : ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)),
    D.normalizedTranslate (F β) (F c k.out) u
  -- The sum is a multiple `σ u` of `u`, and it is fixed by the translations by `L`.
  set σ := ∑ᶠ k : ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)),
    (Circle.exp (2 * π * D.riemannForm (F c z) (F c k.out)) : ℂ)
  have hS : S = σ • u := by
    rw [finsum_smul]
    exact finsum_congr fun k ↦ hu _ ((ZLattice.mem_comap ℂ L _).mp k.out.property)
  have hS_fixed (l : V) (hl : l ∈ L) : D.normalizedTranslate (F β) l S = S :=
    h.normalizedTranslate_finsum_eq_self hc hu_fixed hl
  -- If `S ≠ 0`, the phases `exp (2πi E (F (c) z, l))`, `l ∈ L`, are all `1`, so `F (c) z ∈ L^⊥`.
  by_contra hS_ne
  obtain ⟨hσ, hu0⟩ := smul_ne_zero_iff.mp (hS ▸ hS_ne)
  refine hzL (h.mem_of_map_mem_dualSubmodule hcop hd_dual hz ?_)
  refine D.riemannChar_eq_one_iff.mp ?_
  ext l
  have key := hS_fixed l l.property
  rw [hS, map_smul, hu l l.property] at key
  have key' :=
    smul_left_injective ℂ hu0 ((smul_right_injective _ hσ key).trans (one_smul ℂ u).symm)
  simpa only [AppellHumbertData.riemannChar_apply, one_apply, Circle.coe_one] using key'

omit h [StarRing R] in
/-- The representative of a class of `a⁻¹ L ⧸ L` lies in `L` exactly for the zero class. -/
private theorem out_mem_iff_eq_zero {a : R}
    (z : ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V))) :
    (z.out : V) ∈ L ↔ z = 0 := by
  conv_rhs => rw [← Submodule.Quotient.mk_out z]
  rw [Submodule.Quotient.mk_eq_zero]
  -- `L.submoduleOf a⁻¹ L` is by definition the preimage of `L` under the inclusion of `a⁻¹ L`.
  exact (Submodule.mem_comap (f := (ZLattice.comap ℂ L (F a : V →ₗ[ℂ] V)).subtype)).symm

/-- Pulling the translate `N_{F (star c) z} (t ∘ F (c) ∘ F (star c)⁻¹)` back along
`F (star c) ∘ F (c)⁻¹` gives `N_{F (c) z} t`. -/
private theorem normalizedTranslate_comp_comp {c : R} (hc : (F c).IsInvertible)
    (hd : (F (star c)).IsInvertible) (z : V) (t : V → ℂ) :
    h.appellHumbertData.normalizedTranslate (F β) (F (star c) z)
        (t ∘ F c ∘ (F (star c)).inverse) ∘ F (star c) ∘ (F c).inverse =
      h.appellHumbertData.normalizedTranslate (F β) (F c z) t := by
  have hc' : (F (star (star c))).IsInvertible := by rwa [star_star]
  have key := h.normalizedTranslate_comp hc' z (t ∘ F c ∘ (F (star c)).inverse)
  simp only [star_star] at key
  rw [← key]
  congr 1
  funext x
  simp only [Function.comp_apply, hd.inverse_apply_self, hc.self_apply_inverse]

/-- The double sum `∑_{z ∈ (star c)⁻¹ L ⧸ L} ∑_{k ∈ c⁻¹ L ⧸ L} N_{F (c) k} N_{F (c) z} t` of a theta
function `t` is `# (c⁻¹ L ⧸ L) t`: by
`TauCeti.IsHermitianAction.finsum_normalizedTranslate_normalizedTranslate_eq_zero` only the zero
class `z` contributes, and there every term is `t`. -/
private theorem sum_sum_normalizedTranslate_eq_card_smul {c : R} (hc : (F c).IsInvertible)
    (hcop : IsCoprime c (star c))
    (hd_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, F (star c) a - a ∈ L)
    [Fintype (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)))]
    [Fintype (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)))]
    {t : V → ℂ} (ht : t ∈ h.appellHumbertData.thetaSpace) :
    ∑ z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)),
      ∑ k : ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
          L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)),
        h.appellHumbertData.normalizedTranslate (F β) (F c k.out)
          (h.appellHumbertData.normalizedTranslate (F β) (F c z.out) t) =
      ((Fintype.card (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V))) : ℕ) : ℂ) • t := by
  rw [Finset.sum_eq_single 0 (fun z _ hz ↦ by
      rw [← finsum_eq_sum_of_fintype]
      exact h.finsum_normalizedTranslate_normalizedTranslate_eq_zero hc hcop hd_dual ht
        (show F (star c) z.out ∈ L from (ZLattice.mem_comap ℂ L _).mp z.out.property)
        ((out_mem_iff_eq_zero z).not.mpr hz))
    (fun h0 ↦ absurd (Finset.mem_univ _) h0)]
  have h0 : ((0 : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V))).out : V) ∈ L :=
    (out_mem_iff_eq_zero _).mpr rfl
  rw [h.normalizedTranslate_eq_self ht (h.map_mem c h0),
    Finset.sum_congr rfl fun k _ ↦
      h.normalizedTranslate_eq_self ht
        (show F c k.out ∈ L from (ZLattice.mem_comap ℂ L _).mp k.out.property),
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]

/-- **The averaged pull-backs along `c` and `star c` compose to the order of the kernel.** Let `V`
be finite-dimensional and `L` a full lattice, let `c` and `star c` be coprime, and let `F (star c)`
act as the identity on `L^⊥ ⧸ L`. If the averaged pull-back along `c` acts on the theta functions as
`μ` and the one along `star c` as `ν`, then `ν μ = |det F (c)|²`, which is `# (c⁻¹ L ⧸ L)` when
`F (c)` is invertible. (When `F (star c)`, equivalently `F (c)`, is not invertible,
`μ = 0 = det F (c)`.) -/
theorem mul_eq_normSq_det_of_finsum_normalizedTranslate_comp_eq_smul [FiniteDimensional ℂ V]
    [DiscreteTopology L] [IsZLattice ℝ L] {c : R} (hcop : IsCoprime c (star c))
    (hd_dual : ∀ a ∈ h.appellHumbertData.riemannForm.dualSubmodule L, F (star c) a - a ∈ L)
    {μ ν : ℂ}
    (hμ : ∀ t ∈ h.appellHumbertData.thetaSpace,
      ∑ᶠ z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
          L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)),
        h.appellHumbertData.normalizedTranslate (F β) (F (star c) z.out)
          (t ∘ F c ∘ (F (star c)).inverse) = μ • t)
    (hν : ∀ t ∈ h.appellHumbertData.thetaSpace,
      ∑ᶠ k : ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
          L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)),
        h.appellHumbertData.normalizedTranslate (F β) (F c k.out)
          (t ∘ F (star c) ∘ (F c).inverse) = ν • t) :
    ν * μ = Complex.normSq (LinearMap.det (F c : V →ₗ[ℂ] V)) := by
  obtain ⟨t, ht, ht0⟩ := h.isPositive.exists_mem_thetaSpace_ne_zero
  by_cases hd : (F (star c)).IsInvertible
  swap
  · -- Then the averaged pull-back along `c` is `0`, so `μ = 0`, and `det F (c) = 0`.
    have hμ0 := hμ t ht
    rw [h.finsum_normalizedTranslate_comp_eq_zero hd, eq_comm, smul_eq_zero] at hμ0
    have hdet : LinearMap.det (F c : V →ₗ[ℂ] V) = 0 :=
      not_ne_iff.mp (mt ContinuousLinearMap.isInvertible_iff_det_ne_zero.mpr
        (mt h.isInvertible_map_star_iff.mpr hd))
    rw [hμ0.resolve_right ht0, mul_zero, hdet, map_zero, Complex.ofReal_zero]
  have hc := h.isInvertible_map_star_iff.mp hd
  have := h.finite_quotient_comap hc
  have := h.finite_quotient_comap hd
  have := Fintype.ofFinite (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
    L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V)))
  have := Fintype.ofFinite (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
    L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)))
  set D := h.appellHumbertData
  -- Apply the second identity to `μ t`, written as the first sum; pulled back along
  -- `F (star c) ∘ F (c)⁻¹`, its terms become `N_{F (c) z} t`.
  have hsum := hν _ (Submodule.smul_mem _ μ ht)
  conv_lhs at hsum => rw [← hμ t ht]
  simp only [finsum_eq_sum_of_fintype] at hsum
  have hcomp : (∑ z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
        L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)),
      D.normalizedTranslate (F β) (F (star c) z.out) (t ∘ F c ∘ (F (star c)).inverse)) ∘
        F (star c) ∘ (F c).inverse =
      ∑ z : ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V) ⧸
          L.submoduleOf (ZLattice.comap ℂ L (F (star c) : V →ₗ[ℂ] V)),
        D.normalizedTranslate (F β) (F c z.out) t := by
    funext x
    simp only [Function.comp_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun z _ ↦ congrFun (h.normalizedTranslate_comp_comp hc hd z.out t) x
  rw [hcomp] at hsum
  simp only [map_sum] at hsum
  rw [Finset.sum_comm, h.sum_sum_normalizedTranslate_eq_card_smul hc hcop hd_dual ht,
    smul_smul] at hsum
  have hcard := ZLattice.natCard_quotient_comap_eq_normSq_det L (f := (F c : V →ₗ[ℂ] V))
    (fun _ hl ↦ h.map_mem c hl)
  have hνμ : ((Fintype.card (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V) ⧸
      L.submoduleOf (ZLattice.comap ℂ L (F c : V →ₗ[ℂ] V))) : ℕ) : ℂ) = ν * μ :=
    smul_left_injective ℂ ht0 hsum
  rw [← hνμ, ← Nat.card_eq_fintype_card, ← hcard, Complex.ofReal_natCast]

end IsHermitianAction

end TauCeti
