/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.Algebra.Module.ZLattice.Family.Basic
import TauCeti.Algebra.Module.ZLattice.BoundedAwayFromZero
import TauCeti.Topology.Algebra.ContinuousMonoidHom.CoveringLift
import TauCeti.Topology.Algebra.Module.Quotient
import TauCeti.Topology.Covering.Quotient
import Mathlib.Analysis.Convex.Contractible

/-!
# The fibres of a period quotient

For a period family `P : Y → (Λ →ₗ[ℤ] E)`, the fibre over `y` of the standard orbit quotient
`(Y × E)/Λ → Y` is canonically homeomorphic to the standard translation quotient
`E / LinearMap.range (P y)`. The map sends `[v]` to `[y, v]` and is independent of any choice of
lattice basis. Its composite with the inclusion of the fibre is a topological embedding.

Only continuity of the periods is needed: neither injectivity nor fullness nor discreteness is
required for this topological identification. In particular it applies to continuous and
holomorphic families of full lattices. Both quotients carry their quotient topologies, and the
fibre carries its subspace topology in the total period quotient.

The quotient topology on the slice `{y} × E` agrees with the subspace topology of the fibre.

A map of fibres `[y, v] ↦ [y', A v + β]` with `A` additive is continuous only if `A` is, when `E` is
a real seminormed space and the periods at `y'` are discrete
(`TauCeti.continuous_addMonoidHom_of_torusFamilyFiber_eq_mk`): `v ↦ [A v]` lifts through the
covering `E → E / LinearMap.range (P y')` to a continuous additive map, and its difference from `A`
takes values in the discrete group of periods, so it is zero.

## References

* Christina Birkenhake and Herbert Lange, *Complex Abelian Varieties*, second edition,
  Chapter 8 (families of complex tori given by period matrices).
-/

public section

open Set Function Topology

namespace TauCeti

section Fiber

variable {Y Λ E : Type*} [AddCommGroup Λ] [AddCommGroup E]
  (P : Y → Λ →ₗ[ℤ] E) (y : Y)

/-- The map from the translation quotient at `y` into the total period quotient,
sending `[v]` to `[y, v]`. -/
def torusFamilyFiberMap :
    letI := periodAddAction P
    AddAction.orbitRel.Quotient (LinearMap.range (P y)) E →
      AddAction.orbitRel.Quotient Λ (Y × E) :=
  letI := periodAddAction P
  Quotient.map (fun v ↦ (y, v)) fun v w h ↦ by
    obtain ⟨l, hl⟩ := (AddAction.mem_orbit_iff.mp h)
    obtain ⟨a, ha⟩ := l.property
    apply (mem_orbit_periodAddAction_iff P).2
    refine ⟨rfl, a, ?_⟩
    rw [ha]
    exact eq_sub_iff_add_eq.mpr (by simpa [Submodule.vadd_def, vadd_eq_add, add_comm] using hl)

/-- The inclusion of a fibre sends the class of `v` to the class of `(y, v)`. -/
@[simp] theorem torusFamilyFiberMap_mk (v : E) :
    torusFamilyFiberMap P y (Quotient.mk _ v) = Quotient.mk _ (y, v) := (rfl)

/-- The image of the fibre map lies over `y`. -/
@[simp] theorem torusFamilyProjection_fiberMap
    (z : AddAction.orbitRel.Quotient (LinearMap.range (P y)) E) :
    torusFamilyProjection P (torusFamilyFiberMap P y z) = y := by
  induction z using Quotient.inductionOn
  simp

/-- Passing from one period fibre to the total quotient identifies no further points. -/
theorem torusFamilyFiberMap_injective : Injective (torusFamilyFiberMap P y) := by
  intro z w h
  induction z using Quotient.inductionOn with | h v =>
    induction w using Quotient.inductionOn with | h u =>
      obtain ⟨_, a, ha⟩ := (mem_orbit_periodAddAction_iff P).1 (Quotient.exact h)
      apply Quotient.sound
      apply AddAction.mem_orbit_iff.mpr
      exact ⟨⟨P y a, LinearMap.mem_range_self _ a⟩, by
        simpa [Submodule.vadd_def, vadd_eq_add, add_comm] using eq_sub_iff_add_eq.mp ha⟩

/-- The image of the fibre quotient is exactly the set-theoretic fibre of the projection. -/
theorem range_torusFamilyFiberMap :
    range (torusFamilyFiberMap P y) = {z | torusFamilyProjection P z = y} := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact torusFamilyProjection_fiberMap P y w
  · induction z using Quotient.inductionOn with | h p =>
      intro hp
      have hy : p.1 = y := by simpa using hp
      exact ⟨Quotient.mk _ p.2, (torusFamilyFiberMap_mk P y p.2).trans
        (congrArg (Quotient.mk _) (Prod.ext hy.symm rfl))⟩

variable [TopologicalSpace Y] [TopologicalSpace E] [ContinuousAdd E]
  (hcont : ∀ l, Continuous fun y ↦ P y l)

/- The proof uses Mathlib's subquotient embedding theorem for an open quotient map, applied to
the invariant slice `{y} × E` of the period action. -/
include hcont in
/-- The quotient topology on a period fibre agrees with its subspace topology in the total
period quotient. -/
theorem isEmbedding_torusFamilyFiberMap : IsEmbedding (torusFamilyFiberMap P y) := by
  let _ := periodAddAction P
  let _ := continuousConstVAdd_periodAddAction P hcont
  refine isEmbedding_of_isOpenQuotientMap_of_isInducing
    (fun v : E ↦ (y, v)) (torusFamilyFiberMap P y)
    (Quotient.mk _) (Quotient.mk _) (funext (torusFamilyFiberMap_mk P y)) ?_
    isQuotientMap_quotient_mk'
    (AddAction.isOpenQuotientMap_quotientMk) (torusFamilyFiberMap_injective P y) ?_
  · exact isInducing_prodMkRight y
  · rintro p ⟨_, ⟨v, rfl⟩, hp⟩
    have hy : y = p.1 := by simpa using congrArg (torusFamilyProjection P) hp
    exact ⟨p.2, Prod.ext hy rfl⟩

/-- The canonical identification of the translation quotient at `y` with the literal fibre
of the total period quotient. It sends `[v]` to `[y, v]` and needs no lattice basis. -/
noncomputable def torusFamilyFiberHomeomorph :
    letI := periodAddAction P
    AddAction.orbitRel.Quotient (LinearMap.range (P y)) E ≃ₜ
      {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y} :=
  (isEmbedding_torusFamilyFiberMap P y hcont).toHomeomorph.trans
    (Homeomorph.setCongr (range_torusFamilyFiberMap P y))

/-- The fibre homeomorphism is the canonical inclusion on underlying points. -/
@[simp] theorem coe_torusFamilyFiberHomeomorph
    (z : AddAction.orbitRel.Quotient (LinearMap.range (P y)) E) :
    (torusFamilyFiberHomeomorph P y hcont z).val = torusFamilyFiberMap P y z := (rfl)

/-- On representatives, the canonical fibre homeomorphism sends `[v]` to `[y, v]`. -/
@[simp] theorem torusFamilyFiberHomeomorph_mk (v : E) :
    torusFamilyFiberHomeomorph P y hcont (Quotient.mk _ v) =
      ⟨Quotient.mk _ (y, v), torusFamilyProjection_mk P (y, v)⟩ := by
  apply Subtype.ext
  simp

/-- The inverse fibre homeomorphism sends the class of `(y, v)` to the class of `v`. -/
@[simp] theorem torusFamilyFiberHomeomorph_symm_mk (v : E) :
    (torusFamilyFiberHomeomorph P y hcont).symm
      ⟨Quotient.mk _ (y, v), torusFamilyProjection_mk P (y, v)⟩ =
      Quotient.mk _ v := by
  rw [← torusFamilyFiberHomeomorph_mk P y hcont]
  exact Homeomorph.symm_apply_apply _ _

end Fiber

section AutomaticContinuity

variable {Y Λ E : Type*} [TopologicalSpace Y] [AddCommGroup Λ] [SeminormedAddCommGroup E]
  [NormedSpace ℝ E] (P : Y → Λ →ₗ[ℤ] E) (hcont : ∀ l, Continuous fun y ↦ P y l)

include hcont in
/-- **The linear part of an affine fibre map is continuous.** Let `φ` be a continuous map from the
fibre over `y` to the fibre over `y'` induced by an affine map `v ↦ A v + β` of `E`, where `A` is
additive. If every period varies continuously on all of `Y` and the periods at `y'` are discrete,
then `A` is continuous. The space `E` may be seminormed, the periods need not be injective or span
`E`, and nothing is asked of discreteness at the other points. -/
theorem continuous_addMonoidHom_of_torusFamilyFiber_eq_mk {y y' : Y}
    [DiscreteTopology (LinearMap.range (P y'))]
    (φ : letI := periodAddAction P
      C({z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y},
        {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y'}))
    (A : E →+ E) (β : E)
    (hφ : letI := periodAddAction P
      ∀ (x : {z : AddAction.orbitRel.Quotient Λ (Y × E) | torusFamilyProjection P z = y}) (v : E),
        (x : AddAction.orbitRel.Quotient Λ (Y × E)) = Quotient.mk _ (y, v) →
        (φ x : AddAction.orbitRel.Quotient Λ (Y × E)) = Quotient.mk _ (y', A v + β)) :
    Continuous A := by
  let _ := periodAddAction P
  -- The class of `A v` is that of `A v + β`, read off `φ [y, v]` in the fibre over `y'`, minus
  -- that of `β`, so it is continuous in `v`.
  have hA : Continuous ((LinearMap.range (P y')).orbitRelQuotientMkHom.comp A) := by
    have hφc : Continuous fun v ↦ (torusFamilyFiberHomeomorph P y' hcont).symm
        (φ ⟨Quotient.mk _ (y, v), torusFamilyProjection_mk P (y, v)⟩) :=
      (torusFamilyFiberHomeomorph P y' hcont).symm.continuous.comp (φ.continuous.comp
        ((continuous_quotient_mk'.comp (Continuous.prodMk_right y)).subtype_mk _))
    refine (hφc.sub (continuous_const (y := Quotient.mk _ β))).congr fun v ↦ ?_
    have hv : φ ⟨Quotient.mk _ (y, v), torusFamilyProjection_mk P (y, v)⟩ =
        ⟨Quotient.mk _ (y', A v + β), torusFamilyProjection_mk P _⟩ := Subtype.ext (hφ _ v rfl)
    simp only [Pi.sub_apply, hv, torusFamilyFiberHomeomorph_symm_mk,
      Submodule.orbitRelQuotient_mk_add, add_sub_cancel_right, AddMonoidHom.comp_apply,
      Submodule.coe_orbitRelQuotientMkHom]
  -- Lift it through the covering `E → E / range (P y')` to a continuous additive map `C`.
  have cov : IsCoveringMap (LinearMap.range (P y')).orbitRelQuotientMkHom := by
    rw [Submodule.coe_orbitRelQuotientMkHom]
    exact (LinearMap.range (P y')).toAddSubgroup.isAddQuotientCoveringMap_quotientMk.isCoveringMap
  obtain ⟨C, hC, -⟩ := IsCoveringMap.existsUnique_continuousAddMonoidHom_lifts
    (p := ⟨(LinearMap.range (P y')).orbitRelQuotientMkHom, cov.continuous⟩) cov
    ⟨(LinearMap.range (P y')).orbitRelQuotientMkHom.comp A, hA⟩
  -- `A - C` takes values in the periods, so it vanishes: `E` is divisible and its norm is
  -- homogeneous for integer multiples.
  have : IsDivisibleBy E ℕ := ⟨fun v {n} hn ↦ ⟨(n : ℝ)⁻¹ • v, by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hn)]⟩⟩
  have : NormSMulClass ℤ E := ⟨fun n v ↦ by rw [norm_zsmul ℝ, Int.norm_cast_real]⟩
  -- A continuous additive map built from an additive map `f` evaluates as `f`, by definition.
  have hmk (f : E →+ AddAction.orbitRel.Quotient (LinearMap.range (P y')) E) (hf : Continuous f) :
      ⇑(⟨f, hf⟩ : E →ₜ+ AddAction.orbitRel.Quotient (LinearMap.range (P y')) E) = f := rfl
  have hD : ∀ v, (A - (C : E →+ E)) v ∈ LinearMap.range (P y') := fun v ↦ by
    have h := DFunLike.congr_fun hC v
    rw [ContinuousAddMonoidHom.coe_comp, comp_apply, hmk, hmk,
      AddMonoidHom.comp_apply, Submodule.coe_orbitRelQuotientMkHom] at h
    rw [sub_apply, AddMonoidHom.coe_ofClass]
    exact (LinearMap.range (P y')).orbitRelQuotient_mk_eq_mk_iff.1 h.symm
  rw [sub_eq_zero.1 (AddMonoidHom.eq_zero_of_forall_mem_of_discreteTopology _ hD)]
  exact C.continuous

end AutomaticContinuity

end TauCeti
