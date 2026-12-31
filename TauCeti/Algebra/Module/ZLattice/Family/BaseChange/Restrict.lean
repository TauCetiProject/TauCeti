/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Family.BaseChange.ContMDiff
public import TauCeti.Algebra.Module.ZLattice.Family.Isotrivial
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Restriction and local triviality of a family of tori

For an open set `U` in the base, `torusFamilyRestrictDiffeomorph` identifies the quotient
formed with the restricted periods with the open submanifold over `U` in the original quotient.
The inverse is the lift of the restricted projection and the inclusion by the smooth universal
property of base change.

Consequently the linear identifications in `torusFamilyLinearDiffeomorphProd` need only be
given over `U` to obtain a product chart there. A holomorphic family of complex-linear
automorphisms carrying fixed periods to the given periods on `U` induces a biholomorphism
onto the image of `U × E` under the original orbit map.
-/

public section

open Function TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {EY : Type*} [NormedAddCommGroup EY] [NormedSpace 𝕜 EY]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 EY H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [T2Space Y] [LocallyCompactSpace Y]
  {Λ : Type*} [AddCommGroup Λ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedSpace 𝕜 E] (P : Y → Λ →ₗ[ℤ] E)
  [∀ y, DiscreteTopology (LinearMap.range (P y))] [∀ y, IsZLattice ℝ (LinearMap.range (P y))]
  (hinj : ∀ y, Injective (P y)) {n : ℕ∞ω} [IsManifold I n Y]
  (hP : ∀ l, ContMDiff I 𝓘(𝕜, E) n fun y ↦ P y l) (U : Opens Y)

/-- Restricting the periods to an open set gives the open submanifold of the original
family over that set, with the diffeomorphism induced by the inclusion on the base. -/
noncomputable def torusFamilyRestrictDiffeomorph :
    letI : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
    letI := periodAddAction P
    letI := periodAddAction (P ∘ (Subtype.val : U → Y))
    letI := torusFamilyChartedSpace (H := H) P (fun l ↦ (hP l).continuous) hinj
    letI := torusFamilyChartedSpace (H := H) (P ∘ (Subtype.val : U → Y))
      (fun l ↦ (hP l).continuous.comp continuous_subtypeVal) (fun y ↦ hinj y)
    Diffeomorph (I.prod 𝓘(𝕜, E)) (I.prod 𝓘(𝕜, E))
      (AddAction.orbitRel.Quotient Λ (U × E))
      (⟨torusFamilyProjection P ⁻¹' (U : Set Y),
        U.isOpen.preimage (continuous_torusFamilyProjection P)⟩ :
        Opens (AddAction.orbitRel.Quotient Λ (Y × E))) n := by
  letI : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let i : U → Y := Subtype.val
  have hi : ContMDiff I I n i := contMDiff_subtypeVal (U := U)
  letI := periodAddAction P
  letI := periodAddAction (P ∘ i)
  letI := torusFamilyChartedSpace (H := H) P (fun l ↦ (hP l).continuous) hinj
  letI := torusFamilyChartedSpace (H := H) (P ∘ i)
    (fun l ↦ ((hP l).comp hi).continuous) (fun y ↦ hinj (i y))
  let V : Opens (AddAction.orbitRel.Quotient Λ (Y × E)) :=
    ⟨torusFamilyProjection P ⁻¹' (U : Set Y),
      U.isOpen.preimage (continuous_torusFamilyProjection P)⟩
  let p : V → U := (U : Set Y).restrictPreimage (torusFamilyProjection P)
  refine
    { toFun := fun x ↦ ⟨torusFamilyBaseChangeMap P i x, ?_⟩
      invFun := fun x ↦ (torusFamilyBaseChangeEquiv P i).symm ⟨(p x, x.val), rfl⟩
      left_inv := ?_
      right_inv := ?_
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · simp [i]
  · intro x
    exact torusFamilyBaseChangeMap_injective P i Subtype.val_injective
      (torusFamilyBaseChangeMap_baseChangeEquiv_symm P i rfl)
  · intro x
    exact Subtype.ext (torusFamilyBaseChangeMap_baseChangeEquiv_symm P i rfl)
  · exact (ContMDiff.subtypeVal_comp_iff V _).mp
      (contMDiff_torusFamilyBaseChangeMap P hinj hP i hi)
  · have h := contMDiff_torusFamilyBaseChangeHomeomorph_symm P hinj hP i hi p
        Subtype.val (fun _ ↦ rfl)
        ((contMDiff_torusFamilyProjection P hinj hP).restrictPreimage U)
        (contMDiff_subtypeVal (U := V))
    simp only [coe_torusFamilyBaseChangeHomeomorph_symm] at h
    exact h

/-- Inclusion after restriction is the base-change map. -/
@[simp] theorem coe_torusFamilyRestrictDiffeomorph
    (x : letI := periodAddAction (P ∘ (Subtype.val : U → Y))
         AddAction.orbitRel.Quotient Λ (U × E)) :
    letI := periodAddAction P
    (torusFamilyRestrictDiffeomorph P hinj hP U x : AddAction.orbitRel.Quotient Λ (Y × E)) =
      torusFamilyBaseChangeMap P (Subtype.val : U → Y) x := (rfl)

/-- The inverse sends `[↑y, v]` in the original family to `[y, v]` in the restricted family. -/
@[simp] theorem torusFamilyRestrictDiffeomorph_symm_mk (y : U) (v : E) :
    let _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
    let _ := periodAddAction P
    let _ := periodAddAction (P ∘ (Subtype.val : U → Y))
    let _ := torusFamilyChartedSpace (H := H) P (fun l ↦ (hP l).continuous) hinj
    let _ := torusFamilyChartedSpace (H := H) (P ∘ (Subtype.val : U → Y))
      (fun l ↦ (hP l).continuous.comp continuous_subtypeVal) (fun y ↦ hinj y)
    (torusFamilyRestrictDiffeomorph P hinj hP U).symm
      ⟨Quotient.mk _ ((y : Y), v), by simp⟩ =
      Quotient.mk _ (y, v) := by
  intros
  apply (torusFamilyRestrictDiffeomorph P hinj hP U).toEquiv.symm_apply_eq.mpr
  apply Subtype.ext
  simp

/-- **Local triviality under a change of periods.** If the periods on an open set `U`
are obtained from those at `y₀` by a `C^n` family of linear automorphisms `g`, the product
of `U` with the torus at `y₀` is diffeomorphic over `U` to the image of `U × E` in the
total space. Both formulas use representatives in the original vector space.
For complex-linear holomorphic `g` this gives a biholomorphic trivialization. -/
theorem exists_diffeomorph_torusFamily_of_periods_eq (y₀ : Y) (g : U → E ≃L[𝕜] E)
    (hg : ContMDiff I 𝓘(𝕜, E →L[𝕜] E) n fun y : U ↦ (g y : E →L[𝕜] E))
    (hgP : ∀ (y : U) (l : Λ), P y l = g y (P y₀ l)) :
    letI := periodAddAction P
    letI := continuousConstVAdd_periodAddAction P (fun l ↦ (hP l).continuous)
    letI := torusFamilyChartedSpace (H := H) P (fun l ↦ (hP l).continuous) hinj
    let V : Opens (AddAction.orbitRel.Quotient Λ (Y × E)) :=
      ⟨Quotient.mk _ '' (Prod.fst ⁻¹' (U : Set Y)),
        isOpenMap_quotient_mk'_add _ (U.isOpen.preimage continuous_fst)⟩
    ∃ Φ : Diffeomorph (I.prod 𝓘(𝕜, E)) (I.prod 𝓘(𝕜, E))
        (U × AddAction.orbitRel.Quotient (LinearMap.range (P y₀)) E) V n,
      (∀ (y : U) (w : E), (Φ (y, Quotient.mk _ w)).val = Quotient.mk _ ((y : Y), g y w)) ∧
      (∀ (y : U) (v : E) (x : V), x.val = Quotient.mk _ ((y : Y), v) →
        Φ.symm x = (y, Quotient.mk _ ((g y).symm v))) ∧
      ∀ x, torusFamilyProjection P (Φ x).val = x.1.val := by
  let _ := periodAddAction P
  let _ := continuousConstVAdd_periodAddAction P (fun l ↦ (hP l).continuous)
  let _ := torusFamilyChartedSpace (H := H) P (fun l ↦ (hP l).continuous) hinj
  intro V
  have hV : V = (⟨torusFamilyProjection P ⁻¹' (U : Set Y),
      U.isOpen.preimage (continuous_torusFamilyProjection P)⟩ :
      Opens (AddAction.orbitRel.Quotient Λ (Y × E))) := by
    have hfst : Prod.fst = torusFamilyProjection P ∘ Quotient.mk _ :=
      funext fun a ↦ (torusFamilyProjection_mk P a).symm
    apply SetLike.coe_injective
    dsimp only [V, Opens.coe_mk]
    rw [hfst, Set.preimage_comp, Set.image_preimage_eq _ Quotient.mk_surjective]
  rw [hV]
  let _ : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let i : U → Y := Subtype.val
  have hi : ContMDiff I I n i := contMDiff_subtypeVal (U := U)
  let _ := periodAddAction (P ∘ i)
  let _ := torusFamilyChartedSpace (H := H) (P ∘ i)
    (fun l ↦ ((hP l).comp hi).continuous) (fun y ↦ hinj (i y))
  have hL (y : U) : (LinearMap.range ((P ∘ i) y)).map
      ((g y).symm.toLinearEquiv.restrictScalars ℤ).toLinearMap = LinearMap.range (P y₀) := by
    rw [← LinearMap.range_comp]
    congr 1
    ext l
    simp [i, hgP]
  let e := torusFamilyLinearDiffeomorphProd (P ∘ i) (LinearMap.range (P y₀))
    (fun y ↦ (g y).symm) hL (fun y ↦ hinj (i y)) (fun l ↦ (hP l).comp hi)
    hg.continuousLinearEquiv_symm
  let Φ := e.symm.trans (torusFamilyRestrictDiffeomorph P hinj hP U)
  have hΦ (y : U) (w : E) : (Φ (y, Quotient.mk _ w)).val = Quotient.mk _ ((y : Y), g y w) := by
    simp [Φ, e, Diffeomorph.coe_trans, i]
  refine ⟨Φ, hΦ, ?_, ?_⟩
  · intro y v x hx
    apply Φ.toEquiv.symm_apply_eq.mpr
    apply Subtype.ext
    rw [Diffeomorph.coe_toEquiv, hx, hΦ, ContinuousLinearEquiv.apply_symm_apply]
  · rintro ⟨y, x⟩
    obtain ⟨v, rfl⟩ := Quotient.mk_surjective x
    rw [hΦ, torusFamilyProjection_mk]

end TauCeti
