/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import TauCeti.LinearAlgebra.QuadraticForm.Prod

/-!
# Special orthogonal groups of subspaces as pointwise fixers

Let `Q` be a quadratic form on `M` and let `M = U ⊕ C` be a decomposition into finite free
submodules that are orthogonal for the polar form. Extending a special orthogonal transformation of
`Q.restrict U` by the identity of `C` gives a special orthogonal transformation of `Q`, and this
embeds `SO(Q.restrict U)` into `SO(Q)`.

When `U` is moreover the whole polar orthogonal complement of `C`, the image is exactly the
subgroup of `SO(Q)` fixing `C` pointwise: such a transformation preserves the orthogonal
complement of `C`, so it is the extension of its restriction to `U`, and its determinant is the
determinant of that restriction. This is how the special orthogonal group of a subspace sits
inside the ambient special orthogonal group, as for the Bessel subgroup of an isotropic flag and
an anisotropic vector.

## Main definitions

* `QuadraticMap.specialOrthogonalGroupExtendOfIsCompl`: extension by the identity of `C`, as a
  group homomorphism `SO(Q.restrict U) →* SO(Q)`.
* `QuadraticMap.specialOrthogonalGroupEquivFixingSubgroup`: the isomorphism of `SO(Q.restrict U)`
  with the pointwise fixer of `C` in `SO(Q)`.

## Main results

* `QuadraticMap.specialOrthogonalGroupExtendOfIsCompl_apply_add`: the extension acts as the
  given transformation on `U` and as the identity on `C`.
* `QuadraticMap.specialOrthogonalGroupExtendOfIsCompl_injective`: the extension is injective.
* `QuadraticMap.mem_range_specialOrthogonalGroupExtendOfIsCompl_iff`: its image consists of the
  transformations fixing `C` pointwise and mapping `U` into itself.
* `QuadraticMap.range_specialOrthogonalGroupExtendOfIsCompl`: its image is the pointwise fixer of
  `C` when the polar orthogonal complement of `C` lies in `U`.
-/

public section

open QuadraticMap

namespace QuadraticMap

open TauCeti.QuadraticMap

noncomputable section

/-- The inverse of the polar-orthogonal splitting isometry is the inverse of the
complementary-subspace equivalence, which splits a vector into its two components. -/
@[simp]
theorem IsometryEquiv.prodRestrictOfIsCompl_symm_apply {R V : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] (Q : QuadraticForm R V) {W W' : Submodule R V}
    (hWW' : IsCompl W W') (horth : ∀ a ∈ W, ∀ c ∈ W', polar Q a c = 0) (v : V) :
    (IsometryEquiv.prodRestrictOfIsCompl Q hWW' horth).symm v =
      (W.prodEquivOfIsCompl W' hWW').symm v :=
  (IsometryEquiv.prodRestrictOfIsCompl Q hWW' horth).symm_apply_eq.mpr (by
    rw [IsometryEquiv.prodRestrictOfIsCompl_apply, ← Submodule.coe_prodEquivOfIsCompl' W W' hWW',
      LinearEquiv.apply_symm_apply])

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}
  {U C : Submodule R M} [Module.Free R U] [Module.Finite R U] [Module.Free R C] [Module.Finite R C]

/-- Extend a special orthogonal transformation of `Q.restrict U` by the identity of a complement
`C` of `U` that is orthogonal to `U` for the polar form. It is injective
(`specialOrthogonalGroupExtendOfIsCompl_injective`), and its image is the pointwise fixer of `C`
when `U` is the polar orthogonal complement of `C`
(`range_specialOrthogonalGroupExtendOfIsCompl`). -/
def specialOrthogonalGroupExtendOfIsCompl (h : IsCompl U C)
    (horth : ∀ u ∈ U, ∀ c ∈ C, polar Q u c = 0) :
    specialOrthogonalGroup (Q.restrict U) →* specialOrthogonalGroup Q :=
  (IsometryEquiv.prodRestrictOfIsCompl Q h horth).specialOrthogonalGroupCongr.toMonoidHom.comp
    ((specialOrthogonalGroupProd (Q.restrict U) (Q.restrict C)).comp
      (MonoidHom.inl (specialOrthogonalGroup (Q.restrict U))
        (specialOrthogonalGroup (Q.restrict C))))

/-- The extension of `g` acts as `g` on `U` and as the identity on `C`. -/
theorem specialOrthogonalGroupExtendOfIsCompl_apply_add (h : IsCompl U C)
    (horth : ∀ u ∈ U, ∀ c ∈ C, polar Q u c = 0) (g : specialOrthogonalGroup (Q.restrict U))
    (u : U) (c : C) :
    (specialOrthogonalGroupExtendOfIsCompl h horth g : M ≃ₗ[R] M) (u + c) =
      ((g : U ≃ₗ[R] U) u : M) + c := by
  have hsymm : (IsometryEquiv.prodRestrictOfIsCompl Q h horth).symm ((u : M) + c) = (u, c) := by
    rw [IsometryEquiv.prodRestrictOfIsCompl_symm_apply, LinearEquiv.symm_apply_eq,
      Submodule.coe_prodEquivOfIsCompl']
  simp [specialOrthogonalGroupExtendOfIsCompl, hsymm]

/-- The extension of `g` acts as `g` on `U`. -/
@[simp]
theorem specialOrthogonalGroupExtendOfIsCompl_apply_coe (h : IsCompl U C)
    (horth : ∀ u ∈ U, ∀ c ∈ C, polar Q u c = 0) (g : specialOrthogonalGroup (Q.restrict U))
    (u : U) :
    (specialOrthogonalGroupExtendOfIsCompl h horth g : M ≃ₗ[R] M) u = ((g : U ≃ₗ[R] U) u : M) := by
  simpa using specialOrthogonalGroupExtendOfIsCompl_apply_add h horth g u 0

/-- The extension of `g` fixes `C` pointwise. -/
theorem specialOrthogonalGroupExtendOfIsCompl_apply_of_mem (h : IsCompl U C)
    (horth : ∀ u ∈ U, ∀ c ∈ C, polar Q u c = 0) (g : specialOrthogonalGroup (Q.restrict U))
    {c : M} (hc : c ∈ C) :
    (specialOrthogonalGroupExtendOfIsCompl h horth g : M ≃ₗ[R] M) c = c := by
  simpa using specialOrthogonalGroupExtendOfIsCompl_apply_add h horth g 0 ⟨c, hc⟩

/-- Extension by the identity of `C` is injective. -/
theorem specialOrthogonalGroupExtendOfIsCompl_injective (h : IsCompl U C)
    (horth : ∀ u ∈ U, ∀ c ∈ C, polar Q u c = 0) :
    Function.Injective (specialOrthogonalGroupExtendOfIsCompl (Q := Q) h horth) := by
  intro g g' hgg'
  ext u
  simpa using congrArg (fun k : specialOrthogonalGroup Q ↦ (k : M ≃ₗ[R] M) u) hgg'

/-- **The image of extension by the identity.** A special orthogonal transformation of `Q` is the
extension of a special orthogonal transformation of `Q.restrict U` exactly when it fixes `C`
pointwise and maps `U` into itself. -/
theorem mem_range_specialOrthogonalGroupExtendOfIsCompl_iff (h : IsCompl U C)
    (horth : ∀ u ∈ U, ∀ c ∈ C, polar Q u c = 0) {g : specialOrthogonalGroup Q} :
    g ∈ (specialOrthogonalGroupExtendOfIsCompl h horth).range ↔
      (∀ c ∈ C, (g : M ≃ₗ[R] M) c = c) ∧ ∀ u ∈ U, (g : M ≃ₗ[R] M) u ∈ U := by
  refine ⟨?_, fun ⟨hgC, hgU⟩ ↦ ?_⟩
  · rintro ⟨f, rfl⟩
    exact ⟨fun c hc ↦ specialOrthogonalGroupExtendOfIsCompl_apply_of_mem h horth f hc,
      fun u hu ↦ (congrArg (· ∈ U) (specialOrthogonalGroupExtendOfIsCompl_apply_coe h horth f
        ⟨u, hu⟩)).mpr (Submodule.coe_mem _)⟩
  -- Transport `g` to the orthogonal sum `Q.restrict U ⊕ Q.restrict C`, where it preserves both
  -- summands and so is an orthogonal sum `f.1 ⊕ f.2`.
  let e := IsometryEquiv.prodRestrictOfIsCompl Q h horth
  let g' := specialOrthogonalToOrthogonal _ (e.specialOrthogonalGroupCongr.symm g)
  have hg' (x : U × C) :
      (g' : (U × C) ≃ₗ[R] U × C) x = e.symm ((g : M ≃ₗ[R] M) (x.1 + x.2)) := by
    simp [g', e]
  obtain ⟨f, hf⟩ := (mem_range_orthogonalGroupProd_iff _ _ (g := g')).mpr
    ⟨fun u ↦ by
      rw [hg', IsometryEquiv.prodRestrictOfIsCompl_symm_apply,
        Submodule.prodEquivOfIsCompl_symm_apply_snd_eq_zero]
      simpa using hgU u u.property,
    fun c ↦ by
      rw [hg', IsometryEquiv.prodRestrictOfIsCompl_symm_apply,
        Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero]
      simp [hgC c c.property]⟩
  -- The second summand `f.2` is the identity, since `g` fixes `C`.
  have hf₂ : f.2 = 1 := by
    ext c
    have := congrArg Prod.snd (congrArg (fun k : orthogonalGroup _ ↦ (k : (U × C) ≃ₗ[R] U × C)
      (0, c)) hf)
    simp only [orthogonalGroupProd_apply, hg', e,
      IsometryEquiv.prodRestrictOfIsCompl_symm_apply, ZeroMemClass.coe_zero, zero_add,
      hgC c c.property, Submodule.prodEquivOfIsCompl_symm_apply_right] at this
    simpa using this
  -- Hence `det f.1 = det g' = 1`.
  have hdet : LinearEquiv.det (f.1 : U ≃ₗ[R] U) = 1 := by
    have h1 := det_orthogonalGroupProd (Q.restrict U) (Q.restrict C) f
    rw [hf, hf₂, coe_specialOrthogonalToOrthogonal, det_coe_specialOrthogonalGroup,
      OneMemClass.coe_one, map_one, mul_one] at h1
    exact h1.symm
  refine ⟨⟨f.1, mem_specialOrthogonalGroup_iff.mpr ⟨f.1.property, hdet⟩⟩, ?_⟩
  apply e.specialOrthogonalGroupCongr.symm.injective
  apply specialOrthogonalToOrthogonal_injective
  simp only [specialOrthogonalGroupExtendOfIsCompl, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MonoidHom.inl_apply, e, MulEquiv.symm_apply_apply,
    specialOrthogonalToOrthogonal_specialOrthogonalGroupProd, map_one]
  exact (congrArg (orthogonalGroupProd _ _) (Prod.ext (Subtype.ext (by simp)) hf₂.symm)).trans hf

/-- **Special orthogonal groups of subspaces as pointwise fixers.** If `U` contains the polar
orthogonal complement of `C`, the special orthogonal transformations of `Q` fixing `C` pointwise
are exactly the extensions by the identity of `C` of the special orthogonal transformations of
`Q.restrict U`. -/
theorem range_specialOrthogonalGroupExtendOfIsCompl (h : IsCompl U C)
    (horth : ∀ u ∈ U, ∀ c ∈ C, polar Q u c = 0)
    (hU : LinearMap.BilinForm.orthogonal Q.polarBilin C ≤ U) :
    (specialOrthogonalGroupExtendOfIsCompl h horth).range =
      fixingSubgroup (specialOrthogonalGroup Q) (C : Set M) := by
  ext g
  rw [mem_range_specialOrthogonalGroupExtendOfIsCompl_iff, mem_fixingSubgroup_iff]
  refine ⟨fun hg ↦ hg.1, fun hgC ↦ ⟨hgC, fun u hu ↦ hU ?_⟩⟩
  -- Since `g` fixes `C` and preserves the polar form, it maps `U` into `C^⊥ ≤ U`.
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro c hc
  have hgc : (g : M ≃ₗ[R] M) c = c := hgC c hc
  rw [polarBilin_apply_apply, ← hgc,
    polar_apply_of_mem_orthogonalGroup (specialOrthogonalGroup_le_orthogonalGroup Q g.property),
    polar_comm]
  exact horth u hu c hc

/-- **Special orthogonal groups of subspaces as pointwise fixers.** If `M = U ⊕ C` with `U` the
polar orthogonal complement of `C`, then `SO(Q.restrict U)` is isomorphic to the subgroup of
`SO(Q)` fixing `C` pointwise, by extension by the identity of `C`. -/
def specialOrthogonalGroupEquivFixingSubgroup (h : IsCompl U C)
    (horth : ∀ u ∈ U, ∀ c ∈ C, polar Q u c = 0)
    (hU : LinearMap.BilinForm.orthogonal Q.polarBilin C ≤ U) :
    specialOrthogonalGroup (Q.restrict U) ≃*
      fixingSubgroup (specialOrthogonalGroup Q) (C : Set M) :=
  (MonoidHom.ofInjective (specialOrthogonalGroupExtendOfIsCompl_injective h horth)).trans
    (MulEquiv.subgroupCongr (range_specialOrthogonalGroupExtendOfIsCompl h horth hU))

/-- `specialOrthogonalGroupEquivFixingSubgroup` is extension by the identity of `C`. -/
@[simp]
theorem coe_specialOrthogonalGroupEquivFixingSubgroup_apply (h : IsCompl U C)
    (horth : ∀ u ∈ U, ∀ c ∈ C, polar Q u c = 0)
    (hU : LinearMap.BilinForm.orthogonal Q.polarBilin C ≤ U)
    (g : specialOrthogonalGroup (Q.restrict U)) :
    (specialOrthogonalGroupEquivFixingSubgroup h horth hU g : specialOrthogonalGroup Q) =
      specialOrthogonalGroupExtendOfIsCompl h horth g :=
  (rfl)

/-- The inverse of `specialOrthogonalGroupEquivFixingSubgroup` restricts to `U`. -/
@[simp]
theorem coe_specialOrthogonalGroupEquivFixingSubgroup_symm_apply (h : IsCompl U C)
    (horth : ∀ u ∈ U, ∀ c ∈ C, polar Q u c = 0)
    (hU : LinearMap.BilinForm.orthogonal Q.polarBilin C ≤ U)
    (g : fixingSubgroup (specialOrthogonalGroup Q) (C : Set M)) (u : U) :
    (((specialOrthogonalGroupEquivFixingSubgroup h horth hU).symm g : U ≃ₗ[R] U) u : M) =
      ((g : specialOrthogonalGroup Q) : M ≃ₗ[R] M) u := by
  conv_rhs => rw [← (specialOrthogonalGroupEquivFixingSubgroup h horth hU).apply_symm_apply g]
  rw [coe_specialOrthogonalGroupEquivFixingSubgroup_apply,
    specialOrthogonalGroupExtendOfIsCompl_apply_coe]

end

end QuadraticMap
