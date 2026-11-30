/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic

import Mathlib.Algebra.GroupWithZero.Action.Regular

/-!
# Isometries of quadratic maps

This file records general properties of quadratic-map isometries.

## Main results

* `QuadraticMap.Isometry.neg`: an isometry also preserves the negatives of the quadratic maps.
* `QuadraticMap.Isometry.polar_apply`: an isometry preserves polarization.
* `QuadraticMap.Isometry.associated_apply`: an isometry preserves the associated bilinear map.
* `QuadraticForm.isIsometry_polarBilin_of_forall_map_app`: a form-preserving linear map preserves
  the polar bilinear form.
* `QuadraticMap.IsometryEquiv.ext_on_range`: an isometric equivalence is determined by its values
  on a spanning family.
* `QuadraticMap.apply_eq_zero_of_apply_eq_smul`: an eigenvector of a form-preserving endomorphism
  whose eigenvalue does not square to `1` (in the sense of regularity of `μ² - 1`) is isotropic.
* `QuadraticMap.IsometryEquiv.polar_apply`: an isometric equivalence preserves polarization.
* `QuadraticMap.IsometryEquiv.polarBilin_compl₁₂`: an isometric equivalence pulls the polar
  bilinear form of the target back to that of the source.
* `QuadraticMap.Isometry.equivRestrictRange`,
  `QuadraticMap.Isometry.coe_equivRestrictRange_apply`,
  `QuadraticMap.Isometry.equivRestrictRange_symm_apply`: an injective isometry identifies its
  domain with the restriction of its target to its range.
* `QuadraticMap.IsometryEquiv.map_orthogonal_polarBilin`: an isometric equivalence maps polar
  orthogonal complements to polar orthogonal complements.
* `QuadraticMap.Isometry.equivalent_restrict_map`,
  `QuadraticMap.IsometryEquiv.equivalent_restrict_map`: an injective isometry identifies the
  restriction to a submodule with the restriction to its image.
* `QuadraticMap.IsometryEquiv.ofSubmodules`, `QuadraticMap.IsometryEquiv.restrictOfEq`,
  `QuadraticMap.IsometryEquiv.orthogonalRangeCompEquiv`: restricting an isometric equivalence to
  matching submodules, transporting restrictions along submodule equalities, and restricting to
  the orthogonal complements of transported embeddings.
* `QuadraticMap.IsometryEquiv.polarKernelEquiv`: an isometric equivalence restricts to an
  equivalence of the kernels of polarization against corresponding vectors.
* `QuadraticMap.IsometryEquiv.refl_apply`, `QuadraticMap.IsometryEquiv.refl_symm`,
  `QuadraticMap.IsometryEquiv.symm_symm`, `QuadraticMap.IsometryEquiv.trans_apply`, and
  `QuadraticMap.IsometryEquiv.symm_trans_apply`: basic evaluation and involution lemmas for
  isometric equivalences.
* `QuadraticMap.IsometryEquiv.ofEq`: the identity isometric equivalence between equal quadratic
  maps, with `QuadraticMap.IsometryEquiv.ofEq_apply`, `QuadraticMap.IsometryEquiv.ofEq_rfl` and
  `QuadraticMap.IsometryEquiv.ofEq_symm`.
* `QuadraticMap.IsometryEquiv.nondegenerate_iff`,
  `QuadraticMap.IsometryEquiv.nondegenerate_polarBilin_iff`: nondegeneracy of a quadratic map and of
  its polar bilinear form are invariant under isometry.
* `QuadraticMap.isometryEquivNeg`: if `u * u = -1`, multiplication by `u` is an isometry from
  `Q` to `-Q`.
* `QuadraticForm.equivalent_zero_iff_finrank_eq_zero`: a form is isometric to the canonical
  zero-dimensional form exactly when its space has dimension zero.
-/

public section

namespace TauCeti

open QuadraticMap

universe u v w

/-- Isometric equivalences that agree on a family spanning the source module are equal. -/
theorem _root_.QuadraticMap.IsometryEquiv.ext_on_range
    {R M N P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]
    {Q : QuadraticMap R M P} {Q' : QuadraticMap R N P} {ι : Sort*} {v : ι → M}
    {e f : Q.IsometryEquiv Q'} (hv : Submodule.span R (Set.range v) = ⊤)
    (h : ∀ i, e (v i) = f (v i)) : e = f := by
  have hlin : e.toLinearEquiv.toLinearMap = f.toLinearEquiv.toLinearMap :=
    LinearMap.ext_on_range hv h
  exact DFunLike.ext _ _ fun x ↦ DFunLike.congr_fun hlin x

/-- An isometry of quadratic maps, regarded as an isometry of their negatives. The underlying
linear map is unchanged. -/
def _root_.QuadraticMap.Isometry.neg {R M₁ M₂ N : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N] [Module R N] {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}
    (f : Q₁ →qᵢ Q₂) : (-Q₁) →qᵢ (-Q₂) where
  __ := f.toLinearMap
  map_app' x := by simp

/-- Negating both quadratic maps does not change the isometry on vectors. -/
@[simp]
theorem _root_.QuadraticMap.Isometry.neg_apply {R M₁ M₂ N : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N] [Module R N] {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}
    (f : Q₁ →qᵢ Q₂) (x : M₁) : f.neg x = f x :=
  (rfl)

/-- An isometry preserves the polarization of a quadratic map. -/
@[simp]
theorem _root_.QuadraticMap.Isometry.polar_apply {R : Type u} {M₁ : Type v} {M₂ : Type*}
    {N : Type w} [CommSemiring R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
    [Module R M₂] [AddCommGroup N] [Module R N] {Q₁ : QuadraticMap R M₁ N}
    {Q₂ : QuadraticMap R M₂ N} (f : Q₁ →qᵢ Q₂) (x y : M₁) :
    polar Q₂ (f x) (f y) = polar Q₁ x y := by
  simp only [QuadraticMap.polar, ← map_add f, QuadraticMap.Isometry.map_app]

/-- An isometry preserves the associated bilinear map of a quadratic map. -/
@[simp]
theorem _root_.QuadraticMap.Isometry.associated_apply {R : Type u} {M₁ : Type v} {M₂ : Type*}
    {N : Type w} [CommRing R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N] [Module R N] [Invertible (2 : Module.End R N)] {Q₁ : QuadraticMap R M₁ N}
    {Q₂ : QuadraticMap R M₂ N} (f : Q₁ →qᵢ Q₂) (x y : M₁) :
    associated Q₂ (f x) (f y) = associated Q₁ x y := by
  simp only [QuadraticMap.associated_apply, ← map_add f, QuadraticMap.Isometry.map_app]

/-- A linear map preserving a quadratic form is an isometry of its polar bilinear form. -/
theorem _root_.QuadraticForm.isIsometry_polarBilin_of_forall_map_app
    {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
    {Q : QuadraticForm R M} {f : Module.End R M} (hf : ∀ x, Q (f x) = Q x) :
    TauCeti.BilinForm.IsIsometry Q.polarBilin f := by
  apply TauCeti.BilinForm.isIsometry_iff.mpr
  intro x y
  have hp : polar Q (f x) (f y) = polar Q x y :=
    (⟨f, hf⟩ : Q →qᵢ Q).polar_apply x y
  simpa only [QuadraticMap.polarBilin_apply_apply] using hp

/-- An eigenvector of a form-preserving endomorphism is isotropic as soon as `μ² - 1` is a regular
scalar for its eigenvalue `μ`: from `f v = μ • v` and `Q (f v) = Q v` one gets `μ² • Q v = Q v`.
Over a field it suffices that `μ² ≠ 1`. -/
theorem _root_.QuadraticMap.apply_eq_zero_of_apply_eq_smul {R : Type u} {M : Type v}
    {N : Type w} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {Q : QuadraticMap R M N} {f : Module.End R M} (hf : ∀ x, Q (f x) = Q x) {μ : R}
    (hμ : IsSMulRegular N (μ * μ - 1)) {v : M} (hv : f v = μ • v) : Q v = 0 := by
  have h := hf v
  rw [hv, QuadraticMap.map_smul] at h
  exact hμ.right_eq_zero_of_smul (by rw [sub_smul, h, one_smul, sub_self])

/-- Viewing an isometric equivalence as an isometry preserves its underlying linear map. -/
@[simp]
theorem _root_.QuadraticMap.IsometryEquiv.toIsometry_toLinearMap
    {R : Type u} {M₁ : Type v} {M₂ : Type*} {N : Type w} [CommSemiring R]
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid N] [Module R N] {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}
    (e : Q₁.IsometryEquiv Q₂) :
    e.toIsometry.toLinearMap = e.toLinearMap :=
  rfl

/-- An isometric equivalence preserves the polarization of a quadratic map. -/
@[simp]
theorem _root_.QuadraticMap.IsometryEquiv.polar_apply {R : Type u} {M₁ : Type v} {M₂ : Type*}
    {N : Type w} [CommSemiring R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N] [Module R N] {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}
    (e : Q₁.IsometryEquiv Q₂) (x y : M₁) : polar Q₂ (e x) (e y) = polar Q₁ x y := by
  simpa using e.toIsometry.polar_apply x y

/-- An isometric equivalence pulls the polar bilinear form of the target back to the polar
bilinear form of the source. -/
theorem _root_.QuadraticMap.IsometryEquiv.polarBilin_compl₁₂ {R : Type u} {M₁ : Type v}
    {M₂ : Type*} {N : Type w} [CommRing R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
    [Module R M₂] [AddCommGroup N] [Module R N] {Q₁ : QuadraticMap R M₁ N}
    {Q₂ : QuadraticMap R M₂ N} (e : Q₁.IsometryEquiv Q₂) :
    (polarBilin Q₂).compl₁₂ (e.toLinearEquiv : M₁ →ₗ[R] M₂) e.toLinearEquiv = polarBilin Q₁ := by
  ext x y
  exact e.polar_apply x y

/-- An isometric equivalence maps the kernel of polarization against `x` onto the kernel of
polarization against its image. -/
@[simp]
theorem _root_.QuadraticMap.IsometryEquiv.map_polarKernel
    {R : Type u} {M₁ : Type v} {M₂ : Type*} {N : Type w} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N] [Module R N] {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}
    (e : Q₁.IsometryEquiv Q₂) (x : M₁) :
    (LinearMap.ker (Q₁.polarBilin x)).map e.toLinearMap =
      LinearMap.ker (Q₂.polarBilin (e x)) := by
  ext y
  simp only [Submodule.mem_map_equiv, LinearMap.mem_ker, polarBilin_apply_apply,
    IsometryEquiv.coe_symm_toLinearEquiv, IsometryEquiv.coe_toLinearEquiv]
  rw [← e.polar_apply x (e.symm y), e.apply_symm_apply]

/-- An isometric equivalence maps the polar orthogonal complement of a submodule onto the polar
orthogonal complement of its image. -/
theorem _root_.QuadraticMap.IsometryEquiv.map_orthogonal_polarBilin
    {R : Type u} {M₁ : Type v} {M₂ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂} (e : Q₁.IsometryEquiv Q₂)
    (W : Submodule R M₁) :
    (LinearMap.BilinForm.orthogonal Q₁.polarBilin W).map e.toLinearMap =
      LinearMap.BilinForm.orthogonal Q₂.polarBilin (W.map e.toLinearMap) := by
  ext y
  simp only [Submodule.mem_map_equiv, LinearMap.BilinForm.mem_orthogonal_iff,
    polarBilin_apply_apply, IsometryEquiv.coe_symm_toLinearEquiv,
    IsometryEquiv.coe_toLinearEquiv]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [← e.apply_symm_apply x, ← e.apply_symm_apply y, e.polar_apply]
    exact h _ hx
  · rw [← e.polar_apply, e.apply_symm_apply]
    exact h (e x) (by simpa using hx)

/-- An injective isometry `f` identifies the restriction of `Q₁` to a submodule `W` with the
restriction of `Q₂` to the image of `W`. -/
theorem _root_.QuadraticMap.Isometry.equivalent_restrict_map {R : Type u} {M₁ : Type v}
    {M₂ : Type*} {N : Type w} [CommSemiring R] [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid N] [Module R N] {Q₁ : QuadraticMap R M₁ N}
    {Q₂ : QuadraticMap R M₂ N} (f : Q₁ →qᵢ Q₂) (hf : Function.Injective f)
    (W : Submodule R M₁) :
    (Q₁.restrict W).Equivalent (Q₂.restrict (W.map f.toLinearMap)) :=
  ⟨{ toLinearEquiv := Submodule.equivMapOfInjective f.toLinearMap hf W
     map_app' w := f.map_app w }⟩

/-- An isometric equivalence `e` identifies the restriction of `Q₁` to a submodule `W` with the
restriction of `Q₂` to the image of `W`. -/
theorem _root_.QuadraticMap.IsometryEquiv.equivalent_restrict_map {R : Type u} {M₁ : Type v}
    {M₂ : Type*} {N : Type w} [CommSemiring R] [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid N] [Module R N] {Q₁ : QuadraticMap R M₁ N}
    {Q₂ : QuadraticMap R M₂ N} (e : Q₁.IsometryEquiv Q₂) (W : Submodule R M₁) :
    (Q₁.restrict W).Equivalent (Q₂.restrict (W.map e.toLinearMap)) :=
  e.toIsometry.equivalent_restrict_map e.injective W

/-- An injective isometry identifies its source with the restriction of its target to its range. -/
noncomputable def _root_.QuadraticMap.Isometry.equivRestrictRange {R : Type u} {M₁ : Type v}
    {M₂ : Type*} {N : Type w} [CommSemiring R] [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid N] [Module R N] {Q₁ : QuadraticMap R M₁ N}
    {Q₂ : QuadraticMap R M₂ N} (f : Q₁ →qᵢ Q₂) (hf : Function.Injective f) :
    Q₁.IsometryEquiv (Q₂.restrict (LinearMap.range f.toLinearMap)) where
  toLinearEquiv := LinearEquiv.ofInjective f.toLinearMap hf
  map_app' x := by
    rw [QuadraticMap.restrict_apply, LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
      LinearEquiv.ofInjective_apply, Isometry.coe_toLinearMap]
    exact f.map_app x

/-- The range equivalence `equivRestrictRange` acts as `f` on ambient vectors. -/
@[simp]
theorem _root_.QuadraticMap.Isometry.coe_equivRestrictRange_apply {R : Type u} {M₁ : Type v}
    {M₂ : Type*} {N : Type w} [CommSemiring R] [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid N] [Module R N] {Q₁ : QuadraticMap R M₁ N}
    {Q₂ : QuadraticMap R M₂ N} (f : Q₁ →qᵢ Q₂) (hf : Function.Injective f) (x : M₁) :
    (f.equivRestrictRange hf x : M₂) = f x :=
  LinearEquiv.ofInjective_apply (f := f.toLinearMap) (h := hf) x

/-- Applying the inverse of `equivRestrictRange` to a range element recovers its preimage. -/
@[simp]
theorem _root_.QuadraticMap.Isometry.equivRestrictRange_symm_apply {R : Type u} {M₁ : Type v}
    {M₂ : Type*} {N : Type w} [CommSemiring R] [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid N] [Module R N] {Q₁ : QuadraticMap R M₁ N}
    {Q₂ : QuadraticMap R M₂ N} (f : Q₁ →qᵢ Q₂) (hf : Function.Injective f) (x : M₁)
    (hx : f x ∈ LinearMap.range f.toLinearMap := ⟨x, rfl⟩) :
    (f.equivRestrictRange hf).symm ⟨f x, hx⟩ = x :=
  (f.equivRestrictRange hf).symm_apply_eq.mpr
    (Subtype.ext (f.coe_equivRestrictRange_apply hf x).symm)

/-- Restrict an isometric equivalence to submodules identified by `S₁.map e = S₂`. -/
def _root_.QuadraticMap.IsometryEquiv.ofSubmodules
    {R M₁ M₂ N : Type*} [CommSemiring R]
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid N] [Module R N]
    {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}
    (e : Q₁.IsometryEquiv Q₂) (S₁ : Submodule R M₁) (S₂ : Submodule R M₂)
    (h : S₁.map e.toLinearMap = S₂) :
    (Q₁.restrict S₁).IsometryEquiv (Q₂.restrict S₂) where
  toLinearEquiv := e.toLinearEquiv.ofSubmodules S₁ S₂ h
  map_app' u := by
    rw [QuadraticMap.restrict_apply, QuadraticMap.restrict_apply, LinearMap.toFun_eq_coe,
      LinearEquiv.coe_toLinearMap, e.toLinearEquiv.ofSubmodules_apply h u]
    exact e.map_app (u : M₁)

/-- The restricted isometric equivalence acts as `e` on underlying vectors. -/
@[simp]
theorem _root_.QuadraticMap.IsometryEquiv.coe_ofSubmodules_apply
    {R M₁ M₂ N : Type*} [CommSemiring R]
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid N] [Module R N]
    {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}
    (e : Q₁.IsometryEquiv Q₂) {S₁ : Submodule R M₁} {S₂ : Submodule R M₂}
    (h : S₁.map e.toLinearMap = S₂) (u : S₁) :
    ((e.ofSubmodules S₁ S₂ h u : S₂) : M₂) = e (u : M₁) :=
  e.toLinearEquiv.ofSubmodules_apply h u

/-- The inverse of the restricted isometric equivalence acts as `e.symm` on underlying vectors. -/
@[simp]
theorem _root_.QuadraticMap.IsometryEquiv.coe_ofSubmodules_symm_apply
    {R M₁ M₂ N : Type*} [CommSemiring R]
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    [AddCommMonoid N] [Module R N]
    {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}
    (e : Q₁.IsometryEquiv Q₂) {S₁ : Submodule R M₁} {S₂ : Submodule R M₂}
    (h : S₁.map e.toLinearMap = S₂) (u : S₂) :
    (((e.ofSubmodules S₁ S₂ h).symm u : S₁) : M₁) = e.symm (u : M₂) :=
  e.toLinearEquiv.ofSubmodules_symm_apply h u

/-- Transport the restriction of a quadratic map across an equality of submodules. -/
def _root_.QuadraticMap.IsometryEquiv.restrictOfEq
    {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (Q : QuadraticMap R M N)
    {S₁ S₂ : Submodule R M} (h : S₁ = S₂) :
    (Q.restrict S₁).IsometryEquiv (Q.restrict S₂) :=
  (IsometryEquiv.refl Q).ofSubmodules S₁ S₂ (by
    simp only [IsometryEquiv.refl, LinearEquiv.refl_toLinearMap, Submodule.map_id, h])

/-- Transporting a restriction across a submodule equality preserves ambient coordinates. -/
@[simp]
theorem _root_.QuadraticMap.IsometryEquiv.coe_restrictOfEq_apply
    {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (Q : QuadraticMap R M N)
    {S₁ S₂ : Submodule R M} (h : S₁ = S₂) (u : S₁) :
    ((IsometryEquiv.restrictOfEq Q h u : S₂) : M) = (u : M) :=
  (IsometryEquiv.refl Q).coe_ofSubmodules_apply _ u

/-- The inverse of `restrictOfEq` preserves ambient coordinates. -/
@[simp]
theorem _root_.QuadraticMap.IsometryEquiv.coe_restrictOfEq_symm_apply
    {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (Q : QuadraticMap R M N)
    {S₁ S₂ : Submodule R M} (h : S₁ = S₂) (u : S₂) :
    (((IsometryEquiv.restrictOfEq Q h).symm u : S₁) : M) = (u : M) :=
  ((congrArg Subtype.val ((IsometryEquiv.restrictOfEq Q h).apply_symm_apply u)).symm.trans
    (IsometryEquiv.coe_restrictOfEq_apply Q h _)).symm

/-- Transporting an isometry on both sides maps the orthogonal complement of its range by the
codomain equivalence. -/
theorem _root_.QuadraticMap.Isometry.map_orthogonal_comp_isometryEquiv
    {R M₁ M₂ M₁' M₂' : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₁'] [Module R M₁'] [AddCommGroup M₂'] [Module R M₂']
    {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
    {Q₁' : QuadraticForm R M₁'} {Q₂' : QuadraticForm R M₂'}
    (f : Q₁ →qᵢ Q₂) (e₁ : Q₁.IsometryEquiv Q₁') (e₂ : Q₂.IsometryEquiv Q₂') :
    (LinearMap.BilinForm.orthogonal Q₂.polarBilin (LinearMap.range f.toLinearMap)).map
        e₂.toLinearMap =
      LinearMap.BilinForm.orthogonal Q₂'.polarBilin
        (LinearMap.range (e₂.toIsometry.comp (f.comp e₁.symm.toIsometry)).toLinearMap) := by
  rw [Isometry.toLinearMap_comp, Isometry.toLinearMap_comp,
    IsometryEquiv.toIsometry_toLinearMap, IsometryEquiv.toIsometry_toLinearMap,
    LinearMap.range_comp, LinearEquiv.range_comp]
  exact e₂.map_orthogonal_polarBilin (LinearMap.range f.toLinearMap)

/-- Restrict an isometric equivalence `e₂ : Q₂ ≃qᵢ Q₂'` to an isometric equivalence between the
orthogonal complements of `range f` and of `range (e₂ ∘ f ∘ e₁⁻¹)`. -/
def _root_.QuadraticMap.IsometryEquiv.orthogonalRangeCompEquiv
    {R M₁ M₂ M₁' M₂' : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₁'] [Module R M₁'] [AddCommGroup M₂'] [Module R M₂']
    {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
    {Q₁' : QuadraticForm R M₁'} {Q₂' : QuadraticForm R M₂'}
    (e₂ : Q₂.IsometryEquiv Q₂') (f : Q₁ →qᵢ Q₂) (e₁ : Q₁.IsometryEquiv Q₁') :
    (Q₂.restrict
        (LinearMap.BilinForm.orthogonal Q₂.polarBilin
          (LinearMap.range f.toLinearMap))).IsometryEquiv
      (Q₂'.restrict
        (LinearMap.BilinForm.orthogonal Q₂'.polarBilin
          (LinearMap.range
            (e₂.toLinearMap ∘ₗ f.toLinearMap ∘ₗ e₁.symm.toLinearMap)))) :=
  e₂.ofSubmodules _ _ (f.map_orthogonal_comp_isometryEquiv e₁ e₂)

/-- Evaluation of `orthogonalRangeCompEquiv` on underlying vectors. -/
@[simp]
theorem _root_.QuadraticMap.IsometryEquiv.coe_orthogonalRangeCompEquiv_apply
    {R M₁ M₂ M₁' M₂' : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₁'] [Module R M₁'] [AddCommGroup M₂'] [Module R M₂']
    {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
    {Q₁' : QuadraticForm R M₁'} {Q₂' : QuadraticForm R M₂'}
    (e₂ : Q₂.IsometryEquiv Q₂') (f : Q₁ →qᵢ Q₂) (e₁ : Q₁.IsometryEquiv Q₁')
    (u : LinearMap.BilinForm.orthogonal Q₂.polarBilin (LinearMap.range f.toLinearMap)) :
    ((e₂.orthogonalRangeCompEquiv f e₁ u :
        LinearMap.BilinForm.orthogonal Q₂'.polarBilin
          (LinearMap.range
            (e₂.toLinearMap ∘ₗ f.toLinearMap ∘ₗ e₁.symm.toLinearMap))) :
        M₂') =
      e₂ (u : M₂) :=
  e₂.coe_ofSubmodules_apply (f.map_orthogonal_comp_isometryEquiv e₁ e₂) u

/-- Evaluation of the inverse of `orthogonalRangeCompEquiv` on underlying vectors. -/
@[simp]
theorem _root_.QuadraticMap.IsometryEquiv.coe_orthogonalRangeCompEquiv_symm_apply
    {R M₁ M₂ M₁' M₂' : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₁'] [Module R M₁'] [AddCommGroup M₂'] [Module R M₂']
    {Q₁ : QuadraticForm R M₁} {Q₂ : QuadraticForm R M₂}
    {Q₁' : QuadraticForm R M₁'} {Q₂' : QuadraticForm R M₂'}
    (e₂ : Q₂.IsometryEquiv Q₂') (f : Q₁ →qᵢ Q₂) (e₁ : Q₁.IsometryEquiv Q₁')
    (u : LinearMap.BilinForm.orthogonal Q₂'.polarBilin
      (LinearMap.range
        (e₂.toLinearMap ∘ₗ f.toLinearMap ∘ₗ e₁.symm.toLinearMap))) :
    (((e₂.orthogonalRangeCompEquiv f e₁).symm u :
        LinearMap.BilinForm.orthogonal Q₂.polarBilin (LinearMap.range f.toLinearMap)) : M₂) =
      e₂.symm (u : M₂') :=
  e₂.coe_ofSubmodules_symm_apply (f.map_orthogonal_comp_isometryEquiv e₁ e₂) u

/-- The restriction of an isometric equivalence to the kernels of polarization against
corresponding vectors. -/
def _root_.QuadraticMap.IsometryEquiv.polarKernelEquiv
    {R : Type u} {M₁ : Type v} {M₂ : Type*} {N : Type w} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N] [Module R N] {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}
    (e : Q₁.IsometryEquiv Q₂) (x : M₁) :
    LinearMap.ker (Q₁.polarBilin x) ≃ₗ[R] LinearMap.ker (Q₂.polarBilin (e x)) :=
  e.toLinearEquiv.ofSubmodules _ _ (e.map_polarKernel x)

/-- The equivalence between polar kernels acts through the original isometry. -/
@[simp]
theorem _root_.QuadraticMap.IsometryEquiv.coe_polarKernelEquiv_apply
    {R : Type u} {M₁ : Type v} {M₂ : Type*} {N : Type w} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N] [Module R N] {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}
    (e : Q₁.IsometryEquiv Q₂) (x : M₁) (y : LinearMap.ker (Q₁.polarBilin x)) :
    ((e.polarKernelEquiv x y : LinearMap.ker (Q₂.polarBilin (e x))) : M₂) = e y :=
  e.toLinearEquiv.ofSubmodules_apply (e.map_polarKernel x) y

/-- The inverse equivalence between polar kernels acts through the inverse isometry. -/
@[simp]
theorem _root_.QuadraticMap.IsometryEquiv.coe_polarKernelEquiv_symm_apply
    {R : Type u} {M₁ : Type v} {M₂ : Type*} {N : Type w} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N] [Module R N] {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}
    (e : Q₁.IsometryEquiv Q₂) (x : M₁) (y : LinearMap.ker (Q₂.polarBilin (e x))) :
    (((e.polarKernelEquiv x).symm y : LinearMap.ker (Q₁.polarBilin x)) : M₁) = e.symm y :=
  e.toLinearEquiv.ofSubmodules_symm_apply (e.map_polarKernel x) y

/-- The identity isometric equivalence acts as the identity on vectors. -/
@[simp]
theorem _root_.QuadraticMap.IsometryEquiv.refl_apply {R : Type u} {M : Type v} {N : Type w}
    [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (Q : QuadraticMap R M N) (x : M) :
    IsometryEquiv.refl Q x = x :=
  (rfl)

/-- The inverse of the identity isometric equivalence is itself. -/
@[simp]
theorem _root_.QuadraticMap.IsometryEquiv.refl_symm {R : Type u} {M : Type v} {N : Type w}
    [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (Q : QuadraticMap R M N) :
    (IsometryEquiv.refl Q).symm = IsometryEquiv.refl Q :=
  DFunLike.ext _ _ fun _ ↦ (rfl)

/-- Taking the inverse of an isometric equivalence twice recovers the original equivalence. -/
@[simp]
theorem _root_.QuadraticMap.IsometryEquiv.symm_symm {R : Type u} {M₁ : Type v} {M₂ : Type*}
    {N : Type w} [CommSemiring R] [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂]
    [Module R M₂] [AddCommMonoid N] [Module R N] {Q₁ : QuadraticMap R M₁ N}
    {Q₂ : QuadraticMap R M₂ N} (e : Q₁.IsometryEquiv Q₂) :
    e.symm.symm = e :=
  DFunLike.ext _ _ fun x ↦ e.symm.symm_apply_eq.mpr (e.symm_apply_apply x).symm

/-- The composition of two isometric equivalences acts by composing their underlying maps. -/
@[simp]
theorem _root_.QuadraticMap.IsometryEquiv.trans_apply {R : Type u} {M₁ : Type v} {M₂ : Type*}
    {M₃ : Type*} {N : Type w} [CommSemiring R] [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid M₃] [Module R M₃] [AddCommMonoid N]
    [Module R N] {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}
    {Q₃ : QuadraticMap R M₃ N} (f : Q₁.IsometryEquiv Q₂) (g : Q₂.IsometryEquiv Q₃) (x : M₁) :
    f.trans g x = g (f x) :=
  rfl

/-- Applying the inverse of a composition of isometric equivalences applies the inverses in
reverse order. -/
@[simp]
theorem _root_.QuadraticMap.IsometryEquiv.symm_trans_apply {R : Type u} {M₁ : Type v} {M₂ : Type*}
    {M₃ : Type*} {N : Type w} [CommSemiring R] [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid M₃] [Module R M₃] [AddCommMonoid N]
    [Module R N] {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}
    {Q₃ : QuadraticMap R M₃ N} (f : Q₁.IsometryEquiv Q₂) (g : Q₂.IsometryEquiv Q₃) (x : M₃) :
    (f.trans g).symm x = f.symm (g.symm x) :=
  rfl

/-- The isometry equivalence between equal quadratic maps: the identity of the underlying module.
-/
def _root_.QuadraticMap.IsometryEquiv.ofEq {R : Type u} {M : Type v} {N : Type w}
    [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    {Q₁ Q₂ : QuadraticMap R M N} (h : Q₁ = Q₂) : Q₁.IsometryEquiv Q₂ where
  toLinearEquiv := LinearEquiv.refl R M
  map_app' _ := by rw [h]; rfl

/-- `QuadraticMap.IsometryEquiv.ofEq` is the identity on the underlying module. -/
@[simp]
theorem _root_.QuadraticMap.IsometryEquiv.ofEq_apply {R : Type u} {M : Type v} {N : Type w}
    [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    {Q₁ Q₂ : QuadraticMap R M N} (h : Q₁ = Q₂) (m : M) : IsometryEquiv.ofEq h m = m :=
  (rfl)

/-- The isometry equivalence of a quadratic map with itself given by `rfl` is the identity. -/
@[simp]
theorem _root_.QuadraticMap.IsometryEquiv.ofEq_rfl {R : Type u} {M : Type v} {N : Type w}
    [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (Q : QuadraticMap R M N) : IsometryEquiv.ofEq (rfl : Q = Q) = IsometryEquiv.refl Q :=
  DFunLike.ext _ _ fun _ ↦ (rfl)

/-- The inverse of `QuadraticMap.IsometryEquiv.ofEq h` is `QuadraticMap.IsometryEquiv.ofEq` of
the reversed equality. -/
@[simp]
theorem _root_.QuadraticMap.IsometryEquiv.ofEq_symm {R : Type u} {M : Type v} {N : Type w}
    [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    {Q₁ Q₂ : QuadraticMap R M N} (h : Q₁ = Q₂) :
    (IsometryEquiv.ofEq h).symm = IsometryEquiv.ofEq h.symm :=
  DFunLike.ext _ _ fun _ ↦ (rfl)

/-- Nondegeneracy of a quadratic map is invariant under an isometric equivalence. -/
theorem _root_.QuadraticMap.IsometryEquiv.nondegenerate_iff
    {R : Type u} {M₁ : Type v} {M₂ : Type*} {N : Type w}
    [CommRing R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N] [Module R N]
    {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}
    (e : Q₁.IsometryEquiv Q₂) : Q₁.Nondegenerate ↔ Q₂.Nondegenerate := by
  -- This follows the proof of Mathlib's `QuadraticMap.IsometryEquiv.map_radical`
  -- (`Mathlib/LinearAlgebra/QuadraticForm/Radical.lean`), with the polar kernel for the radical.
  have hpolar : Q₁.polarBilin.ker.map e.toLinearMap = Q₂.polarBilin.ker := by
    ext
    simp [LinearMap.ext_iff, e.toEquiv.forall_congr_left]
  constructor
  · intro hQ₁
    have hradical := e.map_radical
    rw [hQ₁.radical_eq_bot, Submodule.map_bot] at hradical
    refine ⟨hradical.symm, ?_⟩
    rw [← hpolar]
    apply Cardinal.lift_le_one_iff.mp
    rw [e.toLinearEquiv.lift_rank_map_eq]
    exact Cardinal.lift_le_one_iff.mpr hQ₁.rank_rad_polar_le
  · intro hQ₂
    have hradical := e.symm.map_radical
    rw [hQ₂.radical_eq_bot, Submodule.map_bot] at hradical
    refine ⟨hradical.symm, ?_⟩
    apply Cardinal.lift_le_one_iff.mp
    rw [← e.toLinearEquiv.lift_rank_map_eq Q₁.polarBilin.ker, hpolar]
    exact Cardinal.lift_le_one_iff.mpr hQ₂.rank_rad_polar_le

/-- Nondegeneracy of the polar bilinear map is invariant under an isometric equivalence. -/
theorem _root_.QuadraticMap.IsometryEquiv.nondegenerate_polarBilin_iff
    {R : Type u} {M₁ : Type v} {M₂ : Type*} {N : Type w} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N] [Module R N]
    {Q₁ : QuadraticMap R M₁ N} {Q₂ : QuadraticMap R M₂ N}
    (e : Q₁.IsometryEquiv Q₂) :
    Q₁.polarBilin.Nondegenerate ↔ Q₂.polarBilin.Nondegenerate := by
  have hcongr :
      e.toLinearEquiv.arrowCongr (e.toLinearEquiv.arrowCongr (LinearEquiv.refl R N))
        Q₁.polarBilin = Q₂.polarBilin :=
    LinearMap.ext₂ fun x y ↦ by
      simp [polarBilin_apply_apply]
  rw [← hcongr, LinearMap.nondegenerate_congr_iff]

section Neg

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {Q Q' : QuadraticMap R M N} {u : R}

/-- If `u * u = -1`, multiplication by `u` is an isometry from `Q` to `Q' = -Q`, with inverse
multiplication by `-u`. -/
def _root_.QuadraticMap.isometryEquivNeg (h : Q' = -Q) (hu : u * u = -1) :
    Q.IsometryEquiv Q' where
  toLinearEquiv := LinearEquiv.smulOfUnit ⟨u, -u, by rw [mul_neg, hu, neg_neg],
    by rw [neg_mul, hu, neg_neg]⟩
  map_app' m := by
    simp [LinearEquiv.smulOfUnit, h, QuadraticMap.map_smul, hu]

/-- The isometry `QuadraticMap.isometryEquivNeg` multiplies each vector by `u`. -/
@[simp]
theorem _root_.QuadraticMap.isometryEquivNeg_apply (h : Q' = -Q) (hu : u * u = -1) (m : M) :
    QuadraticMap.isometryEquivNeg h hu m = u • m :=
  -- The parentheses keep the proof opaque, so the definition need not be exposed.
  (rfl)

/-- The inverse of `QuadraticMap.isometryEquivNeg` for `u` is the same construction for `-u`, in
the opposite direction. -/
theorem _root_.QuadraticMap.isometryEquivNeg_symm (h : Q' = -Q) (hu : u * u = -1) :
    (QuadraticMap.isometryEquivNeg h hu).symm =
      QuadraticMap.isometryEquivNeg (by rw [h, neg_neg]) (u := -u) (by rw [neg_mul_neg, hu]) := by
  dsimp only [IsometryEquiv.symm, QuadraticMap.isometryEquivNeg]
  congr 1
  exact LinearEquiv.ext fun _ ↦ rfl

/-- The inverse of `QuadraticMap.isometryEquivNeg` multiplies each vector by `-u`. -/
@[simp]
theorem _root_.QuadraticMap.isometryEquivNeg_symm_apply (h : Q' = -Q) (hu : u * u = -1) (m : M) :
    (QuadraticMap.isometryEquivNeg h hu).symm m = -(u • m) := by
  rw [QuadraticMap.isometryEquivNeg_symm, QuadraticMap.isometryEquivNeg_apply, neg_smul]

end Neg

/-- A quadratic form is isometric to the canonical zero-dimensional form exactly when
its underlying space has dimension zero. -/
@[simp]
theorem _root_.QuadraticForm.equivalent_zero_iff_finrank_eq_zero {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (Q : QuadraticForm K V) :
    Q.Equivalent (0 : QuadraticForm K (Fin 0 → K)) ↔ Module.finrank K V = 0 := by
  constructor
  · rintro ⟨e⟩
    simpa using e.toLinearEquiv.finrank_eq
  · intro h
    have := Module.finrank_zero_iff.mp h
    exact ⟨{ LinearEquiv.ofSubsingleton V (Fin 0 → K) with
      map_app' x := by rw [zero_apply, Subsingleton.elim x 0, map_zero] }⟩

end TauCeti
