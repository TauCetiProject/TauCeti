/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Bilinear
public import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Basic
import TauCeti.Algebra.CharP.Two
import TauCeti.LinearAlgebra.QuadraticForm.CharTwo

/-!
# The Heisenberg group of a quadratic form in characteristic two

The extension `E_B` of a bilinear map `B : W × W → C` (see
`TauCeti.GroupTheory.SpecificGroups.Heisenberg.Bilinear`) consists of the pairs `(t, w)` with
multiplication `(t, w) * (s, v) = (t + s + B w v, w + v)`. In characteristic two its squaring map is

`(t, w) * (t, w) = (B w w, 0)`,

so the group `E_B` together with its coefficient subgroup and its projection to `W` remembers the
quadratic map `q w = B w w`, whereas its commutator only remembers the polar form of `q`. This file
proves the converse: in characteristic two, and for scalar forms on a projective module, `E_B`
depends only on `q`, and the linear automorphisms of `W` that lift to automorphisms of `E_B` fixing
the coefficients are exactly the isometries of `q`.

Over the field with two elements and for `q` with nondegenerate polar form, `E_B` is an extraspecial
`2`-group `2^{1+2n}`, and the last statement is the classical description of the automorphisms of
such a group that centralize its centre: they induce on `W = E_B / Z(E_B)` exactly the orthogonal
group of the squaring form `q`. For instance, every element of the Conway group `Co₁`, acting on
the Leech lattice modulo two and preserving its quadratic form there, lifts to an automorphism of
the extraspecial group `2^{1+24}`.

The mechanism is a rescaling of the canonical section. For any quadratic map `Q : W → C`, in any
characteristic, `(t, w) ↦ (t + Q w, w)` is an equivalence of extensions from `E_B` to
`E_{B + polar Q}` (`LinearMap.BilinMap.addPolarBilinEquiv`), because the coboundary of `Q` is its
polar form. When `2` is invertible, `LinearMap.BilinMap.polarizationEquiv` is this rescaling for
`Q w = ½ B w w`. In characteristic two, two scalar bilinear forms on a projective module with the
same diagonal `q` differ by a polar form
(`LinearMap.BilinForm.toQuadraticMap_eq_iff_exists_add_polarBilin_eq`), so their extensions are
equivalent; and an isometry `e` of `q` with `q'` is an isometry of `B + polar Q` with `B'` for a
suitable `Q`, so it lifts to `(t, w) ↦ (t + Q w, e w)`.

## Main definitions

* `LinearMap.BilinMap.addPolarBilinEquiv`: the equivalence of extensions `E_B ≃ E_{B + polar Q}`,
  `(t, w) ↦ (t + Q w, w)`, for a quadratic map `Q`.

## Main results

* `LinearMap.BilinMap.toQuadraticMap_toAdd_right_map`: in characteristic two, a homomorphism
  `E_B → E_{B'}` that fixes the coefficients intertwines the diagonal quadratic maps.
* `LinearMap.BilinForm.nonempty_groupExtensionEquiv_iff_toQuadraticMap_eq`: in characteristic two,
  the extensions of two scalar bilinear forms on a projective module are equivalent exactly when
  the forms have the same diagonal quadratic form.
* `QuadraticMap.IsometryEquiv.exists_mulEquiv_extension`: in characteristic two, an
  isometry of the diagonal quadratic forms lifts to an isomorphism of the extensions that fixes
  the coefficients.
* `LinearMap.BilinForm.exists_mulAut_extension_iff_mem_orthogonalGroup`: in characteristic two, a
  linear automorphism `g` of `W` is induced by an automorphism of `E_B` fixing the coefficients
  exactly when `g` lies in the orthogonal group of `w ↦ B w w`.

## References

* M. Aschbacher, *Finite Group Theory*, 2nd ed., Cambridge Studies in Advanced Mathematics 10
  (2000), §23.
* D. L. Winter, *The automorphism group of an extraspecial `p`-group*, Rocky Mountain J. Math.
  **2** (1972), 159--168.
-/

public section

open Multiplicative TauCeti

attribute [local instance] trivialMulDistribMulAction

/-! ### Rescaling by a quadratic map -/

namespace LinearMap.BilinMap

variable {R W C : Type*} [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup C] [Module R C]
  (B : LinearMap.BilinMap R W C) (Q : QuadraticMap R W C)

/-- The factor sets of `B` and of `B + Q.polarBilin` differ by the coboundary of `w ↦ Q w`, which
is the polar form of `Q`. This is the compatibility needed to rescale the canonical section of the
extension of `B` by `Q`. -/
theorem bilinearFactorSet_mul_ofAdd_map_mul (w v : Multiplicative W) :
    B.bilinearFactorSet (w, v) * ofAdd (Q (w * v).toAdd) =
      (B + Q.polarBilin).bilinearFactorSet (w, v) *
        (ofAdd (Q v.toAdd) * ofAdd (Q w.toAdd)) := by
  apply toAdd.injective
  simp only [bilinearFactorSet_apply, toAdd_mul, toAdd_ofAdd, LinearMap.add_apply,
    QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
  abel

/-- **Changing the bilinear form by a polar form**: the equivalence of extensions
`E_B ≃ E_{B + polar Q}`, `(t, w) ↦ (t + Q w, w)`, rescaling the canonical section by the quadratic
map `Q`. It fixes the coefficient group and the projection to `W` by construction. -/
def addPolarBilinEquiv :
    B.bilinearFactorSet.groupExtension.Equiv
      (B + Q.polarBilin).bilinearFactorSet.groupExtension :=
  FactorSet.rescaleEquiv _ _ (fun w ↦ ofAdd (Q w.toAdd)) (bilinearFactorSet_mul_ofAdd_map_mul B Q)

@[simp]
theorem addPolarBilinEquiv_apply (p : B.bilinearFactorSet.Extension) :
    addPolarBilinEquiv B Q p = ⟨p.left * ofAdd (Q p.right.toAdd), p.right⟩ :=
  FactorSet.rescaleEquiv_apply _ _ _ _ p

@[simp]
theorem addPolarBilinEquiv_symm_apply (p : (B + Q.polarBilin).bilinearFactorSet.Extension) :
    (addPolarBilinEquiv B Q).symm p = ⟨p.left * (ofAdd (Q p.right.toAdd))⁻¹, p.right⟩ :=
  FactorSet.rescaleEquiv_symm_apply _ _ _ _ p

end LinearMap.BilinMap

/-! ### The squaring map in characteristic two -/

namespace LinearMap.BilinMap

open HeisenbergGroup.Bilinear

variable {R W W' C : Type*} [CommSemiring R] [CharP R 2] [AddCommGroup W] [Module R W]
  [AddCommGroup W'] [Module R W'] [AddCommGroup C] [Module R C]
  {B : LinearMap.BilinMap R W C} {B' : LinearMap.BilinMap R W' C}

/-- In characteristic two, a homomorphism `E_B → E_{B'}` that fixes the coefficients intertwines
the diagonal quadratic maps `w ↦ B w w` and `w ↦ B' w w`: the square of `(t, w)` is the coefficient
`B w w`, and a homomorphism commutes with squaring. -/
theorem toQuadraticMap_toAdd_right_map {F : Type*}
    [FunLike F B.bilinearFactorSet.Extension B'.bilinearFactorSet.Extension]
    [MonoidHomClass F B.bilinearFactorSet.Extension B'.bilinearFactorSet.Extension] (φ : F)
    (hφ : ∀ c, φ (FactorSet.inl _ c) = FactorSet.inl _ c) (p : B.bilinearFactorSet.Extension) :
    B'.toQuadraticMap (φ p).right.toAdd = B.toQuadraticMap p.right.toAdd := by
  have hsq : p * p = FactorSet.inl _ (ofAdd (B p.right.toAdd p.right.toAdd)) := by
    refine FactorSet.Extension.ext (toAdd.injective ?_) (toAdd.injective ?_)
    · rw [bilinearExtension_toAdd_mul_left, add_self_eq_zero_of_charTwo R, zero_add,
        FactorSet.inl_left, toAdd_ofAdd]
    · rw [FactorSet.Extension.mul_right, toAdd_mul, add_self_eq_zero_of_charTwo R,
        FactorSet.inl_right, toAdd_one]
  have h : (φ p * φ p).left.toAdd = B p.right.toAdd p.right.toAdd := by
    rw [← map_mul, hsq, hφ, FactorSet.inl_left, toAdd_ofAdd]
  rw [bilinearExtension_toAdd_mul_left, add_self_eq_zero_of_charTwo R, zero_add] at h
  rw [toQuadraticMap_apply, toQuadraticMap_apply, h]

end LinearMap.BilinMap

namespace GroupExtension.Equiv

variable {R W C : Type*} [CommSemiring R] [CharP R 2] [AddCommGroup W] [Module R W]
  [AddCommGroup C] [Module R C] {B B' : LinearMap.BilinMap R W C}

/-- In characteristic two, equivalent extensions come from bilinear maps with the same diagonal
quadratic map. -/
theorem toQuadraticMap_eq
    (F : B.bilinearFactorSet.groupExtension.Equiv B'.bilinearFactorSet.groupExtension) :
    B.toQuadraticMap = B'.toQuadraticMap := by
  ext w
  have h := LinearMap.BilinMap.toQuadraticMap_toAdd_right_map F
    (fun c ↦ by simpa only [FactorSet.groupExtension_inl] using F.map_inl c) ⟨1, ofAdd w⟩
  have hr : (F ⟨1, ofAdd w⟩).right = ofAdd w := by
    simpa only [FactorSet.groupExtension_rightHom, FactorSet.rightHom_apply] using
      F.rightHom_map ⟨1, ofAdd w⟩
  simpa only [hr, toAdd_ofAdd] using h.symm

end GroupExtension.Equiv

/-! ### Dependence on the quadratic form, and lifting isometries -/

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

variable {R W : Type*} [CommRing R] [CharP R 2] [AddCommGroup W] [Module R W]
  [Module.Projective R W]

/-- **The extension depends only on the quadratic form**: in characteristic two, the extensions of
two scalar bilinear forms on a projective module are equivalent exactly when the forms have the
same diagonal quadratic form `w ↦ B w w`. -/
theorem nonempty_groupExtensionEquiv_iff_toQuadraticMap_eq {B B' : BilinForm R W} :
    Nonempty (B.bilinearFactorSet.groupExtension.Equiv B'.bilinearFactorSet.groupExtension) ↔
      B.toQuadraticMap = B'.toQuadraticMap := by
  refine ⟨fun ⟨F⟩ ↦ F.toQuadraticMap_eq, fun h ↦ ?_⟩
  obtain ⟨Q, rfl⟩ := toQuadraticMap_eq_iff_exists_add_polarBilin_eq.mp h
  exact ⟨BilinMap.addPolarBilinEquiv B Q⟩

end LinearMap.BilinForm

namespace QuadraticMap.IsometryEquiv

open LinearMap (BilinForm BilinMap)

variable {R W W' : Type*} [CommRing R] [CharP R 2] [AddCommGroup W] [Module R W]
  [Module.Projective R W] [AddCommGroup W'] [Module R W']

/-- **Isometries of the quadratic form lift**: in characteristic two, an isometry `e` between the
diagonal quadratic forms of two scalar bilinear forms, the first on a projective module, is induced
by an isomorphism of their extensions that fixes the coefficients. The isomorphism is
`(t, w) ↦ (t + Q w, e w)` for a quadratic form `Q` whose polar form is the defect of `e` as an
isometry of the bilinear forms. -/
theorem exists_mulEquiv_extension {B : BilinForm R W} {B' : BilinForm R W'}
    (e : B.toQuadraticMap.IsometryEquiv B'.toQuadraticMap) :
    ∃ φ : B.bilinearFactorSet.Extension ≃* B'.bilinearFactorSet.Extension,
      (∀ c, φ (FactorSet.inl _ c) = FactorSet.inl _ c) ∧
        ∀ p, (φ p).right = ofAdd (e p.right.toAdd) := by
  have h : B.toQuadraticMap =
      BilinMap.toQuadraticMap (B'.compl₁₂ (e : W →ₗ[R] W') (e : W →ₗ[R] W')) :=
    QuadraticMap.ext fun w ↦ (e.map_app w).symm
  obtain ⟨Q, hQ⟩ := BilinForm.toQuadraticMap_eq_iff_exists_add_polarBilin_eq.mp h
  let f : (B + Q.polarBilin).IsometryEquiv B' :=
    { (e : W ≃ₗ[R] W') with map_app' := fun w v ↦ (LinearMap.congr_fun₂ hQ w v).symm }
  -- The linear equivalence underlying `f` is that of `e`, by the definition of `f`.
  have hf (w : W) : f w = e w := rfl
  refine ⟨(BilinMap.addPolarBilinEquiv B Q).toMulEquiv.trans f.extensionCongr, fun c ↦ ?_,
    fun p ↦ ?_⟩
  · have hc := (BilinMap.addPolarBilinEquiv B Q).map_inl c
    simp only [FactorSet.groupExtension_inl] at hc
    simp [hc, f.extensionCongr_inl]
  · simp [hf]

end QuadraticMap.IsometryEquiv

namespace LinearMap.BilinForm

open LinearMap (BilinForm)

variable {R W : Type*} [CommRing R] [CharP R 2] [AddCommGroup W] [Module R W]
  [Module.Projective R W]

/-- **The automorphisms fixing the coefficients induce the orthogonal group**: in characteristic
two, for a scalar bilinear form `B` on a projective module, a linear automorphism `g` is induced by
an automorphism of the extension of `B` that fixes the coefficients exactly when `g` preserves the
diagonal quadratic form `w ↦ B w w`. -/
theorem exists_mulAut_extension_iff_mem_orthogonalGroup (B : BilinForm R W) (g : W ≃ₗ[R] W) :
    (∃ φ : MulAut B.bilinearFactorSet.Extension,
        (∀ c, φ (FactorSet.inl _ c) = FactorSet.inl _ c) ∧
          ∀ p, (φ p).right = ofAdd (g p.right.toAdd)) ↔
      g ∈ QuadraticMap.orthogonalGroup B.toQuadraticMap := by
  refine ⟨fun ⟨φ, hinl, hright⟩ ↦ QuadraticMap.mem_orthogonalGroup_iff.mpr fun w ↦ ?_,
    fun hg ↦ ?_⟩
  · simpa only [hright, toAdd_ofAdd] using
      BilinMap.toQuadraticMap_toAdd_right_map φ hinl ⟨1, ofAdd w⟩
  · exact QuadraticMap.IsometryEquiv.exists_mulEquiv_extension (B := B) (B' := B)
      { g with map_app' := QuadraticMap.mem_orthogonalGroup_iff.mp hg }

end LinearMap.BilinForm
