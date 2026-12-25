/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import TauCeti.Algebra.Homology.HomologicalComplex.Biprod
public import TauCeti.Algebra.Homology.HomotopyCategory.Coproduct
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import TauCeti.Algebra.Homology.Contractible
import TauCeti.CategoryTheory.Linear.Biproduct

/-!
# Maps out of the mapping cone of an identity

A map of cochain complexes from the mapping cone of the identity of `K` to `Y` is the same as a
cochain of degree `-1` from `K` to `Y`: the map which corresponds to the cochain `α` is `α` on
`mappingCone.inl` and `δ α` on `mappingCone.inr`. Through the shift, a map from the mapping cone of
the identity of `M⟦a⟧` to `Y` is the same as a cochain of degree `-1 - a` from `M` to `Y`. The cones
of identities are thus contractible complexes which represent cochains, without any cocycle
condition.

Adding finitely many such cones to a complex `X` does not change its homotopy type, and adds freely
chosen cochains to the maps out of `X`. In this way a map of complexes `X ⟶ Y` together with
cochains into `Y` is a single map of complexes out of a complex homotopy equivalent to `X`. This is
how higher homotopies into `Y` become maps in the comparison of the category of complexes, localized
at the homotopy equivalences, with its differential graded nerve.

## Main definitions

* `CochainComplex.mappingCone.idHomAddEquiv`: the additive bijection between the maps
  `mappingCone (𝟙 K) ⟶ Y` and the cochains of degree `-1` from `K` to `Y`.
* `CochainComplex.mappingCone.idShiftHomAddEquiv`: the additive bijection between the maps
  `mappingCone (𝟙 (M⟦a⟧)) ⟶ Y` and the cochains of degree `n` from `M` to `Y`, for `n + a = -1`.
* `CochainComplex.biprodIdCones X M a`: the direct sum of `X` and of the mapping cones of the
  identities of the complexes `(M j)⟦a j⟧`, for a finite family.
* `CochainComplex.biprodIdCones.homotopyEquiv`: the inclusion of `X` in `biprodIdCones X M a` is a
  homotopy equivalence.
* `CochainComplex.biprodIdCones.homAddEquiv`: the additive bijection between the maps
  `biprodIdCones X M a ⟶ Y` and the pairs of a map `X ⟶ Y` and of a family of cochains of degree
  `n j` from `M j` to `Y`, for `n j + a j = -1`.

The three bijections are natural in `Y`: see `CochainComplex.mappingCone.idHomAddEquiv_comp`,
`CochainComplex.mappingCone.idShiftHomAddEquiv_comp` and
`CochainComplex.biprodIdCones.homAddEquiv_comp`.

## References

* J. Lurie, *Higher Algebra*, Proposition 1.3.4.5.
-/

public section

noncomputable section

open CategoryTheory Limits

universe v u

namespace CochainComplex

open HomologicalComplex HomComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace mappingCone

section Id

variable {K Y Z : CochainComplex C ℤ} [HasHomotopyCofiber (𝟙 K)]

variable (K Y) in
/-- The maps of complexes from the mapping cone of the identity of `K` to `Y` are the cochains of
degree `-1` from `K` to `Y`. A map `φ` goes to `inl` followed by `φ`, and a cochain `α` comes from
the map `desc` given by `α` and by the map of complexes with cochain `δ α`. -/
def idHomAddEquiv : (mappingCone (𝟙 K) ⟶ Y) ≃+ Cochain K Y (-1) where
  toFun φ := (inl (𝟙 K)).comp (Cochain.ofHom φ) (add_zero _)
  invFun α := desc (𝟙 K) α (Cocycle.homOf (.mk (δ (-1) 0 α) 1 (zero_add 1) (δ_δ _ _ _ _)))
    (by simp)
  left_inv φ := by
    apply Cochain.ofHom_injective
    simp [ext_cochain_from_iff _ _ _ (neg_add_cancel 1)]
  right_inv α := by simp
  map_add' φ ψ := by simp

@[simp]
lemma idHomAddEquiv_apply (φ : mappingCone (𝟙 K) ⟶ Y) :
    idHomAddEquiv K Y φ = (inl (𝟙 K)).comp (Cochain.ofHom φ) (add_zero _) :=
  (rfl)

@[simp]
lemma idHomAddEquiv_symm_apply (α : Cochain K Y (-1)) :
    (idHomAddEquiv K Y).symm α =
      desc (𝟙 K) α (Cocycle.homOf (.mk (δ (-1) 0 α) 1 (zero_add 1) (δ_δ _ _ _ _))) (by simp) :=
  (rfl)

/-- The bijection `idHomAddEquiv` is natural in the target. -/
lemma idHomAddEquiv_comp (φ : mappingCone (𝟙 K) ⟶ Y) (g : Y ⟶ Z) :
    idHomAddEquiv K Z (φ ≫ g) = (idHomAddEquiv K Y φ).comp (Cochain.ofHom g) (add_zero _) := by
  simp

/-- The inverse of the bijection `idHomAddEquiv` is natural in the target. -/
@[reassoc]
lemma idHomAddEquiv_symm_comp (α : Cochain K Y (-1)) (g : Y ⟶ Z) :
    (idHomAddEquiv K Y).symm α ≫ g =
      (idHomAddEquiv K Z).symm (α.comp (Cochain.ofHom g) (add_zero _)) := by
  rw [AddEquiv.eq_symm_apply, idHomAddEquiv_comp, AddEquiv.apply_symm_apply]

end Id

section Shift

variable {M Y Z : CochainComplex C ℤ} {n a : ℤ} [HasHomotopyCofiber (𝟙 (M⟦a⟧))]

variable (M Y n a) in
/-- For `n + a = -1`, the maps of complexes from the mapping cone of the identity of `M⟦a⟧` to `Y`
are the cochains of degree `n` from `M` to `Y`. A map `φ` goes to the cochain `inl` followed by `φ`,
moved through the shift by the inverse of `Cochain.leftShiftAddEquiv`. -/
def idShiftHomAddEquiv (h : n + a = -1) :
    (mappingCone (𝟙 (M⟦a⟧)) ⟶ Y) ≃+ Cochain M Y n :=
  (idHomAddEquiv (M⟦a⟧) Y).trans (Cochain.leftShiftAddEquiv M Y n a (-1) h).symm

@[simp]
lemma idShiftHomAddEquiv_apply (h : n + a = -1) (φ : mappingCone (𝟙 (M⟦a⟧)) ⟶ Y) :
    idShiftHomAddEquiv M Y n a h φ =
      ((inl (𝟙 (M⟦a⟧))).comp (Cochain.ofHom φ) (add_zero _)).leftUnshift n h :=
  (rfl)

@[simp]
lemma idShiftHomAddEquiv_symm_apply (h : n + a = -1) (α : Cochain M Y n) :
    (idShiftHomAddEquiv M Y n a h).symm α =
      (idHomAddEquiv (M⟦a⟧) Y).symm (α.leftShift a (-1) h) :=
  (rfl)

/-- The bijection `idShiftHomAddEquiv` is natural in the target. -/
lemma idShiftHomAddEquiv_comp (h : n + a = -1) (φ : mappingCone (𝟙 (M⟦a⟧)) ⟶ Y) (g : Y ⟶ Z) :
    idShiftHomAddEquiv M Z n a h (φ ≫ g) =
      (idShiftHomAddEquiv M Y n a h φ).comp (Cochain.ofHom g) (add_zero _) := by
  rw [← (Cochain.leftShiftAddEquiv M Z n a (-1) h).injective.eq_iff]
  simp

/-- The inverse of the bijection `idShiftHomAddEquiv` is natural in the target. -/
@[reassoc]
lemma idShiftHomAddEquiv_symm_comp (h : n + a = -1) (α : Cochain M Y n) (g : Y ⟶ Z) :
    (idShiftHomAddEquiv M Y n a h).symm α ≫ g =
      (idShiftHomAddEquiv M Z n a h).symm (α.comp (Cochain.ofHom g) (add_zero _)) := by
  rw [AddEquiv.eq_symm_apply, idShiftHomAddEquiv_comp, AddEquiv.apply_symm_apply]

end Shift

end mappingCone

section BiprodIdCones

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable [HasFiniteBiproducts C] {J : Type*} [Finite J]

/-- The direct sum of a complex `X` and of the mapping cones of the identities of the complexes
`(M j)⟦a j⟧`, for a finite family of complexes `M j` and of integers `a j`. -/
abbrev biprodIdCones (X : CochainComplex C ℤ) (M : J → CochainComplex C ℤ) (a : J → ℤ) :
    CochainComplex C ℤ :=
  X ⊞ ⨁ fun j => mappingCone (𝟙 ((M j)⟦a j⟧))

namespace biprodIdCones

variable (X : CochainComplex C ℤ) (M : J → CochainComplex C ℤ) (a : J → ℤ)

/-- The inclusion of `X` in the direct sum of `X` and of finitely many mapping cones of identities
is a homotopy equivalence, with homotopy inverse the projection. -/
def homotopyEquiv : HomotopyEquiv X (biprodIdCones X M a) :=
  Homotopy.biprodInl (nonempty_homotopy_id_zero_biproduct _
    fun _ => ⟨mappingCone.homotopyToZeroOfId _⟩).some

@[simp]
lemma homotopyEquiv_hom : (homotopyEquiv X M a).hom = biprod.inl := by
  simp [homotopyEquiv]

@[simp]
lemma homotopyEquiv_inv : (homotopyEquiv X M a).inv = biprod.fst := by
  simp [homotopyEquiv]

variable (Y : CochainComplex C ℤ) {n : J → ℤ} (h : ∀ j, n j + a j = -1)

/-- For `n j + a j = -1`, the maps of complexes from the direct sum of `X` and of the mapping cones
of the identities of the `(M j)⟦a j⟧` to `Y` are the pairs of a map of complexes from `X` to `Y` and
of a family of cochains of degree `n j` from `M j` to `Y`. -/
def homAddEquiv : (biprodIdCones X M a ⟶ Y) ≃+ (X ⟶ Y) × ∀ j, Cochain (M j) Y (n j) :=
  (TauCeti.homBiprodLinearEquiv ℤ Y X _).toAddEquiv.trans
    (AddEquiv.prodCongr (.refl _) ((TauCeti.homBiproductLinearEquiv ℤ _ Y).toAddEquiv.trans
      (AddEquiv.piCongrRight fun j => mappingCone.idShiftHomAddEquiv (M j) Y (n j) (a j) (h j))))

variable {X M a Y}

@[simp]
lemma homAddEquiv_apply_fst (φ : biprodIdCones X M a ⟶ Y) :
    (homAddEquiv X M a Y h φ).1 = biprod.inl ≫ φ := by
  simp [homAddEquiv, AddEquiv.prodCongr]

@[simp]
lemma homAddEquiv_apply_snd (φ : biprodIdCones X M a ⟶ Y) (j : J) :
    (homAddEquiv X M a Y h φ).2 j =
      mappingCone.idShiftHomAddEquiv (M j) Y (n j) (a j) (h j)
        (biproduct.ι (fun j => mappingCone (𝟙 ((M j)⟦a j⟧))) j ≫ biprod.inr ≫ φ) := by
  simp [homAddEquiv, AddEquiv.prodCongr]

@[simp]
lemma homAddEquiv_symm_apply (f : (X ⟶ Y) × ∀ j, Cochain (M j) Y (n j)) :
    (homAddEquiv X M a Y h).symm f = biprod.desc f.1 (biproduct.desc fun j =>
      (mappingCone.idShiftHomAddEquiv (M j) Y (n j) (a j) (h j)).symm (f.2 j)) := by
  rw [AddEquiv.symm_apply_eq]
  exact Prod.ext (by simp) (funext fun j => by simp)

/-- The bijection `homAddEquiv` is natural in the target. -/
lemma homAddEquiv_comp {Z : CochainComplex C ℤ} (φ : biprodIdCones X M a ⟶ Y) (g : Y ⟶ Z) :
    homAddEquiv X M a Z h (φ ≫ g) = ((homAddEquiv X M a Y h φ).1 ≫ g,
      fun j => ((homAddEquiv X M a Y h φ).2 j).comp (Cochain.ofHom g) (add_zero _)) := by
  refine Prod.ext (by simp) (funext fun j => ?_)
  simp only [homAddEquiv_apply_snd, ← mappingCone.idShiftHomAddEquiv_comp, Category.assoc]

/-- The inverse of the bijection `homAddEquiv` is natural in the target. -/
@[reassoc]
lemma homAddEquiv_symm_comp {Z : CochainComplex C ℤ}
    (f : (X ⟶ Y) × ∀ j, Cochain (M j) Y (n j)) (g : Y ⟶ Z) :
    (homAddEquiv X M a Y h).symm f ≫ g = (homAddEquiv X M a Z h).symm
      (f.1 ≫ g, fun j => (f.2 j).comp (Cochain.ofHom g) (add_zero _)) := by
  rw [AddEquiv.eq_symm_apply, homAddEquiv_comp, AddEquiv.apply_symm_apply]

end biprodIdCones

end BiprodIdCones

end CochainComplex
