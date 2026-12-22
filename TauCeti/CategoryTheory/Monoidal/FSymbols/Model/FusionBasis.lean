/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Extraction
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Linear

/-!
# The standard fusion basis of the F-symbol model

The simple objects of the model `TauCeti.FSymbols.Model P` carry a canonical fusion basis: the
tensor unit is `simple u` itself, and `simple a ⊗ simple b ⟶ simple c` has the basis of coordinate
vectors indexed by the fusion channels `Fin N_{ab}^c` (`TauCeti.FSymbols.Model.simpleTensorBasis`).

In these bases the left family `(φ^{ab→e}_i ▷ c) ≫ φ^{ec→d}_j` and the right family
`(a ◁ φ^{bc→f}_k) ≫ φ^{af→d}_l` are again coordinate vectors, of the corresponding basis vectors
of `(a ⊗ b) ⊗ c` and `a ⊗ (b ⊗ c)`. Since the inverse associator of the model has the entries of
`F`, the left family is the right family transported across the associator with coefficients
`F^{abc}_d`. This composite rule holds for pre-F-symbols, without the pentagon. For F-symbols it
says, by uniqueness of extracted F-symbols, that extracting F-symbols from the model in its
standard fusion basis returns the F-symbols the model was built from.

## Main definitions

* `TauCeti.FSymbols.standardFusionBasis`: the standard fusion basis of the simple objects of the
  model of F-symbols.

## Main results

* `TauCeti.FSymbols.Model.simpleTensorBasis_whiskerRight_comp_simpleTensorBasis`: the composite
  rule `L_x = α ≫ Σ_y F^{abc}_d[x, y] • R_y` for the standard bases of the model of pre-F-symbols.
* `TauCeti.FSymbols.standardFusionBasis_fSymbols`: extracting F-symbols from the model of `P` in
  its standard fusion basis returns `P`.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.1, eq. (177), for the F-matrix in a fusion basis, and §E.7.2, (259)–(261), for
  the model category.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

namespace TauCeti.FSymbols

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommRing R] {N : FusionRules ι}

namespace Model

variable {P : PreFSymbols R N}

/-- The entries of a standard fusion vector. -/
private theorem simpleTensorBasis_apply_default (a b c : ι) (i : Fin (N.N a b c))
    (w : (simple P a ⊗ simple P b).basis c) :
    simpleTensorBasis (P := P) a b c i c w default =
      if w = ⟨a, b, default, default, i⟩ then 1 else 0 := by
  have h := congrFun (homSimpleEquiv_simpleTensorBasis (P := P) a b c i) w
  rwa [homSimpleEquiv_apply, simpleTensorIndexEquiv_apply, Pi.single_apply] at h

/-- The standard left composite `(φ^{ab→e}_i ▷ c) ≫ φ^{ec→d}_j` is the coordinate vector of the
basis vector `((a, b, i), c, j)` of `(simple a ⊗ simple b) ⊗ simple c` in grade `d`. -/
theorem homSimpleEquiv_simpleTensorBasis_whiskerRight_comp (a b c d e : ι)
    (i : Fin (N.N a b e)) (j : Fin (N.N e c d)) :
    homSimpleEquiv _ d ((simpleTensorBasis a b e i ▷ simple P c) ≫ simpleTensorBasis e c d j) =
      Pi.single (⟨e, c, ⟨a, b, default, default, i⟩, default, j⟩ :
        ((simple P a ⊗ simple P b) ⊗ simple P c).basis d) 1 := by
  ext v
  rcases v with ⟨e', c', ⟨a', b', x, y, i'⟩, z, j'⟩
  obtain rfl := eq_of_simple_basis x
  obtain rfl := eq_of_simple_basis y
  obtain rfl := eq_of_simple_basis z
  obtain rfl : x = default := Subsingleton.elim _ _
  obtain rfl : y = default := Subsingleton.elim _ _
  obtain rfl : z = default := Subsingleton.elim _ _
  simp only [homSimpleEquiv_apply, comp_apply, Matrix.mul_apply, simpleTensorBasis_apply_default,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [whiskerRight_entry_delta (simpleTensorBasis a' b' e i) (simple P c') e' c' e c' d
    ⟨a', b', default, default, i'⟩ default default default j' j]
  by_cases he : e' = e
  · subst he
    by_cases hi : i' = i <;> by_cases hj : j' = j <;>
      simp [simpleTensorBasis_apply_default, hi, hj]
  · simp [he]

/-- The standard right composite `(a ◁ φ^{bc→f}_k) ≫ φ^{af→d}_l` is the coordinate vector of the
basis vector `(a, (b, c, k), l)` of `simple a ⊗ (simple b ⊗ simple c)` in grade `d`. -/
theorem homSimpleEquiv_whiskerLeft_simpleTensorBasis_comp (a b c d f : ι)
    (k : Fin (N.N b c f)) (l : Fin (N.N a f d)) :
    homSimpleEquiv (simple P a ⊗ (simple P b ⊗ simple P c)) d
        ((simple P a ◁ simpleTensorBasis b c f k) ≫ simpleTensorBasis a f d l) =
      Pi.single (⟨a, f, default, ⟨b, c, default, default, k⟩, l⟩ :
        (simple P a ⊗ (simple P b ⊗ simple P c)).basis d) 1 := by
  ext v
  rcases v with ⟨a', f', x, ⟨b', c', y, z, k'⟩, l'⟩
  obtain rfl := eq_of_simple_basis x
  obtain rfl := eq_of_simple_basis y
  obtain rfl := eq_of_simple_basis z
  obtain rfl : x = default := Subsingleton.elim _ _
  obtain rfl : y = default := Subsingleton.elim _ _
  obtain rfl : z = default := Subsingleton.elim _ _
  simp only [homSimpleEquiv_apply, comp_apply, Matrix.mul_apply, simpleTensorBasis_apply_default,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [whiskerLeft_entry_delta (simple P a') (simpleTensorBasis b' c' f k) a' f' a' f d
    default default ⟨b', c', default, default, k'⟩ default l' l]
  by_cases hf : f' = f
  · subst hf
    by_cases hk : k' = k <;> by_cases hl : l' = l <;>
      simp [simpleTensorBasis_apply_default, hk, hl]
  · simp [hf]

/-- **The composite rule for the standard bases.** In the model of pre-F-symbols `P`, the left
composite `(φ^{ab→e}_i ▷ c) ≫ φ^{ec→d}_j` of standard fusion vectors is the associator followed by
the combination of the right composites `(a ◁ φ^{bc→f}_k) ≫ φ^{af→d}_l` with coefficients the row
`(e, i, j)` of `F^{abc}_d`. -/
theorem simpleTensorBasis_whiskerRight_comp_simpleTensorBasis (a b c d e : ι)
    (i : Fin (N.N a b e)) (j : Fin (N.N e c d)) :
    (simpleTensorBasis a b e i ▷ simple P c) ≫ simpleTensorBasis e c d j =
      (α_ (simple P a) (simple P b) (simple P c)).hom ≫
        ∑ y : N.Right a b c d, P.F a b c d ⟨e, i, j⟩ y •
          ((simple P a ◁ simpleTensorBasis b c y.1 y.2.1) ≫ simpleTensorBasis a y.1 d y.2.2) := by
  rw [← Iso.inv_comp_eq]
  apply (homSimpleEquiv _ d).injective
  rw [homSimpleEquiv_comp, homSimpleEquiv_simpleTensorBasis_whiskerRight_comp,
    Matrix.mulVec_single_one, map_sum]
  ext r
  rcases r with ⟨a', f, x, ⟨b', c', y, z, k⟩, l⟩
  obtain rfl := eq_of_simple_basis x
  obtain rfl := eq_of_simple_basis y
  obtain rfl := eq_of_simple_basis z
  obtain rfl : x = default := Subsingleton.elim _ _
  obtain rfl : y = default := Subsingleton.elim _ _
  obtain rfl : z = default := Subsingleton.elim _ _
  -- The column of the inverse associator is the column `(f, k, l)` of `F`, and only the right
  -- composite indexed by `(f, k, l)` has a nonzero coordinate there.
  rw [Matrix.col_apply, associator_inv_entry, Finset.sum_apply, Fintype.sum_eq_single ⟨f, k, l⟩]
  · simp only [map_smul, homSimpleEquiv_whiskerLeft_simpleTensorBasis_comp, Pi.smul_apply,
      Pi.single_eq_same, smul_eq_mul, mul_one, and_self, ite_true]
  · rintro ⟨f', k', l'⟩ h
    simp only [map_smul, homSimpleEquiv_whiskerLeft_simpleTensorBasis_comp, Pi.smul_apply]
    rw [Pi.single_eq_of_ne, smul_zero]
    rintro heq
    cases heq
    exact h rfl

end Model

variable (P : FSymbols R N)

/-- The **standard fusion basis** of the simple objects of the model of `P`: the tensor unit is
`simple u` itself, and `φ^{ab→c}_i` is the coordinate vector of the fusion channel `i`. -/
def standardFusionBasis : FusionBasis R (Model.simple P.toPreFSymbols) N where
  unitIso := Iso.refl _
  basis := Model.simpleTensorBasis
  basis_unitLeft a := by
    -- The unit identification is the identity of `simple u`, which is the tensor unit.
    rw [Model.simpleTensorBasis_unitLeft, Iso.refl_inv]
    exact (Category.id_comp _).symm.trans (congrArg (· ≫ _) (id_whiskerRight _ _).symm)
  basis_unitRight a := by
    rw [Model.simpleTensorBasis_unitRight, Iso.refl_inv]
    exact (Category.id_comp _).symm.trans (congrArg (· ≫ _) (whiskerLeft_id _ _).symm)

/-- The standard fusion basis identifies the tensor unit with `simple u` by the identity. -/
@[simp]
theorem standardFusionBasis_unitIso : P.standardFusionBasis.unitIso = Iso.refl _ :=
  (rfl)

/-- The standard fusion vectors are the coordinate vectors of the fusion channels. -/
@[simp]
theorem standardFusionBasis_basis (a b c : ι) :
    P.standardFusionBasis.basis a b c = Model.simpleTensorBasis a b c :=
  (rfl)

/-- **Round trip.** Extracting F-symbols from the model of `P` in its standard fusion basis returns
`P`. -/
@[simp]
theorem standardFusionBasis_fSymbols :
    P.standardFusionBasis.fSymbols (Model.isSplitSimpleFamily_simple (P := P.toPreFSymbols)) =
      P := by
  refine (P.standardFusionBasis.eq_fSymbols_of_left_eq _ fun a b c d x ↦ ?_).symm
  rcases x with ⟨e, i, j⟩
  have hright : P.standardFusionBasis.right a b c d = fun y ↦
      (Model.simple _ a ◁ Model.simpleTensorBasis b c y.1 y.2.1) ≫
        Model.simpleTensorBasis a y.1 d y.2.2 := by
    funext ⟨f, k, l⟩
    rw [FusionBasis.right_mk, standardFusionBasis_basis, standardFusionBasis_basis]
  rw [FusionBasis.left_mk, hright, standardFusionBasis_basis, standardFusionBasis_basis]
  -- The monoidal structure of the model is `MonoidalCategory.ofTensorHom` of its
  -- `MonoidalCategoryStruct`, so the composite rule there is this goal up to unfolding.
  exact Model.simpleTensorBasis_whiskerRight_comp_simpleTensorBasis (P := P.toPreFSymbols)
    a b c d e i j

end TauCeti.FSymbols
