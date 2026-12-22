/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Presentation
import TauCeti.Combinatorics.PlanarMatching.Factorization

/-!
# The augmentation is the coefficient of the identity diagram

A product of Temperley–Lieb diagrams on `n` strands is a multiple of the identity diagram only if
both factors are the identity diagram, and then no circle is closed. So the coefficient of the
identity diagram is multiplicative, at every loop value `δ`: it is an algebra map
`TauCeti.TLAlg.aug R δ n : TLAlg R δ n →ₐ[R] R` on the diagram algebra, the **augmentation**, and it
kills every generator.

The augmentation `TauCeti.TemperleyLieb.aug` of the presented algebra also kills every generator, so
the comparison map `TauCeti.TemperleyLieb.toTLAlg` carries one to the other
(`TauCeti.TLAlg.aug_toTLAlg`). In the planar-matching basis of the presented algebra,
`TauCeti.TemperleyLieb.aug` is the coordinate at the nested matching
(`TauCeti.TemperleyLieb.basisPlanarMatching_repr_nested`).

## Main definitions

* `TauCeti.TLAlg.aug`: the augmentation of the diagram algebra, reading off the coefficient of the
  identity diagram.

## Main results

* `TauCeti.TLCat.coeff_comp_nested`: the coefficient of the identity diagram is multiplicative.
* `TauCeti.TLAlg.aug_toTLAlg`: the comparison with the augmentation of the presented algebra.
* `TauCeti.TemperleyLieb.basisPlanarMatching_repr_nested`: the augmentation of the presented
  algebra is the coordinate at the identity diagram.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

/-- The matching of a generator is not the identity matching. -/
theorem TLDiagCat.matching_e_ne_nested {n : ℕ} (i : Fin (n - 1)) :
    (TLDiagCat.e n i).diagram.matching ≠ PlanarMatching.nested n := by
  intro h
  -- Otherwise stacking the generator on itself would close no circle, but it closes one.
  have hthrough : (TLDiagCat.e n i).diagram.through = n :=
    (TLDiagram.through_eq_of_matching_eq (h.trans (TLDiagram.matching_id n).symm)).trans
      (TLDiagram.through_id n)
  have hcircles := TLDiagram.circles_comp_of_through_eq_left hthrough (TLDiagCat.e n i).diagram
  rw [← TLDiagCat.diagram_comp, TLDiagCat.e_comp_e_self] at hcircles
  simp at hcircles

variable {R : Type u} [CommRing R] {δ : R}

/-- **The coefficient of the identity diagram is multiplicative**, at every loop value: a composite
of two diagrams is a multiple of the identity diagram only if both are the identity diagram, and
then no circle is closed. -/
theorem TLCat.coeff_comp_nested {X : TLCat R δ} (f g : X ⟶ X) :
    (f ≫ g).coeff (PlanarMatching.nested X.as) =
      f.coeff (PlanarMatching.nested X.as) * g.coeff (PlanarMatching.nested X.as) := by
  classical
  induction f using TLCat.hom_induction with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [h₁, h₂, add_mul]
  | smul r f h => simp [h, mul_assoc]
  | basis x =>
    induction g using TLCat.hom_induction with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => simp only [Preadditive.comp_add, coeff_add, add_apply, h₁, h₂,
        mul_add]
    | smul r g h => simp only [Linear.comp_smul, coeff_smul, smul_apply, smul_eq_mul, h,
        mul_left_comm]
    | basis y =>
      by_cases hxy : x = PlanarMatching.nested X.as ∧ y = PlanarMatching.nested X.as
      · obtain ⟨rfl, rfl⟩ := hxy
        rw [← id_eq_diagBasis, Category.id_comp]
        simp
      · have hne : PlanarMatching.glueMiddle X.as (x.append y) ≠ PlanarMatching.nested X.as := by
          rw [← TLDiagram.matching_comp ⟨x, 0⟩ ⟨y, 0⟩]
          exact fun h ↦ hxy (TLDiagram.matching_comp_eq_nested_iff.mp h)
        rw [diagBasis_comp_diagBasis]
        rcases not_and_or.mp hxy with h | h <;> simp [Finsupp.single_apply, hne, h]

namespace TLAlg

variable (R δ) in
/-- The **augmentation** of the diagram algebra: the algebra map reading off the coefficient of the
identity diagram. -/
noncomputable def aug (n : ℕ) : TLAlg R δ n →ₐ[R] R :=
  AlgHom.ofLinearMap
    { toFun x := x.asHom.coeff (PlanarMatching.nested n)
      map_add' x y := by simp
      map_smul' r x := by simp }
    (by simp) fun x y ↦ (TLCat.coeff_comp_nested y.asHom x.asHom).trans (mul_comm _ _)

/-- The augmentation is the coefficient of the identity diagram. -/
theorem aug_apply {n : ℕ} (x : TLAlg R δ n) :
    aug R δ n x = x.asHom.coeff (PlanarMatching.nested n) := (rfl)

/-- The augmentation of a basis diagram is `1` for the identity diagram and `0` otherwise. -/
theorem aug_of_diagBasis {n : ℕ} [DecidableEq (PlanarMatching (n + n))]
    (x : PlanarMatching (n + n)) :
    aug R δ n (End.of (TLCat.diagBasis (TLCat.of n) (TLCat.of n) x)) =
      if x = PlanarMatching.nested n then 1 else 0 :=
  (DFunLike.congr_fun (TLCat.coeff_diagBasis (X := TLCat.of n) (Y := TLCat.of n) x) _).trans
    (Finsupp.single_apply.trans (if_congr eq_comm rfl rfl))

/-- The augmentation kills every generator. -/
@[simp]
theorem aug_e {n : ℕ} (i : Fin (n - 1)) : aug R δ n (e R δ i) = 0 := by
  classical
  rw [aug_apply, asHom_e_eq_diagBasis, TLCat.coeff_diagBasis]
  exact Finsupp.single_eq_of_ne (TLDiagCat.matching_e_ne_nested i).symm

/-- **The comparison map preserves the augmentation**: the augmentation of an element of the
presented algebra is the coefficient of the identity diagram in its image. -/
@[simp]
theorem aug_toTLAlg {n : ℕ} (x : TemperleyLieb R δ n) :
    aug R δ n (TemperleyLieb.toTLAlg R δ n x) = TemperleyLieb.aug x :=
  AlgHom.congr_fun (TemperleyLieb.hom_ext (F := (aug R δ n).comp (TemperleyLieb.toTLAlg R δ n))
    (G := TemperleyLieb.aug) fun i ↦ by simp) x

end TLAlg

namespace TemperleyLieb

/-- The augmentation of a planar-matching basis element is `1` for the identity diagram and `0`
otherwise. -/
theorem aug_basisPlanarMatching {n : ℕ} [DecidableEq (PlanarMatching (n + n))]
    (x : PlanarMatching (n + n)) :
    aug (basisPlanarMatching R δ n x) = if x = PlanarMatching.nested n then 1 else 0 := by
  rw [← TLAlg.aug_toTLAlg, toTLAlg_basisPlanarMatching, TLAlg.aug_of_diagBasis]

/-- **The augmentation is the coefficient of the identity diagram**: it is the coordinate at the
nested matching in the planar-matching basis of the presented algebra. -/
@[simp]
theorem basisPlanarMatching_repr_nested {n : ℕ} (x : TemperleyLieb R δ n) :
    (basisPlanarMatching R δ n).repr x (PlanarMatching.nested n) = aug x := by
  classical
  have h : (basisPlanarMatching R δ n).coord (PlanarMatching.nested n) = aug.toLinearMap :=
    (basisPlanarMatching R δ n).ext fun y ↦ by
      rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        AlgHom.toLinearMap_apply, aug_basisPlanarMatching]
      exact if_congr eq_comm rfl rfl
  exact LinearMap.congr_fun h x

end TemperleyLieb

end TauCeti
