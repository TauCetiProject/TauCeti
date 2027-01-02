/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Presentation
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.FactorThrough
public import TauCeti.Combinatorics.PlanarMatching.Through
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
* `TauCeti.TLCat.sub_coeff_nested_smul_id_mem_factorIdeal`: an endomorphism minus its
  coefficient of the identity diagram times the identity is in the ideal of the morphisms through
  fewer points.
* `TauCeti.TLCat.coeff_linearize_map_nested`: the coefficient of the identity diagram in a diagram.
* `TauCeti.TLAlg.aug_toTLAlg`: the comparison with the augmentation of the presented algebra.
* `TauCeti.TemperleyLieb.basisPlanarMatching_repr_nested`: the augmentation of the presented
  algebra is the coordinate at the identity diagram.
* `TauCeti.TemperleyLieb.aug_presentedTLEquiv_symm`: the augmentation of the element of the
  presented algebra that corresponds to a diagram.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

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

/-- **An endomorphism is a multiple of the identity up to fewer through strands**: an endomorphism
of `of n` minus its coefficient of the identity diagram times the identity is in the ideal generated
by the morphisms that factor through fewer than `n` points. This holds at every loop value. -/
theorem TLCat.sub_coeff_nested_smul_id_mem_factorIdeal {n : ℕ} (f : (of n : TLCat R δ) ⟶ of n) :
    f - f.coeff (PlanarMatching.nested n) • 𝟙 (of n) ∈
      (ObjectProperty.factorIdeal fun Z : TLCat R δ ↦ Z.as < n).hom (of n) (of n) := by
  induction f using TLCat.hom_induction with
  | zero => simp
  | add f g hf hg =>
    rw [coeff_add, add_apply, add_smul, add_sub_add_comm]
    exact add_mem hf hg
  | smul r f hf =>
    rw [coeff_smul, smul_apply, smul_eq_mul, mul_smul, ← smul_sub]
    exact MorphismIdeal.smul_mem _ r hf
  | basis x =>
    by_cases hx : x = PlanarMatching.nested n
    · subst hx
      rw [← id_eq_diagBasis (X := of n)]
      simp
    · have hc : (diagBasis (R := R) (δ := δ) (of n) (of n) x).coeff (PlanarMatching.nested n) = 0 :=
        by rw [coeff_diagBasis]; exact Finsupp.single_eq_of_ne (Ne.symm hx)
      rw [hc, zero_smul, sub_zero]
      -- The diagram factors through its through strands, of which there are fewer than `n`.
      let D : TLDiagram n n := ⟨x, 0⟩
      have hD : D.through < n := lt_of_le_of_ne D.through_le_bottom fun h ↦
        hx (TLDiagram.matching_eq_nested_of_through_eq h)
      let a : TLDiagCat.of n ⟶ TLDiagCat.of D.through := TLDiagCat.Hom.mk D.surjFactor
      let b : TLDiagCat.of D.through ⟶ TLDiagCat.of n := TLDiagCat.Hom.mk D.injFactor
      have hab : (TLDiagCat.Hom.mk ⟨x, 0⟩ : TLDiagCat.of n ⟶ TLDiagCat.of n) = a ≫ b :=
        TLDiagCat.hom_ext ((TLDiagCat.diagram_comp a b).trans D.surjFactor_comp_injFactor).symm
      rw [diagBasis_eq_linearize_map, hab, Functor.map_comp]
      exact ObjectProperty.comp_mem_factorIdeal
        (P := fun Z : TLCat R δ ↦ Z.as < n) (Z := of D.through) hD _ _

namespace TLAlg

variable (R δ) in
/-- The **augmentation** of the diagram algebra: the algebra map reading off the coefficient of the
identity diagram. -/
noncomputable def aug (n : ℕ) : TLAlg R δ n →ₐ[R] R :=
  AlgHom.ofLinearMap
    { toFun x := x.asHom.coeff (PlanarMatching.nested n)
      map_add' x y := by simp
      map_smul' r x := by simp }
    (by simp) fun x y ↦ by
      -- The product `x * y` is the composite `y.asHom ≫ x.asHom`.
      simp only [LinearMap.coe_mk, AddHom.coe_mk, End.mul_asHom]
      rw [TLCat.coeff_comp_nested, mul_comm]

/-- The augmentation is the coefficient of the identity diagram. -/
theorem aug_apply {n : ℕ} (x : TLAlg R δ n) :
    aug R δ n x = x.asHom.coeff (PlanarMatching.nested n) := (rfl)

-- The coercion is written at the index type `PlanarMatching (n + n)`: `simp` reduces
-- `(TLCat.of n).as` to `n` in the type of the basis, and would not match the unreduced form.
/-- The augmentation of a basis diagram is `1` for the identity diagram and `0` otherwise. -/
@[simp]
theorem aug_diagBasis {n : ℕ} [DecidableEq (PlanarMatching (n + n))]
    (x : PlanarMatching (n + n)) :
    aug R δ n (End.of (DFunLike.coe
        (F := Module.Basis (PlanarMatching (n + n)) R ((TLCat.of n : TLCat R δ) ⟶ TLCat.of n))
        (TLCat.diagBasis (TLCat.of n) (TLCat.of n)) x)) =
      if x = PlanarMatching.nested n then 1 else 0 := by
  rw [aug_apply, TLCat.coeff_diagBasis, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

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

namespace TLCat

/-- The coefficient of the identity diagram in the image of a diagram is `δ` to the number of its
closed circles if all strands go through, and zero otherwise. -/
theorem coeff_linearize_map_nested {n : ℕ} (f : TLDiagCat.of n ⟶ .of n) :
    ((linearize R δ).map f).coeff (PlanarMatching.nested n) =
      if f.diagram.through = n then δ ^ f.diagram.circles else 0 := by
  classical
  have h := TLAlg.aug_diagBasis (R := R) (δ := δ) f.diagram.matching
  rw [TLAlg.aug_apply] at h
  rw [linearize_map, coeff_smul, smul_apply, smul_eq_mul]
  refine (congrArg (δ ^ f.diagram.circles * ·) h).trans ?_
  simp only [TLDiagram.matching_eq_nested_iff_through_eq, mul_ite, mul_one, mul_zero]

end TLCat

namespace TemperleyLieb

/-- The augmentation of the element of the presented algebra that corresponds to an element of the
diagram algebra is the coefficient of the identity diagram. -/
@[simp]
theorem aug_presentedTLEquiv_symm {n : ℕ} (x : TLAlg R δ n) :
    aug ((presentedTLEquiv R δ n).symm x) = x.asHom.coeff (PlanarMatching.nested n) := by
  rw [← TLAlg.aug_toTLAlg, ← presentedTLEquiv_apply, AlgEquiv.apply_symm_apply, TLAlg.aug_apply]

/-- The augmentation of a planar-matching basis element is `1` for the identity diagram and `0`
otherwise. -/
@[simp]
theorem aug_basisPlanarMatching {n : ℕ} [DecidableEq (PlanarMatching (n + n))]
    (x : PlanarMatching (n + n)) :
    aug (basisPlanarMatching R δ n x) = if x = PlanarMatching.nested n then 1 else 0 := by
  rw [← TLAlg.aug_toTLAlg, toTLAlg_basisPlanarMatching, TLAlg.aug_diagBasis]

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
