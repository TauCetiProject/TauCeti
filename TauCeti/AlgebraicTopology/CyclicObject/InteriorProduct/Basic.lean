/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ChainComplex.LoweringHom
public import TauCeti.AlgebraicTopology.CyclicObject.Coinvariants
public import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Abelian.Refinements
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
import TauCeti.Algebra.Homology.Linear
import TauCeti.Algebra.Homology.MixedComplex.SBI
import TauCeti.AlgebraicTopology.SimplexCategory.Subinterval

/-!
# Interior products on cyclic objects

Let `D` be a derivation of an algebra `A`. The interior product with `D` is the operator
`e(a₀, a₁, …, aₙ₊₁) = (a₀ D(a₁), a₂, …, aₙ₊₁)` on the cyclic bar construction of `A`. It
anticommutes with the Hochschild boundary `b`, and so lowers the degree of Hochschild homology by
one. With Connes' operator `B` and the map `I : HH ⟶ HC` it satisfies
`I e B = I L_D`, where `L_D` is the Lie derivative
`L_D(a₀, …, aₙ) = ∑ⱼ (a₀, …, D(aⱼ), …, aₙ)`.

This file takes the relations between `e` and the faces and the zeroth degeneracy as the definition
of an interior product on a cyclic object `X` of a preadditive category. If `s` is the extra
degeneracy and `t` the cyclic operator, then `e s` is the action of `D` on the entry of index `0`,
and its conjugates by the powers of `t` add up to the Lie derivative.

Suppose that the Lie derivative is the multiplication by an invertible scalar `c`. This is the case
on the part of weight `c` of a graded algebra, for the derivation which multiplies an element by its
weight. Then the operator `c⁻¹ e s N`, where `N` is the norm of the signed cyclic operator, is a
chain map which splits the projection of the Hochschild complex onto the cyclic coinvariants. If the
integers are invertible too, then cyclic homology is the homology of the cyclic coinvariants, and we
obtain the following description of it by Hochschild homology and the two operators `B` and `e`.

* The map `I : HHₙ ⟶ HCₙ` is an epimorphism. Equivalently, Connes' operator `S : HCₙ ⟶ HCₙ₋₂` is
  zero.
* The composite `HHₙ₊₁ ⟶ HHₙ ⟶ HCₙ` of `e` and `I` is an epimorphism too.
* A class of `HHₙ₊₁` which is annihilated by `e` and by `I` is zero.

So if the sequence `HHₙ₊₁ ⟶ HHₙ ⟶ HHₙ₋₁` given by `e` is exact, then `HCₙ` is the kernel of
`e : HHₙ ⟶ HHₙ₋₁`.

## Main definitions

* `TauCeti.CyclicObject.InteriorProduct`: the interior products on a cyclic object.
* `TauCeti.CyclicObject.InteriorProduct.loweringHom`: the chain map of degree `-1` given by an
  interior product, which induces the operator `e` on Hochschild homology.
* `TauCeti.CyclicObject.InteriorProduct.lieDerivative`: the Lie derivative.
* `TauCeti.CyclicObject.InteriorProduct.appExtraDegeneracyCyclicNormHom`: the chain map `e s N`.

## Main results

* `TauCeti.CyclicObject.InteriorProduct.appExtraDegeneracyCyclicNormHom_comp_cyclicCoinvariantsπ`:
  on the cyclic coinvariants, `e s N` is the Lie derivative.
* `TauCeti.CyclicObject.InteriorProduct.homologyB_comp_homologyMap`: on Hochschild homology, `e B`
  is the map induced by `e s N`.
* `TauCeti.CyclicObject.InteriorProduct.homologyB_comp_homologyMap_comp_homologyMap_toCyclic`:
  Goodwillie's formula `I e B = c I`.
* `TauCeti.CyclicObject.InteriorProduct.epi_homologyMap_toCyclic`,
  `TauCeti.CyclicObject.InteriorProduct.epi_homologyMap_comp_homologyMap_toCyclic`,
  `TauCeti.CyclicObject.InteriorProduct.eq_zero_of_comp_homologyMap_eq_zero_of_comp_homologyMap_toCyclic_eq_zero`: the three properties
  above. For cyclic modules, `TauCeti.CyclicObject.InteriorProduct.eq_zero_of_homologyMap_eq_zero_of_homologyMap_toCyclic_eq_zero`
  states the third one on elements.
* `TauCeti.CyclicObject.InteriorProduct.mono_homologyMap_of_isZero`,
  `TauCeti.CyclicObject.InteriorProduct.epi_homologyMap_of_isZero`,
  `TauCeti.CyclicObject.InteriorProduct.isIso_homologyMap_of_isZero`: the map `e : HHₙ₊₁ ⟶ HHₙ` is a
  monomorphism if `HHₙ₊₂` is zero, and an epimorphism if the Hochschild homology vanishes in the
  degrees below `n`. So if the Hochschild homology is concentrated in two consecutive degrees, then
  `e` is an isomorphism between them.

## References

* T. Goodwillie, *Cyclic homology, derivations, and the free loopspace*, Topology 24 (1985),
  187–215, §II.
* J.-L. Loday, *Cyclic Homology*, 2nd ed., Springer, 1998, §4.1.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex Simplicial AlgebraicTopology Opposite

namespace TauCeti.CyclicObject

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- An interior product on a cyclic object: maps `Xₙ₊₁ ⟶ Xₙ` which satisfy the relations of the
operator `(a₀, a₁, …, aₙ₊₁) ↦ (a₀ D(a₁), a₂, …, aₙ₊₁)` on the cyclic bar construction of an algebra,
for a derivation `D`, with the faces and the zeroth degeneracy. The first relation expresses the
Leibniz rule, and the last one that `D(1) = 0`. -/
@[ext]
structure InteriorProduct (X : CyclicObject C) where
  /-- The component `Xₙ₊₁ ⟶ Xₙ`. -/
  app (n : ℕ) : X.toSimplicial _⦋n + 1⦌ ⟶ X.toSimplicial _⦋n⦌
  /-- The Leibniz rule. -/
  δ_one_comp_app (n : ℕ) : X.toSimplicial.δ 1 ≫ app n =
    app (n + 1) ≫ X.toSimplicial.δ 0 + X.toSimplicial.δ 0 ≫ app n
  /-- The interior product commutes with the faces of index at least `2`, up to a shift. -/
  δ_succ_succ_comp_app {n : ℕ} (i : Fin (n + 1)) :
    X.toSimplicial.δ i.succ.succ ≫ app n = app (n + 1) ≫ X.toSimplicial.δ i.succ
  /-- The interior product vanishes on the zeroth degeneracy. -/
  σ_zero_comp_app (n : ℕ) : X.toSimplicial.σ 0 ≫ app n = 0

namespace InteriorProduct

attribute [reassoc] δ_one_comp_app δ_succ_succ_comp_app
attribute [reassoc (attr := simp)] σ_zero_comp_app

variable {X : CyclicObject C} (D : X.InteriorProduct) (n : ℕ)

/-- The interior product commutes with the passage to front faces. -/
@[reassoc]
lemma map_subinterval_comp_app {p n : ℕ} (h : p ≤ n) :
    X.toSimplicial.map (SimplexCategory.subinterval 0 (p + 1) (by omega) : ⦋p + 1⦌ ⟶ ⦋n + 1⦌).op ≫
        D.app p =
      D.app n ≫ X.toSimplicial.map (SimplexCategory.subinterval 0 p (by omega) : ⦋p⦌ ⟶ ⦋n⦌).op := by
  induction n, h using Nat.le_induction with
  | base => simp [SimplexCategory.subinterval_zero_eq_id]
  | succ n hn ih =>
    rw [← SimplexCategory.subinterval_comp_δ_of_lt (j := 0) (q := p + 1) (Fin.last (n + 2))
        (by simp; omega) (by omega),
      ← SimplexCategory.subinterval_comp_δ_of_lt (j := 0) (q := p) (Fin.last (n + 1))
        (by simp; omega) (by omega), op_comp, op_comp, Functor.map_comp, Functor.map_comp,
      Category.assoc, ih, ← SimplicialObject.δ_def, ← SimplicialObject.δ_def, ← Fin.succ_last,
      ← Fin.succ_last, D.δ_succ_succ_comp_app_assoc]

/-! ### The Hochschild complex -/

/-- An interior product anticommutes with the Hochschild boundary. -/
@[reassoc]
lemma hochschildBoundary_comp_app :
    X.toPrecyclic.hochschildBoundary (n + 1) ≫ D.app n =
      -(D.app (n + 1) ≫ X.toPrecyclic.hochschildBoundary n) := by
  rw [PrecyclicObject.hochschildBoundary_def, PrecyclicObject.hochschildBoundary_def,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ (n := n + 1)]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Preadditive.sum_comp, Preadditive.comp_sum,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul, toPrecyclic_δ, Fin.succ_zero_eq_one,
    δ_one_comp_app, δ_succ_succ_comp_app]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_succ, pow_zero, pow_succ, one_smul,
    mul_neg_one, neg_neg, neg_smul, Finset.sum_neg_distrib]
  abel

/-- The chain map of degree `-1` of the Hochschild complex given by an interior product. The
operator on Hochschild homology induced by the interior product is
`ChainComplex.LoweringHom.homologyMap`. -/
def loweringHom : ChainComplex.LoweringHom
    ((alternatingFaceMapComplex C).obj X.toSimplicial)
    ((alternatingFaceMapComplex C).obj X.toSimplicial) where
  f := D.app
  d_comp_f n := by
    have h := D.hochschildBoundary_comp_app n
    rw [PrecyclicObject.hochschildBoundary_def, PrecyclicObject.hochschildBoundary_def] at h
    rw [alternatingFaceMapComplex_obj_d, alternatingFaceMapComplex_obj_d]
    -- The differentials of the alternating face map complex are these sums by definition.
    exact h

@[simp]
lemma loweringHom_f : D.loweringHom.f n = D.app n := (rfl)

/-! ### The Lie derivative -/

/-- The Lie derivative of an interior product `e`: the sum over `j ≤ n` of the conjugates
`t^(-j) (e s) t^j` of the action `e s` on the entry of index `0`, where `s` is the extra degeneracy
and `t^(-j) = t^(n + 1 - j)`. -/
def lieDerivative : X.toSimplicial _⦋n⦌ ⟶ X.toSimplicial _⦋n⦌ :=
  ∑ j ∈ Finset.range (n + 1),
    (X.t n ^ j).asHom ≫ X.extraDegeneracy n ≫ D.app n ≫ (X.t n ^ (n + 1 - j)).asHom

/-- The defining formula of the Lie derivative. -/
lemma lieDerivative_def : D.lieDerivative n = ∑ j ∈ Finset.range (n + 1),
    (X.t n ^ j).asHom ≫ X.extraDegeneracy n ≫ D.app n ≫ (X.t n ^ (n + 1 - j)).asHom :=
  (rfl)

/-- `e (1 - T) s N = e s N` commutes with the Hochschild boundary, as the two operators
`(1 - T) s N` and `e` anticommute with it. -/
private lemma hochschildBoundary_comp_norm :
    X.toPrecyclic.hochschildBoundary n ≫
        (X.toPrecyclic.cyclicNorm n).asHom ≫ X.extraDegeneracy n ≫ D.app n =
      ((X.toPrecyclic.cyclicNorm (n + 1)).asHom ≫ X.extraDegeneracy (n + 1) ≫ D.app (n + 1)) ≫
        X.toPrecyclic.hochschildBoundary n := by
  have hN : (X.toPrecyclic.cyclicNorm (n + 1)).asHom ≫
      (1 - X.toPrecyclic.cyclicOperator (n + 1)).asHom = 0 := by
    rw [← End.mul_asHom, PrecyclicObject.one_sub_cyclicOperator_mul_cyclicNorm, End.zero_asHom]
  have hs := eq_sub_of_add_eq (X.extraDegeneracy_comp_barBoundary_add n)
  have he : D.app (n + 1) ≫ X.toPrecyclic.hochschildBoundary n =
      -(X.toPrecyclic.hochschildBoundary (n + 1) ≫ D.app n) := by
    rw [hochschildBoundary_comp_app, neg_neg]
  rw [← PrecyclicObject.cyclicNorm_comp_barBoundary_assoc,
    ← X.extraDegeneracy_comp_one_sub_cyclicOperator_asHom_comp (D.σ_zero_comp_app n),
    ← X.extraDegeneracy_comp_one_sub_cyclicOperator_asHom_comp (D.σ_zero_comp_app (n + 1))]
  simp only [Category.assoc, he, Preadditive.comp_neg,
    PrecyclicObject.one_sub_cyclicOperator_comp_hochschildBoundary_assoc]
  rw [reassoc_of% hs, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
    reassoc_of% hN, zero_comp, zero_sub, neg_neg, Category.assoc]

/-- The chain map `e s N` of the Hochschild complex, where `N` is the norm of the signed cyclic
operator and `s` is the extra degeneracy. As `e T s = 0`, it is the composite of Connes' operator
`(1 - T) s N` and the interior product `e`. -/
def appExtraDegeneracyCyclicNormHom :
    X.toPrecyclic.hochschildComplex ⟶ X.toPrecyclic.hochschildComplex where
  f n := (X.toPrecyclic.cyclicNorm n).asHom ≫ X.extraDegeneracy n ≫ D.app n
  comm' := by
    rintro _ n rfl
    rw [PrecyclicObject.hochschildComplex_d]
    exact (D.hochschildBoundary_comp_norm n).symm

@[simp]
lemma appExtraDegeneracyCyclicNormHom_f : D.appExtraDegeneracyCyclicNormHom.f n =
    (X.toPrecyclic.cyclicNorm n).asHom ≫ X.extraDegeneracy n ≫ D.app n :=
  (rfl)

/-- The chain map `e s N` vanishes on the image of `1 - T`. -/
@[reassoc (attr := simp)]
lemma oneSubCyclicOperatorHom_comp_appExtraDegeneracyCyclicNormHom :
    X.toPrecyclic.oneSubCyclicOperatorHom ≫ D.appExtraDegeneracyCyclicNormHom = 0 := by
  ext n
  have h : (1 - X.toPrecyclic.cyclicOperator n).asHom ≫ (X.toPrecyclic.cyclicNorm n).asHom = 0 := by
    rw [← End.mul_asHom, PrecyclicObject.cyclicNorm_mul_one_sub_cyclicOperator, End.zero_asHom]
  rw [comp_f, PrecyclicObject.oneSubCyclicOperatorHom_f, appExtraDegeneracyCyclicNormHom_f,
    reassoc_of% h, zero_comp, zero_f]

section Coinvariants

variable [HasCokernels C]

/-- On the cyclic coinvariants, the chain map `e s N` is the Lie derivative. -/
@[reassoc]
theorem appExtraDegeneracyCyclicNormHom_comp_cyclicCoinvariantsπ :
    (D.appExtraDegeneracyCyclicNormHom ≫ X.toPrecyclic.cyclicCoinvariantsπ).f n =
      D.lieDerivative n ≫ X.toPrecyclic.cyclicCoinvariantsπ.f n := by
  have hTj (j : ℕ) : (X.toPrecyclic.cyclicOperator n ^ j).asHom ≫
      X.toPrecyclic.cyclicCoinvariantsπ.f n = X.toPrecyclic.cyclicCoinvariantsπ.f n := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, End.mul_asHom, Category.assoc, ih,
        PrecyclicObject.cyclicOperator_asHom_comp_cyclicCoinvariantsπ_f]
  rw [comp_f, appExtraDegeneracyCyclicNormHom_f, lieDerivative_def,
    PrecyclicObject.cyclicNorm_def, End.sum_asHom, Preadditive.sum_comp, Preadditive.sum_comp,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hsign : (-1 : ℤ) ^ (n * j) * (-1) ^ (n * (n + 1 - j)) = 1 := by
    rw [← pow_add, ← mul_add, Nat.add_sub_of_le (Finset.mem_range.1 hj).le,
      (Nat.even_mul_succ_self n).neg_one_pow]
  have h := hTj (n + 1 - j)
  rw [PrecyclicObject.cyclicOperator_pow_asHom, Preadditive.zsmul_comp] at h
  rw [PrecyclicObject.cyclicOperator_pow_asHom]
  simp only [Category.assoc, Preadditive.zsmul_comp]
  conv_lhs => rw [← h]
  simp only [Preadditive.comp_zsmul, smul_smul, hsign, one_smul, toPrecyclic_t]

/-- If the Lie derivative is the multiplication by `c`, then so is the map `e s N` on the cyclic
coinvariants. -/
private lemma desc_appExtraDegeneracyCyclicNormHom_comp_cyclicCoinvariantsπ {R : Type*} [Ring R]
    [Linear R C] {c : R} (hD : ∀ n, D.lieDerivative n = c • 𝟙 _) :
    cokernel.desc X.toPrecyclic.oneSubCyclicOperatorHom D.appExtraDegeneracyCyclicNormHom
      D.oneSubCyclicOperatorHom_comp_appExtraDegeneracyCyclicNormHom ≫
        X.toPrecyclic.cyclicCoinvariantsπ = c • 𝟙 _ := by
  rw [← cancel_epi X.toPrecyclic.cyclicCoinvariantsπ, cokernel.π_desc_assoc]
  ext n
  rw [D.appExtraDegeneracyCyclicNormHom_comp_cyclicCoinvariantsπ, hD, Linear.smul_comp,
    Category.id_comp, Linear.comp_smul, Category.comp_id, smul_f_apply]

end Coinvariants

/-! ### Hochschild and cyclic homology -/

section Homology

variable [CategoryWithHomology C] [HasZeroObject C]

/-- On Hochschild homology, the composite of Connes' operator `B` and the interior product is the
map induced by the chain map `e s N`. -/
@[reassoc]
theorem homologyB_comp_homologyMap :
    X.homologyB n ≫ D.loweringHom.homologyMap n =
      homologyMap (X.hochschildComplexIso.inv ≫ D.appExtraDegeneracyCyclicNormHom ≫
        X.hochschildComplexIso.hom) n := by
  rw [← cancel_epi (X.mixedComplexHomologyIso n).hom, mixedComplexHomologyIso_hom_homologyB_assoc,
    ← cancel_epi (X.mixedComplex.complex.homologyπ n),
    MixedComplex.homologyπ_homologyB_assoc, homologyπ_mixedComplexHomologyIso_hom_assoc]
  -- The casts `((n + 1 : ℕ) : ℤ)` and `(n : ℤ) + 1` agree by definition.
  refine (congrArg (X.mixedComplex.cyclesB n (n + 1) ≫ ·)
    (X.homologyπ_mixedComplexHomologyIso_hom_assoc (n + 1) _)).trans ?_
  rw [ChainComplex.LoweringHom.homologyπ_homologyMap, homologyπ_naturality]
  simp only [← Category.assoc]
  congr 1
  rw [← cancel_mono (HomologicalComplex.iCycles _ n)]
  have h₁ := X.extendCyclesIso_hom_cyclesMap_iCycles (n + 1)
  have h₀ := X.extendCyclesIso_hom_cyclesMap_iCycles n
  have hB := X.mixedComplex.cyclesB_iCycles n (n + 1 : ℕ)
  simp only [Category.assoc] at h₁ h₀ ⊢
  rw [ChainComplex.LoweringHom.cyclesMap_iCycles, cyclesMap_i, reassoc_of% h₀]
  have h₁' := congrArg (· ≫ D.app n) h₁
  simp only [Category.assoc] at h₁'
  refine (congrArg (X.mixedComplex.cyclesB n (n + 1) ≫ ·) h₁').trans ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hB).trans ?_)
  rw [mixedComplex_B]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, comp_f, hochschildComplexIso_hom_f,
    hochschildComplexIso_inv_f, appExtraDegeneracyCyclicNormHom_f]
  rw [X.extraDegeneracy_comp_one_sub_cyclicOperator_asHom_comp (D.σ_zero_comp_app n)]
  -- The terms of the Hochschild complex are those of the simplicial object by definition.
  refine congrArg (_ ≫ _ ≫ ·) (.trans ?_ (Category.id_comp _).symm)
  exact congrArg (_ ≫ _ ≫ ·) (Category.comp_id _).symm

section Coinvariants

variable [HasCokernels C] [HasCoproductsOfShape ℕ C] {R : Type*} [Ring R] [Linear R C]
  (hX : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : End (X.toPrecyclic.obj n))) {c : R}
  (hD : ∀ n, D.lieDerivative n = c • 𝟙 _)

include hX hD in
/-- **Goodwillie's formula.** Suppose that the integers are invertible and that the Lie derivative
of an interior product `e` is the multiplication by the scalar `c`. Then `I e B = c I`, where
`B : HHₙ ⟶ HHₙ₊₁` is Connes' operator and `I : HHₙ ⟶ HCₙ` is the map of Connes' `SBI` sequence. -/
@[reassoc]
theorem homologyB_comp_homologyMap_comp_homologyMap_toCyclic :
    X.homologyB n ≫ D.loweringHom.homologyMap n ≫ (X.mixedComplexHomologyIso n).inv ≫
        homologyMap X.mixedComplex.toCyclic n =
      c • ((X.mixedComplexHomologyIso n).inv ≫ homologyMap X.mixedComplex.toCyclic n) := by
  have h : (X.hochschildComplexIso.inv ≫ D.appExtraDegeneracyCyclicNormHom ≫
      X.hochschildComplexIso.hom) ≫ X.hochschildComplexIso.inv ≫ X.toPrecyclic.cyclicCoinvariantsπ =
        c • (X.hochschildComplexIso.inv ≫ X.toPrecyclic.cyclicCoinvariantsπ) := by
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      ← cokernel.π_desc_assoc _ _ D.oneSubCyclicOperatorHom_comp_appExtraDegeneracyCyclicNormHom,
      D.desc_appExtraDegeneracyCyclicNormHom_comp_cyclicCoinvariantsπ hD, Linear.comp_smul,
      Linear.comp_smul, Category.comp_id]
  rw [homologyB_comp_homologyMap_assoc, ← cancel_mono (X.cyclicHomologyIsoCoinvariants hX n).hom]
  simp only [Category.assoc, Linear.smul_comp,
    X.homologyMap_toCyclic_comp_cyclicHomologyIsoCoinvariants_hom hX, Iso.inv_hom_id_assoc]
  rw [← homologyMap_comp, h, homologyMap_smul]

include hX hD in
/-- Suppose that the integers are invertible and that the Lie derivative of an interior product is
the multiplication by an invertible scalar. Then the map `I : HHₙ ⟶ HCₙ` of Connes' `SBI` sequence
is an epimorphism. -/
theorem epi_homologyMap_toCyclic (hc : IsUnit c) :
    Epi (homologyMap X.mixedComplex.toCyclic n) := by
  have hunit : IsIso (c • 𝟙 X.toPrecyclic.cyclicCoinvariants) := by
    obtain ⟨u, rfl⟩ := hc
    exact ⟨(↑u⁻¹ : R) • 𝟙 _, by simp [smul_smul], by simp [smul_smul]⟩
  have hπ : Epi (homologyMap X.toPrecyclic.cyclicCoinvariantsπ n) := by
    let φ := cokernel.desc X.toPrecyclic.oneSubCyclicOperatorHom D.appExtraDegeneracyCyclicNormHom
      D.oneSubCyclicOperatorHom_comp_appExtraDegeneracyCyclicNormHom
    have : IsIso (homologyMap φ n ≫ homologyMap X.toPrecyclic.cyclicCoinvariantsπ n) := by
      rw [← homologyMap_comp, D.desc_appExtraDegeneracyCyclicNormHom_comp_cyclicCoinvariantsπ hD]
      infer_instance
    exact epi_of_epi (homologyMap φ n) _
  rw [← epi_comp_iff_of_isIso _ (X.cyclicHomologyIsoCoinvariants hX n).hom,
    X.homologyMap_toCyclic_comp_cyclicHomologyIsoCoinvariants_hom hX, homologyMap_comp]
  infer_instance

include hX hD in
/-- **Cyclic homology from the interior product.** Suppose that the integers are invertible and that
the Lie derivative of an interior product `e` is the multiplication by an invertible scalar. Then
the composite `HHₙ₊₁ ⟶ HHₙ ⟶ HCₙ` of `e` and the map `I` of Connes' `SBI` sequence is an
epimorphism. -/
theorem epi_homologyMap_comp_homologyMap_toCyclic (hc : IsUnit c) :
    Epi (D.loweringHom.homologyMap n ≫ (X.mixedComplexHomologyIso n).inv ≫
      homologyMap X.mixedComplex.toCyclic n) := by
  have := D.epi_homologyMap_toCyclic n hX hD hc
  have : Epi (X.homologyB n ≫ D.loweringHom.homologyMap n ≫ (X.mixedComplexHomologyIso n).inv ≫
      homologyMap X.mixedComplex.toCyclic n) := by
    rw [D.homologyB_comp_homologyMap_comp_homologyMap_toCyclic n hX hD]
    have := hc.invertible
    infer_instance
  exact epi_of_epi (X.homologyB n) _

end Coinvariants

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproductsOfShape ℕ C]
  {X : CyclicObject C} (D : X.InteriorProduct) (n : ℕ)
  {R : Type*} [Ring R] [Linear R C]
  (hX : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : End (X.toPrecyclic.obj n))) {c : R}
  (hD : ∀ n, D.lieDerivative n = c • 𝟙 _)

include hX hD in
/-- **Detection by the interior product and `I`.** Suppose that the integers are invertible and that
the Lie derivative of an interior product `e` is the multiplication by an invertible scalar. Then a
morphism to `HHₙ₊₁` is zero if its composites with `e : HHₙ₊₁ ⟶ HHₙ` and with the map
`I : HHₙ₊₁ ⟶ HCₙ₊₁` of Connes' `SBI` sequence are zero. -/
theorem eq_zero_of_comp_homologyMap_eq_zero_of_comp_homologyMap_toCyclic_eq_zero (hc : IsUnit c) {A : C}
    (f : A ⟶ ((alternatingFaceMapComplex C).obj X.toSimplicial).homology (n + 1))
    (he : f ≫ D.loweringHom.homologyMap n = 0)
    (hI : f ≫ (X.mixedComplexHomologyIso (n + 1)).inv ≫
      homologyMap X.mixedComplex.toCyclic (n + 1 : ℕ) = 0) : f = 0 := by
  have := D.epi_homologyMap_toCyclic n hX hD hc
  have hex := X.mixedComplex.exact_homologyB_homologyMap_toCyclic (i := n) (j := (n + 1 : ℕ))
    (by simp)
  -- Here and below, the casts `((n + 1 : ℕ) : ℤ)` and `(n : ℤ) + 1` agree by definition only, so
  -- composites are reassociated by terms.
  obtain ⟨A', π, hπ, x, hx⟩ := hex.exact_up_to_refinements
    (f ≫ (X.mixedComplexHomologyIso (n + 1)).inv) ((Category.assoc _ _ _).trans hI)
  -- `π ≫ f` is the value of `B` at `x`, a class of `HHₙ`.
  have hx' : π ≫ f = (x ≫ (X.mixedComplexHomologyIso n).hom) ≫ X.homologyB n := by
    rw [Category.assoc, mixedComplexHomologyIso_hom_homologyB]
    refine .trans ?_ ((congrArg (· ≫ (X.mixedComplexHomologyIso (n + 1)).hom) hx).trans
      (Category.assoc _ _ _))
    simp
  have hIx : x ≫ homologyMap X.mixedComplex.toCyclic n = 0 := by
    have h := D.homologyB_comp_homologyMap_comp_homologyMap_toCyclic n hX hD
    have h' := congrArg ((x ≫ (X.mixedComplexHomologyIso n).hom) ≫ ·) h
    dsimp only at h'
    rw [← Category.assoc, ← hx', Category.assoc, reassoc_of% he, zero_comp, comp_zero,
      Linear.comp_smul, Category.assoc, Iso.hom_inv_id_assoc] at h'
    exact (hc.smul_eq_zero).1 h'.symm
  rw [← cancel_epi π, comp_zero, hx', Category.assoc, mixedComplexHomologyIso_hom_homologyB]
  refine (Category.assoc _ _ _).symm.trans ?_
  rw [X.mixedComplex.comp_homologyB_eq_zero x hIx, zero_comp]

include hX hD in
/-- Suppose that the integers are invertible and that the Lie derivative of an interior product `e`
is the multiplication by an invertible scalar. If `HHₙ₊₂` is zero, then `e : HHₙ₊₁ ⟶ HHₙ` is a
monomorphism. -/
theorem mono_homologyMap_of_isZero (hc : IsUnit c)
    (h : IsZero (((alternatingFaceMapComplex C).obj X.toSimplicial).homology (n + 2))) :
    Mono (D.loweringHom.homologyMap n) := by
  have := D.epi_homologyMap_comp_homologyMap_toCyclic (n + 1) hX hD hc
  have hHC : IsZero (X.mixedComplex.cyclic.homology (n + 1 : ℕ)) :=
    h.of_epi (D.loweringHom.homologyMap (n + 1) ≫
      (X.mixedComplexHomologyIso (n + 1)).inv ≫ homologyMap X.mixedComplex.toCyclic (n + 1 : ℕ))
  exact Preadditive.mono_of_cancel_zero _ fun f hf ↦
    D.eq_zero_of_comp_homologyMap_eq_zero_of_comp_homologyMap_toCyclic_eq_zero n hX hD hc f hf
      (hHC.eq_of_tgt _ _)

include hX hD in
/-- Suppose that the integers are invertible and that the Lie derivative of an interior product `e`
is the multiplication by an invertible scalar. If the Hochschild homology of `X` vanishes in the
degrees below `n`, then `e : HHₙ₊₁ ⟶ HHₙ` is an epimorphism. -/
theorem epi_homologyMap_of_isZero (hc : IsUnit c)
    (h : ∀ p < n, IsZero (((alternatingFaceMapComplex C).obj X.toSimplicial).homology p)) :
    Epi (D.loweringHom.homologyMap n) := by
  have : IsIso (homologyMap X.mixedComplex.toCyclic n) :=
    X.mixedComplex.isIso_homologyMap_toCyclic_of_isZero (fun _ ↦ X.isZero_mixedComplex_X_of_neg)
      fun i hi ↦ isZero_mixedComplex_homology fun j hj ↦ h j (by omega)
  exact (epi_comp_iff_of_isIso (D.loweringHom.homologyMap n) _).1
    (D.epi_homologyMap_comp_homologyMap_toCyclic n hX hD hc)

include hX hD in
/-- Suppose that the integers are invertible and that the Lie derivative of an interior product `e`
is the multiplication by an invertible scalar. If the Hochschild homology of `X` vanishes in the
degrees below `n` and in the degree `n + 2`, then `e : HHₙ₊₁ ⟶ HHₙ` is an isomorphism. -/
theorem isIso_homologyMap_of_isZero (hc : IsUnit c)
    (hlt : ∀ p < n, IsZero (((alternatingFaceMapComplex C).obj X.toSimplicial).homology p))
    (h : IsZero (((alternatingFaceMapComplex C).obj X.toSimplicial).homology (n + 2))) :
    IsIso (D.loweringHom.homologyMap n) := by
  have := D.mono_homologyMap_of_isZero n hX hD hc h
  have := D.epi_homologyMap_of_isZero n hX hD hc hlt
  exact isIso_of_mono_of_epi _

end Abelian

section ModuleCat

universe w

variable {S : Type w} [Ring S] {X : CyclicObject (ModuleCat.{w} S)} (D : X.InteriorProduct) (n : ℕ)
  {R : Type*} [Ring R] [Linear R (ModuleCat.{w} S)]
  (hX : ∀ n : ℕ, IsUnit ((n + 1 : ℕ) : End (X.toPrecyclic.obj n))) {c : R}
  (hD : ∀ n, D.lieDerivative n = c • 𝟙 _)

include hX hD in
/-- **Detection by the interior product and `I`, on elements.** For a cyclic module, under the
hypotheses of `eq_zero_of_comp_homologyMap_eq_zero_of_comp_homologyMap_toCyclic_eq_zero`, a class of `HHₙ₊₁` which is annihilated by `e`
and by `I` is zero. -/
theorem eq_zero_of_homologyMap_eq_zero_of_homologyMap_toCyclic_eq_zero (hc : IsUnit c)
    {z : ((alternatingFaceMapComplex _).obj X.toSimplicial).homology (n + 1)}
    (he : D.loweringHom.homologyMap n z = 0)
    (hI : homologyMap X.mixedComplex.toCyclic (n + 1 : ℕ)
      ((X.mixedComplexHomologyIso (n + 1)).inv z) = 0) : z = 0 := by
  let H := ((alternatingFaceMapComplex (ModuleCat.{w} S)).obj X.toSimplicial).homology (n + 1)
  -- View the class `z` as a morphism from `S`.
  have hz {M : ModuleCat.{w} S} (g : H ⟶ M) (hg : g z = 0) :
      (ModuleCat.homSelfLinearEquiv ℕ H).symm z ≫ g = 0 := by
    rw [ModuleCat.homSelfLinearEquiv_symm_apply, ModuleCat.ofHom_toSpanSingleton_comp, hg,
      LinearMap.toSpanSingleton_zero, ModuleCat.ofHom_zero]
  exact (LinearEquiv.map_eq_zero_iff _).1
    (D.eq_zero_of_comp_homologyMap_eq_zero_of_comp_homologyMap_toCyclic_eq_zero n hX hD hc _ (hz _ he)
      (hz _ ((ModuleCat.comp_apply _ _ _).trans hI)))

end ModuleCat

end Homology

end InteriorProduct

end TauCeti.CyclicObject
