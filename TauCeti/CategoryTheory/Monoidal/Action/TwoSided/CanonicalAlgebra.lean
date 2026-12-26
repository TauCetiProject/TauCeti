/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily.Adjoint
public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.End
public import TauCeti.CategoryTheory.Monoidal.Action.TwoSided.Action
public import TauCeti.CategoryTheory.Semisimple.DualBasis
import TauCeti.CategoryTheory.Adjunction.Linear

/-!
# The canonical algebra of a monoidal category

Let `C` be a `k`-linear monoidal category with finite biproducts, acted on by `C ⊠ Cᴹᵒᵖ` through
`(X ⊠ Y) ⊙ Z ≅ X ⊗ (Z ⊗ Y)`. The **canonical algebra** `A` of `C` is the internal endomorphism
object of the unit `𝟙_ C` for this action: it represents the functor `M ↦ (M ⊙ 𝟙_ C ⟶ 𝟙_ C)` on
`C ⊠ Cᴹᵒᵖ`. In particular `(X ⊠ Y ⟶ A) ≃ (X ⊗ Y ⟶ 𝟙_ C)`. Its multiplication and unit are the
composition and the identity of internal endomorphisms.

The representing object exists when `C` has a finite split simple family `S`, for example when `C`
is a fusion category over an algebraically closed field. If the `S i` have left duals, `A` is the
direct sum of the objects `S i ⊠ ᘁ(S i)`. The definition of `A` does not refer to the family. The
inclusion of `S i ⊠ ᘁ(S i)` corresponds to the evaluation `S i ⊗ ᘁ(S i) ⟶ 𝟙_ C`, and is the value at
`S i` of a family of morphisms `X ⊠ ᘁX ⟶ A`, dinatural in `X`.

The right modules over the canonical algebra are used in the proof of the categorical form of
Radford's formula, which compares the fourth dual with the identity.

## Main declarations

* `TauCeti.DeligneProduct.isLeftAdjoint_actionRight`: the two-sided action has internal Homs if `C`
  has a finite split simple family, with an instance for finite semisimple categories with finitely
  many simple classes over an algebraically closed field;
* `TauCeti.canonicalAlgebra`: the canonical algebra, an algebra object of `C ⊠ Cᴹᵒᵖ`;
* `TauCeti.canonicalAlgebra.eval`: its evaluation, with `TauCeti.canonicalAlgebra.mul_eval` and
  `TauCeti.canonicalAlgebra.one_eval` characterizing the multiplication and the unit;
* `TauCeti.canonicalAlgebra.homEquiv` and `TauCeti.canonicalAlgebra.pairHomEquiv`: the morphisms to
  the canonical algebra;
* `TauCeti.canonicalAlgebra.ofLeftDual`: the morphism `X ⊠ ᘁX ⟶ A`, dinatural in `X` by
  `TauCeti.canonicalAlgebra.map_tmul_ofLeftDual`;
* `TauCeti.canonicalAlgebra.biproductIso`: the decomposition `⨁ i, S i ⊠ ᘁ(S i) ≅ A`.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  Definition 7.9.12 and Example 7.9.14
* P. Etingof, D. Nikshych, V. Ostrik, *An analogue of Radford's S⁴ formula for finite tensor
  categories*, Int. Math. Res. Not. 2004, no. 54, §2
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite Limits
open scoped MonoidalLeftAction

namespace TauCeti

universe w u

namespace DeligneProduct

variable {k : Type w} [CommSemiring k] {C : Type u} [Category.{u} C]
  [Preadditive C] [CategoryTheory.Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C]

/-- **Internal Homs for the two-sided action.** If `C` has a finite split simple family, then
`M ↦ M ⊙ Z` has a right adjoint for every object `Z` of `C`. -/
theorem isLeftAdjoint_actionRight {ι : Type*} [Finite ι] {S : ι → C} (hS : IsSplitSimpleFamily k S)
    (Z : C) : (MonoidalLeftAction.actionRight (DeligneProduct k C Cᴹᵒᵖ) Z).IsLeftAdjoint :=
  have (X Y : C) := hS.moduleFree_hom X Y
  have (X Y : C) := hS.moduleFinite_hom X Y
  (hS.deligneProduct (hS.map (mopFunctor C))).isLeftAdjoint _

end DeligneProduct

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{u} C] [Abelian C]
  [CategoryTheory.Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsFiniteSemisimpleCategory C] [Finite (SimpleClasses C)]
  [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]

/-- Over an algebraically closed field, the two-sided action of `C ⊠ Cᴹᵒᵖ` on a finite semisimple
category `C` with finitely many simple classes, whose simple objects have finite-dimensional
endomorphisms, has internal Homs. -/
instance [HasFiniteBiproducts C] (Z : C) :
    (MonoidalLeftAction.actionRight (DeligneProduct k C Cᴹᵒᵖ) Z).IsLeftAdjoint :=
  DeligneProduct.isLeftAdjoint_actionRight (isSplitSimpleFamily_simpleClasses k) Z

end Fusion

variable (k : Type w) [CommSemiring k] (C : Type u) [Category.{u} C]
  [Preadditive C] [CategoryTheory.Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C]
  [(MonoidalLeftAction.actionRight (DeligneProduct k C Cᴹᵒᵖ) (𝟙_ C)).IsLeftAdjoint]

/-- **The canonical algebra** of `C`: the internal endomorphism object of `𝟙_ C` for the action of
`C ⊠ Cᴹᵒᵖ` on `C` by tensoring on both sides. It is exposed so that constructions for an arbitrary
right adjoint of the action functor apply to it. -/
@[expose] noncomputable def canonicalAlgebra : DeligneProduct k C Cᴹᵒᵖ :=
  (MonoidalLeftAction.actionRight (DeligneProduct k C Cᴹᵒᵖ) (𝟙_ C)).rightAdjoint.obj (𝟙_ C)

namespace canonicalAlgebra

/-- The canonical algebra is an algebra object of `C ⊠ Cᴹᵒᵖ`: its multiplication is the composition
of internal endomorphisms, characterized by `canonicalAlgebra.mul_eval`, and its unit is the
internal identity, characterized by `canonicalAlgebra.one_eval`. -/
noncomputable instance : MonObj (canonicalAlgebra k C) :=
  MonoidalLeftAction.internalEndMonObj (Adjunction.ofIsLeftAdjoint
    (MonoidalLeftAction.actionRight (DeligneProduct k C Cᴹᵒᵖ) (𝟙_ C)))

/-- The evaluation of the canonical algebra at the unit object: the universal morphism from the
action of an object of `C ⊠ Cᴹᵒᵖ` on `𝟙_ C` to `𝟙_ C`. -/
noncomputable def eval : canonicalAlgebra k C ⊙ₗ 𝟙_ C ⟶ 𝟙_ C :=
  MonoidalLeftAction.internalHomEval (Adjunction.ofIsLeftAdjoint _) (𝟙_ C)

open scoped MonObj

/-- The evaluation of the canonical algebra is that of internal Homs. -/
theorem eval_eq : eval k C = MonoidalLeftAction.internalHomEval (Adjunction.ofIsLeftAdjoint
    (MonoidalLeftAction.actionRight (DeligneProduct k C Cᴹᵒᵖ) (𝟙_ C))) (𝟙_ C) :=
  (rfl)

/-- Evaluation after the unit of the canonical algebra is the unitor of the action. -/
@[reassoc (attr := simp)]
theorem one_eval : η[canonicalAlgebra k C] ⊵ₗ 𝟙_ C ≫ eval k C = (λₗ (𝟙_ C)).hom :=
  (congrArg (· ⊵ₗ 𝟙_ C ≫ eval k C) (MonoidalLeftAction.internalEndMonObj_one _)).trans
    (MonoidalLeftAction.internalEndOne_eval _)

/-- Evaluation after the multiplication of the canonical algebra is evaluating twice. -/
@[reassoc (attr := simp)]
theorem mul_eval : μ[canonicalAlgebra k C] ⊵ₗ 𝟙_ C ≫ eval k C =
    (αₗ (canonicalAlgebra k C) (canonicalAlgebra k C) (𝟙_ C)).hom ≫
      canonicalAlgebra k C ⊴ₗ eval k C ≫ eval k C :=
  (congrArg (· ⊵ₗ 𝟙_ C ≫ eval k C) (MonoidalLeftAction.internalEndMonObj_mul _)).trans
    (MonoidalLeftAction.internalHomComp_eval _ _ _)

/-- **The universal property of the canonical algebra**: morphisms from `M` to the canonical algebra
are the morphisms `M ⊙ 𝟙_ C ⟶ 𝟙_ C`. -/
noncomputable def homEquiv (M : DeligneProduct k C Cᴹᵒᵖ) :
    (M ⟶ canonicalAlgebra k C) ≃ₗ[k] (M ⊙ₗ 𝟙_ C ⟶ 𝟙_ C) :=
  let adj := Adjunction.ofIsLeftAdjoint
    (MonoidalLeftAction.actionRight (DeligneProduct k C Cᴹᵒᵖ) (𝟙_ C))
  have := adj.right_adjoint_linear k
  (adj.homLinearEquiv k M (𝟙_ C)).symm

variable {k C}

/-- The bijection `homEquiv` is given by evaluation. -/
@[simp]
theorem homEquiv_apply {M : DeligneProduct k C Cᴹᵒᵖ} (f : M ⟶ canonicalAlgebra k C) :
    homEquiv k C M f = f ⊵ₗ 𝟙_ C ≫ eval k C := by
  let adj := Adjunction.ofIsLeftAdjoint
    (MonoidalLeftAction.actionRight (DeligneProduct k C Cᴹᵒᵖ) (𝟙_ C))
  have := adj.right_adjoint_linear k
  rw [eval_eq, MonoidalLeftAction.internalHomEval_eq_counit_app]
  exact (adj.homLinearEquiv_symm_apply k M (𝟙_ C) f).trans (adj.homEquiv_counit _ _ _)

/-- The defining property of the morphism to the canonical algebra corresponding to `g`. -/
@[reassoc (attr := simp)]
theorem homEquiv_symm_eval {M : DeligneProduct k C Cᴹᵒᵖ} (g : M ⊙ₗ 𝟙_ C ⟶ 𝟙_ C) :
    (homEquiv k C M).symm g ⊵ₗ 𝟙_ C ≫ eval k C = g := by
  rw [← homEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Morphisms to the canonical algebra are determined by their evaluations. -/
theorem hom_ext {M : DeligneProduct k C Cᴹᵒᵖ} {f g : M ⟶ canonicalAlgebra k C}
    (h : f ⊵ₗ 𝟙_ C ≫ eval k C = g ⊵ₗ 𝟙_ C ≫ eval k C) : f = g :=
  (homEquiv k C M).injective (by simpa only [homEquiv_apply] using h)

/-- The bijection `homEquiv` is natural. -/
theorem homEquiv_comp {M N : DeligneProduct k C Cᴹᵒᵖ} (g : M ⟶ N) (f : N ⟶ canonicalAlgebra k C) :
    homEquiv k C M (g ≫ f) = g ⊵ₗ 𝟙_ C ≫ homEquiv k C N f := by
  rw [homEquiv_apply, homEquiv_apply, MonoidalLeftAction.comp_actionHomLeft, Category.assoc]

open DeligneProduct

/-- The object `X ⊠ Y` of the Deligne product. -/
local notation X:70 " ⊠[" k "] " Y:70 =>
  Functor.obj (Mat_.embedding (LinearTensor k _ _)) (LinearTensor.mk X Y)

variable (k) in
/-- **Morphisms from a pair to the canonical algebra**: the morphisms `X ⊠ Y ⟶ A` are the morphisms
`X ⊗ Y ⟶ 𝟙_ C`. The bijection is natural by `canonicalAlgebra.pairHomEquiv_comp`. -/
noncomputable def pairHomEquiv (X : C) (Y : Cᴹᵒᵖ) :
    (X ⊠[k] Y ⟶ canonicalAlgebra k C) ≃ₗ[k] (X ⊗ unmop Y ⟶ 𝟙_ C) :=
  homEquiv k C _ ≪≫ₗ
    Linear.homCongr k (actionObjPairIso k X Y (𝟙_ C) ≪≫ whiskerLeftIso X (λ_ (unmop Y)))
      (Iso.refl _)

/-- The bijection `pairHomEquiv` is given by evaluation, through `(X ⊠ Y) ⊙ 𝟙_ C ≅ X ⊗ Y`. -/
theorem pairHomEquiv_apply {X : C} {Y : Cᴹᵒᵖ}
    (f : X ⊠[k] Y ⟶ canonicalAlgebra k C) :
    pairHomEquiv k X Y f = X ◁ (λ_ (unmop Y)).inv ≫ (actionObjPairIso k X Y (𝟙_ C)).inv ≫
      f ⊵ₗ 𝟙_ C ≫ eval k C := by
  simp [pairHomEquiv, homEquiv_apply, Linear.homCongr_apply]

/-- The bijection `pairHomEquiv` is natural in both components of the pair. -/
theorem pairHomEquiv_comp {X X' : C} {Y Y' : Cᴹᵒᵖ} (f : X ⟶ X') (g : Y ⟶ Y')
    (h : X' ⊠[k] Y' ⟶ canonicalAlgebra k C) :
    pairHomEquiv k X Y ((Mat_.embedding _).map (LinearTensor.tmul f g) ≫ h) =
      (f ⊗ₘ g.unmop) ≫ pairHomEquiv k X' Y' h := by
  rw [pairHomEquiv_apply, pairHomEquiv_apply, MonoidalLeftAction.comp_actionHomLeft, Category.assoc,
    actionObjPairIso_inv_naturality_assoc]
  simp only [tensorHom_def, Category.assoc, ← whiskerLeft_comp_assoc, leftUnitor_inv_naturality,
    whisker_exchange_assoc]

variable (k) in
/-- The morphism `X ⊠ ᘁX ⟶ A` to the canonical algebra corresponding to the evaluation
`X ⊗ ᘁX ⟶ 𝟙_ C`. -/
noncomputable def ofLeftDual (X : C) [HasLeftDual X] :
    X ⊠[k] (mop (ᘁX : C)) ⟶ canonicalAlgebra k C :=
  (pairHomEquiv k X (mop (ᘁX : C))).symm (ε_ (ᘁX : C) X)

/-- The defining property of `ofLeftDual`. -/
@[simp]
theorem pairHomEquiv_ofLeftDual (X : C) [HasLeftDual X] :
    pairHomEquiv k X (mop (ᘁX : C)) (ofLeftDual k X) = ε_ (ᘁX : C) X :=
  LinearEquiv.apply_symm_apply _ _

/-- Evaluation after `ofLeftDual` is the evaluation `X ⊗ ᘁX ⟶ 𝟙_ C`, through
`(X ⊠ ᘁX) ⊙ 𝟙_ C ≅ X ⊗ ᘁX`. -/
@[reassoc (attr := simp)]
theorem ofLeftDual_eval (X : C) [HasLeftDual X] :
    ofLeftDual k X ⊵ₗ 𝟙_ C ≫ eval k C =
      (actionObjPairIso k X (mop (ᘁX : C)) (𝟙_ C)).hom ≫ X ◁ (λ_ (ᘁX : C)).hom ≫ ε_ (ᘁX : C) X := by
  rw [← pairHomEquiv_ofLeftDual (k := k), pairHomEquiv_apply]
  simp

/-- The morphisms `X ⊠ ᘁX ⟶ A` are dinatural in `X`. -/
@[reassoc]
theorem map_tmul_ofLeftDual {X X' : C} [HasLeftDual X] [HasLeftDual X'] (f : X ⟶ X') :
    (Mat_.embedding _).map (LinearTensor.tmul f (𝟙 (mop (ᘁX' : C)))) ≫ ofLeftDual k X' =
      (Mat_.embedding _).map (LinearTensor.tmul (𝟙 X) (leftAdjointMate f).mop) ≫
        ofLeftDual k X := by
  apply (pairHomEquiv k X (mop (ᘁX' : C))).injective
  rw [pairHomEquiv_comp, pairHomEquiv_comp, pairHomEquiv_ofLeftDual, pairHomEquiv_ofLeftDual]
  simp [leftAdjointMate_comp_evaluation]

section Decomposition

variable {ι : Type*} [Finite ι] {S : ι → C}

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [(MonoidalLeftAction.actionRight (DeligneProduct k C Cᴹᵒᵖ) (𝟙_ C)).IsLeftAdjoint] in
/-- Every morphism from `S i ⊠ Z` to `⨁ l, S l ⊠ Y l` is `𝟙 ⊠ h` into the `i`-th summand. -/
private theorem exists_map_tmul_comp_ι (hS : IsSplitSimpleFamily k S) (Y : ι → Cᴹᵒᵖ) (i : ι)
    (Z : Cᴹᵒᵖ) (g : S i ⊠[k] Z ⟶ ⨁ fun l ↦ S l ⊠[k] Y l) :
    ∃ h : Z ⟶ Y i, (Mat_.embedding _).map (LinearTensor.tmul (𝟙 (S i)) h) ≫
      biproduct.ι (fun l ↦ S l ⊠[k] Y l) i = g := by
  classical
  have := Fintype.ofFinite ι
  -- There are no morphisms to the other summands.
  have hg : g = (g ≫ biproduct.π (fun l ↦ S l ⊠[k] Y l) i) ≫
      biproduct.ι (fun l ↦ S l ⊠[k] Y l) i := by
    refine biproduct.hom_ext _ _ fun l ↦ ?_
    by_cases hl : i = l
    · subst hl
      simp
    · have : Subsingleton (S i ⟶ S l) := hS.homOrthogonal hl
      have : Subsingleton ((⟨S i, Z⟩ : LinearTensor k C Cᴹᵒᵖ) ⟶ ⟨S l, Y l⟩) := inferInstance
      have := ((Mat_.embedding (LinearTensor k C Cᴹᵒᵖ)).map_surjective (X := ⟨S i, Z⟩)
        (Y := ⟨S l, Y l⟩)).subsingleton
      exact Subsingleton.elim _ _
  -- The first tensor factor of a morphism to `S i ⊠ Y i` is a scalar.
  obtain ⟨t, ht⟩ := (Mat_.embedding (LinearTensor k C Cᴹᵒᵖ)).map_surjective
    (g ≫ biproduct.π (fun l ↦ S l ⊠[k] Y l) i)
  obtain ⟨h, rfl⟩ := LinearTensor.surjective_tmul_id (hS.bijective_algebraMap i).2 Z (Y i) t
  exact ⟨h, by rw [ht, ← hg]⟩

variable [∀ i, HasLeftDual (S i)]

/-- For a finite split simple family `S` the morphisms `S i ⊠ ᘁ(S i) ⟶ A` form a direct sum
decomposition of the canonical algebra. -/
private theorem isIso_desc_ofLeftDual (hS : IsSplitSimpleFamily k S) :
    IsIso (biproduct.desc fun i ↦ ofLeftDual k (S i)) := by
  refine (hS.deligneProduct (hS.map (mopFunctor C))).isIso_of_bijective_comp _ fun ⟨i, j⟩ ↦ ?_
  let φ (g : S i ⊠[k] mop (S j) ⟶ ⨁ fun l ↦ S l ⊠[k] mop (ᘁ(S l) : C)) : S i ⊗ S j ⟶ 𝟙_ C :=
    pairHomEquiv k (S i) (mop (S j)) (g ≫ biproduct.desc fun l ↦ ofLeftDual k (S l))
  let ψ (h : S j ⟶ (ᘁ(S i) : C)) : S i ⊠[k] mop (S j) ⟶ ⨁ fun l ↦ S l ⊠[k] mop (ᘁ(S l) : C) :=
    (Mat_.embedding _).map (LinearTensor.tmul (𝟙 (S i)) h.mop) ≫
      biproduct.ι (fun l ↦ S l ⊠[k] mop (ᘁ(S l) : C)) i
  -- On morphisms `𝟙 ⊠ h` into the `i`-th summand, `φ` is the duality bijection.
  have hφψ (h : S j ⟶ (ᘁ(S i) : C)) : φ (ψ h) = S i ◁ h ≫ ε_ (ᘁ(S i) : C) (S i) := by
    simp only [φ, ψ, Category.assoc, biproduct.ι_desc]
    rw [pairHomEquiv_comp, pairHomEquiv_ofLeftDual, id_tensorHom, Quiver.Hom.unmop_mop]
  have hbij : Function.Bijective (φ ∘ ψ) := by
    convert ((ρ_ (ᘁ(S i) : C)).symm.homToEquiv.trans
      (tensorLeftHomEquiv (S j) (ᘁ(S i) : C) (S i) (𝟙_ C)).symm).bijective using 1
    ext h
    simp [hφψ, tensorLeftHomEquiv, unitors_equal]
  have hψ : Function.Surjective ψ := fun g ↦ by
    obtain ⟨h, hh⟩ := exists_map_tmul_comp_ι hS (fun l ↦ mop (ᘁ(S l) : C)) i (mop (S j)) g
    exact ⟨h.unmop, hh⟩
  have hφ : Function.Bijective φ := by
    refine ⟨fun g g' h ↦ ?_, hbij.2.of_comp⟩
    obtain ⟨h₁, rfl⟩ := hψ g
    obtain ⟨h₂, rfl⟩ := hψ g'
    rw [hbij.1 h]
  exact ((pairHomEquiv k (S i) (mop (S j))).bijective.of_comp_iff' _).1 hφ

/-- **The canonical algebra as a direct sum.** If `S` is a finite split simple family, the canonical
algebra is the direct sum of the objects `S i ⊠ ᘁ(S i)`, by the morphisms `ofLeftDual`. For a fusion
category `C` apply this to `TauCeti.isSplitSimpleFamily_simpleClasses`. -/
noncomputable def biproductIso (hS : IsSplitSimpleFamily k S) :
    ⨁ (fun i ↦ S i ⊠[k] mop (ᘁ(S i) : C)) ≅ canonicalAlgebra k C :=
  have := isIso_desc_ofLeftDual hS
  asIso (biproduct.desc fun i ↦ ofLeftDual k (S i))

/-- The decomposition of the canonical algebra is `ofLeftDual` on each summand. -/
@[reassoc (attr := simp)]
theorem ι_biproductIso_hom (hS : IsSplitSimpleFamily k S) (i : ι) :
    biproduct.ι (fun i ↦ S i ⊠[k] mop (ᘁ(S i) : C)) i ≫ (biproductIso hS).hom =
      ofLeftDual k (S i) :=
  biproduct.ι_desc _ _

end Decomposition

end canonicalAlgebra

end TauCeti
