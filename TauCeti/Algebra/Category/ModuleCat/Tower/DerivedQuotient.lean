/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Injective
public import TauCeti.Algebra.Category.ModuleCat.Tower.DerivedLimit
public import TauCeti.Algebra.Category.ModuleCat.Tower.SeqSMul

/-!
# The tower of derived quotients by products of scalars

Let `a₀, a₁, …` be a sequence of elements of a commutative ring `A` and `Pₙ = a₀ ⋯ aₙ₋₁`. For a
cochain complex `K` of `A`-modules, the derived quotients `K / Pₙ`, that is, the mapping cones of
`Pₙ : K ⟶ K`, form a tower: the transition `K / Pₙ₊₁ ⟶ K / Pₙ` is the map of cones which is
multiplication by `aₙ` on the source copy of `K` and the identity on the target copy. All these
squares commute strictly, so the tower is a complex of towers of modules
(`TauCeti.ModuleTower.quotientTowerComplex`): it is the mapping cone of the map from the tower
`K ←a₀ K ←a₁ K ← ⋯` to the constant tower on `K` given by the `Pₙ`. It preserves quasi-isomorphisms
in `K` and induces a functor `D(A) ⥤ D(ℕᵒᵖ ⥤ ModuleCat A)`
(`TauCeti.ModuleTower.derivedQuotientTower`), to which the derived limit `Rlim` applies.

The maps `K ⟶ K / Pₙ` are compatible with the transitions, so they define a natural map
`M ⟶ Rlim (M / Pₙ)` in `D(A)` (`TauCeti.ModuleTower.toDerivedLimitQuotientTower`). Its composite
with the projection `Rlim (M / Pₙ) ⟶ M / Pₙ` is the canonical map
(`TauCeti.ModuleTower.toDerivedLimitQuotientTower_app_comp_π`). For suitable sequences this is the
derived completion of `M` at a multiplicative subset. The quotients have to be derived: for `A = ℤ`,
`aₙ = p` and `M = ℚ/ℤ`, the ordinary quotients `M / pⁿM` vanish, while the derived limit is the
`p`-adic Tate module `ℤ_p` of `ℚ/ℤ`, placed in degree `-1`.

## Main definitions

* `TauCeti.ModuleTower.quotientTowerComplex a`: the complex of towers `(K / Pₙ)ₙ`, with its terms
  identified by `TauCeti.ModuleTower.quotientTowerComplexEvalIso`.
* `TauCeti.ModuleTower.derivedQuotientTower a`: the induced functor on derived categories.
* `TauCeti.ModuleTower.toDerivedLimitQuotientTower a`: the natural map `M ⟶ Rlim (M / Pₙ)`.
* `TauCeti.ModuleTower.derivedLimitQuotientTowerπ`: the projections `Rlim (K / Pₙ) ⟶ K / Pₙ`.

## Main results

* `TauCeti.ModuleTower.quasiIso_quotientTowerComplex_map`: the tower of derived quotients preserves
  quasi-isomorphisms.
* `TauCeti.ModuleTower.transition_comp_quotientTowerComplexEvalIso_hom`: the transitions of the
  tower.
* `TauCeti.ModuleTower.subsingleton_limOne_quotientTowerComplex`: for a complex of injective modules
  the terms of the tower have vanishing `lim¹`, so its derived limit is its termwise limit.
* `TauCeti.ModuleTower.derivedLimitQuotientTowerπ_comp_transition`,
  `TauCeti.ModuleTower.toDerivedLimitQuotientTower_app_comp_π`: the projections are compatible with
  the transitions and with the maps `K ⟶ K / Pₙ`.

## References

* [Stacks Project, Section 15.93](https://stacks.math.columbia.edu/tag/091N), for derived limits of
  derived quotients as derived completions.
* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Appendix B,
  Paragraph B.1.
-/

public section

noncomputable section

open CategoryTheory Limits DerivedCategory CochainComplex Opposite Finset

universe w w' v u

namespace TauCeti

namespace ModuleTower

section Complex

variable {A : Type u} [CommRing A] (a : ℕ → A)

variable (A) in
/-- The termwise limit of the constant tower on a complex `K` is `K`, naturally in `K`. -/
def constLimComplexIso : 𝟭 (CochainComplex (ModuleCat.{v} A) ℤ) ≅
    (Functor.const ℕᵒᵖ).mapHomologicalComplex _ ⋙ limComplexFunctor A :=
  NatIso.ofComponents (fun K ↦ HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ constLimIso.app (K.X n)) fun i j _ ↦ (constLimIso.hom.naturality (K.d i j)).symm)
    fun f ↦ by
      ext n : 1
      exact constLimIso.hom.naturality (f.f n)

/-- In each degree, `constLimComplexIso` is the isomorphism `constLimIso` for modules. -/
@[simp]
theorem constLimComplexIso_hom_app_f (K : CochainComplex (ModuleCat.{v} A) ℤ) (n : ℤ) :
    ((constLimComplexIso A).hom.app K).f n = constLimIso.hom.app (K.X n) :=
  (rfl)

/-- The tower of derived quotients `K / (a₀ ⋯ aₙ₋₁)` of a complex `K`, as a complex of towers: the
mapping cone of the map `(a₀ ⋯ aₙ₋₁)ₙ` from the tower `K ←a₀ K ←a₁ K ← ⋯` to the constant tower. -/
@[expose]
def quotientTowerComplex :
    CochainComplex (ModuleCat.{v} A) ℤ ⥤ CochainComplex (ModuleTower.{v} A) ℤ :=
  NatTrans.mappingConeFunctor (NatTrans.mapHomologicalComplex (seqSMulToConst a) (.up ℤ))

/-- The tower of derived quotients preserves quasi-isomorphisms. -/
instance quasiIso_quotientTowerComplex_map {K L : CochainComplex (ModuleCat.{v} A) ℤ} (f : K ⟶ L)
    [QuasiIso f] : QuasiIso ((quotientTowerComplex a).map f) := by
  have h₁ : QuasiIso (((seqSMul a).mapHomologicalComplex (.up ℤ)).map f) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology f _
  have h₂ : QuasiIso (((Functor.const ℕᵒᵖ : ModuleCat.{v} A ⥤ _).mapHomologicalComplex
      (.up ℤ)).map f) :=
    HomologicalComplex.quasiIso_map_of_preservesHomology f _
  exact mappingCone.quasiIso_map _ _ _ _
    ((NatTrans.mapHomologicalComplex (seqSMulToConst a) (.up ℤ)).naturality f).symm

/-- The maps `K ⟶ K / (a₀ ⋯ aₙ₋₁)`, as a natural map from the constant tower on `K` to the tower of
derived quotients. -/
def quotientTowerComplexInr :
    (Functor.const ℕᵒᵖ : ModuleCat.{v} A ⥤ ModuleTower.{v} A).mapHomologicalComplex (.up ℤ) ⟶
      quotientTowerComplex a where
  app K := mappingCone.inr ((NatTrans.mapHomologicalComplex (seqSMulToConst a) (.up ℤ)).app K)
  naturality K L f := by
    exact (mappingCone.triangleMap _ _ _ _
      ((NatTrans.mapHomologicalComplex (seqSMulToConst a) (.up ℤ)).naturality f).symm).comm₂.symm

/-- The natural map from `K` to the termwise limit of its derived quotients `K / (a₀ ⋯ aₙ₋₁)`. -/
def toLimQuotientTowerComplex :
    𝟭 (CochainComplex (ModuleCat.{v} A) ℤ) ⟶ quotientTowerComplex a ⋙ limComplexFunctor A :=
  (constLimComplexIso A).hom ≫ Functor.whiskerRight (quotientTowerComplexInr a) _

/-- The map to the termwise limit is the limit of the inclusions into the mapping cones, applied to
constant families. -/
theorem toLimQuotientTowerComplex_app (K : CochainComplex (ModuleCat.{v} A) ℤ) :
    (toLimQuotientTowerComplex a).app K =
      (constLimComplexIso A).hom.app K ≫ (limComplexFunctor A).map (mappingCone.inr
        ((NatTrans.mapHomologicalComplex (seqSMulToConst a) (.up ℤ)).app K)) :=
  (rfl)

/-- The natural map from `K` to the homotopy limit of its derived quotients `K / (a₀ ⋯ aₙ₋₁)`. -/
def toHomotopyLimitQuotientTowerComplex :
    𝟭 (CochainComplex (ModuleCat.{v} A) ℤ) ⟶ quotientTowerComplex a ⋙ homotopyLimitFunctor A where
  app K := (toLimQuotientTowerComplex a).app K ≫ homotopyLimitLift _
  naturality K L f := by
    refine ((toLimQuotientTowerComplex a).naturality_assoc f (homotopyLimitLift _)).trans ?_
    simp only [Functor.comp_map, Category.assoc, homotopyLimitLift_naturality]

/-- The map to the homotopy limit factors through the termwise limit. -/
theorem toHomotopyLimitQuotientTowerComplex_app (K : CochainComplex (ModuleCat.{v} A) ℤ) :
    (toHomotopyLimitQuotientTowerComplex a).app K =
      (toLimQuotientTowerComplex a).app K ≫ homotopyLimitLift _ :=
  (rfl)

/-- A tower which is a direct sum of two towers with vanishing `lim¹` has vanishing `lim¹`. -/
private theorem subsingleton_limOne_of_add_eq_id {F G H : ModuleTower.{v} A}
    (hG : Subsingleton G.limOne) (hH : Subsingleton H.limOne)
    (p : F ⟶ G) (i : G ⟶ F) (q : F ⟶ H) (j : H ⟶ F) (h : p ≫ i + q ≫ j = 𝟙 F) :
    Subsingleton F.limOne := by
  refine ⟨fun x y ↦ ?_⟩
  have hx (z : F.limOne) : z = limOneMap i (limOneMap p z) + limOneMap j (limOneMap q z) := by
    have := LinearMap.congr_fun (congrArg limOneMap h) z
    simpa using this.symm
  rw [hx x, hx y, Subsingleton.elim (limOneMap p x) (limOneMap p y),
    Subsingleton.elim (limOneMap q x) (limOneMap q y)]

/-- For a complex `J` of injective modules, the terms of the tower of derived quotients of `J` have
vanishing `lim¹`. -/
theorem subsingleton_limOne_quotientTowerComplex (J : CochainComplex (ModuleCat.{v} A) ℤ)
    [∀ n, Injective (J.X n)] (n : ℤ) :
    Subsingleton (((quotientTowerComplex a).obj J).X n).limOne := by
  have := Module.injective_module_of_injective_object A (J.X (n + 1))
  exact subsingleton_limOne_of_add_eq_id (subsingleton_limOne_seqSMul a (J.X (n + 1)))
    (subsingleton_limOne_const (J.X n)) _ _ _ _ (mappingCone.id_X _ n (n + 1) rfl)

end Complex

section Level

variable {A : Type u} [CommRing A] (a : ℕ → A)

/-- The `n`-th level of the constant tower on `K` is `K`. -/
private def evalConstIso (n : ℕ) (K : CochainComplex (ModuleCat.{v} A) ℤ) :
    (((evaluation ℕᵒᵖ (ModuleCat.{v} A)).obj (op n)).mapHomologicalComplex _).obj
      (((Functor.const ℕᵒᵖ).mapHomologicalComplex (.up ℤ)).obj K) ≅ K :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) fun i j _ ↦
    (Category.id_comp (K.d i j)).trans (Category.comp_id (K.d i j)).symm

/-- The `n`-th level of the tower `K ←a₀ K ←a₁ K ← ⋯` is `K`. -/
private def evalSeqSMulIso (n : ℕ) (K : CochainComplex (ModuleCat.{v} A) ℤ) :
    (((evaluation ℕᵒᵖ (ModuleCat.{v} A)).obj (op n)).mapHomologicalComplex _).obj
      (((seqSMul a).mapHomologicalComplex (.up ℤ)).obj K) ≅ K :=
  HomologicalComplex.Hom.isoOfComponents (fun _ ↦ Iso.refl _) fun i j _ ↦
    (Category.id_comp (K.d i j)).trans (Category.comp_id (K.d i j)).symm

private theorem evalSeqSMulIso_comm (n : ℕ) (K : CochainComplex (ModuleCat.{v} A) ℤ) :
    (((evaluation ℕᵒᵖ (ModuleCat.{v} A)).obj (op n)).mapHomologicalComplex _).map
        ((NatTrans.mapHomologicalComplex (seqSMulToConst a) (.up ℤ)).app K) ≫
      (evalConstIso n K).hom = (evalSeqSMulIso a n K).hom ≫ ((∏ k ∈ range n, a k) • 𝟙 K) := by
  ext i : 1
  exact ((Category.comp_id _).trans (seqSMulToConst_app_app a (K.X i) n)).trans
    (Category.id_comp ((∏ k ∈ range n, a k) • 𝟙 (K.X i))).symm

/-- `TauCeti.ModuleTower.quotientTowerComplexEvalIso`, with the complex of towers written as a
mapping cone. -/
private def evalConeIso (n : ℕ) (K : CochainComplex (ModuleCat.{v} A) ℤ) :
    (((evaluation ℕᵒᵖ (ModuleCat.{v} A)).obj (op n)).mapHomologicalComplex _).obj
      (mappingCone ((NatTrans.mapHomologicalComplex (seqSMulToConst a) (.up ℤ)).app K)) ≅
        mappingCone ((∏ k ∈ range n, a k) • 𝟙 K) :=
  mappingCone.mapHomologicalComplexIso _ _ ≪≫
    mappingCone.mapIso (evalSeqSMulIso a n K) (evalConstIso n K) (evalSeqSMulIso_comm a n K)

private theorem map_inr_comp_evalConeIso (n : ℕ) (K : CochainComplex (ModuleCat.{v} A) ℤ) :
    (((evaluation ℕᵒᵖ (ModuleCat.{v} A)).obj (op n)).mapHomologicalComplex _).map
      (mappingCone.inr ((NatTrans.mapHomologicalComplex (seqSMulToConst a) (.up ℤ)).app K)) ≫
        (evalConeIso a n K).hom = (evalConstIso n K).hom ≫ mappingCone.inr _ := by
  rw [evalConeIso, Iso.trans_hom, ← Category.assoc, mappingCone.map_inr]
  exact (mappingCone.triangleMap _ _ _ _ (evalSeqSMulIso_comm a n K)).comm₂

/-- The `n`-th level of the tower of derived quotients of `K` is the mapping cone of
`a₀ ⋯ aₙ₋₁ : K ⟶ K`. -/
def quotientTowerComplexEvalIso (n : ℕ) (K : CochainComplex (ModuleCat.{v} A) ℤ) :
    (((evaluation ℕᵒᵖ (ModuleCat.{v} A)).obj (op n)).mapHomologicalComplex _).obj
      ((quotientTowerComplex a).obj K) ≅ mappingCone ((∏ k ∈ range n, a k) • 𝟙 K) :=
  evalConeIso a n K

/-- Two composites of maps of mapping cones agree when the composites of their components do. -/
private theorem map_comp_map_eq {K₁ L₁ K₂ L₂ K₂' L₂' K₃ L₃ : CochainComplex (ModuleCat.{v} A) ℤ}
    {φ₁ : K₁ ⟶ L₁} {φ₂ : K₂ ⟶ L₂} {φ₂' : K₂' ⟶ L₂'} {φ₃ : K₃ ⟶ L₃}
    {f : K₁ ⟶ K₂} {g : L₁ ⟶ L₂} (h : φ₁ ≫ g = f ≫ φ₂) {f₁ : K₂ ⟶ K₃} {g₁ : L₂ ⟶ L₃}
    (h₁ : φ₂ ≫ g₁ = f₁ ≫ φ₃) {f' : K₁ ⟶ K₂'} {g' : L₁ ⟶ L₂'} (h' : φ₁ ≫ g' = f' ≫ φ₂')
    {f₁' : K₂' ⟶ K₃} {g₁' : L₂' ⟶ L₃} (h₁' : φ₂' ≫ g₁' = f₁' ≫ φ₃)
    (hf : f ≫ f₁ = f' ≫ f₁') (hg : g ≫ g₁ = g' ≫ g₁') :
    mappingCone.map _ _ f g h ≫ mappingCone.map _ _ f₁ g₁ h₁ =
      mappingCone.map _ _ f' g' h' ≫ mappingCone.map _ _ f₁' g₁' h₁' := by
  rw [← mappingCone.map_comp, ← mappingCone.map_comp]
  congr 1

/-- The square inducing the transition `K / (a₀ ⋯ aₙ) ⟶ K / (a₀ ⋯ aₙ₋₁)` commutes. -/
theorem prod_range_succ_smul_id_comp_id (n : ℕ) (K : CochainComplex (ModuleCat.{v} A) ℤ) :
    ((∏ k ∈ range (n + 1), a k) • 𝟙 K) ≫ 𝟙 K = (a n • 𝟙 K) ≫ ((∏ k ∈ range n, a k) • 𝟙 K) := by
  rw [Category.comp_id, Linear.smul_comp, Category.id_comp, smul_smul, mul_comm, prod_range_succ]

private theorem evalConeIso_transition (n : ℕ) (K : CochainComplex (ModuleCat.{v} A) ℤ) :
    (NatTrans.mapHomologicalComplex
        ((evaluation ℕᵒᵖ (ModuleCat.{v} A)).map (homOfLE (Nat.le_succ n)).op) _).app
          (mappingCone ((NatTrans.mapHomologicalComplex (seqSMulToConst a) (.up ℤ)).app K)) ≫
            (evalConeIso a n K).hom =
      (evalConeIso a (n + 1) K).hom ≫
        mappingCone.map _ _ (a n • 𝟙 K) (𝟙 K) (prod_range_succ_smul_id_comp_id a n K) := by
  rw [evalConeIso, evalConeIso, Iso.trans_hom, Iso.trans_hom, Category.assoc,
    mappingCone.mapHomologicalComplexIso_hom_naturality_assoc]
  congr 1
  refine map_comp_map_eq _ (evalSeqSMulIso_comm a n K) (evalSeqSMulIso_comm a (n + 1) K) _ ?_ ?_
  · ext i : 1
    exact (Category.comp_id _).trans ((Functor.ofOpSequence_map_homOfLE_succ _ n).trans
      (Category.id_comp (a n • 𝟙 (K.X i))).symm)
  · ext i : 1
    rfl

/-- The transition `K / (a₀ ⋯ aₙ) ⟶ K / (a₀ ⋯ aₙ₋₁)` of the tower of derived quotients is the map of
mapping cones given by `aₙ : K ⟶ K` on the source and the identity on the target. -/
theorem transition_comp_quotientTowerComplexEvalIso_hom (n : ℕ)
    (K : CochainComplex (ModuleCat.{v} A) ℤ) :
    (NatTrans.mapHomologicalComplex
        ((evaluation ℕᵒᵖ (ModuleCat.{v} A)).map (homOfLE (Nat.le_succ n)).op) _).app
          ((quotientTowerComplex a).obj K) ≫ (quotientTowerComplexEvalIso a n K).hom =
      (quotientTowerComplexEvalIso a (n + 1) K).hom ≫
        mappingCone.map _ _ (a n • 𝟙 K) (𝟙 K) (prod_range_succ_smul_id_comp_id a n K) :=
  evalConeIso_transition a n K

/-- The map from `K` to the homotopy limit, followed by the projection to the `n`-th level, is the
inclusion of `K` into the mapping cone of `a₀ ⋯ aₙ₋₁ : K ⟶ K`. -/
theorem toHomotopyLimitQuotientTowerComplex_app_comp_evalIso_hom (n : ℕ)
    (K : CochainComplex (ModuleCat.{v} A) ℤ) :
    (toHomotopyLimitQuotientTowerComplex a).app K ≫ homotopyLimitFst _ ≫
      (NatTrans.mapHomologicalComplex (productπ A n) _).app _ ≫
        (quotientTowerComplexEvalIso a n K).hom = mappingCone.inr _ := by
  have h : (toHomotopyLimitQuotientTowerComplex a).app K ≫ homotopyLimitFst _ ≫
      (NatTrans.mapHomologicalComplex (productπ A n) _).app _ =
        (evalConstIso n K).inv ≫
          (((evaluation ℕᵒᵖ (ModuleCat.{v} A)).obj (op n)).mapHomologicalComplex _).map
            ((quotientTowerComplexInr a).app K) := by
    simp only [toHomotopyLimitQuotientTowerComplex, Category.assoc]
    rw [homotopyLimitLift_comp_homotopyLimitFst_assoc]
    ext i x
    -- Both sides send `x` to the `n`-th component of `inr` at `x`: the left side applies `inr` to
    -- the constant family with value `x` and projects to the `n`-th coordinate.
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, limComplexι_app_f, limι_app]
    refine (congrFun (coe_limMap_apply (((quotientTowerComplexInr a).app K).f i)
      ((constLimIso.hom.app (K.X i)).hom x)) n).trans ((productMap_apply _ _ n).trans ?_)
    rw [constLimIso_hom_app]
    exact congrArg ((((quotientTowerComplexInr a).app K).f i).app (op n)).hom
      (constToLim_apply_coe (K.X i) x n)
  rw [reassoc_of% h, Iso.inv_comp_eq]
  exact map_inr_comp_evalConeIso a n K

end Level

section Derived

variable {A : Type u} [CommRing A] (a : ℕ → A)
  [HasDerivedCategory.{w} (ModuleTower.{v} A)] [HasDerivedCategory.{w'} (ModuleCat.{v} A)]

omit [HasDerivedCategory.{w'} (ModuleCat.{v} A)] in
/-- The tower of derived quotients inverts quasi-isomorphisms after localization. -/
theorem quasiIso_isInvertedBy_quotientTowerComplex_comp_Q :
    (HomologicalComplex.quasiIso (ModuleCat.{v} A) (ComplexShape.up ℤ)).IsInvertedBy
      (quotientTowerComplex a ⋙ DerivedCategory.Q) := fun _ _ f hf ↦ by
  have : QuasiIso f := hf
  dsimp only [Functor.comp_map]
  infer_instance

/-- The functor `D(A) ⥤ D(ℕᵒᵖ ⥤ ModuleCat A)` sending `M` to the tower of its derived quotients
`M / (a₀ ⋯ aₙ₋₁)`, induced by `TauCeti.ModuleTower.quotientTowerComplex`. -/
def derivedQuotientTower :
    DerivedCategory (ModuleCat.{v} A) ⥤ DerivedCategory (ModuleTower.{v} A) :=
  Localization.lift _ (quasiIso_isInvertedBy_quotientTowerComplex_comp_Q a)
    (DerivedCategory.Q (C := ModuleCat.{v} A))

/-- On a complex `K`, the tower of derived quotients is computed by the mapping cones of the
`a₀ ⋯ aₙ₋₁ : K ⟶ K`. -/
def derivedQuotientTowerFactors :
    DerivedCategory.Q ⋙ derivedQuotientTower a ≅ quotientTowerComplex a ⋙ DerivedCategory.Q :=
  Localization.fac _ (quasiIso_isInvertedBy_quotientTowerComplex_comp_Q a) _

/-- On a complex `K`, the derived limit of the derived quotients is computed by the homotopy limit
of the mapping cones of the `a₀ ⋯ aₙ₋₁ : K ⟶ K`. -/
def derivedLimitQuotientTowerFactors :
    DerivedCategory.Q ⋙ derivedQuotientTower a ⋙ derivedLimit A ≅
      (quotientTowerComplex a ⋙ homotopyLimitFunctor A) ⋙ DerivedCategory.Q :=
  Functor.isoWhiskerRight (derivedQuotientTowerFactors a) (derivedLimit A) ≪≫
    Functor.isoWhiskerLeft (quotientTowerComplex a) (derivedLimitFactors A)

/-- The inverse of `derivedLimitQuotientTowerFactors` in terms of the identifications for the
derived limit and for the tower of derived quotients. -/
theorem derivedLimitQuotientTowerFactors_inv_app (K : CochainComplex (ModuleCat.{v} A) ℤ) :
    (derivedLimitQuotientTowerFactors a).inv.app K =
      (derivedLimitFactors A).inv.app ((quotientTowerComplex a).obj K) ≫
        (derivedLimit A).map ((derivedQuotientTowerFactors a).inv.app K) :=
  (rfl)

/-- The natural map `M ⟶ Rlim (M / (a₀ ⋯ aₙ₋₁))` from an object of `D(A)` to the derived limit of
its derived quotients. -/
def toDerivedLimitQuotientTower :
    𝟭 (DerivedCategory (ModuleCat.{v} A)) ⟶ derivedQuotientTower a ⋙ derivedLimit A :=
  letI : Localization.Lifting (DerivedCategory.Q (C := ModuleCat.{v} A))
      (HomologicalComplex.quasiIso (ModuleCat.{v} A) (ComplexShape.up ℤ))
      ((quotientTowerComplex a ⋙ homotopyLimitFunctor A) ⋙ DerivedCategory.Q)
      (derivedQuotientTower a ⋙ derivedLimit A) := ⟨derivedLimitQuotientTowerFactors a⟩
  Localization.liftNatTrans DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{v} A) (ComplexShape.up ℤ)) DerivedCategory.Q
    ((quotientTowerComplex a ⋙ homotopyLimitFunctor A) ⋙ DerivedCategory.Q) _ _
    (Functor.whiskerRight (toHomotopyLimitQuotientTowerComplex a) DerivedCategory.Q)

/-- On a complex, the map to the derived limit is the map to the homotopy limit. -/
theorem toDerivedLimitQuotientTower_app (K : CochainComplex (ModuleCat.{v} A) ℤ) :
    (toDerivedLimitQuotientTower a).app (Q.obj K) =
      Q.map ((toHomotopyLimitQuotientTowerComplex a).app K) ≫
        (derivedLimitQuotientTowerFactors a).inv.app K := by
  rw [toDerivedLimitQuotientTower, Localization.liftNatTrans_app]
  exact Category.id_comp _

/-- The projection `Rlim (K / (a₀ ⋯ aₙ₋₁)) ⟶ K / (a₀ ⋯ aₙ₋₁)` onto the mapping cone of
`a₀ ⋯ aₙ₋₁ : K ⟶ K`. -/
def derivedLimitQuotientTowerπ (K : CochainComplex (ModuleCat.{v} A) ℤ) (n : ℕ) :
    (derivedLimit A).obj ((derivedQuotientTower a).obj (Q.obj K)) ⟶
      Q.obj (mappingCone ((∏ k ∈ range n, a k) • 𝟙 K)) :=
  (derivedLimit A).map ((derivedQuotientTowerFactors a).hom.app K) ≫
    derivedLimitπ ((quotientTowerComplex a).obj K) n ≫
      Q.map (quotientTowerComplexEvalIso a n K).hom

/-- The projections of the derived limit are compatible with the transitions
`K / (a₀ ⋯ aₙ) ⟶ K / (a₀ ⋯ aₙ₋₁)`. -/
@[reassoc]
theorem derivedLimitQuotientTowerπ_comp_transition (K : CochainComplex (ModuleCat.{v} A) ℤ)
    (n : ℕ) :
    derivedLimitQuotientTowerπ a K (n + 1) ≫
      Q.map (mappingCone.map _ _ (a n • 𝟙 K) (𝟙 K) (prod_range_succ_smul_id_comp_id a n K)) =
        derivedLimitQuotientTowerπ a K n := by
  simp only [derivedLimitQuotientTowerπ, Category.assoc, ← Functor.map_comp]
  rw [← transition_comp_quotientTowerComplexEvalIso_hom, Functor.map_comp,
    ← derivedLimitπ_comp_transition _ n, Category.assoc]

/-- The composite `K ⟶ Rlim (K / (a₀ ⋯ aₙ₋₁)) ⟶ K / (a₀ ⋯ aₙ₋₁)` is the inclusion of `K` into the
mapping cone. -/
@[reassoc (attr := simp)]
theorem toDerivedLimitQuotientTower_app_comp_π (K : CochainComplex (ModuleCat.{v} A) ℤ) (n : ℕ) :
    (toDerivedLimitQuotientTower a).app (Q.obj K) ≫ derivedLimitQuotientTowerπ a K n =
      Q.map (mappingCone.inr _) := by
  rw [← toHomotopyLimitQuotientTowerComplex_app_comp_evalIso_hom a n K,
    toDerivedLimitQuotientTower_app, derivedLimitQuotientTowerπ, derivedLimitπ_def]
  simp [derivedLimitQuotientTowerFactors]

end Derived

end ModuleTower

end TauCeti
