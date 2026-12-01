/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Center.Induction.End
import TauCeti.CategoryTheory.Monoidal.Rigid.Mate
import TauCeti.CategoryTheory.Semisimple.Multiplicity

/-!
# The universal coend property of `Center.inductionObj`

Let `C` be a finite semisimple right rigid `k`-linear monoidal category over an algebraically closed
field `k`, with finitely many isomorphism classes of simple objects and finite-dimensional simple
endomorphism spaces. Dual to the end structure in
`TauCeti.CategoryTheory.Monoidal.Center.Induction.End`, the finite biproduct

```text
inductionObj X = ⨁ (S : SimpleClasses C), S.repr ⊗ X ⊗ S.reprᘁ
```

also realizes the categorical coend `∫^{Y ∈ C} Y ⊗ X ⊗ Yᘁ`: choosing a decomposition of `Y : C` as
a finite biproduct of simple objects yields a canonical coprojection
`inductionCoendι X Y : Y ⊗ X ⊗ Yᘁ ⟶ inductionObj X` which is dinatural in `Y`
(`g ▷ (X ⊗ Y'ᘁ)` against `Y ◁ X ◁ gᘁ`), independent of the chosen decomposition, and universal
among dinatural cowedges.

On any simple object `S`, composing the coend coprojection `inductionCoendι X S` with the end
projection `inductionEndπ X S` gives the identity of `S ⊗ X ⊗ Sᘁ`
(`CategoryTheory.Center.inductionCoendι_comp_inductionEndπ_of_simple`). Applied to a simple tensor
unit `𝟙_ C`, this exhibits `X` as a canonical retract of `inductionObj X` and underpins the left
adjunction `Center.induction k C ⊣ Center.forget C` (`inductionForgetAdjunction`), dual to the
right adjunction `forgetInductionAdjunction : Center.forget C ⊣ Center.induction k C`.

## Main declarations

* `CategoryTheory.Center.inductionCoendι`: the canonical dinatural coend coprojection
  `Y ⊗ X ⊗ Yᘁ ⟶ inductionObj X`, with dinaturality
  `CategoryTheory.Center.inductionCoendι_dinatural`, evaluation
  `CategoryTheory.Center.inductionCoendι_of_simple` on simple objects and
  `CategoryTheory.Center.inductionCoendι_repr` on simple representatives, dual-basis expansion
  `CategoryTheory.Center.inductionCoendι_comp_π` against summand projections, naturality
  `CategoryTheory.Center.inductionCoendι_comp_inductionMap` in `X`, and splitting
  `CategoryTheory.Center.inductionCoendι_comp_inductionEndπ_of_simple` on simple objects;
* `CategoryTheory.Center.inductionMapDesc`,
  `CategoryTheory.Center.map_ι_comp_inductionMapDesc`,
  `CategoryTheory.Center.map_coendι_comp_inductionMapDesc`,
  `CategoryTheory.Center.inductionObj_map_hom_ext_ι`, and
  `CategoryTheory.Center.inductionObj_map_hom_ext_coendι`: simple-summand assembly out of
  `F.obj (inductionObj X)`, universal coend factorization under a coproduct-preserving functor
  `F : C ⥤ D`, and uniqueness principles;
* `CategoryTheory.Center.inductionCoendι_comp_biproduct_desc` and
  `CategoryTheory.Center.inductionObj_hom_ext_coendι`: universal coend factorization via
  `biproduct.desc` and uniqueness principles in `C`;
* `CategoryTheory.Center.inductionCowedge`,
  `CategoryTheory.Center.isColimitInductionCowedge`,
  `CategoryTheory.Center.hasCoend_inductionBifunctor`, and
  `CategoryTheory.Center.inductionObjIsoCoend`: the cowedge for `inductionBifunctor X` on
  `inductionObj X`, its `IsColimit` and `HasCoend` witnesses, and its natural comparison
  isomorphism with Mathlib's `Limits.coend`.

## References

* P. Etingof, D. Nikshych, V. Ostrik, *On fusion categories*, Ann. of Math. **162** (2005), §§2, 8
* M. Müger, *From subfactors to categories and topology II: The quantum double of tensor
  categories and subfactors*, J. Pure Appl. Algebra **180** (2003), 159–219
* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §§7.13, 9.3
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TauCeti

universe w v u

namespace CategoryTheory.Center

attribute [local instance] Abelian.hasFiniteBiproducts

section CoendCowedge

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [Linear k C] [MonoidalLinear k C] [RightRigidCategory C]
  [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]

include k in
/-- On representatives of simple classes, the biproduct inclusions of `inductionSummand X` satisfy
the coend dinaturality condition by Schur's lemma. -/
private theorem repr_codinatural [Finite (SimpleClasses C)] (X : C) {S T : SimpleClasses C}
    (m : S.repr ⟶ T.repr) :
    m ▷ (X ⊗ T.reprᘁ) ≫ biproduct.ι (inductionSummand X) T =
      S.repr ◁ X ◁ mᘁ ≫ biproduct.ι (inductionSummand X) S := by
  by_cases h : S = T
  · subst h
    obtain ⟨c, rfl⟩ := endomorphism_simple_eq_smul_id k m
    simp [rightAdjointMate]
  · rw [(SimpleClasses.homOrthogonal_repr h).elim m 0]
    simp

variable [Fintype (SimpleClasses C)]

/-- Auxiliary coprojection from `Y ⊗ X ⊗ Yᘁ` into `inductionObj X` associated to a chosen simple
biproduct decomposition of `Y`. -/
private def coendιAux {Y : C} {ι : Type*} [Fintype ι] (a : ι → C) [∀ i, Simple (a i)]
    [HasBiproduct a] (e : Y ≅ ⨁ a) (X : C) : Y ⊗ X ⊗ Yᘁ ⟶ inductionObj X :=
  ∑ i : ι,
    SimpleClasses.decompProj a e i ▷ (X ⊗ Yᘁ) ≫
      (SimpleClasses.classOf (a i)).repr ◁ X ◁ (SimpleClasses.decompIncl a e i)ᘁ ≫
      biproduct.ι (inductionSummand X) (SimpleClasses.classOf (a i))

include k in
/-- `coendιAux` is dinatural with respect to any morphism `g : Y ⟶ Y'`, regardless of which simple
decompositions of `Y` and `Y'` are used. -/
private theorem coendιAux_dinatural {Y Y' : C} {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (a : ι → C) [∀ i, Simple (a i)] [HasBiproduct a] (e : Y ≅ ⨁ a)
    (b : ι' → C) [∀ j, Simple (b j)] [HasBiproduct b] (e' : Y' ≅ ⨁ b)
    (X : C) (g : Y ⟶ Y') :
    g ▷ (X ⊗ Y'ᘁ) ≫ coendιAux b e' X = Y ◁ X ◁ gᘁ ≫ coendιAux a e X := by
  let p := SimpleClasses.decompProj a e
  let q := SimpleClasses.decompIncl a e
  let p' := SimpleClasses.decompProj b e'
  let q' := SimpleClasses.decompIncl b e'
  dsimp only [coendιAux]
  calc g ▷ (X ⊗ Y'ᘁ) ≫ (∑ j, p' j ▷ (X ⊗ Y'ᘁ) ≫
          _ ◁ X ◁ (q' j)ᘁ ≫
          biproduct.ι (inductionSummand X) (SimpleClasses.classOf (b j)))
      = ∑ j, (g ≫ p' j) ▷ (X ⊗ Y'ᘁ) ≫
          _ ◁ X ◁ (q' j)ᘁ ≫
          biproduct.ι (inductionSummand X) (SimpleClasses.classOf (b j)) := by
          simp only [Preadditive.comp_sum, ← comp_whiskerRight_assoc]
    _ = ∑ j, ∑ i, p i ▷ (X ⊗ Y'ᘁ) ≫
          _ ◁ X ◁ (q' j)ᘁ ≫
          ((q i ≫ g ≫ p' j) ▷ (X ⊗ _) ≫
            biproduct.ι (inductionSummand X) (SimpleClasses.classOf (b j))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          conv_lhs =>
            rw [SimpleClasses.hom_eq_sum_decompProj_comp_decompIncl_comp a e (g ≫ p' j)]
          simp only [sum_whiskerRight, Preadditive.sum_comp, p, q]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [comp_whiskerRight_assoc (p i) (q i ≫ g ≫ p' j), whisker_exchange_assoc]
    _ = ∑ j, ∑ i, p i ▷ (X ⊗ Y'ᘁ) ≫
          _ ◁ X ◁ ((q' j)ᘁ ≫ (q i ≫ g ≫ p' j)ᘁ) ≫
          biproduct.ι (inductionSummand X) (SimpleClasses.classOf (a i)) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [repr_codinatural k X (q i ≫ g ≫ p' j),
            ← whiskerLeft_comp_assoc, ← whiskerLeft_comp]
    _ = ∑ i, p i ▷ (X ⊗ Y'ᘁ) ≫
          _ ◁ X ◁ (q i ≫ g)ᘁ ≫
          biproduct.ι (inductionSummand X) (SimpleClasses.classOf (a i)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          conv_rhs =>
            rw [SimpleClasses.hom_eq_sum_comp_decompProj_comp_decompIncl b e' (q i ≫ g),
              rightAdjointMate_sum]
          simp only [comp_rightAdjointMate, whiskerLeft_sum, Preadditive.comp_sum,
            Preadditive.sum_comp, Category.assoc, p', q']
    _ = Y ◁ X ◁ gᘁ ≫ (∑ i, p i ▷ (X ⊗ Yᘁ) ≫
          _ ◁ X ◁ (q i)ᘁ ≫
          biproduct.ι (inductionSummand X) (SimpleClasses.classOf (a i))) := by
          simp only [Preadditive.comp_sum, comp_rightAdjointMate, whiskerLeft_comp,
            ← whisker_exchange_assoc, Category.assoc]

end CoendCowedge

section Coendι

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [Linear k C] [MonoidalLinear k C] [RightRigidCategory C] [IsFiniteSemisimpleCategory C]
  [Fintype (SimpleClasses C)] [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]

/-- The coend coprojection `Y ⊗ X ⊗ Yᘁ ⟶ inductionObj X` constructed from the chosen simple
decomposition of `Y`. See `CategoryTheory.Center.inductionCoendι_dinatural` for the hypotheses
under which it is dinatural in `Y`. -/
def inductionCoendι (X Y : C) : Y ⊗ X ⊗ Yᘁ ⟶ inductionObj X :=
  coendιAux (IsFiniteSemisimpleCategory.chosenSimpleFamily Y)
    (IsFiniteSemisimpleCategory.chosenSimpleIso Y) X

omit [MonoidalPreadditive C] in
private theorem inductionCoendι_eq_coendιAux (X Y : C) :
    inductionCoendι X Y =
      coendιAux (IsFiniteSemisimpleCategory.chosenSimpleFamily Y)
        (IsFiniteSemisimpleCategory.chosenSimpleIso Y) X :=
  rfl

include k in
/-- Dinaturality of `inductionCoendι`: precomposing with `g ▷ (X ⊗ Y'ᘁ)` on the first factor agrees
with precomposing with `Y ◁ X ◁ gᘁ` on the third factor. -/
@[reassoc]
theorem inductionCoendι_dinatural (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    g ▷ (X ⊗ Y'ᘁ) ≫ inductionCoendι X Y' = Y ◁ X ◁ gᘁ ≫ inductionCoendι X Y := by
  rw [inductionCoendι_eq_coendιAux, inductionCoendι_eq_coendιAux]
  exact coendιAux_dinatural k _ _ _ _ X g

omit [MonoidalPreadditive C] in
/-- On any simple object `S`, `inductionCoendι X S` is the forward transport isomorphism
`inductionSummandTransport` induced by `chosenSimpleDecompIso S` followed by the summand
inclusion of the chosen simple class of `S`. -/
theorem inductionCoendι_of_simple (X S : C) [Simple S] :
    inductionCoendι X S =
      (inductionSummandTransport X (IsFiniteSemisimpleCategory.chosenSimpleDecompIso S)).hom ≫
        biproduct.ι (inductionSummand X)
          (SimpleClasses.classOf (IsFiniteSemisimpleCategory.chosenSimpleFamily S default)) := by
  rw [inductionCoendι_eq_coendιAux]
  dsimp only [coendιAux]
  rw [Fintype.sum_unique, ← IsFiniteSemisimpleCategory.chosenSimpleDecompIso_hom,
    ← IsFiniteSemisimpleCategory.chosenSimpleDecompIso_inv,
    inductionSummandTransport_hom, Category.assoc]

include k in
/-- On the chosen representative `S.repr` of a simple class `S`, `inductionCoendι` is the biproduct
inclusion of the `S`-summand. -/
@[reassoc] -- Not `@[simp]` because `k` cannot be inferred from the LHS.
theorem inductionCoendι_repr (X : C) (S : SimpleClasses C) :
    inductionCoendι X S.repr = biproduct.ι (inductionSummand X) S := by
  have h : inductionEndπ X S.repr ≫ inductionCoendι X S.repr =
      biproduct.π (inductionSummand X) S ≫ biproduct.ι (inductionSummand X) S := by
    rw [inductionEndπ_of_simple, inductionCoendι_of_simple, Category.assoc,
      Iso.inv_hom_id_assoc, IsFiniteSemisimpleCategory.classOf_chosenSimpleFamily_repr]
  have h' := congrArg (biproduct.ι (inductionSummand X) S ≫ ·) h
  simpa only [← Category.assoc, inductionEndπ_repr k X S, biproduct.ι_π_self,
    Category.id_comp] using h'

omit [MonoidalPreadditive C] in
/-- Naturality of `inductionCoendι` in `X` with respect to `inductionMap f`. -/
@[reassoc]
theorem inductionCoendι_comp_inductionMap {X X' : C} (f : X ⟶ X') (Y : C) :
    inductionCoendι X Y ≫ inductionMap f = Y ◁ f ▷ Yᘁ ≫ inductionCoendι X' Y := by
  rw [inductionCoendι_eq_coendιAux, inductionCoendι_eq_coendιAux]
  dsimp only [coendιAux]
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, biproduct.ι_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← whiskerLeft_comp_assoc, whisker_exchange, whiskerLeft_comp_assoc,
    ← whisker_exchange_assoc]

omit [MonoidalPreadditive C] in
/-- For any simple object `S`, the coend coprojection `inductionCoendι X S` is a section of the end
projection `inductionEndπ X S`. -/
@[reassoc (attr := simp)]
theorem inductionCoendι_comp_inductionEndπ_of_simple (X S : C) [Simple S] :
    inductionCoendι X S ≫ inductionEndπ X S = 𝟙 (S ⊗ X ⊗ Sᘁ) := by
  rw [inductionCoendι_of_simple, inductionEndπ_of_simple, Category.assoc,
    biproduct.ι_π_self_assoc]
  exact (inductionSummandTransport X
    (IsFiniteSemisimpleCategory.chosenSimpleDecompIso S)).hom_inv_id

end Coendι

section DualBasis

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [Linear k C] [MonoidalLinear k C] [RightRigidCategory C] [IsFiniteSemisimpleCategory C]
  [Fintype (SimpleClasses C)] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

/-- Composing `inductionCoendι X Y` with the `S`-summand projection expands over any `k`-basis `b`
of `S.repr ⟶ Y` and its composition-dual basis `b.homDual`. -/
@[reassoc]
theorem inductionCoendι_comp_π (X Y : C)
    (S : SimpleClasses C) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k (S.repr ⟶ Y)) :
    inductionCoendι X Y ≫ biproduct.π (inductionSummand X) S =
      ∑ i, b.homDual i ▷ (X ⊗ Yᘁ) ≫ S.repr ◁ X ◁ (b i)ᘁ := by
  classical
  let c (R : SimpleClasses C) := Module.finBasis k (R.repr ⟶ Y)
  have hbasis : ∑ j, (c S).homDual j ▷ (X ⊗ Yᘁ) ≫ S.repr ◁ X ◁ (c S j)ᘁ =
      ∑ i, b.homDual i ▷ (X ⊗ Yᘁ) ≫ S.repr ◁ X ◁ (b i)ᘁ :=
    (c S).sum_homDual_eq b (LinearMap.mk₂ k
      (fun u v ↦ u ▷ (X ⊗ Yᘁ) ≫ S.repr ◁ X ◁ vᘁ)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp [rightAdjointMate]))
  rw [← hbasis]
  calc inductionCoendι X Y ≫ biproduct.π (inductionSummand X) S
      = (∑ R : SimpleClasses C, ∑ j, (c R).homDual j ≫ c R j) ▷ (X ⊗ Yᘁ) ≫
          inductionCoendι X Y ≫ biproduct.π (inductionSummand X) S := by
          rw [sum_sum_homDual_comp_eq_id Y c, id_whiskerRight, Category.id_comp]
    _ = ∑ R : SimpleClasses C, ∑ j, (c R).homDual j ▷ (X ⊗ Yᘁ) ≫
          (c R j ▷ (X ⊗ Yᘁ) ≫ inductionCoendι X Y) ≫ biproduct.π (inductionSummand X) S := by
          simp only [sum_whiskerRight, Preadditive.sum_comp, comp_whiskerRight_assoc,
            Category.assoc]
    _ = ∑ R : SimpleClasses C, ∑ j, (c R).homDual j ▷ (X ⊗ Yᘁ) ≫ R.repr ◁ X ◁ (c R j)ᘁ ≫
          (biproduct.ι (inductionSummand X) R ≫ biproduct.π (inductionSummand X) S) := by
          refine Finset.sum_congr rfl fun R _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [inductionCoendι_dinatural k X (c R j), inductionCoendι_repr k X R, Category.assoc]
    _ = ∑ j, (c S).homDual j ▷ (X ⊗ Yᘁ) ≫ S.repr ◁ X ◁ (c S j)ᘁ := by
          rw [Finset.sum_eq_single S]
          · simp
          · intro R _ hRS
            simp [biproduct.ι_π_ne _ hRS]
          · simp

end DualBasis

section UniversalCoend

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C]
  [Fintype (SimpleClasses C)]

/-- Morphisms out of `F.obj (inductionObj X)` for a functor `F : C ⥤ D` preserving the coproduct
of `inductionSummand X` agree once they agree after every summand inclusion
`F.map (biproduct.ι (inductionSummand X) S)`. -/
theorem inductionObj_map_hom_ext_ι {D : Type*} [Category* D]
    {F : C ⥤ D} {X : C}
    [PreservesColimit (Discrete.functor (inductionSummand X)) F] {W : D}
    {f₁ f₂ : F.obj (inductionObj X) ⟶ W}
    (h : ∀ S : SimpleClasses C,
      F.map (biproduct.ι (inductionSummand X) S) ≫ f₁ =
        F.map (biproduct.ι (inductionSummand X) S) ≫ f₂) :
    f₁ = f₂ :=
  (isColimitOfPreserves F (biproduct.isColimit (inductionSummand X))).hom_ext fun ⟨S⟩ ↦ h S

/-- Assemble a morphism out of `F.obj (inductionObj X)` from the components `w S` on the simple
summands of `inductionObj X`, via the preserved coproduct colimit. See
`CategoryTheory.Center.map_coendι_comp_inductionMapDesc` for factorization of a dinatural family
under a coproduct-preserving functor `F : C ⥤ D` when `C` is finite semisimple and monoidal
preadditive. -/
def inductionMapDesc {D : Type*} [Category* D]
    {F : C ⥤ D} {X : C}
    [PreservesColimit (Discrete.functor (inductionSummand X)) F] {W : D}
    (w : ∀ S : SimpleClasses C, F.obj (S.repr ⊗ X ⊗ S.reprᘁ) ⟶ W) :
    F.obj (inductionObj X) ⟶ W :=
  (isColimitOfPreserves F (biproduct.isColimit (inductionSummand X))).desc
    (Cocone.mk W (Discrete.natTrans fun S ↦ w S.as))

/-- Evaluating `inductionMapDesc w` on the `S`-summand inclusion recovers `w S`. -/
@[reassoc (attr := simp)]
theorem map_ι_comp_inductionMapDesc {D : Type*} [Category* D]
    {F : C ⥤ D} {X : C}
    [PreservesColimit (Discrete.functor (inductionSummand X)) F] {W : D}
    (w : ∀ S : SimpleClasses C, F.obj (S.repr ⊗ X ⊗ S.reprᘁ) ⟶ W) (S : SimpleClasses C) :
    F.map (biproduct.ι (inductionSummand X) S) ≫ inductionMapDesc w = w S :=
  (isColimitOfPreserves F (biproduct.isColimit (inductionSummand X))).fac
    (Cocone.mk W (Discrete.natTrans fun T ↦ w T.as)) ⟨S⟩

variable [IsFiniteSemisimpleCategory C]

/-- Morphisms out of `F.obj (inductionObj X)` for a functor `F : C ⥤ D` preserving the coproduct
of `inductionSummand X` agree once they agree after every coend coprojection
`F.map (inductionCoendι X Y)`. -/
theorem inductionObj_map_hom_ext_coendι {D : Type*} [Category* D]
    {F : C ⥤ D} {X : C}
    [PreservesColimit (Discrete.functor (inductionSummand X)) F] {W : D}
    {f₁ f₂ : F.obj (inductionObj X) ⟶ W}
    (h : ∀ Y : C, F.map (inductionCoendι X Y) ≫ f₁ = F.map (inductionCoendι X Y) ≫ f₂) :
    f₁ = f₂ := by
  refine inductionObj_map_hom_ext_ι fun S ↦ ?_
  let u := IsFiniteSemisimpleCategory.chosenSimpleDecompIso S.repr
  have hS := h S.repr
  rw [inductionCoendι_of_simple X S.repr, F.map_comp_assoc, F.map_comp_assoc] at hS
  have hR := (cancel_epi (F.mapIso (inductionSummandTransport X u)).hom).1 hS
  rwa [IsFiniteSemisimpleCategory.classOf_chosenSimpleFamily_repr] at hR

/-- Two morphisms out of `inductionObj X` agree once they agree after every coend coprojection
`inductionCoendι X Y`. -/
theorem inductionObj_hom_ext_coendι {X W : C}
    {f₁ f₂ : inductionObj X ⟶ W}
    (h : ∀ Y : C, inductionCoendι X Y ≫ f₁ = inductionCoendι X Y ≫ f₂) :
    f₁ = f₂ :=
  inductionObj_map_hom_ext_coendι (F := 𝟭 C) h

variable [MonoidalPreadditive C]

/-- Precomposing `inductionCoendι X Y` with the `i`-th decomposition inclusion of `Y` (whiskered
on the right by `X ⊗ Yᘁ`) isolates the mate followed by the `classOf (chosenSimpleFamily Y i)`
summand inclusion. -/
@[reassoc]
theorem decompIncl_whiskerRight_comp_inductionCoendι (X Y : C)
    (i : IsFiniteSemisimpleCategory.chosenSimpleIndex Y) :
    SimpleClasses.decompIncl (IsFiniteSemisimpleCategory.chosenSimpleFamily Y)
          (IsFiniteSemisimpleCategory.chosenSimpleIso Y) i ▷ (X ⊗ Yᘁ) ≫
        inductionCoendι X Y =
      (SimpleClasses.classOf (IsFiniteSemisimpleCategory.chosenSimpleFamily Y i)).repr ◁ X ◁
          (SimpleClasses.decompIncl (IsFiniteSemisimpleCategory.chosenSimpleFamily Y)
            (IsFiniteSemisimpleCategory.chosenSimpleIso Y) i)ᘁ ≫
        biproduct.ι (inductionSummand X)
          (SimpleClasses.classOf (IsFiniteSemisimpleCategory.chosenSimpleFamily Y i)) := by
  rw [inductionCoendι_eq_coendιAux]
  dsimp only [coendιAux]
  simp only [Preadditive.comp_sum, ← comp_whiskerRight_assoc]
  rw [Finset.sum_eq_single i]
  · rw [SimpleClasses.decompIncl_comp_decompProj_self, id_whiskerRight, Category.id_comp]
  · intro j _ hji
    rw [SimpleClasses.decompIncl_comp_decompProj_ne _ _ hji.symm,
      MonoidalPreadditive.zero_whiskerRight, zero_comp]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Universal property of `inductionCoendι` under a coproduct-preserving functor `F : C ⥤ D`: any
dinatural family `w : ∀ Y : C, F.obj (Y ⊗ X ⊗ Yᘁ) ⟶ W` factors through
`inductionMapDesc fun S ↦ w S.repr`. -/
@[reassoc]
theorem map_coendι_comp_inductionMapDesc {D : Type*} [Category* D]
    {F : C ⥤ D} {X : C}
    [PreservesColimit (Discrete.functor (inductionSummand X)) F] {W : D}
    (w : ∀ Y : C, F.obj (Y ⊗ X ⊗ Yᘁ) ⟶ W)
    (hw : ∀ {Y Y' : C} (g : Y ⟶ Y'),
      F.map (g ▷ (X ⊗ Y'ᘁ)) ≫ w Y' = F.map (Y ◁ X ◁ gᘁ) ≫ w Y)
    (Y : C)
    [PreservesColimit (Discrete.functor ((tensorRight (X ⊗ Yᘁ)).obj ∘ fun i ↦
      (SimpleClasses.classOf (IsFiniteSemisimpleCategory.chosenSimpleFamily Y i)).repr)) F] :
    F.map (inductionCoendι X Y) ≫ inductionMapDesc (fun S ↦ w S.repr) = w Y := by
  let a := IsFiniteSemisimpleCategory.chosenSimpleFamily Y
  let e := IsFiniteSemisimpleCategory.chosenSimpleIso Y
  have hB : ((tensorRight (X ⊗ Yᘁ)).mapBicone (SimpleClasses.decompBicone a e)).IsBilimit :=
    isBilimitOfPreserves (tensorRight (X ⊗ Yᘁ)) (SimpleClasses.isBilimitDecompBicone a e)
  refine (isColimitOfPreserves F hB.isColimit).hom_ext fun ⟨i⟩ ↦ ?_
  have hi : F.map (SimpleClasses.decompIncl a e i ▷ (X ⊗ Yᘁ)) ≫
        F.map (inductionCoendι X Y) ≫ inductionMapDesc (fun S ↦ w S.repr) =
      F.map (SimpleClasses.decompIncl a e i ▷ (X ⊗ Yᘁ)) ≫ w Y := by
    rw [← F.map_comp_assoc, decompIncl_whiskerRight_comp_inductionCoendι, F.map_comp,
      Category.assoc, map_ι_comp_inductionMapDesc, hw (SimpleClasses.decompIncl a e i)]
  rw [Functor.mapCocone_ι_app, Bicone.toCocone_ι_app_mk, Functor.mapBicone_ι,
    SimpleClasses.decompBicone_ι]
  simp only [Functor.comp_obj, Discrete.functor_obj_eq_as, Function.comp_apply,
    Functor.flip_obj_obj, curriedTensor_obj_obj]
  exact hi

/-- Composing `inductionCoendι X Y` with
`biproduct.desc (f := inductionSummand X) fun S ↦ w S.repr` recovers `w Y` whenever `w` is
dinatural. -/
@[reassoc]
theorem inductionCoendι_comp_biproduct_desc {X W : C} (w : ∀ Y : C, Y ⊗ X ⊗ Yᘁ ⟶ W)
    (hw : ∀ {Y Y' : C} (g : Y ⟶ Y'),
      g ▷ (X ⊗ Y'ᘁ) ≫ w Y' = Y ◁ X ◁ gᘁ ≫ w Y)
    (Y : C) :
    inductionCoendι X Y ≫ biproduct.desc (f := inductionSummand X) (fun S ↦ w S.repr) = w Y := by
  have h : biproduct.desc (f := inductionSummand X) (fun S ↦ w S.repr) =
      inductionMapDesc (F := 𝟭 C) fun S ↦ w S.repr :=
    biproduct.hom_ext' _ _ fun S ↦ by
      rw [biproduct.ι_desc]
      exact (map_ι_comp_inductionMapDesc (F := 𝟭 C) (fun S ↦ w S.repr) S).symm
  rw [h]
  exact map_coendι_comp_inductionMapDesc (F := 𝟭 C) w hw Y

end UniversalCoend

section Coend

section Cowedge

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [Linear k C] [MonoidalLinear k C] [RightRigidCategory C] [IsFiniteSemisimpleCategory C]
  [Fintype (SimpleClasses C)] [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]

include k

/-- The cowedge for `inductionBifunctor X` with point `inductionObj X` and coprojections
`inductionCoendι X`. -/
@[expose] def inductionCowedge (X : C) : Limits.Cowedge (inductionBifunctor X) :=
  Limits.Cowedge.mk (inductionObj X) (inductionCoendι X) fun _ _ g ↦
    (inductionCoendι_dinatural k X g).symm

/-- The cocone point of `inductionCowedge k X` is `inductionObj X`. -/
@[simp]
theorem inductionCowedge_pt (X : C) : (inductionCowedge k X).pt = inductionObj X :=
  (rfl)

/-- The `Y`-coprojection of `inductionCowedge k X` is `inductionCoendι X Y`. -/
@[simp]
theorem inductionCowedge_π (X Y : C) : (inductionCowedge k X).π Y = inductionCoendι X Y :=
  (rfl)

/-- `inductionCowedge k X` is a colimit cowedge, realizing `inductionObj X` as the categorical
coend `∫^{Y ∈ C} Y ⊗ X ⊗ Yᘁ`. -/
def isColimitInductionCowedge (X : C) : Limits.IsColimit (inductionCowedge k X) :=
  Limits.Multicofork.IsColimit.mk (inductionCowedge k X)
    (fun s ↦ biproduct.desc (f := inductionSummand X) fun S : SimpleClasses C ↦ s.π S.repr)
    (fun s Y ↦ inductionCoendι_comp_biproduct_desc (fun Y' : C ↦ s.π Y')
      (fun {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂) ↦ (Limits.Cowedge.condition s g).symm) Y)
    (fun s _m hm ↦ inductionObj_hom_ext_coendι fun Y ↦
      (hm Y).trans (inductionCoendι_comp_biproduct_desc (fun Y' : C ↦ s.π Y')
        (fun {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂) ↦ (Limits.Cowedge.condition s g).symm) Y).symm)

/-- The desc of a cowedge `s` through `isColimitInductionCowedge k X` is `biproduct.desc` on the
simple representative legs of `s`. -/
@[simp]
theorem isColimitInductionCowedge_desc (X : C) (s : Limits.Cowedge (inductionBifunctor X)) :
    (isColimitInductionCowedge k X).desc s =
      biproduct.desc (f := inductionSummand X) fun S : SimpleClasses C ↦ s.π S.repr :=
  (rfl)

omit [Fintype (SimpleClasses C)] in
/-- `inductionBifunctor X` admits a categorical coend. -/
theorem hasCoend_inductionBifunctor [Finite (SimpleClasses C)] (X : C) :
    Limits.HasCoend (inductionBifunctor X) := by
  let := Fintype.ofFinite (SimpleClasses C)
  exact Limits.HasColimit.mk ⟨inductionCowedge k X, isColimitInductionCowedge k X⟩

/-- Canonical comparison isomorphism between `inductionObj X` and Mathlib's chosen coend
`Limits.coend (inductionBifunctor X)`. -/
def inductionObjIsoCoend (X : C) [Limits.HasCoend (inductionBifunctor X)] :
    inductionObj X ≅ Limits.coend (inductionBifunctor X) :=
  (isColimitInductionCowedge k X).coconePointUniqueUpToIso (Limits.colimit.isColimit _)

/-- Composing `inductionCoendι X Y` with the forward comparison isomorphism recovers Mathlib's
chosen coend coprojection `Limits.coend.ι (inductionBifunctor X) Y`. -/
@[reassoc (attr := simp)]
theorem inductionCoendι_comp_inductionObjIsoCoend_hom (X Y : C)
    [Limits.HasCoend (inductionBifunctor X)] :
    inductionCoendι X Y ≫ (inductionObjIsoCoend k X).hom =
      Limits.coend.ι (inductionBifunctor X) Y :=
  (isColimitInductionCowedge k X).comp_coconePointUniqueUpToIso_hom
    (Limits.colimit.isColimit _) (Limits.WalkingMultispan.right Y)

/-- Composing Mathlib's chosen coend coprojection `Limits.coend.ι (inductionBifunctor X) Y` with
the inverse comparison isomorphism recovers `inductionCoendι X Y`. -/
@[reassoc (attr := simp)]
theorem coend_ι_comp_inductionObjIsoCoend_inv (X Y : C)
    [Limits.HasCoend (inductionBifunctor X)] :
    Limits.coend.ι (inductionBifunctor X) Y ≫ (inductionObjIsoCoend k X).inv =
      inductionCoendι X Y :=
  Limits.colimit.comp_coconePointUniqueUpToIso_inv
    (isColimitInductionCowedge k X) (Limits.WalkingMultispan.right Y)

/-- Inverse comparison form of naturality for `inductionObjIsoCoend`:
`Limits.coend.map ((inductionBifunctorFunctor (C := C)).map f)` corresponds to `inductionMap f`. -/
@[reassoc (attr := simp)]
theorem coend_map_comp_inductionObjIsoCoend_inv {X X' : C} (f : X ⟶ X')
    [Limits.HasCoend (inductionBifunctor X)] [Limits.HasCoend (inductionBifunctor X')] :
    Limits.coend.map (F := inductionBifunctor X) (F' := inductionBifunctor X')
          ((inductionBifunctorFunctor (C := C)).map f) ≫
        (inductionObjIsoCoend k X').inv =
      (inductionObjIsoCoend k X).inv ≫ inductionMap f := by
  refine Limits.coend.hom_ext fun Y ↦ ?_
  rw [Limits.coend.ι_map_assoc (F := inductionBifunctor X) (F' := inductionBifunctor X')
      ((inductionBifunctorFunctor (C := C)).map f) Y,
    inductionBifunctorFunctor_map_app_app,
    coend_ι_comp_inductionObjIsoCoend_inv, coend_ι_comp_inductionObjIsoCoend_inv_assoc]
  exact (inductionCoendι_comp_inductionMap f Y).symm

/-- `inductionObjIsoCoend` is natural in `X`:
`Limits.coend.map ((inductionBifunctorFunctor (C := C)).map f)` corresponds to `inductionMap f`. -/
@[reassoc (attr := simp)]
theorem inductionObjIsoCoend_hom_comp_coend_map {X X' : C} (f : X ⟶ X')
    [Limits.HasCoend (inductionBifunctor X)] [Limits.HasCoend (inductionBifunctor X')] :
    (inductionObjIsoCoend k X).hom ≫
        Limits.coend.map (F := inductionBifunctor X) (F' := inductionBifunctor X')
          ((inductionBifunctorFunctor (C := C)).map f) =
      inductionMap f ≫ (inductionObjIsoCoend k X').hom := by
  rw [← Iso.eq_inv_comp, ← Category.assoc, ← Iso.comp_inv_eq,
    coend_map_comp_inductionObjIsoCoend_inv]

end Cowedge

end Coend

end CategoryTheory.Center
