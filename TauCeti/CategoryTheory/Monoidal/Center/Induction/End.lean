/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.End
public import Mathlib.CategoryTheory.Monoidal.Rigid.Functor
public import TauCeti.CategoryTheory.Monoidal.Center.Induction.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Mate
public import TauCeti.CategoryTheory.Semisimple.Multiplicity

/-!
# The universal end property of `Center.inductionObj`

Let `C` be a finite semisimple right rigid `k`-linear monoidal category over an algebraically closed
field `k`, with finitely many isomorphism classes of simple objects and finite-dimensional simple
endomorphism spaces. For each `X : C`, the finite biproduct

```text
inductionObj X = ⨁ (S : SimpleClasses C), S.repr ⊗ X ⊗ S.reprᘁ
```

realizes the categorical end `∫_{Y ∈ C} Y ⊗ X ⊗ Yᘁ`: choosing a decomposition of any `Y : C` as a
finite biproduct of simple objects produces a canonical projection
`inductionEndπ X Y : inductionObj X ⟶ Y ⊗ X ⊗ Yᘁ` which is dinatural in `Y`
(`g ▷ (X ⊗ Yᘁ)` against `Y' ◁ X ◁ gᘁ`) by Schur's lemma, independent of the chosen decomposition,
and universal among dinatural wedges. Moreover, since every functor `F : C ⥤ D` preserving the
relevant finite products preserves the limit projections, `F` preserves this universal end
property.

In `TauCeti.CategoryTheory.Monoidal.Center.Induction.Adjunction`, this universal property
characterizes `Center.inductionβHom` on the dinatural end projections and constructs the right
adjunction `Center.forget C ⊣ Center.induction k C`.

## Main declarations

* `CategoryTheory.Center.inductionEndπ`: the canonical dinatural end projection
  `inductionObj X ⟶ Y ⊗ X ⊗ Yᘁ`, with dinaturality
  `CategoryTheory.Center.inductionEndπ_dinatural`, evaluation
  `CategoryTheory.Center.inductionEndπ_repr` on simple representatives, dual-basis expansion
  `CategoryTheory.Center.ι_comp_inductionEndπ` on summand inclusions, and naturality
  `CategoryTheory.Center.inductionMap_comp_inductionEndπ` in `X`;
* `CategoryTheory.Center.inductionMapLift`,
  `CategoryTheory.Center.inductionMapLift_comp_map_π`,
  `CategoryTheory.Center.inductionMapLift_comp_map_endπ`,
  `CategoryTheory.Center.inductionObj_map_hom_ext`, and
  `CategoryTheory.Center.inductionObj_map_hom_ext_endπ`: simple-summand assembly into
  `F.obj (inductionObj X)`, universal end factorization under a product-preserving functor
  `F : C ⥤ D`, and uniqueness principles;
* `CategoryTheory.Center.inductionLift`, `CategoryTheory.Center.inductionLift_comp_π`,
  `CategoryTheory.Center.inductionLift_comp_endπ`, and
  `CategoryTheory.Center.inductionObj_hom_ext_endπ`: simple-summand assembly, universal end
  factorization, and uniqueness principles in `C`;
* `CategoryTheory.Center.inductionBifunctor`, `CategoryTheory.Center.inductionBifunctorMap`,
  `CategoryTheory.Center.inductionWedge`, `CategoryTheory.Center.isLimitInductionWedge`,
  `CategoryTheory.Center.hasEnd_inductionBifunctor`, and
  `CategoryTheory.Center.inductionObjIsoEnd`: the bundled bifunctor `(Y', Y) ↦ Y ⊗ X ⊗ Y'ᘁ`
  (functorial in `X` via `inductionBifunctorMap`), its wedge on `inductionObj X`, its `IsLimit`
  and `HasEnd` witnesses, and its natural comparison isomorphism with Mathlib's `Limits.end_`.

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

section EndWedge

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [Linear k C] [MonoidalLinear k C] [RightRigidCategory C]
  [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]

include k in
/-- On representatives of simple classes, the biproduct projections of `inductionSummand X` satisfy
the end dinaturality condition by Schur's lemma. -/
private theorem repr_dinatural [Finite (SimpleClasses C)] (X : C) {S T : SimpleClasses C}
    (m : S.repr ⟶ T.repr) :
    biproduct.π (inductionSummand X) S ≫ m ▷ (X ⊗ S.reprᘁ) =
      biproduct.π (inductionSummand X) T ≫ T.repr ◁ X ◁ mᘁ := by
  by_cases h : S = T
  · subst h
    obtain ⟨c, rfl⟩ := endomorphism_simple_eq_smul_id k m
    simp [rightAdjointMate]
  · rw [(SimpleClasses.homOrthogonal_repr h).elim m 0]
    simp

variable [Fintype (SimpleClasses C)]

/-- Auxiliary projection from `inductionObj X` to `Y ⊗ X ⊗ Yᘁ` associated to a chosen simple
biproduct decomposition of `Y`. -/
private def endπAux {Y : C} {ι : Type*} [Fintype ι] (a : ι → C) [∀ i, Simple (a i)]
    [HasBiproduct a] (e : Y ≅ ⨁ a) (X : C) : inductionObj X ⟶ Y ⊗ X ⊗ Yᘁ :=
  ∑ i : ι,
    biproduct.π (inductionSummand X) (SimpleClasses.classOf (a i)) ≫
      SimpleClasses.decompIncl a e i ▷ (X ⊗ (SimpleClasses.classOf (a i)).reprᘁ) ≫
      Y ◁ X ◁ (SimpleClasses.decompProj a e i)ᘁ

include k in
/-- `endπAux` is dinatural with respect to any morphism `g : Y ⟶ Y'`, regardless of which
simple decompositions of `Y` and `Y'` are used. -/
private theorem endπAux_dinatural {Y Y' : C} {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (a : ι → C) [∀ i, Simple (a i)] [HasBiproduct a] (e : Y ≅ ⨁ a)
    (b : ι' → C) [∀ j, Simple (b j)] [HasBiproduct b] (e' : Y' ≅ ⨁ b)
    (X : C) (g : Y ⟶ Y') :
    endπAux a e X ≫ g ▷ (X ⊗ Yᘁ) = endπAux b e' X ≫ Y' ◁ X ◁ gᘁ := by
  let p := SimpleClasses.decompProj a e
  let q := SimpleClasses.decompIncl a e
  let p' := SimpleClasses.decompProj b e'
  let q' := SimpleClasses.decompIncl b e'
  calc endπAux a e X ≫ g ▷ (X ⊗ Yᘁ)
      = ∑ i, biproduct.π (inductionSummand X) (SimpleClasses.classOf (a i)) ≫
          (q i ≫ g) ▷ (X ⊗ _) ≫ Y' ◁ X ◁ (p i)ᘁ := by
          simp only [endπAux, Preadditive.sum_comp, Category.assoc, whisker_exchange,
            ← comp_whiskerRight_assoc, p, q]
    _ = ∑ i, ∑ j, (biproduct.π (inductionSummand X) (SimpleClasses.classOf (a i)) ≫
          (q i ≫ g ≫ p' j) ▷ (X ⊗ _)) ≫ q' j ▷ (X ⊗ _) ≫ Y' ◁ X ◁ (p i)ᘁ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [SimpleClasses.hom_eq_sum_comp_decompProj_comp_decompIncl b e' (q i ≫ g)]
          simp only [sum_whiskerRight, Preadditive.comp_sum, Preadditive.sum_comp,
            Category.assoc, comp_whiskerRight, p', q']
    _ = ∑ i, ∑ j, biproduct.π (inductionSummand X) (SimpleClasses.classOf (b j)) ≫
          q' j ▷ (X ⊗ _) ≫ Y' ◁ X ◁ ((q i ≫ g ≫ p' j)ᘁ ≫ (p i)ᘁ) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [repr_dinatural k X (q i ≫ g ≫ p' j), Category.assoc, whisker_exchange_assoc,
            ← whiskerLeft_comp, ← whiskerLeft_comp]
    _ = ∑ j, biproduct.π (inductionSummand X) (SimpleClasses.classOf (b j)) ≫
          q' j ▷ (X ⊗ _) ≫ Y' ◁ X ◁ (g ≫ p' j)ᘁ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          conv_rhs =>
            rw [SimpleClasses.hom_eq_sum_decompProj_comp_decompIncl_comp a e (g ≫ p' j),
              rightAdjointMate_sum]
          simp only [comp_rightAdjointMate, whiskerLeft_sum, Preadditive.comp_sum, Category.assoc,
            p, q]
    _ = endπAux b e' X ≫ Y' ◁ X ◁ gᘁ := by
          simp only [endπAux, Preadditive.sum_comp, Category.assoc, ← whiskerLeft_comp,
            comp_rightAdjointMate, p', q']

end EndWedge

section SummandTransport

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The transport isomorphism `Y ⊗ X ⊗ Yᘁ ≅ Z ⊗ X ⊗ Zᘁ` induced by an isomorphism `u : Y ≅ Z`. -/
def inductionSummandTransport (X : C) {Y Z : C} (u : Y ≅ Z) :
    Y ⊗ X ⊗ Yᘁ ≅ Z ⊗ X ⊗ Zᘁ :=
  tensorIso u (whiskerLeftIso X u.rightAdjointMate.symm)

/-- The forward morphism of `inductionSummandTransport X u`. -/
@[simp]
theorem inductionSummandTransport_hom (X : C) {Y Z : C} (u : Y ≅ Z) :
    (inductionSummandTransport X u).hom = u.hom ▷ (X ⊗ Yᘁ) ≫ Z ◁ X ◁ (u.inv)ᘁ := by
  simpa [inductionSummandTransport] using tensorHom_def u.hom (X ◁ (u.inv)ᘁ)

/-- The inverse morphism of `inductionSummandTransport X u`. -/
@[simp]
theorem inductionSummandTransport_inv (X : C) {Y Z : C} (u : Y ≅ Z) :
    (inductionSummandTransport X u).inv = u.inv ▷ (X ⊗ Zᘁ) ≫ Y ◁ X ◁ (u.hom)ᘁ := by
  simpa [inductionSummandTransport] using tensorHom_def u.inv (X ◁ (u.hom)ᘁ)

end SummandTransport

section Endπ

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [Linear k C] [MonoidalLinear k C] [RightRigidCategory C] [IsFiniteSemisimpleCategory C]
  [Fintype (SimpleClasses C)] [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]

/-- The end projection `inductionObj X ⟶ Y ⊗ X ⊗ Yᘁ` constructed from the chosen simple
decomposition of `Y`. See `CategoryTheory.Center.inductionEndπ_dinatural` for the hypotheses
under which it is dinatural in `Y`. -/
def inductionEndπ (X Y : C) : inductionObj X ⟶ Y ⊗ X ⊗ Yᘁ :=
  endπAux (IsFiniteSemisimpleCategory.chosenSimpleFamily Y)
    (IsFiniteSemisimpleCategory.chosenSimpleIso Y) X

omit [MonoidalPreadditive C] in
private theorem inductionEndπ_eq_endπAux (X Y : C) :
    inductionEndπ X Y =
      endπAux (IsFiniteSemisimpleCategory.chosenSimpleFamily Y)
        (IsFiniteSemisimpleCategory.chosenSimpleIso Y) X :=
  rfl

omit [MonoidalPreadditive C] in
/-- On any simple object `S`, `inductionEndπ X S` is the summand projection onto the chosen
simple class of `S` followed by the inverse transport isomorphism `inductionSummandTransport`
induced by `chosenSimpleDecompIso S`. -/
theorem inductionEndπ_of_simple (X S : C) [Simple S] :
    inductionEndπ X S =
      biproduct.π (inductionSummand X)
          (SimpleClasses.classOf (IsFiniteSemisimpleCategory.chosenSimpleFamily S default)) ≫
        (inductionSummandTransport X (IsFiniteSemisimpleCategory.chosenSimpleDecompIso S)).inv := by
  rw [inductionEndπ_eq_endπAux]
  dsimp only [endπAux]
  rw [Fintype.sum_unique, ← IsFiniteSemisimpleCategory.chosenSimpleDecompIso_hom,
    ← IsFiniteSemisimpleCategory.chosenSimpleDecompIso_inv,
    inductionSummandTransport_inv]

include k in
/-- Dinaturality of `inductionEndπ`: right-whiskering by `g : Y ⟶ Y'` on the first factor
agrees with left-whiskering by `gᘁ : Y'ᘁ ⟶ Yᘁ` on the third factor. -/
@[reassoc]
theorem inductionEndπ_dinatural (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    inductionEndπ X Y ≫ g ▷ (X ⊗ Yᘁ) = inductionEndπ X Y' ≫ Y' ◁ X ◁ gᘁ :=
  endπAux_dinatural k _ _ _ _ X g

include k in
/-- On the chosen representative `S.repr` of a simple class `S`, `inductionEndπ` is the
biproduct projection onto the `S`-summand. -/
@[reassoc] -- Not `@[simp]` because `k` cannot be inferred from the LHS.
theorem inductionEndπ_repr (X : C) (S : SimpleClasses C) :
    inductionEndπ X S.repr = biproduct.π (inductionSummand X) S := by
  let u := IsFiniteSemisimpleCategory.chosenSimpleDecompIso S.repr
  have hmate : S.repr ◁ X ◁ (u.inv)ᘁ ≫ S.repr ◁ X ◁ (u.hom)ᘁ = 𝟙 _ := by
    simpa using (whiskerLeftIso S.repr (whiskerLeftIso X u.rightAdjointMate)).inv_hom_id
  rw [inductionEndπ_of_simple X S.repr, inductionSummandTransport_inv, ← Category.assoc,
    repr_dinatural k X u.inv, Category.assoc, hmate, Category.comp_id]

omit [MonoidalPreadditive C] in
/-- Naturality of `inductionEndπ` in `X` with respect to `inductionMap f`. -/
@[reassoc]
theorem inductionMap_comp_inductionEndπ {X X' : C} (f : X ⟶ X') (Y : C) :
    inductionMap f ≫ inductionEndπ X' Y = inductionEndπ X Y ≫ Y ◁ f ▷ Yᘁ := by
  dsimp only [inductionEndπ, endπAux]
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, biproduct.map_π_assoc, Category.assoc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  rw [whisker_exchange_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, whisker_exchange]

end Endπ

section DualBasis

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [Linear k C] [MonoidalLinear k C] [RightRigidCategory C] [IsFiniteSemisimpleCategory C]
  [Fintype (SimpleClasses C)] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

/-- On the `S`-summand inclusion, `inductionEndπ X Y` expands over any `k`-basis `b` of
`S.repr ⟶ Y` and its composition-dual basis `b.homDual`. -/
@[reassoc]
theorem ι_comp_inductionEndπ (X Y : C) (S : SimpleClasses C) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι k (S.repr ⟶ Y)) :
    biproduct.ι (inductionSummand X) S ≫ inductionEndπ X Y =
      ∑ i, b i ▷ (X ⊗ S.reprᘁ) ≫ Y ◁ X ◁ (b.homDual i)ᘁ := by
  classical
  let c (R : SimpleClasses C) := Module.finBasis k (R.repr ⟶ Y)
  have hbasis : ∑ j, c S j ▷ (X ⊗ S.reprᘁ) ≫ Y ◁ X ◁ ((c S).homDual j)ᘁ =
      ∑ i, b i ▷ (X ⊗ S.reprᘁ) ≫ Y ◁ X ◁ (b.homDual i)ᘁ :=
    (c S).sum_homDual_eq b (LinearMap.mk₂ k
      (fun u v ↦ v ▷ (X ⊗ S.reprᘁ) ≫ Y ◁ X ◁ uᘁ)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp [rightAdjointMate])
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
  rw [← hbasis]
  calc biproduct.ι (inductionSummand X) S ≫ inductionEndπ X Y
      = biproduct.ι (inductionSummand X) S ≫ inductionEndπ X Y ≫
          (∑ R : SimpleClasses C, ∑ j, (c R).homDual j ≫ c R j) ▷ (X ⊗ Yᘁ) := by
          rw [sum_sum_homDual_comp_eq_id Y c, id_whiskerRight, Category.comp_id]
    _ = ∑ R : SimpleClasses C, ∑ j, biproduct.ι (inductionSummand X) S ≫
          (inductionEndπ X Y ≫ (c R).homDual j ▷ (X ⊗ Yᘁ)) ≫ c R j ▷ (X ⊗ Yᘁ) := by
          simp only [sum_whiskerRight, Preadditive.comp_sum, comp_whiskerRight, Category.assoc]
    _ = ∑ R : SimpleClasses C, ∑ j, (biproduct.ι (inductionSummand X) S ≫
          biproduct.π (inductionSummand X) R) ≫ c R j ▷ (X ⊗ R.reprᘁ) ≫
            Y ◁ X ◁ ((c R).homDual j)ᘁ := by
          refine Finset.sum_congr rfl fun R _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [inductionEndπ_dinatural k X ((c R).homDual j), inductionEndπ_repr k X R,
            Category.assoc, Category.assoc, whisker_exchange]
    _ = ∑ j, c S j ▷ (X ⊗ S.reprᘁ) ≫ Y ◁ X ◁ ((c S).homDual j)ᘁ := by
          rw [Finset.sum_eq_single S]
          · simp
          · intro R _ hRS
            simp [biproduct.ι_π_ne _ (Ne.symm hRS)]
          · simp

end DualBasis

section UniversalEnd

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C]
  [Fintype (SimpleClasses C)]

/-- Morphisms into `F.obj (inductionObj X)` for a functor `F : C ⥤ D` preserving the product
of `inductionSummand X` agree once they agree after every summand projection
`F.map (biproduct.π (inductionSummand X) S)`. -/
theorem inductionObj_map_hom_ext {D : Type*} [Category* D]
    {F : C ⥤ D} {W : D} {X : C}
    [PreservesLimit (Discrete.functor (inductionSummand X)) F]
    {f₁ f₂ : W ⟶ F.obj (inductionObj X)}
    (h : ∀ S : SimpleClasses C,
      f₁ ≫ F.map (biproduct.π (inductionSummand X) S) =
        f₂ ≫ F.map (biproduct.π (inductionSummand X) S)) :
    f₁ = f₂ :=
  (isLimitOfPreserves F (biproduct.isLimit (inductionSummand X))).hom_ext fun ⟨S⟩ ↦ h S

/-- Assemble a morphism `W ⟶ F.obj (inductionObj X)` from the components `w S.repr` on the
simple summands of `inductionObj X`, via the preserved product limit. See
`CategoryTheory.Center.inductionMapLift_comp_map_endπ` for factorization of a dinatural family
under a product-preserving functor `F : C ⥤ D` when `C` is finite semisimple and monoidal
preadditive. -/
def inductionMapLift {D : Type*} [Category* D]
    {F : C ⥤ D} {W : D} {X : C}
    [PreservesLimit (Discrete.functor (inductionSummand X)) F]
    (w : ∀ Y : C, W ⟶ F.obj (Y ⊗ X ⊗ Yᘁ)) :
    W ⟶ F.obj (inductionObj X) :=
  (isLimitOfPreserves F (biproduct.isLimit (inductionSummand X))).lift
    (Cone.mk W (Discrete.natTrans fun S ↦ w S.as.repr))

/-- Evaluating `inductionMapLift w` at the `S`-summand projection recovers `w S.repr`. -/
@[reassoc (attr := simp)]
theorem inductionMapLift_comp_map_π {D : Type*} [Category* D]
    {F : C ⥤ D} {W : D} {X : C}
    [PreservesLimit (Discrete.functor (inductionSummand X)) F]
    (w : ∀ Y : C, W ⟶ F.obj (Y ⊗ X ⊗ Yᘁ)) (S : SimpleClasses C) :
    inductionMapLift w ≫ F.map (biproduct.π (inductionSummand X) S) = w S.repr :=
  (isLimitOfPreserves F (biproduct.isLimit (inductionSummand X))).fac
    (Cone.mk W (Discrete.natTrans fun T ↦ w T.as.repr)) ⟨S⟩

/-- Assemble a morphism `W ⟶ inductionObj X` from the components `w S.repr` on the simple
summands of `inductionObj X`. See `CategoryTheory.Center.inductionLift_comp_endπ` for
factorization of a dinatural family when `C` is finite semisimple and monoidal preadditive. -/
def inductionLift {W X : C} (w : ∀ Y : C, W ⟶ Y ⊗ X ⊗ Yᘁ) : W ⟶ inductionObj X :=
  inductionMapLift (F := 𝟭 C) w

/-- Evaluating `inductionLift w` at the `S`-summand projection recovers `w S.repr`. -/
@[reassoc (attr := simp)]
theorem inductionLift_comp_π {W X : C} (w : ∀ Y : C, W ⟶ Y ⊗ X ⊗ Yᘁ) (S : SimpleClasses C) :
    inductionLift w ≫ biproduct.π (inductionSummand X) S = w S.repr :=
  inductionMapLift_comp_map_π (F := 𝟭 C) w S

variable [IsFiniteSemisimpleCategory C]

/-- Morphisms into `F.obj (inductionObj X)` for a functor `F : C ⥤ D` preserving the product
of `inductionSummand X` agree once they agree after every end projection
`F.map (inductionEndπ X Y)`. -/
theorem inductionObj_map_hom_ext_endπ {D : Type*} [Category* D]
    {F : C ⥤ D} {W : D} {X : C}
    [PreservesLimit (Discrete.functor (inductionSummand X)) F]
    {f₁ f₂ : W ⟶ F.obj (inductionObj X)}
    (h : ∀ Y : C, f₁ ≫ F.map (inductionEndπ X Y) = f₂ ≫ F.map (inductionEndπ X Y)) :
    f₁ = f₂ := by
  refine inductionObj_map_hom_ext fun S ↦ ?_
  let u := IsFiniteSemisimpleCategory.chosenSimpleDecompIso S.repr
  have hcls : SimpleClasses.classOf
      (IsFiniteSemisimpleCategory.chosenSimpleFamily S.repr default) = S :=
    (IsFiniteSemisimpleCategory.classOf_chosenSimpleFamily S.repr).trans
      (SimpleClasses.classOf_repr S)
  have hS := h S.repr
  rw [inductionEndπ_of_simple X S.repr, F.map_comp, ← Category.assoc, ← Category.assoc] at hS
  have hR := (cancel_mono (F.mapIso (inductionSummandTransport X u)).inv).1 hS
  exact hcls ▸ hR

/-- Two morphisms into `inductionObj X` agree once they agree after every end projection
`inductionEndπ X Y`. -/
theorem inductionObj_hom_ext_endπ {W X : C}
    {f₁ f₂ : W ⟶ inductionObj X}
    (h : ∀ Y : C, f₁ ≫ inductionEndπ X Y = f₂ ≫ inductionEndπ X Y) :
    f₁ = f₂ :=
  inductionObj_map_hom_ext_endπ (F := 𝟭 C) h

variable [MonoidalPreadditive C]

/-- Universal property of `inductionEndπ` under a product-preserving functor `F : C ⥤ D`: any
dinatural family `w : ∀ Y : C, W ⟶ F.obj (Y ⊗ X ⊗ Yᘁ)` factors through `inductionMapLift w`. -/
@[reassoc]
theorem inductionMapLift_comp_map_endπ {D : Type*} [Category* D]
    {F : C ⥤ D} {W : D} {X : C}
    [PreservesLimit (Discrete.functor (inductionSummand X)) F]
    (w : ∀ Y : C, W ⟶ F.obj (Y ⊗ X ⊗ Yᘁ))
    (hw : ∀ {Y Y' : C} (g : Y ⟶ Y'),
      w Y ≫ F.map (g ▷ (X ⊗ Yᘁ)) = w Y' ≫ F.map (Y' ◁ X ◁ gᘁ))
    (Y : C)
    [PreservesLimit (Discrete.functor fun i ↦
      (SimpleClasses.classOf (IsFiniteSemisimpleCategory.chosenSimpleFamily Y i)).repr ⊗
        X ⊗ Yᘁ) F] :
    inductionMapLift w ≫ F.map (inductionEndπ X Y) = w Y := by
  let a := IsFiniteSemisimpleCategory.chosenSimpleFamily Y
  let e := IsFiniteSemisimpleCategory.chosenSimpleIso Y
  let B : Bicone fun i ↦ (SimpleClasses.classOf (a i)).repr ⊗ X ⊗ Yᘁ :=
    { pt := Y ⊗ X ⊗ Yᘁ
      π := fun i ↦ SimpleClasses.decompProj a e i ▷ (X ⊗ Yᘁ)
      ι := fun i ↦ SimpleClasses.decompIncl a e i ▷ (X ⊗ Yᘁ)
      ι_π := fun i j ↦ by
        rw [← comp_whiskerRight]
        split_ifs with h
        · subst h
          rw [SimpleClasses.decompIncl_comp_decompProj_self, id_whiskerRight, eqToHom_refl]
        · rw [SimpleClasses.decompIncl_comp_decompProj_ne a e h,
            MonoidalPreadditive.zero_whiskerRight] }
  have hB : B.IsBilimit := isBilimitOfTotal B <| by
    dsimp only [B]
    simp_rw [← comp_whiskerRight]
    rw [← sum_whiskerRight, SimpleClasses.sum_decompProj_comp_decompIncl_eq_id, id_whiskerRight]
  refine (isLimitOfPreserves F hB.isLimit).hom_ext fun ⟨i⟩ ↦ ?_
  have hπ : inductionEndπ X Y ≫ SimpleClasses.decompProj a e i ▷ (X ⊗ Yᘁ) =
      biproduct.π (inductionSummand X) (SimpleClasses.classOf (a i)) ≫
        (SimpleClasses.classOf (a i)).repr ◁ X ◁ (SimpleClasses.decompProj a e i)ᘁ := by
    rw [inductionEndπ_eq_endπAux]
    dsimp only [endπAux]
    simp only [Preadditive.sum_comp, Category.assoc, whisker_exchange, ← comp_whiskerRight_assoc]
    rw [Finset.sum_eq_single i]
    · rw [SimpleClasses.decompIncl_comp_decompProj_self, id_whiskerRight, Category.id_comp]
    · intro j _ hji
      rw [SimpleClasses.decompIncl_comp_decompProj_ne a e hji,
        MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  change (inductionMapLift w ≫ F.map (inductionEndπ X Y)) ≫
      F.map (SimpleClasses.decompProj a e i ▷ (X ⊗ Yᘁ)) =
    w Y ≫ F.map (SimpleClasses.decompProj a e i ▷ (X ⊗ Yᘁ))
  rw [Category.assoc, ← F.map_comp, hπ, F.map_comp, inductionMapLift_comp_map_π_assoc,
    ← hw (SimpleClasses.decompProj a e i)]

/-- Composing `inductionLift w` with `inductionEndπ X Y` recovers `w Y` whenever `w` is
dinatural. -/
@[reassoc]
theorem inductionLift_comp_endπ {W X : C} (w : ∀ Y : C, W ⟶ Y ⊗ X ⊗ Yᘁ)
    (hw : ∀ {Y Y' : C} (g : Y ⟶ Y'),
      w Y ≫ g ▷ (X ⊗ Yᘁ) = w Y' ≫ Y' ◁ X ◁ gᘁ)
    (Y : C) :
    inductionLift w ≫ inductionEndπ X Y = w Y :=
  inductionMapLift_comp_map_endπ (F := 𝟭 C) w hw Y

end UniversalEnd

section End

section Bifunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The functor `C ⥤ Cᵒᵖ ⥤ C ⥤ C` sending `X` to `inductionBifunctor X`, i.e.
`(Y', Y) ↦ Y ⊗ X ⊗ Y'ᘁ`. -/
@[expose] def inductionBifunctorFunctor : C ⥤ Cᵒᵖ ⥤ C ⥤ C :=
  curriedTensor C ⋙
    (Functor.whiskeringRight C C (C ⥤ C)).obj (curriedTensor C).flip ⋙
    (Functor.whiskeringLeft Cᵒᵖ C (C ⥤ C)).obj (rightDualFunctor C ⋙ unmopFunctor Cᵒᵖ).leftOp

/-- The bifunctor `Cᵒᵖ ⥤ C ⥤ C` sending `(Y', Y)` to `Y ⊗ X ⊗ Y'ᘁ`. When `C` is a finite
semisimple right rigid `k`-linear abelian monoidal category over an algebraically closed field `k`,
with finitely many simple isomorphism classes and finite-dimensional simple endomorphism spaces,
its end (`CategoryTheory.Center.isLimitInductionWedge`) and coend
(`CategoryTheory.Center.isColimitInductionCowedge` in
`TauCeti.CategoryTheory.Monoidal.Center.Induction.Coend`) are both `inductionObj X`. -/
@[expose] def inductionBifunctor (X : C) : Cᵒᵖ ⥤ C ⥤ C :=
  (inductionBifunctorFunctor (C := C)).obj X

/-- Evaluating `inductionBifunctorFunctor` at `X` gives `inductionBifunctor X`. -/
@[simp]
theorem inductionBifunctorFunctor_obj (X : C) :
    (inductionBifunctorFunctor (C := C)).obj X = inductionBifunctor X :=
  rfl

/-- The bifunctor `inductionBifunctor X` evaluates on `(op Y', Y)` to `Y ⊗ X ⊗ Y'ᘁ`. -/
@[simp]
theorem inductionBifunctor_obj_obj (X : C) (Y' : Cᵒᵖ) (Y : C) :
    ((inductionBifunctor X).obj Y').obj Y = Y ⊗ X ⊗ Y'.unopᘁ :=
  rfl

/-- On covariant morphisms `f : Y₁ ⟶ Y₂`, `inductionBifunctor X` acts by `f ▷ (X ⊗ Y'ᘁ)`. -/
@[simp]
theorem inductionBifunctor_obj_map (X : C) (Y' : Cᵒᵖ) {Y₁ Y₂ : C} (f : Y₁ ⟶ Y₂) :
    ((inductionBifunctor X).obj Y').map f = f ▷ (X ⊗ Y'.unopᘁ) :=
  rfl

/-- On contravariant morphisms `g : Y₁' ⟶ Y₂'`, `inductionBifunctor X` acts by
`Y ◁ X ◁ g.unopᘁ`. -/
@[simp]
theorem inductionBifunctor_map_app (X : C) {Y₁' Y₂' : Cᵒᵖ} (g : Y₁' ⟶ Y₂') (Y : C) :
    ((inductionBifunctor X).map g).app Y = Y ◁ X ◁ g.unopᘁ :=
  rfl

/-- The natural transformation `inductionBifunctor X ⟶ inductionBifunctor X'` induced by
`f : X ⟶ X'`. -/
def inductionBifunctorMap {X X' : C} (f : X ⟶ X') :
    inductionBifunctor X ⟶ inductionBifunctor X' :=
  (inductionBifunctorFunctor (C := C)).map f

/-- Evaluating `inductionBifunctorFunctor` on `f : X ⟶ X'` gives `inductionBifunctorMap f`. -/
@[simp]
theorem inductionBifunctorFunctor_map {X X' : C} (f : X ⟶ X') :
    (inductionBifunctorFunctor (C := C)).map f = inductionBifunctorMap f :=
  (rfl)

/-- The component of `inductionBifunctorMap f` at `(op Y', Y)` is `Y ◁ f ▷ Y'ᘁ`. -/
@[simp]
theorem inductionBifunctorMap_app_app {X X' : C} (f : X ⟶ X') (Y' : Cᵒᵖ) (Y : C) :
    ((inductionBifunctorMap f).app Y').app Y = Y ◁ f ▷ Y'.unopᘁ :=
  (rfl)

/-- `inductionBifunctorMap` preserves identities. -/
@[simp]
theorem inductionBifunctorMap_id (X : C) :
    inductionBifunctorMap (𝟙 X) = 𝟙 (inductionBifunctor X) :=
  (inductionBifunctorFunctor (C := C)).map_id X

/-- `inductionBifunctorMap` preserves composition. -/
@[simp]
theorem inductionBifunctorMap_comp {X₁ X₂ X₃ : C} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) :
    inductionBifunctorMap (f ≫ g) = inductionBifunctorMap f ≫ inductionBifunctorMap g :=
  (inductionBifunctorFunctor (C := C)).map_comp f g

end Bifunctor

section Wedge

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [Linear k C] [MonoidalLinear k C] [RightRigidCategory C] [IsFiniteSemisimpleCategory C]
  [Fintype (SimpleClasses C)] [∀ S : SimpleClasses C, FiniteDimensional k (S.repr ⟶ S.repr)]

include k

/-- The wedge for `inductionBifunctor X` with point `inductionObj X` and projections
`inductionEndπ X`. -/
@[expose] def inductionWedge (X : C) : Limits.Wedge (inductionBifunctor X) :=
  Limits.Wedge.mk (inductionObj X) (inductionEndπ X) fun _ _ g ↦
    inductionEndπ_dinatural k X g

/-- The cone point of `inductionWedge k X` is `inductionObj X`. -/
@[simp]
theorem inductionWedge_pt (X : C) : (inductionWedge k X).pt = inductionObj X :=
  (rfl)

/-- The `Y`-projection of `inductionWedge k X` is `inductionEndπ X Y`. -/
@[simp]
theorem inductionWedge_ι (X Y : C) : (inductionWedge k X).ι Y = inductionEndπ X Y :=
  (rfl)

/-- `inductionWedge k X` is a limit wedge, realizing `inductionObj X` as the categorical end
`∫_{Y ∈ C} Y ⊗ X ⊗ Yᘁ`. -/
def isLimitInductionWedge (X : C) : Limits.IsLimit (inductionWedge k X) :=
  Limits.Multifork.IsLimit.mk (inductionWedge k X)
    (fun s ↦ inductionLift fun Y : C ↦ s.ι Y)
    (fun s Y ↦ inductionLift_comp_endπ (fun Y' : C ↦ s.ι Y')
      (fun {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂) ↦ Limits.Wedge.condition s g) Y)
    (fun s _m hm ↦ inductionObj_hom_ext_endπ fun Y ↦
      (hm Y).trans (inductionLift_comp_endπ (fun Y' : C ↦ s.ι Y')
        (fun {Y₁ Y₂ : C} (g : Y₁ ⟶ Y₂) ↦ Limits.Wedge.condition s g) Y).symm)

/-- The lift of a wedge `s` through `isLimitInductionWedge k X` is `inductionLift` on the legs
of `s`. -/
@[simp]
theorem isLimitInductionWedge_lift (X : C) (s : Limits.Wedge (inductionBifunctor X)) :
    (isLimitInductionWedge k X).lift s = inductionLift fun Y : C ↦ s.ι Y :=
  (rfl)

omit [Fintype (SimpleClasses C)] in
/-- `inductionBifunctor X` admits a categorical end. -/
theorem hasEnd_inductionBifunctor [Finite (SimpleClasses C)] (X : C) :
    Limits.HasEnd (inductionBifunctor X) := by
  let := Fintype.ofFinite (SimpleClasses C)
  exact Limits.HasLimit.mk ⟨inductionWedge k X, isLimitInductionWedge k X⟩

/-- Canonical comparison isomorphism between `inductionObj X` and Mathlib's chosen end
`Limits.end_ (inductionBifunctor X)`. -/
def inductionObjIsoEnd (X : C) [Limits.HasEnd (inductionBifunctor X)] :
    inductionObj X ≅ Limits.end_ (inductionBifunctor X) :=
  (isLimitInductionWedge k X).conePointUniqueUpToIso (Limits.limit.isLimit _)

/-- Composing the forward comparison isomorphism with Mathlib's chosen end projection
`Limits.end_.π (inductionBifunctor X) Y` recovers `inductionEndπ X Y`. -/
@[reassoc (attr := simp)]
theorem inductionObjIsoEnd_hom_comp_end_π (X Y : C)
    [Limits.HasEnd (inductionBifunctor X)] :
    (inductionObjIsoEnd k X).hom ≫ Limits.end_.π (inductionBifunctor X) Y =
      inductionEndπ X Y :=
  (isLimitInductionWedge k X).conePointUniqueUpToIso_hom_comp
    (Limits.limit.isLimit _) (Limits.WalkingMulticospan.left Y)

/-- Composing the inverse comparison isomorphism with `inductionEndπ X Y` recovers Mathlib's
chosen end projection `Limits.end_.π (inductionBifunctor X) Y`. -/
@[reassoc (attr := simp)]
theorem inductionObjIsoEnd_inv_comp_inductionEndπ (X Y : C)
    [Limits.HasEnd (inductionBifunctor X)] :
    (inductionObjIsoEnd k X).inv ≫ inductionEndπ X Y =
      Limits.end_.π (inductionBifunctor X) Y :=
  (isLimitInductionWedge k X).conePointUniqueUpToIso_inv_comp
    (Limits.limit.isLimit _) (Limits.WalkingMulticospan.left Y)

/-- `inductionObjIsoEnd` is natural in `X`: `inductionMap f` corresponds to
`Limits.end_.map (inductionBifunctorMap f)`. -/
@[reassoc (attr := simp)]
theorem inductionMap_comp_inductionObjIsoEnd_hom {X X' : C} (f : X ⟶ X')
    [Limits.HasEnd (inductionBifunctor X)] [Limits.HasEnd (inductionBifunctor X')] :
    inductionMap f ≫ (inductionObjIsoEnd k X').hom =
      (inductionObjIsoEnd k X).hom ≫ Limits.end_.map (inductionBifunctorMap f) := by
  refine Limits.end_.hom_ext fun Y ↦ ?_
  rw [Category.assoc, inductionObjIsoEnd_hom_comp_end_π,
    Category.assoc, Limits.end_.map_π, inductionObjIsoEnd_hom_comp_end_π_assoc,
    inductionBifunctorMap_app_app]
  exact inductionMap_comp_inductionEndπ f Y

/-- Inverse comparison form of naturality for `inductionObjIsoEnd`:
`Limits.end_.map (inductionBifunctorMap f)` corresponds to `inductionMap f`. -/
@[reassoc (attr := simp)]
theorem end_map_comp_inductionObjIsoEnd_inv {X X' : C} (f : X ⟶ X')
    [Limits.HasEnd (inductionBifunctor X)] [Limits.HasEnd (inductionBifunctor X')] :
    Limits.end_.map (inductionBifunctorMap f) ≫ (inductionObjIsoEnd k X').inv =
      (inductionObjIsoEnd k X).inv ≫ inductionMap f := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp,
    inductionMap_comp_inductionObjIsoEnd_hom]

end Wedge

end End

end CategoryTheory.Center
