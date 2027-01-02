/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
public import Mathlib.CategoryTheory.Abelian.Refinements
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCone.Basic
public import TauCeti.CategoryTheory.Shift.CommShift.Basic
import Mathlib.Algebra.Homology.HomotopyCategory.Plus
import TauCeti.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Projections of the mapping cocone and short exact sequences

The mapping cocone `mappingCocone φ` of a morphism `φ : K ⟶ L` of cochain complexes is
`(mappingCone φ)⟦-1⟧`, and its projections `mappingCocone.fst φ : mappingCocone φ ⟶ K` and
`mappingCocone.snd φ` are built from those of the mapping cone. This file records the components
of these projections, the differential of the second projection and of the two inclusions, and
the naturality of the projections and the inclusions with respect to the map
`mappingCocone.map` induced by a commutative square.

For a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of cochain complexes in an abelian category,
the first map lifts to the mapping cocone of the second, and this lift `X₁ ⟶ mappingCocone S.g`
is a quasi-isomorphism. This is dual to Mathlib's `mappingCone.quasiIso_descShortComplex`, which
compares the mapping cone of the first map with the third term.

For a map `z : G ⟶ F⟦1⟧` with a homotopy cofiber, `incShift` and `projShift` exhibit each term of
`F` as a summand of the corresponding term of `mappingCocone z`. The block from `G` to `F` in
degree `n` is `z.f n` followed by the shift identification.

## Main results

* `CochainComplex.mappingCocone.inl_v_fst_f_apply`, `inl_v_snd_v_apply`, `inr_v_fst_f_apply` and
  `inr_v_snd_v_apply`: the composites of the inclusions and the projections, on elements.
* `CochainComplex.mappingCocone.fst_f`, `CochainComplex.mappingCocone.snd_v`: the components of
  the projections of the mapping cocone are those of the mapping cone.
* `CochainComplex.mappingCocone.map`: the map of mapping cocones induced by a commutative square,
  with its description `map_def` as a shifted map of mapping cones and its functoriality `map_id`
  and `map_comp`.
* `CochainComplex.mappingCocone.map_fst`, `CochainComplex.mappingCocone.map_f_snd_v` and
  `CochainComplex.mappingCocone.ofHom_map_comp_snd`: the projections of the mapping cocone are
  natural in commutative squares.
* `CochainComplex.mappingCocone.fstCompHomotopy`: the standard null-homotopy of `fst φ ≫ φ`, given
  by minus the second projection.
* `CochainComplex.mappingCocone.lift_f`: the components of a morphism to the mapping cocone, in
  terms of the two inclusions.
* `CochainComplex.mappingCocone.lift_fst_snd`: the morphism to the mapping cocone given by its two
  projections is the identity.
* `CochainComplex.mappingCocone.ext_cochain_to_iff` and
  `CochainComplex.mappingCocone.ext_cochain_from_iff`: a cochain to or from the mapping cocone is
  determined by its composites with the two projections, or with the two inclusions.
* `CochainComplex.mappingCocone.inl_comp_ofHom_map` and
  `CochainComplex.mappingCocone.inr_comp_ofHom_map`: the inclusions in the mapping cocone are
  natural in commutative squares.
* `CochainComplex.mappingCocone.lift_comp_map`: the lift `x ↦ (α x, β x)` to the mapping cocone
  is natural in commutative squares compatible with `α` and `β`.
* `CochainComplex.mappingCocone.inl_v_d`, `CochainComplex.mappingCocone.inr_v_d`: the
  differential of the mapping cocone on the two inclusions; in particular `inr φ` sends cocycles
  to cocycles (`CochainComplex.mappingCocone.comp_inr_v_d_eq_zero`).
* `CochainComplex.mappingCocone.triangle_mor₃_f_shiftFunctorObjXIso_hom`: the connecting morphism
  of `CochainComplex.mappingCocone.triangle` is, in components, `CochainComplex.mappingCocone.inr`.
* `CochainComplex.mappingCocone.triangle_mor₃_naturality`: the connecting morphism is natural
  in commutative squares.
* `CochainComplex.mappingCocone.isStrictlyGE`: the mapping cocone of a morphism of complexes
  strictly concentrated in degrees at least `n` is strictly concentrated in degrees at least `n`.
* `CochainComplex.mappingCocone.acyclic_mappingCocone_iff_quasiIso`: the mapping cocone of a
  morphism is acyclic exactly when the morphism is a quasi-isomorphism;
* `CochainComplex.mappingCocone.quasiIso_lift_of_shortExact`: for a short exact sequence `S` of
  cochain complexes, the lift `S.X₁ ⟶ mappingCocone S.g` of `S.f` is a quasi-isomorphism.

## Mapping cocones of natural transformations and shifts

For a natural transformation `τ : F ⟶ G` of functors `D ⥤ CochainComplex C ℤ`, the mapping
cocones `X ↦ mappingCocone (τ.app X)` form the functor `NatTrans.mappingCoconeFunctor τ`, the
composite of `NatTrans.mappingConeFunctor τ` with `⟦-1⟧`. When `F`, `G` and `τ` commute with the
shifts, so does this functor: the shift of mapping cones is composed with the commutation of
`⟦-1⟧` with the shifts twisted by the sign `(-1)^a` (`TauCeti.shiftFunctorCommShift`). The two
signs cancel on the first component, so that the first projections
`mappingCocone (τ.app X) ⟶ F.obj X` form a natural transformation compatible with the shifts
(`NatTrans.mappingCoconeFunctorFst`).

When `τ` is induced by a natural transformation `α : F ⟶ G` of additive functors, the mapping
cocone functor sends the mapping cone triangle of a morphism `φ` to the mapping cone triangle of its
image (`NatTrans.mappingCoconeFunctorMapTriangleIso`). This combines the corresponding statement
for the mapping cone functor with the comparison `TauCeti.shiftFunctorMapTriangleIso` for `⟦-1⟧`
and Mathlib's `mappingCone.shiftTriangleIso`.
-/

public section

open CategoryTheory Limits HomologicalComplex

namespace CochainComplex.mappingCocone

open HomComplex

-- The composites of the inclusions and the projections, on elements of a concrete category.
attribute [elementwise (attr := simp)] inl_v_fst_f inl_v_snd_v inr_v_fst_f inr_v_snd_v

section

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]

omit [HasBinaryBiproducts C] in
/-- The components of the first projection of the mapping cocone are those of the first
projection of the mapping cone. -/
lemma fst_f {K L : CochainComplex C ℤ} (φ : K ⟶ L) [HasHomotopyCofiber φ] (p : ℤ) :
    (fst φ).f p = (mappingCone.fst φ).val.v (p + -1) p (by lia) := by
  simp [fst, Cochain.leftShift_v (n := 1) _ _ _ _ _ p _ (p + -1) (by lia)]
  rfl

/-- The map of mapping cocones induced by a commutative square: the shift by `-1` of the map
`mappingCone.map` of mapping cones. -/
@[expose]
noncomputable def map {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)
    (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) :
    mappingCocone φ₁ ⟶ mappingCocone φ₂ :=
  (mappingCone.map φ₁ φ₂ a b comm)⟦(-1 : ℤ)⟧'

/-- The map of mapping cocones induced by a commutative square is the shift by `-1` of the map
`mappingCone.map` of mapping cones. -/
lemma map_def {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)
    (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) :
    map φ₁ φ₂ a b comm = (mappingCone.map φ₁ φ₂ a b comm)⟦(-1 : ℤ)⟧' :=
  (rfl)

/-- The identity square induces the identity of the mapping cocone. -/
@[simp]
lemma map_id {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    map φ φ (𝟙 K) (𝟙 L) (by simp) = 𝟙 (mappingCocone φ) := by
  rw [map_def, mappingCone.map_id]
  -- `mappingCocone φ` is `(mappingCone φ)⟦-1⟧` only up to unfolding; `exact` sees through
  -- this to apply the functoriality of the shift.
  exact CategoryTheory.Functor.map_id _ _

/-- Maps of mapping cocones are compatible with the composition of commutative squares. -/
@[reassoc]
lemma map_comp {K₁ L₁ K₂ L₂ K₃ L₃ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂)
    (φ₃ : K₃ ⟶ L₃) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) (a' : K₂ ⟶ K₃)
    (b' : L₂ ⟶ L₃) (comm' : φ₂ ≫ b' = a' ≫ φ₃) :
    map φ₁ φ₃ (a ≫ a') (b ≫ b') (by rw [reassoc_of% comm, comm', Category.assoc]) =
      map φ₁ φ₂ a b comm ≫ map φ₂ φ₃ a' b' comm' := by
  rw [map_def, map_def, map_def, mappingCone.map_comp φ₁ φ₂ φ₃ a b comm a' b' comm']
  -- `mappingCocone φ` is `(mappingCone φ)⟦-1⟧` only up to unfolding; `exact` sees through
  -- this to apply the functoriality of the shift.
  exact Functor.map_comp _ _ _

/-- The first projection of the mapping cocone is natural in commutative squares. -/
@[reassoc (attr := simp)]
lemma map_fst {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂) :
    map φ₁ φ₂ a b comm ≫ fst φ₂ = fst φ₁ ≫ a := by
  ext n : 1
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, fst_f, fst_f, map_def,
    shiftFunctor_map_f']
  -- `mappingCocone φ` is `(mappingCone φ)⟦-1⟧` only up to unfolding, so the components are
  -- restated in matching types before applying the extensionality lemma.
  change (mappingCone.map φ₁ φ₂ a b comm).f (n + -1) ≫
      (mappingCone.fst φ₂).val.v (n + -1) n (by lia) =
    (mappingCone.fst φ₁).val.v (n + -1) n (by lia) ≫ a.f n
  apply mappingCone.ext_from φ₁ n (n + -1) (by lia) <;> simp [mappingCone.map]

/-- The first projection of the mapping cocone is natural in commutative squares, in each degree. -/
@[reassoc (attr := simp)]
lemma map_f_fst_f {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂)
    (p : ℤ) :
    (map φ₁ φ₂ a b comm).f p ≫ (fst φ₂).f p = (fst φ₁).f p ≫ a.f p :=
  congr_hom (map_fst φ₁ φ₂ a b comm) p

omit [HasBinaryBiproducts C] in
/-- The components of the second projection of the mapping cocone are those of the second
projection of the mapping cone. -/
lemma snd_v {K L : CochainComplex C ℤ} (φ : K ⟶ L) [HasHomotopyCofiber φ]
    (p q : ℤ) (hpq : p + -1 = q) :
    (snd φ).v p q hpq = (mappingCone.snd φ).v (p + -1) q (by omega) := by
  subst hpq
  -- `snd φ` is a left shift of `mappingCone.snd φ`, but its source `mappingCocone φ` is
  -- `(mappingCone φ)⟦-1⟧` only up to unfolding, so it is restated before `leftShift_v` applies.
  change ((mappingCone.snd φ).leftShift (-1) (-1) (zero_add _)).v p (p + -1) rfl = _
  rw [Cochain.leftShift_v _ (-1) (-1) _ p (p + -1) rfl (p + -1) (add_zero _)]
  simp [Int.negOnePow_even 2 ⟨1, rfl⟩]

omit [HasBinaryBiproducts C] in
/-- The second projection of the native shifted cone has differential `-f a - d b`. -/
lemma d_snd_v {K L : CochainComplex C ℤ} (f : K ⟶ L) [HasHomotopyCofiber f] (p : ℤ) :
    (mappingCocone f).d p (p + 1) ≫ (snd f).v (p + 1) p (by omega) =
      -(fst f).f p ≫ f.f p -
        (snd f).v p (p + -1) rfl ≫ L.d (p + -1) p := by
  rw [snd_v, snd_v, fst_f]
  -- Restate the native cocone as the shifted cone so its differential formula applies.
  change ((mappingCone f)⟦(-1 : ℤ)⟧).d p (p + 1) ≫ _ = _
  simp only [shiftFunctor_obj_d', Int.negOnePow_neg, Int.negOnePow_one,
    Units.neg_smul, one_smul, Preadditive.neg_comp]
  have hcomp (i : ℤ) (hi : i = p) :
      (mappingCone f).d (p + -1) i ≫ (mappingCone.snd f).v i p (by omega) =
        (mappingCone f).d (p + -1) p ≫ (mappingCone.snd f).v p p (add_zero p) := by
    subst hi
    rfl
  rw [hcomp _ (by omega), mappingCone.d_snd_v f (p + -1) p (by omega)]
  simp only [neg_add, sub_eq_add_neg]
  rfl

omit [HasBinaryBiproducts C] in
/-- The differential of the second projection is minus the composite `Cocone(f) → X → Y`. -/
@[simp]
lemma δ_snd {K L : CochainComplex C ℤ} (f : K ⟶ L) [HasHomotopyCofiber f] :
    δ (-1) 0 (mappingCocone.snd f) = -Cochain.ofHom (mappingCocone.fst f ≫ f) := by
  -- `snd f` is a left shift of `mappingCone.snd f`, but its source `mappingCocone f` is not
  -- syntactically `(mappingCone f)⟦-1⟧`, so `Cochain.δ_leftShift` does not apply; we compute
  -- componentwise with `d_snd_v`.
  ext p
  rw [δ_v (-1) 0 (by omega) _ p p (by omega) (p + -1) (p + 1) (by omega) (by omega)]
  simp only [Int.negOnePow_zero, one_smul, Cochain.ofHom_v, HomologicalComplex.comp_f,
    Cochain.neg_v]
  rw [d_snd_v f p]
  simp [sub_eq_add_neg]

omit [HasBinaryBiproducts C] in
/-- The standard null-homotopy of the composite `Cocone(f) → K → L`, whose components are minus
those of the second projection. -/
noncomputable def fstCompHomotopy {K L : CochainComplex C ℤ} (f : K ⟶ L) [HasHomotopyCofiber f] :
    Homotopy (fst f ≫ f) 0 :=
  (Cochain.equivHomotopy _ _).symm ⟨-snd f, by simp⟩

omit [HasBinaryBiproducts C] in
/-- As a cochain, the standard null-homotopy of `Cocone(f) → K → L` is minus the second
projection. -/
@[simp]
lemma ofHomotopy_fstCompHomotopy {K L : CochainComplex C ℤ} (f : K ⟶ L) [HasHomotopyCofiber f] :
    Cochain.ofHomotopy (fstCompHomotopy f) = -snd f :=
  congrArg Subtype.val ((Cochain.equivHomotopy _ _).apply_symm_apply ⟨-snd f, by simp⟩)

/-- The second projection of the mapping cocone is natural in commutative squares. -/
@[reassoc (attr := simp)]
lemma map_f_snd_v {K₁ L₁ K₂ L₂ : CochainComplex C ℤ}
    (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂)
    (p : ℤ) :
    (map φ₁ φ₂ a b comm).f p ≫ (snd φ₂).v p (p + -1) rfl =
      (snd φ₁).v p (p + -1) rfl ≫ b.f (p + -1) := by
  rw [snd_v, snd_v, map_def, shiftFunctor_map_f']
  -- As in `map_fst`, the components are restated in matching
  -- types before applying the extensionality lemma for maps out of the mapping cone.
  change (mappingCone.map φ₁ φ₂ a b comm).f (p + -1) ≫
      (mappingCone.snd φ₂).v (p + -1) (p + -1) (add_zero _) =
    (mappingCone.snd φ₁).v (p + -1) (p + -1) (add_zero _) ≫ b.f (p + -1)
  apply mappingCone.ext_from φ₁ p (p + -1) (by lia) <;> simp [mappingCone.map]

omit [HasBinaryBiproducts C] in
/-- Two morphisms to a term of the mapping cocone are equal if their compositions with both
projections are. -/
lemma ext_to {K L : CochainComplex C ℤ} (φ : K ⟶ L) [HasHomotopyCofiber φ] (p q : ℤ)
    (hpq : p + -1 = q) {A : C}
    {f g : A ⟶ (mappingCocone φ).X p}
    (h₁ : f ≫ (fst φ).f p = g ≫ (fst φ).f p)
    (h₂ : f ≫ (snd φ).v p q hpq = g ≫ (snd φ).v p q hpq) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← id_X φ p q hpq, Preadditive.comp_add,
    Preadditive.comp_add, reassoc_of% h₁, reassoc_of% h₂]

omit [HasBinaryBiproducts C] in
/-- The components of the morphism `lift φ α β _` to the mapping cocone are the sums of those of
`α` and `β`, followed by the two inclusions. -/
lemma lift_f {K L M : CochainComplex C ℤ} (φ : K ⟶ L) [HasHomotopyCofiber φ] (α : M ⟶ K)
    (β : Cochain M L (-1)) (hαβ : δ (-1) 0 β + Cochain.ofHom (α ≫ φ) = 0) (p q : ℤ)
    (hpq : p + -1 = q) :
    (lift φ α β hαβ).f p =
      α.f p ≫ (inl φ).v p p (add_zero p) + β.v p q hpq ≫ (inr φ).val.v q p (by lia) := by
  apply ext_to φ p q hpq <;> simp

omit [HasBinaryBiproducts C] in
/-- The morphism to the mapping cocone of `φ` given by its two projections is the identity. -/
@[simp]
lemma lift_fst_snd {K L : CochainComplex C ℤ} (φ : K ⟶ L) [HasHomotopyCofiber φ] :
    lift φ (fst φ) (snd φ) (by simp) = 𝟙 _ := by
  ext n
  apply ext_to φ n (n + -1) rfl <;> simp

omit [HasBinaryBiproducts C] in
/-- Two morphisms from a term of the mapping cocone are equal if their compositions with both
inclusions are. -/
lemma ext_from {K L : CochainComplex C ℤ} (φ : K ⟶ L) [HasHomotopyCofiber φ] (p q : ℤ)
    (hpq : p + 1 = q) {A : C} {f g : (mappingCocone φ).X q ⟶ A}
    (h₁ : (inl φ).v q q (add_zero q) ≫ f = (inl φ).v q q (add_zero q) ≫ g)
    (h₂ : (inr φ).val.v p q hpq ≫ f = (inr φ).val.v p q hpq ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← id_X φ q p (by omega), Preadditive.add_comp,
    Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc, h₁, h₂]

omit [HasBinaryBiproducts C] in
/-- Two cochains to the mapping cocone are equal exactly when their compositions with both
projections are. -/
lemma ext_cochain_to_iff {K L M : CochainComplex C ℤ} (φ : K ⟶ L) [HasHomotopyCofiber φ]
    (n m : ℤ) (hnm : n + -1 = m) {z z' : Cochain M (mappingCocone φ) n} :
    z = z' ↔
      z.comp (Cochain.ofHom (fst φ)) (add_zero n) = z'.comp (Cochain.ofHom (fst φ)) (add_zero n) ∧
        z.comp (snd φ) hnm = z'.comp (snd φ) hnm := by
  refine ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  ext p q hpq
  apply ext_to φ q (q + -1) rfl
  · simpa using Cochain.congr_v h₁ p q hpq
  · simpa [Cochain.comp_v _ _ hnm p q (q + -1) hpq rfl] using
      Cochain.congr_v h₂ p (q + -1) (by omega)

omit [HasBinaryBiproducts C] in
/-- Two cochains from the mapping cocone are equal exactly when their compositions with both
inclusions are. -/
lemma ext_cochain_from_iff {K L M : CochainComplex C ℤ} (φ : K ⟶ L) [HasHomotopyCofiber φ]
    (n m : ℤ) (hnm : 1 + n = m) {z z' : Cochain (mappingCocone φ) M n} :
    z = z' ↔
      (inl φ).comp z (zero_add n) = (inl φ).comp z' (zero_add n) ∧
        (inr φ).val.comp z hnm = (inr φ).val.comp z' hnm := by
  refine ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  ext p q hpq
  apply ext_from φ (p + -1) p (by omega)
  · simpa using Cochain.congr_v h₁ p q hpq
  · simpa [Cochain.comp_v _ _ hnm (p + -1) p q (by omega) hpq] using
      Cochain.congr_v h₂ (p + -1) q (by omega)

section

variable {K L : CochainComplex C ℤ} (φ : K ⟶ L) [HasHomotopyCofiber φ]

omit [HasBinaryBiproducts C] in
/-- The inclusion of `K` followed by the projection to `K` is the identity. -/
@[simp]
lemma inl_fst :
    (inl φ).comp (Cochain.ofHom (fst φ)) (add_zero 0) = Cochain.ofHom (𝟙 K) := by
  ext p
  simp

omit [HasBinaryBiproducts C] in
/-- The inclusion of `K` followed by the projection to `L` is zero. -/
@[simp]
lemma inl_snd : (inl φ).comp (snd φ) (zero_add (-1)) = 0 := by
  ext p q hpq
  simp

omit [HasBinaryBiproducts C] in
/-- The inclusion of `L` followed by the projection to `K` is zero. -/
@[simp]
lemma inr_fst : (inr φ).val.comp (Cochain.ofHom (fst φ)) (add_zero 1) = 0 := by
  ext p q hpq
  simp

omit [HasBinaryBiproducts C] in
/-- The inclusion of `L` followed by the projection to `L` is the identity. -/
@[simp]
lemma inr_snd :
    (inr φ).val.comp (snd φ) (add_neg_cancel 1) = Cochain.ofHom (𝟙 L) := by
  ext p
  simp [Cochain.comp_v _ _ (add_neg_cancel 1) p (p + 1) p rfl (by omega)]

variable {M : CochainComplex C ℤ} {d e : ℤ}

omit [HasBinaryBiproducts C] in
/-- A variant of `inl_fst` followed by a further cochain. -/
@[simp]
lemma inl_fst_assoc (γ : Cochain K M d) :
    (inl φ).comp ((Cochain.ofHom (fst φ)).comp γ (zero_add d)) (zero_add d) = γ := by
  rw [← Cochain.comp_assoc_of_first_is_zero_cochain, inl_fst, Cochain.id_comp]

omit [HasBinaryBiproducts C] in
/-- A variant of `inl_snd` followed by a further cochain. -/
@[simp]
lemma inl_snd_assoc (γ : Cochain L M d) (he : -1 + d = e) :
    (inl φ).comp ((snd φ).comp γ he) (zero_add e) = 0 := by
  rw [← Cochain.comp_assoc_of_first_is_zero_cochain, inl_snd, Cochain.zero_comp]

omit [HasBinaryBiproducts C] in
/-- A variant of `inr_fst` followed by a further cochain. -/
@[simp]
lemma inr_fst_assoc (γ : Cochain K M d) (he : 1 + d = e) :
    (inr φ).val.comp ((Cochain.ofHom (fst φ)).comp γ (zero_add d)) he = 0 := by
  rw [← Cochain.comp_assoc_of_second_is_zero_cochain, inr_fst, Cochain.zero_comp]

omit [HasBinaryBiproducts C] in
/-- A variant of `inr_snd` followed by a further cochain. -/
@[simp]
lemma inr_snd_assoc (γ : Cochain L M d) (he : -1 + d = e) :
    (inr φ).val.comp ((snd φ).comp γ he) (by omega) = γ := by
  rw [← Cochain.comp_assoc _ _ _ (add_neg_cancel 1) he (by omega), inr_snd, Cochain.id_comp]

end

section

variable {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂)
  (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂)

/-- The second projection of the mapping cocone is natural in commutative squares, as a cochain. -/
@[simp]
lemma ofHom_map_comp_snd :
    (Cochain.ofHom (map φ₁ φ₂ a b comm)).comp (snd φ₂) (zero_add (-1)) =
      (snd φ₁).comp (Cochain.ofHom b) (add_zero (-1)) := by
  ext p q hpq
  obtain rfl : q = p + -1 := by omega
  simp

/-- The inclusion of the source in the mapping cocone is natural in commutative squares. -/
@[simp]
lemma inl_comp_ofHom_map :
    (inl φ₁).comp (Cochain.ofHom (map φ₁ φ₂ a b comm)) (add_zero 0) =
      (Cochain.ofHom a).comp (inl φ₂) (zero_add 0) := by
  apply (ext_cochain_to_iff φ₂ 0 (-1) (by omega)).2
  constructor
  · rw [Cochain.comp_assoc_of_third_is_zero_cochain, ← Cochain.ofHom_comp, map_fst]
    simp
  · rw [Cochain.comp_assoc_of_second_is_zero_cochain, ofHom_map_comp_snd]
    simp

/-- The inclusion of the target in the mapping cocone is natural in commutative squares. -/
@[simp]
lemma inr_comp_ofHom_map :
    (inr φ₁).val.comp (Cochain.ofHom (map φ₁ φ₂ a b comm)) (add_zero 1) =
      (Cochain.ofHom b).comp (inr φ₂).val (zero_add 1) := by
  apply (ext_cochain_to_iff φ₂ 1 0 (by omega)).2
  constructor
  · rw [Cochain.comp_assoc_of_third_is_zero_cochain, ← Cochain.ofHom_comp, map_fst]
    simp
  · rw [Cochain.comp_assoc_of_second_is_zero_cochain, ofHom_map_comp_snd]
    simp [Cochain.comp_assoc_of_first_is_zero_cochain]

end

/-- The lift `x ↦ (α x, β x)` to the mapping cocone is natural in commutative squares: if
`α₁ ≫ a = c ≫ α₂` and `β₁ ≫ b = c ≫ β₂`, then lifting `(α₁, β₁)` and applying the map of mapping
cocones induced by a square with sides `a` and `b` is `c` followed by lifting `(α₂, β₂)`. -/
@[reassoc]
lemma lift_comp_map {K₁ L₁ K₂ L₂ M₁ M₂ : CochainComplex C ℤ}
    (φ₁ : K₁ ⟶ L₁) (φ₂ : K₂ ⟶ L₂) (a : K₁ ⟶ K₂) (b : L₁ ⟶ L₂) (comm : φ₁ ≫ b = a ≫ φ₂)
    (α₁ : M₁ ⟶ K₁) (α₂ : M₂ ⟶ K₂) (c : M₁ ⟶ M₂) (hα : α₁ ≫ a = c ≫ α₂)
    (β₁ : Cochain M₁ L₁ (-1)) (β₂ : Cochain M₂ L₂ (-1))
    (hβ : β₁.comp (Cochain.ofHom b) (add_zero _) = (Cochain.ofHom c).comp β₂ (zero_add _))
    (h₁ : δ (-1) 0 β₁ + Cochain.ofHom (α₁ ≫ φ₁) = 0)
    (h₂ : δ (-1) 0 β₂ + Cochain.ofHom (α₂ ≫ φ₂) = 0) :
    lift φ₁ α₁ β₁ h₁ ≫ map φ₁ φ₂ a b comm = c ≫ lift φ₂ α₂ β₂ h₂ := by
  ext p : 1
  apply ext_to φ₂ p (p + -1) rfl
  · have h := HomologicalComplex.congr_hom (map_fst φ₁ φ₂ a b comm) p
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f] at h
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc, h,
      lift_f_fst_f_assoc, lift_f_fst_f, ← HomologicalComplex.comp_f, hα, HomologicalComplex.comp_f]
  · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc,
      map_f_snd_v, lift_f_snd_v_assoc, lift_f_snd_v]
    simpa using Cochain.congr_v hβ p (p + -1) rfl

/-- The differential of the mapping cocone on the inclusion of `K`:
`d (inl a) = inl (d a) - inr (φ a)`. -/
@[reassoc]
lemma inl_v_d {K L : CochainComplex C ℤ} (φ : K ⟶ L) (p q : ℤ) (hpq : p + 1 = q) :
    (inl φ).v p p (add_zero p) ≫ (mappingCocone φ).d p q =
      K.d p q ≫ (inl φ).v q q (add_zero q) - φ.f p ≫ (inr φ).val.v p q hpq := by
  obtain rfl : q = p + 1 := hpq.symm
  apply ext_to φ (p + 1) p (by lia)
  · rw [Category.assoc, ← (fst φ).comm, inl_v_fst_f_assoc]
    simp
  · simp [d_snd_v]

/-- The inclusion `inr φ` of `L` is a cocycle of degree `1`:
`d (inr b) = -inr (d b)`. -/
@[reassoc]
lemma inr_v_d {K L : CochainComplex C ℤ} (φ : K ⟶ L) (p q r : ℤ) (hpq : p + 1 = q)
    (hqr : q + 1 = r) :
    (inr φ).val.v p q hpq ≫ (mappingCocone φ).d q r = -(L.d p q ≫ (inr φ).val.v q r hqr) := by
  have h := δ_v 1 2 rfl (inr φ).val p r (by lia) q q (by lia) hpq
  rw [Cocycle.δ_eq_zero, Cochain.zero_v, Int.negOnePow_even 2 ⟨1, rfl⟩, one_smul] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The inclusion `inr φ` sends cocycles of `L` to cocycles of the mapping cocone: if
`x ≫ d = 0`, then `(x ≫ inr φ) ≫ d = 0`. -/
lemma comp_inr_v_d_eq_zero {K L : CochainComplex C ℤ} (φ : K ⟶ L) {A : C} (p q r : ℤ)
    (hpq : p + 1 = q) (hqr : q + 1 = r) (x : A ⟶ L.X p) (hx : x ≫ L.d p q = 0) :
    (x ≫ (inr φ).val.v p q hpq) ≫ (mappingCocone φ).d q r = 0 := by
  simp [inr_v_d φ p q r hpq hqr, reassoc_of% hx]

/-- The connecting morphism `L ⟶ (mappingCocone φ)⟦1⟧` of the triangle `mappingCocone.triangle φ`
is, in components, the inclusion `mappingCocone.inr φ` of `L` into the mapping cocone, without
sign. -/
@[reassoc]
lemma triangle_mor₃_f_shiftFunctorObjXIso_hom {K L : CochainComplex C ℤ} (φ : K ⟶ L)
    (p q : ℤ) (hpq : p + 1 = q) :
    (triangle φ).mor₃.f p ≫ ((mappingCocone φ).shiftFunctorObjXIso 1 p q (by omega)).hom =
      (inr φ).val.v p q hpq := by
  subst hpq
  -- `mappingCocone φ` is `(mappingCone φ)⟦-1⟧` only up to unfolding, so the components are
  -- restated in matching types before `rightShift_v` applies.
  change ((mappingCone.inr φ).f p ≫ ((shiftFunctorCompIsoId (CochainComplex C ℤ) (-1 : ℤ) 1
      (by lia)).inv.app (mappingCone φ)).f p) ≫
      (((mappingCone φ)⟦(-1 : ℤ)⟧).shiftFunctorObjXIso 1 p (p + 1) rfl).hom =
    ((Cochain.ofHom (mappingCone.inr φ)).rightShift (-1) 1 (by lia)).v p (p + 1) rfl
  rw [Cochain.rightShift_v _ _ _ _ p (p + 1) rfl p (add_zero p)]
  simp [shiftFunctorCompIsoId, shiftFunctorAdd'_hom_app_f', shiftFunctorZero_inv_app_f,
    shiftFunctorObjXIso]
  rfl

/-- The connecting morphism of the mapping cocone triangle is natural in commutative squares. -/
@[reassoc]
lemma triangle_mor₃_naturality {K L K' L' : CochainComplex C ℤ}
    (f : K ⟶ L) (g : K' ⟶ L') (a : K ⟶ K') (b : L ⟶ L')
    (w : f ≫ b = a ≫ g) :
    (triangle f).mor₃ ≫ (map f g a b w)⟦(1 : ℤ)⟧' = b ≫ (triangle g).mor₃ := by
  let e := shiftFunctorCompIsoId (CochainComplex C ℤ) (-1 : ℤ) 1 (by omega)
  let α := mappingCone.triangleMap f g a b w
  let S : ℤ → _ := CategoryTheory.shiftFunctor (CochainComplex C ℤ)
  -- The third cocone arrow is the cone inclusion followed by the inverse shift comparison.
  change ((mappingCone.triangle f).mor₂ ≫ e.inv.app _) ≫
    (S (-1) ⋙ S 1).map α.hom₃ = b ≫ (mappingCone.triangle g).mor₂ ≫ e.inv.app _
  rw [Category.assoc]
  calc
    _ = _ ≫ (α.hom₃ ≫ e.inv.app _) :=
      congrArg (_ ≫ ·) (e.inv.naturality α.hom₃).symm
    _ = (_ ≫ α.hom₃) ≫ _ := (Category.assoc _ _ _).symm
    _ = (α.hom₂ ≫ _) ≫ _ := congrArg (· ≫ _) α.comm₂
    _ = _ := Category.assoc _ _ _

/-- The mapping cocone of a morphism of cochain complexes which are both strictly concentrated
in degrees at least `n` is strictly concentrated in degrees at least `n`. -/
instance isStrictlyGE {K L : CochainComplex C ℤ} (φ : K ⟶ L) (n : ℤ) [K.IsStrictlyGE n]
    [L.IsStrictlyGE n] : (mappingCocone φ).IsStrictlyGE n := by
  have := isStrictlyGE_mappingCone φ n n (n - 1)
  exact (mappingCone φ).isStrictlyGE_shift (n - 1) (-1) n (by lia)

end

section Abelian

variable {C : Type*} [Category* C] [Abelian C]

/-- The mapping cocone of a morphism is acyclic exactly when the morphism is a
quasi-isomorphism. -/
theorem acyclic_mappingCocone_iff_quasiIso {K L : CochainComplex C ℤ} (φ : K ⟶ L) :
    (mappingCocone φ).Acyclic ↔ QuasiIso φ := by
  rw [mappingCocone, acyclic_shift_iff, ← quasiIso_iff_acyclic_mappingCone]

variable {K L : CochainComplex C ℤ} (φ : K ⟶ L)

/-- The map `mappingCocone φ ⟶ mappingCocone (𝟙 L)` induced by the square from `φ` to `𝟙 L`;
it is `φ` on the first component and the identity on the second. -/
private noncomputable def toId : mappingCocone φ ⟶ mappingCocone (𝟙 L) :=
  map φ (𝟙 L) φ (𝟙 L) (by simp)

@[reassoc]
private lemma toId_comp_fst : toId φ ≫ fst (𝟙 L) = fst φ ≫ φ :=
  map_fst _ _ _ _ _

@[reassoc]
private lemma toId_f_fst_f (p : ℤ) : (toId φ).f p ≫ (fst (𝟙 L)).f p = (fst φ).f p ≫ φ.f p :=
  map_f_fst_f _ _ _ _ _ p

@[reassoc]
private lemma toId_f_snd_v (p : ℤ) :
    (toId φ).f p ≫ (snd (𝟙 L)).v p (p + -1) rfl = (snd φ).v p (p + -1) rfl :=
  (map_f_snd_v _ _ _ _ _ p).trans (Category.comp_id _)

/-- The map to the mapping cocone of `𝟙 L` is a degreewise epimorphism when `φ` is. -/
private lemma epi_toId_f (p : ℤ) [Epi (φ.f p)] : Epi ((toId φ).f p) := by
  rw [epi_iff_surjective_up_to_refinements]
  intro A y
  obtain ⟨A', π, hπ, x, hx⟩ :=
    surjective_up_to_refinements_of_epi (φ.f p) (y ≫ (fst (𝟙 L)).f p)
  refine ⟨A', π, hπ, x ≫ (inl φ).v p p (add_zero p) +
    π ≫ y ≫ (snd (𝟙 L)).v p (p + -1) rfl ≫ (inr φ).val.v (p + -1) p (by lia), ?_⟩
  apply ext_to (𝟙 L) p (p + -1) rfl
  · simp [toId_f_fst_f, hx]
  · simp [toId_f_snd_v]

variable {S : ShortComplex (CochainComplex C ℤ)}

@[reassoc (attr := simp)]
private lemma lift_comp_toId : lift S.g S.f 0 (by simp) ≫ toId S.g = 0 := by
  ext p
  apply ext_to _ p (p + -1) rfl
  · rw [← HomologicalComplex.comp_f, Category.assoc, toId_comp_fst, lift_fst_assoc, S.zero]
    simp
  · simp [toId_f_snd_v]

/-- The lift of `S.f` to the mapping cocone of `S.g` is the kernel of the map to the mapping
cocone of `𝟙 S.X₃`, degreewise. -/
private lemma shortExact_lift_toId (hS : S.ShortExact) :
    (ShortComplex.mk _ _ (lift_comp_toId (S := S))).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun p ↦ ?_
  have hSp := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).1 hS p
  have : Mono (S.f.f p) := hSp.mono_f
  have : Epi (S.g.f p) := hSp.epi_g
  refine .mk' ?_ (mono_of_mono_fac (lift_f_fst_f S.g S.f 0 (by simp) p)) (epi_toId_f S.g p)
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro A x (hx : x ≫ (toId S.g).f p = 0)
  have h₁ : (x ≫ (fst S.g).f p) ≫ S.g.f p = 0 := by
    simpa [toId_f_fst_f] using hx =≫ (fst (𝟙 S.X₃)).f p
  have h₂ : x ≫ (snd S.g).v p (p + -1) rfl = 0 := by
    simpa [toId_f_snd_v] using hx =≫ (snd (𝟙 S.X₃)).v p (p + -1) rfl
  obtain ⟨A', π, hπ, z, hz⟩ :=
    (ShortComplex.exact_iff_exact_up_to_refinements _).1 hSp.exact _ h₁
  refine ⟨A', π, hπ, z, (?_ : π ≫ x = z ≫ (lift S.g S.f 0 (by simp)).f p)⟩
  apply ext_to S.g p (p + -1) rfl
  · simpa using hz
  · simp [h₂]

/-- For a short exact sequence `0 ⟶ X₁ ⟶ X₂ ⟶ X₃ ⟶ 0` of cochain complexes, the lift
`X₁ ⟶ mappingCocone S.g` of `S.f` is a quasi-isomorphism. -/
theorem quasiIso_lift_of_shortExact (hS : S.ShortExact) :
    QuasiIso (lift S.g S.f 0 (by simp)) := by
  -- The proof does not compare connecting maps: the lift is the kernel of a degreewise
  -- epimorphism onto the mapping cocone of `𝟙 X₃`, which is contractible. We use the long exact
  -- homology sequence of the short exact sequence
  -- `X₁ ⟶ mappingCocone S.g ⟶ mappingCocone (𝟙 X₃)`, whose third term is acyclic.
  have hT := shortExact_lift_toId hS
  have hC := (acyclic_mappingCocone_iff_quasiIso (𝟙 S.X₃)).2 inferInstance
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have : Mono (homologyMap (lift S.g S.f 0 (by simp)) n) :=
    (hT.homology_exact₁ (n - 1) n (by simp)).mono_g
      (((hC (n - 1)).isZero_homology).eq_of_src _ _)
  have : Epi (homologyMap (lift S.g S.f 0 (by simp)) n) :=
    (hT.homology_exact₂ n).epi_f (((hC n).isZero_homology).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end Abelian

end CochainComplex.mappingCocone

namespace CochainComplex.mappingCocone

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  {K L : CochainComplex C ℤ}

/-- Under the shift of mapping cones `CochainComplex.mappingCone.shiftIso`, followed by the
commutation `X⟦-1⟧⟦a⟧ ≅ X⟦a⟧⟦-1⟧` twisted by the sign `(-1)^a`, the shifted first projection of the
mapping cocone of `φ` is the first projection of the mapping cocone of `φ⟦a⟧'`. -/
lemma shiftFunctor_map_shiftIso_inv_comp_fst (φ : K ⟶ L) (a : ℤ) :
    (mappingCone.shiftIso φ a).inv⟦(-1 : ℤ)⟧' ≫
      ((a * -1).negOnePow • (shiftFunctorComm _ a (-1)).hom.app (mappingCone φ)) ≫
        (fst φ)⟦a⟧' = fst (φ⟦a⟧') := by
  ext p
  have h₁ := fst_f φ (p + a)
  have h₂ := fst_f (φ⟦a⟧') p
  simp only [HomologicalComplex.comp_f, shiftFunctor_map_f']
  -- The mapping cocone is `(mappingCone φ)⟦-1⟧` only up to unfolding, so the components of the
  -- first projections are rewritten up to that unfolding.
  erw [h₁, h₂]
  simp [shiftFunctorComm_hom_app_f, HomComplex.Cochain.XIsoOfEq_hom_comp_v, smul_smul,
    Linear.units_smul_comp, Linear.comp_units_smul]

end CochainComplex.mappingCocone

noncomputable section ShiftedTarget

namespace CochainComplex

variable {C : Type*} [Category* C] [Preadditive C]

open HomologicalComplex HomComplex

namespace mappingCocone

variable {F G : CochainComplex C ℤ} (z : G ⟶ F⟦(1 : ℤ)⟧) [HasHomotopyCofiber z]

/-- The inclusion of the terms of `F` in the extension `mappingCocone z` of `G` by `F` given by a
map `z : G ⟶ F⟦1⟧`. The minus sign matches the one in the projection `projShift`. -/
def incShift (n : ℤ) : F.X n ⟶ (mappingCocone z).X n :=
  -(F.shiftFunctorObjXIso 1 (n + -1) n (by lia)).inv ≫ (inr z).val.v (n + -1) n (by lia)

/-- The projection to the terms of `F` of the extension `mappingCocone z` of `G` by `F` given by a
map `z : G ⟶ F⟦1⟧`. The minus sign cancels the sign of the off-diagonal block in `d_snd_v`. -/
def projShift (n : ℤ) : (mappingCocone z).X n ⟶ F.X n :=
  -(snd z).v n (n + -1) rfl ≫ (F.shiftFunctorObjXIso 1 (n + -1) n (by lia)).hom

/-- In degree `n`, the shifted inclusion is the negative of the shift identification followed
by the standard inclusion in degree `m = n - 1`. -/
lemma incShift_eq (n m : ℤ) (h : n + -1 = m) :
    incShift z n = -(F.shiftFunctorObjXIso 1 m n (by lia)).inv ≫ (inr z).val.v m n (by lia) := by
  subst h
  rfl

/-- In degree `n`, the shifted projection is the negative of the standard projection to degree
`m = n - 1` followed by the shift identification. -/
lemma projShift_eq (n m : ℤ) (h : n + -1 = m) :
    projShift z n = -(snd z).v n m h ≫ (F.shiftFunctorObjXIso 1 m n (by lia)).hom := by
  subst h
  rfl

/-- The shifted projection retracts the inclusion of the old summand. -/
@[reassoc (attr := simp)]
lemma incShift_projShift (n : ℤ) : incShift z n ≫ projShift z n = 𝟙 _ := by
  simp [incShift, projShift]

/-- The shifted projection kills the inclusion of the new summand. -/
@[reassoc (attr := simp)]
lemma inl_v_projShift (n : ℤ) : (inl z).v n n (add_zero n) ≫ projShift z n = 0 := by
  simp [projShift]

/-- The projection to the new summand kills the shifted inclusion. -/
@[reassoc (attr := simp)]
lemma incShift_fst_f (n : ℤ) : incShift z n ≫ (fst z).f n = 0 := by
  simp [incShift]

/-- The terms of the extension are the direct sums of the terms of `F` and `G`. -/
@[simp]
lemma projShift_incShift_add (n : ℤ) :
    projShift z n ≫ incShift z n + (fst z).f n ≫ (inl z).v n n (add_zero n) = 𝟙 _ := by
  rw [← id_X z n (n + -1) rfl, add_comm]
  simp [incShift, projShift]

/-- The component of the differential of the extension with values in `F`. -/
@[reassoc]
lemma d_projShift (n : ℤ) :
    (mappingCocone z).d n (n + 1) ≫ projShift z (n + 1) =
      (fst z).f n ≫ z.f n ≫ (F.shiftFunctorObjXIso 1 n (n + 1) rfl).hom +
        projShift z n ≫ F.d n (n + 1) := by
  rw [projShift_eq z (n + 1) n (by lia), projShift_eq z n (n + -1) rfl, Preadditive.neg_comp,
    Preadditive.comp_neg, ← Category.assoc, d_snd_v]
  simp [add_comm]

/-- The block from `G` to `F` is `z.f n` followed by the shift identification. -/
@[reassoc (attr := simp)]
lemma inl_v_d_projShift (n : ℤ) :
    (inl z).v n n (add_zero n) ≫ (mappingCocone z).d n (n + 1) ≫ projShift z (n + 1) =
      z.f n ≫ (F.shiftFunctorObjXIso 1 n (n + 1) rfl).hom := by
  simp [d_projShift]

/-- The inclusion of `F` in the extension commutes with the projections of the differentials to
`F`. -/
@[reassoc (attr := simp)]
lemma incShift_d_projShift (i j : ℤ) :
    incShift z i ≫ (mappingCocone z).d i j ≫ projShift z j = F.d i j := by
  by_cases h : i + 1 = j
  · subst h
    simp [d_projShift]
  · simp [F.shape i j h, (mappingCocone z).shape i j h]

end mappingCocone

end CochainComplex

end ShiftedTarget

namespace CategoryTheory.NatTrans

open CochainComplex TauCeti

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type*} [Category* D] {F G : D ⥤ CochainComplex C ℤ} (τ : F ⟶ G)

/-- The mapping cocone of a natural transformation `τ : F ⟶ G` of functors with values in cochain
complexes, as the functor `X ↦ mappingCocone (τ.app X) = (mappingCone (τ.app X))⟦-1⟧`. -/
@[expose]
noncomputable def mappingCoconeFunctor : D ⥤ CochainComplex C ℤ :=
  mappingConeFunctor τ ⋙ CategoryTheory.shiftFunctor _ (-1)

@[simp]
theorem mappingCoconeFunctor_obj (X : D) :
    (mappingCoconeFunctor τ).obj X = mappingCocone (τ.app X) :=
  (rfl)

@[simp]
theorem mappingCoconeFunctor_map {X Y : D} (f : X ⟶ Y) :
    (mappingCoconeFunctor τ).map f =
      mappingCocone.map _ _ (F.map f) (G.map f) (τ.naturality f).symm :=
  (rfl)

/-- The first projections `mappingCocone (τ.app X) ⟶ F.obj X`, as a natural transformation. -/
@[expose]
noncomputable def mappingCoconeFunctorFst : mappingCoconeFunctor τ ⟶ F where
  app X := mappingCocone.fst (τ.app X)
  naturality _ _ f :=
    mappingCocone.map_fst _ _ _ _ (τ.naturality f).symm

@[simp]
theorem mappingCoconeFunctorFst_app (X : D) :
    (mappingCoconeFunctorFst τ).app X = mappingCocone.fst (τ.app X) :=
  (rfl)

variable [HasShift D ℤ] [F.CommShift ℤ] [G.CommShift ℤ] [NatTrans.CommShift τ ℤ]

/-- The mapping cocone of a natural transformation compatible with the shifts commutes with the
shifts: the mapping cone functor commutes with them, and `⟦-1⟧` commutes with the shift by `a`
through `shiftFunctorComm` twisted by the sign `(-1)^a`. -/
noncomputable instance : (mappingCoconeFunctor τ).CommShift ℤ :=
  letI := shiftFunctorCommShift (CochainComplex C ℤ) (-1)
  inferInstanceAs ((mappingConeFunctor τ ⋙ CategoryTheory.shiftFunctor _ (-1)).CommShift ℤ)

theorem mappingCoconeFunctor_commShiftIso_hom_app (a : ℤ) (X : D) :
    ((mappingCoconeFunctor τ).commShiftIso a).hom.app X =
      (mappingConeFunctorShiftIso τ a X).hom⟦(-1 : ℤ)⟧' ≫
        ((a * -1).negOnePow •
          (shiftFunctorComm _ a (-1)).hom.app (mappingCone (τ.app X))) := by
  let := shiftFunctorCommShift (CochainComplex C ℤ) (-1)
  refine (Functor.commShiftIso_comp_hom_app (mappingConeFunctor τ)
    (CategoryTheory.shiftFunctor _ (-1)) a X).trans ?_
  rw [shiftFunctorCommShift_commShiftIso_hom_app, mappingConeFunctor_commShiftIso_hom_app]
  -- The two sides differ only by `(mappingConeFunctor τ).obj X = mappingCone (τ.app X)`, which
  -- holds by definition (`mappingConeFunctor_obj`) but cannot be rewritten inside the dependent
  -- types of the morphisms.
  rfl

/-- The first projections of the mapping cocones commute with the shifts. -/
instance : NatTrans.CommShift (mappingCoconeFunctorFst τ) ℤ := ⟨fun a ↦ by
  refine NatTrans.ext (funext fun X ↦ ?_)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    mappingCoconeFunctor_commShiftIso_hom_app, mappingCoconeFunctorFst_app,
    mappingConeFunctorShiftIso_hom, Functor.map_comp, Category.assoc]
  -- The outer composition passes through `mappingCocone (τ.app X)⟦a⟧`, which is
  -- `(mappingCone (τ.app X))⟦-1⟧⟦a⟧` only up to unfolding, so it is reassociated by hand.
  exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (mappingCocone.shiftFunctor_map_shiftIso_inv_comp_fst _ _))).trans
      (mappingCocone.map_fst _ _ _ _ _)⟩

end CategoryTheory.NatTrans

namespace CategoryTheory.NatTrans

open CochainComplex TauCeti

variable {A : Type*} [Category* A] [Preadditive A] [HasBinaryBiproducts A]
  {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C] {F G : A ⥤ C}
  [F.Additive] [G.Additive] (α : F ⟶ G) {K L : CochainComplex A ℤ} (φ : K ⟶ L)

/-- For a natural transformation `α : F ⟶ G` of additive functors, the mapping cocone functor
`K ↦ mappingCocone (α.app K)` of the induced natural transformation of functors on cochain
complexes sends the mapping cone triangle of `φ` to the mapping cone triangle of its image,
compatibly with its commutation with the shifts. -/
noncomputable def mappingCoconeFunctorMapTriangleIso :
    (mappingCoconeFunctor (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ))).mapTriangle.obj
        (mappingCone.triangle φ) ≅
      mappingCone.triangle
        ((mappingCoconeFunctor (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ))).map φ) :=
  letI := shiftFunctorCommShift (CochainComplex C ℤ) (-1)
  (Functor.mapTriangleCompIso _ (CategoryTheory.shiftFunctor _ (-1))).app _ ≪≫
    (CategoryTheory.shiftFunctor _ (-1)).mapTriangle.mapIso
      (mappingConeFunctorMapTriangleIso α φ) ≪≫
    shiftFunctorMapTriangleIso _ (-1) _ ≪≫ mappingCone.shiftTriangleIso _ (-1)

/-! The components of `mappingCoconeFunctorMapTriangleIso` are composites of the components of
its four factors, whose objects agree only after unfolding `mappingCoconeFunctor`. The proofs
below therefore split the composite with `change`, rewrite the factors by their component lemmas,
and identify the remaining identities and signs. -/

@[simp]
lemma mappingCoconeFunctorMapTriangleIso_hom_hom₁ :
    (mappingCoconeFunctorMapTriangleIso α φ).hom.hom₁ = 𝟙 _ := by
  change _ ≫ _ ≫ _ ≫ (𝟙 _ : (_ : CochainComplex C ℤ) ⟶ _) = _
  simp only [Iso.app_hom, Functor.mapTriangleCompIso_hom_app_hom₁, Functor.mapIso_hom,
    Functor.mapTriangle_map_hom₁, mappingConeFunctorMapTriangleIso_hom_hom₁, Functor.map_id,
    shiftFunctorMapTriangleIso_hom_hom₁]
  exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.id_comp _))

@[simp]
lemma mappingCoconeFunctorMapTriangleIso_hom_hom₂ :
    (mappingCoconeFunctorMapTriangleIso α φ).hom.hom₂ = 𝟙 _ := by
  change _ ≫ _ ≫ _ ≫
    ((-1 : ℤ).negOnePow • 𝟙 (mappingCocone ((NatTrans.mapHomologicalComplex α _).app L))) = _
  simp only [Iso.app_hom, Functor.mapTriangleCompIso_hom_app_hom₂, Functor.mapIso_hom,
    Functor.mapTriangle_map_hom₂, mappingConeFunctorMapTriangleIso_hom_hom₂, Functor.map_id,
    shiftFunctorMapTriangleIso_hom_hom₂]
  change 𝟙 (mappingCocone ((NatTrans.mapHomologicalComplex α _).app L)) ≫ 𝟙 _ ≫
    ((-1 : ℤ).negOnePow • 𝟙 (mappingCocone ((NatTrans.mapHomologicalComplex α _).app L))) ≫
      ((-1 : ℤ).negOnePow • 𝟙 _) = 𝟙 _
  simp

@[simp]
lemma mappingCoconeFunctorMapTriangleIso_hom_hom₃ :
    (mappingCoconeFunctorMapTriangleIso α φ).hom.hom₃ =
      (mappingConeFunctorMapTriangleIso α φ).hom.hom₃⟦(-1 : ℤ)⟧' ≫
        (mappingCone.shiftIso _ (-1)).hom := by
  change _ ≫ _ ≫ _ ≫ (mappingCone.shiftIso _ (-1)).hom = _
  simp only [Iso.app_hom, Functor.mapTriangleCompIso_hom_app_hom₃, Functor.mapIso_hom,
    Functor.mapTriangle_map_hom₃, shiftFunctorMapTriangleIso_hom_hom₃]
  exact (Category.id_comp _).trans (whisker_eq _ (Category.id_comp _))

@[simp]
lemma mappingCoconeFunctorMapTriangleIso_inv_hom₁ :
    (mappingCoconeFunctorMapTriangleIso α φ).inv.hom₁ = 𝟙 _ := by
  change (((𝟙 _ : (_ : CochainComplex C ℤ) ⟶ _) ≫ _) ≫ _) ≫ _ = _
  simp only [Iso.app_inv, Functor.mapTriangleCompIso_inv_app_hom₁, Functor.mapIso_inv,
    Functor.mapTriangle_map_hom₁, mappingConeFunctorMapTriangleIso_inv_hom₁, Functor.map_id,
    shiftFunctorMapTriangleIso_inv_hom₁]
  exact (Category.comp_id _).trans ((Category.comp_id _).trans (Category.comp_id _))

@[simp]
lemma mappingCoconeFunctorMapTriangleIso_inv_hom₂ :
    (mappingCoconeFunctorMapTriangleIso α φ).inv.hom₂ = 𝟙 _ := by
  change ((((-1 : ℤ).negOnePow⁻¹ •
    𝟙 (mappingCocone ((NatTrans.mapHomologicalComplex α _).app L))) ≫ _) ≫ _) ≫ _ = _
  simp only [Iso.app_inv, Functor.mapTriangleCompIso_inv_app_hom₂, Functor.mapIso_inv,
    Functor.mapTriangle_map_hom₂, mappingConeFunctorMapTriangleIso_inv_hom₂, Functor.map_id,
    shiftFunctorMapTriangleIso_inv_hom₂]
  change ((((-1 : ℤ).negOnePow⁻¹ • 𝟙 (mappingCocone ((NatTrans.mapHomologicalComplex α _).app L))) ≫
    ((-1 : ℤ).negOnePow • 𝟙 (mappingCocone ((NatTrans.mapHomologicalComplex α _).app L)))) ≫ 𝟙 _) ≫
      𝟙 _ = 𝟙 _
  simp

@[simp]
lemma mappingCoconeFunctorMapTriangleIso_inv_hom₃ :
    (mappingCoconeFunctorMapTriangleIso α φ).inv.hom₃ =
      (mappingCone.shiftIso _ (-1)).inv ≫
        (mappingConeFunctorMapTriangleIso α φ).inv.hom₃⟦(-1 : ℤ)⟧' := by
  change (((mappingCone.shiftIso _ (-1)).inv ≫ _) ≫ _) ≫ _ = _
  simp only [Iso.app_inv, Functor.mapTriangleCompIso_inv_app_hom₃, Functor.mapIso_inv,
    Functor.mapTriangle_map_hom₃, shiftFunctorMapTriangleIso_inv_hom₃]
  exact (Category.comp_id _).trans (eq_whisker (Category.comp_id _) _)

end CategoryTheory.NatTrans
