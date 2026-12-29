/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Embedding.MapExtend
public import TauCeti.Algebra.Homology.MixedComplex.Extend

/-!
# Additive functors on mixed complexes

An additive functor `F : C ⥤ D` between preadditive categories sends a mixed complex `(M, b, B)`
in `C` to the mixed complex `(F M, F b, F B)` in `D`. If `F` is exact, or more generally preserves
homology, the induced functor preserves quasi-isomorphisms. The main example is extension of scalars
along a homomorphism of commutative rings.

Applying `F` commutes with the extension by zero of a mixed complex graded by `ℕ`
(`CategoryTheory.Functor.mapExtendNatIso`), because `F` preserves zero objects.

## Main definitions

* `CategoryTheory.Functor.mapMixedComplex`: the functor on mixed complexes induced by an additive
  functor.
* `CategoryTheory.Functor.mapExtendNatIso`: it commutes with `TauCeti.MixedComplex.extendNat`.

## Main results

* `CategoryTheory.Functor.quasiIso_mapMixedComplex_map`: a functor which preserves homology sends
  quasi-isomorphisms of mixed complexes to quasi-isomorphisms.
-/

@[expose] public section

open CategoryTheory Limits TauCeti

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (F : C ⥤ D) [F.Additive]

/-- The functor on mixed complexes induced by an additive functor `F`: it sends `(M, b, B)` to
`(F M, F b, F B)`. -/
def mapMixedComplex : MixedComplex C ⥤ MixedComplex D where
  obj M :=
    { complex := (F.mapHomologicalComplex _).obj M.complex
      B i j := F.map (M.B i j)
      shape_B i j h := by rw [M.shape_B i j h, F.map_zero]
      B_B i j l := by rw [← F.map_comp, M.B_B, F.map_zero]
      d_B_add_B_d i := by
        simp only [mapHomologicalComplex_obj_d, ← F.map_comp, ← F.map_add, M.d_B_add_B_d,
          F.map_zero] }
  map f :=
    { hom := (F.mapHomologicalComplex _).map f.hom
      comm_B i j := by
        simp only [mapHomologicalComplex_map_f, ← F.map_comp, f.comm_B] }

@[simp]
lemma mapMixedComplex_obj_complex (M : MixedComplex C) :
    (F.mapMixedComplex.obj M).complex = (F.mapHomologicalComplex _).obj M.complex := rfl

@[simp]
lemma mapMixedComplex_obj_B (M : MixedComplex C) (i j : ℤ) :
    (F.mapMixedComplex.obj M).B i j = F.map (M.B i j) := rfl

@[simp]
lemma mapMixedComplex_map_hom {M N : MixedComplex C} (f : M ⟶ N) :
    (F.mapMixedComplex.map f).hom = (F.mapHomologicalComplex _).map f.hom := rfl

instance : F.mapMixedComplex.Additive where
  map_add {_ _ f g} := by
    ext : 1
    -- by definition, `F.mapMixedComplex.map f` is the image of the chain map underlying `f`, and
    -- morphisms of mixed complexes are added as chain maps (`mapMixedComplex_map_hom`,
    -- `MixedComplex.add_hom`)
    exact (F.mapHomologicalComplex _).map_add

/-- A functor which preserves homology sends quasi-isomorphisms of mixed complexes to
quasi-isomorphisms. -/
lemma quasiIso_mapMixedComplex_map [CategoryWithHomology C] [CategoryWithHomology D]
    [F.PreservesHomology] {M N : MixedComplex C} {f : M ⟶ N} (hf : MixedComplex.quasiIso C f) :
    MixedComplex.quasiIso D (F.mapMixedComplex.map f) := by
  rw [MixedComplex.mem_quasiIso_iff] at hf ⊢
  rw [mapMixedComplex_map_hom]
  exact HomologicalComplex.quasiIso_map_of_preservesHomology f.hom F

section ExtendNat

open ComplexShape (embeddingDownNatDownInt embeddingDownNatDownInt_f)

variable [HasZeroObject C] [HasZeroObject D] {K : ChainComplex C ℕ}
  {BK : ∀ a b : ℕ, K.X a ⟶ K.X b} {L : ChainComplex D ℕ} {BL : ∀ a b : ℕ, L.X a ⟶ L.X b}
  (shape_BK : ∀ a b, a + 1 ≠ b → BK a b = 0) (BK_BK : ∀ a b c, BK a b ≫ BK b c = 0)
  (d_BK_add_BK_d :
    ∀ a, K.d (a + 1) a ≫ BK a (a + 1) + BK (a + 1) (a + 1 + 1) ≫ K.d (a + 1 + 1) (a + 1) = 0)
  (BK_d_zero : BK 0 1 ≫ K.d 1 0 = 0)
  (shape_BL : ∀ a b, a + 1 ≠ b → BL a b = 0) (BL_BL : ∀ a b c, BL a b ≫ BL b c = 0)
  (d_BL_add_BL_d :
    ∀ a, L.d (a + 1) a ≫ BL a (a + 1) + BL (a + 1) (a + 1 + 1) ≫ L.d (a + 1 + 1) (a + 1) = 0)
  (BL_d_zero : BL 0 1 ≫ L.d 1 0 = 0)

omit [F.Additive] in
/-- In natural degrees, the comparison `F (K.extend) ⟶ (F K).extend ⟶ L.extend` commutes with the
extensions of the operators `B`. -/
private lemma mapExtendIso_hom_comp_extendMap_f_comp [F.PreservesZeroMorphisms]
    (φ : (F.mapHomologicalComplex _).obj K ⟶ L)
    (comm : ∀ a b, φ.f a ≫ BL a b = F.map (BK a b) ≫ φ.f b) (a b : ℕ) :
    ((HomologicalComplex.mapExtendIso F K embeddingDownNatDownInt).hom ≫
        HomologicalComplex.extendMap φ embeddingDownNatDownInt).f a ≫
        (L.extendXIso _ (embeddingDownNatDownInt_f a)).hom ≫ BL a b ≫
          (L.extendXIso _ (embeddingDownNatDownInt_f b)).inv =
      F.map ((K.extendXIso _ (embeddingDownNatDownInt_f a)).hom ≫ BK a b ≫
        (K.extendXIso _ (embeddingDownNatDownInt_f b)).inv) ≫
        ((HomologicalComplex.mapExtendIso F K embeddingDownNatDownInt).hom ≫
          HomologicalComplex.extendMap φ embeddingDownNatDownInt).f b := by
  simp only [HomologicalComplex.comp_f,
    HomologicalComplex.mapExtendIso_hom_f F K _ (embeddingDownNatDownInt_f _),
    HomologicalComplex.extendMap_f φ _ (embeddingDownNatDownInt_f _), Category.assoc,
    Iso.inv_hom_id_assoc, F.map_comp, Iso.inv_hom_id_map_assoc, reassoc_of% comm]

/-- **Additive functors commute with the extension by zero of a mixed complex graded by `ℕ`.** An
isomorphism `φ : F K ≅ L` of chain complexes graded by `ℕ` which commutes with the operators `B`
gives an isomorphism from the image under `F` of the extension of `K` to the extension of `L`. -/
@[no_expose]
noncomputable def mapExtendNatIso (φ : (F.mapHomologicalComplex _).obj K ≅ L)
    (comm : ∀ a b, φ.hom.f a ≫ BL a b = F.map (BK a b) ≫ φ.hom.f b) :
    F.mapMixedComplex.obj (.extendNat K BK shape_BK BK_BK d_BK_add_BK_d BK_d_zero) ≅
      .extendNat L BL shape_BL BL_BL d_BL_add_BL_d BL_d_zero :=
  MixedComplex.isoMk
    (HomologicalComplex.mapExtendIso F K embeddingDownNatDownInt ≪≫
      (embeddingDownNatDownInt.extendFunctor D).mapIso φ) fun i j ↦ by
    obtain hj | hj := lt_or_ge j 0
    · exact (L.isZero_extend_embeddingDownNatDownInt_X hj).eq_of_tgt _ _
    obtain hi | hi := lt_or_ge i 0
    · exact (F.map_isZero (K.isZero_extend_embeddingDownNatDownInt_X hi)).eq_of_src _ _
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    rw [mapMixedComplex_obj_B, MixedComplex.extendNat_B_natCast, MixedComplex.extendNat_B_natCast]
    -- the complex underlying `extendNat K` is `K.extend` by definition (`extendNat_complex`)
    exact mapExtendIso_hom_comp_extendMap_f_comp F φ.hom comm a b

/-- The isomorphism of `b`-complexes underlying `mapExtendNatIso`. -/
@[simp]
lemma mapExtendNatIso_hom_hom (φ : (F.mapHomologicalComplex _).obj K ≅ L)
    (comm : ∀ a b, φ.hom.f a ≫ BL a b = F.map (BK a b) ≫ φ.hom.f b) :
    (F.mapExtendNatIso shape_BK BK_BK d_BK_add_BK_d BK_d_zero shape_BL BL_BL d_BL_add_BL_d
      BL_d_zero φ comm).hom.hom =
      (HomologicalComplex.mapExtendIso F K embeddingDownNatDownInt).hom ≫
        HomologicalComplex.extendMap φ.hom embeddingDownNatDownInt :=
  (rfl)

end ExtendNat

end CategoryTheory.Functor
