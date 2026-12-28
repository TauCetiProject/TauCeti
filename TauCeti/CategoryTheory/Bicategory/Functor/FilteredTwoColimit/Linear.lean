/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Additive and linear structures on filtered 2-colimits

For a diagram of preadditive categories and additive functors, the filtered 2-colimit
is preadditive and the stage functors are additive. If the categories and transition
functors are linear over a semiring, the same holds for the colimit and stage functors.

Parallel arrows in a filtered 2-colimit admit representatives at one stage.
Add them there. To see that the answer is independent of the representatives,
first align one pair of equal arrows, then use eventual equality for the other.
This construction does not require the transition functors to be faithful.
-/

public section

universe v' u' v u

namespace TauCeti.CategoryTheory.FilteredTwoColimit

open _root_.CategoryTheory Bicategory Pseudofunctor

noncomputable section

variable {J : Type u} [Category.{v} J] {F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'}}
  [∀ j : J, Preadditive (F.obj (.mk j))]
  [∀ {i j : J} (a : i ⟶ j), (F.map a.toLoc).toFunctor.Additive]
  {X Y Z : FilteredTwoColimit F} {k l : J}

private lemma push_add {a : X.stage ⟶ k} {b : Y.stage ⟶ k}
    (φ ψ : (F.map a.toLoc).toFunctor.obj X.obj ⟶ (F.map b.toLoc).toFunctor.obj Y.obj)
    (c : k ⟶ l) (ac : X.stage ⟶ l) (bc : Y.stage ⟶ l) (ha : a ≫ c = ac) (hb : b ≫ c = bc) :
    pushHom (φ + ψ) c ac bc ha hb =
      pushHom φ c ac bc ha hb + pushHom ψ c ac bc ha hb := by
  simp only [pushHom_eq, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

variable [IsFilteredOrEmpty J]

private lemma add_congr_right (a : X.stage ⟶ k) (b : Y.stage ⟶ k)
    (φ ψ ψ' : (F.map a.toLoc).toFunctor.obj X.obj ⟶ (F.map b.toLoc).toFunctor.obj Y.obj)
    (h : homMk a b ψ = homMk a b ψ') :
    homMk a b (φ + ψ) = homMk a b (φ + ψ') := by
  simp only [homMk_eq_ιCompIso_comp, cancel_epi, cancel_mono] at h ⊢
  obtain ⟨l, c, hc⟩ := ι_map_eq_ι_map_iff.mp h
  exact ι_map_eq_ι_map_iff.mpr ⟨l, c, by rw [Functor.map_add, Functor.map_add, hc]⟩

private lemma sum_exists (f g : X ⟶ Y) :
    ∃ h : X ⟶ Y, ∀ ⦃k : J⦄ (a : X.stage ⟶ k) (b : Y.stage ⟶ k)
      (φ ψ : (F.map a.toLoc).toFunctor.obj X.obj ⟶ (F.map b.toLoc).toFunctor.obj Y.obj),
      homMk a b φ = f → homMk a b ψ = g → homMk a b (φ + ψ) = h := by
  obtain ⟨k, a, b, φ, ψ, rfl, rfl⟩ := exists_homMk₂ f g
  refine ⟨homMk a b (φ + ψ), ?_⟩
  intro l a' b' φ' ψ' hφ hψ
  obtain ⟨m, c, d, ac, bc, ha, hb, ha', hb', e⟩ := homMk_eq_homMk_iff.mp hφ
  rw [← homMk_pushHom (φ' + ψ') c ac bc ha hb, ← homMk_pushHom (φ + ψ) d ac bc ha' hb',
    push_add, push_add, e]
  exact add_congr_right ac bc _ _ _ (by simpa only [homMk_pushHom] using hψ)

private local instance homAdd : Add (X ⟶ Y) where
  add f g := (sum_exists f g).choose

private lemma add_mk (a : X.stage ⟶ k) (b : Y.stage ⟶ k)
    (φ ψ : (F.map a.toLoc).toFunctor.obj X.obj ⟶ (F.map b.toLoc).toFunctor.obj Y.obj) :
    homMk a b φ + homMk a b ψ = homMk a b (φ + ψ) :=
  ((sum_exists _ _).choose_spec a b φ ψ rfl rfl).symm

private lemma zero_exists (X Y : FilteredTwoColimit F) :
    ∃ z : X ⟶ Y, ∀ ⦃k : J⦄ (a : X.stage ⟶ k) (b : Y.stage ⟶ k), homMk a b 0 = z := by
  let a := IsFiltered.leftToMax X.stage Y.stage
  let b := IsFiltered.rightToMax X.stage Y.stage
  refine ⟨homMk a b 0, ?_⟩
  intro l c d
  obtain ⟨m, u, v, h, h'⟩ := IsFiltered.bowtie c a d b
  exact homMk_eq_homMk_iff.mpr ⟨m, u, v, _, _, h, h', rfl, rfl, by simp [pushHom_eq]⟩

private local instance homZero : Zero (X ⟶ Y) := ⟨(zero_exists X Y).choose⟩

private lemma zero_mk (a : X.stage ⟶ k) (b : Y.stage ⟶ k) : homMk a b 0 = 0 :=
  (zero_exists X Y).choose_spec a b

private local instance homNeg : Neg (X ⟶ Y) where
  neg := liftHom (fun _ a b φ ↦ homMk a b (-φ)) (by
    intro k l a b φ c ac bc ha hb
    rw [← homMk_pushHom (-φ) c ac bc ha hb]
    simp [pushHom_eq])

private lemma neg_mk (a : X.stage ⟶ k) (b : Y.stage ⟶ k)
    (φ : (F.map a.toLoc).toFunctor.obj X.obj ⟶ (F.map b.toLoc).toFunctor.obj Y.obj) :
    -homMk a b φ = homMk a b (-φ) :=
  liftHom_homMk _ _ _ _ _

/-- The additive group of morphisms obtained by transport to common stages. -/
@[instance_reducible]
def homGroup (X Y : FilteredTwoColimit F) : AddCommGroup (X ⟶ Y) where
  add_assoc f g h := by
    obtain ⟨k, a, b, φ, ψ, rfl, rfl⟩ := exists_homMk₂ f g
    obtain ⟨l, a', b', χ, rfl⟩ := exists_homMk h
    obtain ⟨m, c, d, ha, hb⟩ := IsFiltered.bowtie a a' b b'
    rw [← homMk_pushHom φ c _ _ rfl rfl, ← homMk_pushHom ψ c _ _ rfl rfl,
      ← homMk_pushHom χ d _ _ ha.symm hb.symm]
    simp only [add_mk, add_assoc]
  add_comm f g := by
    obtain ⟨k, a, b, φ, ψ, rfl, rfl⟩ := exists_homMk₂ f g
    rw [add_mk, add_mk, add_comm φ ψ]
  zero_add f := by
    obtain ⟨k, a, b, φ, rfl⟩ := exists_homMk f
    rw [← zero_mk a b, add_mk, zero_add]
  add_zero f := by
    obtain ⟨k, a, b, φ, rfl⟩ := exists_homMk f
    rw [← zero_mk a b, add_mk, add_zero]
  neg_add_cancel f := by
    obtain ⟨k, a, b, φ, rfl⟩ := exists_homMk f
    rw [neg_mk, add_mk, neg_add_cancel, zero_mk]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Addition in the filtered 2-colimit is computed at a common stage. -/
instance preadditive : Preadditive (FilteredTwoColimit F) where
  homGroup := homGroup
  add_comp X Y Z f g h := by
    obtain ⟨k, a, b, φ, ψ, rfl, rfl⟩ := exists_homMk₂ f g
    obtain ⟨l, b', c, χ, rfl⟩ := exists_homMk h
    obtain ⟨m, d, e, hb⟩ := IsFiltered.span b b'
    rw [← homMk_pushHom φ d _ _ rfl rfl, ← homMk_pushHom ψ d _ _ rfl rfl,
      ← homMk_pushHom χ e _ _ hb.symm rfl]
    rw [add_mk, homMk_comp_homMk, homMk_comp_homMk, homMk_comp_homMk, add_mk,
      Preadditive.add_comp]
  comp_add X Y Z f g h := by
    obtain ⟨k, a, b, φ, rfl⟩ := exists_homMk f
    obtain ⟨l, b', c, ψ, χ, rfl, rfl⟩ := exists_homMk₂ g h
    obtain ⟨m, d, e, hb⟩ := IsFiltered.span b b'
    rw [← homMk_pushHom φ d _ _ rfl rfl, ← homMk_pushHom ψ e _ _ hb.symm rfl,
      ← homMk_pushHom χ e _ _ hb.symm rfl]
    rw [add_mk, homMk_comp_homMk, homMk_comp_homMk, homMk_comp_homMk, add_mk,
      Preadditive.comp_add]

attribute [-instance] homAdd homZero homNeg

variable (a : X.stage ⟶ k) (b : Y.stage ⟶ k)
  (φ ψ : (F.map a.toLoc).toFunctor.obj X.obj ⟶ (F.map b.toLoc).toFunctor.obj Y.obj)

/-- The map from a fixed stage preserves addition. -/
@[simp]
lemma homMk_add : homMk a b (φ + ψ) = homMk a b φ + homMk a b ψ :=
  (add_mk a b φ ψ).symm

/-- The zero arrow at a stage represents zero. -/
@[simp]
lemma homMk_zero : homMk a b 0 = 0 := zero_mk a b

/-- The map from a fixed stage preserves negation. -/
@[simp]
lemma homMk_neg : homMk a b (-φ) = -homMk a b φ := (neg_mk a b φ).symm

/-- Each stage functor is additive. -/
instance additive_ι (j : J) : (ι F j).Additive where
  map_add {U V f g} := by
    rw [ι_map_eq_homMk (f + g) (𝟙 j), Functor.map_add, homMk_add]
    rfl

variable (R : Type*) [Semiring R] [∀ j : J, Linear R (F.obj (.mk j))]
  [∀ {i j : J} (c : i ⟶ j), (F.map c.toLoc).toFunctor.Linear R]

private local instance homSMul : SMul R (X ⟶ Y) where
  smul r := liftHom (fun _ i j f ↦ homMk i j (r • f)) (by
    intro k l i j f c ic jc hi hj
    rw [← homMk_pushHom (r • f) c ic jc hi hj]
    simp only [pushHom_eq, Functor.map_smul, Linear.smul_comp, Linear.comp_smul])

omit [∀ {i j : J} (a : i ⟶ j), (F.map a.toLoc).toFunctor.Additive] in
private lemma smul_mk (r : R) : r • homMk a b φ = homMk a b (r • φ) :=
  liftHom_homMk _ _ _ _ _

/-- Scalar multiplication on each group of morphisms is computed at a stage. -/
@[instance_reducible]
def homModule (X Y : FilteredTwoColimit F) : Module R (X ⟶ Y) where
  one_smul f := by
    obtain ⟨k, i, j, f, rfl⟩ := exists_homMk f
    rw [smul_mk, one_smul]
  mul_smul r s f := by
    obtain ⟨k, i, j, f, rfl⟩ := exists_homMk f
    rw [smul_mk, smul_mk, smul_mk, mul_smul]
  smul_zero r := by
    obtain ⟨k, i, j, _, _⟩ := exists_homMk (0 : X ⟶ Y)
    rw [← homMk_zero i j, smul_mk, smul_zero]
  smul_add r f g := by
    obtain ⟨k, i, j, f, g, rfl, rfl⟩ := exists_homMk₂ f g
    rw [← homMk_add, smul_mk, smul_add, homMk_add, smul_mk, smul_mk]
  add_smul r s f := by
    obtain ⟨k, i, j, f, rfl⟩ := exists_homMk f
    rw [smul_mk, add_smul, homMk_add, smul_mk, smul_mk]
  zero_smul f := by
    obtain ⟨k, i, j, f, rfl⟩ := exists_homMk f
    rw [smul_mk, zero_smul, homMk_zero]

/-- Linear transition functors make the filtered 2-colimit linear. -/
instance linear : Linear R (FilteredTwoColimit F) where
  homModule := homModule R
  smul_comp X Y Z r f g := by
    obtain ⟨k, i, j, l, f, g, rfl, rfl⟩ := exists_homMk_comp f g
    rw [smul_mk, homMk_comp_homMk, homMk_comp_homMk, smul_mk, Linear.smul_comp]
  comp_smul X Y Z f r g := by
    obtain ⟨k, i, j, l, f, g, rfl, rfl⟩ := exists_homMk_comp f g
    rw [smul_mk, homMk_comp_homMk, homMk_comp_homMk, smul_mk, Linear.comp_smul]

attribute [-instance] homSMul

/-- The map from a fixed stage preserves scalar multiplication. -/
@[simp]
lemma homMk_smul (r : R) : homMk a b (r • φ) = r • homMk a b φ :=
  (smul_mk a b φ R r).symm

/-- Each stage functor is linear. -/
instance linear_ι (j : J) : (ι F j).Linear R where
  map_smul {U V} f r := by
    rw [ι_map_eq_homMk (r • f) (𝟙 j), Functor.map_smul, homMk_smul]
    rfl

end

end TauCeti.CategoryTheory.FilteredTwoColimit
