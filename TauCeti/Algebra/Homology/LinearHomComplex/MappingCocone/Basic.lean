/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LinearHomComplex.Basic
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.Basic

/-!
# The linear Hom complex into a mapping cocone

For a cochain map `f : X ⟶ Y`, the linear Hom complex from `Z` into `mappingCocone f` is naturally
isomorphic to the mapping cocone of postcomposition by `f`. A degree-`n` cochain corresponds to its
composites with `mappingCocone.fst f` and `mappingCocone.snd f`; no sign is needed for Mathlib's
differentials. Thus the first coordinate of a cochain map `Z ⟶ mappingCocone f` is a cochain map
`Z ⟶ X`, and minus its second coordinate is a null-homotopy of the composite `Z ⟶ X ⟶ Y`.

This is the counterpart for mapping cocones of `TauCeti.linearHomComplexMappingConeIso`. The Hom
complex out of a mapping cocone is treated in
`TauCeti.Algebra.Homology.LinearHomComplex.MappingCocone.Precomp`.

## References

* Joël Riou's `mappingCocone.liftCochain` and `mappingCocone.δ_liftCochain` in
  `Mathlib/Algebra/Homology/HomotopyCategory/MappingCocone.lean`.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex CochainComplex CochainComplex.HomComplex

namespace TauCeti

universe w v u

variable (R : Type w) [Ring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  {X Y : CochainComplex C ℤ} (f : X ⟶ Y) [HasHomotopyCofiber f] (Z : CochainComplex C ℤ)

-- Keeping the predecessor explicit lets the differential proof use matching graded types.
private def homCoconeEquiv (n m : ℤ) (hm : n + -1 = m) :
    (mappingCocone (linearHomComplexPostcomp R Z f)).X n ≃ₗ[R] Cochain Z (mappingCocone f) n where
  toFun z := mappingCocone.liftCochain f
    (((mappingCocone.fst (linearHomComplexPostcomp R Z f)).f n).hom z)
    (((mappingCocone.snd (linearHomComplexPostcomp R Z f)).v n m hm).hom z) (by omega)
  invFun z :=
    ((mappingCocone.inl (linearHomComplexPostcomp R Z f)).v n n (add_zero n)).hom
        (z.comp (Cochain.ofHom (mappingCocone.fst f)) (add_zero n)) +
      ((mappingCocone.inr (linearHomComplexPostcomp R Z f)).val.v m n (by omega)).hom
        (z.comp (mappingCocone.snd f) hm)
  left_inv z := by
    simp only [mappingCocone.liftCochain_comp_fst, mappingCocone.liftCochain_comp_snd]
    simpa using congrArg (fun g ↦ g.hom z)
      (mappingCocone.id_X (linearHomComplexPostcomp R Z f) n m hm)
  right_inv z := by
    apply (mappingCocone.ext_cochain_to_iff f n m hm).2
    constructor <;>
      simp only [map_add, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
        mappingCocone.inl_v_fst_f, mappingCocone.inr_v_fst_f, mappingCocone.inl_v_snd_v,
        mappingCocone.inr_v_snd_v, ModuleCat.hom_id, ModuleCat.hom_zero,
        LinearMap.id_apply, LinearMap.zero_apply, add_zero, zero_add,
        mappingCocone.liftCochain_comp_fst, mappingCocone.liftCochain_comp_snd]
  map_add' z z' := by
    apply (mappingCocone.ext_cochain_to_iff f n m hm).2
    constructor <;> simp only [mappingCocone.liftCochain_comp_fst,
      mappingCocone.liftCochain_comp_snd, Cochain.add_comp, map_add]
  map_smul' r z := by
    apply (mappingCocone.ext_cochain_to_iff f n m hm).2
    constructor <;> simp only [mappingCocone.liftCochain_comp_fst,
      mappingCocone.liftCochain_comp_snd, Cochain.smul_comp, map_smul, RingHom.id_apply]

/-- The Hom complex into a mapping cocone is the mapping cocone of postcomposition. The direction
of this isomorphism assembles a pair of cochains using `mappingCocone.liftCochain`. -/
def linearHomComplexMappingCoconeIso :
    mappingCocone (linearHomComplexPostcomp R Z f) ≅ linearHomComplex R Z (mappingCocone f) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (homCoconeEquiv R f Z n (n + -1) rfl).toModuleIso) (by
      intro n m hnm
      obtain rfl : m = n + 1 := hnm.symm
      have he : homCoconeEquiv R f Z (n + 1) (n + 1 + -1) rfl =
          homCoconeEquiv R f Z (n + 1) n (by omega) := by
        congr 1; omega
      rw [he]
      ext z
      dsimp only [LinearEquiv.toModuleIso, homCoconeEquiv]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ConcreteCategory.hom_ofHom,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [linearHomComplex_d_hom_apply, mappingCocone.δ_liftCochain _ _ _ _ (n + 1) rfl]
      have hfst := congrArg (fun g ↦ g.hom z)
        ((mappingCocone.fst (linearHomComplexPostcomp R Z f)).comm n (n + 1))
      have hsnd := congrArg (fun g ↦ g.hom z)
        (mappingCocone.d_snd_v (linearHomComplexPostcomp R Z f) n)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_neg, LinearMap.neg_apply,
        ModuleCat.hom_sub, LinearMap.sub_apply] at hfst hsnd
      rw [← hfst, hsnd, linearHomComplex_d_hom_apply R Z X, linearHomComplex_d_hom_apply R Z Y,
        linearHomComplexPostcomp_f_apply]
      apply (mappingCocone.ext_cochain_to_iff f (n + 1) n (by omega)).2
      constructor <;> simp [sub_eq_add_neg, Cochain.add_comp, Cochain.neg_comp, add_comm])

/-- The comparison assembles the two components with the mapping cocone projections. -/
@[simp]
lemma linearHomComplexMappingCoconeIso_hom_f_apply (n : ℤ)
    (z : (mappingCocone (linearHomComplexPostcomp R Z f)).X n) :
    (dsimp% only [linearHomComplex_X]
      ((linearHomComplexMappingCoconeIso R f Z).hom.f n).hom z) =
      mappingCocone.liftCochain f
        (((mappingCocone.fst (linearHomComplexPostcomp R Z f)).f n).hom z)
        (((mappingCocone.snd (linearHomComplexPostcomp R Z f)).v n (n + -1) rfl).hom z)
        (by omega) :=
  (rfl)

/-- The inverse comparison extracts the two components with the mapping cocone projections. -/
@[simp]
lemma linearHomComplexMappingCoconeIso_inv_f_apply (n : ℤ) (z : Cochain Z (mappingCocone f) n) :
    (dsimp% only [linearHomComplex_X]
      ((linearHomComplexMappingCoconeIso R f Z).inv.f n).hom z) =
      ((mappingCocone.inl (linearHomComplexPostcomp R Z f)).v n n (add_zero n)).hom
          (z.comp (Cochain.ofHom (mappingCocone.fst f)) (add_zero n)) +
        ((mappingCocone.inr (linearHomComplexPostcomp R Z f)).val.v (n + -1) n (by omega)).hom
          (z.comp (mappingCocone.snd f) rfl) :=
  (rfl)

/-- The first coordinate of the comparison is postcomposition with the projection to `X`. -/
@[reassoc (attr := simp)]
lemma linearHomComplexMappingCoconeIso_hom_fst :
    (linearHomComplexMappingCoconeIso R f Z).hom ≫
        linearHomComplexPostcomp R Z (mappingCocone.fst f) =
      mappingCocone.fst (linearHomComplexPostcomp R Z f) := by
  ext n z
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply,
    linearHomComplexMappingCoconeIso_hom_f_apply, linearHomComplexPostcomp_f_apply,
    mappingCocone.liftCochain_comp_fst]

/-- The second coordinate of the comparison is postcomposition with the degree `-1` projection
to `Y`. -/
lemma linearHomComplexMappingCoconeIso_hom_f_comp_snd (n m : ℤ) (hm : n + -1 = m)
    (z : (mappingCocone (linearHomComplexPostcomp R Z f)).X n) :
    Cochain.comp (dsimp% only [linearHomComplex_X]
        ((linearHomComplexMappingCoconeIso R f Z).hom.f n).hom z) (mappingCocone.snd f) hm =
      ((mappingCocone.snd (linearHomComplexPostcomp R Z f)).v n m hm).hom z := by
  subst hm
  rw [linearHomComplexMappingCoconeIso_hom_f_apply, mappingCocone.liftCochain_comp_snd]

/-- For a cochain map into the mapping cocone, the second coordinate is the negative of the standard
null-homotopy of its composite with `mappingCocone.fst f ≫ f`. -/
lemma linearHomComplexMappingCoconeIso_inv_f_snd_ofHom (g : Z ⟶ mappingCocone f) :
    dsimp% only [linearHomComplex_X]
      (((mappingCocone.snd (linearHomComplexPostcomp R Z f)).v 0 (-1) (by omega)).hom
        (((linearHomComplexMappingCoconeIso R f Z).inv.f 0).hom (Cochain.ofHom g)) =
      -Cochain.ofHomotopy ((mappingCocone.fstCompHomotopy f).compLeft g)) := by
  have h := linearHomComplexMappingCoconeIso_hom_f_comp_snd R f Z 0 (-1) (by omega)
    (((linearHomComplexMappingCoconeIso R f Z).inv.f 0).hom (Cochain.ofHom g))
  rw [← h, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, Iso.inv_hom_id]
  have hg : Cochain.ofHomotopy ((mappingCocone.fstCompHomotopy f).compLeft g) =
      (Cochain.ofHom g).comp (Cochain.ofHomotopy (mappingCocone.fstCompHomotopy f))
        (zero_add (-1)) := by
    ext p q hpq
    simp [Cochain.ofHomotopy]
  rw [hg, mappingCocone.ofHomotopy_fstCompHomotopy, Cochain.comp_neg, neg_neg]
  -- Only the identity of the degree-zero term of the Hom complex is left to apply to `g`.
  rfl

/-- On the source summand, the comparison is postcomposition with the degree-zero inclusion. -/
lemma linearHomComplexMappingCoconeIso_hom_f_inl (n : ℤ) (a : Cochain Z X n) :
    (dsimp% only [linearHomComplex_X]
      ((linearHomComplexMappingCoconeIso R f Z).hom.f n).hom
        (((mappingCocone.inl (linearHomComplexPostcomp R Z f)).v n n (add_zero n)).hom a)) =
      a.comp (mappingCocone.inl f) (add_zero n) := by
  rw [linearHomComplexMappingCoconeIso_hom_f_apply]
  have hfst := congrArg (fun k ↦ k.hom a)
    (mappingCocone.inl_v_fst_f (linearHomComplexPostcomp R Z f) n)
  have hsnd := congrArg (fun k ↦ k.hom a)
    (mappingCocone.inl_v_snd_v (linearHomComplexPostcomp R Z f) n (n + -1) rfl)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, ModuleCat.hom_zero,
    LinearMap.id_apply, LinearMap.zero_apply] at hfst hsnd
  rw [hfst, hsnd]
  apply (mappingCocone.ext_cochain_to_iff f n (n + -1) rfl).2
  constructor <;> simp

/-- On the shifted target summand, the comparison is postcomposition with the degree-one
inclusion. -/
lemma linearHomComplexMappingCoconeIso_hom_f_inr (n m : ℤ) (hm : m + 1 = n) (b : Cochain Z Y m) :
    (dsimp% only [linearHomComplex_X]
      ((linearHomComplexMappingCoconeIso R f Z).hom.f n).hom
        (((mappingCocone.inr (linearHomComplexPostcomp R Z f)).val.v m n hm).hom b)) =
      b.comp (mappingCocone.inr f).val hm := by
  obtain rfl : m = n + -1 := by omega
  rw [linearHomComplexMappingCoconeIso_hom_f_apply]
  have hfst := congrArg (fun k ↦ k.hom b)
    (mappingCocone.inr_v_fst_f (linearHomComplexPostcomp R Z f) (n + -1) n hm)
  have hsnd := congrArg (fun k ↦ k.hom b)
    (mappingCocone.inr_v_snd_v (linearHomComplexPostcomp R Z f) (n + -1) n hm)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, ModuleCat.hom_zero,
    LinearMap.id_apply, LinearMap.zero_apply] at hfst hsnd
  rw [hfst, hsnd]
  apply (mappingCocone.ext_cochain_to_iff f n (n + -1) rfl).2
  constructor <;> simp

-- Both naturality squares follow from compatibility with the two projections. The maps of mapping
-- cocones induced by commutative squares are shifts of maps of mapping cones, typed between shifted
-- cones, which are the mapping cocones only up to unfolding; `φ` is typed between mapping cocones.
private lemma linearHomComplexMappingCoconeIso_hom_naturality
    {X' Y' Z' : CochainComplex C ℤ} (f' : X' ⟶ Y') [HasHomotopyCofiber f']
    (a : linearHomComplex R Z X ⟶ linearHomComplex R Z' X')
    (b : linearHomComplex R Z Y ⟶ linearHomComplex R Z' Y')
    (φ : mappingCocone (linearHomComplexPostcomp R Z f) ⟶
      mappingCocone (linearHomComplexPostcomp R Z' f'))
    (hφ₁ : φ ≫ mappingCocone.fst _ = mappingCocone.fst _ ≫ a)
    (hφ₂ : ∀ n, φ.f n ≫ (mappingCocone.snd _).v n (n + -1) rfl =
      (mappingCocone.snd _).v n (n + -1) rfl ≫ b.f (n + -1))
    (ψ : linearHomComplex R Z (mappingCocone f) ⟶ linearHomComplex R Z' (mappingCocone f'))
    (hfst : ψ ≫ linearHomComplexPostcomp R Z' (mappingCocone.fst f') =
      linearHomComplexPostcomp R Z (mappingCocone.fst f) ≫ a)
    (hsnd : dsimp% only [linearHomComplex_X] (∀ (n : ℤ) (z : Cochain Z (mappingCocone f) n),
      Cochain.comp ((ψ.f n).hom z) (mappingCocone.snd f') rfl =
        (b.f (n + -1)).hom (z.comp (mappingCocone.snd f) rfl))) :
    φ ≫ (linearHomComplexMappingCoconeIso R f' Z').hom =
      (linearHomComplexMappingCoconeIso R f Z).hom ≫ ψ := by
  ext n z
  apply (mappingCocone.ext_cochain_to_iff f' n (n + -1) rfl).2
  constructor
  · have h : (φ ≫ (linearHomComplexMappingCoconeIso R f' Z').hom) ≫
          linearHomComplexPostcomp R Z' (mappingCocone.fst f') =
        ((linearHomComplexMappingCoconeIso R f Z).hom ≫ ψ) ≫
          linearHomComplexPostcomp R Z' (mappingCocone.fst f') := by
      rw [Category.assoc, Category.assoc, linearHomComplexMappingCoconeIso_hom_fst, hfst, hφ₁,
        linearHomComplexMappingCoconeIso_hom_fst_assoc]
    have hn := congrArg (fun g ↦ g.hom z) (HomologicalComplex.congr_hom h n)
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at hn ⊢
    rwa [linearHomComplexPostcomp_f_apply, linearHomComplexPostcomp_f_apply] at hn
  · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.comp_apply,
      ModuleCat.comp_apply, linearHomComplexMappingCoconeIso_hom_f_comp_snd, hsnd,
      linearHomComplexMappingCoconeIso_hom_f_comp_snd]
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using congrArg (fun g ↦ g.hom z) (hφ₂ n)

/-- Naturality of the comparison in the contravariant argument of the Hom complex. -/
@[reassoc]
lemma linearHomComplexMappingCoconeIso_hom_naturality_source
    {Z' : CochainComplex C ℤ} (a : Z' ⟶ Z) :
    (mappingCone.map (linearHomComplexPostcomp R Z f) (linearHomComplexPostcomp R Z' f)
        (linearHomComplexPrecomp R a X) (linearHomComplexPrecomp R a Y)
        (linearHomComplexPrecomp_postcomp_comm R a f).symm)⟦(-1 : ℤ)⟧' ≫
      (linearHomComplexMappingCoconeIso R f Z').hom =
    (linearHomComplexMappingCoconeIso R f Z).hom ≫
      linearHomComplexPrecomp R a (mappingCocone f) := by
  refine linearHomComplexMappingCoconeIso_hom_naturality R f Z f _ _ _
    (mappingCocone.shiftFunctor_map_mappingCone_map_comp_fst _ _ _ _ _)
    (mappingCocone.shiftFunctor_map_mappingCone_map_f_snd_v _ _ _ _ _) _ ?_ ?_
  · exact linearHomComplexPrecomp_postcomp_comm R a _
  · intro n z
    simp only [linearHomComplexPrecomp_f_apply, Cochain.comp_assoc_of_first_is_zero_cochain]

/-- Naturality in a commutative square of maps of complexes. -/
@[reassoc]
lemma linearHomComplexMappingCoconeIso_hom_naturality_target
    (f : X ⟶ Y) (Z : CochainComplex C ℤ) [HasBinaryBiproducts C]
    {X' Y' : CochainComplex C ℤ} (g : X' ⟶ Y') (a : X ⟶ X') (b : Y ⟶ Y')
    (h : f ≫ b = a ≫ g) :
    (mappingCone.map (linearHomComplexPostcomp R Z f) (linearHomComplexPostcomp R Z g)
        (linearHomComplexPostcomp R Z a) (linearHomComplexPostcomp R Z b)
        (by rw [← linearHomComplexPostcomp_comp, ← linearHomComplexPostcomp_comp, h]))⟦(-1 : ℤ)⟧' ≫
      (linearHomComplexMappingCoconeIso R g Z).hom =
    (linearHomComplexMappingCoconeIso R f Z).hom ≫
      linearHomComplexPostcomp R Z ((mappingCone.map f g a b h)⟦(-1 : ℤ)⟧' :
        mappingCocone f ⟶ mappingCocone g) := by
  have comm : linearHomComplexPostcomp R Z f ≫ linearHomComplexPostcomp R Z b =
      linearHomComplexPostcomp R Z a ≫ linearHomComplexPostcomp R Z g := by
    rw [← linearHomComplexPostcomp_comp, ← linearHomComplexPostcomp_comp, h]
  have key (ψ : mappingCocone f ⟶ mappingCocone g)
      (h₁ : ψ ≫ mappingCocone.fst g = mappingCocone.fst f ≫ a)
      (h₂ : (Cochain.ofHom ψ).comp (mappingCocone.snd g) (zero_add (-1)) =
        (mappingCocone.snd f).comp (Cochain.ofHom b) (add_zero (-1))) :=
    linearHomComplexMappingCoconeIso_hom_naturality R f Z g _ _ _
      (mappingCocone.shiftFunctor_map_mappingCone_map_comp_fst _ _ _ _ comm)
      (mappingCocone.shiftFunctor_map_mappingCone_map_f_snd_v _ _ _ _ comm)
      (linearHomComplexPostcomp R Z ψ)
      (by rw [← linearHomComplexPostcomp_comp, ← linearHomComplexPostcomp_comp, h₁])
      (fun n z ↦ by
        simp only [linearHomComplexPostcomp_f_apply]
        rw [Cochain.comp_assoc_of_second_is_zero_cochain, h₂,
          Cochain.comp_assoc_of_third_is_zero_cochain])
  exact key _ (mappingCocone.shiftFunctor_map_mappingCone_map_comp_fst f g a b h)
    (mappingCocone.ofHom_shiftFunctor_map_mappingCone_map_comp_snd f g a b h)

end TauCeti
