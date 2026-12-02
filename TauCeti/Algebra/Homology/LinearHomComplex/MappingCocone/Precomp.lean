/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.LinearHomComplex.Basic
public import TauCeti.Algebra.Homology.HomotopyCategory.MappingCocone.Basic

/-!
# The linear Hom complex out of a mapping cocone

For a cochain map `f : X ⟶ Y`, restriction along the two inclusions identifies
`linearHomComplex R (mappingCocone f) Z` with the mapping cone of precomposition by `f`. In degree
`n` the coordinates are restriction along `mappingCocone.inl f` to a degree-`n` cochain on `X`, and
`(-1) ^ n` times restriction along the degree-one inclusion `mappingCocone.inr f` to a
degree-`(n + 1)` cochain on `Y`. The sign makes this an isomorphism for Mathlib's differentials.

This is the counterpart for mapping cocones of `TauCeti.linearHomComplexMappingConePrecompIso`. The
Hom complex into a mapping cocone is treated in
`TauCeti.Algebra.Homology.LinearHomComplex.MappingCocone.Basic`.

## References

* Joël Riou's `mappingCocone.descCochain` and `mappingCocone.δ_descCochain` in
  `Mathlib/Algebra/Homology/HomotopyCategory/MappingCocone.lean`.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex CochainComplex CochainComplex.HomComplex

namespace TauCeti

universe w v u

variable (R : Type w) [Ring R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  {X Y : CochainComplex C ℤ} (f : X ⟶ Y) [HasHomotopyCofiber f] (Z : CochainComplex C ℤ)

private def coconePrecompEquiv (n : ℤ) :
    Cochain (mappingCocone f) Z n ≃ₗ[R] (mappingCone (linearHomComplexPrecomp R f Z)).X n where
  toFun z :=
    ((mappingCone.inl (linearHomComplexPrecomp R f Z)).v (n + 1) n (by omega)).hom
        (n.negOnePow • (mappingCocone.inr f).val.comp z (add_comm 1 n)) +
      ((mappingCone.inr (linearHomComplexPrecomp R f Z)).f n).hom
        ((mappingCocone.inl f).comp z (zero_add n))
  invFun z := mappingCocone.descCochain f
    (((mappingCone.snd (linearHomComplexPrecomp R f Z)).v n n (add_zero n)).hom z)
    (n.negOnePow •
      ((mappingCone.fst (linearHomComplexPrecomp R f Z)).val.v n (n + 1) rfl).hom z) rfl
  left_inv z := by
    apply (mappingCocone.ext_cochain_from_iff f n (n + 1) (add_comm 1 n)).2
    constructor
    · simp only [mappingCocone.inl_comp_descCochain, map_add, linearHomComplex_X]
      rw [← ModuleCat.comp_apply, mappingCone.inl_v_snd_v, ← ModuleCat.comp_apply,
        mappingCone.inr_f_snd_v]
      simp
    · simp only [mappingCocone.inr_comp_descCochain, map_add, smul_add, linearHomComplex_X]
      rw [← ModuleCat.comp_apply, mappingCone.inl_v_fst_v, ← ModuleCat.comp_apply,
        mappingCone.inr_f_fst_v]
      simp [smul_smul]
  right_inv z := by
    have h := congrArg (fun g ↦ ModuleCat.Hom.hom g z)
      (mappingCone.id_X (linearHomComplexPrecomp R f Z) n (n + 1) rfl)
    simpa [ModuleCat.comp_apply, smul_smul] using h
  map_add' z z' := by
    simp only [Cochain.comp_add, smul_add, map_add]
    abel
  map_smul' r z := by
    simp [Cochain.comp_smul, smul_add, smul_comm r]

-- The scalar actions here are those of the module category on its carriers, which agree with
-- those of `Cochain` only by unfolding instances, so `Cochain.comp_units_smul` does not apply by
-- rewriting.
omit [HasHomotopyCofiber f] in
private lemma ofHom_comp_negOnePow_smul (n m : ℤ) (β : (linearHomComplex R Y Z).X m) :
    n.negOnePow • (Cochain.ofHom f).comp (n.negOnePow • β) (zero_add m) =
      (Cochain.ofHom f).comp β (zero_add m) :=
  (congrArg (n.negOnePow • ·)
    (Cochain.comp_units_smul (Cochain.ofHom f) n.negOnePow (β : Cochain Y Z m) (zero_add m))).trans
    (by simp [smul_smul])

private lemma coconePrecompEquiv_symm_d (n : ℤ)
    (z : (mappingCone (linearHomComplexPrecomp R f Z)).X n) :
    (coconePrecompEquiv R f Z (n + 1)).symm
        (((mappingCone (linearHomComplexPrecomp R f Z)).d n (n + 1)) z) =
      δ n (n + 1) ((coconePrecompEquiv R f Z n).symm z) := by
  have hfst := congrArg (fun g ↦ ModuleCat.Hom.hom g z)
    (mappingCone.d_fst_v (linearHomComplexPrecomp R f Z) n (n + 1) (n + 1 + 1) rfl rfl)
  have hsnd := congrArg (fun g ↦ ModuleCat.Hom.hom g z)
    (mappingCone.d_snd_v (linearHomComplexPrecomp R f Z) n (n + 1) rfl)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_neg, LinearMap.neg_apply,
    ModuleCat.hom_add, LinearMap.add_apply, linearHomComplex_X,
    linearHomComplexPrecomp_f_apply, linearHomComplex_d_hom_apply] at hfst hsnd
  simp only [coconePrecompEquiv, LinearEquiv.coe_symm_mk]
  rw [hfst, hsnd, mappingCocone.δ_descCochain _ _ _ _ (n + 1 + 1) rfl]
  apply (mappingCocone.ext_cochain_from_iff f (n + 1) (n + 1 + 1) (by omega)).2
  constructor
  · simp only [mappingCocone.inl_comp_descCochain, Cochain.comp_add,
      mappingCocone.inl_comp_fst_assoc, mappingCocone.inl_comp_snd_assoc, add_zero]
    rw [ofHom_comp_negOnePow_smul]
    exact add_comm (G := Cochain X Z (n + 1)) _ _
  · simp only [mappingCocone.inr_comp_descCochain, Cochain.comp_add,
      mappingCocone.inr_comp_fst_assoc, mappingCocone.inr_comp_snd_assoc, zero_add,
      Int.negOnePow_succ, Units.neg_smul, smul_neg, neg_neg]
    exact (δ_units_smul (n := n + 1) (m := n + 1 + 1) n.negOnePow _).symm

/-- Restriction to `X` and signed restriction to the shifted `Y` summand identify the linear Hom
complex out of `mappingCocone f` with the mapping cone of precomposition by `f`. -/
def linearHomComplexMappingCoconePrecompIso :
    linearHomComplex R (mappingCocone f) Z ≅ mappingCone (linearHomComplexPrecomp R f Z) :=
  HomologicalComplex.Hom.isoOfComponents (fun n ↦ (coconePrecompEquiv R f Z n).toModuleIso) (by
    intro n m hnm
    obtain rfl : m = n + 1 := hnm.symm
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply (coconePrecompEquiv R f Z (n + 1)).symm.injective
    simpa using coconePrecompEquiv_symm_d R f Z n (coconePrecompEquiv R f Z n z))

private lemma linearHomComplexMappingCoconePrecompIso_hom_f_apply (n : ℤ)
    (z : Cochain (mappingCocone f) Z n) :
    dsimp% only [linearHomComplex_X]
      (((linearHomComplexMappingCoconePrecompIso R f Z).hom.f n).hom z =
        coconePrecompEquiv R f Z n z) :=
  (rfl)

/-- Reconstruct a cochain from its two coordinates in the mapping cone. -/
@[simp]
lemma linearHomComplexMappingCoconePrecompIso_inv_f_apply (n : ℤ)
    (z : (mappingCone (linearHomComplexPrecomp R f Z)).X n) :
    dsimp% only [linearHomComplex_X]
      (((linearHomComplexMappingCoconePrecompIso R f Z).inv.f n).hom z =
      mappingCocone.descCochain f
        (((mappingCone.snd (linearHomComplexPrecomp R f Z)).v n n (add_zero n)).hom z)
        (n.negOnePow •
          ((mappingCone.fst (linearHomComplexPrecomp R f Z)).val.v n (n + 1) rfl).hom z) rfl) :=
  (rfl)

/-- The second coordinate is restriction along the degree-zero inclusion of `X`. -/
@[simp]
lemma linearHomComplexMappingCoconePrecompIso_hom_f_snd (n : ℤ)
    (z : Cochain (mappingCocone f) Z n) :
    dsimp% only [linearHomComplex_X]
      (((mappingCone.snd (linearHomComplexPrecomp R f Z)).v n n (add_zero n)).hom
        (((linearHomComplexMappingCoconePrecompIso R f Z).hom.f n).hom z) =
      (mappingCocone.inl f).comp z (zero_add n)) := by
  -- Apply the restriction to the inverse law, reusing the reconstruction formula.
  have h := (coconePrecompEquiv R f Z n).symm_apply_apply z
  simpa only [linearHomComplexMappingCoconePrecompIso_hom_f_apply, coconePrecompEquiv,
    LinearEquiv.coe_symm_mk, mappingCocone.inl_comp_descCochain] using
    congrArg (fun w ↦ (mappingCocone.inl f).comp w (zero_add n)) h

/-- The first coordinate is signed restriction along the degree-one inclusion of `Y`. -/
@[simp]
lemma linearHomComplexMappingCoconePrecompIso_hom_f_fst (n m : ℤ) (hm : n + 1 = m)
    (z : Cochain (mappingCocone f) Z n) :
    dsimp% only [linearHomComplex_X]
      (((mappingCone.fst (linearHomComplexPrecomp R f Z)).val.v n m hm).hom
        (((linearHomComplexMappingCoconePrecompIso R f Z).hom.f n).hom z) =
      n.negOnePow • (mappingCocone.inr f).val.comp z (by omega)) := by
  subst hm
  -- Apply the restriction to the inverse law, reusing the reconstruction formula.
  have h := (coconePrecompEquiv R f Z n).symm_apply_apply z
  simpa only [linearHomComplexMappingCoconePrecompIso_hom_f_apply, coconePrecompEquiv,
    LinearEquiv.coe_symm_mk, mappingCocone.inr_comp_descCochain, smul_smul, Int.units_mul_self,
    one_smul] using
    congrArg (fun w ↦ n.negOnePow • (mappingCocone.inr f).val.comp w (add_comm 1 n)) h

/-- The comparison sends restriction along the projection `mappingCocone f ⟶ X` to the right
inclusion of the mapping cone. -/
@[reassoc (attr := simp)]
lemma linearHomComplexPrecomp_fst_comp_mappingCoconePrecompIso_hom :
    linearHomComplexPrecomp R (mappingCocone.fst f) Z ≫
        (linearHomComplexMappingCoconePrecompIso R f Z).hom =
      mappingCone.inr (linearHomComplexPrecomp R f Z) := by
  rw [← Iso.eq_comp_inv]
  ext n (z : Cochain X Z n)
  have hfst := congrArg (fun k ↦ k.hom z)
    (mappingCone.inr_f_fst_v (linearHomComplexPrecomp R f Z) n (n + 1) rfl)
  have hsnd := congrArg (fun k ↦ k.hom z)
    (mappingCone.inr_f_snd_v (linearHomComplexPrecomp R f Z) n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, ModuleCat.hom_zero,
    LinearMap.id_apply, LinearMap.zero_apply] at hfst hsnd
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply,
    linearHomComplexMappingCoconePrecompIso_inv_f_apply, hfst, hsnd,
    linearHomComplexPrecomp_f_apply]
  apply (mappingCocone.ext_cochain_from_iff f n (n + 1) (add_comm 1 n)).2
  constructor <;> simp

/-- On the shifted target summand of the mapping cone, the inverse comparison is signed
precomposition with the degree `-1` projection `mappingCocone.snd f`. -/
lemma linearHomComplexMappingCoconePrecompIso_inv_f_inl (n m : ℤ) (hm : m + -1 = n)
    (b : Cochain Y Z m) :
    dsimp% only [linearHomComplex_X]
      (((linearHomComplexMappingCoconePrecompIso R f Z).inv.f n).hom
        (((mappingCone.inl (linearHomComplexPrecomp R f Z)).v m n hm).hom b) =
      n.negOnePow • (mappingCocone.snd f).comp b (by omega)) := by
  obtain rfl : m = n + 1 := by omega
  have hfst := congrArg (fun k ↦ k.hom b)
    (mappingCone.inl_v_fst_v (linearHomComplexPrecomp R f Z) (n + 1) n rfl)
  have hsnd := congrArg (fun k ↦ k.hom b)
    (mappingCone.inl_v_snd_v (linearHomComplexPrecomp R f Z) (n + 1) n hm)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, ModuleCat.hom_zero,
    LinearMap.id_apply, LinearMap.zero_apply] at hfst hsnd
  rw [linearHomComplexMappingCoconePrecompIso_inv_f_apply, hfst, hsnd]
  apply (mappingCocone.ext_cochain_from_iff f n (n + 1) (add_comm 1 n)).2
  constructor <;> simp

-- Both naturality squares follow from compatibility with the two restrictions.
private lemma linearHomComplexMappingCoconePrecompIso_hom_map_of_components
    {X' Y' Z' : CochainComplex C ℤ} (f' : X' ⟶ Y') [HasHomotopyCofiber f']
    (a : linearHomComplex R Y Z ⟶ linearHomComplex R Y' Z')
    (b : linearHomComplex R X Z ⟶ linearHomComplex R X' Z')
    (comm : linearHomComplexPrecomp R f Z ≫ b = a ≫ linearHomComplexPrecomp R f' Z')
    (ψ : linearHomComplex R (mappingCocone f) Z ⟶ linearHomComplex R (mappingCocone f') Z')
    (hsnd : dsimp% only [linearHomComplex_X] (∀ (n : ℤ) (z : Cochain (mappingCocone f) Z n),
      (mappingCocone.inl f').comp ((ψ.f n).hom z) (zero_add n) =
        (b.f n).hom ((mappingCocone.inl f).comp z (zero_add n))))
    (hfst : dsimp% only [linearHomComplex_X] (∀ (n : ℤ) (z : Cochain (mappingCocone f) Z n),
      (mappingCocone.inr f').val.comp ((ψ.f n).hom z) (add_comm 1 n) =
        (a.f (n + 1)).hom ((mappingCocone.inr f).val.comp z (add_comm 1 n)))) :
    (linearHomComplexMappingCoconePrecompIso R f Z).hom ≫
        mappingCone.map (linearHomComplexPrecomp R f Z) (linearHomComplexPrecomp R f' Z')
          a b comm =
      ψ ≫ (linearHomComplexMappingCoconePrecompIso R f' Z').hom := by
  ext n : 1
  simp only [HomologicalComplex.comp_f]
  apply mappingCone.ext_to (linearHomComplexPrecomp R f' Z') n (n + 1) rfl
  · rw [Category.assoc, mappingCone.map_f_fst_v]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, linearHomComplex_X,
      linearHomComplexMappingCoconePrecompIso_hom_f_fst, hfst]
    simp [Units.smul_def]
  · rw [Category.assoc, mappingCone.map_f_snd_v]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, linearHomComplex_X,
      linearHomComplexMappingCoconePrecompIso_hom_f_snd, hsnd]

/-- The comparison is natural under postcomposition in the target complex. -/
@[reassoc]
lemma linearHomComplexMappingCoconePrecompIso_hom_naturality
    {Z' : CochainComplex C ℤ} (g : Z ⟶ Z') :
    (linearHomComplexMappingCoconePrecompIso R f Z).hom ≫
        mappingCone.map (linearHomComplexPrecomp R f Z) (linearHomComplexPrecomp R f Z')
          (linearHomComplexPostcomp R Y g) (linearHomComplexPostcomp R X g)
          (linearHomComplexPrecomp_postcomp_comm R f g) =
      linearHomComplexPostcomp R (mappingCocone f) g ≫
        (linearHomComplexMappingCoconePrecompIso R f Z').hom := by
  apply linearHomComplexMappingCoconePrecompIso_hom_map_of_components <;>
  · intro n z
    simp only [linearHomComplexPostcomp_f_apply, Cochain.comp_assoc_of_third_is_zero_cochain]

section Squares

variable [HasBinaryBiproducts C] {X₁ Y₁ X₂ Y₂ : CochainComplex C ℤ}
  (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (a : X₁ ⟶ X₂) (b : Y₁ ⟶ Y₂)
  (comm : f₁ ≫ b = a ≫ f₂)

/-- A commutative square of cochain maps induces the contravariant square of outgoing
Hom-cocone comparisons. -/
@[reassoc]
lemma linearHomComplexMappingCoconePrecompIso_hom_map :
    (linearHomComplexMappingCoconePrecompIso R f₂ Z).hom ≫
        mappingCone.map (linearHomComplexPrecomp R f₂ Z) (linearHomComplexPrecomp R f₁ Z)
          (linearHomComplexPrecomp R b Z) (linearHomComplexPrecomp R a Z)
          (by simp only [← linearHomComplexPrecomp_comp, comm]) =
      linearHomComplexPrecomp R ((mappingCone.map f₁ f₂ a b comm)⟦(-1 : ℤ)⟧' :
          mappingCocone f₁ ⟶ mappingCocone f₂) Z ≫
        (linearHomComplexMappingCoconePrecompIso R f₁ Z).hom := by
  have comm' : linearHomComplexPrecomp R f₂ Z ≫ linearHomComplexPrecomp R a Z =
      linearHomComplexPrecomp R b Z ≫ linearHomComplexPrecomp R f₁ Z := by
    simp only [← linearHomComplexPrecomp_comp, comm]
  -- The shifted cone map is typed between shifted cones, which are the mapping cocones only up to
  -- unfolding; `ψ` is typed between mapping cocones.
  have key (ψ : mappingCocone f₁ ⟶ mappingCocone f₂)
      (h₁ : (mappingCocone.inl f₁).comp (Cochain.ofHom ψ) (add_zero 0) =
        (Cochain.ofHom a).comp (mappingCocone.inl f₂) (zero_add 0))
      (h₂ : (mappingCocone.inr f₁).val.comp (Cochain.ofHom ψ) (add_zero 1) =
        (Cochain.ofHom b).comp (mappingCocone.inr f₂).val (zero_add 1)) :=
    linearHomComplexMappingCoconePrecompIso_hom_map_of_components R f₂ Z f₁ _ _ comm'
      (linearHomComplexPrecomp R ψ Z)
      (fun n z ↦ by
        simp only [linearHomComplexPrecomp_f_apply]
        rw [← Cochain.comp_assoc_of_first_is_zero_cochain, h₁,
          Cochain.comp_assoc_of_first_is_zero_cochain])
      (fun n z ↦ by
        simp only [linearHomComplexPrecomp_f_apply]
        rw [← Cochain.comp_assoc_of_second_is_zero_cochain, h₂,
          Cochain.comp_assoc_of_first_is_zero_cochain])
  exact key _ (mappingCocone.inl_comp_ofHom_shiftFunctor_map_mappingCone_map f₁ f₂ a b comm)
    (mappingCocone.inr_comp_ofHom_shiftFunctor_map_mappingCone_map f₁ f₂ a b comm)

end Squares

end TauCeti
