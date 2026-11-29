/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Gram
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdeleMatrix
import TauCeti.NumberTheory.NumberField.Global.Adeles.Finite
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Topology.Instances.Matrix.Prod

/-!
# Compact reduction for framed adelic unitary groups

A compact set of rational basis matrices in moving-frame coordinates gives only finitely many
rational Gram matrices. Bases with the same Gram matrix differ by a rational isometry. Choosing
one basis for each Gram matrix then gives a compact set of unitary representatives. This is the
compactness step of Mahler reduction, separate from finding uniformly bounded bases.

The Gram-matrix argument is the one used by `New.Space.mahler_criterion` in
`Lib/Adelic/Reduction/DefiniteClassSums.lean` of [grh-lean][short-proof]. See also Borel,
*Some finiteness properties of adele groups over number fields* (1963), §§4–5.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/Lib/Adelic/Reduction/DefiniteClassSums.lean
-/

public noncomputable section

open Matrix NumberField Set Topology
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}

/-- The rational basis matrix read in both adelic components. -/
private abbrev basisMap : GL ι E →* GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E] :=
  (GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E))).prod
    (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]))

/-- The underlying adelic matrix of a pair of invertible matrices. -/
private abbrev pairMatrix (a : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸[E] :=
  ((prodEquivGL ι (InfiniteAdeleRing E) 𝔸ᶠ[E]).symm a : Matrix ι ι (InfiniteAdeleRing E × 𝔸ᶠ[E]))

omit [IsCMField E] in
private theorem continuous_pairMatrix :
    Continuous (pairMatrix (E := E) (ι := ι)) :=
  Units.continuous_val.comp continuous_prodEquivGL_symm

/-- The two standard Gram matrices, combined into one adelic matrix after a basis change. -/
private def modelGram (s : ι → ℤˣ) (a : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) :
    Matrix ι ι 𝔸[E] :=
  (Matrix.prodHomeomorph ι ι (InfiniteAdeleRing E) 𝔸ᶠ[E]).symm
    (star (a.1 : Matrix ι ι (InfiniteAdeleRing E)) *
      diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * a.1,
      star (a.2 : Matrix ι ι 𝔸ᶠ[E]) * a.2)

private theorem continuous_modelGram : Continuous (modelGram (E := E) s) := by
  unfold modelGram
  refine (Matrix.prodHomeomorph ..).symm.continuous.comp ?_
  fun_prop

private theorem map_basisGram_eq (V : FramedHermitianSpace E s)
    (g : adelicUnitaryGroup E s) (Y : GL ι E)
    (a : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E])
    (h : V.frame * g * a = basisMap Y) :
    (star (Y : Matrix ι ι E) * V.gram * Y).map (algebraMap E 𝔸[E]) = modelGram s a := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [Prod.fst_mul, Prod.snd_mul, MonoidHom.prod_apply] at h₁ h₂
  apply (Matrix.prodHomeomorph ι ι (InfiniteAdeleRing E) 𝔸ᶠ[E]).eq_symm_apply.2
  have hg₁ := star_mul_mul_mul_eq_of_mem_unitaryGroupOf V.star_mul_gram_mul_fst g.property.1
  have hg₂ := star_mul_mul_mul_eq_of_mem_unitaryGroupOf V.star_mul_gram_mul_snd
    (unitaryGroupOf_one.ge g.property.2)
  have calc₁ := conjTranspose_mul_mul_mul_of_star_mul_mul_eq hg₁
    (a.1 : Matrix ι ι (InfiniteAdeleRing E)) (a.1 : Matrix ι ι (InfiniteAdeleRing E))
  have calc₂ := conjTranspose_mul_mul_mul_of_star_mul_mul_eq hg₂
    (a.2 : Matrix ι ι 𝔸ᶠ[E]) (a.2 : Matrix ι ι 𝔸ᶠ[E])
  simp only [← Units.val_mul, h₁] at calc₁
  simp only [← Units.val_mul, h₂] at calc₂
  refine Prod.ext ?_ ?_
  · simp only [Matrix.prodHomeomorph_apply, Matrix.map_map, Function.comp_def,
      AdeleRing.algebraMap_fst_def]
    simpa only [Matrix.map_mul, star_eq_conjTranspose,
      Matrix.conjTranspose_map _ (fun x : E ↦ algebraMap_star_comm x),
      GeneralLinearGroup.val_map_apply] using calc₁
  · simp only [Matrix.prodHomeomorph_apply, Matrix.map_map, Function.comp_def,
      AdeleRing.algebraMap_snd_def]
    simpa only [Matrix.map_mul, star_eq_conjTranspose,
      Matrix.conjTranspose_map _ (fun x : E ↦ algebraMap_star_comm x),
      GeneralLinearGroup.val_map_apply, Matrix.mul_one] using calc₂

/-- If a set of adelic unitary points admits rational bases whose matrices in the moving frames
belong to a common compact subset of `GL_n(E_∞) × GL_n(𝔸_f)`, it is covered by rational left
translates of a single compact set of adelic unitary points. -/
theorem exists_isCompact_unitary_reduction_of_compact_bases (V : FramedHermitianSpace E s)
    {S : Set (adelicUnitaryGroup E s)}
    {K : Set (GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E])} (hK : IsCompact K)
    (hbasis : ∀ g ∈ S, ∃ Y : GL ι E, (V.frame * g)⁻¹ *
      (GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) Y,
        GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) Y) ∈ K) :
    ∃ C : Set (adelicUnitaryGroup E s), IsCompact C ∧ S ⊆ (V.rationalPoints : Set _) * C := by
  classical
  let gram (Y : GL ι E) := star (Y : Matrix ι ι E) * V.gram * Y
  let T : Set (Matrix ι ι E) :=
    {D | (∃ Y, gram Y = D) ∧ D.map (algebraMap E 𝔸[E]) ∈ modelGram s '' K}
  have hU := hK.image (continuous_modelGram (s := s) (E := E))
  have hT : T.Finite := by
    have hcont : Continuous (fun (D : Matrix ι ι 𝔸[E]) (p : ι × ι) ↦ D p.1 p.2) :=
      continuous_pi fun p ↦ continuous_id.matrix_elem p.1 p.2
    have hfin := AdeleRing.finite_preimage_algebraMap_pi (hU.image hcont)
    refine (hfin.preimage (f := fun (D : Matrix ι ι E) (p : ι × ι) ↦ D p.1 p.2) ?_).subset ?_
    · intro X _ Y _ h
      exact Matrix.ext fun i j ↦ congrFun h (i, j)
    · exact fun D h ↦ ⟨D.map (algebraMap E 𝔸[E]), h.2, rfl⟩
  let Z (D : T) : GL ι E := D.property.1.choose
  have hZ (D : T) : gram (Z D) = D.val := D.property.1.choose_spec
  let L (D : T) : Set (Matrix ι ι 𝔸[E]) :=
    (fun a ↦ pairMatrix (V.frame⁻¹ * basisMap (Z D) * a⁻¹)) '' K
  have hL (D : T) : IsCompact (L D) :=
    hK.image (continuous_pairMatrix.comp (continuous_const.mul continuous_inv))
  let C : Set (adelicUnitaryGroup E s) := adelicUnitaryGroup.toAdeleMatrix E s ⁻¹' (⋃ D, L D)
  let : Finite T := hT.to_subtype
  refine ⟨C, (adelicUnitaryGroup.isClosedEmbedding_toAdeleMatrix (E := E) s).isCompact_preimage
    (isCompact_iUnion hL), ?_⟩
  intro g hg
  obtain ⟨Y, hY⟩ := hbasis g hg
  let a := (V.frame * g)⁻¹ * basisMap Y
  have ha : V.frame * g * a = basisMap Y := by simp [a, mul_assoc]
  let D : T := ⟨gram Y, ⟨Y, rfl⟩, a, hY, (V.map_basisGram_eq g Y a ha).symm⟩
  let γ : unitaryGroupOf V.gram :=
    ⟨Y * (Z D)⁻¹, mul_inv_mem_unitaryGroupOf_of_star_mul_mul_eq (hZ D).symm⟩
  let c := (V.rationalEmbedding γ)⁻¹ * g
  have hc : (c : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) =
      V.frame⁻¹ * basisMap (Z D) * a⁻¹ := by
    have hγ : (V.rationalEmbedding γ : GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]) =
        V.frame⁻¹ * basisMap (Y * (Z D)⁻¹) * V.frame := V.coe_rationalEmbedding γ
    dsimp only [c]
    rw [Subgroup.coe_mul, Subgroup.coe_inv, hγ, map_mul, map_inv, ← ha]
    group
  refine ⟨V.rationalEmbedding γ, ?_, c, ?_, by simp [c]⟩
  · rw [V.rationalPoints_def]
    exact ⟨γ, rfl⟩
  · refine mem_iUnion.2 ⟨D, a, hY, (congrArg pairMatrix hc.symm).trans ?_⟩
    ext i j
    simp only [pairMatrix, coe_prodEquivGL_symm_apply, Matrix.of_apply]
    exact Prod.ext (adelicUnitaryGroup.fst_toAdeleMatrix_apply c i j).symm
      (adelicUnitaryGroup.snd_toAdeleMatrix_apply c i j).symm

end TauCeti.FramedHermitianSpace
