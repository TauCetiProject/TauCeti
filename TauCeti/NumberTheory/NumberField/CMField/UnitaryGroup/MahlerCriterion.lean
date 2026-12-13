/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdeleMatrix
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis.Signed
import TauCeti.NumberTheory.NumberField.Global.Adeles.RationalMatrices
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Topology.Instances.Matrix.Prod

/-!
# Mahler's criterion for the adelic unitary group

Let `E` be a CM field, `V = (J, x)` a hermitian space with an adelic frame of signs `s`,
`G(s) = G_∞(s) × G_f` the adelic unitary group and `Γ_V` the rational points of `V` in `G(s)`.
This file proves one direction of the compactness criterion of Mahler and Godement: for every `R`
the points `g` of height `ht_V(g) ≤ R` lie in `Γ_V C` for one compact set `C`.

If a matrix `Y` in a subgroup `H ≤ GL_n(E)` is a bounded rational frame of the moved space
`V · g`, the Gram matrices `Y* J Y` take finitely many values, so two such points differ by a
rational isometry in `H`, up to a compact set. The lattice of `V · g` has a basis of vectors of
length at most a constant times `ht_V(g)`
(`TauCeti.FramedHermitianSpace.exists_basis_mem_lattice_vectorLength_le`), and such a basis is a
bounded rational frame.

## Main results

* `TauCeti.FramedHermitianSpace.exists_isCompact_forall_exists_rationalEmbedding_mul_mem`: the
  points `g` with a bounded rational frame from `H` lie in `(Γ_V ∩ H) C`, `C` compact.
* `TauCeti.FramedHermitianSpace.exists_isCompact_forall_basis_exists_rationalPoints_mul_mem`: the
  points `g` whose moved lattice has a basis of bounded length lie in `Γ_V C`, `C` compact.
* `TauCeti.FramedHermitianSpace.exists_isCompact_setOf_height_le_subset_rationalPoints_mul`:
  Mahler's criterion, for any signs.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), 5–30, §§4–5.

## Attribution

The statements follow `New.Space.mahler_criterion` and `New.Space.exists_isCompact_of_bounded_frame`
in `src/Lib/Adelic/Reduction/DefiniteClassSums.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended
from https://github.com/lsernau/grh-lean). Using the columns of a short basis of the moved lattice
as the matrix `Y` follows `New.Space.exists_short_basis_matrix` in the same file. The proof of
`exists_isCompact_forall_exists_rationalEmbedding_mul_mem`, choosing one frame in `H` for each of
the finitely many Gram matrices, follows that of `New.Space.exists_isCompact_of_bounded_frame`.
-/

public section

open IsDedekindDomain Matrix Module NumberField
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ}

/-! ### Bounded translates by rational points -/

/-- The matrix `Y* J Y` read in `R` is `M* (F* J F) M` for `M = F⁻¹ Y`. -/
private theorem map_conjTranspose_mul_mul {R : Type*} [CommRing R] [StarRing R] [Algebra E R]
    [StarModule E R] (J : Matrix ι ι E) (F : GL ι R) (Y : GL ι E) :
    ((Y : Matrix ι ι E)ᴴ * J * Y).map (algebraMap E R) =
      ((F⁻¹ * GeneralLinearGroup.map (algebraMap E R) Y : GL ι R) : Matrix ι ι R)ᴴ *
        (star (F : Matrix ι ι R) * J.map (algebraMap E R) * (F : Matrix ι ι R)) *
          ((F⁻¹ * GeneralLinearGroup.map (algebraMap E R) Y : GL ι R) : Matrix ι ι R) := by
  have hY : (Y : Matrix ι ι E).map (algebraMap E R) = (F : Matrix ι ι R) *
      ((F⁻¹ * GeneralLinearGroup.map (algebraMap E R) Y : GL ι R) : Matrix ι ι R) := by
    rw [← Units.val_mul, mul_inv_cancel_left]
    rfl
  rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ fun x ↦ algebraMap_star_comm x, hY,
    conjTranspose_mul, star_eq_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- **A bounded rational frame from a subgroup gives a bounded translate.** Let `C₁` and `C₂` be
compact sets of matrices over `E_∞` and over `𝔸_f`, and `H` a subgroup of `GL_n(E)`. There is a
compact set `K ⊆ G(s)` with the following property: if `Y ∈ H` and the frame `x g` of the moved
space `V · g` has `(x_∞ g_∞)⁻¹ Y ∈ C₁` and `(x_f g_f)⁻¹ Y ∈ C₂`, then `x⁻¹ γ x g ∈ K` for some
rational isometry `γ ∈ H` of `J`. Namely `γ = Y' Y⁻¹`, where `Y' ∈ H` is a fixed choice with the
Gram matrix `Y* J Y`, of which there are finitely many. -/
theorem exists_isCompact_forall_exists_rationalEmbedding_mul_mem (V : FramedHermitianSpace E s)
    {C₁ : Set (Matrix ι ι (InfiniteAdeleRing E))} {C₂ : Set (Matrix ι ι 𝔸ᶠ[E])}
    (hC₁ : IsCompact C₁) (hC₂ : IsCompact C₂) (H : Subgroup (GL ι E)) :
    ∃ K : Set (adelicUnitaryGroup E s), IsCompact K ∧
      ∀ (g : adelicUnitaryGroup E s) (Y : GL ι E), Y ∈ H →
        (((MulOpposite.op g • V).frame.1⁻¹ *
            GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) Y : GL ι _) :
          Matrix ι ι (InfiniteAdeleRing E)) ∈ C₁ →
        (((MulOpposite.op g • V).frame.2⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) Y :
          GL ι _) : Matrix ι ι 𝔸ᶠ[E]) ∈ C₂ →
        ∃ γ : unitaryGroupOf V.gram, (γ : GL ι E) ∈ H ∧ V.rationalEmbedding γ * g ∈ K := by
  -- The Gram matrix `T Y = Y* J Y` is read in `C₁* diag(s) C₁` at the infinite places and in
  -- `C₂* C₂` at the finite places, so it takes finitely many values; fix `rep A ∈ H` for each.
  let T (Y : GL ι E) : Matrix ι ι E := (Y : Matrix ι ι E)ᴴ * V.gram * Y
  let rep : Matrix ι ι E → H := Function.invFun fun Y : H ↦ T Y
  let D₁ := (fun c ↦ cᴴ * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * c) '' C₁
  let D₂ := (fun c : Matrix ι ι 𝔸ᶠ[E] ↦ cᴴ * c) '' C₂
  let S : Set (Matrix ι ι E) :=
    {A | A.map (algebraMap E (InfiniteAdeleRing E)) ∈ D₁ ∧ A.map (algebraMap E 𝔸ᶠ[E]) ∈ D₂}
  have hD : IsCompact (D₁ ×ˢ D₂) := (hC₁.image (by fun_prop)).prod (hC₂.image (by fun_prop))
  have hS : S.Finite :=
    (GlobalNumberFields.finite_setOf_map_mem_of_isCompact
      (hD.image (Matrix.prodHomeomorph ι ι _ _).symm.continuous)).subset
      fun A hA ↦ ⟨(_, _), hA, by rw [Matrix.prodHomeomorph_symm_apply]; rfl⟩
  let K₁ := C₁ * (fun A ↦ ((GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E))
    (rep A : GL ι E)⁻¹ * V.frame.1 : GL ι _) : Matrix ι ι (InfiniteAdeleRing E))) '' S
  let K₂ := C₂ * (fun A ↦ ((GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (rep A : GL ι E)⁻¹ *
    V.frame.2 : GL ι _) : Matrix ι ι 𝔸ᶠ[E])) '' S
  refine ⟨(adelicUnitaryGroup.toMatrixProd E s ⁻¹' (K₁ ×ˢ K₂))⁻¹,
    ((adelicUnitaryGroup.isClosedEmbedding_toMatrixProd s).isCompact_preimage
      ((hC₁.mul (hS.image _).isCompact).prod (hC₂.mul (hS.image _).isCompact))).inv,
    fun g Y hY h₁ h₂ ↦ ?_⟩
  set W := MulOpposite.op g • V
  have hW := And.intro W.star_mul_gram_mul_fst W.star_mul_gram_mul_snd
  rw [gram_smul] at hW
  -- `T Y ∈ S`, as the moved frame pulls `J` back to `diag(s)` and to `1_n`
  have hTS : T Y ∈ S :=
    ⟨⟨_, h₁, by simp only [T]; rw [map_conjTranspose_mul_mul V.gram W.frame.1, hW.1]⟩,
      ⟨_, h₂, by simp only [T]; rw [map_conjTranspose_mul_mul V.gram W.frame.2, hW.2,
        Matrix.mul_one]⟩⟩
  -- `γ = rep (T Y) Y⁻¹` is a rational isometry in `H`, as `T (rep (T Y)) = T Y`
  have hγ : (rep (T Y) : GL ι E) * Y⁻¹ ∈ unitaryGroupOf V.gram := mem_unitaryGroupOf_iff.mpr (by
    simpa only [Units.val_mul, star_eq_conjTranspose, GeneralLinearGroup.coe_inv] using
      conjTranspose_mul_inv_mul_mul_mul_inv (isUnits_det_units _)
        (Function.invFun_eq (f := fun Y : H ↦ T Y) ⟨⟨Y, hY⟩, rfl⟩).symm)
  refine ⟨⟨_, hγ⟩, mul_mem (rep (T Y)).property (inv_mem hY), ?_⟩
  have hinv : ((V.rationalEmbedding ⟨_, hγ⟩ * g)⁻¹ : adelicUnitaryGroup E s) =
      (W.frame.1⁻¹ * GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) Y *
          (GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) (rep (T Y) : GL ι E)⁻¹ *
            V.frame.1),
        W.frame.2⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) Y *
          (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (rep (T Y) : GL ι E)⁻¹ * V.frame.2)) := by
    rw [InvMemClass.coe_inv, Subgroup.coe_mul, coe_rationalEmbedding, frame_smul]
    refine Prod.ext ?_ ?_ <;>
    · simp only [Prod.fst_inv, Prod.snd_inv, Prod.fst_mul, Prod.snd_mul, map_mul, map_inv,
        MulOpposite.unop_op]
      group
  rw [Set.mem_inv, Set.mem_preimage, adelicUnitaryGroup.toMatrixProd_apply, hinv]
  exact ⟨Set.mul_mem_mul h₁ (Set.mem_image_of_mem _ hTS), Set.mul_mem_mul h₂ ⟨_, hTS, rfl⟩⟩

/-! ### Short bases and Mahler's criterion -/

/-- **A short basis puts a point near the rational points.** For every `r` there is a compact set
`C ⊆ G(s)` with the following property: if the lattice of the moved space `V · g` contains a basis
of `E^n` over `E` of vectors of length at most `r`, then `γ g ∈ C` for some `γ ∈ Γ_V`. -/
theorem exists_isCompact_forall_basis_exists_rationalPoints_mul_mem
    (V : FramedHermitianSpace E s) (r : ℝ) :
    ∃ C : Set (adelicUnitaryGroup E s), IsCompact C ∧
      ∀ (g : adelicUnitaryGroup E s) (b : Basis ι E (ι → E)),
        (∀ j, b j ∈ (MulOpposite.op g • V).lattice ∧
          (MulOpposite.op g • V).vectorLength (b j) ≤ r) →
        ∃ γ ∈ V.rationalPoints, γ * g ∈ C := by
  -- each completion `E_w` is locally compact, so its closed balls are compact
  have hball (w : InfinitePlace E) : IsCompact (Metric.closedBall (0 : w.Completion) r) := by
    have : ProperSpace w.Completion := ProperSpace.of_locallyCompactSpace w.Completion
    exact isCompact_closedBall _ _
  obtain ⟨C, hC, hmem⟩ := V.exists_isCompact_forall_exists_rationalEmbedding_mul_mem
    (isCompact_univ_pi hball).matrix
    (FiniteAdeleRing.isCompact_integralAdeles (R := 𝓞 E) (K := E)).matrix ⊤
  refine ⟨C, hC, fun g b hb ↦ ?_⟩
  set W := MulOpposite.op g • V
  let Y : GL ι E := ⟨(Pi.basisFun E ι).toMatrix b, b.toMatrix (Pi.basisFun E ι),
    Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _⟩
  have hY (j : ι) : (Y : Matrix ι ι E).col j ∈ W.lattice ∧
      W.vectorLength ((Y : Matrix ι ι E).col j) ≤ r := by
    rw [show (Y : Matrix ι ι E).col j = b j from funext fun i ↦ by simp [Y, Basis.toMatrix_apply]]
    exact hb j
  obtain ⟨γ, -, hγ⟩ := hmem g Y (Subgroup.mem_top Y) (fun i j w _ ↦ by
    -- the entry `(i, j)` of `(x_∞ g_∞)⁻¹ Y` is a coordinate of the column `j` in `V · g`
    have h := (W.norm_inv_frame_mulVec_apply_le_vectorLength _ i w).trans (hY j).2
    rw [← col_map, ← GeneralLinearGroup.val_map_apply, ← col_mul_eq_mulVec_col, col_apply] at h
    rw [Units.val_mul, mem_closedBall_zero_iff]
    exact h) fun i j ↦ by
    -- the entry `(i, j)` of `(x_f g_f)⁻¹ Y` is integral, as the column `j` lies in `Λ_{V · g}`
    have h := (mem_lattice_iff _).1 (hY j).1 i
    rw [← col_map, ← GeneralLinearGroup.val_map_apply, ← col_mul_eq_mulVec_col, col_apply] at h
    rw [Units.val_mul, SetLike.mem_coe]
    exact h
  exact ⟨_, by rw [rationalPoints_def]; exact ⟨γ, rfl⟩, hγ⟩

/-- **Mahler's criterion.** For a space `V` of any signs and every `R` there is a compact set
`C ⊆ G(s)` such that every `g` of height `ht_V(g) ≤ R` lies in `Γ_V C`. -/
theorem exists_isCompact_setOf_height_le_subset_rationalPoints_mul
    (V : FramedHermitianSpace E s) (R : ℝ) :
    ∃ C : Set (adelicUnitaryGroup E s), IsCompact C ∧
      {g | V.height g ≤ R} ⊆ (V.rationalPoints : Set (adelicUnitaryGroup E s)) * C := by
  -- `N = |N(𝔇)|` is a positive integer in the different `𝔇`.
  set N := Ideal.absNorm (differentIdeal ℤ (𝓞 E))
  have hN : N ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 differentIdeal_ne_bot
  set c : ℝ := finrank ℚ E * Fintype.card ι * N / 2
  obtain ⟨C, hC, hmem⟩ := V.exists_isCompact_forall_basis_exists_rationalPoints_mul_mem (c * R)
  refine ⟨C, hC, fun g hg ↦ ?_⟩
  obtain ⟨b, hb⟩ := (MulOpposite.op g • V).exists_basis_mem_lattice_vectorLength_le hN
    (Ideal.absNorm_mem _)
  -- the bound is `c · ht_V(g) ≤ c R`
  have hbound : finrank ℚ E * Fintype.card ι * N / (2 * (MulOpposite.op g • V).firstMinimum) ≤
      c * R :=
    calc _ = c * V.height g := by rw [height_def]; ring
      _ ≤ c * R := by gcongr; exact hg
  obtain ⟨γ, hγ, hγg⟩ := hmem g b fun j ↦ ⟨(hb j).1, (hb j).2.trans hbound⟩
  exact ⟨γ⁻¹, inv_mem hγ, γ * g, hγg, inv_mul_cancel_left _ _⟩

end TauCeti.FramedHermitianSpace
