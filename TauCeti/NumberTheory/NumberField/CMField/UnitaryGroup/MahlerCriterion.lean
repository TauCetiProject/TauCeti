/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdeleMatrix
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PointLattice
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis.Signed
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TraceCoordinates
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Mahler's criterion for the adelic unitary group

Let `E` be a CM field, `V = (J, x)` a hermitian space with an adelic frame of signs `s`,
`G(s) = G_∞(s) × G_f` the adelic unitary group and `Γ_V` the rational points of `V` in `G(s)`.
This file proves one direction of the compactness criterion of Mahler and Godement: for every `R`
the points `g` of height `ht_V(g) ≤ R` lie in `Γ_V C` for one compact set `C`.

Bounded bases of the lattices `Λ_W` have integral Gram matrices bounded at every infinite place,
so these take finitely many values. Two points of `G(s)` whose moved spaces have bounded bases with
the same Gram matrix differ by a rational isometry, up to a compact set. The lattice of `V · g` has
a basis of vectors of length at most a constant times `ht_V(g)`
(`TauCeti.FramedHermitianSpace.exists_basis_mem_lattice_vectorLength_le`).

## Main results

* `TauCeti.FramedHermitianSpace.exists_finite_forall_gram_mem`: bases of bounded length have
  finitely many Gram matrices.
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
as the matrix `Y` follows `New.Space.exists_short_basis_matrix` in the same file.
-/

public section

open IsDedekindDomain Matrix Module NumberField
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ}

/-! ### Bounded translates by rational points -/

/-- **A rational isometry moves a point into a bounded set.** Let `g ∈ G(s)`, let the columns of
`Y ∈ GL_n(E)` lie in the lattice of the moved space `V · g` and have length at most `r`, and let
`γ = Y' Y⁻¹` be an isometry of `J` for some `Y' ∈ GL_n(E)`. Then the archimedean component of
`(x⁻¹ γ x g)⁻¹` lies in `B_r Y'⁻¹ x_∞`, where `B_r` is the set of matrices whose entries have
absolute value at most `r` at every infinite place, and its finite component lies in
`M_n(Ô) Y'⁻¹ x_f`. -/
private theorem coe_inv_rationalEmbedding_mul_mem (V : FramedHermitianSpace E s)
    (g : adelicUnitaryGroup E s) {r : ℝ} {Y Y' : GL ι E}
    (hY : ∀ j, (Y : Matrix ι ι E).col j ∈ (MulOpposite.op g • V).lattice ∧
      (MulOpposite.op g • V).vectorLength ((Y : Matrix ι ι E).col j) ≤ r)
    (hγ : Y' * Y⁻¹ ∈ unitaryGroupOf V.gram) :
    ((((V.rationalEmbedding ⟨_, hγ⟩ * g)⁻¹ : adelicUnitaryGroup E s) :
        GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).1 : Matrix ι ι (InfiniteAdeleRing E)) ∈
        Set.matrix (Set.univ.pi fun w : InfinitePlace E ↦ Metric.closedBall (0 : w.Completion) r) *
          ({((GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) Y'⁻¹ * V.frame.1 :
            GL ι (InfiniteAdeleRing E)) : Matrix ι ι (InfiniteAdeleRing E))} :
            Set (Matrix ι ι (InfiniteAdeleRing E))) ∧
      ((((V.rationalEmbedding ⟨_, hγ⟩ * g)⁻¹ : adelicUnitaryGroup E s) :
        GL ι (InfiniteAdeleRing E) × GL ι 𝔸ᶠ[E]).2 : Matrix ι ι 𝔸ᶠ[E]) ∈
        Set.matrix (FiniteAdeleRing.integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]) *
          ({((GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) Y'⁻¹ * V.frame.2 : GL ι 𝔸ᶠ[E]) :
            Matrix ι ι 𝔸ᶠ[E])} : Set (Matrix ι ι 𝔸ᶠ[E])) := by
  set W := MulOpposite.op g • V
  -- `(x⁻¹ γ x g)⁻¹ = ((x g)⁻¹ Y) (Y'⁻¹ x)` in each component
  have hinv : ((V.rationalEmbedding ⟨_, hγ⟩ * g)⁻¹ : adelicUnitaryGroup E s) =
      (W.frame.1⁻¹ * GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) Y *
          (GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) Y'⁻¹ * V.frame.1),
        W.frame.2⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) Y *
          (GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) Y'⁻¹ * V.frame.2)) := by
    rw [InvMemClass.coe_inv, Subgroup.coe_mul, coe_rationalEmbedding, frame_smul]
    refine Prod.ext ?_ ?_ <;>
    · simp only [Prod.fst_inv, Prod.snd_inv, Prod.fst_mul, Prod.snd_mul, map_mul, map_inv,
        MulOpposite.unop_op]
      group
  rw [hinv, Units.val_mul, Units.val_mul]
  refine ⟨⟨_, fun i j w _ ↦ ?_, _, rfl, rfl⟩, ⟨_, fun i j ↦ ?_, _, rfl, rfl⟩⟩
  · -- the entry `(i, j)` of `(x_∞ g_∞)⁻¹ Y` is a coordinate of the column `j` in `V · g`
    have h := (W.norm_inv_frame_mulVec_apply_le_vectorLength _ i w).trans (hY j).2
    rw [← col_map, ← GeneralLinearGroup.val_map_apply, ← col_mul_eq_mulVec_col, col_apply] at h
    rw [Units.val_mul, mem_closedBall_zero_iff]
    exact h
  · -- the entry `(i, j)` of `(x_f g_f)⁻¹ Y` is integral, as the column `j` lies in `Λ_{V · g}`
    have h := (mem_lattice_iff _).1 (hY j).1 i
    rw [← col_map, ← GeneralLinearGroup.val_map_apply, ← col_mul_eq_mulVec_col, col_apply] at h
    rw [Units.val_mul, SetLike.mem_coe]
    exact h

/-! ### Short bases and Mahler's criterion -/

/-- **Short lattice vectors have finitely many Gram matrices.** For every `r` there is a finite set
`S` of matrices over `E` that contains `Y* J Y` whenever the columns of `Y` lie in the lattice `Λ_W`
of a space `W` of signs `s` and have length at most `r`, `J` being the matrix of `W`. -/
theorem exists_finite_forall_gram_mem (r : ℝ) :
    ∃ S : Set (Matrix ι ι E), S.Finite ∧ ∀ (W : FramedHermitianSpace E s) (Y : Matrix ι ι E),
      (∀ j, Y.col j ∈ W.lattice ∧ W.vectorLength (Y.col j) ≤ r) → Yᴴ * W.gram * Y ∈ S := by
  refine ⟨Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦
      {x : E | IsIntegral ℤ x ∧ ∀ φ : E →+* ℂ, ‖φ x‖ ≤ r * r},
    Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦ Embeddings.finite_of_norm_le E ℂ (r * r),
    fun W Y hY i _ j _ ↦ ⟨?_, fun φ ↦ ?_⟩⟩
  · rw [conjTranspose_mul_mul_apply]
    exact W.isIntegral_star_dotProduct_gram_mulVec (hY j).1 (hY i).1
  · rw [conjTranspose_mul_mul_apply, ← InfinitePlace.apply]
    calc _ ≤ ‖W.archCoordsAt _ (Y.col i)‖ * ‖W.archCoordsAt _ (Y.col j)‖ :=
          W.infinitePlace_gram_le _ _ _
      _ ≤ W.vectorLength (Y.col i) * W.vectorLength (Y.col j) :=
        mul_le_mul (W.norm_archCoordsAt_le_vectorLength _ _)
          (W.norm_archCoordsAt_le_vectorLength _ _) (norm_nonneg _) (W.vectorLength_nonneg _)
      _ ≤ r * r := mul_le_mul (hY i).2 (hY j).2 (W.vectorLength_nonneg _)
        ((W.vectorLength_nonneg _).trans (hY i).2)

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
  obtain ⟨S, hS, hgram⟩ := exists_finite_forall_gram_mem (E := E) (ι := ι) (s := s) r
  -- For each Gram matrix `A` fix one `rep A ∈ GL_n(E)` realising it, if there is one.
  let T (Y : GL ι E) : Matrix ι ι E := (Y : Matrix ι ι E)ᴴ * V.gram * Y
  let rep : Matrix ι ι E → GL ι E := Function.invFun T
  let K₁ : Set (Matrix ι ι (InfiniteAdeleRing E)) :=
    Set.matrix (Set.univ.pi fun w : InfinitePlace E ↦ Metric.closedBall (0 : w.Completion) r) *
      (fun A ↦ ((GeneralLinearGroup.map (algebraMap E (InfiniteAdeleRing E)) (rep A)⁻¹ *
        V.frame.1 : GL ι (InfiniteAdeleRing E)) : Matrix ι ι (InfiniteAdeleRing E))) '' S
  let K₂ : Set (Matrix ι ι 𝔸ᶠ[E]) :=
    Set.matrix (FiniteAdeleRing.integralAdeles (𝓞 E) E : Set 𝔸ᶠ[E]) *
      (fun A ↦ ((GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) (rep A)⁻¹ * V.frame.2 :
        GL ι 𝔸ᶠ[E]) : Matrix ι ι 𝔸ᶠ[E])) '' S
  -- each completion `E_w` is locally compact, so its closed balls are compact
  have hball (w : InfinitePlace E) : IsCompact (Metric.closedBall (0 : w.Completion) r) := by
    have : ProperSpace w.Completion := ProperSpace.of_locallyCompactSpace w.Completion
    exact isCompact_closedBall _ _
  have hK : IsCompact (K₁ ×ˢ K₂) :=
    ((isCompact_univ_pi hball).matrix.mul (hS.image _).isCompact).prod
      ((FiniteAdeleRing.isCompact_integralAdeles (R := 𝓞 E) (K := E)).matrix.mul
        (hS.image _).isCompact)
  refine ⟨(adelicUnitaryGroup.toMatrixProd E s ⁻¹' (K₁ ×ˢ K₂))⁻¹,
    ((adelicUnitaryGroup.isClosedEmbedding_toMatrixProd s).isCompact_preimage hK).inv,
    fun g b hb ↦ ?_⟩
  set W := MulOpposite.op g • V
  let Y : GL ι E := ⟨(Pi.basisFun E ι).toMatrix b, b.toMatrix (Pi.basisFun E ι),
    Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _⟩
  have hcol (j : ι) : (Y : Matrix ι ι E).col j = b j :=
    funext fun i ↦ by simp [Y, Basis.toMatrix_apply]
  -- `T Y ∈ S`, the moved space having the Gram matrix of `V`
  have hTS : T Y ∈ S := by
    simpa only [W, gram_smul] using hgram W Y fun j ↦ by rw [hcol]; exact hb j
  -- `γ = rep (T Y) Y⁻¹` is a rational isometry, as `T (rep (T Y)) = T Y`
  have hγ : rep (T Y) * Y⁻¹ ∈ unitaryGroupOf V.gram := mem_unitaryGroupOf_iff.mpr (by
    simpa only [Units.val_mul, star_eq_conjTranspose, GeneralLinearGroup.coe_inv] using
      conjTranspose_mul_inv_mul_mul_mul_inv (isUnits_det_units _)
        (Function.invFun_eq (f := T) ⟨Y, rfl⟩).symm)
  refine ⟨V.rationalEmbedding ⟨_, hγ⟩, by rw [rationalPoints_def]; exact ⟨_, rfl⟩, ?_⟩
  obtain ⟨h₁, h₂⟩ :=
    coe_inv_rationalEmbedding_mul_mem V g (fun j ↦ by rw [hcol]; exact hb j) hγ
  rw [Set.mem_inv, Set.mem_preimage, adelicUnitaryGroup.toMatrixProd_apply, Set.mem_prod]
  refine ⟨Set.mul_subset_mul_left ?_ h₁, Set.mul_subset_mul_left ?_ h₂⟩ <;>
  exact Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ hTS)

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
