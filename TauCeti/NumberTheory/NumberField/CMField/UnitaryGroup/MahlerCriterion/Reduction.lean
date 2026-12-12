/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.MahlerCriterion
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Dilation
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum.MaxCompact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.TraceCoordinates

/-!
# Reduction to bounded height with archimedean factors of bounded norm

Let `E` be a CM field, `V` a hermitian space with an adelic frame of signs `s`, `G(s)` its adelic
unitary group, `Γ_V` its rational points and `ht_V` its height. Mahler's criterion puts the points
of bounded height in `Γ_V C` for a compact set `C`. This file removes the bound on the height, at
the cost of archimedean factors whose number is logarithmic in the height: every `g ∈ G(s)` is
`γ⁻¹ z k₁ ⋯ k_m` with `γ ∈ Γ_V`, `z` in a fixed compact set, `2^m ≤ ht_V(g)`, and each `kᵢ`
archimedean with complex matrix of operator norm at most `2` at every infinite place.

Lattice vectors whose lengths have product below `1` are orthogonal, since their pairing is an
algebraic integer that is small at every infinite place. So the lattice vectors of `V · g` of
length below `1` span a totally isotropic subspace at every infinite place, and one archimedean
element close to `1` doubles all of them at once. This halves the height, or brings it below `2`.

## Main results

* `TauCeti.FramedHermitianSpace.isCompact_setOf_finitePart_eq_one_and_norm_archMatrixAt_le`: the
  archimedean points whose matrices have operator norm at most `R` form a compact set.
* `TauCeti.FramedHermitianSpace.exists_archCoords_smul_inv_eq_two_smul`: one archimedean point
  doubles all lattice vectors of length below `1`.
* `TauCeti.FramedHermitianSpace.exists_height_mul_inv_le_max`: one archimedean point of norm at
  most `2` brings the height to at most `max (ht_V(g) / 2) 2`.
* `TauCeti.FramedHermitianSpace.exists_isCompact_forall_exists_rationalPoints_mul_mul_inv_mem`:
  the reduction of every point to a compact set.

## Attribution

Ported from `New.Space.exists_height_mul_inv_le_max` and
`New.Space.exists_reduction_norm_le_height` in `src/Lib/Weil/DualPair/ThetaLiftConvergence.lean`
of leanprover-community/riemann-hypothesis at `bc0e48a9c6`
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, descended from
https://github.com/lsernau/grh-lean).
-/

public section

noncomputable section

open Matrix NumberField
open scoped Matrix.Norms.L2Operator

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-! ### Archimedean points of bounded norm -/

variable (E s) in
/-- The archimedean points of `G(s)`, those with finite component `1`, whose complex matrix has
operator norm at most `R` at every infinite place form a compact set. -/
theorem isCompact_setOf_finitePart_eq_one_and_norm_archMatrixAt_le (R : ℝ) :
    IsCompact {k : adelicUnitaryGroup E s | adelicUnitaryGroup.finitePart E s k = 1 ∧
      ∀ w, ‖adelicUnitaryGroup.archMatrixAt w k‖ ≤ R} := by
  let e := (adelicUnitaryGroup.prodEquiv E s).toHomeomorph.trans
    ((infiniteAdelicUnitaryGroup.placeEquiv E s).toHomeomorph.prodCongr (Homeomorph.refl _))
  have hset : {k : adelicUnitaryGroup E s | adelicUnitaryGroup.finitePart E s k = 1 ∧
      ∀ w, ‖adelicUnitaryGroup.archMatrixAt w k‖ ≤ R} =
      e ⁻¹' ((Set.univ.pi fun _ ↦
        {u : unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) |
          ‖((u : GL ι ℂ) : Matrix ι ι ℂ)‖ ≤ R}) ×ˢ {(1 : finiteAdelicUnitaryGroup E ι)}) := by
    ext k
    simp [e, adelicUnitaryGroup.archMatrixAt_eq_coe_proj_infinitePart, and_comm]
  rw [hset, e.isCompact_preimage]
  exact (isCompact_univ_pi fun _ ↦ unitaryGroupOf.isCompact_setOf_norm_le
    (isUnit_diagonal_intCast_units s) R).prod isCompact_singleton

/-! ### One step of reduction -/

/-- The coordinates at `w` of the lattice vectors of `W` of length below `1`, as the columns of a
matrix. -/
private abbrev shortMatrix (W : FramedHermitianSpace E s) (w : InfinitePlace E) :
    Matrix ι {y : ι → E // y ∈ W.lattice ∧ W.vectorLength y < 1} ℂ :=
  fun i y ↦ W.archCoords y (i, w)

/-- The columns of `shortMatrix W w` span a totally isotropic subspace for the form `diag(s)`. -/
private theorem shortMatrix_isotropic (W : FramedHermitianSpace E s) (w : InfinitePlace E) :
    (shortMatrix W w)ᴴ * diagonal (fun i ↦ ((s i : ℤ) : ℂ)) * shortMatrix W w = 0 := by
  ext ⟨y', hy'⟩ ⟨y, hy⟩
  have h0 := W.gramForm_eq_zero_of_vectorLength_mul_lt_one hy.1 hy'.1
    (by nlinarith [W.vectorLength_nonneg y, W.vectorLength_nonneg y'])
  rw [gramForm_apply] at h0
  have h := W.embedding_gram_eq_inner_sign w y' y
  rw [h0, map_zero, EuclideanSpace.inner_eq_star_dotProduct] at h
  rw [Matrix.zero_apply, h, mul_mul_apply]
  simp only [dotProduct, mulVec_diagonal, PiLp.sign_apply, Units.smul_def, zsmul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [shortMatrix]; ring

/-- **Doubling the short vectors.** There is an archimedean point `k ∈ G(s)` such that the complex
matrices of `k` and of `k⁻¹` have operator norm at most `2` at every infinite place, and moving `V`
by `k⁻¹` doubles the coordinates of every lattice vector of length below `1`. -/
theorem exists_archCoords_smul_inv_eq_two_smul :
    ∃ k : adelicUnitaryGroup E s, adelicUnitaryGroup.finitePart E s k = 1 ∧
      (∀ w, ‖adelicUnitaryGroup.archMatrixAt w k‖ ≤ 2) ∧
      (∀ w, ‖adelicUnitaryGroup.archMatrixAt w k⁻¹‖ ≤ 2) ∧
      ∀ y ∈ V.lattice, V.vectorLength y < 1 →
        (MulOpposite.op k⁻¹ • V).archCoords y = (2 : ℂ) • V.archCoords y := by
  have hfin : {y : ι → E | y ∈ V.lattice ∧ V.vectorLength y < 1}.Finite :=
    (V.finite_setOf_mem_lattice_vectorLength_le 1).subset fun y hy ↦ ⟨hy.1, hy.2.le⟩
  -- The coercion of the set `hfin` is the subtype indexing the columns of `shortMatrix V w`.
  have : Finite {y : ι → E // y ∈ V.lattice ∧ V.vectorLength y < 1} := hfin.to_subtype
  have hJ : (diagonal fun i ↦ ((s i : ℤ) : ℂ)).IsHermitian := by
    simp [IsHermitian, diagonal_conjTranspose]
  have hJJ : diagonal (fun i ↦ ((s i : ℤ) : ℂ)) * diagonal (fun i ↦ ((s i : ℤ) : ℂ)) = 1 :=
    diagonal_intCast_units_mul_self s
  -- At every infinite place, an element `z w` of `U(diag s)` within `1` of the identity doubles
  -- the coordinates of all the short vectors.
  have hdil (w : InfinitePlace E) : ∃ z : unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)),
      ‖((z : GL ι ℂ) : Matrix ι ι ℂ)‖ ≤ 2 ∧
        ((z : GL ι ℂ) : Matrix ι ι ℂ) * shortMatrix V w = (2 : ℂ) • shortMatrix V w := by
    obtain ⟨z, hz, hzA, -⟩ := unitaryGroupOf.exists_norm_sub_one_le_and_conj_dilates hJ hJJ
      (shortMatrix_isotropic V w) zero_le_one 1
    refine ⟨z, ?_, by simpa [one_add_one_eq_two] using hzA⟩
    calc _ ≤ ‖((z : GL ι ℂ) : Matrix ι ι ℂ) - 1‖ + ‖(1 : Matrix ι ι ℂ)‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + 1 := add_le_add hz (IsStarProjection.one _).norm_le
      _ = 2 := one_add_one_eq_two
  choose z hz_norm hz_dil using hdil
  set k := adelicUnitaryGroup.ofInfinite E s (infiniteAdelicUnitaryGroup.ofPlaces s z)
  have hk_arch (w : InfinitePlace E) :
      adelicUnitaryGroup.archMatrixAt w k = ((z w : GL ι ℂ) : Matrix ι ι ℂ) := by
    simp [k, adelicUnitaryGroup.archMatrixAt_eq_coe_proj_infinitePart]
  refine ⟨k, by simp [k], fun w ↦ by rw [hk_arch]; exact hz_norm w, fun w ↦ ?_,
    fun y hy hy_short ↦ ?_⟩
  · simp only [k, adelicUnitaryGroup.archMatrixAt_eq_coe_proj_infinitePart, map_inv,
      adelicUnitaryGroup.infinitePart_ofInfinite, infiniteAdelicUnitaryGroup.proj_ofPlaces,
      InvMemClass.coe_inv]
    have hJu : diagonal (fun i ↦ ((s i : ℤ) : ℂ)) ∈ unitary (Matrix ι ι ℂ) := by
      rw [Unitary.mem_iff, star_eq_conjTranspose, hJ.eq, and_self]
      exact hJJ
    rw [norm_val_inv_of_mem_unitaryGroupOf hJu (z w).property]
    exact hz_norm w
  -- Moving `V · k⁻¹` back by `k` recovers `V`, so its coordinates are those of `V` moved by `z w`.
  ext ⟨i, w⟩
  have h := (MulOpposite.op k⁻¹ • V).archCoordsAt_eq_archMatrixAt_mulVec k w y
  rw [← mul_smul, ← MulOpposite.op_mul, inv_mul_cancel, MulOpposite.op_one, one_smul,
    hk_arch] at h
  rw [← archCoordsAt_apply, h]
  have hcol : (V.archCoordsAt w y).ofLp = (shortMatrix V w).col ⟨y, hy, hy_short⟩ := by
    ext j
    simp [shortMatrix, archCoordsAt_apply]
  rw [hcol, ← col_mul_eq_mulVec_col, hz_dil w, col_smul]
  simp [shortMatrix]

/-- **One step of reduction.** For `g ∈ G(s)` there is an archimedean point `k`, whose complex
matrix has operator norm at most `2` at every infinite place, with
`ht_V(g k⁻¹) ≤ max (ht_V(g) / 2) 2`. -/
theorem exists_height_mul_inv_le_max (g : adelicUnitaryGroup E s) :
    ∃ k : adelicUnitaryGroup E s, (adelicUnitaryGroup.finitePart E s k = 1 ∧
      ∀ w, ‖adelicUnitaryGroup.archMatrixAt w k‖ ≤ 2) ∧
      V.height (g * k⁻¹) ≤ max (V.height g / 2) 2 := by
  set W := MulOpposite.op g • V
  obtain ⟨k, hk_fin, hk, hk_inv, hk_dil⟩ := W.exists_archCoords_smul_inv_eq_two_smul
  refine ⟨k, ⟨hk_fin, hk⟩, ?_⟩
  set W' := MulOpposite.op k⁻¹ • W
  -- The moved space has the same lattice, as `k` is archimedean.
  have hlat : W'.lattice = W.lattice :=
    W.lattice_smul_of_mem_integralAdelicUnitaryGroup _ (by simp [hk_fin, one_mem])
  -- Short vectors double their length, and no vector loses more than half its length.
  have hmin : min (2 * W.firstMinimum) 2⁻¹ ≤ W'.firstMinimum := by
    refine W'.le_firstMinimum_iff.2 ⟨min_le_of_right_le (by norm_num), fun y hy hy_ne ↦ ?_⟩
    rw [hlat] at hy
    by_cases hy_short : W.vectorLength y < 1
    · have h2 : W'.vectorLength y = 2 * W.vectorLength y := by
        rw [vectorLength_def, vectorLength_def, hk_dil y hy hy_short, norm_smul]
        norm_num
      rw [h2]
      exact min_le_of_left_le (by linarith [W.firstMinimum_le_vectorLength hy hy_ne])
    · exact min_le_of_right_le
        (by linarith [W.vectorLength_le_mul_vectorLength_smul k⁻¹ hk_inv y])
  rw [height_def, MulOpposite.op_mul, mul_smul]
  calc W'.firstMinimum⁻¹ ≤ (min (2 * W.firstMinimum) 2⁻¹)⁻¹ :=
        inv_anti₀ (lt_min (mul_pos two_pos W.firstMinimum_pos) (by norm_num)) hmin
    _ ≤ max (V.height g / 2) 2 := by
        rcases min_choice (2 * W.firstMinimum) 2⁻¹ with h | h <;> rw [h]
        · refine le_max_of_le_left (le_of_eq ?_)
          rw [height_def, mul_inv, div_eq_mul_inv, mul_comm]
        · exact le_max_of_le_right (by norm_num)

/-! ### Reduction of every point -/

/-- **Reduction with a height bound.** There is a compact set `Ω ⊆ G(s)` such that every `g` has
`γ ∈ Γ_V` and a list `l` of archimedean points, each of complex matrix of operator norm at most `2`
at every infinite place, with `2 ^ l.length ≤ ht_V(g)` and `γ g (∏ l)⁻¹ ∈ Ω`. -/
theorem exists_isCompact_forall_exists_rationalPoints_mul_mul_inv_mem :
    ∃ Ω : Set (adelicUnitaryGroup E s), IsCompact Ω ∧ ∀ g : adelicUnitaryGroup E s,
      ∃ γ ∈ V.rationalPoints, ∃ l : List (adelicUnitaryGroup E s),
        (∀ k ∈ l, adelicUnitaryGroup.finitePart E s k = 1 ∧
          ∀ w, ‖adelicUnitaryGroup.archMatrixAt w k‖ ≤ 2) ∧
        2 ^ l.length ≤ V.height g ∧ γ * g * l.prod⁻¹ ∈ Ω := by
  obtain ⟨Ω, hΩ, hmahler⟩ := V.exists_isCompact_setOf_height_le_subset_rationalPoints_mul 2
  -- By induction on `m`: a point of height at most `2 ^ (m + 1)` is reduced by `m` steps.
  have hreduce (m : ℕ) : ∀ g : adelicUnitaryGroup E s, V.height g ≤ 2 ^ (m + 1) →
      ∃ γ ∈ V.rationalPoints, ∃ l : List (adelicUnitaryGroup E s), l.length = m ∧
        (∀ k ∈ l, adelicUnitaryGroup.finitePart E s k = 1 ∧
          ∀ w, ‖adelicUnitaryGroup.archMatrixAt w k‖ ≤ 2) ∧ γ * g * l.prod⁻¹ ∈ Ω := by
    induction m with
    | zero =>
      intro g hg
      obtain ⟨γ, hγ, z, hz, rfl⟩ := hmahler (by simpa using hg)
      exact ⟨γ⁻¹, inv_mem hγ, [], rfl, by simp, by simpa using hz⟩
    | succ m ih =>
      intro g hg
      obtain ⟨k, hk, hk_height⟩ := V.exists_height_mul_inv_le_max g
      obtain ⟨γ, hγ, l, rfl, hl, hmem⟩ := ih (g * k⁻¹) <| hk_height.trans <| max_le
        (by rw [pow_succ _ (m + 1)] at hg; linarith)
        (le_self_pow₀ one_le_two (Nat.succ_ne_zero _))
      refine ⟨γ, hγ, l ++ [k], by simp, ?_, ?_⟩
      · intro k' hk'
        rcases List.mem_append.1 hk' with hk' | hk'
        · exact hl k' hk'
        · rwa [List.mem_singleton.1 hk']
      · simpa [mul_assoc] using hmem
  refine ⟨Ω, hΩ, fun g ↦ ?_⟩
  obtain ⟨m, hle, hlt⟩ := exists_nat_pow_near (V.one_le_height g) one_lt_two
  obtain ⟨γ, hγ, l, rfl, hl, hmem⟩ := hreduce m g hlt.le
  exact ⟨γ, hγ, l, hl, hle, hmem⟩

end TauCeti.FramedHermitianSpace
