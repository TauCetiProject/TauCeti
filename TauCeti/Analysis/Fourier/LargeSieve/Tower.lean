/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LargeSieve.Tower.Defs
import TauCeti.Algebra.Order.BigOperators.Sum.Majorant
import TauCeti.Algebra.Order.Field.GeomSum
import TauCeti.Algebra.Order.Field.Power
import TauCeti.Geometry.Convex.ConvexSpace.WeightedSum

/-!
# The abstract large sieve for a tower

`TauCeti.LargeSieve.tower_inequality` is the abstract large-sieve inequality for a tower. Given
`1 ≤ C₁` and `1 ≤ C₄`, it provides constants `C` and `C'`, depending only on `C₁` and `C₄`, with the
following property. Let `D` be tower data of height `L + 1` satisfying `TowerBounds D C₁ C₄ jmath`,
with `1 ≤ f`, `C' ≤ D.separation` and `L * (C / D.separation) ^ f ≤ 1`. Let `V p` be vectors at
the points of the top level and `c ρ` coefficient families dominated by the top-level kernel, such
that each series `∑' p, c ρ p • V p` is summable and, on every finite set of top-level points, the
top-level Gram kernel at the empty string agrees with `⟪V q, V p⟫` on the support of the kernel
for all small enough `ε > 0`. Then `∑ ρ ∈ R, ‖∑' p, c ρ p • V p‖ ^ 2` is at most
`(1 + C * (L + 1) * (C / D.separation) ^ f) * ∏ i < L + 1, (1 + D.error (i + 1)) * jmath`.

The proof bounds the pairing of each level with its Gram kernel by those of the lower levels. The
points are lists of positive-size blocks, graded by total size. At each level the positive
semidefinite kernels are controlled on pivot cosets by a Poisson bound for unit blocks and a block
bound for larger blocks. Off-diagonal pivot pairs are controlled by the lift and lattice-sum bounds.
Iterating over the levels and letting the pivot sets grow gives the inequality.

The tower data and hypotheses are defined in `TauCeti.Analysis.Fourier.LargeSieve.Tower.Defs`.

## References

* Levent Alpöge's `Formalism.FourierDecayAlt.TC.TheoremAAfter` and
  `Formalism.FourierDecayAlt.TB.Data` in `src/Formalism/HermitianCurvature/StatementTC.lean`
  and `src/Formalism/HermitianCurvature/StatementTB.lean` at commit `40e56ba` of
  <https://github.com/leanprover-community/riemann-hypothesis>.
-/

public section

open Filter Convexity
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix Topology

namespace TauCeti.LargeSieve

open TowerData

private noncomputable def towerEmbedding {T : Type*} (S : Finset T) (i : ℕ) :
    Point S i ↪ Point T i :=
  ⟨Point.map Subtype.val, Point.map_injective Subtype.val_injective⟩

private noncomputable def towerLevel {T : Type*} (S : Finset T) (i : ℕ) : Finset (Point T i) :=
  Finset.univ.map (towerEmbedding S i)

private noncomputable def towerLevelEquiv {T : Type*} (S : Finset T) (i : ℕ) :
    Point S i ≃ towerLevel S i :=
  (Equiv.subtypeUnivEquiv Finset.mem_univ).symm.trans
    (Finset.equivMap (towerEmbedding S i) Finset.univ)

private theorem fits_of_mem_towerLevel {T : Type*} (S : Finset T) {i : ℕ} {p : Point T i}
    (hp : p ∈ towerLevel S i) : p.Fits (fun _ _ => (S : Set T)) := by
  obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp hp
  clear hp
  -- `towerEmbedding S i q` is by definition `Point.map Subtype.val q`.
  change (Point.map Subtype.val q).Fits _
  rw [Point.fits_map]
  induction q with
  | nil => exact Point.fits_nil _
  | snoc _ _ t ih => exact (Point.fits_snoc _ _ _ _).mpr ⟨ih, t.property⟩

/-- A complex number whose norm is at most `m * X a` for some index `a`, with `X ≥ 0`, has real
part at most `m * ∑ a, X a` if `0 ≤ m`, and at most `0` otherwise. -/
private theorem re_le_ite_mul_sum_of_exists {ι : Type*} [Fintype ι] {z : ℂ} {m : ℝ}
    {X : ι → ℝ} (hX : ∀ a, 0 ≤ X a) (h : ∃ a, ‖z‖ ≤ m * X a) :
    z.re ≤ (if 0 ≤ m then m else 0) * ∑ a, X a := by
  obtain ⟨a, ha⟩ := h
  refine (Complex.re_le_norm z).trans (ha.trans ?_)
  split_ifs with hm
  · exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun b _ => hX b) (Finset.mem_univ a)) hm
  · rw [zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hm) (hX a)

section FiniteTower

variable {E W : Type*} [Field E] [Fintype W] {L f : ℕ} {D : TowerData E W L f}
  {C₁ C₄ jmath ε : ℝ} (H : TowerBounds D C₁ C₄ jmath) (hε : 0 < ε)

include H hε

private theorem diagonal_nonneg {i j : ℕ} (hj : j < i) (hi : i ≤ L + 1) (w : W)
    (Y : Finset (Point Eˣ j)) (κ : Matrix Y Y ℂ) (hκ : κ.PosSemidef) (t : Eˣ) :
    0 ≤ (D.blockPairing ε hj w Y κ t t).re := by
  rw [D.re_blockPairing_eq_hadamardPairing]
  exact Matrix.hadamardPairing_nonneg ((H.gram_posSemidef ε hε i hi w).submatrix _) hκ
    (D.weight_pos w).le

private theorem periodic_diagonal_le {i j : ℕ} (hj : j < i) (hi : i ≤ L + 1) (w : W)
    (Y : Finset (Point Eˣ j)) (S : Finset Eˣ) (J : Eˣ → Matrix Y Y ℂ)
    (F : Matrix Y Y ℂ →ₗ[ℝ] ℝ) (hF : ∀ A, A.PosSemidef → 0 ≤ F A)
    (hJ : ∀ t ∈ S, (J t - D.slice hj Y t).PosSemidef)
    (hper : ∀ t ∈ S, ∀ u ∈ S,
      QuotientAddGroup.mk (s := D.lattice (j + 1) (i - j)) (t : E) =
      QuotientAddGroup.mk (u : E) → J t = J u)
    (hsum : ∀ T ⊆ S, Set.InjOn
      (fun t : Eˣ => QuotientAddGroup.mk (s := D.lattice (j + 1) (i - j)) (t : E))
      (T : Set Eˣ) →
      (((1 + D.error i : ℝ) : ℂ) • ((D.kernel j).submatrix (↑) (↑) : Matrix Y Y ℂ) -
        ∑ t ∈ T, J t).PosSemidef)
    (hcoset : ∀ (κ : Matrix Y Y ℂ), κ.PosSemidef → ∀ a,
      ∑ t ∈ cosetPivots (D.lattice (j + 1) (i - j)) S a,
        (D.blockPairing ε hj w Y κ t t).re ≤ F κ) :
    ∑ t ∈ S, (D.blockPairing ε hj w Y (D.slice hj Y t) t t).re ≤
      (1 + D.error i) * F ((D.kernel j).submatrix (↑) (↑)) := by
  classical
  -- Choose one representative `r a ∈ S` of each coset `a` met by `S`; these representatives
  -- are pairwise in distinct cosets, so `hsum` applies to them.
  let cls (t : Eˣ) := QuotientAddGroup.mk (s := D.lattice (j + 1) (i - j)) (t : E)
  let A := S.image cls
  have hrep (a) : ∃ r : Eˣ, a ∈ A → r ∈ S ∧ cls r = a := by
    by_cases ha : a ∈ A
    · obtain ⟨t, ht, he⟩ := Finset.mem_image.mp ha
      exact ⟨t, fun _ => ⟨ht, he⟩⟩
    · exact ⟨1, fun ha' => (ha ha').elim⟩
  choose r hr using hrep
  have hr_inj : Set.InjOn r (A : Set _) := by
    intro a ha b hb hab
    simpa [(hr a ha).2, (hr b hb).2] using congrArg cls hab
  have hsub : A.image r ⊆ S := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    exact (hr a ha).1
  have hcls : Set.InjOn cls (A.image r : Set Eˣ) := by
    intro t ht u hu he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu
    exact congrArg r ((hr a ha).2 ▸ (hr b hb).2 ▸ he)
  -- Replace each slice by its periodic majorant `J t`, which is monotone for the pairing.
  have hjpos (t : Eˣ) (ht : t ∈ S) : (J t).PosSemidef := by
    simpa only [sub_add_cancel] using (hJ t ht).add (H.slice_posSemidef hj hi Y t)
  have hmono (t : Eˣ) (ht : t ∈ S) :
      (D.blockPairing ε hj w Y (D.slice hj Y t) t t).re ≤
        (D.blockPairing ε hj w Y (J t) t t).re := by
    simp only [D.re_blockPairing_eq_hadamardPairing]
    exact Matrix.hadamardPairing_mono ((H.gram_posSemidef ε hε i hi w).submatrix _) (hJ t ht)
      (D.weight_pos w).le
  apply (Finset.sum_le_sum hmono).trans
  calc
    -- Split the sum over `S` by coset.
    ∑ t ∈ S, (D.blockPairing ε hj w Y (J t) t t).re =
        ∑ a ∈ A, ∑ t ∈ cosetPivots (D.lattice (j + 1) (i - j)) S a,
          (D.blockPairing ε hj w Y (J t) t t).re :=
      by
        simp only [cosetPivots_eq_filter]
        exact (Finset.sum_fiberwise_of_maps_to (fun t ht => Finset.mem_image_of_mem cls ht) _).symm
    -- On each coset `J` is constant, so `hcoset` bounds the coset sum by `F (J (r a))`.
    _ ≤ ∑ a ∈ A, F (J (r a)) := by
      apply Finset.sum_le_sum
      intro a ha
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun t ht => ?_))
        (hcoset _ (hjpos _ (hr a ha).1) a)
      have ht' : t ∈ S ∧ cls t = a := mem_cosetPivots.mp ht
      rw [hper t ht'.1 (r a) (hr a ha).1 (ht'.2.trans (hr a ha).2.symm)]
    _ = F (∑ t ∈ A.image r, J t) := by rw [map_sum, Finset.sum_image hr_inj]
    -- Applying `hF` to the positive semidefinite matrix that `hsum` gives for the
    -- representatives closes the bound.
    _ ≤ _ := by
      have h := hF _ (hsum _ hsub hcls)
      have hsmul : ((1 + D.error i : ℝ) : ℂ) • ((D.kernel j).submatrix (↑) (↑) : Matrix Y Y ℂ) =
          (1 + D.error i) • (D.kernel j).submatrix (↑) (↑) := by
        ext p q
        simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
      rw [hsmul, map_sub, map_smul, smul_eq_mul, sub_nonneg] at h
      exact h

private noncomputable def pairingLinear {j : ℕ} (w : W) (Y : Finset (Point Eˣ j)) :
    Matrix Y Y ℂ →ₗ[ℝ] ℝ :=
  Matrix.hadamardPairingLinear ((D.gram ε j w).submatrix (↑) (↑)) (D.weight w)

private noncomputable def averagePair {j : ℕ} (Y : Finset (Point Eˣ j)) (P : StdSimplex ℝ W) :
    Matrix Y Y ℂ →ₗ[ℝ] ℝ :=
  ∑ u, P.weights u • pairingLinear (D := D) (ε := ε) u Y

omit H hε in
private theorem averagePair_apply {j : ℕ} (Y : Finset (Point Eˣ j)) (P : StdSimplex ℝ W)
    (κ : Matrix Y Y ℂ) :
    averagePair (D := D) (ε := ε) Y P κ = ∑ u, P.weights u * D.pairing ε u Y κ := by
  simp [averagePair, pairingLinear, Matrix.hadamardPairingLinear_apply,
    pairing_eq_hadamardPairing]

private theorem averagePair_nonneg {j : ℕ} (hj : j ≤ L + 1)
    (Y : Finset (Point Eˣ j)) (P : StdSimplex ℝ W) (κ : Matrix Y Y ℂ) (hκ : κ.PosSemidef) :
    0 ≤ averagePair (D := D) (ε := ε) Y P κ := by
  rw [averagePair_apply]
  exact Finset.sum_nonneg fun u _ =>
    mul_nonneg (P.weights_nonneg u)
      (D.pairing_nonneg ((H.gram_posSemidef ε hε _ hj u).submatrix _) hκ)

private noncomputable def blockLoss {E W : Type*} [Field E] {L f : ℕ}
    (D : TowerData E W L f) (C₄ : ℝ) (i j : ℕ) : ℝ :=
  C₄ ^ (f * (i - j)) * ∏ k ∈ Finset.Ico 1 (i - j), D.volume (j + 1) k

omit hε in
private theorem blockLoss_nonneg (h₄ : 1 ≤ C₄) {i j : ℕ} (hi : i ≤ L + 1) :
    0 ≤ blockLoss D C₄ i j := by
  unfold blockLoss
  refine mul_nonneg (pow_nonneg (by linarith) _) (Finset.prod_nonneg fun k hk => ?_)
  have hk' := Finset.mem_Ico.mp hk
  exact (H.volume_mem (j + 1) k (by omega) hk'.1 (by omega)).1

private theorem coset_unit_bound {j : ℕ} (hi : j + 1 ≤ L + 1) (w : W)
    (Y : Finset (Point Eˣ j)) (S : Finset Eˣ) (M : ℝ)
    (hbudget : D.letters w + D.exponent ≤ 4 * D.exponent * (L + 1))
    (hM : ∀ u, D.letters u ≤ D.letters w + D.exponent →
      D.pairing ε u Y ((D.kernel j).submatrix (↑) (↑)) ≤ M) :
    ∃ F : Matrix Y Y ℂ →ₗ[ℝ] ℝ, (∀ κ, κ.PosSemidef → 0 ≤ F κ) ∧
      (∀ κ, κ.PosSemidef → ∀ a : E ⧸ D.lattice (j + 1) 1,
        ∑ t ∈ cosetPivots (D.lattice (j + 1) 1) S a,
          (D.blockPairing ε (Nat.lt_succ_self j) w Y κ t t).re ≤ F κ) ∧
      F ((D.kernel j).submatrix (↑) (↑)) ≤ (1 + (2 : ℝ) ^ f * D.latticeError C₁) * M := by
  obtain ⟨P, hP, hwave⟩ := H.wave ε hε (j + 1) (by omega) hi w hbudget
  let F := pairingLinear (D := D) (ε := ε) w Y + D.latticeError C₁ •
    ∑ a, averagePair (D := D) (ε := ε) Y (P a)
  have hF (κ : Matrix Y Y ℂ) :
      F κ = D.pairing ε w Y κ +
        D.latticeError C₁ * ∑ a, averagePair (D := D) (ε := ε) Y (P a) κ := by
    simp [F, pairingLinear, Matrix.hadamardPairingLinear_apply, pairing_eq_hadamardPairing]
  have hδ := H.latticeError_nonneg
  have hj : j ≤ L + 1 := by omega
  refine ⟨F, fun κ hκ => ?_, fun κ hκ a => ?_, ?_⟩
  · rw [hF]
    exact add_nonneg (D.pairing_nonneg ((H.gram_posSemidef ε hε _ hj w).submatrix _) hκ)
      (mul_nonneg hδ (Finset.sum_nonneg fun a _ => averagePair_nonneg H hε hj Y (P a) κ hκ))
  · obtain ⟨hzero, hfreq⟩ := hwave Y κ hκ
    have hall (Z : Finset E) (hZ : ∀ x ∈ Z, x ∈ D.dualLattice (j + 1) ∧ x ≠ 0) :
        ∑ x ∈ Z, ‖D.frequency ε (j + 1) w Y κ x‖ ≤
          D.latticeError C₁ * ∑ a, averagePair (D := D) (ε := ε) Y (P a) κ := by
      apply Finset.sum_le_mul_sum_of_forall_exists_le_mul Z _ (D.majorant (D.waveScale (j + 1))) _ _
        (fun a => averagePair_nonneg H hε hj Y (P a) κ hκ)
      · intro x hx
        simpa only [averagePair_apply] using hfreq x (hZ x hx).1 (hZ x hx).2
      · exact fun T hT => H.wave_sum (j + 1) (by omega) hi T fun x hx => hZ x (hT hx)
    have hp := H.poisson ε hε j hi w Y κ hκ _ hall S a
    rw [hF]
    rw [hzero, Complex.norm_real,
      Real.norm_of_nonneg (D.pairing_nonneg ((H.gram_posSemidef ε hε _ hj w).submatrix _) hκ)] at hp
    exact hp
  · rw [hF, add_mul, one_mul, mul_assoc, mul_left_comm ((2 : ℝ) ^ f)]
    refine add_le_add (hM w (by omega)) (mul_le_mul_of_nonneg_left ?_ hδ)
    calc
      (∑ a, averagePair (D := D) (ε := ε) Y (P a) ((D.kernel j).submatrix (↑) (↑))) ≤
          ∑ _ : Fin (2 ^ f), M := by
        apply Finset.sum_le_sum
        intro a _
        rw [averagePair_apply]
        exact StdSimplex.sum_weights_mul_le _ _ M
          (fun u hu => hM u (le_of_not_gt fun h => hu (D.stringBudget_iff.mp (hP a) u h)))
      _ = (2 : ℝ) ^ f * M := by simp

private theorem coset_block_bound (h₄ : 1 ≤ C₄) {i j : ℕ} (hj : j < i) (hi : i ≤ L + 1)
    (hs : 2 ≤ i - j) (w : W) (Y : Finset (Point Eˣ j)) (S : Finset Eˣ) (M : ℝ)
    (hbudget : D.letters w + (i - j + 1) * D.exponent ≤ 4 * D.exponent * (L + 1))
    (hM : ∀ u, D.letters u ≤ D.letters w + (i - j + 1) * D.exponent →
      D.pairing ε u Y ((D.kernel j).submatrix (↑) (↑)) ≤ M) :
    ∃ F : Matrix Y Y ℂ →ₗ[ℝ] ℝ, (∀ κ, κ.PosSemidef → 0 ≤ F κ) ∧
      (∀ κ, κ.PosSemidef → ∀ a,
        ∑ t ∈ cosetPivots (D.lattice (j + 1) (i - j)) S a,
          (D.blockPairing ε hj w Y κ t t).re ≤ F κ) ∧
      F ((D.kernel j).submatrix (↑) (↑)) ≤ blockLoss D C₄ i j * M := by
  obtain ⟨P, hP, hblock⟩ := H.block ε hε hj hi hs w hbudget Y
  let F := blockLoss D C₄ i j • averagePair (D := D) (ε := ε) Y P
  have hF (κ : Matrix Y Y ℂ) : F κ =
      blockLoss D C₄ i j * ∑ u, P.weights u * D.pairing ε u Y κ := by
    simp only [F, LinearMap.smul_apply, smul_eq_mul, averagePair_apply]
  have hB := blockLoss_nonneg H h₄ (j := j) hi
  refine ⟨F, fun κ hκ => ?_, fun κ hκ a => ?_, ?_⟩
  · exact mul_nonneg hB (averagePair_nonneg H hε (by omega) Y P _ hκ)
  · rw [hF]
    exact hblock κ hκ S a
  · rw [hF]
    exact mul_le_mul_of_nonneg_left (StdSimplex.sum_weights_mul_le _ _ M
      (fun u hu => hM u (le_of_not_gt fun h => hu (D.stringBudget_iff.mp hP u h)))) hB

private theorem block_total_le {i j : ℕ} (hj : j < i) (hi : i ≤ L + 1) (w : W)
    (Y : Finset (Point Eˣ j)) (S : Finset Eˣ) (A : ℝ) (hA : 0 ≤ A)
    (hdiag : ∀ u, D.letters u ≤ D.letters w + D.exponent →
      ∑ t ∈ S, (D.blockPairing ε hj u Y (D.slice hj Y t) t t).re ≤ A) :
    (∑ t : S, ∑ u : S,
        (D.blockPairing ε hj w Y ((D.blockKernel hj Y S).submatrix
          (fun p => (p, t)) (fun q => (q, u))) t u).re) ≤
      (1 + (3 : ℝ) ^ f * D.latticeError C₁) * A := by
  classical
  -- `N v t u` is the block pairing of the string `v` between the final pivots `t` and `u`, and
  -- `d v t` is its real diagonal; the diagonal sums are at most `A` by `hdiag`.
  let N (v : W) (t u : S) : ℂ :=
    D.blockPairing ε hj v Y ((D.blockKernel hj Y S).submatrix
      (fun p => (p, t)) (fun q => (q, u))) t u
  let d (v : W) (t : S) : ℝ := (N v t t).re
  have hslice_eq (t : S) : (D.blockKernel hj Y S).submatrix (fun p => (p, t)) (fun q => (q, t)) =
      D.slice hj Y t := by
    ext p q
    rw [Matrix.submatrix_apply, blockKernel_apply, slice_apply]
  -- The diagonal entry `N v t t` is the pairing with the slice at `t`.
  have hd_eq (v : W) (t : S) : d v t = (D.blockPairing ε hj v Y (D.slice hj Y t) t t).re := by
    simp only [d, N, hslice_eq]
  have hd (v : W) (t : S) : 0 ≤ d v t := by
    rw [hd_eq]
    exact diagonal_nonneg H hε hj hi v Y _ (H.slice_posSemidef hj hi Y t) t
  have hdA (v : W) (hv : D.letters v ≤ D.letters w + D.exponent) : ∑ t, d v t ≤ A := by
    -- Identify the diagonal blocks with slices as in `hd`.
    simp only [hd_eq]
    rw [Finset.sum_coe_sort (f := fun t => (D.blockPairing ε hj v Y (D.slice hj Y t) t t).re)]
    exact hdiag v hv
  have hδ := H.latticeError_nonneg
  have hzero (t u : S) (htu : t ≠ u)
      (hs : ¬ ((i ≠ L + 1 ∨ i - j ≠ 1) ∧
        (↑t.val⁻¹ : E) - (↑u.val⁻¹ : E) ∈ D.supportLattice (j + 1) (i - j))) :
      N w t u = 0 := by
    have h (p q : Y) : D.kernel i (.snoc p hj t) (.snoc q hj u) = 0 := by
      by_contra h'
      exact hs (H.support hj hi p q t u (Subtype.coe_injective.ne htu) h')
    simp [N, blockPairing_def, blockKernel_apply, h]
  by_cases htop : i ≠ L + 1 ∨ i - j ≠ 1
  · -- Away from the top-level unit blocks, bound each off-diagonal entry by the lift bound with
    -- the truncated lift majorant `K`, whose row and column sums are lattice sums.
    obtain ⟨P, hP, hLift⟩ := H.lift ε hε hj hi htop w Y
    have hκ : (D.blockKernel hj Y S).PosSemidef := by
      rw [blockKernel_eq_submatrix]
      exact (H.kernel_posSemidef i hi).submatrix (fun p : Y × S => Point.snoc p.1.val hj p.2.val)
    let G (e : W × W → W) (t : S) := ∑ a, ∑ b, (P a).weights b * (d (e b) t / 2)
    have hd' (b : W × W) (t u : S) : 0 ≤ (d b.1 t + d b.2 u) / 2 :=
      div_nonneg (add_nonneg (hd b.1 t) (hd b.2 u)) (by norm_num)
    have hG (e : W × W → W) (t : S) : 0 ≤ G e t :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg ((P a).weights_nonneg b) (div_nonneg (hd (e b) t) (by norm_num))
    let inv (t : S) : E := (↑t.val⁻¹ : E)
    have hinv : Function.Injective inv :=
      Units.val_injective.comp (inv_injective.comp Subtype.val_injective)
    let m := D.majorant (D.liftScale (j + 1) (i - j))
    let p (x : E) := x ∈ D.supportLattice (j + 1) (i - j) ∧ x ≠ 0
    let K (t u : S) := if p (inv t - inv u) ∧ 0 ≤ m (inv t - inv u) then m (inv t - inv u) else 0
    have hK (t u : S) : 0 ≤ K t u := by
      unfold K
      split
      · exact ‹p _ ∧ 0 ≤ m _›.2
      · exact le_rfl
    have hrow (t : S) : ∑ u, K t u ≤ D.latticeError C₁ :=
      Fintype.sum_ite_le_of_injective (fun u => inv t - inv u)
        (fun _ _ h => hinv (sub_right_inj.mp h)) (fun x => p x ∧ 0 ≤ m x) m _
        (fun S hS => H.lift_sum hj hi htop S (fun x hx => (hS x hx).1))
    have hcol (u : S) : ∑ t, K t u ≤ D.latticeError C₁ :=
      Fintype.sum_ite_le_of_injective (fun t => inv t - inv u)
        (fun _ _ h => hinv (sub_left_inj.mp h)) (fun x => p x ∧ 0 ≤ m x) m _
        (fun S hS => H.lift_sum hj hi htop S (fun x hx => (hS x hx).1))
    -- The diagonal entries are the diagonal pairings; an off-diagonal entry vanishes off the
    -- support lattice and is otherwise at most `K t u` times the averaged diagonal pairings.
    have hentry (t u : S) :
        (N w t u).re ≤ (if t = u then d w t else 0) + K t u * (G Prod.fst t + G Prod.snd u) := by
      by_cases he : t = u
      · subst u
        simp [K, p, d]
      · simp only [he, ite_false, zero_add]
        by_cases hp : p (inv t - inv u)
        · have hlift := hLift S _ hκ t u he
          -- Fold the local abbreviations `N`, `m`, `inv` and `d` into the lift bound.
          change ∃ a, ‖N w t u‖ ≤ m (inv t - inv u) *
            ∑ v, (P a).weights v * ((d v.1 t + d v.2 u) / 2) at hlift
          refine (re_le_ite_mul_sum_of_exists (fun a => Finset.sum_nonneg fun b _ =>
            mul_nonneg ((P a).weights_nonneg b) (hd' b t u)) hlift).trans_eq ?_
          simp only [K, G, hp, true_and, ← Finset.sum_add_distrib, ← mul_add, ← add_div]
        · have hz := hzero t u he (fun h => hp ⟨h.2, sub_ne_zero.mpr (hinv.ne he)⟩)
          rw [hz, Complex.zero_re]
          exact mul_nonneg (hK t u) (add_nonneg (hG _ t) (hG _ u))
    -- The averaged diagonal pairings sum to at most `3 ^ f * (A / 2)`.
    have hgA (e : W × W → W)
        (he : ∀ b, D.letters (e b) ≤ max (D.letters b.1) (D.letters b.2)) :
        ∑ t, G e t ≤ (3 : ℝ) ^ f * (A / 2) := by
      unfold G
      rw [Finset.sum_comm]
      have hcard : (∑ _ : Fin (3 ^ f), A / 2) = (3 : ℝ) ^ f * (A / 2) := by simp
      refine (Finset.sum_le_sum (g := fun _ : Fin (3 ^ f) => A / 2) fun a _ => ?_).trans_eq hcard
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← Finset.sum_div]
      apply StdSimplex.sum_weights_mul_le
      intro b hb
      have hb' : max (D.letters b.1) (D.letters b.2) ≤ D.letters w + D.exponent :=
        le_of_not_gt fun h => hb (D.pairBudget_iff.mp (hP a) b h)
      exact div_le_div_of_nonneg_right (hdA (e b) ((he b).trans hb')) (by norm_num)
    -- Combine: the diagonal contributes at most `A`, and the Schur-type bound for `K` with the
    -- averaged diagonal pairings contributes at most `3 ^ f * latticeError * A`.
    have hmass := Finset.sum_sum_mul_add_le_of_sum_le Finset.univ Finset.univ K (G Prod.fst)
      (G Prod.snd) _ (fun t _ => hG _ t) (fun u _ => hG _ u) (fun t _ => hrow t) (fun u _ => hcol u)
    -- The pairing of the block kernel is by definition the double sum of the entries of `N w`.
    change (∑ t, ∑ u, (N w t u).re) ≤ _
    refine (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun u _ => hentry t u).trans ?_
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hleft := hgA Prod.fst (fun _ => le_max_left _ _)
    have hright := hgA Prod.snd (fun _ => le_max_right _ _)
    have herror := hmass.trans (mul_le_mul_of_nonneg_left (add_le_add hleft hright) hδ)
    nlinarith [hdA w (by omega)]
  · -- The pairing of the block kernel is by definition the double sum of the entries of `N w`.
    change (∑ t, ∑ u, (N w t u).re) ≤ _
    have heq (t u : S) : (N w t u).re = if t = u then d w t else 0 := by
      split_ifs with he
      · subst u
        rfl
      · rw [hzero t u he (fun h => htop h.1), Complex.zero_re]
    simp only [heq, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact (hdA w (by omega)).trans
      (le_mul_of_one_le_left hA (le_add_of_nonneg_right (by positivity)))

end FiniteTower

private noncomputable def towerSplit {T : Type*} (S : Finset T) (i : ℕ) :
    towerLevel S (i + 1) ≃ Σ j : Fin (i + 1), towerLevel S j × S :=
  (towerLevelEquiv S (i + 1)).symm.trans <| (Point.equivLast i).trans <|
    Equiv.sigmaCongrRight fun j => (towerLevelEquiv S j).prodCongr (Equiv.refl _)

private theorem towerLevelEquiv_val {T : Type*} (S : Finset T) (i : ℕ) (p : Point S i) :
    (towerLevelEquiv S i p).val = Point.map Subtype.val p := rfl

private theorem towerSplit_val {T : Type*} (S : Finset T) (i : ℕ) (j : Fin (i + 1))
    (p : towerLevel S j) (t : S) :
    ((towerSplit S i).symm ⟨j, p, t⟩).val = Point.snoc p.val j.isLt t.val := by
  -- By definition `(towerSplit S i).symm` reassembles the point with `towerLevelEquiv`.
  have h : (towerSplit S i).symm ⟨j, p, t⟩ = towerLevelEquiv S (i + 1)
      ((Point.equivLast i).symm ⟨j, (towerLevelEquiv S j).symm p, t⟩) := rfl
  rw [h, towerLevelEquiv_val, Point.equivLast_symm_apply, Point.map_snoc]
  congr 1
  exact congrArg Subtype.val ((towerLevelEquiv S j).apply_symm_apply p)

section Iterate

variable {E W : Type*} [Field E] [Fintype W] {L f : ℕ} {D : TowerData E W L f}
  {C₁ C₄ jmath ε : ℝ} (H : TowerBounds D C₁ C₄ jmath) (hε : 0 < ε)

private noncomputable def energy (D : TowerData E W L f) (ε : ℝ) (S : Finset Eˣ)
    (i : ℕ) (w : W) : ℝ :=
  D.pairing ε w (towerLevel S i) ((D.kernel i).submatrix (↑) (↑))

private noncomputable def levelLoss (D : TowerData E W L f) (C₁ C₄ : ℝ) (i j : ℕ) : ℝ :=
  if i - j = 1 then 1 + (2 : ℝ) ^ f * D.latticeError C₁ else blockLoss D C₄ i j

include H in
private theorem levelLoss_nonneg (h₄ : 1 ≤ C₄) {i j : ℕ} (hi : i ≤ L + 1) :
    0 ≤ levelLoss D C₁ C₄ i j := by
  unfold levelLoss
  split
  · have := H.latticeError_nonneg
    positivity
  · exact blockLoss_nonneg H h₄ hi

private theorem advance_budget {i j K L a : ℕ} (hj : j < i) (hi : i ≤ L + 1)
    (ha : a ≤ 4 * K * (L + 1 - i)) :
    a + K + (i - j + 1) * K ≤ 4 * K * (L + 1 - j) := by
  calc
    _ ≤ 4 * K * (L + 1 - i) + K + (i - j + 1) * K :=
      Nat.add_le_add_right (Nat.add_le_add_right ha _) _
    _ = (4 * (L + 1 - i) + (i - j + 2)) * K := by ring
    _ ≤ (4 * (L + 1 - j)) * K := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

include H hε in
private theorem finite_layer (h₄ : 1 ≤ C₄) {i : ℕ} (hi : i + 1 ≤ L + 1)
    (S : Finset Eˣ) (w : W) (hw : D.letters w ≤ 4 * D.exponent * (L + 1 - (i + 1)))
    (M : ℕ → ℝ) (hM₀ : ∀ j ≤ i, 0 ≤ M j)
    (hM : ∀ j ≤ i, ∀ u, D.letters u ≤ 4 * D.exponent * (L + 1 - j) →
      energy D ε S j u ≤ M j) :
    √(energy D ε S (i + 1) w) ≤ ∑ j : Fin (i + 1),
      √((1 + (3 : ℝ) ^ f * D.latticeError C₁) *
        ((1 + D.error (i + 1)) * (levelLoss D C₁ C₄ (i + 1) j * M j))) := by
  classical
  let Yi := towerLevel S (i + 1)
  let G : Matrix Yi Yi ℂ := (D.gram ε (i + 1) w).submatrix (↑) (↑)
  let K : Matrix Yi Yi ℂ := (D.kernel (i + 1)).submatrix (↑) (↑)
  -- Split the level-`i + 1` pairing along `towerSplit` into one square-root term per prefix
  -- level `j ≤ i`, and bound the terms one level at a time.
  have hsplit := Matrix.sqrt_hadamardPairing_le_sum (towerSplit S i)
    ((H.gram_posSemidef ε hε (i + 1) hi w).submatrix (↑))
    ((H.kernel_posSemidef (i + 1) hi).submatrix (↑)) (D.weight w)
  -- Fold the restricted kernels into their local names `G` and `K`.
  rw [energy, pairing_eq_hadamardPairing]
  change √(Matrix.hadamardPairing G K (D.weight w)) ≤ _ at hsplit ⊢
  apply hsplit.trans
  apply Finset.sum_le_sum
  intro j _
  apply Real.sqrt_le_sqrt
  let Y := towerLevel S j
  -- The level-`j` term is a double sum over `t u : S` of block pairings of `blockKernel`.
  have hrewrite :
      Matrix.hadamardPairing (G.submatrix (fun b : Y × S => (towerSplit S i).symm ⟨j, b⟩)
          (fun b => (towerSplit S i).symm ⟨j, b⟩))
        (K.submatrix (fun b : Y × S => (towerSplit S i).symm ⟨j, b⟩)
          (fun b => (towerSplit S i).symm ⟨j, b⟩)) (D.weight w) =
      ∑ t : S, ∑ u : S, (D.blockPairing ε j.isLt w Y
        ((D.blockKernel j.isLt Y S).submatrix (fun p => (p, t)) (fun q => (q, u))) t u).re := by
    have heq (M : Matrix (Point Eˣ (i + 1)) (Point Eˣ (i + 1)) ℂ)
        (p q : Y × S) :
        (M.submatrix (↑) (↑) : Matrix Yi Yi ℂ).submatrix
          (fun b : Y × S => (towerSplit S i).symm ⟨j, b⟩)
          (fun b : Y × S => (towerSplit S i).symm ⟨j, b⟩) p q =
        M (Point.snoc p.1.val j.isLt p.2.val) (Point.snoc q.1.val j.isLt q.2.val) := by
      rcases p with ⟨p, t⟩
      rcases q with ⟨q, u⟩
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply, towerSplit_val, towerSplit_val]
    simp only [G, K, Matrix.hadamardPairing_def, RCLike.re_to_complex, heq, blockPairing_def,
      blockKernel_apply, Matrix.submatrix_apply,
      Fintype.sum_prod_type_right, Complex.div_ofReal_re, Complex.re_sum,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
  rw [hrewrite]
  -- Reduce, via `block_total_le` and the periodic majorants of `H.periodic`, to a bound on the
  -- diagonal block sums for each admissible word `u`.
  obtain ⟨Th, hTh⟩ := H.periodic fun _ _ => S
  obtain ⟨hJ, hper, hsum⟩ := hTh j.isLt hi Y (fun p hp => fits_of_mem_towerLevel S hp)
  have he : 0 ≤ 1 + D.error (i + 1) := by linarith [H.error_nonneg (i + 1)]
  have hb (u : W) (hu : D.letters u ≤ D.letters w + D.exponent) :
      D.letters u + (i + 1 - j + 1) * D.exponent ≤ 4 * D.exponent * (L + 1 - j) :=
    (Nat.add_le_add_right hu _).trans (advance_budget j.isLt hi hw)
  have hc := levelLoss_nonneg H h₄ (j := j) hi
  refine block_total_le H hε j.isLt hi w Y S _ (mul_nonneg he (mul_nonneg hc (hM₀ j (by omega))))
    (fun u hu => ?_)
  have hspan : 4 * D.exponent * (L + 1 - j) ≤ 4 * D.exponent * (L + 1) :=
    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  -- Unit blocks (`j = i`) use `coset_unit_bound`; larger blocks use `coset_block_bound`.
  -- Both then conclude through `periodic_diagonal_le`.
  by_cases hs : i + 1 - (j : ℕ) = 1
  · have hj : j = ⟨i, Nat.lt_succ_self i⟩ := by
      apply Fin.ext
      dsimp only
      have := j.isLt
      omega
    subst j
    have hbudget := hb u hu
    dsimp only at hbudget
    have hunit : i + 1 - i = 1 := by omega
    rw [hunit] at hbudget
    have hbefore : D.letters u + D.exponent ≤ 4 * D.exponent * (L + 1 - i) := by
      norm_num at hbudget
      omega
    obtain ⟨F, hF, hcoset, hFM⟩ := coset_unit_bound H hε hi u Y S (M i)
      (hbefore.trans hspan) (fun v hv => hM i le_rfl v (hv.trans hbefore))
    -- `periodic_diagonal_le` needs the bound over `D.lattice (i + 1) (i + 1 - i)`, but `i + 1 - i`
    -- is not definitionally `1` inside the quotient type; generalising the size to `s` with
    -- `s = 1` lets `subst` transport `hcoset` across that equation.
    have hcoset' (s : ℕ) (h : s = 1) (κ : Matrix Y Y ℂ) (hκ : κ.PosSemidef)
        (a : E ⧸ D.lattice (i + 1) s) :
        ∑ t ∈ cosetPivots (D.lattice (i + 1) s) S a,
          (D.blockPairing ε (Nat.lt_succ_self i) u Y κ t t).re ≤ F κ := by
      subst s
      exact hcoset κ hκ a
    rw [levelLoss, ite_eq_left hs]
    exact (periodic_diagonal_le H hε (Nat.lt_succ_self i) hi u Y S _ F hF hJ hper hsum
      (hcoset' _ hunit)).trans (mul_le_mul_of_nonneg_left hFM he)
  · obtain ⟨F, hF, hcoset, hFM⟩ :=
      coset_block_bound H hε h₄ j.isLt hi (by have := j.isLt; omega) u Y S (M j)
        ((hb u hu).trans hspan)
        (fun v hv => hM j (by have := j.isLt; omega) v (hv.trans (hb u hu)))
    rw [levelLoss, ite_eq_right hs]
    exact (periodic_diagonal_le H hε j.isLt hi u Y S _ F hF hJ hper hsum hcoset).trans
      (mul_le_mul_of_nonneg_left hFM he)

include H in
private theorem lattice_le (h₁ : 1 ≤ C₁) (ht : 1 ≤ D.separation) {c : ℝ} (hc : 3 * C₁ ≤ c) :
    (3 : ℝ) ^ f * D.latticeError C₁ ≤ (c / D.separation) ^ f := by
  have hk : (4 : ℝ) ≤ D.exponent := by exact_mod_cast H.exponent_ge
  have hpow : D.separation ^ (-((D.exponent : ℝ) - 5 / 2)) ≤ D.separation⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  rw [latticeError_def, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ 3 * (C₁ * D.separation⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by linarith)) (by norm_num)
    _ ≤ _ := by
      rw [div_eq_mul_inv, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc (by positivity)

include H in
private theorem blockLoss_le (h₄ : 1 ≤ C₄) {i j : ℕ} (hi : i ≤ L + 1) (hs : 2 ≤ i - j)
    {c : ℝ} (hc : C₄ ≤ c) :
    blockLoss D C₄ i j ≤ (((c / D.separation) ^ f) ^ (i - j - 1)) ^ 2 := by
  have hv (k) (hk : k ∈ Finset.Ico 1 (i - j)) :=
    H.volume_mem (j + 1) k (by omega) (Finset.mem_Ico.mp hk).1
      (by have := (Finset.mem_Ico.mp hk).2; omega)
  have hmul : f * (i - j) ≤ 2 * (f * (i - j - 1)) := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold blockLoss
  calc
    _ ≤ c ^ (2 * (f * (i - j - 1))) *
        ∏ _k ∈ Finset.Ico 1 (i - j), (D.separation ^ (2 * f))⁻¹ :=
      mul_le_mul
        ((pow_le_pow_left₀ (by linarith) hc _).trans (pow_le_pow_right₀ (h₄.trans hc) hmul))
        (Finset.prod_le_prod₀ (fun k hk => (hv k hk).1) (fun k hk => (hv k hk).2))
        (Finset.prod_nonneg fun k hk => (hv k hk).1)
        (pow_nonneg (by linarith : 0 ≤ c) _)
    _ = _ := by
      rw [Finset.prod_const, Nat.card_Ico, ← inv_pow, ← pow_mul]
      simp only [← pow_mul, div_eq_mul_inv]
      rw [show 2 * (f * (i - j - 1)) = f * (i - j - 1) * 2 by ring,
        show 2 * f * (i - j - 1) = f * (i - j - 1) * 2 by ring, mul_pow]

private noncomputable def errorProduct (D : TowerData E W L f) (i : ℕ) : ℝ :=
  ∏ k ∈ Finset.range i, (1 + D.error (k + 1))

include H in
private theorem errorProduct_mono : Monotone (errorProduct D) := by
  intro i j hij
  apply Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.range_mono hij)
  · intro k _
    linarith [H.error_nonneg (k + 1)]
  · intro k _ _
    linarith [H.error_nonneg (k + 1)]

include H in
private theorem energy_zero (S : Finset Eˣ) (w : W) :
    energy D ε S 0 w = (D.gram ε 0 w .nil .nil).re / D.weight w := by
  let uniqueLevel : Unique (towerLevel S 0) :=
    ⟨⟨towerLevelEquiv S 0 .nil⟩, fun p => Subtype.ext
      ((Point.eq_nil p.val).trans (Point.eq_nil ((towerLevelEquiv S 0 .nil).val)).symm)⟩
  have hUniv : (Finset.univ : Finset (towerLevel S 0)) = {uniqueLevel.default} :=
    @Finset.univ_unique _ (inferInstance : Fintype (towerLevel S 0)) uniqueLevel
  simp only [energy, pairing_def, Matrix.submatrix_apply, hUniv, Finset.sum_singleton,
    Point.eq_nil, H.kernel_zero, one_mul]

/-- The reflected geometric sum `∑ j ≤ i, a ^ (i - j)` with ratio `0 ≤ a ≤ 1 / 2` is at most
`1 + 2 * a`. -/
private theorem sum_pow_sub_le {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (i : ℕ) :
    ∑ j : Fin (i + 1), a ^ (i - (j : ℕ)) ≤ 1 + 2 * a := by
  have hr := Finset.sum_range_reflect (fun k => a ^ k) (i + 1)
  simp only [Nat.add_sub_cancel] at hr
  rw [Fin.sum_univ_eq_sum_range (fun k => a ^ (i - k)), hr]
  exact geom_sum_le_one_add_two_mul ha ha' _

include H hε in
private theorem finite_iteration (h₁ : 1 ≤ C₁) (h₄ : 1 ≤ C₄)
    (S : Finset Eˣ) {c J : ℝ} (ht : 1 ≤ D.separation) (hc₁ : 3 * C₁ ≤ c)
    (hc₄ : C₄ ≤ c) (ha' : (c / D.separation) ^ f ≤ 1 / 2) (hJ : 0 ≤ J)
    (hzero : ∀ w, D.letters w ≤ 4 * D.exponent * (L + 1) →
      (D.gram ε 0 w .nil .nil).re / D.weight w ≤ J) :
    ∀ i ≤ L + 1, ∀ w, D.letters w ≤ 4 * D.exponent * (L + 1 - i) →
      energy D ε S i w ≤ (1 + 6 * (c / D.separation) ^ f) ^ (2 * i) * errorProduct D i * J := by
  let a := (c / D.separation) ^ f
  have hc : 0 ≤ c := by linarith
  have ha : 0 ≤ a := pow_nonneg (div_nonneg hc H.separation_pos.le) f
  have ha₁ : a ≤ 1 / 2 := ha'
  have hδ := H.latticeError_nonneg
  have hlat : (3 : ℝ) ^ f * D.latticeError C₁ ≤ a := lattice_le H h₁ ht hc₁
  have htwo : (2 : ℝ) ^ f * D.latticeError C₁ ≤ a :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) f) hδ).trans hlat
  let M (i : ℕ) := (1 + 6 * a) ^ (2 * i) * errorProduct D i * J
  have hP : ∀ j, 1 ≤ errorProduct D j := by
    intro j
    simpa [errorProduct] using errorProduct_mono H (Nat.zero_le j)
  have hM₀ (j) : 0 ≤ M j := by
    have := hP j
    dsimp [M]
    positivity
  have hMmono : Monotone M := by
    intro j i hj
    dsimp [M]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_left _ hj))
        (errorProduct_mono H hj) (by linarith [hP j]) (by positivity)) hJ
  -- Restate the goal with the local bound `M` folded in.
  change ∀ i ≤ L + 1, ∀ w, _ → energy D ε S i w ≤ M i
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn w hw
    cases n with
    | zero => simpa [M, errorProduct, energy_zero H] using hzero w hw
    | succ i =>
      -- One layer bounds `√(energy (i + 1))` by a sum over the prefix levels `j ≤ i`.
      have hstep := finite_layer H hε h₄ hn S w hw M (fun j _ => hM₀ j)
        (fun j hj u hu => ih j (by omega) (by omega) u hu)
      let B := (1 + D.error (i + 1)) * M i
      have he : 0 ≤ 1 + D.error (i + 1) := by linarith [H.error_nonneg (i + 1)]
      have hB : 0 ≤ B := mul_nonneg he (hM₀ i)
      -- The term of level `j` is at most `(1 + 2 a) √B a ^ (i - j)`, since its level loss is
      -- at most `(1 + a) (a ^ (i - j)) ^ 2` and `M` is monotone.
      have hterm (j : Fin (i + 1)) :
          √((1 + (3 : ℝ) ^ f * D.latticeError C₁) *
              ((1 + D.error (i + 1)) * (levelLoss D C₁ C₄ (i + 1) j * M j))) ≤
            ((1 + 2 * a) * √B) * a ^ (i - (j : ℕ)) := by
        have hj : (j : ℕ) ≤ i := Nat.le_of_lt_succ j.isLt
        have hl : levelLoss D C₁ C₄ (i + 1) j ≤ (1 + a) * (a ^ (i - (j : ℕ))) ^ 2 := by
          by_cases hs : i + 1 - (j : ℕ) = 1
          · rw [levelLoss, ite_eq_left hs, show i - (j : ℕ) = 0 by omega, pow_zero]
            simpa using add_le_add_left htwo 1
          · rw [levelLoss, ite_eq_right hs]
            have hh := blockLoss_le H h₄ hn (show 2 ≤ i + 1 - (j : ℕ) by omega) hc₄
            rw [show i + 1 - (j : ℕ) - 1 = i - (j : ℕ) by omega] at hh
            exact hh.trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith))
        have hl' : levelLoss D C₁ C₄ (i + 1) j * M j ≤
            ((1 + a) * (a ^ (i - (j : ℕ))) ^ 2) * M i :=
          mul_le_mul hl (hMmono hj) (hM₀ j) (by positivity)
        apply (Real.sqrt_le_left (by positivity)).mpr
        rw [mul_pow, mul_pow, Real.sq_sqrt hB]
        calc
          _ ≤ (1 + 2 * a) * ((1 + D.error (i + 1)) *
                (((1 + a) * (a ^ (i - (j : ℕ))) ^ 2) * M i)) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hl' he)
              (mul_nonneg he (mul_nonneg (levelLoss_nonneg H h₄ hn) (hM₀ j)))
              (by positivity)
          _ = ((1 + 2 * a) * (1 + a)) * (B * (a ^ (i - (j : ℕ))) ^ 2) := by
            dsimp [B]
            ring
          _ ≤ _ := by
            rw [mul_assoc ((1 + 2 * a) ^ 2)]
            exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg a]) (by positivity)
      -- Summing the geometric terms bounds the square root by `(1 + 6 a) √B`; squaring gives
      -- `M (i + 1)`.
      have hroot : √(energy D ε S (i + 1) w) ≤ (1 + 6 * a) * √B := by
        calc
          _ ≤ ∑ j : Fin (i + 1), ((1 + 2 * a) * √B) * a ^ (i - (j : ℕ)) :=
            hstep.trans (Finset.sum_le_sum fun j _ => hterm j)
          _ ≤ ((1 + 2 * a) * √B) * (1 + 2 * a) := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (sum_pow_sub_le ha ha₁ i) (by positivity)
          _ = (1 + 2 * a) ^ 2 * √B := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (by nlinarith [mul_nonneg ha (sub_nonneg.mpr ha₁)]) (Real.sqrt_nonneg _)
      calc
        _ ≤ √(energy D ε S (i + 1) w) ^ 2 := by
          rw [Real.sq_sqrt']
          exact le_max_left _ _
        _ ≤ ((1 + 6 * a) * √B) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2
        _ = M (i + 1) := by
          rw [mul_pow, Real.sq_sqrt hB]
          simp only [B, M, errorProduct, Finset.prod_range_succ, Nat.mul_succ, pow_add]
          ring

end Iterate

private theorem mem_towerLevel_iff {T : Type*} (S : Finset T) {i : ℕ} (p : Point T i) :
    p ∈ towerLevel S i ↔ p.Fits (fun _ _ => (S : Set T)) := by
  refine ⟨fits_of_mem_towerLevel S, ?_⟩
  intro hp
  induction p with
  | nil => exact Finset.mem_map.mpr ⟨.nil, Finset.mem_univ _, Point.map_nil _⟩
  | snoc h hj t ih =>
    obtain ⟨hp, ht⟩ := (Point.fits_snoc _ _ _ _).mp hp
    obtain ⟨q, -, hq⟩ := Finset.mem_map.mp (ih hp)
    exact Finset.mem_map.mpr ⟨.snoc q hj ⟨t, ht⟩, Finset.mem_univ _,
      (Point.map_snoc _ _ _ _).trans (congrArg (fun h => Point.snoc h hj t) hq)⟩

private theorem towerLevel_tendsto {T : Type*} (i : ℕ) :
    Tendsto (fun S : Finset T => towerLevel S i) atTop atTop := by
  classical
  apply tendsto_atTop_finset_of_monotone
  · intro S U hSU p hp
    exact (mem_towerLevel_iff U p).mpr
      ((fits_of_mem_towerLevel S hp).mono fun _ _ => Finset.coe_subset.mpr hSU)
  · intro p
    induction p with
    | nil => exact ⟨∅, (mem_towerLevel_iff ∅ .nil).mpr (Point.fits_nil _)⟩
    | snoc h hj t ih =>
      obtain ⟨S, hS⟩ := ih
      refine ⟨insert t S, (mem_towerLevel_iff _ _).mpr
        ((Point.fits_snoc _ _ _ _).mpr ⟨?_, Finset.mem_insert_self _ _⟩)⟩
      exact (fits_of_mem_towerLevel S hS).mono fun _ _ =>
        Finset.coe_subset.mpr (Finset.subset_insert _ _)

private theorem budget_scale {L f : ℕ} (hf : 1 ≤ f) {c θ : ℝ} (hc : 1 ≤ c)
    (hθ : 2 * (128 * c) ≤ θ) (hL : (L : ℝ) * (128 * c / θ) ^ f ≤ 1) :
    (c / θ) ^ f ≤ 1 / 2 ∧
    ((2 * (L + 1) : ℕ) : ℝ) * (6 * (c / θ) ^ f) ≤ 1 / 2 ∧
    2 * (((2 * (L + 1) : ℕ) : ℝ) * (6 * (c / θ) ^ f)) ≤
      (128 * c) * (L + 1 : ℕ) * (128 * c / θ) ^ f := by
  have hθ' : 0 < θ := by linarith
  let a := (c / θ) ^ f
  let A := (128 * c / θ) ^ f
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hA : A ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    exact (div_le_iff₀ hθ').mpr (by linarith)
  have hscale : 128 * a ≤ A := by
    dsimp [A]
    rw [mul_div_assoc, mul_pow]
    exact mul_le_mul_of_nonneg_right (by
      simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 128) hf) ha
  have hmul := mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ (L : ℝ) + 1)
  have hLA : ((L : ℝ) + 1) * A ≤ 2 := by linarith [hL, hA, add_mul (L : ℝ) 1 A]
  refine ⟨by linarith, ?_, ?_⟩
  · push_cast
    linarith only [hmul, hLA]
  · push_cast
    -- Fold the local abbreviations `a` and `A` back into the goal.
    change 2 * (2 * ((L : ℝ) + 1) * (6 * a)) ≤ 128 * c * ((L : ℝ) + 1) * A
    calc
      _ ≤ ((L : ℝ) + 1) * (128 * a) := by
        have hL₀ : 0 ≤ (L : ℝ) + 1 := by positivity
        nlinarith [mul_nonneg hL₀ ha]
      _ ≤ ((L : ℝ) + 1) * A := hmul
      _ ≤ _ := by
        rw [mul_assoc (128 * c)]
        have hcoef : 1 ≤ 128 * c := by linarith
        have hterm : 0 ≤ ((L : ℝ) + 1) * A := by positivity
        exact le_mul_of_one_le_left hterm hcoef

private theorem finite_coefficient_bound {E W F α : Type*} [Field E] [Fintype W]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] {L f : ℕ} {D : TowerData E W L f}
    {C₁ C₄ jmath c₀ B : ℝ} (H : TowerBounds D C₁ C₄ jmath)
    (h₁ : 1 ≤ C₁) (h₄ : 1 ≤ C₄) (ht : 1 ≤ D.separation)
    (hc₁ : 3 * C₁ ≤ c₀) (hc₄ : C₄ ≤ c₀) (ha' : (c₀ / D.separation) ^ f ≤ 1 / 2)
    (hB : (1 + 6 * (c₀ / D.separation) ^ f) ^ (2 * (L + 1)) * errorProduct D (L + 1) ≤ B)
    (V : Point Eˣ (L + 1) → F) (c : α → Point Eˣ (L + 1) → ℂ) (R : Finset α)
    (S : Finset Eˣ) {Y : Finset (Point Eˣ (L + 1))} (hY : Y = towerLevel S (L + 1))
    (hdom : (((D.kernel (L + 1)).submatrix (↑) (↑) : Matrix Y Y ℂ) - ∑ ρ ∈ R,
      Matrix.of (fun p q : Y => c ρ p * conj (c ρ q))).PosSemidef)
    (htop : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ Y, ∀ q ∈ Y, D.kernel (L + 1) p q ≠ 0 →
      D.gram ε (L + 1) D.empty p q = ⟪V q, V p⟫_ℂ) :
    ∑ ρ ∈ R, ‖∑ p ∈ Y, c ρ p • V p‖ ^ 2 ≤ B * jmath := by
  classical
  subst Y
  let Y := towerLevel S (L + 1)
  have hfinite (η : ℝ) (hη : 0 < η) :
      (∑ ρ ∈ R, ‖∑ p ∈ Y, c ρ p • V p‖ ^ 2) ≤ B * (jmath + η) := by
    have hevent (w : W) :
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), D.letters w ≤ 4 * D.exponent * (L + 1) →
          (D.gram ε 0 w .nil .nil).re / D.weight w ≤ jmath + η := by
      by_cases hw : D.letters w ≤ 4 * D.exponent * (L + 1)
      · exact ((tendsto_order.mp (H.level_zero w hw)).2 _ (lt_add_of_pos_right _ hη)).mono
          fun _ h _ => h.le
      · exact Eventually.of_forall fun _ h => (hw h).elim
    have hall := (eventually_all.mpr hevent).and
      (htop.and (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)))
    obtain ⟨ε, hz, hv, hε⟩ := hall.exists
    have hJ : 0 ≤ jmath + η := by
      apply le_trans _ (hz D.empty (by simp [D.empty_letters]))
      rw [← energy_zero H S D.empty, energy, pairing_eq_hadamardPairing]
      exact Matrix.hadamardPairing_nonneg ((H.gram_posSemidef ε hε 0 (by omega) _).submatrix _)
        ((H.kernel_posSemidef 0 (by omega)).submatrix _) (D.weight_pos _).le
    have hcoeff :=
      Matrix.sum_norm_sq_le_hadamardPairing (fun p : Y => V p) (fun ρ (p : Y) => c ρ p) R
      ((D.gram ε (L + 1) D.empty).submatrix (↑) (↑)) ((D.kernel (L + 1)).submatrix (↑) (↑))
      hdom (fun p q h => by
        simp only [Matrix.submatrix_apply] at h ⊢
        exact hv p p.property q q.property h)
    have hsum (ρ : α) : (∑ p : Y, c ρ p • V p) = ∑ p ∈ Y, c ρ p • V p :=
      Finset.sum_coe_sort Y (fun p => c ρ p • V p)
    simp only [hsum] at hcoeff
    rw [← D.empty_weight] at hcoeff
    -- The right side of `hcoeff` is by definition the top-level energy of the empty string.
    rw [← pairing_eq_hadamardPairing] at hcoeff
    change _ ≤ energy D ε S (L + 1) D.empty at hcoeff
    exact hcoeff.trans <|
      (finite_iteration H hε h₁ h₄ S ht hc₁ hc₄ ha' hJ hz (L + 1) le_rfl D.empty
        (by simp [D.empty_letters])).trans (mul_le_mul_of_nonneg_right hB hJ)
  have hlim : Tendsto (fun η : ℝ => B * (jmath + η)) (𝓝[>] 0) (𝓝 (B * jmath)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds.mul (tendsto_const_nhds.add nhdsWithin_le_nhds) :
        Tendsto (fun η : ℝ => B * (jmath + η)) (𝓝[>] 0) (𝓝 (B * (jmath + 0))))
  exact ge_of_tendsto hlim <| eventually_mem_nhdsWithin.mono hfinite

/-- The abstract tower inequality. Let `D` be tower data of height `L + 1` satisfying
`TowerBounds D C₁ C₄ jmath`, let `V` assign a vector of a complex inner product space to each
point of the top level `L + 1`, and let `c ρ` be coefficient families for which
`fun p => c ρ p • V p` is summable. Assume that for every finite set `R` of indices the
top-level kernel dominates `∑ ρ ∈ R, c ρ (c ρ)ᴴ` on every finite set of points, and that for small
`ε > 0` the top-level Gram kernel of the empty string is `⟪V q, V p⟫` wherever the top-level
kernel is nonzero. Then
`∑ ρ ∈ R, ‖∑' p, c ρ p • V p‖ ^ 2` is at most
`(1 + C * (L + 1) * (C / D.separation) ^ f) * ∏ i < L + 1, (1 + D.error (i + 1)) * jmath`,
provided `1 ≤ f`, `C' ≤ D.separation` and `L * (C / D.separation) ^ f ≤ 1`. The constants `C`
and `C'` depend only on `C₁` and `C₄`, so they are uniform in the height, the number of lattice
coordinates, the pivot sets and the coefficients. -/
theorem tower_inequality (C₁ C₄ : ℝ) (h₁ : 1 ≤ C₁) (h₄ : 1 ≤ C₄) :
    ∃ C C' : ℝ, 1 ≤ C ∧ 1 ≤ C' ∧
      ∀ {E W F α : Type*} [Field E] [Fintype W] [NormedAddCommGroup F]
        [InnerProductSpace ℂ F] {L f : ℕ} (D : TowerData E W L f) {jmath : ℝ},
      TowerBounds D C₁ C₄ jmath → 1 ≤ f → C' ≤ D.separation →
      (L : ℝ) * (C / D.separation) ^ f ≤ 1 →
      ∀ (V : Point Eˣ (L + 1) → F) (c : α → Point Eˣ (L + 1) → ℂ),
        (∀ ρ, Summable fun p => c ρ p • V p) →
        (∀ (R : Finset α) (Y : Finset (Point Eˣ (L + 1))),
          (((D.kernel (L + 1)).submatrix (↑) (↑) : Matrix Y Y ℂ) - ∑ ρ ∈ R,
            Matrix.of (fun p q : Y => c ρ p * conj (c ρ q))).PosSemidef) →
        (∀ Y : Finset (Point Eˣ (L + 1)), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          ∀ p ∈ Y, ∀ q ∈ Y, D.kernel (L + 1) p q ≠ 0 →
            D.gram ε (L + 1) D.empty p q = ⟪V q, V p⟫_ℂ) →
        ∀ R : Finset α, ∑ ρ ∈ R, ‖∑' p, c ρ p • V p‖ ^ 2 ≤
          (1 + C * (L + 1 : ℕ) * (C / D.separation) ^ f) *
            (∏ i ∈ Finset.range (L + 1), (1 + D.error (i + 1))) * jmath := by
  let c₀ := max (3 * C₁) C₄
  have hc₀ : 1 ≤ c₀ := h₄.trans (le_max_right _ _)
  refine ⟨128 * c₀, 2 * (128 * c₀), by linarith, by linarith, ?_⟩
  intro E W F α _ _ _ _ L f D jmath H hf hθ hL V c hc hdom htop R
  classical
  let C := 128 * c₀
  let a := (c₀ / D.separation) ^ f
  let B := (1 + C * (L + 1 : ℕ) * (C / D.separation) ^ f) * errorProduct D (L + 1)
  have ha : 0 ≤ a := pow_nonneg (div_nonneg (by linarith) H.separation_pos.le) _
  obtain ⟨ha', hsmall, hscale⟩ := budget_scale hf hc₀ hθ hL
  have hpow : (1 + 6 * a) ^ (2 * (L + 1)) ≤
      1 + C * (L + 1 : ℕ) * (C / D.separation) ^ f :=
    (one_add_pow_le_one_add_two_mul (by positivity) _ hsmall).trans (add_le_add_right hscale 1)
  have hP : 0 ≤ errorProduct D (L + 1) := by
    apply Finset.prod_nonneg
    intro i _
    linarith [H.error_nonneg (i + 1)]
  have htend : Tendsto (fun S : Finset Eˣ =>
      ∑ ρ ∈ R, ‖∑ p ∈ towerLevel S (L + 1), c ρ p • V p‖ ^ 2) atTop
      (𝓝 (∑ ρ ∈ R, ‖∑' p, c ρ p • V p‖ ^ 2)) := by
    apply tendsto_finsetSum
    intro ρ _
    exact (((hc ρ).hasSum.comp (towerLevel_tendsto (L + 1))).norm).pow 2
  -- Fold the local constant `B` into the goal.
  change _ ≤ B * jmath
  apply le_of_tendsto' htend
  intro S
  exact finite_coefficient_bound H h₁ h₄ (by linarith) (le_max_left _ _) (le_max_right _ _)
    ha' (mul_le_mul_of_nonneg_right hpow hP) V c R S rfl (hdom R _) (htop _)

end TauCeti.LargeSieve
