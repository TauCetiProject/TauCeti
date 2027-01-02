/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.LocalField.RankinSelberg.Basic
public import TauCeti.RepresentationTheory.Whittaker.Model
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.NumberTheory.LocalField.CoordinateBox
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.Order.Fin.Antitone
import TauCeti.RepresentationTheory.Whittaker.Growth
import TauCeti.RepresentationTheory.Whittaker.Kirillov
import TauCeti.RepresentationTheory.Whittaker.LocalField
import TauCeti.Topology.LocallyConstant.Compact

/-!
# The support of Whittaker functions on the block matrices of the Rankin–Selberg integrals

Let `F` be a nonarchimedean local field and `W_v(g) = ℓ (ρ g v)` the Whittaker function of a vector
`v` of a smooth representation of `GLₙ(F)`, for a nontrivial additive character. The local
Rankin–Selberg integrals of `GLₙ × GLₘ`, for `m < n`, involve the values of `W_v` at the block
matrices `[[g, 0, 0], [x, I_j, 0], [0, 0, I]]` with `g ∈ GLₘ(F)`. This file shows that such a value
vanishes unless `x` lies in a compact set that does not depend on `g`, and bounds it for
`g = diag(t₁, …, t_m) k` with `k ∈ GLₘ(𝒪[F])`.

The entries of `x` are bounded one row after the other, from below. If only the rows of `x` up to
`r` are nonzero, the block matrix is `diag(g', I)` for a matrix `g'` whose last row starts with the
row `r` of `x`, and the last row of `g'` is bounded on the support of `g' ↦ W_v(diag(g', I))`
(`Representation.exists_isCompact_row_mem_of_whittakerMap_stabilizeGL_ne_zero`). The row `r` can
then be removed: the rows that occur form a compact set, so they move `v` to finitely many vectors.

The vector can also be changed so that the value is cut off to a compact open neighbourhood of
`x = 0`, on which it does not depend on `x`.

## Main results

* `TauCeti.RankinSelberg.exists_forall_valuation_le_of_whittakerMap_blockEmbedding_ne_zero`: compact
  support in `x`, uniformly in `g`.
* `TauCeti.RankinSelberg.exists_whittakerMap_blockEmbedding_eq_indicator_mul`: for every `v` there
  are a vector `v'` and a compact open neighbourhood `D` of `0` with
  `W_{v'}([[g, 0, 0], [x, I_j, 0], [0, 0, I]]) = 1_D(x) W_v(diag(g, I))`.
* `TauCeti.RankinSelberg.exists_forall_norm_whittakerMap_blockEmbedding_le`: a bound for `W_v` on
  the block matrices, with the conditions on `x` and `t` for a nonzero value.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GLₙ*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 6.
* H. Jacquet, I. I. Piatetski-Shapiro, J. A. Shalika, *Rankin–Selberg convolutions*, Amer. J. Math.
  105 (1983), 367–464, §2.
-/

public section

open HeckeRing.GLn Matrix GeneralLinearGroup Representation ValuativeRel
open scoped NNReal Topology

namespace TauCeti.RankinSelberg

variable {F V : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [AddCommGroup V] {m j n : ℕ}

/-! ### The support in the auxiliary variable -/

section Support

variable {k : Type*} [CommRing k] [NoZeroDivisors k] [Module k V]
  (ρ : Representation k (GL (Fin (n + 1)) F) V) [IsSmooth ρ] {ψ : AddChar F kˣ}

/-- If the rows of `x` after the row `r` vanish, then the row `r` is bounded on the support of
`(g, x) ↦ W_v([[g, 0, 0], [x, I_j, 0], [0, 0, I]])`, uniformly in `g`. -/
private theorem exists_forall_valuation_le_of_forall_row_eq_zero (h : m + j < n + 1) (hψ : ψ ≠ 1)
    (v : V) (r : Fin j) : ∃ γ : ValueGroupWithZero F, ∀ (ℓ : ρ.whittakerFunctionals ψ)
      (g : GL (Fin m) F) (x : Matrix (Fin j) (Fin m) F), (∀ i, r < i → x i = 0) →
        (whittakerMap ℓ v).val (blockEmbedding h.le g x) ≠ 0 → ∀ a, valuation F (x r a) ≤ γ := by
  have hr : m + (r + 1) < n + 1 := by omega
  obtain ⟨S, hS, hSW⟩ :=
    exists_isCompact_row_mem_of_whittakerMap_stabilizeGL_ne_zero (ρ := ρ) (m := m + r) hr hψ v
  obtain ⟨c, hc⟩ := hS.exists_subset_valuationBox
  refine ⟨uniformizer F ^ c, fun ℓ g x hx hW a ↦ ?_⟩
  -- The block matrix is `diag(g', I)`, and the last row of `g'` starts with the row `r` of `x`.
  rw [blockEmbedding_of_forall_eq_zero h.le (Nat.succ_le_of_lt r.isLt) g
    fun i hi ↦ hx i (Fin.lt_def.2 hi), ← stabilizeGL_blockEmbedding le_rfl hr.le] at hW
  have hrow := mem_valuationBox.1 (hc (hSW ℓ _ hW)) (Fin.castLE (by omega) a)
  have hent := coe_blockEmbedding_apply_natAdd_castLE le_rfl g
    (x.submatrix (Fin.castLE (Nat.succ_le_of_lt r.isLt)) id) (Fin.last r) a
  have hlast : Fin.castLE (Nat.succ_le_of_lt r.isLt) (Fin.last r) = r := Fin.ext (by simp)
  rw [submatrix_apply, hlast, Fin.natAdd_last, Fin.castLE_rfl, id, id] at hent
  rwa [row_apply, hent] at hrow

/-- **Compact support in the auxiliary variable.** Let `v` be a vector of a smooth representation
and `ψ` a nontrivial additive character. On the support of
`(g, x) ↦ W_v([[g, 0, 0], [x, I_j, 0], [0, 0, I]])` the entries of `x` are bounded, uniformly in `g`
and in the Whittaker functional. -/
theorem exists_forall_valuation_le_of_whittakerMap_blockEmbedding_ne_zero (h : m + j < n + 1)
    (hψ : ψ ≠ 1) (v : V) : ∃ γ : ValueGroupWithZero F, ∀ (ℓ : ρ.whittakerFunctionals ψ)
      (g : GL (Fin m) F) (x : Matrix (Fin j) (Fin m) F),
        (whittakerMap ℓ v).val (blockEmbedding h.le g x) ≠ 0 → ∀ i a, valuation F (x i a) ≤ γ := by
  -- Bound the rows one after the other: this is the case where only the first `k` rows are nonzero.
  suffices H : ∀ (k : ℕ) (v : V), ∃ γ : ValueGroupWithZero F, ∀ (ℓ : ρ.whittakerFunctionals ψ)
      (g : GL (Fin m) F) (x : Matrix (Fin j) (Fin m) F), (∀ i : Fin j, k ≤ i → x i = 0) →
        (whittakerMap ℓ v).val (blockEmbedding h.le g x) ≠ 0 →
          ∀ i a, valuation F (x i a) ≤ γ by
    obtain ⟨γ, hγ⟩ := H j v
    exact ⟨γ, fun ℓ g x ↦ hγ ℓ g x fun i hi ↦ absurd i.isLt hi.not_gt⟩
  intro k
  induction k with
  | zero => exact fun v ↦ ⟨0, fun ℓ g x hx _ i a ↦ by simp [hx i (Nat.zero_le _)]⟩
  | succ k ih =>
    intro v
    rcases le_or_gt j k with hk | hk
    · obtain ⟨γ, hγ⟩ := ih v
      exact ⟨γ, fun ℓ g x _ ↦ hγ ℓ g x fun i hi ↦ absurd (i.isLt.trans_le hk) hi.not_gt⟩
    obtain ⟨γ₁, hγ₁⟩ := exists_forall_valuation_le_of_forall_row_eq_zero ρ h hψ v ⟨k, hk⟩
    -- The rows `k` that occur form a compact set, so they move `v` to finitely many vectors.
    let E (c : Fin m → F) := blockEmbedding h.le 1 (Matrix.updateRow 0 ⟨k, hk⟩ c)
    have hE : Continuous E := (continuous_blockEmbedding h.le).comp
      (continuous_const.prodMk (continuous_const.matrix_updateRow _ continuous_id))
    have hD : IsCompact {c : Fin m → F | ∀ a, valuation F (c a) ≤ γ₁} := by
      convert isCompact_univ_pi fun _ : Fin m ↦ isCompact_leAddSubgroup F γ₁ using 1
      ext
      simp
    choose γ₂ hγ₂ using ih
    obtain ⟨γ₃, hγ₃⟩ : ∃ γ₃, ∀ c : Fin m → F, (∀ a, valuation F (c a) ≤ γ₁) →
        γ₂ (ρ (E c) v) ≤ γ₃ := by
      obtain ⟨γ₃, hγ₃⟩ := ((((ρ.isLocallyConstant_orbit v).comp_continuous hE).comp
        γ₂).finite_image_of_isCompact hD).bddAbove
      exact ⟨γ₃, fun c hc ↦ hγ₃ ⟨c, hc, rfl⟩⟩
    refine ⟨max γ₁ γ₃, fun ℓ g x hx hW i a ↦ ?_⟩
    have hrow := hγ₁ ℓ g x (fun i hi ↦ hx i hi) hW
    rcases eq_or_ne i ⟨k, hk⟩ with rfl | hi
    · exact (hrow a).trans (le_max_left _ _)
    have hx' : blockEmbedding h.le g x =
        blockEmbedding h.le g (x.updateRow ⟨k, hk⟩ 0) * E (x ⟨k, hk⟩) :=
      blockEmbedding_eq_updateRow_mul h.le g x _
    rw [hx', whittakerMap_apply_mul_right] at hW
    have := hγ₂ _ ℓ g _ (fun i hi ↦ ?_) hW i a
    · rw [updateRow_ne hi] at this
      exact this.trans ((hγ₃ _ hrow).trans (le_max_right _ _))
    · rcases hi.eq_or_lt with h | h
      · obtain rfl : i = ⟨k, hk⟩ := Fin.ext h.symm
        simp
      · rw [updateRow_ne (Fin.ne_of_val_ne h.ne'), hx i h]

end Support

/-! ### Truncation in the auxiliary variable -/

section Truncation

open Set

variable {k : Type*} [Field k] [Module k V] {ψ : AddChar F kˣ}
  {ρ : Representation k (GL (Fin (n + 1)) F) V}

/-- Truncation in the last row of `x`: some `v'` has `W_{v'}(g, x) = 1_d(y) W_u(g, x₀)`, where `y`
is the last row of `x` and `x₀` consists of the other rows, for a compact open neighbourhood `d` of
`0`. -/
private theorem exists_whittakerMap_blockEmbedding_succ_eq [IsSmooth ρ]
    (h : m + 1 + (j + 1) < n + 1) (hψ : ψ ≠ 1) (u : V) :
    ∃ (v' : V) (d : Set (Fin (m + 1) → F)), IsCompact d ∧ IsClopen d ∧ 0 ∈ d ∧
      ∀ (ℓ : ρ.whittakerFunctionals ψ) (g : GL (Fin (m + 1)) F)
        (x : Matrix (Fin (j + 1)) (Fin (m + 1)) F),
        (whittakerMap ℓ v').val (blockEmbedding h.le g x) = d.indicator 1 (x.row (Fin.last j)) *
          (whittakerMap ℓ u).val (blockEmbedding (Nat.le_of_succ_le h.le) g
            (x.submatrix Fin.castSucc id)) := by
  -- a compact open set `d` of rows `y` whose unipotent matrices fix `u`
  let E (y : Fin (m + 1) → F) : Matrix (Fin (j + 1)) (Fin (m + 1)) F := updateRow 0 (Fin.last j) y
  have hE : Continuous E := continuous_const.matrix_updateRow _ continuous_id
  have hU : {y | ρ (blockEmbedding h.le 1 (E y)) u = u} ∈ 𝓝 (0 : Fin (m + 1) → F) :=
    ((IsSmooth.isOpen_stabilizer (ρ := ρ) u).preimage ((continuous_blockEmbedding h.le).comp
      (continuous_const.prodMk hE))).mem_nhds (by
        simp [E])
  obtain ⟨K, hK, hK0⟩ := exists_compact_mem_nhds (0 : Fin (m + 1) → F)
  obtain ⟨d, hd, hd0, hdU⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.1 (Filter.inter_mem hU hK0)
  have hr : Continuous fun (z : Fin (m + 1 + j + 1) → F) (b : Fin (m + 1)) ↦
      z (Fin.castLE (by omega) b) := by fun_prop
  obtain ⟨v', hv'⟩ := exists_whittakerMap_stabilizeGL_eq_indicator_mul (ρ := ρ) (m := m + 1 + j)
    h hψ u (hd.preimage hr)
  refine ⟨v', d, hK.of_isClosed_subset hd.isClosed (hdU.trans inter_subset_right), hd, hd0,
    fun ℓ g x ↦ ?_⟩
  have hp := hv' ℓ (blockEmbedding (m := m + 1) (j := j + 1) (n := m + 1 + j + 1) le_rfl g x)
  have hmem : (blockEmbedding (m := m + 1) (j := j + 1) (n := m + 1 + j + 1) le_rfl g x).val.row
      (Fin.last (m + 1 + j)) ∈ (fun (z : Fin (m + 1 + j + 1) → F) (b : Fin (m + 1)) ↦
        z (Fin.castLE (by omega) b)) ⁻¹' d ↔ x.row (Fin.last j) ∈ d := by
    rw [mem_preimage]
    congr! 1
    ext b
    simpa only [Fin.natAdd_last, Fin.castLE_rfl, id, row_apply] using
      coe_blockEmbedding_apply_natAdd_castLE le_rfl g x (Fin.last j) b
  rw [stabilizeGL_blockEmbedding] at hp
  rw [hp]
  by_cases hx : x.row (Fin.last j) ∈ d
  swap
  · rw [indicator_of_notMem (mt hmem.1 hx), indicator_of_notMem hx, zero_mul, zero_mul]
  have hinit : (x.updateRow (Fin.last j) 0).submatrix (Fin.castLE j.le_succ) id =
      x.submatrix Fin.castSucc id := by
    ext a b
    have ha : Fin.castLE j.le_succ a = a.castSucc := Fin.ext (by simp)
    simp [ha]
  have hW : blockEmbedding h.le g x = blockEmbedding (Nat.le_of_succ_le h.le) g
      (x.submatrix Fin.castSucc id) * blockEmbedding h.le 1 (E (x.row (Fin.last j))) := by
    rw [← hinit, ← blockEmbedding_of_forall_eq_zero h.le j.le_succ g fun i hi ↦ by
      rw [Fin.last_le_iff.1 (Fin.le_def.2 hi), updateRow_self]]
    exact blockEmbedding_eq_updateRow_mul h.le g x _
  rw [indicator_of_mem (hmem.2 hx), indicator_of_mem hx, hW, whittakerMap_apply_mul_right,
    (hdU hx).1, Pi.one_apply, Pi.one_apply]

/-- **Truncation in the lower unipotent variable.** For every vector `v` of a smooth representation
there are a vector `v'` and a compact open neighbourhood `D` of `0` in the `j × (m + 1)` matrices
with `W_{v'}([[g, 0, 0], [x, I_j, 0], [0, 0, I]]) = 1_D(x) W_v(diag(g, I))` for all `g` and `x`.
Neither depends on the Whittaker functional. -/
theorem exists_whittakerMap_blockEmbedding_eq_indicator_mul [IsSmooth ρ]
    (h : m + 1 + j < n + 1) (hψ : ψ ≠ 1) (v : V) :
    ∃ (v' : V) (D : Set (Matrix (Fin j) (Fin (m + 1)) F)), IsCompact D ∧ IsOpen D ∧ 0 ∈ D ∧
      ∀ (ℓ : ρ.whittakerFunctionals ψ) (g : GL (Fin (m + 1)) F)
        (x : Matrix (Fin j) (Fin (m + 1)) F),
        (whittakerMap ℓ v').val (blockEmbedding h.le g x) = D.indicator 1 x *
          (whittakerMap ℓ v).val (stabilizeGL F ((Nat.le_add_right _ j).trans h.le) g) := by
  induction j with
  | zero =>
    refine ⟨v, univ, (Set.toFinite _).isCompact, isOpen_univ, mem_univ _, fun ℓ g x ↦ ?_⟩
    rw [Subsingleton.elim x 0, blockEmbedding_zero]
    simp
  | succ j ih =>
    obtain ⟨u, D, hDc, hDo, hD0, hu⟩ := ih (Nat.lt_of_succ_lt h)
    obtain ⟨v', d, hdc, hd, hd0, hv'⟩ := exists_whittakerMap_blockEmbedding_succ_eq (ρ := ρ) h hψ u
    have hinit : Continuous fun x : Matrix (Fin (j + 1)) (Fin (m + 1)) F ↦
        x.submatrix Fin.castSucc id := continuous_id.matrix_submatrix _ _
    have hlast : Continuous fun x : Matrix (Fin (j + 1)) (Fin (m + 1)) F ↦ x.row (Fin.last j) :=
      continuous_apply (Fin.last j)
    have hsnoc : Continuous fun p : (Fin (m + 1) → F) × Matrix (Fin j) (Fin (m + 1)) F ↦
        (of (Fin.snoc (α := fun _ ↦ Fin (m + 1) → F) p.2.row p.1) :
          Matrix (Fin (j + 1)) (Fin (m + 1)) F) :=
      Continuous.finSnoc (A := fun _ ↦ Fin (m + 1) → F) continuous_snd continuous_fst
    refine ⟨v', (fun x ↦ x.row (Fin.last j)) ⁻¹' d ∩ (fun x ↦ x.submatrix Fin.castSucc id) ⁻¹' D,
      ((hdc.prod hDc).image hsnoc).of_isClosed_subset
        ((hd.isClosed.preimage hlast).inter (hDc.isClosed.preimage hinit))
          fun (x : Matrix (Fin (j + 1)) (Fin (m + 1)) F) hx ↦
            ⟨(x.row (Fin.last j), x.submatrix Fin.castSucc id), hx, ?_⟩,
      (hd.isOpen.preimage hlast).inter (hDo.preimage hinit),
      ⟨by rwa [mem_preimage, row_zero], by rwa [mem_preimage, submatrix_zero]⟩, fun ℓ g x ↦ ?_⟩
    · ext i b
      cases i using Fin.lastCases <;> simp
    classical
    rw [hv', hu, ← mul_assoc, inter_indicator_one]
    simp only [Pi.mul_apply, indicator_apply, mem_preimage, Pi.one_apply]

end Truncation

/-! ### Estimates on the cells of the Iwasawa decomposition -/

section Estimates

variable [Module ℂ V] {ρ : Representation ℂ (GL (Fin (n + 1)) F) V} [IsSmooth ρ]
  {ψ : AddChar F ℂˣ}

/-- **The Whittaker function on the block matrices.** Let `ℓ` be a Whittaker functional of
a smooth representation, for a nontrivial additive character, whose Whittaker functions satisfy a
bound on the torus with a common base `B`. For
`g = diag(t₁, …, t_m) k` with `k ∈ GL_m(𝒪[F])`, the value `W_v([[g, 0, 0], [x, I_j, 0], [0, 0, I]])`
vanishes unless `x` lies in a compact set and the orders of the `tᵢ` are bounded below, and it
satisfies the same bound. -/
theorem exists_forall_norm_whittakerMap_blockEmbedding_le (h : m + j < n + 1) (hψ : ψ ≠ 1)
    {ℓ : ρ.whittakerFunctionals ψ} {B : ℝ≥0}
    (hℓ : ∀ v, ∃ A : ℝ≥0, ∀ t : Fin (n + 1) → Fˣ,
      ‖(whittakerMap ℓ v).val (GeneralLinearGroup.diagonal t)‖ ≤
        A * B ^ ∑ i, (normalizedValuation F (t i)).toAdd.natAbs) (v : V) :
    ∃ (D : Set (Matrix (Fin j) (Fin m) F)) (c : ℤ) (A : ℝ≥0), IsCompact D ∧
      ∀ (t : Fin m → Fˣ), ∀ k ∈ integralGL 𝒪[F] F (Fin m), ∀ x,
        (whittakerMap ℓ v).val (blockEmbedding h.le (GeneralLinearGroup.diagonal t * k) x) ≠ 0 →
          x ∈ D ∧ (∀ i, c ≤ (normalizedValuation F (t i)).toAdd) ∧
          ‖(whittakerMap ℓ v).val (blockEmbedding h.le (GeneralLinearGroup.diagonal t * k) x)‖ ≤
            A * B ^ ∑ i, (normalizedValuation F (t i)).toAdd.natAbs := by
  obtain ⟨γ, hγ⟩ :=
    exists_forall_valuation_le_of_whittakerMap_blockEmbedding_ne_zero ρ h hψ v
  have hD : IsCompact {x : Matrix (Fin j) (Fin m) F | ∀ i a, valuation F (x i a) ≤ γ} :=
    (isCompact_leAddSubgroup F γ).matrix
  have hΩ :=
    ((isCompact_integralGL_integer F (Fin m)).prod hD).image (continuous_blockEmbedding h.le)
  obtain ⟨A, hA⟩ := exists_forall_mem_norm_whittakerMap_diagonal_mul_le hℓ hΩ v
  obtain ⟨c, hc⟩ :=
    exists_add_toAdd_normalizedValuation_le_of_whittakerMap_diagonal_mul_ne_zero ρ hψ hΩ v
  refine ⟨_, n * min c 0, A, hD, fun t k hk x hW ↦ ?_⟩
  have hx := hγ ℓ _ x hW
  -- Write the block matrix as `diag(t₁, …, t_m, 1, …, 1)` times an element of a compact set.
  let t' (i : Fin (n + 1)) : Fˣ := if hi : (i : ℕ) < m then t ⟨i, hi⟩ else 1
  have ht' : blockEmbedding h.le (GeneralLinearGroup.diagonal t * k) x =
      GeneralLinearGroup.diagonal t' * blockEmbedding h.le k x :=
    blockEmbedding_diagGL_mul h.le t k x
  have hcast (i : Fin m) : t' (i.castLE (by omega)) = t i := by simp [t']
  have hsum : ∑ i, (normalizedValuation F (t' i)).toAdd.natAbs =
      ∑ i, (normalizedValuation F (t i)).toAdd.natAbs := by
    refine (Fintype.sum_of_injective (Fin.castLE (by omega)) (Fin.castLE_injective _) _ _
      (fun i hi ↦ ?_) fun i ↦ by rw [hcast]).symm
    have : ¬ (i : ℕ) < m := fun h ↦ hi ⟨⟨i, h⟩, rfl⟩
    simp [t', this]
  rw [ht'] at hW ⊢
  refine ⟨hx, fun i ↦ ?_, hsum ▸ hA t' _ ⟨(k, x), ⟨hk, hx⟩, rfl⟩⟩
  have := Fin.mul_add_le_of_forall_add_succ_le (b := fun i ↦ (normalizedValuation F (t' i)).toAdd)
    (min_le_right c 0) (fun i ↦ (add_le_add_left (min_le_left c 0) _).trans
      (hc ℓ t' _ ⟨(k, x), ⟨hk, hx⟩, rfl⟩ hW i))
    (i := i.castLE (by omega)) (l := ⟨m, by omega⟩) (Fin.le_def.2 i.isLt.le)
  simpa [hcast, show t' ⟨m, by omega⟩ = 1 by simp [t']] using this

end Estimates

end TauCeti.RankinSelberg
