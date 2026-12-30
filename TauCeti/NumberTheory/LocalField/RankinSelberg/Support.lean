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
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.Whittaker.Growth
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Elementary

/-!
# The support of Whittaker functions on the block matrices of the Rankin–Selberg integrals

Let `F` be a nonarchimedean local field and `W_v(g) = ℓ (ρ g v)` a Whittaker function on `GLₙ(F)`
for a nontrivial additive character. The local Rankin–Selberg integrals of `GLₙ × GLₘ`, for `m < n`,
involve the values of `W_v` at the block matrices `[[g, 0, 0], [x, I_j, 0], [0, 0, I]]` with
`g ∈ GLₘ(F)`. This file shows that such a value vanishes unless `x` lies in a compact set that does
not depend on `g`, and bounds it for `g = diag(t₁, …, t_m) k` with `k ∈ GLₘ(𝒪[F])`.

The entries of `x` are bounded one row after the other, from below. If only the rows of `x` up to
`r` are nonzero, a transvection by `y`, on the right of the block matrix, multiplies the value by
`ψ (x r a * y)`. It fixes `v` if `y` is small, so that `x r a` is bounded. The row `r` can then be
removed: the rows that occur form a compact set, so they move `v` to finitely many vectors.

## Main results

* `TauCeti.RankinSelberg.exists_forall_valuation_le_of_whittakerMap_blockEmbedding_ne_zero`: compact
  support in `x`, uniformly in `g`.
* `TauCeti.RankinSelberg.exists_forall_norm_whittakerMap_blockEmbedding_le`: a bound for `W_v` on
  the block matrices, with the conditions on `x` and `t` for a nonzero value.
* `TauCeti.RankinSelberg.exists_forall_le_of_row_last_mem`: the last row of `diag(t) k` lies in a
  compact set only if the order of the last entry of `t` is bounded below.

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

variable {F V V' : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  {m j n : ℕ}

/-! ### The support in the auxiliary variable -/

section Support

variable (ρ : Representation ℂ (GL (Fin (n + 1)) F) V) [IsSmooth ρ] {ψ : AddChar F ℂˣ}

/-- If the rows of `x` after the row `r` vanish, then the row `r` is bounded on the support of
`(g, x) ↦ W_v([[g, 0, 0], [x, I_j, 0], [0, 0, I]])`, uniformly in `g`. -/
theorem exists_forall_valuation_le_of_forall_row_eq_zero (h : m + j < n + 1) (hψ : ψ ≠ 1) (v : V)
    (r : Fin j) : ∃ γ : ValueGroupWithZero F, ∀ (ℓ : ρ.whittakerFunctionals ψ) (g : GL (Fin m) F)
      (x : Matrix (Fin j) (Fin m) F), (∀ i, r < i → x i = 0) →
        (whittakerMap ℓ v).val (blockEmbedding h.le g x) ≠ 0 → ∀ a, valuation F (x r a) ≤ γ := by
  have hac (a : Fin m) : (⟨a, by omega⟩ : Fin (n + 1)) ≠ (⟨m + r, by omega⟩ : Fin n).succ :=
    Fin.ne_of_val_ne (by simp only [Fin.val_succ]; omega)
  have hU (a : Fin m) : ∀ᶠ y in 𝓝 (0 : F), ρ (transvectionUnit (hac a) y) v = v :=
    ((IsSmooth.isOpen_stabilizer v).preimage
      (continuous_transvectionUnit (hac a))).mem_nhds (by simp)
  obtain ⟨δ, hδ⟩ := IsValuativeTopology.mem_nhds_zero_iff _ |>.1 (Filter.eventually_all.2 hU)
  obtain ⟨z, hz⟩ := AddChar.ne_one_iff.1 hψ
  refine ⟨valuation F z / δ, fun ℓ g x hx hW a ↦ ?_⟩
  -- Otherwise `y = z / x r a` is so small that the transvection of `y` fixes `v`, and `ψ z ≠ 1`.
  by_contra! hlt
  have hx0 : 0 < valuation F (x r a) := zero_le.trans_lt hlt
  have hy : z / x r a ∈ {y | valuation F y < δ} := by
    rw [Set.mem_ofPred_eq, map_div₀, div_lt_iff₀ hx0, mul_comm]
    exact (div_lt_iff₀ δ.zero_lt).1 hlt
  obtain ⟨u, hu, hmul, hsum⟩ :=
    exists_mul_blockEmbedding_eq_mul_transvectionUnit h g hx (a := a) rfl rfl (hac a) (z / x r a)
  have hconj : blockEmbedding h.le g x * transvectionUnit (hac a) (z / x r a) *
      (blockEmbedding h.le g x)⁻¹ = u := by rw [← hmul, mul_inv_cancel_right]
  refine hW (whittakerMap_apply_eq_zero ℓ (hδ hy a) (by rwa [hconj]) ?_)
  rwa [hconj, hsum, mul_div_cancel₀ _ ((valuation F).ne_zero_iff.1 hx0.ne')]

/-- **Compact support in the auxiliary variable.** On the support of
`(g, x) ↦ W_v([[g, 0, 0], [x, I_j, 0], [0, 0, I]])` the entries of `x` are bounded, uniformly
in `g`. -/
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
      have := isCompact_iff_compactSpace.1 hD
      obtain ⟨γ₃, hγ₃⟩ := (((ρ.isLocallyConstant_orbit v).comp_continuous (hE.comp
        (continuous_subtypeVal (p := fun c ↦ ∀ a, valuation F (c a) ≤ γ₁)))).comp
          γ₂).range_finite.bddAbove
      exact ⟨γ₃, fun c hc ↦ hγ₃ ⟨⟨c, hc⟩, rfl⟩⟩
    refine ⟨max γ₁ γ₃, fun ℓ g x hx hW i a ↦ ?_⟩
    have hrow := hγ₁ ℓ g x (fun i hi ↦ hx i hi) hW
    rcases eq_or_ne i ⟨k, hk⟩ with rfl | hi
    · exact (hrow a).trans (le_max_left _ _)
    have hx' : blockEmbedding h.le g x =
        blockEmbedding h.le g (x.updateRow ⟨k, hk⟩ 0) * E (x ⟨k, hk⟩) := by
      rw [blockEmbedding_mul_blockEmbedding_one]
      congr 1
      ext i' a'
      rcases eq_or_ne i' ⟨k, hk⟩ with rfl | hi' <;> simp [*]
    rw [hx', whittakerMap_apply_mul_right] at hW
    have := hγ₂ _ ℓ g _ (fun i hi ↦ ?_) hW i a
    · rw [updateRow_ne hi] at this
      exact this.trans ((hγ₃ _ hrow).trans (le_max_right _ _))
    · rcases hi.eq_or_lt with h | h
      · obtain rfl : i = ⟨k, hk⟩ := Fin.ext h.symm
        simp
      · rw [updateRow_ne (Fin.ne_of_val_ne h.ne'), hx i h]

end Support

/-! ### Estimates on the cells of the Iwasawa decomposition -/

section Estimates

variable {ρ : Representation ℂ (GL (Fin (n + 1)) F) V} [IsSmooth ρ] {ψ : AddChar F Circle}

/-- If an integer vector satisfies `c + bᵢ₊₁ ≤ bᵢ` for every `i`, with `c ≤ 0`, then
`bᵢ ≥ b_l + n c` for `i ≤ l`. -/
theorem mul_add_le_of_forall_add_succ_le {b : Fin (n + 1) → ℤ} {c : ℤ} (hc : c ≤ 0)
    (h : ∀ i : Fin n, c + b i.succ ≤ b i.castSucc) {i l : Fin (n + 1)} (hil : i ≤ l) :
    n * c + b l ≤ b i := by
  -- The vector `bᵢ + i c` is antitone.
  have hanti : Antitone fun i : Fin (n + 1) ↦ b i + (i : ℕ) * c :=
    Fin.antitone_iff_succ_le.2 fun i ↦ by
      have := h i
      simp only [Fin.val_succ, Fin.val_castSucc]
      push_cast
      linarith
  have h₁ : b l + (l : ℕ) * c ≤ b i + (i : ℕ) * c := hanti hil
  have h₂ : ((i : ℕ) : ℤ) * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
  have h₃ : (n : ℤ) * c ≤ (l : ℕ) * c :=
    mul_le_mul_of_nonpos_right (by exact_mod_cast l.is_le) hc
  linarith

/-- **The Whittaker function on the block matrices.** Let `ℓ` be a Whittaker functional for a
unitary character whose Whittaker functions satisfy a common bound on the torus. For
`g = diag(t₁, …, t_m) k` with `k ∈ GL_m(𝒪[F])`, the value `W_v([[g, 0, 0], [x, I_j, 0], [0, 0, I]])`
vanishes unless `x` lies in a compact set and the orders of the `tᵢ` are bounded below, and it
satisfies the same bound. -/
theorem exists_forall_norm_whittakerMap_blockEmbedding_le (h : m + j < n + 1) (hψ : ψ ≠ 1)
    {ℓ : ρ.whittakerFunctionals (Circle.toUnits.compAddChar ψ)} {B : ℝ≥0}
    (hℓ : ∀ v, ∃ A : ℝ≥0, ∀ t : Fin (n + 1) → Fˣ,
      ‖(whittakerMap ℓ v).val (GeneralLinearGroup.diagonal t)‖ ≤
        A * B ^ ∑ i, (normalizedValuation F (t i)).toAdd.natAbs) (v : V) :
    ∃ (D : Set (Matrix (Fin j) (Fin m) F)) (c : ℤ) (A : ℝ≥0), IsCompact D ∧
      ∀ (t : Fin m → Fˣ), ∀ k ∈ integralGL 𝒪[F] F (Fin m), ∀ x,
        (whittakerMap ℓ v).val (blockEmbedding h.le (GeneralLinearGroup.diagonal t * k) x) ≠ 0 →
          x ∈ D ∧ (∀ i, c ≤ (normalizedValuation F (t i)).toAdd) ∧
          ‖(whittakerMap ℓ v).val (blockEmbedding h.le (GeneralLinearGroup.diagonal t * k) x)‖ ≤
            A * B ^ ∑ i, (normalizedValuation F (t i)).toAdd.natAbs := by
  replace hψ := toUnits_compAddChar_ne_one hψ
  obtain ⟨γ, hγ⟩ :=
    exists_forall_valuation_le_of_whittakerMap_blockEmbedding_ne_zero ρ h hψ v
  have hD : IsCompact {x : Matrix (Fin j) (Fin m) F | ∀ i a, valuation F (x i a) ≤ γ} :=
    (isCompact_leAddSubgroup F γ).matrix
  have hΩ :=
    ((isCompact_integralGL_integer F (Fin m)).prod hD).image (continuous_blockEmbedding h.le)
  obtain ⟨A, hA⟩ := exists_forall_mem_norm_whittakerMap_diagonal_mul_le hℓ hΩ v
  obtain ⟨c, hc⟩ := exists_forall_add_le_of_whittakerMap_diagonal_mul_ne_zero ρ hψ hΩ v
  refine ⟨_, n * min c 0, A, hD, fun t k hk x hW ↦ ?_⟩
  have hx := hγ ℓ _ x hW
  -- Write the block matrix as `diag(t₁, …, t_m, 1, …, 1)` times an element of a compact set.
  let t' (i : Fin (n + 1)) : Fˣ := if hi : (i : ℕ) < m then t ⟨i, hi⟩ else 1
  have ht' : blockEmbedding h.le (GeneralLinearGroup.diagonal t * k) x =
      GeneralLinearGroup.diagonal t' * blockEmbedding h.le k x :=
    blockEmbedding_diagonal_mul h.le t k x
  have hcast (i : Fin m) : t' (i.castLE (by omega)) = t i := by simp [t']
  have hsum : ∑ i, (normalizedValuation F (t' i)).toAdd.natAbs =
      ∑ i, (normalizedValuation F (t i)).toAdd.natAbs := by
    refine (Fintype.sum_of_injective (Fin.castLE (by omega)) (Fin.castLE_injective _) _ _
      (fun i hi ↦ ?_) fun i ↦ by rw [hcast]).symm
    have : ¬ (i : ℕ) < m := fun h ↦ hi ⟨⟨i, h⟩, rfl⟩
    simp [t', this]
  rw [ht'] at hW ⊢
  refine ⟨hx, fun i ↦ ?_, hsum ▸ hA t' _ ⟨(k, x), ⟨hk, hx⟩, rfl⟩⟩
  have := mul_add_le_of_forall_add_succ_le (b := fun i ↦ (normalizedValuation F (t' i)).toAdd)
    (min_le_right c 0) (fun i ↦ (add_le_add_left (min_le_left c 0) _).trans
      (hc ℓ t' _ ⟨(k, x), ⟨hk, hx⟩, rfl⟩ hW i))
    (i := i.castLE (by omega)) (l := ⟨m, by omega⟩) (Fin.le_def.2 i.isLt.le)
  simpa [hcast, show t' ⟨m, by omega⟩ = 1 by simp [t']] using this

/-- For a compact set `E` of vectors, the order of the last entry of `t` is bounded below if the
last row of `diag(t) k` lies in `E`, for `k ∈ GL_{n+1}(𝒪[F])`. -/
theorem exists_forall_le_of_row_last_mem {E : Set (Fin (n + 1) → F)} (hE : IsCompact E) :
    ∃ c : ℤ, ∀ (t : Fin (n + 1) → Fˣ), ∀ k ∈ integralGL 𝒪[F] F (Fin (n + 1)),
      ((GeneralLinearGroup.diagonal t * k : GL (Fin (n + 1)) F) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) F).row (Fin.last n) ∈ E →
        c ≤ (normalizedValuation F (t (Fin.last n))).toAdd := by
  -- The last entry of `t` is the last coordinate of `x k⁻¹`, for `x` the last row of `diag(t) k`.
  have hcont : Continuous fun p : (Fin (n + 1) → F) × GL (Fin (n + 1)) F ↦
      (p.1 ᵥ* ((p.2⁻¹ : GL (Fin (n + 1)) F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F)) (Fin.last n) :=
    (_root_.continuous_apply _).comp
      (continuous_fst.matrix_vecMul (Units.continuous_val.comp continuous_snd.inv))
  obtain ⟨c, hc⟩ := ((hE.prod (isCompact_integralGL_integer F (Fin (n + 1)))).image
      hcont).exists_subset_setOf_valuation_le_uniformizer_zpow
  refine ⟨c, fun t k hk hmem ↦
    (valuation_le_uniformizer_zpow_iff _ _).1 (hc ⟨(_, k), ⟨hmem, hk⟩, ?_⟩)⟩
  have h : ((GeneralLinearGroup.diagonal t * k : GL (Fin (n + 1)) F) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) F).row (Fin.last n) ᵥ* (k⁻¹ : GL (Fin (n + 1)) F) =
        ((GeneralLinearGroup.diagonal t * k * k⁻¹ : GL (Fin (n + 1)) F) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) F).row (Fin.last n) := by
    rw [Units.val_mul (_ * k), Matrix.row_mul_eq_vecMul_row]
  rw [mul_inv_cancel_right] at h
  exact (congr_fun h _).trans (by simp [GeneralLinearGroup.coe_diagonal_apply])

end Estimates

end TauCeti.RankinSelberg
