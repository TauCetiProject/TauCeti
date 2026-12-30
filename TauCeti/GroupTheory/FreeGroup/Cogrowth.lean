/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.FreeGroup.Reduce
import TauCeti.Algebra.MonoidAlgebra.FreeGroup
import TauCeti.Analysis.Normed.Algebra.GelfandRadius
import TauCeti.Analysis.SpecificLimits.RootTest
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# The cogrowth of a homomorphism out of a free group

Let `φ : FreeGroup α →* Γ` be a homomorphism out of the free group on a finite type, for instance
the presentation of a group `Γ` with generators indexed by `α`. Its *cogrowth* is the exponential
growth rate

```text
cogrowth φ = limsup_n |{w ∈ ker φ : |w| = n}|^(1/n)
```

of the number of reduced words of length `n` that `φ` sends to `1`. For nonempty `α` with `k`
elements there are `2k (2k - 1)^(n - 1)` reduced words of length `n ≥ 1`, so the cogrowth lies in
`[0, 2k - 1]`; it is `0` for an injective `φ` and `2k - 1` for the trivial `φ`.

The cogrowth is the abscissa of convergence of the series `∑_{w ∈ ker φ} t^(-|w|)`: the series
converges for `t` above it and diverges for `0 < t` below it. This is the form in which the
cogrowth is compared with the return probabilities of random walks.

## Main definitions

* `MonoidHom.cogrowth φ`: the cogrowth of `φ : FreeGroup α →* Γ`.

## Main results

* `MonoidHom.summable_inv_pow_norm_of_cogrowth_lt` and
  `MonoidHom.cogrowth_le_of_summable_inv_pow_norm`: the series `∑_{w ∈ ker φ} t^(-|w|)` converges
  if `cogrowth φ < t`, and, for `0 < t`, only if `cogrowth φ ≤ t`.
* `MonoidHom.cogrowth_le_cogrowth_of_ker_le`, `MonoidHom.cogrowth_eq_cogrowth_of_ker_eq`: the
  cogrowth is monotone in the kernel and depends only on it.
* `MonoidHom.cogrowth_nonneg`, `MonoidHom.cogrowth_le`: `0 ≤ cogrowth φ ≤ 2k - 1`.
* `MonoidHom.cogrowth_eq_zero_of_injective`, `MonoidHom.cogrowth_one`: the extreme values.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §6.3 (cogrowth).
-/

public section

open Filter FreeGroup

namespace MonoidHom

variable {α : Type*} [DecidableEq α] {Γ : Type*} [Monoid Γ]

/-- The cogrowth of a homomorphism `φ` out of a free group: the exponential growth rate
`limsup_n |{w ∈ ker φ : |w| = n}|^(1/n)` of the number of elements of its kernel of word length
`n`. It is the real `limsup`, of a sequence that is bounded when `α` is finite. -/
noncomputable def cogrowth (φ : FreeGroup α →* Γ) : ℝ :=
  limsup (fun n : ℕ ↦
    (Nat.card {w : FreeGroup α // φ w = 1 ∧ norm w = n} : ℝ) ^ (n : ℝ)⁻¹) atTop

theorem cogrowth_def (φ : FreeGroup α →* Γ) :
    cogrowth φ = limsup (fun n : ℕ ↦
      (Nat.card {w : FreeGroup α // φ w = 1 ∧ norm w = n} : ℝ) ^ (n : ℝ)⁻¹) atTop :=
  (rfl)

/-- The elements of word length `n` of the subgroup `ker φ`. -/
private def kerNormEquiv (φ : FreeGroup α →* Γ) (n : ℕ) :
    {w : φ.ker // norm (w : FreeGroup α) = n} ≃ {w : FreeGroup α // φ w = 1 ∧ norm w = n} :=
  Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ φ.ker) (norm · = n)

/-- The cogrowth of an injective homomorphism is `0`: its kernel has no element of positive
length. -/
theorem cogrowth_eq_zero_of_injective {φ : FreeGroup α →* Γ} (hφ : Function.Injective φ) :
    cogrowth φ = 0 := by
  rw [cogrowth_def]
  refine (tendsto_const_nhds.congr' <| (eventually_ne_atTop 0).mono fun n hn ↦ ?_).limsup_eq
  have : IsEmpty {w : FreeGroup α // φ w = 1 ∧ norm w = n} :=
    ⟨fun ⟨w, hw, hn'⟩ ↦ hn (by rw [← hn', (map_eq_one_iff φ hφ).1 hw, FreeGroup.norm_one])⟩
  rw [Nat.card_of_isEmpty, Nat.cast_zero, Real.zero_rpow (by positivity)]

/-- The cogrowth depends only on the kernel. -/
theorem cogrowth_eq_cogrowth_of_ker_eq {Δ : Type*} [Monoid Δ] {φ : FreeGroup α →* Γ}
    {ψ : FreeGroup α →* Δ} (h : φ.ker = ψ.ker) : cogrowth φ = cogrowth ψ := by
  have (w : FreeGroup α) : φ w = 1 ↔ ψ w = 1 := by rw [← mem_ker, h, mem_ker]
  simp only [cogrowth_def, this]

/-- The cogrowth is nonnegative. -/
theorem cogrowth_nonneg (φ : FreeGroup α →* Γ) : 0 ≤ cogrowth φ := by
  rw [cogrowth_def, limsup_eq]
  refine Real.sInf_nonneg fun a ha ↦ ?_
  obtain ⟨n, hn⟩ := ha.exists
  exact (by positivity : (0 : ℝ) ≤ _).trans hn

/-- If the series `∑_{w ∈ ker φ} t^(-|w|)` converges for some `t > 0`, then
`cogrowth φ ≤ t`. -/
theorem cogrowth_le_of_summable_inv_pow_norm {φ : FreeGroup α →* Γ} {t : ℝ} (ht : 0 < t)
    (h : Summable fun w : φ.ker ↦ t⁻¹ ^ norm (w : FreeGroup α)) : cogrowth φ ≤ t := by
  have h' := TauCeti.limsup_rpow_inv_le_gelfandRadius_of_le_mul_norm_pow (a := t)
    (u := fun n ↦ (Nat.card {w : FreeGroup α // φ w = 1 ∧ norm w = n} : ℝ))
    (M := ∑' w : φ.ker, t⁻¹ ^ norm (w : FreeGroup α)) (fun _ ↦ Nat.cast_nonneg _) fun n ↦ by
      rw [Real.norm_of_nonneg (by positivity), ← div_le_iff₀ (by positivity), div_eq_mul_inv,
        ← inv_pow]
      -- the elements of length `n` contribute `|{w ∈ ker φ : |w| = n}| t^(-n)` to the series
      calc _ = ∑' w : {w : φ.ker | norm (w : FreeGroup α) = n}, t⁻¹ ^ norm (w : FreeGroup α) := by
            rw [tsum_congr fun w ↦ by rw [w.property], tsum_const, nsmul_eq_mul,
              Set.coe_ofPred, Nat.card_congr (kerNormEquiv φ n)]
        _ ≤ _ := h.tsum_subtype_le _ _ fun _ ↦ by positivity
  rwa [IsPowMul.gelfandRadius_eq_norm (fun a n _ ↦ norm_pow a n), Real.norm_of_nonneg ht.le] at h'

section Fintype

variable [Fintype α]

/-- The elements of word length `n` of the kernel, inside the sphere of radius `n`. -/
private def kerNormEmbedding (φ : FreeGroup α →* Γ) (n : ℕ) :
    {w : FreeGroup α // φ w = 1 ∧ norm w = n} ↪ sphere (α := α) n :=
  Subtype.impEmbedding _ _ fun _ hw ↦ mem_sphere.2 hw.right

omit [Fintype α] in
/-- For finite `α`, the kernel has finitely many elements of word length `n`. -/
private theorem finite_ker_norm_eq [Finite α] (φ : FreeGroup α →* Γ) (n : ℕ) :
    Finite {w : FreeGroup α // φ w = 1 ∧ norm w = n} := by
  cases nonempty_fintype α
  exact .of_injective _ (kerNormEmbedding φ n).injective

/-- The kernel has at most as many elements of word length `n` as the whole free group. -/
private theorem natCard_le_card_sphere (φ : FreeGroup α →* Γ) (n : ℕ) :
    Nat.card {w : FreeGroup α // φ w = 1 ∧ norm w = n} ≤ (sphere (α := α) n).card := by
  rw [← Nat.card_eq_finsetCard]
  exact Finite.card_le_of_embedding (kerNormEmbedding φ n)

private theorem natCard_le_mul_pow [Nonempty α] (φ : FreeGroup α →* Γ) (n : ℕ) :
    (Nat.card {w : FreeGroup α // φ w = 1 ∧ norm w = n} : ℝ) ≤
      2 * Fintype.card α * ‖(2 * Fintype.card α - 1 : ℝ) ^ n‖ := by
  have hk : (1 : ℝ) ≤ Fintype.card α := Nat.one_le_cast.2 Fintype.card_pos
  have hb : (1 : ℝ) ≤ 2 * Fintype.card α - 1 := by linarith
  rw [Real.norm_of_nonneg (by positivity)]
  refine (Nat.cast_le.2 (natCard_le_card_sphere φ n)).trans ?_
  rcases n with _ | n
  · simp only [sphere_zero, Finset.card_singleton, Nat.cast_one, pow_zero, mul_one]
    linarith
  · rw [card_sphere_succ]
    push_cast [Nat.cast_sub (show 1 ≤ 2 * Fintype.card α by exact_mod_cast (by linarith :
      (1 : ℝ) ≤ 2 * Fintype.card α))]
    gcongr
    omega

omit [Fintype α] in
/-- For finite `α`, the sequence whose `limsup` is the cogrowth is bounded above. -/
theorem isBoundedUnder_natCard_rpow [Finite α] (φ : FreeGroup α →* Γ) :
    IsBoundedUnder (· ≤ ·) atTop fun n : ℕ ↦
      (Nat.card {w : FreeGroup α // φ w = 1 ∧ norm w = n} : ℝ) ^ (n : ℝ)⁻¹ := by
  cases nonempty_fintype α
  rcases isEmpty_or_nonempty α with hα | hα
  · refine isBoundedUnder_of ⟨1, fun n ↦ Real.rpow_le_one (Nat.cast_nonneg _) ?_ (by positivity)⟩
    exact_mod_cast Finite.card_le_one_iff_subsingleton.2 inferInstance
  · exact TauCeti.isBoundedUnder_rpow_inv_of_le_mul_norm_pow (fun _ ↦ Nat.cast_nonneg _)
      (natCard_le_mul_pow φ)

/-- The kernel of a homomorphism out of a free group of rank `k ≥ 1` has cogrowth at most
`2k - 1`, the growth rate of the free group. -/
theorem cogrowth_le [Nonempty α] (φ : FreeGroup α →* Γ) :
    cogrowth φ ≤ 2 * Fintype.card α - 1 := by
  have hk : (1 : ℝ) ≤ Fintype.card α := Nat.one_le_cast.2 Fintype.card_pos
  have h := TauCeti.limsup_rpow_inv_le_gelfandRadius_of_le_mul_norm_pow
    (fun _ ↦ Nat.cast_nonneg _) (natCard_le_mul_pow φ)
  rwa [IsPowMul.gelfandRadius_eq_norm (fun a n _ ↦ norm_pow a n),
    Real.norm_of_nonneg (by linarith)] at h

/-- The trivial homomorphism has the largest cogrowth, `2k - 1`. -/
@[simp]
theorem cogrowth_one [Nonempty α] :
    cogrowth (1 : FreeGroup α →* Γ) = 2 * Fintype.card α - 1 := by
  have hk : (1 : ℝ) ≤ Fintype.card α := Nat.one_le_cast.2 Fintype.card_pos
  have hb : (0 : ℝ) ≤ 2 * Fintype.card α - 1 := by linarith
  refine (cogrowth_le 1).antisymm (le_limsup_of_frequently_le (Eventually.frequently ?_)
    (isBoundedUnder_natCard_rpow 1))
  filter_upwards [eventually_ne_atTop 0] with n hn
  -- there are `2k (2k - 1)^(n - 1) ≥ (2k - 1)^n` reduced words of length `n`
  have hcard : Nat.card {w : FreeGroup α // (1 : FreeGroup α →* Γ) w = 1 ∧ norm w = n} =
      (sphere (α := α) n).card := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun w ↦ by simp)
  rw [hcard, ← Real.pow_rpow_inv_natCast hb hn]
  gcongr
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [Nat.succ_eq_add_one, card_sphere_succ, pow_succ']
  push_cast [Nat.cast_sub (show 1 ≤ 2 * Fintype.card α by exact_mod_cast (by linarith :
    (1 : ℝ) ≤ 2 * Fintype.card α))]
  gcongr
  linarith

end Fintype

/-- The cogrowth is monotone in the kernel. -/
theorem cogrowth_le_cogrowth_of_ker_le [Finite α] {Δ : Type*} [Monoid Δ] {φ : FreeGroup α →* Γ}
    {ψ : FreeGroup α →* Δ} (h : φ.ker ≤ ψ.ker) : cogrowth φ ≤ cogrowth ψ := by
  refine limsup_le_limsup (.of_forall fun n ↦ ?_)
    (isCoboundedUnder_le_of_le atTop fun _ ↦ by positivity) (isBoundedUnder_natCard_rpow ψ)
  have := finite_ker_norm_eq ψ n
  gcongr
  exact Nat.card_le_card_of_injective
    (Subtype.map _root_.id fun w hw ↦ ⟨h (φ.mem_ker.2 hw.left), hw.right⟩)
    (Subtype.map_injective _ Function.injective_id)

/-- If `cogrowth φ < t`, then the series `∑_{w ∈ ker φ} t^(-|w|)` converges. -/
theorem summable_inv_pow_norm_of_cogrowth_lt [Finite α] {φ : FreeGroup α →* Γ} {t : ℝ}
    (ht : cogrowth φ < t) : Summable fun w : φ.ker ↦ t⁻¹ ^ norm (w : FreeGroup α) := by
  obtain ⟨s, hs, hst⟩ := exists_between ht
  have hs0 : 0 < s := (cogrowth_nonneg φ).trans_lt hs
  have ht0 : 0 < t := hs0.trans hst
  obtain ⟨C, hC⟩ := TauCeti.exists_le_mul_pow_of_limsup_lt (fun _ ↦ Nat.cast_nonneg _)
    (isBoundedUnder_natCard_rpow φ) hs
  -- group the series by the word length and compare it with a geometric series of ratio `s / t`
  refine (TauCeti.summable_and_tsum_le_of_shell_bounds (fun w : φ.ker ↦ norm (w : FreeGroup α))
    (bound := fun n ↦ C * (s / t) ^ n) (fun _ ↦ by positivity)
    ((summable_geometric_of_lt_one (by positivity) ((div_lt_one ht0).2 hst)).mul_left C)
    fun F n ↦ ?_).1
  have := finite_ker_norm_eq φ n
  have hcard : (F.filter fun w : φ.ker ↦ norm (w : FreeGroup α) = n).card ≤
      Nat.card {w : FreeGroup α // φ w = 1 ∧ norm w = n} := by
    rw [← Nat.card_eq_finsetCard]
    exact Finite.card_le_of_embedding ((Subtype.impEmbedding _ _ fun _ hw ↦
      (Finset.mem_filter.1 hw).2).trans (kerNormEquiv φ n).toEmbedding)
  calc _ = (F.filter fun w : φ.ker ↦ norm (w : FreeGroup α) = n).card * t⁻¹ ^ n := by
        rw [← nsmul_eq_mul]
        exact Finset.sum_eq_card_nsmul fun w hw ↦ by rw [(Finset.mem_filter.1 hw).2]
    _ ≤ C * s ^ n * t⁻¹ ^ n := by
        gcongr
        exact (Nat.cast_le.2 hcard).trans (hC n)
    _ = C * (s / t) ^ n := by rw [div_eq_mul_inv, mul_pow, mul_assoc]

end MonoidHom
