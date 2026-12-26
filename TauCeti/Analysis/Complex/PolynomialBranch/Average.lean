/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.PolynomialBranch.Correction
import Mathlib.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Asymptotics.Lemmas

/-!
# Averages of a family of branches over its orders of contact

Let `f x : ℂ → W`, for `x` in a finite type `I`, be functions near `0` which are `o(‖z‖ ^ K)` to
first order, such that every difference `f x - f y` either vanishes near `0` or has a nonzero
leading monomial `z ^ n • a` with matching derivative. Assume that the family is invariant under
the rotations by the `K`-th roots of unity: these permute the functions `f x`. This file
constructs a single function `G (z, w)`, invariant under the same rotations, whose value along
each of the branches `w = f x z` is `f x z` minus a polynomial
(`TauCeti.exists_isLittleOPowProd_apply_eq_sub_sum`). It descends to a `C¹` function of
`(z ^ K, w)`, by which all branches `z ↦ (z ^ K, f x z)` become polynomial at once.

The construction groups the branches by their order of contact. For `m ≥ K` the relation
`f x - f y = o(‖z‖ ^ m)` is an equivalence relation; let `A m x` be the average of the functions in
the class of `x`. Then `A K x` is the average of all functions, and `A m x = f x` for `m` large. In
between, `A m x - A (m - 1) x = z ^ m • c x m + r m x` with a coefficient `c x m ∈ W` and a
remainder `r m x = o(‖z‖ ^ m)`, because the functions in the class of `x` for `m - 1` differ from
`f x` by a multiple of `z ^ m` to leading order. So

`f x = A K x + ∑ z ^ m • c x m + ∑ r m x`,

and the correction `G` is the sum of `A K`, cut off outside a cone around `w = 0`, and of the
remainders `r m x`, each cut off at distance comparable with `‖z‖ ^ m` from the average `A m x`.
At this scale the class of `x` is close to `A m x`, while the other classes are far away. Averages
are used, rather than representatives, because the rotations permute them.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix E.
* M. J. Micallef and B. White, *The structure of branch points in minimal surfaces and in
  pseudoholomorphic curves*, Ann. of Math. **141** (1995), 35–85.
-/

public section

open Asymptotics Filter Topology

namespace TauCeti

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-! ### Leading monomials -/

section Leading

variable {g : ℂ → W} {m n : ℕ} {a : W}

/-- A monomial `z ^ n • a` that is `o(‖z‖ ^ n)` vanishes. -/
private theorem eq_zero_of_pow_smul_isLittleO
    (h : (fun z : ℂ ↦ z ^ n • a) =o[𝓝 0] fun z ↦ ‖z‖ ^ n) : a = 0 := by
  by_contra ha
  have ha' := norm_pos_iff.2 ha
  obtain ⟨z, hz, hz0⟩ := (((isLittleO_iff.1 h (half_pos ha')).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0)).exists
  have hz' : 0 < ‖z‖ ^ n := pow_pos (norm_pos_iff.2 hz0) n
  rw [norm_smul, norm_pow, norm_pow, norm_norm] at hz
  nlinarith

/-- The coefficient of `z ^ n` in an expansion to order `n` is unique. -/
private theorem eq_of_isLittleO_sub_pow_smul {b : W}
    (ha : (fun z ↦ g z - z ^ n • a) =o[𝓝 0] fun z ↦ ‖z‖ ^ n)
    (hb : (fun z ↦ g z - z ^ n • b) =o[𝓝 0] fun z ↦ ‖z‖ ^ n) : a = b :=
  sub_eq_zero.1 <| eq_zero_of_pow_smul_isLittleO (n := n) <| (hb.sub ha).congr_left fun z ↦ by
    rw [smul_sub]
    abel

/-- If `g` has the leading monomial `z ^ n • a` and is `o(‖z‖ ^ m)`, then `m < n`. -/
private theorem lt_of_isLittleO (ha : a ≠ 0) (hg : IsC1LittleOPow (fun z ↦ g z - z ^ n • a) n)
    (h : g =o[𝓝 0] fun z ↦ ‖z‖ ^ m) : m < n := by
  by_contra! hle
  refine ha (eq_zero_of_pow_smul_isLittleO (n := n) ?_)
  exact ((h.trans_isBigO (isBigO_norm_pow_norm_pow_nhds_zero_of_le hle)).sub
    hg.isLittleO).congr_left fun z ↦ by abel

/-- If `g` vanishes near `0` or has a leading monomial, and `g = o(‖z‖ ^ m)`, then `g` is a
multiple of `z ^ (m + 1)` to leading order. -/
private theorem exists_isC1LittleOPow_sub_pow_smul
    (hg : HasLeadingMonomialOrEqZero g)
    (h : g =o[𝓝 0] fun z ↦ ‖z‖ ^ m) :
    ∃ c, IsC1LittleOPow (fun z ↦ g z - z ^ (m + 1) • c) (m + 1) := by
  obtain hg | ⟨n, a, ha, hg⟩ := hg
  · exact ⟨0, (IsC1LittleOPow.zero _).congr' (hg.mono fun z hz ↦ by simp [hz])⟩
  obtain rfl | hlt := (Nat.succ_le_of_lt (lt_of_isLittleO ha hg h)).eq_or_lt
  · exact ⟨a, hg⟩
  · refine ⟨0, ((hg.mono hlt.le).add
      (IsC1LittleOPow.pow_smul m.succ_ne_zero hlt a)).congr' (.of_forall fun z ↦ ?_)⟩
    simp

/-- If `g` vanishes near `0` or has a leading monomial, and `g` is not `o(‖z‖ ^ m)`, then `g` is
bounded below by a multiple of `‖z‖ ^ m`. -/
private theorem exists_pos_mul_norm_pow_le (hm : m ≠ 0)
    (hg : HasLeadingMonomialOrEqZero g)
    (h : ¬ g =o[𝓝 0] fun z ↦ ‖z‖ ^ m) : ∃ c > 0, ∀ᶠ z in 𝓝 0, c * ‖z‖ ^ m ≤ ‖g z‖ := by
  obtain hg | ⟨n, a, ha, hg⟩ := hg
  · exact absurd ((isLittleO_zero _ _).congr' (hg.mono fun z hz ↦ hz.symm) .rfl) h
  have hnm : n ≤ m := by
    by_contra! hlt
    refine h (((hg.mono hlt.le).add (IsC1LittleOPow.pow_smul hm hlt a)).congr'
      (.of_forall fun z ↦ ?_)).isLittleO
    simp
  have ha' := norm_pos_iff.2 ha
  refine ⟨‖a‖ / 2, half_pos ha', ?_⟩
  filter_upwards [isLittleO_iff.1 hg.isLittleO (half_pos ha'),
    Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz hz1
  rw [mem_ball_zero_iff] at hz1
  rw [norm_pow, norm_norm] at hz
  have h1 : ‖z‖ ^ m ≤ ‖z‖ ^ n := pow_le_pow_of_le_one (norm_nonneg z) hz1.le hnm
  have h2 : ‖z ^ n • a‖ ≤ ‖g z‖ + ‖g z - z ^ n • a‖ := by
    simpa using norm_sub_le (g z) (g z - z ^ n • a)
  rw [norm_smul, norm_pow] at h2
  nlinarith

/-- If `g` vanishes near `0` or has a leading monomial, then it vanishes near `0` as soon as it is
`o(‖z‖ ^ m)` for one large `m`. -/
private theorem exists_forall_eventually_eq_zero
    (hg : HasLeadingMonomialOrEqZero g) :
    ∀ᶠ m : ℕ in atTop, (g =o[𝓝 0] fun z ↦ ‖z‖ ^ m) → ∀ᶠ z in 𝓝 0, g z = 0 := by
  obtain hg | ⟨n, a, ha, hg⟩ := hg
  · exact .of_forall fun _ _ ↦ hg
  · filter_upwards [eventually_ge_atTop n] with m hm h
    exact absurd (lt_of_isLittleO ha hg h) hm.not_gt

end Leading

/-! ### Contact of branches -/

section Contact

variable {W : Type*} [NormedAddCommGroup W] {I : Type*}

/-- The branches `f x` and `f y` have contact of order greater than `m` at the origin. -/
private def Contact (f : I → ℂ → W) (m : ℕ) (x y : I) : Prop :=
  (fun z ↦ f x z - f y z) =o[𝓝 0] fun z ↦ ‖z‖ ^ m

variable {f : I → ℂ → W} {m : ℕ} {x y : I}

private theorem Contact.refl (f : I → ℂ → W) (m : ℕ) (x : I) : Contact f m x x := by
  simp [Contact]

private theorem Contact.symm (h : Contact f m x y) : Contact f m y x :=
  h.neg_left.congr_left fun z ↦ by abel

private theorem Contact.trans {t : I} (h : Contact f m x y) (h' : Contact f m y t) :
    Contact f m x t :=
  (h.add h').congr_left fun z ↦ by abel

private theorem Contact.mono {n : ℕ} (h : Contact f m x y) (hn : n ≤ m) : Contact f n x y :=
  h.trans_isBigO (isBigO_norm_pow_norm_pow_nhds_zero_of_le hn)

/-- A rotation preserves the order of contact. -/
private theorem Contact.rotate {ζ : ℂ} (hζ : ‖ζ‖ = 1) {σ : I → I}
    (hσ : ∀ x z, f (σ x) z = f x (ζ * z)) (h : Contact f m x y) : Contact f m (σ x) (σ y) := by
  have ht : Tendsto (fun z : ℂ ↦ ζ * z) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul ζ).tendsto 0
  refine (h.comp_tendsto ht).congr (fun z ↦ ?_) fun z ↦ ?_
  · simp [hσ]
  · simp [hζ]

variable [Fintype I]

open Classical in
/-- The indices of the branches in contact with `f x` of order greater than `m`. -/
private noncomputable def contactClass (f : I → ℂ → W) (m : ℕ) (x : I) : Finset I :=
  Finset.univ.filter (Contact f m x)

private theorem mem_contactClass : y ∈ contactClass f m x ↔ Contact f m x y := by
  simp [contactClass]

private theorem Contact.contactClass_eq (h : Contact f m x y) :
    contactClass f m x = contactClass f m y := by
  ext t
  simp only [mem_contactClass]
  exact ⟨h.symm.trans, h.trans⟩

private theorem card_contactClass_ne_zero : ((contactClass f m x).card : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (mem_contactClass.2 (.refl f m x)))

/-- A rotation permutes the classes. -/
private theorem contactClass_rotate {ζ : ℂ} (hζ : ‖ζ‖ = 1) {σ : Equiv.Perm I}
    (hσ : ∀ x z, f (σ x) z = f x (ζ * z)) (m : ℕ) (x : I) :
    contactClass f m (σ x) = (contactClass f m x).map σ.toEmbedding := by
  have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.1 (hζ ▸ one_ne_zero)
  have hσ' (x : I) (z : ℂ) : f (σ.symm x) z = f x (ζ⁻¹ * z) := by
    rw [← σ.apply_symm_apply x, hσ, mul_inv_cancel_left₀ hζ0, σ.symm_apply_apply]
  ext y
  rw [Finset.mem_map_equiv, mem_contactClass, mem_contactClass]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa using h.rotate (by rw [norm_inv, hζ, inv_one]) hσ'
  · simpa using h.rotate hζ hσ

end Contact

/-! ### Averages over the classes -/

section Average

variable {I : Type*} [Fintype I]

/-- The average of the branches in contact with `f x` of order greater than `m`. -/
private noncomputable def contactAverage (f : I → ℂ → W) (m : ℕ) (x : I) (z : ℂ) : W :=
  ((contactClass f m x).card : ℂ)⁻¹ • ∑ y ∈ contactClass f m x, f y z

variable {f : I → ℂ → W} {m l K : ℕ} {x y : I}

private theorem Contact.contactAverage_eq (h : Contact f m x y) :
    contactAverage f m x = contactAverage f m y := by
  funext z
  rw [contactAverage, contactAverage, h.contactClass_eq]

private theorem contactAverage_sub (f : I → ℂ → W) (m : ℕ) (x : I) (z : ℂ) (v : W) :
    contactAverage f m x z - v =
      ((contactClass f m x).card : ℂ)⁻¹ • ∑ y ∈ contactClass f m x, (f y z - v) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, smul_sub, ← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ card_contactClass_ne_zero, contactAverage]

private theorem contactAverage_rotate {ζ : ℂ} (hζ : ‖ζ‖ = 1) {σ : Equiv.Perm I}
    (hσ : ∀ x z, f (σ x) z = f x (ζ * z)) (m : ℕ) (x : I) (z : ℂ) :
    contactAverage f m (σ x) z = contactAverage f m x (ζ * z) := by
  simp [contactAverage, contactClass_rotate hζ hσ, hσ]

private theorem isC1LittleOPow_contactAverage (hf : ∀ x, IsC1LittleOPow (f x) K) (m : ℕ) (x : I) :
    IsC1LittleOPow (contactAverage f m x) K := by
  convert (IsC1LittleOPow.sum (s := contactClass f m x) fun y _ ↦ hf y).const_smul
    ((contactClass f m x).card : ℂ)⁻¹ using 1
  funext z
  simp [contactAverage]

/-- A branch differs from the average of its class for `m` by `o(‖z‖ ^ m)`. -/
private theorem Contact.sub_contactAverage_isLittleO (h : Contact f m x y) :
    (fun z ↦ f x z - contactAverage f m y z) =o[𝓝 0] fun z ↦ ‖z‖ ^ m := by
  rw [← h.contactAverage_eq]
  have hsum := (IsLittleO.sum (s := contactClass f m x) fun y hy ↦
    (mem_contactClass.1 hy).symm).const_smul_left ((contactClass f m x).card : ℂ)⁻¹
  refine hsum.neg_left.congr_left fun z ↦ ?_
  rw [← neg_sub, contactAverage_sub]
  simp

variable (hlead : ∀ x y, HasLeadingMonomialOrEqZero fun z ↦ f x z - f y z)
include hlead

/-- The average over a class for `m ≥ l` differs from each of its members by a multiple of
`z ^ (l + 1)`, to leading order. -/
private theorem exists_contactAverage_sub_self (hlm : l ≤ m) (x : I) :
    ∃ c, IsC1LittleOPow (fun z ↦ contactAverage f m x z - f x z - z ^ (l + 1) • c) (l + 1) := by
  have h (y : I) : ∃ c, y ∈ contactClass f m x →
      IsC1LittleOPow (fun z ↦ f y z - f x z - z ^ (l + 1) • c) (l + 1) := by
    by_cases hy : y ∈ contactClass f m x
    · obtain ⟨c, hc⟩ := exists_isC1LittleOPow_sub_pow_smul (hlead y x)
        ((mem_contactClass.1 hy).symm.mono hlm)
      exact ⟨c, fun _ ↦ hc⟩
    · exact ⟨0, fun h ↦ absurd h hy⟩
  choose c hc using h
  refine ⟨((contactClass f m x).card : ℂ)⁻¹ • ∑ y ∈ contactClass f m x, c y, ?_⟩
  convert (IsC1LittleOPow.sum hc).const_smul ((contactClass f m x).card : ℂ)⁻¹ using 1
  funext z
  simp only [contactAverage_sub, Pi.smul_apply, Finset.sum_apply]
  rw [Finset.sum_sub_distrib (f := fun y ↦ f y z - f x z), smul_sub, ← Finset.smul_sum,
    smul_comm (z ^ (l + 1))]

/-- **The coefficients.** Passing from the classes for `l` to the classes for `l + 1` changes the
average by a multiple of `z ^ (l + 1)`, to leading order. -/
private theorem exists_contactAverage_succ_sub (l : ℕ) (x : I) :
    ∃ c, IsC1LittleOPow (fun z ↦ contactAverage f (l + 1) x z - contactAverage f l x z -
      z ^ (l + 1) • c) (l + 1) := by
  obtain ⟨c, hc⟩ := exists_contactAverage_sub_self hlead l.le_succ x
  obtain ⟨c', hc'⟩ := exists_contactAverage_sub_self hlead le_rfl x (l := l)
  refine ⟨c - c', ?_⟩
  convert hc.sub hc' using 1
  funext z
  simp only [Pi.sub_apply, smul_sub]
  abel

/-- For `m` large, the average over the class of a branch is the branch itself. -/
private theorem eventually_contactAverage_eventuallyEq :
    ∀ᶠ m : ℕ in atTop, ∀ x, ∀ᶠ z in 𝓝 0, contactAverage f m x z = f x z := by
  have h : ∀ᶠ m : ℕ in atTop, ∀ x y, Contact f m x y → ∀ᶠ z in 𝓝 0, f x z - f y z = 0 :=
    eventually_all.2 fun x ↦ eventually_all.2 fun y ↦ exists_forall_eventually_eq_zero (hlead x y)
  filter_upwards [h] with m hm x
  have hall : ∀ᶠ z in 𝓝 0, ∀ y ∈ contactClass f m x, f y z - f x z = 0 :=
    (Finset.eventually_all _).2 fun y hy ↦ hm y x (mem_contactClass.1 hy).symm
  filter_upwards [hall] with z hz
  rw [← sub_eq_zero, contactAverage_sub, Finset.sum_eq_zero hz, smul_zero]

/-- At a scale comparable with `‖z‖ ^ m`, the other classes are far away from the average of a
class. -/
private theorem eventually_le_norm_sub_contactAverage (hm : m ≠ 0) (C : ℝ) :
    ∀ᶠ s : ℝ in atTop, ∀ x y, ¬ Contact f m x y →
      ∀ᶠ z in 𝓝 0, C * ‖z‖ ^ m ≤ s * ‖f x z - contactAverage f m y z‖ := by
  refine eventually_all.2 fun x ↦ eventually_all.2 fun y ↦ ?_
  by_cases hxy : Contact f m x y
  · exact .of_forall fun s h ↦ absurd hxy h
  obtain ⟨c, hc, hcz⟩ := exists_pos_mul_norm_pow_le hm (hlead x y) hxy
  filter_upwards [eventually_ge_atTop (2 * C / c), eventually_ge_atTop 0] with s hs hs0 _
  filter_upwards [hcz, isLittleO_iff.1 (Contact.refl f m y).sub_contactAverage_isLittleO
    (half_pos hc)] with z hz hz'
  rw [norm_pow, norm_norm] at hz'
  rw [div_le_iff₀ hc] at hs
  have h : c / 2 * ‖z‖ ^ m ≤ ‖f x z - contactAverage f m y z‖ := by
    have := norm_sub_le (f x z - contactAverage f m y z) (f y z - contactAverage f m y z)
    rw [sub_sub_sub_cancel_right] at this
    linarith
  calc C * ‖z‖ ^ m ≤ s * (c / 2 * ‖z‖ ^ m) := by
        have := pow_nonneg (norm_nonneg z) m
        nlinarith
    _ ≤ _ := by gcongr

end Average

/-! ### The correction -/

section Correction

variable {I : Type*} {f : I → ℂ → W} {K m : ℕ} {δ : ℝ}

/-- The function `G (z, w)` is `o(‖z‖ ^ K)` to first order, invariant under the `K`-th roots of
unity, supported in the cone `‖w‖ ≤ δ ‖z‖ ^ K`, and equal to `u x z` along the branch `f x`. -/
private structure IsConeCorrection (f : I → ℂ → W) (K : ℕ) (δ : ℝ) (u : I → ℂ → W)
    (G : ℂ × W → W) : Prop where
  isLittleO : IsLittleOPowProd K G
  smul_apply : ∀ z w, ∀ ζ : rootsOfUnity K ℂ, G (ζ • z, w) = G (z, w)
  norm_le_of_ne_zero : ∀ᶠ z in 𝓝 0, ∀ w, G (z, w) ≠ 0 → ‖w‖ ≤ δ * ‖z‖ ^ K
  apply_branch : ∀ x, ∀ᶠ z in 𝓝 0, G (z, f x z) = u x z

private theorem IsConeCorrection.add {u u' : I → ℂ → W} {G G' : ℂ × W → W}
    (h : IsConeCorrection f K δ u G) (h' : IsConeCorrection f K δ u' G') :
    IsConeCorrection f K δ (u + u') (fun p ↦ G p + G' p) where
  isLittleO := h.isLittleO.add h'.isLittleO
  smul_apply z w ζ := by rw [h.smul_apply, h'.smul_apply]
  norm_le_of_ne_zero := by
    filter_upwards [h.norm_le_of_ne_zero, h'.norm_le_of_ne_zero] with z hz hz' w hw
    by_cases h0 : G (z, w) = 0
    · exact hz' w fun h1 ↦ hw (by rw [h0, h1, add_zero])
    · exact hz w h0
  apply_branch x := by
    filter_upwards [h.apply_branch x, h'.apply_branch x] with z hz hz'
    rw [hz, hz', Pi.add_apply, Pi.add_apply]

/-- The cone condition for a function which is `o(‖z‖ ^ K)` only has to be checked for
`z ≠ 0`. -/
private theorem norm_le_of_ne_zero_of_nhdsNE {G : ℂ × W → W} (hK : K ≠ 0)
    (hG : IsLittleOPowProd K G)
    (h : ∀ᶠ z in 𝓝[≠] 0, ∀ w, G (z, w) ≠ 0 → ‖w‖ ≤ δ * ‖z‖ ^ K) :
    ∀ᶠ z in 𝓝 0, ∀ w, G (z, w) ≠ 0 → ‖w‖ ≤ δ * ‖z‖ ^ K := by
  filter_upwards [eventually_nhdsWithin_iff.1 h] with z hz w hw
  refine hz (fun h0 ↦ hw ?_) w hw
  obtain rfl : z = 0 := h0
  simpa [hK] using (hG.norm_le 1 one_pos).self_of_nhds w

variable [Fintype I] [FiniteDimensional ℂ W] [NeZero K]

/-- **The first step.** The average of all branches is realized by a correction. -/
private theorem exists_isConeCorrection_contactAverage (hf : ∀ x, IsC1LittleOPow (f x) K)
    (hrot : ∀ ζ : rootsOfUnity K ℂ, ∃ σ : Equiv.Perm I, ∀ x z, f (σ x) z = f x (ζ • z))
    (hδ : 0 < δ) : ∃ G, IsConeCorrection f K δ (contactAverage f K) G := by
  rcases isEmpty_or_nonempty I with hI | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ ↦ 0, .zero K, fun _ _ _ ↦ rfl, .of_forall fun _ _ h ↦ absurd rfl h, hI.elim⟩
  have hcontact (x y : I) : Contact f K x y := ((hf x).sub (hf y)).isLittleO
  let χ : ContDiffBump (0 : W) := ⟨1, 2, one_pos, one_lt_two⟩
  have hs : 0 < 2 / δ := by positivity
  have hK := NeZero.ne K
  have hG : IsLittleOPowProd K (branchCorrection χ (2 / δ) K 0 (contactAverage f K x₀)) :=
    isLittleOPowProd_branchCorrection hs le_rfl (.zero K) (isC1LittleOPow_contactAverage hf K x₀)
  refine ⟨_, hG, fun z w ζ ↦ ?_, norm_le_of_ne_zero_of_nhdsNE hK hG ?_, fun x ↦ ?_⟩
  · obtain ⟨σ, hσ⟩ := hrot ζ
    have hζ := Complex.norm_eq_one_of_mem_rootsOfUnity ζ.property
    have h : contactAverage f K x₀ (ζ • z) = contactAverage f K x₀ z := by
      exact (contactAverage_rotate hζ hσ K x₀ z).symm.trans
        (congrFun (hcontact (σ x₀) x₀).contactAverage_eq z)
    rw [branchCorrection_apply, branchCorrection_apply, h]
    simp [Subgroup.smul_def, Units.smul_def, hζ]
  · filter_upwards [self_mem_nhdsWithin] with z hz w hw
    by_contra! hlt
    refine hw (branchCorrection_eq_zero_of_le_norm hs.le hz ?_)
    rw [Pi.zero_apply, sub_zero, div_mul_eq_mul_div, le_div_iff₀ hδ]
    change 2 * ‖z‖ ^ K * δ ≤ _
    linarith
  · have h0 := (isLittleO_iff.1 (hf x).isLittleO (inv_pos.2 hs))
    filter_upwards [h0] with z hz
    rw [(hcontact x x₀).contactAverage_eq]
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [branchCorrection_apply, (isC1LittleOPow_contactAverage hf K x₀).apply_zero hK, smul_zero]
    refine branchCorrection_eq_of_norm_le hs.le hz0 ?_
    rw [norm_pow, norm_norm] at hz
    rw [Pi.zero_apply, sub_zero]
    change _ ≤ 1 * ‖z‖ ^ K
    calc _ ≤ 2 / δ * ((2 / δ)⁻¹ * ‖z‖ ^ K) := by gcongr
      _ = _ := by rw [mul_inv_cancel_left₀ hs.ne', one_mul]

omit [FiniteDimensional ℂ W] [NeZero K] in
/-- The terms of the correction for `m`, evaluated along a branch, add up to the value of the class
of the branch: only the terms of this class contribute. -/
private theorem sum_branchCorrection_apply_branch {χ : ContDiffBump (0 : W)} (hχ : χ.rIn = 1)
    (hχ' : χ.rOut = 2) [HasContDiffBump W] {s : ℝ} (hs : 0 < s) (hm : m ≠ 0) {r : I → ℂ → W}
    (hr : ∀ x, IsC1LittleOPow (r x) m) (hrc : ∀ x y, Contact f m x y → r x = r y) (x : I)
    (hsep : ∀ x y, ¬ Contact f m x y →
      ∀ᶠ z in 𝓝 0, 2 * ‖z‖ ^ m ≤ s * ‖f x z - contactAverage f m y z‖) :
    ∀ᶠ z in 𝓝 0, ∑ y, branchCorrection χ s m (contactAverage f m y)
      (((contactClass f m y).card : ℂ)⁻¹ • r y) (z, f x z) = r x z := by
  classical
  have hnear (y : I) (h : Contact f m x y) :
      ∀ᶠ z in 𝓝 0, s * ‖f x z - contactAverage f m y z‖ ≤ 1 * ‖z‖ ^ m := by
    filter_upwards [isLittleO_iff.1 h.sub_contactAverage_isLittleO (inv_pos.2 hs)] with z hz
    rw [norm_pow, norm_norm] at hz
    calc _ ≤ s * (s⁻¹ * ‖z‖ ^ m) := by gcongr
      _ = _ := by rw [mul_inv_cancel_left₀ hs.ne', one_mul]
  filter_upwards [eventually_all.2 fun y ↦ eventually_imp_distrib_left.2 (hnear y),
    eventually_all.2 fun y ↦ eventually_imp_distrib_left.2 (hsep x y)] with z h1 h2
  rcases eq_or_ne z 0 with rfl | hz
  · simp [branchCorrection_apply, (hr _).apply_zero hm]
  calc _ = ∑ y, if y ∈ contactClass f m x then
        ((contactClass f m x).card : ℂ)⁻¹ • r x z else 0 := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs with hy
        · rw [mem_contactClass] at hy
          rw [branchCorrection_eq_of_norm_le hs.le hz (by simpa [hχ] using h1 y hy), Pi.smul_apply,
            hrc x y hy, hy.contactClass_eq]
        · rw [mem_contactClass] at hy
          exact branchCorrection_eq_zero_of_le_norm hs.le hz (by simpa [hχ'] using h2 y hy)
    _ = r x z := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
          smul_inv_smul₀ card_contactClass_ne_zero]

omit [NeZero K] in
/-- The correction for `m` is supported in a cone as soon as the scale `s` is large. -/
private theorem sum_branchCorrection_norm_le {χ : ContDiffBump (0 : W)} (hχ' : χ.rOut = 2)
    (hf : ∀ x, IsC1LittleOPow (f x) K) (hKm : K ≤ m) (hδ : 0 < δ) {s : ℝ} (hs : 4 / δ ≤ s)
    {r : I → ℂ → W} : ∀ᶠ z in 𝓝[≠] 0, ∀ w,
      ∑ y, branchCorrection χ s m (contactAverage f m y) (r y) (z, w) ≠ 0 →
        ‖w‖ ≤ δ * ‖z‖ ^ K := by
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hA : ∀ᶠ z in 𝓝 0, ∀ y, ‖contactAverage f m y z‖ ≤ δ / 2 * ‖‖z‖ ^ K‖ :=
    eventually_all.2 fun y ↦
      isLittleO_iff.1 (isC1LittleOPow_contactAverage hf m y).isLittleO (half_pos hδ)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hA,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with z hz hAz hz1 w hw
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  have hlt : s * ‖w - contactAverage f m y z‖ < 2 * ‖z‖ ^ m := by
    by_contra! h
    exact hy (branchCorrection_eq_zero_of_le_norm hs0.le hz (by rwa [hχ']))
  have hAy := hAz y
  rw [norm_pow, norm_norm] at hAy
  rw [mem_ball_zero_iff] at hz1
  have hpow : ‖z‖ ^ m ≤ ‖z‖ ^ K := pow_le_pow_of_le_one (norm_nonneg z) hz1.le hKm
  have h4 : 4 * ‖w - contactAverage f m y z‖ ≤ δ * (s * ‖w - contactAverage f m y z‖) := by
    rw [← mul_assoc]
    gcongr
    rwa [div_le_iff₀' hδ] at hs
  have h5 : δ * (s * ‖w - contactAverage f m y z‖) ≤ δ * (2 * ‖z‖ ^ K) :=
    mul_le_mul_of_nonneg_left (by linarith) hδ.le
  have h6 := norm_le_norm_add_norm_sub' w (contactAverage f m y z)
  linarith

variable (hf : ∀ x, IsC1LittleOPow (f x) K)
  (hlead : ∀ x y, HasLeadingMonomialOrEqZero fun z ↦ f x z - f y z)
  (hrot : ∀ ζ : rootsOfUnity K ℂ, ∃ σ : Equiv.Perm I, ∀ x z, f (σ x) z = f x (ζ • z))
include hf hlead hrot

/-- **The inductive step.** The difference of two consecutive averages is, up to a monomial,
realized by a correction. -/
private theorem exists_isConeCorrection_sub {l : ℕ} (hKl : K ≤ l) (hδ : 0 < δ) :
    ∃ (G : ℂ × W → W) (c : I → W), IsConeCorrection f K δ (fun x z ↦ contactAverage f (l + 1) x z -
      contactAverage f l x z - z ^ (l + 1) • c x) G := by
  choose c hc using exists_contactAverage_succ_sub hlead l
  have hcc (x y : I) (h : Contact f (l + 1) x y) : c x = c y := by
    refine eq_of_isLittleO_sub_pow_smul (hc x).isLittleO ?_
    rw [h.contactAverage_eq, (h.mono l.le_succ).contactAverage_eq]
    exact (hc y).isLittleO
  set r : I → ℂ → W := fun x z ↦ contactAverage f (l + 1) x z -
    contactAverage f l x z - z ^ (l + 1) • c x with hr
  have hrc (x y : I) (h : Contact f (l + 1) x y) : r x = r y := by
    rw [hr]
    simp only [hcc x y h, h.contactAverage_eq, (h.mono l.le_succ).contactAverage_eq]
  let χ : ContDiffBump (0 : W) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨s, hsep, hs⟩ := ((eventually_le_norm_sub_contactAverage hlead l.succ_ne_zero 2).and
    (eventually_ge_atTop (4 / δ))).exists
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hG : IsLittleOPowProd K fun p ↦ ∑ x, branchCorrection χ s (l + 1)
      (contactAverage f (l + 1) x) (((contactClass f (l + 1) x).card : ℂ)⁻¹ • r x) p :=
    .sum fun x _ ↦ isLittleOPowProd_branchCorrection hs0 (hKl.trans l.le_succ)
      (isC1LittleOPow_contactAverage hf _ x) ((hc x).const_smul _)
  refine ⟨_, c, hG, fun z w ζ ↦ ?_, norm_le_of_ne_zero_of_nhdsNE (NeZero.ne K) hG
    (sum_branchCorrection_norm_le rfl hf (hKl.trans l.le_succ) hδ hs),
    fun x ↦ sum_branchCorrection_apply_branch rfl rfl hs0 l.succ_ne_zero hc hrc x hsep⟩
  obtain ⟨σ, hσ⟩ := hrot ζ
  have hζ := Complex.norm_eq_one_of_mem_rootsOfUnity ζ.property
  have hσ' (x : I) (z : ℂ) : f (σ x) z = f x (((ζ : ℂˣ) : ℂ) * z) := hσ x z
  have hcσ (x : I) : c (σ x) = ((ζ : ℂˣ) : ℂ) ^ (l + 1) • c x := by
    have ht : Tendsto (fun z : ℂ ↦ ((ζ : ℂˣ) : ℂ) * z) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul ((ζ : ℂˣ) : ℂ)).tendsto 0
    refine eq_of_isLittleO_sub_pow_smul (hc (σ x)).isLittleO ?_
    refine ((hc x).isLittleO.comp_tendsto ht).congr (fun z ↦ ?_) fun z ↦ ?_
    · simp only [Function.comp_apply, contactAverage_rotate hζ hσ', mul_pow, smul_smul]
      rw [mul_comm (z ^ (l + 1))]
    · simp [hζ]
  have hrσ (x : I) : r (σ x) z = r x (ζ • z) := by
    simp only [hr, contactAverage_rotate hζ hσ', hcσ, Subgroup.smul_def, Units.smul_def,
      smul_eq_mul, mul_pow, smul_smul]
    rw [mul_comm (z ^ (l + 1))]
  refine (Finset.sum_congr rfl fun x _ ↦ ?_).trans (Equiv.sum_comp σ _)
  rw [branchCorrection_apply, branchCorrection_apply, Pi.smul_apply, Pi.smul_apply, hrσ,
    contactAverage_rotate hζ hσ', contactClass_rotate hζ hσ', Finset.card_map]
  simp [Subgroup.smul_def, Units.smul_def, hζ]

/-- The first `n - K` steps together. -/
private theorem exists_isConeCorrection {n : ℕ} (hKn : K ≤ n) (hδ : 0 < δ) :
    ∃ (G : ℂ × W → W) (c : I → ℕ → W), IsConeCorrection f K δ (fun x z ↦
      contactAverage f n x z - ∑ m ∈ Finset.Ioc K n, z ^ m • c x m) G := by
  induction n, hKn using Nat.le_induction with
  | base =>
    obtain ⟨G, hG⟩ := exists_isConeCorrection_contactAverage hf hrot hδ
    exact ⟨G, 0, by simpa using hG⟩
  | succ n hKn ih =>
    obtain ⟨G, c, hG⟩ := ih
    obtain ⟨G', c', hG'⟩ := exists_isConeCorrection_sub hf hlead hrot hKn hδ
    refine ⟨fun p ↦ G p + G' p, fun x ↦ Function.update (c x) (n + 1) (c' x), ?_⟩
    convert hG.add hG' using 1
    funext x z
    have h : ∑ m ∈ Finset.Ioc K n, z ^ m • Function.update (c x) (n + 1) (c' x) m =
        ∑ m ∈ Finset.Ioc K n, z ^ m • c x m :=
      Finset.sum_congr rfl fun m hm ↦ by
        rw [Function.update_of_ne ((Finset.mem_Ioc.1 hm).2.trans_lt n.lt_succ_self).ne]
    rw [Finset.sum_Ioc_succ_top (by omega), h]
    simp only [Pi.add_apply, Function.update_self]
    abel

end Correction

/-- **One rotation-invariant correction for a family of branches.** Let `f x`, for `x` in a finite
type, be functions of a complex variable which are `o(‖z‖ ^ K)` to first order and whose pairwise
differences vanish near `0` or have a nonzero leading monomial. If the rotations by the `K`-th
roots of unity permute the family, then there is a function `G (z, w)`, invariant under these
rotations and `o(‖z‖ ^ K)` to first order, such that `f x z - G (z, f x z)` is a polynomial
in `z` with exponents greater than `K`, for every `x`. It can be supported in an arbitrarily thin
cone `‖w‖ ≤ δ ‖z‖ ^ K`. -/
theorem exists_isLittleOPowProd_apply_eq_sub_sum [FiniteDimensional ℂ W] {I : Type*} [Finite I]
    {K : ℕ} [NeZero K] {f : I → ℂ → W} (hf : ∀ x, IsC1LittleOPow (f x) K)
    (hlead : ∀ x y, HasLeadingMonomialOrEqZero fun z ↦ f x z - f y z)
    (hrot : ∀ ζ : rootsOfUnity K ℂ, ∃ σ : Equiv.Perm I, ∀ x z, f (σ x) z = f x (ζ • z))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (G : ℂ × W → W) (N : ℕ) (c : I → ℕ → W), IsLittleOPowProd K G ∧
      (∀ z w, ∀ ζ : rootsOfUnity K ℂ, G (ζ • z, w) = G (z, w)) ∧
      (∀ᶠ z in 𝓝 0, ∀ w, G (z, w) ≠ 0 → ‖w‖ ≤ δ * ‖z‖ ^ K) ∧
      ∀ x, ∀ᶠ z in 𝓝 0, G (z, f x z) = f x z - ∑ m ∈ Finset.Ioc K N, z ^ m • c x m := by
  cases nonempty_fintype I
  obtain ⟨N, hN, hKN⟩ := ((eventually_contactAverage_eventuallyEq hlead).and
    (eventually_ge_atTop K)).exists
  obtain ⟨G, c, hG⟩ := exists_isConeCorrection hf hlead hrot hKN hδ
  refine ⟨G, N, c, hG.isLittleO, hG.smul_apply, hG.norm_le_of_ne_zero, fun x ↦ ?_⟩
  filter_upwards [hG.apply_branch x, hN x] with z hz hz'
  rw [hz, hz']

end TauCeti
