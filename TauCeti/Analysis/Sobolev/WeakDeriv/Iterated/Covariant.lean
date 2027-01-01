/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Iterated.Bounds

/-!
# Iterated weak covariant derivatives

Let `Γ x v` be an operator on `F`, for every point `x` and every direction `v` of `E`: the
connection form of the connection `D = ∇ + Γ` on `F`-valued functions. The covariant derivative of
`u` in the constant direction `v` is `D_v u = ∂_v u + Γ_v u`. This file defines its iterates in the
weak sense and compares their bounds with those of ordinary weak derivatives. A connection form is
linear in `v`, but nothing here depends on that, so `Γ` is a function `E → E → F →L[ℝ] F`.

`TauCeti.HasWeakIteratedCovariantDerivOn μ Ω Γ u u' v` says that `u'` is the iterated covariant
derivative `D_{v (n-1)} ⋯ D_{v 0} u`. Unlike
`TauCeti.HasWeakIteratedLineDerivOn`, this predicate requires the intermediate covariant
derivatives to exist, since covariant derivatives in different directions do not commute and the
connection form is not smooth enough to be moved to a test function.

If the covariant derivatives of `u` of order `j ≤ n` are bounded in `L^{q j}`, the ordinary weak
derivatives of `Γ` of order `i < n` are bounded in `L^{p i}`, and
`1 / p i + 1 / q j = 1 / q (i + j + 1)`, then the ordinary weak derivatives of `u` of order `j ≤ n`
are bounded in `L^{q j}`, for finite `p` and `q` with `q ≥ 1`. For a connection in dimension `d` the
exponents `p i = d / (i + 1)` and `q j = d / (j + 2)` satisfy this relation.

## Main definitions

* `TauCeti.HasWeakIteratedCovariantDerivOn`: iterated weak covariant derivatives.

## Main statements

* `TauCeti.hasWeakIteratedCovariantDerivOn_one_iff`: a single covariant derivative.
* `TauCeti.HasWeakIteratedCovariantDerivOn.hasWeakIteratedLineDerivOn_of_zero`: for `Γ = 0` the
  covariant derivatives are iterated weak derivatives.
* `TauCeti.HasWeakIteratedCovariantDerivOn.add`, `TauCeti.HasWeakIteratedCovariantDerivOn.sub`,
  `TauCeti.HasWeakIteratedCovariantDerivOn.const_smul`: linearity.
* `TauCeti.HasWeakIteratedCovariantDerivOn.ae_eq`: uniqueness almost everywhere.
* `TauCeti.HasWeakDerivBoundsOn.of_hasWeakIteratedCovariantDerivOn`: bounds for covariant
  derivatives give bounds for ordinary derivatives.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Section 1.
-/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} {Ω Ω' : Opens E} {n : ℕ}
  {Γ Γ' : E → E → F →L[ℝ] F} {u u' w w' : E → F}

/-- `HasWeakIteratedCovariantDerivOn μ Ω Γ u u' v` says that `u'` is the **iterated weak covariant
derivative** `D_{v (n-1)} ⋯ D_{v 0} u` of `u` on `Ω`, where `D_e u = ∂_e u + Γ_e u`. For `n = 0`
this means that `u` is locally integrable, with values in a complete space, and agrees with `u'`
almost everywhere on `Ω`. For `n + 1` directions there is a first covariant derivative `u₁ = D_{v
0} u`, that is, `u` has the weak directional derivative `u₁ - Γ_{v 0} u`, and `u'` is the iterated
covariant derivative of `u₁` in the remaining directions. -/
def HasWeakIteratedCovariantDerivOn (μ : Measure E) (Ω : Opens E) (Γ : E → E → F →L[ℝ] F) :
    ∀ {n : ℕ}, (E → F) → (E → F) → (Fin n → E) → Prop
  | 0, u, u', _ => CompleteSpace F ∧ LocallyIntegrableOn u Ω μ ∧ u =ᵐ[μ.restrict Ω] u'
  | _ + 1, u, u', v => ∃ u₁ : E → F,
      HasWeakLineDerivOn μ Ω u (fun x => u₁ x - Γ x (v 0) (u x)) (v 0) ∧
        HasWeakIteratedCovariantDerivOn μ Ω Γ u₁ u' (Fin.tail v)

/-- The covariant derivative of order zero. -/
theorem hasWeakIteratedCovariantDerivOn_fin_zero_iff {v : Fin 0 → E} :
    HasWeakIteratedCovariantDerivOn μ Ω Γ u u' v ↔
      CompleteSpace F ∧ LocallyIntegrableOn u Ω μ ∧ u =ᵐ[μ.restrict Ω] u' :=
  Iff.rfl

/-- The covariant derivative of order `n + 1` is that of order `n` of a first covariant
derivative. -/
theorem hasWeakIteratedCovariantDerivOn_succ_iff {v : Fin (n + 1) → E} :
    HasWeakIteratedCovariantDerivOn μ Ω Γ u u' v ↔ ∃ u₁ : E → F,
      HasWeakLineDerivOn μ Ω u (fun x => u₁ x - Γ x (v 0) (u x)) (v 0) ∧
        HasWeakIteratedCovariantDerivOn μ Ω Γ u₁ u' (Fin.tail v) :=
  Iff.rfl

namespace HasWeakIteratedCovariantDerivOn

/-- The codomain of a weak covariant derivative is complete. -/
theorem completeSpace {v : Fin n → E} (h : HasWeakIteratedCovariantDerivOn μ Ω Γ u u' v) :
    CompleteSpace F := by
  cases n with
  | zero => exact h.1
  | succ n => exact h.choose_spec.1.completeSpace

/-- A function with a weak covariant derivative on `Ω` is locally integrable on `Ω`. -/
theorem locallyIntegrableOn {v : Fin n → E} (h : HasWeakIteratedCovariantDerivOn μ Ω Γ u u' v) :
    LocallyIntegrableOn u Ω μ := by
  cases n with
  | zero => exact h.2.1
  | succ n => exact h.choose_spec.1.locallyIntegrableOn

/-- An iterated weak covariant derivative on `Ω` is locally integrable on `Ω`. -/
theorem locallyIntegrableOn_deriv {v : Fin n → E}
    (h : HasWeakIteratedCovariantDerivOn μ Ω Γ u u' v) : LocallyIntegrableOn u' Ω μ := by
  induction n generalizing u with
  | zero => exact h.2.1.congr h.2.2
  | succ n ih =>
    obtain ⟨_, -, h⟩ := h
    exact ih h

/-- An iterated weak covariant derivative on `Ω` is one on every smaller open set. -/
theorem mono {v : Fin n → E} (h : HasWeakIteratedCovariantDerivOn μ Ω Γ u u' v) (hΩ : Ω' ≤ Ω) :
    HasWeakIteratedCovariantDerivOn μ Ω' Γ u u' v := by
  induction n generalizing u with
  | zero => exact ⟨h.1, h.2.1.mono_set hΩ, ae_restrict_of_ae_restrict_of_subset hΩ h.2.2⟩
  | succ n ih =>
    obtain ⟨u₁, hu₁, h⟩ := h
    exact ⟨u₁, hu₁.mono hΩ, ih h⟩

/-- Replacing `u` by a function agreeing with it almost everywhere on `Ω` preserves its iterated
weak covariant derivatives. -/
theorem congr_ae {v : Fin n → E} (h : HasWeakIteratedCovariantDerivOn μ Ω Γ u u' v)
    (hw : u =ᵐ[μ.restrict Ω] w) : HasWeakIteratedCovariantDerivOn μ Ω Γ w u' v := by
  cases n with
  | zero => exact ⟨h.1, h.2.1.congr hw, hw.symm.trans h.2.2⟩
  | succ n =>
    obtain ⟨u₁, hu₁, h⟩ := h
    refine ⟨u₁, (hu₁.congr_ae hw).congr_ae_deriv ?_, h⟩
    filter_upwards [hw] with x hx
    rw [hx]

/-- Replacing `u'` by a function agreeing with it almost everywhere on `Ω` preserves the iterated
weak covariant derivative. -/
theorem congr_ae_deriv {v : Fin n → E} (h : HasWeakIteratedCovariantDerivOn μ Ω Γ u u' v)
    (hw : u' =ᵐ[μ.restrict Ω] w) : HasWeakIteratedCovariantDerivOn μ Ω Γ u w v := by
  induction n generalizing u with
  | zero => exact ⟨h.1, h.2.1, h.2.2.trans hw⟩
  | succ n ih =>
    obtain ⟨u₁, hu₁, h⟩ := h
    exact ⟨u₁, hu₁, ih h⟩

/-- Iterated weak covariant derivatives only depend on the connection form up to equality almost
everywhere on `Ω`, in each direction. -/
theorem congr_ae_connection {v : Fin n → E} (h : HasWeakIteratedCovariantDerivOn μ Ω Γ u u' v)
    (hΓ : ∀ e, (fun x => Γ x e) =ᵐ[μ.restrict Ω] fun x => Γ' x e) :
    HasWeakIteratedCovariantDerivOn μ Ω Γ' u u' v := by
  induction n generalizing u with
  | zero => exact h
  | succ n ih =>
    obtain ⟨u₁, hu₁, h⟩ := h
    refine ⟨u₁, hu₁.congr_ae_deriv ?_, ih h⟩
    filter_upwards [hΓ (v 0)] with x hx
    rw [hx]

/-- Weak covariant differentiation commutes with multiplication by a real number. -/
theorem const_smul {v : Fin n → E} (h : HasWeakIteratedCovariantDerivOn μ Ω Γ u u' v) (c : ℝ) :
    HasWeakIteratedCovariantDerivOn μ Ω Γ (c • u) (c • u') v := by
  induction n generalizing u with
  | zero => exact ⟨h.1, fun x hx => (h.2.1 x hx).smul c, h.2.2.const_smul c⟩
  | succ n ih =>
    obtain ⟨u₁, hu₁, h⟩ := h
    refine ⟨c • u₁, ?_, ih h⟩
    convert hu₁.const_smul c using 1
    ext x
    simp [smul_sub]

/-- Weak covariant differentiation commutes with negation. -/
theorem neg {v : Fin n → E} (h : HasWeakIteratedCovariantDerivOn μ Ω Γ u u' v) :
    HasWeakIteratedCovariantDerivOn μ Ω Γ (-u) (-u') v := by
  simpa only [neg_one_smul] using h.const_smul (-1)

/-- Weak covariant differentiation is additive. -/
theorem add [OpensMeasurableSpace E] {v : Fin n → E}
    (h : HasWeakIteratedCovariantDerivOn μ Ω Γ u u' v)
    (h' : HasWeakIteratedCovariantDerivOn μ Ω Γ w w' v) :
    HasWeakIteratedCovariantDerivOn μ Ω Γ (u + w) (u' + w') v := by
  induction n generalizing u w with
  | zero => exact ⟨h.1, h.2.1.add h'.2.1, h.2.2.add h'.2.2⟩
  | succ n ih =>
    obtain ⟨u₁, hu₁, h⟩ := h
    obtain ⟨w₁, hw₁, h'⟩ := h'
    refine ⟨u₁ + w₁, ?_, ih h h'⟩
    convert hu₁.add hw₁ using 1
    ext x
    simp only [Pi.add_apply, map_add]
    abel

/-- Weak covariant differentiation is compatible with subtraction. -/
theorem sub [OpensMeasurableSpace E] {v : Fin n → E}
    (h : HasWeakIteratedCovariantDerivOn μ Ω Γ u u' v)
    (h' : HasWeakIteratedCovariantDerivOn μ Ω Γ w w' v) :
    HasWeakIteratedCovariantDerivOn μ Ω Γ (u - w) (u' - w') v := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

end HasWeakIteratedCovariantDerivOn

/-- The zero function has iterated weak covariant derivative `0` along every family of
directions. -/
@[simp]
theorem hasWeakIteratedCovariantDerivOn_zero [CompleteSpace F] {v : Fin n → E} :
    HasWeakIteratedCovariantDerivOn μ Ω Γ 0 0 v := by
  induction n with
  | zero => exact ⟨‹_›, locallyIntegrableOn_zero, .rfl⟩
  | succ n ih =>
    refine ⟨0, ?_, ih⟩
    convert hasWeakLineDerivOn_zero (μ := μ) (Ω := Ω) (F := F) (v := v 0) using 1
    ext x
    simp

/-- The covariant derivative along a single direction `e` is the function `u'` for which
`u' - Γ_e u` is the weak directional derivative of `u`. -/
@[simp]
theorem hasWeakIteratedCovariantDerivOn_one_iff {v : Fin 1 → E} :
    HasWeakIteratedCovariantDerivOn μ Ω Γ u u' v ↔ LocallyIntegrableOn u' Ω μ ∧
      HasWeakLineDerivOn μ Ω u (fun x => u' x - Γ x (v 0) (u x)) (v 0) := by
  refine ⟨fun h => ⟨h.locallyIntegrableOn_deriv, ?_⟩, fun ⟨hu', h⟩ =>
    ⟨u', h, h.completeSpace, hu', .rfl⟩⟩
  obtain ⟨u₁, hu₁, -, -, h⟩ := h
  refine hu₁.congr_ae_deriv ?_
  filter_upwards [h] with x hx
  rw [hx]

/-- For the connection form `Γ = 0`, an iterated weak covariant derivative is an iterated weak
derivative. -/
theorem HasWeakIteratedCovariantDerivOn.hasWeakIteratedLineDerivOn_of_zero {v : Fin n → E}
    (h : HasWeakIteratedCovariantDerivOn μ Ω 0 u u' v) :
    HasWeakIteratedLineDerivOn μ Ω u u' v := by
  induction n generalizing u with
  | zero =>
    have := h.1
    exact (hasWeakIteratedLineDerivOn_self h.2.1 v).congr_ae_deriv h.2.2
  | succ n ih =>
    obtain ⟨u₁, hu₁, h⟩ := h
    have hu₁' : HasWeakLineDerivOn μ Ω u u₁ (v 0) := by simpa using hu₁
    simpa using HasWeakIteratedLineDerivOn.cons hu₁' (ih h)

section Uniqueness

variable [BorelSpace E] [FiniteDimensional ℝ E]

/-- Two first covariant derivatives of `u` in the direction `e` agree almost everywhere on `Ω`. -/
private theorem ae_eq_of_hasWeakLineDerivOn_sub {u₁ u₂ : E → F} {e : E}
    (h₁ : HasWeakLineDerivOn μ Ω u (fun x => u₁ x - Γ x e (u x)) e)
    (h₂ : HasWeakLineDerivOn μ Ω u (fun x => u₂ x - Γ x e (u x)) e) :
    u₁ =ᵐ[μ.restrict Ω] u₂ := by
  have h₁' := (hasWeakIteratedLineDerivOn_one_iff fun _ => e).2 h₁
  have h₂' := (hasWeakIteratedLineDerivOn_one_iff fun _ => e).2 h₂
  filter_upwards [h₁'.ae_eq h₂'] with x hx
  exact sub_left_injective hx

/-- **An iterated weak covariant derivative is unique almost everywhere** on `Ω`. -/
theorem HasWeakIteratedCovariantDerivOn.ae_eq {v : Fin n → E}
    (h : HasWeakIteratedCovariantDerivOn μ Ω Γ u u' v)
    (h' : HasWeakIteratedCovariantDerivOn μ Ω Γ u w v) : u' =ᵐ[μ.restrict Ω] w := by
  induction n generalizing u with
  | zero => exact h.2.2.symm.trans h'.2.2
  | succ n ih =>
    obtain ⟨u₁, hu₁, h⟩ := h
    obtain ⟨u₂, hu₂, h'⟩ := h'
    exact ih h (h'.congr_ae (ae_eq_of_hasWeakLineDerivOn_sub hu₂ hu₁))

end Uniqueness

section Comparison

variable [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

/-- The bounds for the product `Γ_e u` of a connection form and a function. -/
private theorem HasWeakDerivBoundsOn.apply_connection {p q : ℕ → ℝ≥0∞} {K N : ℝ≥0}
    (hp : ∀ i ≤ n, p i ≠ ∞) (hq : ∀ i ≤ n, q i ≠ ∞)
    (hq1 : ∀ k ≤ n, 1 ≤ q (k + 1))
    (hpq : ∀ i j, i + j ≤ n → ENNReal.HolderTriple (p i) (q j) (q (i + j + 1))) {e : E}
    (hΓ : HasWeakDerivBoundsOn μ Ω n p (K * ‖e‖₊) fun x => Γ x e)
    (hu : HasWeakDerivBoundsOn μ Ω n q N u) :
    HasWeakDerivBoundsOn μ Ω n (fun j => q (j + 1)) (2 ^ n * (K * ‖e‖₊) * N)
      fun x => Γ x e (u x) := by
  have := hu.completeSpace
  refine (HasWeakDerivBoundsOn.bilin (ContinuousLinearMap.id ℝ (F →L[ℝ] F)) hp hq hq1 hpq hΓ
    hu).mono le_rfl le_rfl ?_
  have h1 : ‖ContinuousLinearMap.id ℝ (F →L[ℝ] F)‖₊ ≤ 1 := ContinuousLinearMap.norm_id_le
  calc 2 ^ n * ‖ContinuousLinearMap.id ℝ (F →L[ℝ] F)‖₊ * (K * ‖e‖₊) * N
      ≤ 2 ^ n * 1 * (K * ‖e‖₊) * N := by gcongr
    _ = 2 ^ n * (K * ‖e‖₊) * N := by rw [mul_one]

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- The content of a bound for the covariant derivative of order zero. -/
private theorem eLpNorm_le_of_hasWeakIteratedCovariantDerivOn_zero {q : ℝ≥0∞} {M : ℝ≥0}
    (hu : ∀ v : Fin 0 → E, ∃ w : E → F, HasWeakIteratedCovariantDerivOn μ Ω Γ u w v ∧
      eLpNorm w q (μ.restrict Ω) ≤ (M * ∏ i, ‖v i‖₊ : ℝ≥0)) :
    CompleteSpace F ∧ LocallyIntegrableOn u Ω μ ∧ eLpNorm u q (μ.restrict Ω) ≤ M := by
  obtain ⟨w, hw, hwM⟩ := hu Fin.elim0
  refine ⟨hw.completeSpace, hw.locallyIntegrableOn, ?_⟩
  rw [eLpNorm_congr_ae hw.2.2]
  simpa using hwM

/-- **Bounds for covariant derivatives give bounds for ordinary derivatives.** Let the weak
derivatives of `Γ_e` of order `i < n` be bounded by `K ‖e‖` in `L^{p i}(Ω)`, for every `e`, and
let the iterated covariant derivatives of `u` of order `j ≤ n` in all directions be bounded by `M`
in `L^{q j}(Ω)`, where `p` and `q` are finite, `q j ≥ 1` and `1 / p i + 1 / q j = 1 / q (i + j +
1)`. Then the weak derivatives of `u` of order `j ≤ n` are bounded by `(1 + 2ⁿ K)ⁿ M` in `L^{q
j}(Ω)`. -/
theorem HasWeakDerivBoundsOn.of_hasWeakIteratedCovariantDerivOn {p q : ℕ → ℝ≥0∞} {K M : ℝ≥0}
    (hp : ∀ i < n, p i ≠ ∞) (hq : ∀ i < n, q i ≠ ∞) (hq1 : ∀ k ≤ n, 1 ≤ q k)
    (hpq : ∀ i j, i + j + 1 ≤ n → ENNReal.HolderTriple (p i) (q j) (q (i + j + 1)))
    (hΓ : ∀ k < n, ∀ e : E, HasWeakDerivBoundsOn μ Ω k p (K * ‖e‖₊) fun x => Γ x e)
    (hu : ∀ j ≤ n, ∀ v : Fin j → E, ∃ w : E → F, HasWeakIteratedCovariantDerivOn μ Ω Γ u w v ∧
      eLpNorm w (q j) (μ.restrict Ω) ≤ (M * ∏ i, ‖v i‖₊ : ℝ≥0)) :
    HasWeakDerivBoundsOn μ Ω n q ((1 + 2 ^ n * K) ^ n * M) u := by
  induction n generalizing u M q with
  | zero =>
    have h0 := eLpNorm_le_of_hasWeakIteratedCovariantDerivOn_zero (hu 0 le_rfl)
    exact hasWeakDerivBoundsOn_zero_iff.2 (by simpa using h0)
  | succ n ih =>
    obtain ⟨_, -, hu0⟩ := eLpNorm_le_of_hasWeakIteratedCovariantDerivOn_zero (hu 0 (by lia))
    have hΓn := fun k (hk : k < n) => hΓ k (by lia)
    have hun := ih (fun i hi => hp i (by lia)) (fun i hi => hq i (by lia))
      (fun i hi => hq1 i (by lia)) (fun i j hij => hpq i j (by lia)) hΓn
      (fun j hj => hu j (by lia))
    have hK : (1 + 2 ^ n * K) ≤ 1 + 2 ^ (n + 1) * K := by
      gcongr
      · exact one_le_two
      · exact Nat.le_succ n
    refine hasWeakDerivBoundsOn_succ_iff.2 ⟨hu0.trans (ENNReal.coe_le_coe.2
      (le_mul_of_one_le_left zero_le (one_le_pow₀ (by simp)))), fun e => ?_⟩
    -- The first covariant derivative in the direction `e`, which does not depend on `v`.
    obtain ⟨-, ⟨u₁, hu₁, -⟩, -⟩ := hu 1 (by lia) fun _ => e
    have hu₁B : HasWeakDerivBoundsOn μ Ω n (fun j => q (j + 1))
        ((1 + 2 ^ n * K) ^ n * (M * ‖e‖₊)) u₁ := by
      have hcov : ∀ j ≤ n, ∀ v : Fin j → E, ∃ w : E → F,
          HasWeakIteratedCovariantDerivOn μ Ω Γ u₁ w v ∧
            eLpNorm w (q (j + 1)) (μ.restrict Ω) ≤ (M * ‖e‖₊ * ∏ i, ‖v i‖₊ : ℝ≥0) := by
        intro j hj v
        obtain ⟨w, hw, hwM⟩ := hu (j + 1) (by lia) (Fin.cons e v)
        obtain ⟨u₂, hu₂, hw⟩ := hasWeakIteratedCovariantDerivOn_succ_iff.1 hw
        rw [Fin.cons_zero] at hu₂
        rw [Fin.tail_cons] at hw
        exact ⟨w, hw.congr_ae (ae_eq_of_hasWeakLineDerivOn_sub hu₂ hu₁),
          by simpa [Fin.prod_univ_succ, mul_assoc] using hwM⟩
      have hpq' : ∀ i j, i + j + 1 ≤ n →
          ENNReal.HolderTriple (p i) (q (j + 1)) (q (i + j + 1 + 1)) := fun i j hij =>
        hpq i (j + 1) (by lia)
      exact ih (q := fun j => q (j + 1)) (fun i hi => hp i (by lia)) (fun i hi => hq _ (by lia))
        (fun i hi => hq1 _ (by lia)) hpq' hΓn hcov
    refine ⟨_, hu₁, ?_⟩
    have hprod := HasWeakDerivBoundsOn.apply_connection (fun i hi => hp i (by lia))
      (fun i hi => hq i (by lia)) (fun k hk => hq1 _ (by lia)) (fun i j hij => hpq i j (by lia))
      (hΓ n (by lia) e) hun
    refine (hu₁B.sub (fun j hj => hq1 _ (by lia)) hprod).mono le_rfl le_rfl ?_
    calc (1 + 2 ^ n * K) ^ n * (M * ‖e‖₊) + 2 ^ n * (K * ‖e‖₊) * ((1 + 2 ^ n * K) ^ n * M)
        = (1 + 2 ^ n * K) ^ (n + 1) * M * ‖e‖₊ := by ring
      _ ≤ (1 + 2 ^ (n + 1) * K) ^ (n + 1) * M * ‖e‖₊ := by gcongr

end Comparison

end TauCeti
