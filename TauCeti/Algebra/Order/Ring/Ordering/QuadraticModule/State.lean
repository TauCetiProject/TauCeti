/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.Ring.Ordering.QuadraticModule.Basic
import Mathlib.Analysis.Convex.Cone.Extension
import TauCeti.Algebra.Algebra.Basic
import TauCeti.Analysis.Convex.Extreme
public import TauCeti.Analysis.Convex.KreinMilman

/-!
# States of an Archimedean cone and pure states

Let `A` be a commutative real algebra and `Q ⊆ A`. A *state* of `Q` (`TauCeti.states Q`) is a
real linear functional `φ` on `A` with `φ 1 = 1` and `φ ≥ 0` on `Q`; the *characters* of `A`
nonnegative on `Q` (`TauCeti.charactersOn Q`) are the real algebra homomorphisms `A → ℝ` that
are nonnegative on `Q`, and each of them is a state. For `A` a polynomial algebra these are the
evaluations at the points of the set where `Q` is nonnegative.

If `Q` is a convex cone containing `1` and Archimedean (every `a` has `c - a ∈ Q` for some real
`c`), then every element `a ∉ Q` is nonpositive under some state
(`TauCeti.exists_mem_states_nonpos`), and even under an extreme point of the states, a *pure
state* (`TauCeti.exists_mem_extremePoints_states_nonpos`).

The separation extends the functional `c • 1 ↦ c` from the line through `1` by the M. Riesz
extension theorem (`riesz_extension`) to a functional nonnegative on the cone
`{q - t • a | q ∈ Q, 0 ≤ t}`, which does not contain `-1`. For pure states, the values of states
at `b` lie between `-c'` and `c` whenever `c - b ∈ Q` and `c' + b ∈ Q`, so the states, viewed in
the product space `A → ℝ`, form a closed subset of a product of compact intervals
(`TauCeti.isCompact_image_states`). A continuous linear functional attains its minimum on a
nonempty compact set at an extreme point (`IsCompact.exists_mem_extremePoints_isMinOn`), and
extreme points pass back along the injective coercion `(A →ₗ[ℝ] ℝ) → (A → ℝ)`.

## Main definitions

* `TauCeti.states Q`: the states of `Q`.
* `TauCeti.charactersOn Q`: the characters of `A` nonnegative on `Q`.

## Main results

* `TauCeti.convex_states`, `TauCeti.states_anti`, `TauCeti.charactersOn_anti`: the states form
  a convex set; states and characters are antitone in `Q`.
* `TauCeti.eq_smul_of_mem_extremePoints_states`: a functional between `0` and a pure state `φ` on
  `Q` is a multiple of `φ`.
* `TauCeti.toLinearMap_mem_states_of_mem_charactersOn`: a character nonnegative on `Q` is a state
  of `Q`.
* `TauCeti.apply_le_of_mem_states`: a state of `Q` is at most `c` at `b` when `c - b ∈ Q`.
* `TauCeti.apply_mul_eq_of_mem_extremePoints_states`: a pure state `φ` of `Q` is multiplicative
  at `s` when `0 ≤ φ (s * q)` and `0 ≤ φ ((r - s) * q)` for all `q ∈ Q`.
* `TauCeti.eq_univ_of_neg_one_mem`: an Archimedean convex cone containing `1` and `-1` is the
  whole algebra.
* `TauCeti.exists_mem_states_nonpos`: for an Archimedean convex cone `Q` containing `1`, an
  element outside `Q` is nonpositive under some state.
* `TauCeti.isCompact_image_states`: for an Archimedean `Q`, the states are compact in the
  topology of pointwise convergence.
* `TauCeti.exists_mem_extremePoints_states_nonpos`: for an Archimedean convex cone `Q`
  containing `1`, an element outside `Q` is nonpositive under some pure state.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, 2017, §12.4,
  p. 299 (states), (12.10), p. 288 (characters), Proposition 12.11, p. 288 (separation by a
  state), and Proposition 12.32, pp. 299–300 (pure states).
-/

public section

noncomputable section

open Set

namespace TauCeti

section Module

variable {A : Type*} [AddCommMonoid A] [One A] [Module ℝ A]

/-- The **states** of a subset `Q` of a real vector space with a distinguished element `1`: the
linear functionals that are nonnegative on `Q` and take the value `1` at `1`. -/
def states (Q : Set A) : Set (A →ₗ[ℝ] ℝ) :=
  {φ | φ 1 = 1 ∧ ∀ q ∈ Q, 0 ≤ φ q}

/-- The defining formula of the states. -/
theorem states_def (Q : Set A) : states Q = {φ : A →ₗ[ℝ] ℝ | φ 1 = 1 ∧ ∀ q ∈ Q, 0 ≤ φ q} :=
  (rfl)

/-- A linear functional is a state of `Q` when it takes the value `1` at `1` and is nonnegative
on `Q`. -/
@[simp]
theorem mem_states {Q : Set A} {φ : A →ₗ[ℝ] ℝ} : φ ∈ states Q ↔ φ 1 = 1 ∧ ∀ q ∈ Q, 0 ≤ φ q :=
  Iff.rfl

/-- The states of a larger set are states of a smaller one. -/
theorem states_anti {Q Q' : Set A} (h : Q ⊆ Q') : states Q' ⊆ states Q :=
  fun _ hφ ↦ ⟨hφ.1, fun q hq ↦ hφ.2 q (h hq)⟩

/-- The states form a convex set. -/
theorem convex_states (Q : Set A) : Convex ℝ (states Q) := by
  intro φ hφ ψ hψ s t hs ht hst
  refine ⟨?_, fun q hq ↦ ?_⟩
  · simp [hφ.1, hψ.1, hst]
  · simpa using add_nonneg (mul_nonneg hs (hφ.2 q hq)) (mul_nonneg ht (hψ.2 q hq))

/-- **Functionals below a pure state.** If `φ` is a pure state of `Q`, an extreme point of its
states, a linear functional `ψ` with `0 ≤ ψ ≤ φ` on `Q` is the multiple `ψ 1 • φ` of `φ`. -/
theorem eq_smul_of_mem_extremePoints_states {Q : Set A} {φ ψ : A →ₗ[ℝ] ℝ}
    (hφ : φ ∈ (states Q).extremePoints ℝ) (hψ : ∀ q ∈ Q, 0 ≤ ψ q)
    (hψφ : ∀ q ∈ Q, ψ q ≤ φ q) : ψ = ψ 1 • φ := by
  -- For `t = ψ 1` and small `δ > 0`, `φ` is a proper convex combination of the states
  -- `(1 + δ t)⁻¹ • (φ + δ • ψ)` and `(1 - δ t)⁻¹ • (φ - δ • ψ)`.
  have hφ1 : φ 1 = 1 := (mem_states.1 hφ.1).1
  set t := ψ 1
  set δ : ℝ := (|t| + 1)⁻¹
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg t])
  have hδt : |δ * t| < 1 := by
    rw [abs_mul, abs_of_pos hδ, inv_mul_lt_one₀ (by positivity)]
    linarith
  have hp : 0 < 1 + δ * t := by linarith [neg_abs_le (δ * t)]
  have hm : 0 < 1 - δ * t := by linarith [le_abs_self (δ * t)]
  have hplus : (1 + δ * t)⁻¹ • (φ + δ • ψ) ∈ states Q := by
    refine mem_states.2 ⟨?_, fun q hq ↦ ?_⟩ <;>
      simp only [LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul, hφ1]
    · exact inv_mul_cancel₀ hp.ne'
    · exact mul_nonneg (inv_nonneg.2 hp.le) (add_nonneg ((hψ q hq).trans (hψφ q hq))
        (mul_nonneg hδ.le (hψ q hq)))
  have hminus : (1 - δ * t)⁻¹ • (φ - δ • ψ) ∈ states Q := by
    refine mem_states.2 ⟨?_, fun q hq ↦ ?_⟩ <;>
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul, hφ1]
    · exact inv_mul_cancel₀ hm.ne'
    · have : δ * ψ q ≤ φ q := (mul_le_of_le_one_left (hψ q hq) hδ1).trans (hψφ q hq)
      exact mul_nonneg (inv_nonneg.2 hm.le) (sub_nonneg.2 this)
  have hseg : φ ∈ openSegment ℝ ((1 + δ * t)⁻¹ • (φ + δ • ψ)) ((1 - δ * t)⁻¹ • (φ - δ • ψ)) := by
    refine ⟨(1 + δ * t) / 2, (1 - δ * t) / 2, by positivity, by positivity, by ring, ?_⟩
    rw [smul_smul, smul_smul, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_inv_cancel₀ hp.ne',
      mul_inv_cancel₀ hm.ne']
    module
  have h := ((mem_extremePoints.1 hφ).2 _ hplus _ hminus hseg).1
  -- `φ + δ • ψ = (1 + δ t) • φ`, so `δ • ψ = (δ t) • φ`.
  rw [inv_smul_eq_iff₀ hp.ne', add_smul, one_smul, add_right_inj, mul_smul] at h
  exact smul_right_injective _ hδ.ne' h

end Module

section Algebra

variable {A : Type*} [Semiring A] [Algebra ℝ A]

/-- The **characters** of `A` nonnegative on `Q`: the real algebra homomorphisms `A → ℝ` that
are nonnegative on `Q`. -/
def charactersOn (Q : Set A) : Set (A →ₐ[ℝ] ℝ) :=
  {χ | ∀ q ∈ Q, 0 ≤ χ q}

/-- The defining formula of the characters nonnegative on `Q`. -/
theorem charactersOn_def (Q : Set A) : charactersOn Q = {χ : A →ₐ[ℝ] ℝ | ∀ q ∈ Q, 0 ≤ χ q} :=
  (rfl)

/-- A character belongs to `charactersOn Q` when it is nonnegative on `Q`. -/
@[simp]
theorem mem_charactersOn {Q : Set A} {χ : A →ₐ[ℝ] ℝ} : χ ∈ charactersOn Q ↔ ∀ q ∈ Q, 0 ≤ χ q :=
  Iff.rfl

/-- The characters nonnegative on a larger set are nonnegative on a smaller one. -/
theorem charactersOn_anti {Q Q' : Set A} (h : Q ⊆ Q') : charactersOn Q' ⊆ charactersOn Q :=
  fun _ hχ q hq ↦ hχ q (h hq)

/-- A character nonnegative on `Q` is a state of `Q`. -/
theorem toLinearMap_mem_states_of_mem_charactersOn {Q : Set A} {χ : A →ₐ[ℝ] ℝ}
    (hχ : χ ∈ charactersOn Q) : χ.toLinearMap ∈ states Q :=
  ⟨map_one χ, hχ⟩

end Algebra

section Ring

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- A state of `Q` is at most `c` at `b` whenever `c - b ∈ Q`. -/
theorem apply_le_of_mem_states {Q : Set A} {φ : A →ₗ[ℝ] ℝ} (hφ : φ ∈ states Q) {b : A} {c : ℝ}
    (h : algebraMap ℝ A c - b ∈ Q) : φ b ≤ c := by
  simpa [Algebra.algebraMap_eq_smul_one, hφ.1] using hφ.2 _ h

/-- A pure state `φ` of `Q` is multiplicative at `s` if `0 ≤ φ (s * q)` and
`0 ≤ φ ((r - s) * q)` for all `q ∈ Q`, for some real `r`: then `b ↦ φ (s * b)` lies between `0`
and `r • φ` on `Q`, so it is a multiple of `φ` (`TauCeti.eq_smul_of_mem_extremePoints_states`). -/
theorem apply_mul_eq_of_mem_extremePoints_states {Q : Set A} {φ : A →ₗ[ℝ] ℝ}
    (hφ : φ ∈ (states Q).extremePoints ℝ) {s : A} (hs : ∀ q ∈ Q, 0 ≤ φ (s * q)) {r : ℝ}
    (hr : ∀ q ∈ Q, 0 ≤ φ ((algebraMap ℝ A r - s) * q)) (b : A) : φ (s * b) = φ s * φ b := by
  have hφQ : ∀ q ∈ Q, 0 ≤ φ q := (mem_states.1 hφ.1).2
  simp only [LinearMap.map_algebraMap_sub_mul, Algebra.algebraMap_self_apply, sub_nonneg] at hr
  -- Raise `r` to be positive.
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ∀ q ∈ Q, φ (s * q) ≤ r * φ q :=
    ⟨max r 1, by positivity, fun q hq ↦
      (hr q hq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hφQ q hq))⟩
  -- `ψ = r⁻¹ • φ (s * ·)` lies between `0` and `φ` on `Q`.
  obtain ⟨ψ, hψ⟩ : ∃ ψ : A →ₗ[ℝ] ℝ, ∀ x, ψ x = r⁻¹ * φ (s * x) :=
    ⟨r⁻¹ • (φ ∘ₗ LinearMap.mulLeft ℝ s), fun x ↦ by simp⟩
  have h := LinearMap.congr_fun (eq_smul_of_mem_extremePoints_states hφ
    (fun q hq ↦ by rw [hψ]; exact mul_nonneg (inv_nonneg.2 hr0.le) (hs q hq))
    (fun q hq ↦ by rw [hψ, inv_mul_le_iff₀ hr0]; exact hr q hq)) b
  rw [LinearMap.smul_apply, hψ, hψ, mul_one, smul_eq_mul, mul_assoc] at h
  exact mul_left_cancel₀ (inv_ne_zero hr0.ne') h

end Ring

section Archimedean

variable {A : Type*} [CommRing A] [Algebra ℝ A] {Q : Set A}

/-- For an Archimedean `Q`, the states of `Q`, as functions `A → ℝ`, form a compact set in the
product topology, the topology of pointwise convergence. -/
theorem isCompact_image_states (hA : IsArchimedeanCone Q) :
    IsCompact ((⇑) '' states Q : Set (A → ℝ)) := by
  choose c hc using isArchimedeanCone_def.1 hA
  have himage : ((⇑) '' states Q : Set (A → ℝ)) =
      range ((⇑) : (A →ₗ[ℝ] ℝ) → A → ℝ) ∩ ({f | f 1 = 1} ∩ ⋂ q ∈ Q, {f | 0 ≤ f q}) := by
    ext f
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    exact ⟨fun ⟨φ, hφ, h⟩ ↦ ⟨⟨φ, h⟩, h ▸ hφ⟩, fun ⟨⟨φ, h⟩, hφ⟩ ↦ ⟨φ, mem_states.2 (h ▸ hφ), h⟩⟩
  have hclosed : IsClosed ((⇑) '' states Q : Set (A → ℝ)) := by
    rw [himage]
    exact (LinearMap.isClosed_range_coe A ℝ (RingHom.id ℝ)).inter
      ((isClosed_eq (continuous_apply 1) continuous_const).inter
        (isClosed_biInter fun q _ ↦ isClosed_le continuous_const (continuous_apply q)))
  refine (isCompact_univ_pi fun b ↦ isCompact_Icc (a := -c (-b)) (b := c b)).of_isClosed_subset
    hclosed ?_
  rintro _ ⟨φ, hφ, rfl⟩ b -
  have := apply_le_of_mem_states hφ (hc (-b))
  rw [map_neg] at this
  exact ⟨by linarith, apply_le_of_mem_states hφ (hc b)⟩

/-- If `Q` is closed under addition and nonnegative scaling, contains `1` and `c • 1 = q - t • a`
with `q ∈ Q` and `t ≥ 0`, then `c ≥ 0`, unless `a ∈ Q` or `-1 ∈ Q`. -/
private theorem nonneg_of_smul_one_eq_sub (h1 : (1 : A) ∈ Q)
    (hadd : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ Q) (hsmul : ∀ c : ℝ, 0 ≤ c → ∀ a ∈ Q, c • a ∈ Q)
    {a q : A} {c t : ℝ} (ha : a ∉ Q) (hneg : (-1 : A) ∉ Q) (hq : q ∈ Q) (ht : 0 ≤ t)
    (hqt : c • (1 : A) = q - t • a) : 0 ≤ c := by
  by_contra hcneg
  rw [not_le] at hcneg
  rcases ht.eq_or_lt with rfl | htpos
  · -- `c • 1 = q` with `c < 0`, so `-1 = (-c)⁻¹ • q ∈ Q`.
    obtain rfl : q = c • 1 := by simpa using hqt.symm
    apply hneg
    simpa [smul_smul, inv_neg, inv_mul_cancel₀ hcneg.ne] using
      hsmul (-c)⁻¹ (inv_nonneg.2 (neg_nonneg.2 hcneg.le)) _ hq
  · -- `t • a = q - c • 1` with `t > 0` and `c < 0`, so `a ∈ Q`.
    apply ha
    have hta : t • a = q - c • 1 := by rw [hqt, sub_sub_cancel]
    have hat : a = t⁻¹ • q + (-(t⁻¹ * c)) • 1 := by
      rw [← inv_smul_smul₀ htpos.ne' a, hta]
      module
    rw [hat]
    exact hadd _ (hsmul _ (inv_nonneg.2 ht) q hq) _ (hsmul _ (neg_nonneg.2
      (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht) hcneg.le)) 1 h1)

variable (h1 : (1 : A) ∈ Q) (hadd : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ Q)
  (hsmul : ∀ c : ℝ, 0 ≤ c → ∀ a ∈ Q, c • a ∈ Q) (hA : IsArchimedeanCone Q)
include h1 hadd hsmul hA

/-- If `Q` is an Archimedean convex cone containing `1` and `-1`, then `Q = univ`. -/
theorem eq_univ_of_neg_one_mem (hm : (-1 : A) ∈ Q) : Q = univ := by
  -- `b = (c • 1 + b) + c • (-1) = (c • 1 + b) + (-c) • 1`, with `c • 1 + b ∈ Q` for some `c`.
  refine eq_univ_of_forall fun b ↦ ?_
  obtain ⟨c, hc⟩ := isArchimedeanCone_def.1 hA (-b)
  rw [Algebra.algebraMap_eq_smul_one, sub_neg_eq_add] at hc
  rcases le_total 0 c with hc0 | hc0
  · simpa using hadd _ hc _ (hsmul c hc0 _ hm)
  · simpa using hadd _ hc _ (hsmul (-c) (neg_nonneg.2 hc0) _ h1)

/-- **Separation by a state.** If `Q` is a convex cone containing `1` and Archimedean, every
element outside `Q` is nonpositive under some state of `Q`. -/
theorem exists_mem_states_nonpos {a : A} (ha : a ∉ Q) : ∃ φ ∈ states Q, φ a ≤ 0 := by
  have h0 : (0 : A) ∈ Q := by simpa using hsmul 0 le_rfl 1 h1
  have : Nontrivial A := ⟨⟨a, 0, fun h ↦ ha (h ▸ h0)⟩⟩
  have hneg : (-1 : A) ∉ Q := fun hm ↦
    ha ((eq_univ_of_neg_one_mem h1 hadd hsmul hA hm).symm ▸ mem_univ a)
  -- The cone `{q - t • a | q ∈ Q, 0 ≤ t}`.
  let C : PointedCone ℝ A :=
    { carrier := {x | ∃ q ∈ Q, ∃ t : ℝ, 0 ≤ t ∧ x = q - t • a}
      zero_mem' := ⟨0, h0, 0, le_rfl, by simp⟩
      add_mem' := by
        rintro _ _ ⟨q, hq, t, ht, rfl⟩ ⟨q', hq', t', ht', rfl⟩
        exact ⟨q + q', hadd q hq q' hq', t + t', add_nonneg ht ht', by rw [add_smul]; abel⟩
      smul_mem' := by
        rintro c _ ⟨q, hq, t, ht, rfl⟩
        refine ⟨(c : ℝ) • q, hsmul c c.val_nonneg q hq, c * t, mul_nonneg c.val_nonneg ht, ?_⟩
        rw [← Nonneg.coe_smul, smul_sub, smul_smul] }
  have hQC : ∀ q ∈ Q, q ∈ C := fun q hq ↦ ⟨q, hq, 0, le_rfl, by simp⟩
  -- The functional `c • 1 ↦ c` on the line through `1`.
  have H : ∀ c : ℝ, c • (1 : A) = 0 → (RingHom.id ℝ) c • (1 : ℝ) = 0 := fun c hc ↦ by
    rw [← Algebra.algebraMap_eq_smul_one, map_eq_zero_iff _ (algebraMap ℝ A).injective] at hc
    simp [hc]
  set f := LinearPMap.mkSpanSingleton' (1 : A) (1 : ℝ) H
  have hf : ∀ (x : f.domain) (c : ℝ), (x : A) = c • 1 → f x = c := by
    rintro ⟨x, hx⟩ c rfl
    simpa [f] using LinearPMap.mkSpanSingleton'_apply (1 : A) (1 : ℝ) H c hx
  have hdom : ∀ x : f.domain, ∃ c : ℝ, (x : A) = c • 1 := fun x ↦
    (Submodule.mem_span_singleton.1 x.property).imp fun _ h ↦ h.symm
  -- `f` is nonnegative on the part of the line `ℝ • 1` in the cone.
  have hnonneg : ∀ x : f.domain, (x : A) ∈ C → 0 ≤ f x := by
    intro x hx
    obtain ⟨c, hc⟩ := hdom x
    obtain ⟨q, hq, t, ht, hqt⟩ := hx
    rw [hf x c hc]
    exact nonneg_of_smul_one_eq_sub h1 hadd hsmul ha hneg hq ht (hc ▸ hqt)
  -- The line `ℝ • 1` and the cone span `A`, by the Archimedean property.
  have hdense : ∀ y, ∃ x : f.domain, (x : A) + y ∈ C := by
    intro y
    obtain ⟨c, hc⟩ := isArchimedeanCone_def.1 hA (-y)
    refine ⟨⟨c • 1, Submodule.smul_mem _ c (Submodule.mem_span_singleton_self 1)⟩, hQC _ ?_⟩
    simpa [Algebra.algebraMap_eq_smul_one] using hc
  obtain ⟨g, hgf, hgC⟩ := riesz_extension C f hnonneg hdense
  refine ⟨g, ⟨?_, fun q hq ↦ hgC q (hQC q hq)⟩, ?_⟩
  · have h1dom : (1 : A) ∈ f.domain := Submodule.mem_span_singleton_self 1
    exact (hgf ⟨1, h1dom⟩).trans (hf _ 1 (one_smul ℝ (1 : A)).symm)
  · have := hgC (-a) ⟨0, h0, 1, zero_le_one, by simp⟩
    rw [map_neg] at this
    linarith

/-- **Pure states separate.** If `Q` is a convex cone containing `1` and Archimedean, every
element outside `Q` is nonpositive under an extreme point of the states of `Q`, a pure state. -/
theorem exists_mem_extremePoints_states_nonpos {a : A} (ha : a ∉ Q) :
    ∃ φ ∈ (states Q).extremePoints ℝ, φ a ≤ 0 := by
  obtain ⟨ψ, hψ, hψa⟩ := exists_mem_states_nonpos h1 hadd hsmul hA ha
  let L := LinearMap.ltoFun ℝ A ℝ ℝ
  have hL : Function.Injective L := DFunLike.coe_injective
  obtain ⟨f, hf, hmin⟩ := (isCompact_image_states hA).exists_mem_extremePoints_isMinOn
    ⟨_, mem_image_of_mem _ hψ⟩ (ContinuousLinearMap.proj a)
  have hLc : ⇑L = ((⇑) : (A →ₗ[ℝ] ℝ) → A → ℝ) := funext fun _ ↦ LinearMap.ltoFun_apply
  rw [← hLc, ← LinearMap.image_extremePoints L hL] at hf
  obtain ⟨φ, hφ, rfl⟩ := hf
  exact ⟨φ, hφ, (hmin (mem_image_of_mem _ hψ)).trans hψa⟩

end Archimedean

end TauCeti
