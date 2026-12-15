/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.Papangelou
public import Mathlib.Algebra.Order.GroupWithZero.Canonical
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Local and Ruelle stability

Let `W` be a set of points and `φ` a function on points. A function `h` on the finite subsets
of `α`, such as the unnormalised density of a finite point process in the window `W`, is
*locally stable* on `W` with bound `φ` if adding a point `ξ ∈ W` to a configuration `x ⊆ W`
multiplies `h` by at most `φ ξ`: `h (x ∪ {ξ}) ≤ φ ξ * h x`. It is *Ruelle stable* on `W` with
bound `φ` if `h x ≤ a * ∏_{ξ ∈ x} φ ξ` for a constant `a` and all `x ⊆ W` (Møller and
Waagepetersen, Definition 6.2 and (6.10)). With `φ` integrable these bounds make `h` integrable
against the Poisson law of the window, which is how the densities of the Strauss, multiscale
and area-interaction processes are shown to be normalisable.

The values lie in a commutative monoid whose multiplication is monotone, such as `ℝ≥0`, `ℝ≥0∞`
or any linearly ordered commutative monoid with zero; heredity also needs `0` to be the least
element, and the statements involving the Papangelou intensity need a linearly ordered group with
zero, such as `ℝ≥0`.

## Main results

* `TauCeti.Probability.IsLocallyStable`, `TauCeti.Probability.IsRuelleStable`: local and Ruelle
  stability on a window.
* `TauCeti.Probability.IsLocallyStable.le_mul_prod`: a locally stable `h` satisfies
  `h x ≤ h ∅ * ∏_{ξ ∈ x} φ ξ` on `W`, so it is Ruelle stable with constant `h ∅`
  (`TauCeti.Probability.IsLocallyStable.isRuelleStable`).
* `TauCeti.Probability.IsLocallyStable.ne_zero`: a locally stable function is hereditary on `W`.
* `TauCeti.Probability.IsLocallyStable.papangelou_le`: its Papangelou intensity satisfies
  `papangelou h x ξ ≤ φ ξ` for `x ⊆ W` and `ξ ∈ W \ x`.
* `TauCeti.Probability.IsHereditary.isLocallyStable_iff`: for a hereditary function, local
  stability is exactly the bound `papangelou h x ξ ≤ φ ξ` for `x ⊆ W` and `ξ ∈ W \ x`.
* `TauCeti.Probability.isLocallyStable_prod`, `TauCeti.Probability.isLocallyStable_pow_card`:
  the Poisson densities `∏_{ξ ∈ x} φ ξ` and `β ^ n(x)` are locally stable, with equality.

## References

* J. Møller and R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, Section 6.1.
* M. N. M. van Lieshout, *Theory of Spatial Statistics*, Chapman & Hall/CRC, 2019,
  Proposition 4.2.

A counterpart of these consequences of local stability, `isLocallyStable_consequences`, is
proved for real-valued functions in `MSSS/GibbsPointProcesses/Finite/Reference.lean` of
https://github.com/bjbraams/lean-MSSS.
-/

public section

namespace TauCeti.Probability

variable {α M : Type*}

section Defs

/-- A function `h` on finite sets is *locally stable* on `W` with bound `φ` if adding a point
`ξ ∈ W` to a configuration `x ⊆ W` not containing it multiplies `h` by at most `φ ξ`:
`h (x ∪ {ξ}) ≤ φ ξ * h x`. -/
def IsLocallyStable [DecidableEq α] [Mul M] [LE M] (W : Set α) (φ : α → M)
    (h : Finset α → M) : Prop :=
  ∀ x : Finset α, (x : Set α) ⊆ W → ∀ ξ ∈ W, ξ ∉ x → h (insert ξ x) ≤ φ ξ * h x

/-- A function `h` on finite sets is *Ruelle stable* on `W` with bound `φ` if
`h x ≤ a * ∏_{ξ ∈ x} φ ξ` for some constant `a` and every configuration `x ⊆ W`. -/
def IsRuelleStable [CommMonoid M] [LE M] (W : Set α) (φ : α → M) (h : Finset α → M) : Prop :=
  ∃ a : M, ∀ x : Finset α, (x : Set α) ⊆ W → h x ≤ a * ∏ ξ ∈ x, φ ξ

theorem isLocallyStable_def [DecidableEq α] [Mul M] [LE M] {W : Set α} {φ : α → M}
    {h : Finset α → M} :
    IsLocallyStable W φ h ↔
      ∀ x : Finset α, (x : Set α) ⊆ W → ∀ ξ ∈ W, ξ ∉ x → h (insert ξ x) ≤ φ ξ * h x :=
  Iff.rfl

theorem isRuelleStable_def [CommMonoid M] [LE M] {W : Set α} {φ : α → M} {h : Finset α → M} :
    IsRuelleStable W φ h ↔ ∃ a : M, ∀ x : Finset α, (x : Set α) ⊆ W → h x ≤ a * ∏ ξ ∈ x, φ ξ :=
  Iff.rfl

/-- Ruelle stability passes to a smaller window. -/
theorem IsRuelleStable.subset [CommMonoid M] [LE M] {W W' : Set α} {φ : α → M}
    {h : Finset α → M} (hR : IsRuelleStable W φ h) (hW : W' ⊆ W) : IsRuelleStable W' φ h := by
  obtain ⟨a, ha⟩ := hR
  exact ⟨a, fun x hx ↦ ha x (hx.trans hW)⟩

/-- Local stability passes to a smaller window. -/
theorem IsLocallyStable.subset [DecidableEq α] [Mul M] [LE M] {W W' : Set α} {φ : α → M}
    {h : Finset α → M} (hls : IsLocallyStable W φ h) (hW : W' ⊆ W) : IsLocallyStable W' φ h :=
  fun x hx ξ hξ hξx ↦ hls x (hx.trans hW) ξ (hW hξ) hξx

end Defs

section Preorder

variable [CommMonoid M] [Preorder M] [DecidableEq α]

/-- The product `∏_{ξ ∈ x} φ ξ`, the shape of the density of a Poisson process, is locally
stable with bound `φ`, with equality. -/
theorem isLocallyStable_prod (W : Set α) (φ : α → M) :
    IsLocallyStable W φ (fun x ↦ ∏ ξ ∈ x, φ ξ) := fun _ _ _ _ hξx ↦
  (Finset.prod_insert hξx).le

/-- The function `β ^ n(x)` is locally stable with the constant bound `β`, with equality. -/
theorem isLocallyStable_pow_card (W : Set α) (β : M) :
    IsLocallyStable W (fun _ ↦ β) (fun x : Finset α ↦ β ^ x.card) := by
  simpa only [Finset.prod_const] using isLocallyStable_prod W fun _ ↦ β

end Preorder

section OrderedMonoid

variable [CommMonoid M] [Preorder M] [MulLeftMono M] {W : Set α} {φ ψ : α → M}
  {h k : Finset α → M}

section RuelleStable

/-- Ruelle stability passes to a bound that is larger on `W`. -/
theorem IsRuelleStable.mono (hR : IsRuelleStable W φ h) (hφ : ∀ ξ ∈ W, φ ξ ≤ ψ ξ) :
    IsRuelleStable W ψ h := by
  obtain ⟨a, ha⟩ := hR
  refine ⟨a, fun x hx ↦ (ha x hx).trans ?_⟩
  gcongr with ξ hξ
  exact hφ ξ (hx hξ)

/-- A product of Ruelle stable functions is Ruelle stable, with the product bound. -/
theorem IsRuelleStable.mul (hh : IsRuelleStable W φ h) (hk : IsRuelleStable W ψ k) :
    IsRuelleStable W (φ * ψ) (h * k) := by
  obtain ⟨a, ha⟩ := hh
  obtain ⟨b, hb⟩ := hk
  refine ⟨a * b, fun x hx ↦ ?_⟩
  rw [Pi.mul_apply, Finset.prod_congr rfl fun ξ _ ↦ Pi.mul_apply φ ψ ξ, Finset.prod_mul_distrib,
    mul_mul_mul_comm]
  exact mul_le_mul' (ha x hx) (hb x hx)

end RuelleStable

variable [DecidableEq α]

section LocallyStable

/-- Local stability passes to a bound that is larger on `W`. -/
theorem IsLocallyStable.mono (hls : IsLocallyStable W φ h) (hφ : ∀ ξ ∈ W, φ ξ ≤ ψ ξ) :
    IsLocallyStable W ψ h :=
  fun x hx ξ hξ hξx ↦ (hls x hx ξ hξ hξx).trans (by gcongr; exact hφ ξ hξ)

/-- A product of locally stable functions is locally stable, with the product bound. -/
theorem IsLocallyStable.mul (hh : IsLocallyStable W φ h) (hk : IsLocallyStable W ψ k) :
    IsLocallyStable W (φ * ψ) (h * k) := fun x hx ξ hξ hξx ↦ by
  simp only [Pi.mul_apply]
  rw [mul_mul_mul_comm]
  exact mul_le_mul' (hh x hx ξ hξ hξx) (hk x hx ξ hξ hξx)

/-- A constant multiple of a locally stable function is locally stable, with the same bound. -/
theorem IsLocallyStable.const_mul (hls : IsLocallyStable W φ h) (c : M) :
    IsLocallyStable W φ (fun x ↦ c * h x) := fun x hx ξ hξ hξx ↦
  calc c * h (insert ξ x) ≤ c * (φ ξ * h x) := by gcongr; exact hls x hx ξ hξ hξx
    _ = φ ξ * (c * h x) := mul_left_comm _ _ _

/-- A locally stable function is bounded by its value at a subconfiguration `y` times the bound
at the remaining points: `h x ≤ h y * ∏_{ξ ∈ x \ y} φ ξ` for `y ⊆ x ⊆ W`. -/
theorem IsLocallyStable.le_mul_prod_sdiff (hls : IsLocallyStable W φ h) {x y : Finset α}
    (hxW : (x : Set α) ⊆ W) (hyx : y ⊆ x) : h x ≤ h y * ∏ ξ ∈ x \ y, φ ξ := by
  -- Add the points of `d = x \ y` to `y` one at a time.
  suffices key : ∀ d : Finset α, Disjoint d y → ((d ∪ y : Finset α) : Set α) ⊆ W →
      h (d ∪ y) ≤ h y * ∏ ξ ∈ d, φ ξ by
    simpa only [Finset.sdiff_union_of_subset hyx] using
      key (x \ y) Finset.sdiff_disjoint (by rwa [Finset.sdiff_union_of_subset hyx])
  intro d
  induction d using Finset.induction_on with
  | empty => simp
  | insert a d had ih =>
    intro hdy hW
    rw [Finset.insert_union] at hW ⊢
    rw [Finset.prod_insert had, mul_left_comm]
    have hW' : ((d ∪ y : Finset α) : Set α) ⊆ W :=
      (Finset.coe_subset.2 (Finset.subset_insert a _)).trans hW
    have hay : a ∉ d ∪ y := by
      simp only [Finset.mem_union, not_or]
      exact ⟨had, Finset.disjoint_left.1 hdy (Finset.mem_insert_self a d)⟩
    refine (hls _ hW' a (hW (by simp)) hay).trans ?_
    gcongr
    exact ih (Finset.disjoint_of_subset_left (Finset.subset_insert a d) hdy) hW'

/-- A locally stable function is bounded by its value at `∅` times the bound at the points:
`h x ≤ h ∅ * ∏_{ξ ∈ x} φ ξ` for `x ⊆ W`. -/
theorem IsLocallyStable.le_mul_prod (hls : IsLocallyStable W φ h) {x : Finset α}
    (hxW : (x : Set α) ⊆ W) : h x ≤ h ∅ * ∏ ξ ∈ x, φ ξ := by
  simpa using hls.le_mul_prod_sdiff hxW (Finset.empty_subset x)

/-- A locally stable function is Ruelle stable with the same bound and the constant `h ∅`. -/
theorem IsLocallyStable.isRuelleStable (hls : IsLocallyStable W φ h) : IsRuelleStable W φ h :=
  ⟨h ∅, fun _ hx ↦ hls.le_mul_prod hx⟩

end LocallyStable

end OrderedMonoid

section MonoidWithZero

variable [CommMonoidWithZero M] [PartialOrder M] [MulLeftMono M] [IsBotZeroClass M]
  [DecidableEq α] {W : Set α} {φ : α → M} {h : Finset α → M}

/-- A locally stable function is hereditary on `W`: if `h x ≠ 0` for `x ⊆ W`, then `h y ≠ 0`
for every `y ⊆ x`. -/
theorem IsLocallyStable.ne_zero (hls : IsLocallyStable W φ h) {x y : Finset α}
    (hxW : (x : Set α) ⊆ W) (hyx : y ⊆ x) (hx : h x ≠ 0) : h y ≠ 0 := fun hy ↦
  hx <| nonpos_iff_eq_zero.1 <| by simpa [hy] using hls.le_mul_prod_sdiff hxW hyx

/-- A locally stable function vanishes on every configuration in `W` containing one where it
vanishes. -/
theorem IsLocallyStable.eq_zero_of_subset (hls : IsLocallyStable W φ h) {x y : Finset α}
    (hxW : (x : Set α) ⊆ W) (hyx : y ⊆ x) (hy : h y = 0) : h x = 0 :=
  not_not.mp fun hx ↦ hls.ne_zero hxW hyx hx hy

/-- A locally stable function that vanishes off the configurations in `W` is hereditary. -/
theorem IsLocallyStable.isHereditary (hls : IsLocallyStable W φ h)
    (hW : ∀ x, h x ≠ 0 → (x : Set α) ⊆ W) : IsHereditary h :=
  isHereditary_def.2 fun x _ hyx hx ↦ hls.ne_zero (hW x hx) hyx hx

end MonoidWithZero

section GroupWithZero

variable [LinearOrderedCommGroupWithZero M] [DecidableEq α] {W : Set α} {φ : α → M}
  {h : Finset α → M}

/-- The Papangelou intensity of a locally stable function at a point `ξ ∈ W \ x`, for `x ⊆ W`, is
at most the bound `φ ξ`. -/
theorem IsLocallyStable.papangelou_le (hls : IsLocallyStable W φ h) {x : Finset α}
    (hxW : (x : Set α) ⊆ W) {ξ : α} (hξ : ξ ∈ W) (hξx : ξ ∉ x) : papangelou h x ξ ≤ φ ξ := by
  by_cases hx : h x = 0
  · rw [papangelou_of_eq_zero hx]
    exact zero_le
  · rw [papangelou_def, div_le_iff₀ (pos_iff_ne_zero.2 hx)]
    exact hls x hxW ξ hξ hξx

/-- A hereditary function is locally stable on `W` with bound `φ` exactly when its Papangelou
intensity satisfies `papangelou h x ξ ≤ φ ξ` for every `x ⊆ W` and `ξ ∈ W \ x`. -/
theorem IsHereditary.isLocallyStable_iff (hh : IsHereditary h) :
    IsLocallyStable W φ h ↔
      ∀ x : Finset α, (x : Set α) ⊆ W → ∀ ξ ∈ W, ξ ∉ x → papangelou h x ξ ≤ φ ξ := by
  refine ⟨fun hls x hx ξ hξ hξx ↦ hls.papangelou_le hx hξ hξx, fun hp x hx ξ hξ hξx ↦ ?_⟩
  rw [← hh.papangelou_mul]
  gcongr
  exact hp x hx ξ hξ hξx

end GroupWithZero

end TauCeti.Probability
