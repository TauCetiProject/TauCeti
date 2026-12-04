/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import TauCeti.Analysis.Calculus.CoordinateDeriv
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/-!
# The symbol classes `S^m_{1,0}`

For a real order `m` and complex normed spaces `V`, `W`, a (local) symbol of order `m` is a
smooth map `a : ℝⁿ × ℝⁿ → (V →L[ℂ] W)`, `(x, ξ) ↦ a(x, ξ)`, such that on every compact set `K` of
positions, every mixed derivative satisfies the Hörmander estimate

`‖∂_x^α ∂_ξ^β a(x, ξ)‖ ≤ C_{K,α,β} ⟨ξ⟩^(m - |β|)` for `x ∈ K` and all `ξ`,

where `⟨ξ⟩ = (1 + ‖ξ‖²)^(1/2)`. Every derivative in the frequency variable `ξ` gains one order
of decay, while derivatives in the position variable `x` cost nothing. These symbols are the
coefficients of pseudodifferential operators: the quantization of `a` is
`u ↦ (2π)^(-n) ∫∫ e^{i(x-y)·ξ} a(x, ξ) u(y) dy dξ`.

We define the class `TauCeti.Symbol n V W m` of these symbols, show that it is a complex vector
space, and develop the first operations of the symbol calculus:

* `TauCeti.Symbol.inclusion`: a symbol of order `m` is a symbol of every order `m' ≥ m`;
* `TauCeti.Symbol.frequencyDeriv`: a frequency derivative `∂_{ξ_j}` lowers the order by one;
* `TauCeti.Symbol.frequencyLaplacian`: the frequency Laplacian `Δ_ξ = ∑ⱼ ∂²_{ξ_j}` lowers the
  order by two, and `TauCeti.Symbol.frequencyLaplacianPow` iterates it;
* `TauCeti.Symbol.spatialDeriv`: a spatial derivative `∂_{x_j}` preserves the order; spatial and
  frequency derivatives commute with each other (`TauCeti.Symbol.spatialDeriv_comm`,
  `TauCeti.Symbol.frequencyDeriv_comm`, `TauCeti.Symbol.spatialDeriv_frequencyDeriv_comm`);
* `TauCeti.Symbol.ofSpatial`: a smooth coefficient `f(x)` independent of the frequency, the symbol
  of multiplication by `f`, has order `0`; in particular so do a constant
  (`TauCeti.Symbol.const`) and the multiplication `ψ(x) id` by a smooth real function `ψ`
  (`TauCeti.Symbol.cutoff`);
* `TauCeti.Symbol.ofFrequency`: a smooth coefficient `b(ξ)` independent of the position with
  `‖D^k b(ξ)‖ ≤ C_k ⟨ξ⟩^(m - k)` has order `m`, with estimates uniform in the position
  (`TauCeti.Symbol.isUniform_ofFrequency`);
* `TauCeti.Symbol.comp`: the pointwise composition `b(x, ξ) ∘ a(x, ξ)` (for matrices, the matrix
  product) of symbols of orders `m'` and `m` has order `m' + m`. By the Leibniz rule
  `ContinuousLinearMap.mixedDeriv_of_bilinear`, `∂_x^α ∂_ξ^β (b ∘ a)` is a sum of terms
  `∂_x^{α₁} ∂_ξ^{β₁} b ∘ ∂_x^{α₂} ∂_ξ^{β₂} a`, each of size
  `⟨ξ⟩^(m' - |β₁|) ⟨ξ⟩^(m - |β₂|) = ⟨ξ⟩^(m' + m - |β|)`; this estimate holds for every continuous
  bilinear map (`ContinuousLinearMap.norm_mixedDeriv_le_of_bilinear`). It is bilinear and
  associative, with the constant symbol `id` as identity, and spatial and frequency derivatives
  obey the Leibniz rule (`TauCeti.Symbol.spatialDeriv_comp`, `TauCeti.Symbol.frequencyDeriv_comp`).

A symbol is *smoothing* (`TauCeti.Symbol.IsSmoothing`) if it is a symbol of every order. Smoothing
symbols are closed under the operations above, and they form a two-sided ideal under composition
(`TauCeti.Symbol.IsSmoothing.comp_right`, `TauCeti.Symbol.IsSmoothing.comp_left`). A smooth
coefficient vanishing at all large frequencies is smoothing
(`TauCeti.Symbol.isSmoothing_ofBoundedFrequencySupport`,
`TauCeti.Symbol.isSmoothing_of_coefficient_eq_zero`), also when the radius beyond which it
vanishes depends on the compact set of positions
(`TauCeti.Symbol.isSmoothing_of_forall_isCompact_coefficient_eq_zero`), while in positive
dimension a nonzero constant is not (`TauCeti.Symbol.isSmoothing_const_iff`); it is a symbol of
no negative order (`TauCeti.Symbol.not_exists_coefficient_eq_const`). On `ℝ⁰`, where the only
frequency is `0`, every symbol is smoothing (`TauCeti.Symbol.isSmoothing_of_dim_eq_zero`).

The estimates are only required locally uniformly in `x`. The predicate `TauCeti.Symbol.IsUniform`
asks for constants independent of `x`, and `TauCeti.Symbol.HasCompactSpatialSupport` asks that the
symbol vanish for `x` outside a fixed compact set. Symbols with compact spatial support are uniform
(`TauCeti.Symbol.HasCompactSpatialSupport.isUniform`), but not conversely: in positive dimension a
nonzero constant symbol is uniform without compact spatial support
(`TauCeti.Symbol.not_hasCompactSpatialSupport_const`). The symbol of multiplication by `f` is
uniform exactly when all derivatives of `f` are bounded (`TauCeti.Symbol.isUniform_ofSpatial_iff`),
so the local estimates alone do not give uniform ones: a coordinate function `x_j` is a symbol of
order `0` that is not uniform (`TauCeti.Symbol.not_isUniform_ofSpatial_smul`).
The position slices of a uniform symbol have temperate growth
(`TauCeti.Symbol.IsUniform.hasTemperateGrowth_coefficient_slice`).
Composition preserves uniform estimates (`TauCeti.Symbol.IsUniform.comp`) and compact spatial
support of either factor. Composing with the symbol of multiplication by a compactly supported
smooth function (`TauCeti.Symbol.hasCompactSpatialSupport_ofSpatial_iff`) is therefore a spatial
cutoff, producing a symbol with uniform estimates.

The mixed derivative `TauCeti.mixedDeriv α β a x ξ`, defined with the coordinate derivatives,
takes the frequency derivatives first. For smooth `a` the two kinds of derivatives commute
(`TauCeti.mixedDeriv_eq_coordinateDeriv_snd`), which is what makes spatial derivatives of symbols
symbols of the same order.

The product `ψ(ξ) a(x, ξ)` with a frequency cutoff `ψ` satisfies symbol estimates whose constants
depend only on bounds for `‖D^i ψ ξ‖ ⟨ξ⟩ ^ i` and for the mixed derivatives of `a`
(`TauCeti.norm_mixedDeriv_comp_snd_smul_le_mul_rpow_weight`), so families of cutoffs bounded in
this sense, such as dilated or dyadic cutoffs, give estimates uniform in the family.

## References

* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (1.15).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Definition 18.1.1.
-/

public section

noncomputable section

open scoped ContDiff

namespace TauCeti

variable {n : ℕ}

/-- The weight `⟨ξ⟩^t = (1 + ‖ξ‖²)^(t/2)` is monotone in the exponent. -/
theorem rpow_weight_le_rpow_weight (ξ : CoordinateSpace n) {t t' : ℝ} (h : t ≤ t') :
    (1 + ‖ξ‖ ^ 2) ^ (t / 2) ≤ (1 + ‖ξ‖ ^ 2) ^ (t' / 2) :=
  Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖ξ‖]) (by linarith)

/-- The weight `⟨ξ⟩^t = (1 + ‖ξ‖²)^(t/2)` is positive. -/
theorem rpow_weight_pos (ξ : CoordinateSpace n) (t : ℝ) :
    0 < (1 + ‖ξ‖ ^ 2) ^ (t / 2) := Real.rpow_pos_of_pos (by positivity) _

/-- Above radius `t > 0`, raising the order of the weight `⟨ξ⟩^s` to `s' ≥ s` costs at most the
factor `t^(s - s')`. -/
theorem rpow_weight_le_rpow_mul_rpow_weight {t s s' : ℝ} {ξ : CoordinateSpace n}
    (ht : 0 < t) (hξ : t ≤ ‖ξ‖) (hs : s ≤ s') :
    (1 + ‖ξ‖ ^ 2) ^ (s / 2) ≤ t ^ (s - s') * (1 + ‖ξ‖ ^ 2) ^ (s' / 2) := by
  have hsplit : (1 + ‖ξ‖ ^ 2) ^ (s / 2) =
      (1 + ‖ξ‖ ^ 2) ^ ((s - s') / 2) * (1 + ‖ξ‖ ^ 2) ^ (s' / 2) := by
    rw [← one_add_norm_sq_rpow_add, sub_add_cancel]
  have ht2 : t ^ (s - s') = (t ^ 2) ^ ((s - s') / 2) := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
    ring_nf
  rw [hsplit, ht2]
  refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by positivity) ?_
    (by linarith)) (by positivity)
  nlinarith [norm_nonneg ξ]

variable (n) in
/-- The class `S^m_{1,0}` of symbols of order `m` on `ℝⁿ × ℝⁿ` with values in `V →L[ℂ] W`: smooth
maps `a` such that on every compact set `K` of positions and for all words `α`, `β` of coordinate
indices, `‖∂_x^α ∂_ξ^β a(x, ξ)‖ ≤ C ⟨ξ⟩^(m - |β|)` for some `C`, all `x ∈ K` and all
frequencies `ξ`, where `⟨ξ⟩^t = (1 + ‖ξ‖²)^(t/2)`. -/
@[ext]
structure Symbol (V W : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
    [NormedSpace ℂ W] (m : ℝ) where
  /-- The coefficient `a(x, ξ)` of the symbol at the position `x` and the frequency `ξ`. -/
  coefficient : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W
  contDiff_coefficient : ContDiff ℝ ∞ coefficient
  exists_bound : ∀ K : Set (CoordinateSpace n), IsCompact K → ∀ α β : List (Fin n),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β coefficient x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)

namespace Symbol

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m m' : ℝ}

theorem coefficient_injective :
    Function.Injective (coefficient : Symbol n V W m → CoordinateSpace n × CoordinateSpace n → _) :=
  fun _ _ h => Symbol.ext h

/-- A symbol of order `m` has the growth bound `‖a(x, ξ)‖ ≤ C ⟨ξ⟩ ^ m` uniformly for `x` in each
compact set. -/
theorem exists_norm_coefficient_le (a : Symbol n V W m) (K : Set (CoordinateSpace n))
    (hK : IsCompact K) :
    ∃ C, ∀ x ∈ K, ∀ ξ, ‖a.coefficient (x, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
  obtain ⟨C, -, hC⟩ := a.exists_bound K hK [] []
  exact ⟨C, fun x hx ξ ↦ by simpa using hC x hx ξ⟩

/-- Each frequency slice `ξ ↦ a(x, ξ)` of a symbol is continuous. -/
theorem continuous_coefficient_slice (a : Symbol n V W m) (x : CoordinateSpace n) :
    Continuous fun ξ ↦ a.coefficient (x, ξ) :=
  a.contDiff_coefficient.continuous.comp (continuous_const.prodMk continuous_id)

/-- A symbol satisfies its estimates with constants uniform in the position. -/
def IsUniform (a : Symbol n V W m) : Prop :=
  ∀ α β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ,
    ‖mixedDeriv α β a.coefficient x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)

/-- A symbol has compact spatial support if it vanishes, for every frequency, at every position
outside some compact set. -/
def HasCompactSpatialSupport (a : Symbol n V W m) : Prop :=
  ∃ K : Set (CoordinateSpace n), IsCompact K ∧ ∀ x ∉ K, ∀ ξ, a.coefficient (x, ξ) = 0

theorem isUniform_iff {a : Symbol n V W m} :
    a.IsUniform ↔ ∀ α β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ,
      ‖mixedDeriv α β a.coefficient x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := Iff.rfl

theorem hasCompactSpatialSupport_iff {a : Symbol n V W m} :
    a.HasCompactSpatialSupport ↔
      ∃ K : Set (CoordinateSpace n), IsCompact K ∧ ∀ x ∉ K, ∀ ξ, a.coefficient (x, ξ) = 0 := Iff.rfl

/-- A symbol with compact spatial support satisfies its estimates uniformly in the position:
outside the support all its mixed derivatives vanish. -/
theorem HasCompactSpatialSupport.isUniform {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) : a.IsUniform := by
  obtain ⟨K, hK, hKa⟩ := ha
  intro α β
  obtain ⟨C, hC, hCK⟩ := a.exists_bound K hK α β
  refine ⟨C, hC, fun x ξ => ?_⟩
  by_cases hx : x ∈ K
  · exact hCK x hx ξ
  · have hzero : ∀ᶠ y in nhds x, ∀ η, a.coefficient (y, η) = 0 :=
      Filter.eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hKa y hy
    rw [mixedDeriv_eq_zero_of_eventually hzero, norm_zero]
    exact mul_nonneg hC (rpow_weight_pos ξ _).le

/-- A position slice `x ↦ a(x, ξ)` of a symbol is smooth. -/
theorem contDiff_coefficient_slice (a : Symbol n V W m) (ξ : CoordinateSpace n) :
    ContDiff ℝ ∞ fun x ↦ a.coefficient (x, ξ) :=
  a.contDiff_coefficient.comp (contDiff_id.prodMk contDiff_const)

/-- A symbol of nonpositive order whose estimates hold uniformly in the position has bounded
derivatives of every order in the position and in the frequency separately, with a bound
uniform in both variables. -/
theorem IsUniform.exists_norm_iteratedFDeriv_le {a : Symbol n V W m} (ha : a.IsUniform)
    (hm : m ≤ 0) (N : ℕ) : ∃ C, ∀ p ≤ N, ∀ x ξ,
      ‖iteratedFDeriv ℝ p (fun y ↦ a.coefficient (y, ξ)) x‖ ≤ C ∧
        ‖iteratedFDeriv ℝ p (fun η ↦ a.coefficient (x, η)) ξ‖ ≤ C := by
  choose B hB0 hB using isUniform_iff.1 ha
  have hB' : ∀ α β x ξ, ‖mixedDeriv α β a.coefficient x ξ‖ ≤ B α β := fun α β x ξ ↦ by
    have _ : (0 : ℝ) ≤ β.length := Nat.cast_nonneg _
    refine (hB α β x ξ).trans (mul_le_of_le_one_right (hB0 α β)
      (Real.rpow_le_one_of_one_le_of_nonpos ?_ (by linarith)))
    nlinarith [sq_nonneg ‖ξ‖]
  set S : ℕ → ℝ := fun p ↦ ∑ r : Fin p → Fin n, (B (List.ofFn r) [] + B [] (List.ofFn r))
  have hS0 : ∀ p, 0 ≤ S p := fun p ↦ Finset.sum_nonneg fun r _ ↦ add_nonneg (hB0 _ _) (hB0 _ _)
  refine ⟨∑ p ∈ Finset.range (N + 1), S p, fun p hp x ξ ↦ ?_⟩
  have hle : S p ≤ ∑ p ∈ Finset.range (N + 1), S p :=
    Finset.single_le_sum (fun q _ ↦ hS0 q) (Finset.mem_range.2 (Nat.lt_succ_of_le hp))
  constructor
  · refine (norm_iteratedFDeriv_le_sum_coordinateDeriv
      (contDiff_infty.1 (a.contDiff_coefficient_slice ξ) p) x).trans
      (le_trans (Finset.sum_le_sum fun r _ ↦ ?_) hle)
    have h := hB' (List.ofFn r) [] x ξ
    simp only [mixedDeriv_def, coordinateDeriv_nil] at h
    exact h.trans (le_add_of_nonneg_right (hB0 _ _))
  · refine (norm_iteratedFDeriv_le_sum_coordinateDeriv (contDiff_infty.1
      (a.contDiff_coefficient.comp (contDiff_const.prodMk contDiff_id)) p) ξ).trans
      (le_trans (Finset.sum_le_sum fun r _ ↦ ?_) hle)
    have h := hB' [] (List.ofFn r) x ξ
    simp only [mixedDeriv_def, coordinateDeriv_nil] at h
    exact h.trans (le_add_of_nonneg_left (hB0 _ _))

/-- The position slice `x ↦ a(x, ξ)` of a symbol with estimates uniform in the position has
temperate growth: all its derivatives are bounded. -/
theorem IsUniform.hasTemperateGrowth_coefficient_slice {a : Symbol n V W m} (ha : a.IsUniform)
    (ξ : CoordinateSpace n) : (fun x ↦ a.coefficient (x, ξ)).HasTemperateGrowth := by
  refine .of_norm_iteratedFDeriv_le (a.contDiff_coefficient_slice ξ) fun p ↦ ?_
  choose B _ hB using isUniform_iff.1 ha
  refine ⟨∑ r : Fin p → Fin n, B (List.ofFn r) [] * (1 + ‖ξ‖ ^ 2) ^ (m / 2), fun x ↦ ?_⟩
  refine (norm_iteratedFDeriv_le_sum_coordinateDeriv
    (contDiff_infty.1 (a.contDiff_coefficient_slice ξ) p) x).trans
    (Finset.sum_le_sum fun r _ ↦ ?_)
  simpa only [mixedDeriv_def, coordinateDeriv_nil, List.length_nil, CharP.cast_eq_zero,
    sub_zero] using hB (List.ofFn r) [] x ξ

/-- A position slice `x ↦ a(x, ξ)` of a symbol with compact spatial support has compact support. -/
theorem HasCompactSpatialSupport.hasCompactSupport_slice {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) (ξ : CoordinateSpace n) :
    HasCompactSupport fun x ↦ a.coefficient (x, ξ) := by
  obtain ⟨K, hK, hKa⟩ := hasCompactSpatialSupport_iff.mp ha
  exact HasCompactSupport.intro hK fun x hx ↦ hKa x hx ξ

/-- A symbol of order `m` is bounded by `C ⟨ξ⟩ ^ m` locally uniformly in the position. -/
theorem exists_bound_coefficient (a : Symbol n V W m) (K : Set (CoordinateSpace n))
    (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ, ‖a.coefficient (x, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
  obtain ⟨C, hC, hCK⟩ := a.exists_bound K hK [] []
  exact ⟨C, hC, fun x hx ξ ↦ by simpa [mixedDeriv_nil_nil] using hCK x hx ξ⟩

/-- A growth bound for the frequency slice `ξ ↦ a(x, ξ)` of a symbol at a single position `x`. -/
theorem exists_bound_coefficient_slice (a : Symbol n V W m) (x : CoordinateSpace n) :
    ∃ C, 0 ≤ C ∧ ∀ ξ, ‖a.coefficient (x, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
  obtain ⟨C, hC0, hC⟩ := a.exists_bound_coefficient {x} isCompact_singleton
  exact ⟨C, hC0, hC x rfl⟩

/-- A symbol of order `m` with estimates uniform in the position is bounded by `C ⟨ξ⟩ ^ m` at every
position. -/
theorem IsUniform.exists_bound_coefficient {a : Symbol n V W m} (ha : a.IsUniform) :
    ∃ C, 0 ≤ C ∧ ∀ x ξ, ‖a.coefficient (x, ξ)‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
  obtain ⟨C, hC0, hC⟩ := ha [] []
  exact ⟨C, hC0, fun x ξ ↦ by simpa [mixedDeriv_nil_nil] using hC x ξ⟩

section Module

instance : Zero (Symbol n V W m) where
  zero :=
    { coefficient := 0
      contDiff_coefficient := contDiff_const
      exists_bound := fun _ _ α β => ⟨0, le_rfl, fun x _ => by simp⟩ }

instance : Add (Symbol n V W m) where
  add a b :=
    { coefficient := a.coefficient + b.coefficient
      contDiff_coefficient := a.contDiff_coefficient.add b.contDiff_coefficient
      exists_bound := fun K hK α β => by
        obtain ⟨C, hC, ha⟩ := a.exists_bound K hK α β
        obtain ⟨D, hD, hb⟩ := b.exists_bound K hK α β
        exact ⟨C + D, add_nonneg hC hD, fun x hx ξ => norm_mixedDeriv_add_le
          a.contDiff_coefficient b.contDiff_coefficient (ha x hx ξ) (hb x hx ξ)⟩ }

instance : SMul ℂ (Symbol n V W m) where
  smul c a :=
    { coefficient := c • a.coefficient
      contDiff_coefficient := a.contDiff_coefficient.const_smul c
      exists_bound := fun K hK α β => by
        obtain ⟨C, hC, ha⟩ := a.exists_bound K hK α β
        exact ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun x hx ξ =>
          norm_mixedDeriv_smul_le c (ha x hx ξ)⟩ }

instance : Neg (Symbol n V W m) where
  neg a :=
    { coefficient := -a.coefficient
      contDiff_coefficient := a.contDiff_coefficient.neg
      exists_bound := fun K hK α β => by
        obtain ⟨C, hC, ha⟩ := a.exists_bound K hK α β
        exact ⟨C, hC, fun x hx ξ => by
          rw [mixedDeriv_neg, norm_neg]
          exact ha x hx ξ⟩ }

instance : Sub (Symbol n V W m) where
  sub a b := a + -b

instance : SMul ℕ (Symbol n V W m) where
  smul k a := (k : ℂ) • a

instance : SMul ℤ (Symbol n V W m) where
  smul k a := (k : ℂ) • a

@[simp]
theorem coefficient_zero : (0 : Symbol n V W m).coefficient = 0 := (rfl)

@[simp]
theorem coefficient_add (a b : Symbol n V W m) :
    (a + b).coefficient = a.coefficient + b.coefficient := (rfl)

@[simp]
theorem coefficient_smul (c : ℂ) (a : Symbol n V W m) :
    (c • a).coefficient = c • a.coefficient := (rfl)

@[simp]
theorem coefficient_neg (a : Symbol n V W m) : (-a).coefficient = -a.coefficient := (rfl)

@[simp]
theorem coefficient_sub (a b : Symbol n V W m) :
    (a - b).coefficient = a.coefficient - b.coefficient := (sub_eq_add_neg _ _).symm

@[simp]
theorem coefficient_nsmul (k : ℕ) (a : Symbol n V W m) :
    (k • a).coefficient = k • a.coefficient := Nat.cast_smul_eq_nsmul ℂ k a.coefficient

@[simp]
theorem coefficient_zsmul (k : ℤ) (a : Symbol n V W m) :
    (k • a).coefficient = k • a.coefficient := Int.cast_smul_eq_zsmul ℂ k a.coefficient

instance : AddCommGroup (Symbol n V W m) :=
  coefficient_injective.addCommGroup _ coefficient_zero coefficient_add coefficient_neg
    coefficient_sub (fun a k => coefficient_nsmul k a) (fun a k => coefficient_zsmul k a)

instance : Module ℂ (Symbol n V W m) :=
  coefficient_injective.module ℂ ⟨⟨coefficient, coefficient_zero⟩, coefficient_add⟩
    coefficient_smul

/-- A finite sum of coefficients of symbols, possibly of different orders, is smooth. -/
theorem contDiff_sum_coefficient {ι : Type*} (s : Finset ι) {d : ι → ℝ}
    (a : (i : ι) → Symbol n V W (d i)) : ContDiff ℝ ∞ (∑ i ∈ s, (a i).coefficient) := by
  rw [Finset.sum_fn]
  exact ContDiff.sum fun i _ => (a i).contDiff_coefficient

@[simp]
theorem coefficient_sum {ι : Type*} (s : Finset ι) (a : ι → Symbol n V W m) :
    (∑ i ∈ s, a i).coefficient = ∑ i ∈ s, (a i).coefficient :=
  map_sum (⟨⟨coefficient, coefficient_zero⟩, coefficient_add⟩ : Symbol n V W m →+ _) a s

theorem IsUniform.add {a b : Symbol n V W m} (ha : a.IsUniform) (hb : b.IsUniform) :
    (a + b).IsUniform := by
  intro α β
  obtain ⟨C, hC, hCa⟩ := ha α β
  obtain ⟨D, hD, hDb⟩ := hb α β
  exact ⟨C + D, add_nonneg hC hD, fun x ξ => norm_mixedDeriv_add_le
    a.contDiff_coefficient b.contDiff_coefficient (hCa x ξ) (hDb x ξ)⟩

theorem IsUniform.smul {a : Symbol n V W m} (ha : a.IsUniform) (c : ℂ) : (c • a).IsUniform := by
  intro α β
  obtain ⟨C, hC, hCa⟩ := ha α β
  exact ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC, fun x ξ => norm_mixedDeriv_smul_le c (hCa x ξ)⟩

theorem IsUniform.neg {a : Symbol n V W m} (ha : a.IsUniform) : (-a).IsUniform := by
  intro α β
  obtain ⟨C, hC, hCa⟩ := ha α β
  exact ⟨C, hC, fun x ξ => by
    rw [coefficient_neg, mixedDeriv_neg, norm_neg]
    exact hCa x ξ⟩

theorem IsUniform.sub {a b : Symbol n V W m} (ha : a.IsUniform) (hb : b.IsUniform) :
    (a - b).IsUniform := sub_eq_add_neg a b ▸ ha.add hb.neg

theorem isUniform_zero : (0 : Symbol n V W m).IsUniform :=
  fun _ _ => ⟨0, le_rfl, fun x ξ => by simp⟩

theorem IsUniform.sum {ι : Type*} {s : Finset ι} {a : ι → Symbol n V W m}
    (ha : ∀ i ∈ s, (a i).IsUniform) : (∑ i ∈ s, a i).IsUniform :=
  Finset.sum_induction _ IsUniform (fun _ _ => IsUniform.add) isUniform_zero ha

theorem hasCompactSpatialSupport_zero : (0 : Symbol n V W m).HasCompactSpatialSupport :=
  ⟨∅, isCompact_empty, fun _ _ _ => rfl⟩

theorem HasCompactSpatialSupport.add {a b : Symbol n V W m} (ha : a.HasCompactSpatialSupport)
    (hb : b.HasCompactSpatialSupport) : (a + b).HasCompactSpatialSupport := by
  obtain ⟨K, hK, hKa⟩ := ha
  obtain ⟨L, hL, hLb⟩ := hb
  refine ⟨K ∪ L, hK.union hL, fun x hx ξ => ?_⟩
  rw [Set.mem_union, not_or] at hx
  simp [hKa x hx.1 ξ, hLb x hx.2 ξ]

theorem HasCompactSpatialSupport.smul {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport)
    (c : ℂ) : (c • a).HasCompactSpatialSupport := by
  obtain ⟨K, hK, hKa⟩ := ha
  exact ⟨K, hK, fun x hx ξ => by simp [hKa x hx ξ]⟩

theorem HasCompactSpatialSupport.neg {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport) :
    (-a).HasCompactSpatialSupport := by
  obtain ⟨K, hK, hKa⟩ := ha
  exact ⟨K, hK, fun x hx ξ => by simp [hKa x hx ξ]⟩

theorem HasCompactSpatialSupport.sub {a b : Symbol n V W m} (ha : a.HasCompactSpatialSupport)
    (hb : b.HasCompactSpatialSupport) : (a - b).HasCompactSpatialSupport :=
  sub_eq_add_neg a b ▸ ha.add hb.neg

end Module

section Inclusion

/-- A symbol of order `m` is a symbol of every order `m' ≥ m`, since `⟨ξ⟩ ≥ 1`. -/
def inclusion (h : m ≤ m') : Symbol n V W m →ₗ[ℂ] Symbol n V W m' where
  toFun a :=
    { coefficient := a.coefficient
      contDiff_coefficient := a.contDiff_coefficient
      exists_bound := fun K hK α β => by
        obtain ⟨C, hC, ha⟩ := a.exists_bound K hK α β
        refine ⟨C, hC, fun x hx ξ => (ha x hx ξ).trans ?_⟩
        exact mul_le_mul_of_nonneg_left (rpow_weight_le_rpow_weight ξ (by linarith)) hC }
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)

@[simp]
theorem coefficient_inclusion (h : m ≤ m') (a : Symbol n V W m) :
    (inclusion h a).coefficient = a.coefficient := (rfl)

@[simp] theorem inclusion_self (a : Symbol n V W m) : inclusion le_rfl a = a := (rfl)

theorem inclusion_injective (h : m ≤ m') :
    Function.Injective (inclusion (n := n) (V := V) (W := W) h) :=
  fun _ _ hab => Symbol.ext (by simpa using congrArg Symbol.coefficient hab)

theorem IsUniform.inclusion {a : Symbol n V W m} (ha : a.IsUniform) (h : m ≤ m') :
    (inclusion h a).IsUniform := by
  intro α β
  obtain ⟨C, hC, hCa⟩ := ha α β
  refine ⟨C, hC, fun x ξ => (hCa x ξ).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (rpow_weight_le_rpow_weight ξ (by linarith)) hC

/-- A symbol whose coefficient is that of a symbol with compact spatial support, possibly of a
different order, has compact spatial support. -/
theorem HasCompactSpatialSupport.of_coefficient_eq {a : Symbol n V W m} {b : Symbol n V W m'}
    (ha : a.HasCompactSpatialSupport) (h : b.coefficient = a.coefficient) :
    b.HasCompactSpatialSupport := by
  obtain ⟨K, hK, hKa⟩ := ha
  exact ⟨K, hK, fun x hx ξ => by rw [h, hKa x hx ξ]⟩

theorem HasCompactSpatialSupport.inclusion {a : Symbol n V W m} (ha : a.HasCompactSpatialSupport)
    (h : m ≤ m') : (inclusion h a).HasCompactSpatialSupport := ha.of_coefficient_eq rfl

end Inclusion

section Deriv

/-- One more frequency derivative lowers the order of the weight by one. -/
theorem order_sub_one_sub_length (m : ℝ) (β : List (Fin n)) (j : Fin n) :
    m - 1 - (β.length : ℝ) = m - ((β ++ [j]).length : ℝ) := by
  simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
  ring

/-- The frequency derivative `∂_{ξ_j} a` of a symbol of order `m`, a symbol of order `m - 1`. -/
def frequencyDeriv (j : Fin n) : Symbol n V W m →ₗ[ℂ] Symbol n V W (m - 1) where
  toFun a :=
    { coefficient := fun p => coordinateDeriv [j] (fun η => a.coefficient (p.1, η)) p.2
      contDiff_coefficient := a.contDiff_coefficient.coordinateDeriv_snd [j]
      exists_bound := fun K hK α β => by
        obtain ⟨C, hC, ha⟩ := a.exists_bound K hK α (β ++ [j])
        refine ⟨C, hC, fun x hx ξ => ?_⟩
        rw [mixedDeriv_coordinateDeriv_snd, order_sub_one_sub_length]
        exact ha x hx ξ }
  map_add' a b := by
    ext1
    funext p
    exact congrFun (coordinateDeriv_add [j]
      (contDiff_infty.1 (a.contDiff_coefficient.comp (contDiff_prodMk_right p.1)) _)
      (contDiff_infty.1 (b.contDiff_coefficient.comp (contDiff_prodMk_right p.1)) _)) p.2
  map_smul' c a := by
    ext1
    funext p
    exact congrFun (coordinateDeriv_const_smul [j] (fun η => a.coefficient (p.1, η)) c) p.2

@[simp]
theorem coefficient_frequencyDeriv (j : Fin n) (a : Symbol n V W m) (x ξ : CoordinateSpace n) :
    (frequencyDeriv j a).coefficient (x, ξ) =
      coordinateDeriv [j] (fun η => a.coefficient (x, η)) ξ := (rfl)

/-- Along the `j`-th coordinate direction, the frequency slice `ξ ↦ a(x, ξ)` of a symbol has line
derivative `∂_{ξ_j} a (x, ξ)`. -/
theorem hasLineDerivAt_coefficient_single (a : Symbol n V W m) (j : Fin n)
    (x ξ : CoordinateSpace n) :
    HasLineDerivAt ℝ (fun η => a.coefficient (x, η)) ((frequencyDeriv j a).coefficient (x, ξ)) ξ
      (EuclideanSpace.single j 1) := by
  rw [coefficient_frequencyDeriv, coordinateDeriv_cons, coordinateDeriv_nil]
  exact ((a.contDiff_coefficient.comp (contDiff_prodMk_right x)).differentiable
    (by simp) ξ).hasFDerivAt.hasLineDerivAt _

/-- The frequency derivative of the slice `ξ ↦ a(x, ξ)` of a symbol in the `j`-th coordinate
direction is the coefficient of its frequency derivative `∂_{ξ_j} a`. -/
theorem fderiv_coefficient_slice_single (a : Symbol n V W m) (j : Fin n) (x ξ : CoordinateSpace n) :
    fderiv ℝ (fun η ↦ a.coefficient (x, η)) ξ (EuclideanSpace.single j 1) =
      (frequencyDeriv j a).coefficient (x, ξ) := by
  rw [coefficient_frequencyDeriv, coordinateDeriv_cons, coordinateDeriv_nil]

/-- The mixed derivatives of `∂_{ξ_j} a` are those of `a` with one more frequency derivative. -/
@[simp]
theorem mixedDeriv_frequencyDeriv (j : Fin n) (a : Symbol n V W m) (α β : List (Fin n))
    (x ξ : CoordinateSpace n) :
    mixedDeriv α β (frequencyDeriv j a).coefficient x ξ =
      mixedDeriv α (β ++ [j]) a.coefficient x ξ := by
  have h : (frequencyDeriv j a).coefficient =
      fun p => coordinateDeriv [j] (fun η => a.coefficient (p.1, η)) p.2 :=
    funext fun p => coefficient_frequencyDeriv j a p.1 p.2
  rw [h, mixedDeriv_coordinateDeriv_snd]

/-- The spatial derivative `∂_{x_j} a` of a symbol of order `m`, again a symbol of order `m`. -/
def spatialDeriv (j : Fin n) : Symbol n V W m →ₗ[ℂ] Symbol n V W m where
  toFun a :=
    { coefficient := fun p => coordinateDeriv [j] (fun y => a.coefficient (y, p.2)) p.1
      contDiff_coefficient := a.contDiff_coefficient.coordinateDeriv_fst [j]
      exists_bound := fun K hK α β => by
        obtain ⟨C, hC, ha⟩ := a.exists_bound K hK (α ++ [j]) β
        exact ⟨C, hC, fun x hx ξ => by
          rw [mixedDeriv_coordinateDeriv_fst a.contDiff_coefficient]
          exact ha x hx ξ⟩ }
  map_add' a b := by
    ext1
    funext p
    exact congrFun (coordinateDeriv_add [j]
      (contDiff_infty.1 (a.contDiff_coefficient.comp (contDiff_prodMk_left p.2)) _)
      (contDiff_infty.1 (b.contDiff_coefficient.comp (contDiff_prodMk_left p.2)) _)) p.1
  map_smul' c a := by
    ext1
    funext p
    exact congrFun (coordinateDeriv_const_smul [j] (fun y => a.coefficient (y, p.2)) c) p.1

@[simp]
theorem coefficient_spatialDeriv (j : Fin n) (a : Symbol n V W m) (x ξ : CoordinateSpace n) :
    (spatialDeriv j a).coefficient (x, ξ) =
      coordinateDeriv [j] (fun y => a.coefficient (y, ξ)) x := (rfl)

/-- The mixed derivatives of `∂_{x_j} a` are those of `a` with one more position derivative. -/
@[simp]
theorem mixedDeriv_spatialDeriv (j : Fin n) (a : Symbol n V W m) (α β : List (Fin n))
    (x ξ : CoordinateSpace n) :
    mixedDeriv α β (spatialDeriv j a).coefficient x ξ =
      mixedDeriv (α ++ [j]) β a.coefficient x ξ := by
  have h : (spatialDeriv j a).coefficient =
      fun p => coordinateDeriv [j] (fun y => a.coefficient (y, p.2)) p.1 :=
    funext fun p => coefficient_spatialDeriv j a p.1 p.2
  rw [h, mixedDeriv_coordinateDeriv_fst a.contDiff_coefficient]

/-- Two frequency derivatives of a symbol commute. -/
theorem frequencyDeriv_comm (j l : Fin n) (a : Symbol n V W m) :
    frequencyDeriv j (frequencyDeriv l a) = frequencyDeriv l (frequencyDeriv j a) := by
  ext ⟨x, ξ⟩ : 2
  simp only [coefficient_frequencyDeriv]
  rw [← coordinateDeriv_append, ← coordinateDeriv_append]
  exact coordinateDeriv_pair_comm
    ((a.contDiff_coefficient.comp (contDiff_prodMk_right x)).of_le (by simp)) j l ξ

/-- Two spatial derivatives of a symbol commute. -/
theorem spatialDeriv_comm (j l : Fin n) (a : Symbol n V W m) :
    spatialDeriv j (spatialDeriv l a) = spatialDeriv l (spatialDeriv j a) := by
  ext ⟨x, ξ⟩ : 2
  simp only [coefficient_spatialDeriv]
  rw [← coordinateDeriv_append, ← coordinateDeriv_append]
  exact coordinateDeriv_pair_comm ((a.contDiff_coefficient_slice ξ).of_le (by simp)) j l x

/-- A spatial and a frequency derivative of a symbol commute. -/
theorem spatialDeriv_frequencyDeriv_comm (j l : Fin n) (a : Symbol n V W m) :
    spatialDeriv j (frequencyDeriv l a) = frequencyDeriv l (spatialDeriv j a) := by
  ext ⟨x, ξ⟩ : 2
  exact (coordinateDeriv_coordinateDeriv_comm a.contDiff_coefficient [j] [l] x ξ).symm

/-- The position derivative of a symbol in the `j`-th coordinate direction is the coefficient of
its spatial derivative `∂_{x_j} a`. -/
theorem fderiv_coefficient_single (a : Symbol n V W m) (j : Fin n) (x ξ : CoordinateSpace n) :
    fderiv ℝ (fun y ↦ a.coefficient (y, ξ)) x (EuclideanSpace.single j 1) =
      (spatialDeriv j a).coefficient (x, ξ) := by
  rw [coefficient_spatialDeriv, coordinateDeriv_cons, coordinateDeriv_nil]

/-- The derivative of a symbol along `(u, v)`, expanded in `∂_{x_k} a` and `∂_{ξ_k} a`. -/
theorem fderiv_coefficient_apply (a : Symbol n V W m) (q : CoordinateSpace n × CoordinateSpace n)
    (u v : CoordinateSpace n) :
    fderiv ℝ a.coefficient q (u, v) =
      ∑ k, u k • (spatialDeriv k a).coefficient q +
        ∑ k, v k • (frequencyDeriv k a).coefficient q :=
  fderiv_apply_eq_sum_coordinateDeriv (a.contDiff_coefficient.differentiable (by simp) q) (u, v)

/-- The position derivative of a symbol of order `m` is bounded by `C ⟨ξ⟩ ^ m` locally uniformly in
the position. -/
theorem exists_bound_fderiv_coefficient (a : Symbol n V W m) (K : Set (CoordinateSpace n))
    (hK : IsCompact K) :
    ∃ C, ∀ x ∈ K, ∀ ξ,
      ‖fderiv ℝ (fun y ↦ a.coefficient (y, ξ)) x‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
  choose C hC0 hC using fun j ↦ (spatialDeriv j a).exists_bound_coefficient K hK
  obtain ⟨D, -, hD⟩ :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.exists_opNorm_le (F := V →L[ℂ] W)
  refine ⟨D * ∑ j, C j, fun x hx ξ ↦ ?_⟩
  rw [mul_assoc]
  refine hD (mul_nonneg (Finset.sum_nonneg fun j _ ↦ hC0 j) (by positivity)) fun j ↦ ?_
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, fderiv_coefficient_single]
  refine (hC j x hx ξ).trans ?_
  gcongr
  exact Finset.single_le_sum (fun i _ ↦ hC0 i) (Finset.mem_univ j)

/-- The symbol estimates of `a` bound the Fréchet derivatives in `ξ` of each position derivative
`∂_x^α a(x, ξ)`: the `i`-th one is at most `G ⟨ξ⟩^(m - i)` for `x` in a compact set. -/
theorem exists_norm_iteratedFDeriv_coordinateDeriv_le (a : Symbol n V W m)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) (α : List (Fin n)) (i : ℕ) :
    ∃ G, 0 ≤ G ∧ ∀ x ∈ K, ∀ ξ,
      ‖iteratedFDeriv ℝ i (fun η => coordinateDeriv α (fun y => a.coefficient (y, η)) x) ξ‖ ≤
        G * (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2) := by
  choose A hA0 hA using fun β : List (Fin n) => a.exists_bound K hK α β
  refine ⟨∑ w : Fin i → Fin n, A (List.ofFn w), Finset.sum_nonneg fun w _ => hA0 _,
    fun x hx ξ => ?_⟩
  have hg : ContDiff ℝ ∞ fun η => coordinateDeriv α (fun y => a.coefficient (y, η)) x :=
    (a.contDiff_coefficient.coordinateDeriv_fst α).comp (contDiff_prodMk_right x)
  refine (norm_iteratedFDeriv_le_sum_coordinateDeriv (contDiff_infty.1 hg _) ξ).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ => ?_
  have h := hA (List.ofFn w) x hx ξ
  rwa [List.length_ofFn, mixedDeriv_eq_coordinateDeriv_snd a.contDiff_coefficient] at h

/-- **Increments of a symbol in the frequency.** For a symbol `a` of order `m`,
`‖a(x, ξ + v) - a(x, ξ)‖ ≤ C ⟨ξ⟩ ^ (m - 1) ⟨v⟩ ^ (|m - 1| + 1)` uniformly for positions in a
compact set: by the mean value theorem and Peetre's inequality, the frequency derivative of `a`,
of order `m - 1`, is at most `C ⟨ξ⟩ ^ (m - 1) ⟨v⟩ ^ |m - 1|` on the segment from `ξ` to
`ξ + v`. -/
theorem exists_norm_coefficient_add_sub_le (a : Symbol n V W m)
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ v, ‖a.coefficient (x, ξ + v) - a.coefficient (x, ξ)‖ ≤
      C * (1 + ‖ξ‖ ^ 2) ^ ((m - 1) / 2) * (1 + ‖v‖ ^ 2) ^ ((|m - 1| + 1) / 2) := by
  obtain ⟨G, hG0, hG⟩ := a.exists_norm_iteratedFDeriv_coordinateDeriv_le hK [] 1
  refine ⟨G * 2 ^ (|m - 1| / 2), by positivity, fun x hx ξ v ↦ ?_⟩
  set B := G * 2 ^ (|m - 1| / 2) * (1 + ‖ξ‖ ^ 2) ^ ((m - 1) / 2) *
    (1 + ‖v‖ ^ 2) ^ (|m - 1| / 2) with hB
  have hf : ContDiff ℝ ∞ fun ζ ↦ a.coefficient (x, ζ) :=
    a.contDiff_coefficient.comp (contDiff_prodMk_right x)
  have hbound : ∀ ζ ∈ segment ℝ ξ (ξ + v), ‖fderiv ℝ (fun ζ ↦ a.coefficient (x, ζ)) ζ‖ ≤ B := by
    intro ζ hζ
    rw [segment_eq_image', add_sub_cancel_left] at hζ
    obtain ⟨t, ht, rfl⟩ := hζ
    have h := hG x hx (ξ + t • v)
    simp only [coordinateDeriv_nil, norm_iteratedFDeriv_one, Nat.cast_one] at h
    have htv : ‖t • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg v) ht.2
    calc ‖fderiv ℝ (fun ζ ↦ a.coefficient (x, ζ)) (ξ + t • v)‖
        ≤ G * (2 ^ (|m - 1| / 2) * (1 + ‖ξ‖ ^ 2) ^ ((m - 1) / 2) *
            (1 + ‖t • v‖ ^ 2) ^ (|m - 1| / 2)) :=
          h.trans (by gcongr; exact one_add_norm_add_sq_rpow_le_mul _ _ _)
      _ ≤ G * (2 ^ (|m - 1| / 2) * (1 + ‖ξ‖ ^ 2) ^ ((m - 1) / 2) *
            (1 + ‖v‖ ^ 2) ^ (|m - 1| / 2)) := by gcongr
      _ = B := by ring
  have hmv := (convex_segment ξ (ξ + v)).norm_image_sub_le_of_norm_fderiv_le
    (fun ζ _ ↦ (hf.differentiable (by simp)).differentiableAt) hbound
    (left_mem_segment ℝ ξ (ξ + v)) (right_mem_segment ℝ ξ (ξ + v))
  rw [add_sub_cancel_left] at hmv
  have hv : ‖v‖ ≤ (1 + ‖v‖ ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hsplit : (1 + ‖v‖ ^ 2) ^ ((|m - 1| + 1) / 2) =
      (1 + ‖v‖ ^ 2) ^ (|m - 1| / 2) * (1 + ‖v‖ ^ 2) ^ ((1 : ℝ) / 2) :=
    one_add_norm_sq_rpow_add v _ _
  calc ‖a.coefficient (x, ξ + v) - a.coefficient (x, ξ)‖ ≤ B * ‖v‖ := hmv
    _ ≤ B * (1 + ‖v‖ ^ 2) ^ ((1 : ℝ) / 2) := by gcongr
    _ = _ := by rw [hsplit, hB]; ring

/-- Frequency derivatives commute with the order inclusions. -/
@[simp]
theorem frequencyDeriv_inclusion (j : Fin n) (h : m ≤ m') (a : Symbol n V W m) :
    frequencyDeriv j (inclusion h a) = inclusion (by linarith) (frequencyDeriv j a) := by
  ext ⟨x, ξ⟩ : 2
  simp

/-- Spatial derivatives commute with the order inclusions. -/
@[simp]
theorem spatialDeriv_inclusion (j : Fin n) (h : m ≤ m') (a : Symbol n V W m) :
    spatialDeriv j (inclusion h a) = inclusion h (spatialDeriv j a) := by
  ext ⟨x, ξ⟩ : 2
  simp

theorem IsUniform.frequencyDeriv {a : Symbol n V W m} (ha : a.IsUniform) (j : Fin n) :
    (frequencyDeriv j a).IsUniform := by
  intro α β
  obtain ⟨C, hC, hCa⟩ := ha α (β ++ [j])
  refine ⟨C, hC, fun x ξ => ?_⟩
  rw [mixedDeriv_frequencyDeriv, order_sub_one_sub_length]
  exact hCa x ξ

theorem IsUniform.spatialDeriv {a : Symbol n V W m} (ha : a.IsUniform) (j : Fin n) :
    (spatialDeriv j a).IsUniform := by
  intro α β
  obtain ⟨C, hC, hCa⟩ := ha (α ++ [j]) β
  refine ⟨C, hC, fun x ξ => ?_⟩
  rw [mixedDeriv_spatialDeriv]
  exact hCa x ξ

/-- The frequency Laplacian `Δ_ξ a = ∑ⱼ ∂²_{ξ_j} a` of a symbol of order `m`, a symbol of order
`m - 2`. -/
def frequencyLaplacian : Symbol n V W m →ₗ[ℂ] Symbol n V W (m - 2) :=
  ∑ j, inclusion (by linarith) ∘ₗ frequencyDeriv j ∘ₗ frequencyDeriv (m := m) j

@[simp]
theorem coefficient_frequencyLaplacian (a : Symbol n V W m) (x ξ : CoordinateSpace n) :
    (frequencyLaplacian a).coefficient (x, ξ) =
      ∑ j, coordinateDeriv [j]
        (fun η => coordinateDeriv [j] (fun ζ => a.coefficient (x, ζ)) η) ξ := by
  simp [frequencyLaplacian]

/-- The frequency Laplacian is the sum of the second frequency derivatives `∂²_{ξ_j} a`. -/
theorem frequencyLaplacian_eq_sum (a : Symbol n V W m) :
    frequencyLaplacian a =
      ∑ j, inclusion (by linarith) (frequencyDeriv j (frequencyDeriv (m := m) j a)) := by
  simp [frequencyLaplacian]

/-- Mixed derivatives of `Δ_ξ a` are sums of those of `a` with two more frequency derivatives. -/
@[simp]
theorem mixedDeriv_frequencyLaplacian (a : Symbol n V W m) (α β : List (Fin n))
    (x ξ : CoordinateSpace n) :
    mixedDeriv α β (frequencyLaplacian a).coefficient x ξ =
      ∑ j, mixedDeriv α (β ++ [j, j]) a.coefficient x ξ := by
  simp [frequencyLaplacian_eq_sum, coefficient_sum, coefficient_inclusion,
    mixedDeriv_sum fun _ _ => Symbol.contDiff_coefficient _]

/-- The iterated frequency Laplacian `Δ_ξ^N a` of a symbol of order `m`, a symbol of order
`m - 2N`. -/
def frequencyLaplacianPow : (N : ℕ) → {m : ℝ} → Symbol n V W m →ₗ[ℂ] Symbol n V W (m - 2 * N)
  | 0, _ => inclusion (by simp)
  | N + 1, _ => inclusion (by push_cast; linarith) ∘ₗ frequencyLaplacianPow N ∘ₗ frequencyLaplacian

@[simp]
theorem coefficient_frequencyLaplacianPow_zero (a : Symbol n V W m) :
    (frequencyLaplacianPow 0 a).coefficient = a.coefficient := by simp [frequencyLaplacianPow]

theorem coefficient_frequencyLaplacianPow_succ (N : ℕ) (a : Symbol n V W m) :
    (frequencyLaplacianPow (N + 1) a).coefficient =
      (frequencyLaplacianPow N (frequencyLaplacian a)).coefficient := by
  simp [frequencyLaplacianPow]

theorem coefficient_frequencyLaplacianPow_succ' (N : ℕ) (a : Symbol n V W m) :
    (frequencyLaplacianPow (N + 1) a).coefficient =
      (frequencyLaplacian (frequencyLaplacianPow N a)).coefficient := by
  induction N generalizing m with
  | zero => exact funext fun ⟨x, ξ⟩ => by simp [coefficient_frequencyLaplacianPow_succ]
  | succ N ih =>
    funext ⟨x, ξ⟩
    rw [coefficient_frequencyLaplacianPow_succ, ih, coefficient_frequencyLaplacian,
      coefficient_frequencyLaplacian, coefficient_frequencyLaplacianPow_succ]

/-- **Locality of the frequency Laplacian.** If at a position `x` the coefficients of `a` and `b`
agree for frequencies near `ξ`, then so do the coefficients of `Δ_ξ^N a` and `Δ_ξ^N b`. -/
theorem _root_.Filter.EventuallyEq.coefficient_frequencyLaplacianPow {m' : ℝ} {a : Symbol n V W m}
    {b : Symbol n V W m'} {x ξ : CoordinateSpace n}
    (h : (fun η => a.coefficient (x, η)) =ᶠ[nhds ξ] fun η => b.coefficient (x, η)) (N : ℕ) :
    (fun η => (frequencyLaplacianPow N a).coefficient (x, η)) =ᶠ[nhds ξ]
      fun η => (frequencyLaplacianPow N b).coefficient (x, η) := by
  induction N with
  | zero => simpa using h
  | succ N ih =>
    filter_upwards [Filter.eventually_all.2 fun j => (ih.coordinateDeriv [j]).coordinateDeriv [j]]
      with η hη
    simp [coefficient_frequencyLaplacianPow_succ', hη]

/-- If `a` vanishes at `x` for all frequencies in an open set `U`, then so does `Δ_ξ^N a`. -/
theorem coefficient_frequencyLaplacianPow_eq_zero_of_isOpen (a : Symbol n V W m)
    {U : Set (CoordinateSpace n)} (hU : IsOpen U) (x : CoordinateSpace n)
    (ha : ∀ ξ ∈ U, a.coefficient (x, ξ) = 0) (N : ℕ) {ξ : CoordinateSpace n} (hξ : ξ ∈ U) :
    (frequencyLaplacianPow N a).coefficient (x, ξ) = 0 := by
  simpa using (Filter.EventuallyEq.coefficient_frequencyLaplacianPow (b := (0 : Symbol n V W m))
    (Filter.eventually_of_mem (hU.mem_nhds hξ) fun η hη => by simpa using ha η hη) N).eq_of_nhds

/-- If a symbol vanishes for all frequencies at the position `x`, so does each of its frequency
derivatives. -/
theorem coefficient_frequencyDeriv_eq_zero {a : Symbol n V W m} {x : CoordinateSpace n}
    (ha : ∀ ξ, a.coefficient (x, ξ) = 0) (j : Fin n) (ξ : CoordinateSpace n) :
    (frequencyDeriv j a).coefficient (x, ξ) = 0 := by
  rw [coefficient_frequencyDeriv, show (fun η => a.coefficient (x, η)) = 0 from funext ha,
    coordinateDeriv_zero, Pi.zero_apply]

/-- If a symbol vanishes at all positions outside a closed set `K`, so does each of its position
derivatives. -/
theorem coefficient_spatialDeriv_eq_zero {a : Symbol n V W m} {K : Set (CoordinateSpace n)}
    (hK : IsClosed K) (ha : ∀ x ∉ K, ∀ ξ, a.coefficient (x, ξ) = 0) (j : Fin n)
    {x : CoordinateSpace n} (hx : x ∉ K) (ξ : CoordinateSpace n) :
    (spatialDeriv j a).coefficient (x, ξ) = 0 := by
  have h : (fun y => a.coefficient (y, ξ)) =ᶠ[nhds x] 0 :=
    Filter.eventually_of_mem (hK.isOpen_compl.mem_nhds hx) fun y hy => ha y hy ξ
  rw [coefficient_spatialDeriv, (h.coordinateDeriv [j]).eq_of_nhds, coordinateDeriv_zero,
    Pi.zero_apply]

theorem HasCompactSpatialSupport.frequencyDeriv {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) (j : Fin n) :
    (frequencyDeriv j a).HasCompactSpatialSupport := by
  obtain ⟨K, hK, hKa⟩ := ha
  exact ⟨K, hK, fun x hx ξ => coefficient_frequencyDeriv_eq_zero (hKa x hx) j ξ⟩

theorem HasCompactSpatialSupport.spatialDeriv {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) (j : Fin n) :
    (spatialDeriv j a).HasCompactSpatialSupport := by
  obtain ⟨K, hK, hKa⟩ := ha
  exact ⟨K, hK, fun x hx ξ => coefficient_spatialDeriv_eq_zero hK.isClosed hKa j hx ξ⟩

end Deriv

section Spatial

/-- The order-zero weight with no frequency derivative is `1`. -/
private theorem rpow_weight_zero (ξ : CoordinateSpace n) :
    (1 + ‖ξ‖ ^ 2) ^ (((0 : ℝ) - ([] : List (Fin n)).length) / 2) = 1 := by simp

/-- A smooth frequency-independent coefficient `a(x, ξ) = f(x)`, the symbol of multiplication by
`f`, is a symbol of order `0`. -/
def ofSpatial (f : CoordinateSpace n → V →L[ℂ] W) (hf : ContDiff ℝ ∞ f) : Symbol n V W 0 where
  coefficient := fun p => f p.1
  contDiff_coefficient := hf.comp contDiff_fst
  exists_bound := fun K hK α β => by
    rcases eq_or_ne β [] with rfl | hβ
    · obtain ⟨C, hC⟩ :=
        hK.exists_bound_of_continuousOn (hf.coordinateDeriv α).continuous.continuousOn
      refine ⟨max C 0, le_max_right _ _, fun x hx ξ => ?_⟩
      rw [mixedDeriv_nil_comp_fst, rpow_weight_zero, mul_one]
      exact (hC x hx).trans (le_max_left _ _)
    · exact ⟨0, le_rfl, fun x _ ξ => by simp [mixedDeriv_comp_fst f α hβ]⟩

@[simp]
theorem coefficient_ofSpatial (f : CoordinateSpace n → V →L[ℂ] W) (hf : ContDiff ℝ ∞ f)
    (p : CoordinateSpace n × CoordinateSpace n) : (ofSpatial f hf).coefficient p = f p.1 := (rfl)

/-- The coefficient of the symbol `ofSpatial f` of multiplication by `f`, as a function. -/
theorem coefficient_ofSpatial_eq (f : CoordinateSpace n → V →L[ℂ] W) (hf : ContDiff ℝ ∞ f) :
    (ofSpatial f hf).coefficient = fun p ↦ f p.1 := (rfl)

@[simp]
theorem ofSpatial_zero (hf : ContDiff ℝ ∞ (0 : CoordinateSpace n → V →L[ℂ] W)) :
    ofSpatial 0 hf = 0 := Symbol.ext <| funext fun _ => by simp

theorem ofSpatial_add {f g : CoordinateSpace n → V →L[ℂ] W} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : ofSpatial (f + g) (hf.add hg) = ofSpatial f hf + ofSpatial g hg :=
  Symbol.ext <| funext fun _ => by simp

theorem ofSpatial_sub {f g : CoordinateSpace n → V →L[ℂ] W} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) : ofSpatial (f - g) (hf.sub hg) = ofSpatial f hf - ofSpatial g hg :=
  Symbol.ext <| funext fun _ => by simp

/-- The symbol of multiplication by `f` satisfies uniform estimates exactly when every
coordinate derivative of `f` is bounded. -/
theorem isUniform_ofSpatial_iff {f : CoordinateSpace n → V →L[ℂ] W} (hf : ContDiff ℝ ∞ f) :
    (ofSpatial f hf).IsUniform ↔ ∀ α : List (Fin n), ∃ C, ∀ x, ‖coordinateDeriv α f x‖ ≤ C := by
  have hc := coefficient_ofSpatial_eq f hf
  refine ⟨fun h α => ?_, fun h α β => ?_⟩
  · obtain ⟨C, -, hC⟩ := h α []
    refine ⟨C, fun x => ?_⟩
    simpa [hc, mixedDeriv_nil_comp_fst, rpow_weight_zero] using hC x 0
  · rcases eq_or_ne β [] with rfl | hβ
    · obtain ⟨C, hC⟩ := h α
      refine ⟨max C 0, le_max_right _ _, fun x ξ => ?_⟩
      rw [hc, mixedDeriv_nil_comp_fst, rpow_weight_zero, mul_one]
      exact (hC x).trans (le_max_left _ _)
    · exact ⟨0, le_rfl, fun x ξ => by simp [hc, mixedDeriv_comp_fst f α hβ]⟩

/-- The symbol of multiplication by `f` has compact spatial support exactly when `f` has compact
support. Composing with it is a spatial cutoff: by `HasCompactSpatialSupport.comp_right`, a
compactly supported smooth `f` cuts every symbol off to one with compact spatial support, which
therefore satisfies uniform estimates. -/
theorem hasCompactSpatialSupport_ofSpatial_iff {f : CoordinateSpace n → V →L[ℂ] W}
    (hf : ContDiff ℝ ∞ f) : (ofSpatial f hf).HasCompactSpatialSupport ↔ HasCompactSupport f := by
  refine ⟨fun ⟨K, hK, hKf⟩ => HasCompactSupport.intro hK fun x hx => ?_, fun h => ?_⟩
  · simpa using hKf x hx 0
  · exact ⟨tsupport f, h, fun x hx _ => by simpa using image_eq_zero_of_notMem_tsupport hx⟩

/-- The local estimates do not imply the uniform ones: the coordinate function `x_j`, times a
nonzero coefficient `T`, is a symbol of order `0` that is unbounded in the position. -/
theorem not_isUniform_ofSpatial_smul (j : Fin n) {T : V →L[ℂ] W} (hT : T ≠ 0)
    (hf : ContDiff ℝ ∞ fun x : CoordinateSpace n => x j • T) :
    ¬(ofSpatial _ hf).IsUniform := by
  rw [isUniform_ofSpatial_iff]
  intro h
  obtain ⟨C, hC⟩ := h []
  have hT' : 0 < ‖T‖ := norm_pos_iff.mpr hT
  have hx := hC (EuclideanSpace.single j ((|C| + 1) / ‖T‖))
  simp only [coordinateDeriv_nil, PiLp.single_apply, ite_true, norm_smul, Real.norm_eq_abs] at hx
  rw [abs_of_nonneg (by positivity), div_mul_cancel₀ _ hT'.ne'] at hx
  linarith [le_abs_self C]

/-- The constant symbol with coefficient `T`, a symbol of order `0`. -/
def const (T : V →L[ℂ] W) : Symbol n V W 0 := ofSpatial (fun _ => T) contDiff_const

@[simp]
theorem coefficient_const (T : V →L[ℂ] W) (p : CoordinateSpace n × CoordinateSpace n) :
    (const T : Symbol n V W 0).coefficient p = T := (rfl)

/-- A constant symbol satisfies the order-zero estimates uniformly. -/
theorem isUniform_const (T : V →L[ℂ] W) : (const T : Symbol n V W 0).IsUniform := by
  refine (isUniform_ofSpatial_iff contDiff_const).2 fun α => ⟨‖T‖, fun x => ?_⟩
  rcases eq_or_ne α [] with rfl | hα
  · simp
  · simp [coordinateDeriv_const T hα]

/-- In positive dimension a nonzero constant symbol does not have compact spatial support. -/
theorem not_hasCompactSpatialSupport_const (hn : 0 < n) {T : V →L[ℂ] W} (hT : T ≠ 0) :
    ¬(const T : Symbol n V W 0).HasCompactSpatialSupport := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa [const, hasCompactSpatialSupport_ofSpatial_iff, HasCompactSupport, tsupport,
    Function.support_const hT] using noncompact_univ (CoordinateSpace n)

variable (V) in
/-- The symbol `ψ(x) id_V` of multiplication by a smooth real function `ψ`. -/
def cutoff {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) : Symbol n V V 0 :=
  ofSpatial (fun x => ψ x • ContinuousLinearMap.id ℂ V) (hψ.smul contDiff_const)

@[simp]
theorem coefficient_cutoff {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (cutoff V hψ).coefficient p = ψ p.1 • ContinuousLinearMap.id ℂ V := by
  rw [cutoff, coefficient_ofSpatial]

/-- The symbol of multiplication by a compactly supported smooth function has compact spatial
support. -/
theorem hasCompactSpatialSupport_cutoff {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) : (cutoff V hψ).HasCompactSpatialSupport :=
  (hasCompactSpatialSupport_ofSpatial_iff _).2 hψc.smul_right

/-- The position derivatives of the cutoff symbol are those of `ψ`. -/
theorem mixedDeriv_cutoff {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (α : List (Fin n))
    (x ξ : CoordinateSpace n) :
    mixedDeriv α [] (cutoff V hψ).coefficient x ξ =
      coordinateDeriv α ψ x • ContinuousLinearMap.id ℂ V := by
  rw [cutoff, coefficient_ofSpatial_eq,
    mixedDeriv_nil_comp_fst (fun y => ψ y • ContinuousLinearMap.id ℂ V)]
  exact (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
    (ContinuousLinearMap.id ℂ V)).coordinateDeriv_comp_left α (hψ.of_le (by simp)) x

/-- If `ψ` is constant near `x`, all nonempty position derivatives of the cutoff symbol vanish
at `x`. -/
theorem mixedDeriv_cutoff_eq_zero {ψ : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {x : CoordinateSpace n} {c : ℝ} (hx : ψ =ᶠ[nhds x] fun _ => c) {α : List (Fin n)}
    (hα : α ≠ []) (ξ : CoordinateSpace n) :
    mixedDeriv α [] (cutoff V hψ).coefficient x ξ = 0 := by
  rw [mixedDeriv_cutoff, (hx.coordinateDeriv α).eq_of_nhds, coordinateDeriv_const c hα,
    Pi.zero_apply, zero_smul]

/-- The cutoff symbol is additive in the cutoff function. -/
theorem cutoff_add {ψ ψ' : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ' : ContDiff ℝ ∞ ψ') : cutoff V (hψ.add hψ') = cutoff V hψ + cutoff V hψ' :=
  Symbol.ext <| funext fun _ => by simp [add_smul]

/-- The cutoff symbol commutes with subtraction of cutoff functions. -/
theorem cutoff_sub {ψ ψ' : CoordinateSpace n → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ' : ContDiff ℝ ∞ ψ') : cutoff V (hψ.sub hψ') = cutoff V hψ - cutoff V hψ' :=
  Symbol.ext <| funext fun _ => by simp [sub_smul]

/-- The cutoff symbol of the zero function is zero. -/
@[simp]
theorem cutoff_zero (hψ : ContDiff ℝ ∞ (0 : CoordinateSpace n → ℝ)) :
    cutoff V hψ = 0 := Symbol.ext <| funext fun _ => by simp

end Spatial

section Frequency

variable {b : CoordinateSpace n → V →L[ℂ] W}

/-- A smooth frequency-only coefficient `a(x, ξ) = b(ξ)` whose derivatives satisfy
`‖D^k b(ξ)‖ ≤ C_k ⟨ξ⟩ ^ (m - k)` is a symbol of order `m`. Its quantization is the Fourier
multiplier `b(D)` (`TauCeti.Symbol.quantizeSchwartzValue_ofFrequency`). -/
def ofFrequency (b : CoordinateSpace n → V →L[ℂ] W) (hb : ContDiff ℝ ∞ b)
    (hbound : ∀ k : ℕ, ∃ C, ∀ ξ, ‖iteratedFDeriv ℝ k b ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2)) :
    Symbol n V W m where
  coefficient p := b p.2
  contDiff_coefficient := hb.comp contDiff_snd
  exists_bound _ _ α β :=
    (exists_bound_mixedDeriv_comp_snd (hb.of_le (mod_cast le_top)) (hbound β.length) α).imp
      fun _ hC => ⟨hC.1, fun x _ ξ => hC.2 x ξ⟩

variable (hb : ContDiff ℝ ∞ b)
  (hbound : ∀ k : ℕ, ∃ C, ∀ ξ, ‖iteratedFDeriv ℝ k b ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - k) / 2))

@[simp]
theorem coefficient_ofFrequency (p : CoordinateSpace n × CoordinateSpace n) :
    (ofFrequency b hb hbound).coefficient p = b p.2 := (rfl)

/-- A frequency-only symbol does not depend on the position. -/
@[simp]
theorem spatialDeriv_ofFrequency (j : Fin n) : spatialDeriv j (ofFrequency b hb hbound) = 0 :=
  Symbol.ext <| funext fun ⟨_, _⟩ => by simp [coordinateDeriv_const _ (List.cons_ne_nil j [])]

/-- A frequency-only symbol satisfies its estimates uniformly in the position. -/
theorem isUniform_ofFrequency : (ofFrequency b hb hbound).IsUniform :=
  isUniform_iff.2 fun α β =>
    exists_bound_mixedDeriv_comp_snd (hb.of_le (mod_cast le_top)) (hbound β.length) α

end Frequency

section Comp

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] {m'' : ℝ}

/-- The **Leibniz estimate** for a continuous bilinear map `B`: bounds `C s t ⟨ξ⟩^(μ - |t|)` and
`D s t ⟨ξ⟩^(ν - |t|)` on the mixed derivatives of `f` and `g` at `(x, ξ)` of total length at most
`|α| + |β|` bound the mixed derivative `∂_x^α ∂_ξ^β` of `p ↦ B (f p) (g p)` by `‖B‖` times a
constant times `⟨ξ⟩^(μ + ν - |β|)`. The constant sums `C s₁ t₁ * D s₂ t₂` over all splittings of
`α` into `s₁, s₂` and of `β` into `t₁, t₂`, as in the Leibniz rule
`ContinuousLinearMap.mixedDeriv_of_bilinear`. -/
theorem _root_.ContinuousLinearMap.norm_mixedDeriv_le_of_bilinear {F G H : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (B : F →L[ℝ] G →L[ℝ] H)
    {f : CoordinateSpace n × CoordinateSpace n → F} {g : CoordinateSpace n × CoordinateSpace n → G}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {x ξ : CoordinateSpace n} {μ ν : ℝ}
    {C D : List (Fin n) → List (Fin n) → ℝ} (α β : List (Fin n))
    (hC : ∀ s t, s.length + t.length ≤ α.length + β.length →
      ‖mixedDeriv s t f x ξ‖ ≤ C s t * (1 + ‖ξ‖ ^ 2) ^ ((μ - t.length) / 2))
    (hD : ∀ s t, s.length + t.length ≤ α.length + β.length →
      ‖mixedDeriv s t g x ξ‖ ≤ D s t * (1 + ‖ξ‖ ^ 2) ^ ((ν - t.length) / 2)) :
    ‖mixedDeriv α β (fun p => B (f p) (g p)) x ξ‖ ≤
      ‖B‖ * (β.sublists'.revzip.map fun t =>
        (α.sublists'.revzip.map fun s => C s.1 t.1 * D s.2 t.2).sum).sum *
        (1 + ‖ξ‖ ^ 2) ^ ((μ + ν - β.length) / 2) := by
  have hlen : ∀ {l : List (Fin n)}, ∀ q ∈ l.sublists'.revzip,
      q.1.length + q.2.length = l.length := fun q hq => by
    rw [← List.length_append, (List.revzip_sublists' _ _ _ hq).length_eq]
  rw [B.mixedDeriv_of_bilinear (hf.of_le (by exact_mod_cast le_top))
    (hg.of_le (by exact_mod_cast le_top)), ← List.sum_map_mul_left, ← List.sum_map_mul_right]
  refine (List.le_sum_of_subadditive norm norm_zero.le norm_add_le _).trans ?_
  rw [List.map_map]
  refine List.sum_le_sum fun t ht => ?_
  refine (List.le_sum_of_subadditive norm norm_zero.le norm_add_le _).trans ?_
  rw [List.map_map, ← List.sum_map_mul_left, ← List.sum_map_mul_right]
  refine List.sum_le_sum fun s hs => ?_
  have hs' := hlen s hs
  have ht' := hlen t ht
  have hC' := hC s.1 t.1 (by omega)
  have hD' := hD s.2 t.2 (by omega)
  have hw : (1 + ‖ξ‖ ^ 2) ^ ((μ + ν - β.length) / 2) =
      (1 + ‖ξ‖ ^ 2) ^ ((μ - t.1.length) / 2) * (1 + ‖ξ‖ ^ 2) ^ ((ν - t.2.length) / 2) := by
    rw [← one_add_norm_sq_rpow_add, ← ht']
    push_cast
    ring_nf
  calc ‖B (mixedDeriv s.1 t.1 f x ξ) (mixedDeriv s.2 t.2 g x ξ)‖
      ≤ ‖B‖ * ‖mixedDeriv s.1 t.1 f x ξ‖ * ‖mixedDeriv s.2 t.2 g x ξ‖ := B.le_opNorm₂ _ _
    _ ≤ ‖B‖ * (C s.1 t.1 * (1 + ‖ξ‖ ^ 2) ^ ((μ - t.1.length) / 2)) *
        (D s.2 t.2 * (1 + ‖ξ‖ ^ 2) ^ ((ν - t.2.length) / 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hC' B.opNorm_nonneg) hD' (norm_nonneg _)
          (mul_nonneg B.opNorm_nonneg ((norm_nonneg _).trans hC'))
    _ = ‖B‖ * (C s.1 t.1 * D s.2 t.2) * (1 + ‖ξ‖ ^ 2) ^ ((μ + ν - β.length) / 2) := by
        rw [hw]
        ring

/-- The constant in `norm_mixedDeriv_comp_le` is nonnegative. -/
private theorem comp_bound_nonneg {C D : List (Fin n) → List (Fin n) → ℝ}
    (hC : ∀ s t, 0 ≤ C s t) (hD : ∀ s t, 0 ≤ D s t) (α β : List (Fin n)) :
    0 ≤ (β.sublists'.revzip.map fun t =>
        (α.sublists'.revzip.map fun s => C s.1 t.1 * D s.2 t.2).sum).sum :=
  List.sum_nonneg fun _ h => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 h
    exact List.sum_nonneg fun _ h' => by
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 h'
      exact mul_nonneg (hC _ _) (hD _ _)

/-- The product estimate behind `TauCeti.Symbol.comp`: bounds `C s t ⟨ξ⟩^(m' - |t|)` and
`D s t ⟨ξ⟩^(m - |t|)` on all mixed derivatives of `b` and `a` at `(x, ξ)` bound the mixed
derivative `∂_x^α ∂_ξ^β` of `b ∘ a` by a constant times `⟨ξ⟩^(m' + m - |β|)`. The constant sums
`C s₁ t₁ * D s₂ t₂` over all splittings of `α` into `s₁, s₂` and of `β` into `t₁, t₂`, as in the
Leibniz rule. This is `ContinuousLinearMap.norm_mixedDeriv_le_of_bilinear` for composition, whose
norm is at most `1`. -/
theorem norm_mixedDeriv_comp_le {b : CoordinateSpace n × CoordinateSpace n → W →L[ℂ] U}
    {a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W} (hb : ContDiff ℝ ∞ b)
    (ha : ContDiff ℝ ∞ a) {x ξ : CoordinateSpace n} {C D : List (Fin n) → List (Fin n) → ℝ}
    (hC : ∀ s t, ‖mixedDeriv s t b x ξ‖ ≤ C s t * (1 + ‖ξ‖ ^ 2) ^ ((m' - t.length) / 2))
    (hD : ∀ s t, ‖mixedDeriv s t a x ξ‖ ≤ D s t * (1 + ‖ξ‖ ^ 2) ^ ((m - t.length) / 2))
    (α β : List (Fin n)) :
    ‖mixedDeriv α β (fun p => (b p).comp (a p)) x ξ‖ ≤
      (β.sublists'.revzip.map fun t =>
        (α.sublists'.revzip.map fun s => C s.1 t.1 * D s.2 t.2).sum).sum *
        (1 + ‖ξ‖ ^ 2) ^ ((m' + m - β.length) / 2) := by
  -- Composition of `ℂ`-linear maps: `ℝ`-bilinear of norm `≤ 1` (normed codomain given explicitly).
  let _ : SeminormedAddCommGroup ((V →L[ℂ] W) →L[ℝ] V →L[ℂ] U) := inferInstance
  let _ : NormedSpace ℝ ((V →L[ℂ] W) →L[ℝ] V →L[ℂ] U) := inferInstance
  let B := (ContinuousLinearMap.compL ℂ V W U).bilinearRestrictScalars ℝ ℝ
  have hB : ‖B‖ ≤ 1 := B.opNorm_le_bound₂ zero_le_one fun u v => by
    simpa [B] using ContinuousLinearMap.opNorm_comp_le u v
  have hS := comp_bound_nonneg
    (fun s t => nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC s t)) (by positivity))
    (fun s t => nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hD s t)) (by positivity)) α β
  refine (B.norm_mixedDeriv_le_of_bilinear hb ha α β (fun s t _ => hC s t)
    (fun s t _ => hD s t)).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hS hB) (by positivity)

/-- The pointwise composition `(x, ξ) ↦ b(x, ξ) ∘ a(x, ξ)` of symbols of orders `m'` and `m` is a
symbol of order `m' + m`. For matrix-valued symbols this is the matrix product. -/
def comp (b : Symbol n W U m') (a : Symbol n V W m) : Symbol n V U (m' + m) where
  coefficient p := (b.coefficient p).comp (a.coefficient p)
  contDiff_coefficient :=
    -- Composition of `ℂ`-linear maps, viewed as a continuous `ℝ`-bilinear map.
    (((ContinuousLinearMap.compL ℂ V W U).bilinearRestrictScalars ℝ ℝ).isBoundedBilinearMap.contDiff
      (n := ∞)).comp (b.contDiff_coefficient.prodMk a.contDiff_coefficient)
  exists_bound K hK α β := by
    choose C hC0 hC using fun s t => b.exists_bound K hK s t
    choose D hD0 hD using fun s t => a.exists_bound K hK s t
    exact ⟨_, comp_bound_nonneg hC0 hD0 α β, fun x hx ξ => norm_mixedDeriv_comp_le
      b.contDiff_coefficient a.contDiff_coefficient (fun s t => hC s t x hx ξ)
      (fun s t => hD s t x hx ξ) α β⟩

@[simp]
theorem coefficient_comp (b : Symbol n W U m') (a : Symbol n V W m)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (b.comp a).coefficient p = (b.coefficient p).comp (a.coefficient p) := (rfl)

theorem comp_add (b : Symbol n W U m') (a₁ a₂ : Symbol n V W m) :
    b.comp (a₁ + a₂) = b.comp a₁ + b.comp a₂ := by
  ext p : 2
  simp [ContinuousLinearMap.comp_add]

theorem add_comp (b₁ b₂ : Symbol n W U m') (a : Symbol n V W m) :
    (b₁ + b₂).comp a = b₁.comp a + b₂.comp a := by
  ext p : 2
  simp [ContinuousLinearMap.add_comp]

@[simp]
theorem comp_smul (c : ℂ) (b : Symbol n W U m') (a : Symbol n V W m) :
    b.comp (c • a) = c • b.comp a := by
  ext p : 2
  simp

@[simp]
theorem smul_comp (c : ℂ) (b : Symbol n W U m') (a : Symbol n V W m) :
    (c • b).comp a = c • b.comp a := by
  ext p : 2
  simp [ContinuousLinearMap.smul_comp]

@[simp]
theorem comp_zero (b : Symbol n W U m') : b.comp (0 : Symbol n V W m) = 0 := by
  ext1
  funext p
  simp

@[simp]
theorem zero_comp (a : Symbol n V W m) : (0 : Symbol n W U m').comp a = 0 := by
  ext1
  funext p
  simp

@[simp]
theorem comp_neg (b : Symbol n W U m') (a : Symbol n V W m) : b.comp (-a) = -b.comp a := by
  ext1
  funext p
  simp

@[simp]
theorem neg_comp (b : Symbol n W U m') (a : Symbol n V W m) : (-b).comp a = -b.comp a := by
  ext1
  funext p
  simp

theorem comp_sub (b : Symbol n W U m') (a₁ a₂ : Symbol n V W m) :
    b.comp (a₁ - a₂) = b.comp a₁ - b.comp a₂ := by
  ext1
  funext p
  simp [ContinuousLinearMap.comp_sub]

theorem sub_comp (b₁ b₂ : Symbol n W U m') (a : Symbol n V W m) :
    (b₁ - b₂).comp a = b₁.comp a - b₂.comp a := by
  ext1
  funext p
  simp [ContinuousLinearMap.sub_comp]

/-- Composing after raising the order of the outer symbol raises the order of the composition. -/
theorem inclusion_comp (h : m' ≤ m'') (b : Symbol n W U m') (a : Symbol n V W m) :
    (inclusion h b).comp a = inclusion (by linarith) (b.comp a) := by
  ext1
  funext p
  simp only [coefficient_comp, coefficient_inclusion]

/-- Composing after raising the order of the inner symbol raises the order of the composition. -/
theorem comp_inclusion (h : m ≤ m'') (b : Symbol n W U m') (a : Symbol n V W m) :
    b.comp (inclusion h a) = inclusion (by linarith) (b.comp a) := by
  ext1
  funext p
  simp only [coefficient_comp, coefficient_inclusion]

/-- Composition of symbols is associative, up to the identification of the orders
`(m'' + m') + m = m'' + (m' + m)`. -/
theorem comp_assoc {U' : Type*} [NormedAddCommGroup U'] [NormedSpace ℂ U'] (c : Symbol n U U' m'')
    (b : Symbol n W U m') (a : Symbol n V W m) :
    (c.comp b).comp a = inclusion (add_assoc m'' m' m).ge (c.comp (b.comp a)) := by
  ext1
  funext p
  simp only [coefficient_comp, coefficient_inclusion, ContinuousLinearMap.comp_assoc]

theorem IsUniform.comp {b : Symbol n W U m'} {a : Symbol n V W m} (hb : b.IsUniform)
    (ha : a.IsUniform) : (b.comp a).IsUniform := by
  intro α β
  choose C hC0 hC using hb
  choose D hD0 hD using ha
  exact ⟨_, comp_bound_nonneg hC0 hD0 α β, fun x ξ => norm_mixedDeriv_comp_le
    b.contDiff_coefficient a.contDiff_coefficient (fun s t => hC s t x ξ)
    (fun s t => hD s t x ξ) α β⟩

/-- Composing a symbol with compact spatial support on the right with another symbol keeps compact
spatial support. -/
theorem HasCompactSpatialSupport.comp_right {b : Symbol n W U m'}
    (hb : b.HasCompactSpatialSupport) (a : Symbol n V W m) :
    (b.comp a).HasCompactSpatialSupport := by
  obtain ⟨K, hK, hKb⟩ := hb
  exact ⟨K, hK, fun x hx ξ => by simp [hKb x hx ξ]⟩

/-- Composing a symbol with compact spatial support on the left with another symbol keeps compact
spatial support. -/
theorem HasCompactSpatialSupport.comp_left {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) (b : Symbol n W U m') :
    (b.comp a).HasCompactSpatialSupport := by
  obtain ⟨K, hK, hKa⟩ := ha
  exact ⟨K, hK, fun x hx ξ => by simp [hKa x hx ξ]⟩

/-- The constant symbol `id` is a left identity for composition. -/
@[simp]
theorem const_id_comp (a : Symbol n V W m) :
    (const (ContinuousLinearMap.id ℂ W)).comp a = inclusion (zero_add m).ge a := by
  ext1
  funext p
  simp

/-- The constant symbol `id` is a right identity for composition. -/
@[simp]
theorem comp_const_id (b : Symbol n W U m') :
    b.comp (const (ContinuousLinearMap.id ℂ W)) = inclusion (add_zero m').ge b := by
  ext1
  funext p
  simp

/-- The Leibniz rule for a spatial derivative of a composition. -/
theorem spatialDeriv_comp (j : Fin n) (b : Symbol n W U m') (a : Symbol n V W m) :
    spatialDeriv j (b.comp a) = (spatialDeriv j b).comp a + b.comp (spatialDeriv j a) := by
  ext1
  funext ⟨x, ξ⟩
  simpa only [coefficient_spatialDeriv, coefficient_comp, coefficient_add, Pi.add_apply] using
    coordinateDeriv_singleton_clm_comp (f := fun y => b.coefficient (y, ξ))
      (g := fun y => a.coefficient (y, ξ))
      ((b.contDiff_coefficient.comp (contDiff_prodMk_left ξ)).of_le (by simp))
      ((a.contDiff_coefficient.comp (contDiff_prodMk_left ξ)).of_le (by simp)) j x

/-- The Leibniz rule for a frequency derivative of a composition. The orders `m' - 1 + m` and
`m' + (m - 1)` of the two terms are identified with the order `m' + m - 1` of the left side
through `Symbol.inclusion`. -/
theorem frequencyDeriv_comp (j : Fin n) (b : Symbol n W U m') (a : Symbol n V W m) :
    frequencyDeriv j (b.comp a) =
      inclusion (by linarith) ((frequencyDeriv j b).comp a) +
        inclusion (by linarith) (b.comp (frequencyDeriv j a)) := by
  ext1
  funext ⟨x, ξ⟩
  simpa only [coefficient_frequencyDeriv, coefficient_comp, coefficient_add, Pi.add_apply,
    coefficient_inclusion] using
    coordinateDeriv_singleton_clm_comp (f := fun η => b.coefficient (x, η))
      (g := fun η => a.coefficient (x, η))
      ((b.contDiff_coefficient.comp (contDiff_prodMk_right x)).of_le (by simp))
      ((a.contDiff_coefficient.comp (contDiff_prodMk_right x)).of_le (by simp)) j ξ

end Comp

section Smoothing

/-- A symbol is *smoothing*, or of order `-∞`, if its coefficient is a symbol of every real order:
the smoothing symbols are the intersection of all the classes `S^m_{1,0}`. -/
def IsSmoothing (a : Symbol n V W m) : Prop :=
  ∀ m' : ℝ, ∃ b : Symbol n V W m', b.coefficient = a.coefficient

/-- A symbol is smoothing exactly when its coefficient satisfies the symbol estimates of every real
order. -/
theorem isSmoothing_iff {a : Symbol n V W m} :
    a.IsSmoothing ↔ ∀ m' : ℝ, ∃ b : Symbol n V W m', b.coefficient = a.coefficient := Iff.rfl

/-- The estimates characterizing smoothing symbols: a symbol is smoothing exactly when, for every
real order `m'`, every compact set `K` of positions and all words `α` and `β`, the mixed derivative
`∂_x^α ∂_ξ^β a(x, ξ)` is bounded by `C ⟨ξ⟩^(m' - |β|)` for all `x ∈ K` and all frequencies `ξ`,
with a constant `C` depending on `m'`, `K`, `α` and `β`. -/
theorem isSmoothing_iff_forall_exists_bound {a : Symbol n V W m} :
    a.IsSmoothing ↔ ∀ m' : ℝ, ∀ K : Set (CoordinateSpace n), IsCompact K → ∀ α β : List (Fin n),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ,
        ‖mixedDeriv α β a.coefficient x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) := by
  refine ⟨fun h m' K hK α β => ?_, fun h m' => ⟨⟨a.coefficient, a.contDiff_coefficient, h m'⟩, rfl⟩⟩
  obtain ⟨b, hb⟩ := h m'
  exact hb ▸ b.exists_bound K hK α β

/-- A symbol is smoothing iff for every `N` its coefficient is that of a symbol of order `m - N`. -/
theorem isSmoothing_iff_forall_nat {a : Symbol n V W m} :
    a.IsSmoothing ↔ ∀ N : ℕ, ∃ b : Symbol n V W (m - N), b.coefficient = a.coefficient := by
  refine ⟨fun h N => h _, fun h m' => (h ⌈m - m'⌉₊).elim fun b hb => ?_⟩
  exact ⟨inclusion (by linarith [Nat.le_ceil (m - m')]) b, by rw [coefficient_inclusion, hb]⟩

@[simp]
theorem isSmoothing_zero : (0 : Symbol n V W m).IsSmoothing := fun _ => ⟨0, rfl⟩

theorem IsSmoothing.add {a b : Symbol n V W m} (ha : a.IsSmoothing) (hb : b.IsSmoothing) :
    (a + b).IsSmoothing := fun m' => by
  obtain ⟨a', ha'⟩ := ha m'
  obtain ⟨b', hb'⟩ := hb m'
  exact ⟨a' + b', by simp [ha', hb']⟩

theorem IsSmoothing.smul {a : Symbol n V W m} (ha : a.IsSmoothing) (c : ℂ) :
    (c • a).IsSmoothing := fun m' => by
  obtain ⟨a', ha'⟩ := ha m'
  exact ⟨c • a', by simp [ha']⟩

theorem IsSmoothing.neg {a : Symbol n V W m} (ha : a.IsSmoothing) : (-a).IsSmoothing := fun m' => by
  obtain ⟨a', ha'⟩ := ha m'
  exact ⟨-a', by simp [ha']⟩

theorem IsSmoothing.sub {a b : Symbol n V W m} (ha : a.IsSmoothing) (hb : b.IsSmoothing) :
    (a - b).IsSmoothing := by simpa only [sub_eq_add_neg] using ha.add hb.neg

theorem IsSmoothing.inclusion {a : Symbol n V W m} (ha : a.IsSmoothing) (h : m ≤ m') :
    (inclusion h a).IsSmoothing :=
  fun m'' => (ha m'').imp fun _ hb => by rw [hb, coefficient_inclusion]

/-- A symbol is smoothing exactly when its negative is. -/
@[simp]
theorem isSmoothing_neg_iff {a : Symbol n V W m} : (-a).IsSmoothing ↔ a.IsSmoothing :=
  ⟨fun ha => neg_neg a ▸ ha.neg, IsSmoothing.neg⟩

/-- Including a symbol into a higher order does not change whether it is smoothing. -/
@[simp]
theorem isSmoothing_inclusion_iff {a : Symbol n V W m} {h : m ≤ m'} :
    (inclusion h a).IsSmoothing ↔ a.IsSmoothing :=
  ⟨fun ha m'' => (ha m'').imp fun _ hb => by rw [hb, coefficient_inclusion], (·.inclusion h)⟩

theorem IsSmoothing.frequencyDeriv {a : Symbol n V W m} (ha : a.IsSmoothing) (j : Fin n) :
    (frequencyDeriv j a).IsSmoothing := fun m' => by
  obtain ⟨a', ha'⟩ := ha (m' + 1)
  exact ⟨Symbol.inclusion (by linarith) (Symbol.frequencyDeriv j a'),
    funext fun ⟨x, ξ⟩ => by simp [ha']⟩

theorem IsSmoothing.spatialDeriv {a : Symbol n V W m} (ha : a.IsSmoothing) (j : Fin n) :
    (spatialDeriv j a).IsSmoothing := fun m' => by
  obtain ⟨a', ha'⟩ := ha m'
  exact ⟨Symbol.spatialDeriv j a', funext fun ⟨x, ξ⟩ => by simp [ha']⟩

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]

/-- Smoothing symbols form a right ideal under composition: a smoothing symbol composed on the
right with any symbol is smoothing. -/
theorem IsSmoothing.comp_right {b : Symbol n W U m'} (hb : b.IsSmoothing) (a : Symbol n V W m) :
    (b.comp a).IsSmoothing := fun m'' => by
  obtain ⟨b', hb'⟩ := hb (m'' - m)
  exact ⟨Symbol.inclusion (by linarith) (b'.comp a), funext fun p => by simp [hb']⟩

/-- Smoothing symbols form a left ideal under composition: any symbol composed on the right with a
smoothing symbol is smoothing. -/
theorem IsSmoothing.comp_left {a : Symbol n V W m} (ha : a.IsSmoothing) (b : Symbol n W U m') :
    (b.comp a).IsSmoothing := fun m'' => by
  obtain ⟨a', ha'⟩ := ha (m'' - m')
  exact ⟨Symbol.inclusion (by linarith) (b.comp a'), funext fun p => by simp [ha']⟩

/-- **Uniform estimates for compact families vanishing at large frequencies.** Smooth `f y`, for `y`
in a compact `Y`, with jointly continuous jets, vanishing on each compact `K` of positions beyond a
radius `R_K` independent of `y`, satisfy the estimates of every order on `K`, uniformly in `y`. -/
theorem exists_bound_of_continuous_iteratedFDeriv_of_eq_zero {Y : Type*} [TopologicalSpace Y]
    [CompactSpace Y] {f : Y → CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W}
    (hf : ∀ y, ContDiff ℝ ∞ (f y)) (hjets : ∀ k : ℕ, Continuous
      (fun p : Y × (CoordinateSpace n × CoordinateSpace n) ↦ iteratedFDeriv ℝ k (f p.1) p.2))
    (hR : ∀ K : Set (CoordinateSpace n), IsCompact K →
      ∃ R, ∀ y, ∀ x ∈ K, ∀ ξ, R ≤ ‖ξ‖ → f y (x, ξ) = 0)
    (m : ℝ) {K : Set (CoordinateSpace n)} (hK : IsCompact K) (α β : List (Fin n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β (f y) x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
  -- With `R` for the `1`-neighbourhood of `K`, `f y` vanishes near `(x, ξ)` if `x ∈ K`, `‖ξ‖ > R`.
  obtain ⟨R, hR⟩ := hR _ (hK.cthickening (r := 1))
  have hw : Continuous fun p : Y × (CoordinateSpace n × CoordinateSpace n) =>
      (1 + ‖p.2.2‖ ^ 2) ^ ((m - β.length) / 2) :=
    (continuous_const.add (continuous_snd.snd.norm.pow 2)).rpow_const fun p =>
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖p.2.2‖ ^ 2).ne'
  obtain ⟨M, hM⟩ := (isCompact_univ.prod (hK.prod (isCompact_closedBall 0 R)))
    |>.exists_bound_of_continuousOn ((hjets (α.length + β.length)).norm.div
      hw fun p => (rpow_weight_pos p.2.2 _).ne').continuousOn
  refine ⟨max M 0, le_max_right _ _, fun y x hx ξ => ?_⟩
  rcases le_or_gt ‖ξ‖ R with hξ | hξ
  · have h := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      (hM (y, x, ξ) ⟨Set.mem_univ _, hx, mem_closedBall_zero_iff.2 hξ⟩))
    rw [Pi.div_apply, div_le_iff₀ (rpow_weight_pos ξ _)] at h
    exact (norm_mixedDeriv_le α β ((hf y).of_le (by simp)) x ξ).trans
      (h.trans (mul_le_mul_of_nonneg_right (le_max_left M 0) (rpow_weight_pos ξ _).le))
  · have hzero : f y =ᶠ[nhds (x, ξ)] 0 := by
      filter_upwards [prod_mem_nhds (mem_nhdsSet_iff_forall.1 (Metric.cthickening_mem_nhdsSet K
        one_pos) x hx) ((isOpen_lt continuous_const continuous_norm).mem_nhds hξ)] with q hq
      exact hR y q.1 hq.1 q.2 hq.2.le
    rw [hzero.mixedDeriv_eq, mixedDeriv_zero, norm_zero]
    exact mul_nonneg (le_max_right _ _) (rpow_weight_pos ξ _).le

/-- A smooth coefficient vanishing at every frequency of norm at least `R`, such as the difference
of two cut-off expansions, is a symbol of every order `m`. -/
def ofBoundedFrequencySupport (f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    (hf : ContDiff ℝ ∞ f) (R : ℝ) (hR : ∀ x ξ, R ≤ ‖ξ‖ → f (x, ξ) = 0) : Symbol n V W m where
  coefficient := f
  contDiff_coefficient := hf
  exists_bound _ hK α β := (exists_bound_of_continuous_iteratedFDeriv_of_eq_zero (Y := Unit)
    (fun _ => hf) (fun _ => (hf.continuous_iteratedFDeriv (by simp)).comp continuous_snd)
    (fun _ _ => ⟨R, fun _ x _ ξ hξ => hR x ξ hξ⟩) m hK α β).imp fun _ h => ⟨h.1, h.2 ()⟩

@[simp]
theorem coefficient_ofBoundedFrequencySupport
    (f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W) (hf : ContDiff ℝ ∞ f) (R : ℝ)
    (hR : ∀ x ξ, R ≤ ‖ξ‖ → f (x, ξ) = 0) :
    (ofBoundedFrequencySupport f hf R hR : Symbol n V W m).coefficient = f := (rfl)

/-- A symbol vanishing at all large frequencies is smoothing. -/
@[simp]
theorem isSmoothing_ofBoundedFrequencySupport
    (f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W) (hf : ContDiff ℝ ∞ f) (R : ℝ)
    (hR : ∀ x ξ, R ≤ ‖ξ‖ → f (x, ξ) = 0) :
    (ofBoundedFrequencySupport f hf R hR : Symbol n V W m).IsSmoothing :=
  fun _ => ⟨ofBoundedFrequencySupport f hf R hR, rfl⟩

/-- A symbol is smoothing if on every compact set `K` of positions it vanishes at all frequencies
of norm at least some radius `R_K`. The radius may grow with `K`, as it does for the difference
`χ(L(x) ξ) - χ(ξ)` of a frequency cutoff and its composition with a position-dependent linear
change of frequency `L(x)`. -/
theorem isSmoothing_of_forall_isCompact_coefficient_eq_zero {a : Symbol n V W m}
    (ha : ∀ K : Set (CoordinateSpace n), IsCompact K →
      ∃ R, ∀ x ∈ K, ∀ ξ, R ≤ ‖ξ‖ → a.coefficient (x, ξ) = 0) : a.IsSmoothing :=
  isSmoothing_iff_forall_exists_bound.2 fun m' _ hK α β =>
    (exists_bound_of_continuous_iteratedFDeriv_of_eq_zero (fun _ : Unit => a.contDiff_coefficient)
      (fun _ => (a.contDiff_coefficient.continuous_iteratedFDeriv (by simp)).comp continuous_snd)
      (fun K hK => (ha K hK).imp fun _ h _ => h) m' hK α β).imp fun _ h => ⟨h.1, h.2 ()⟩

/-- A symbol vanishing at every frequency of norm at least `R` is smoothing. -/
theorem isSmoothing_of_coefficient_eq_zero {a : Symbol n V W m} (R : ℝ)
    (ha : ∀ x ξ, R ≤ ‖ξ‖ → a.coefficient (x, ξ) = 0) : a.IsSmoothing :=
  isSmoothing_of_forall_isCompact_coefficient_eq_zero fun _ _ => ⟨R, fun x _ ξ hξ => ha x ξ hξ⟩

/-- A smooth coefficient that agrees with a symbol `b` of order `m` at all frequencies of norm at
least `R` is itself a symbol of order `m`: the difference vanishes at large frequencies. -/
theorem exists_coefficient_eq_of_forall_le_norm
    {f : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W} (hf : ContDiff ℝ ∞ f)
    (b : Symbol n V W m) (R : ℝ) (h : ∀ x ξ, R ≤ ‖ξ‖ → f (x, ξ) = b.coefficient (x, ξ)) :
    ∃ c : Symbol n V W m, c.coefficient = f :=
  ⟨b + ofBoundedFrequencySupport (f - b.coefficient) (hf.sub b.contDiff_coefficient) R
    fun x ξ hξ => sub_eq_zero.2 (h x ξ hξ), by simp⟩

/-- In positive dimension, a nonzero constant is a symbol of no negative order: along a ray of
frequencies the weight `⟨ξ⟩ ^ m` tends to `0`, while the coefficient stays the fixed `T`. -/
theorem not_exists_coefficient_eq_const [NeZero n] {T : V →L[ℂ] W} (hT : T ≠ 0) (hm : m < 0) :
    ¬∃ a : Symbol n V W m, ∀ p, a.coefficient p = T := fun ⟨a, ha⟩ => by
  obtain ⟨C, -, hC⟩ := a.exists_bound {0} isCompact_singleton [] []
  have htend : Filter.Tendsto (fun t : ℝ ↦ C * (1 + t ^ 2) ^ (m / 2)) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (y := -(m / 2)) (by linarith)).comp
      (Filter.tendsto_atTop_add_const_left _ 1 (Filter.tendsto_pow_atTop two_ne_zero)))
  obtain ⟨t, ht⟩ := (htend.eventually (gt_mem_nhds (norm_pos_iff.2 hT))).exists
  have h := hC 0 rfl (EuclideanSpace.single 0 t)
  simp only [mixedDeriv_nil_nil, ha, List.length_nil, CharP.cast_eq_zero, sub_zero,
    PiLp.norm_single, Real.norm_eq_abs, sq_abs] at h
  linarith

/-- In positive dimension, a nonzero constant symbol is not smoothing: it does not even have order
`-2`. On `ℝ⁰` every symbol is smoothing (`TauCeti.Symbol.isSmoothing_of_dim_eq_zero`). -/
theorem isSmoothing_const_iff (hn : n ≠ 0) {T : V →L[ℂ] W} :
    (const T : Symbol n V W 0).IsSmoothing ↔ T = 0 := by
  refine ⟨fun h => of_not_not fun hT => ?_, fun h => h ▸ fun _ => ⟨0, by funext p; simp⟩⟩
  have : NeZero n := ⟨hn⟩
  exact not_exists_coefficient_eq_const hT (by norm_num) ((h (-2)).imp fun b hb _ => by simp [hb])

/-- **Symbols on `ℝ⁰` are smoothing.** The only frequency is `0`, where `⟨ξ⟩ = 1`, so the estimates
of every order hold with the same constants. -/
theorem isSmoothing_of_dim_eq_zero (hn : n = 0) (a : Symbol n V W m) : a.IsSmoothing := by
  subst hn
  refine isSmoothing_iff_forall_exists_bound.2 fun m' K hK α β ↦ ?_
  obtain rfl : α = [] := List.eq_nil_iff_forall_not_mem.2 fun i ↦ i.elim0
  obtain rfl : β = [] := List.eq_nil_iff_forall_not_mem.2 fun i ↦ i.elim0
  obtain ⟨C, hC0, hC⟩ := a.exists_bound K hK [] []
  exact ⟨C, hC0, fun x hx ξ ↦ by simpa [Subsingleton.elim ξ 0] using hC x hx ξ⟩

end Smoothing

end Symbol

end TauCeti
