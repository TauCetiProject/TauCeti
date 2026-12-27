/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import TauCeti.Analysis.Calculus.CoordinateDeriv
import TauCeti.Analysis.Calculus.CoordinateDeriv.Locality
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
space, and construct the basic order inclusions and elementary symbol families:

* `TauCeti.Symbol.inclusion`: a symbol of order `m` is a symbol of every order `m' ≥ m`;
* `TauCeti.Symbol.ofSpatial`: a smooth coefficient `f(x)` independent of the frequency, the symbol
  of multiplication by `f`, has order `0`; in particular so do a constant
  (`TauCeti.Symbol.const`) and the multiplication `ψ(x) id` by a smooth real function `ψ`
  (`TauCeti.Symbol.cutoff`);
* `TauCeti.Symbol.ofFrequency`: a smooth coefficient `b(ξ)` independent of the position with
  `‖D^k b(ξ)‖ ≤ C_k ⟨ξ⟩^(m - k)` has order `m`, with estimates uniform in the position
  (`TauCeti.Symbol.isUniform_ofFrequency`).

The estimates are only required locally uniformly in `x`. The predicate `TauCeti.Symbol.IsUniform`
asks for constants independent of `x`, and `TauCeti.Symbol.HasCompactSpatialSupport` asks that the
symbol vanish for `x` outside a fixed compact set. The version of uniformity for a family of
symbols, `TauCeti.Symbol.HasCommonBounds`, asks for constants independent of `x` and of the member
of the family; both are stable under the vector space operations and under raising the order.
Symbols with compact spatial support are uniform
(`TauCeti.Symbol.HasCompactSpatialSupport.isUniform`), but not conversely: in positive dimension a
nonzero constant symbol is uniform without compact spatial support
(`TauCeti.Symbol.not_hasCompactSpatialSupport_const`). The symbol of multiplication by `f` is
uniform exactly when all derivatives of `f` are bounded (`TauCeti.Symbol.isUniform_ofSpatial_iff`),
so the local estimates alone do not give uniform ones: a coordinate function `x_j` is a symbol of
order `0` that is not uniform (`TauCeti.Symbol.not_isUniform_ofSpatial_smul`).
The position slices of a uniform symbol have temperate growth
(`TauCeti.Symbol.IsUniform.hasTemperateGrowth_coefficient_slice`). A positively homogeneous
quantity bounded on every family of uniform symbols with common constants is bounded by finitely
many of these constants (`TauCeti.Symbol.exists_finset_forall_le_of_forall_seq_isUniform`), and
likewise for a quantity depending on two uniform symbols
(`TauCeti.Symbol.exists_finset_forall_le_of_forall_seq_isUniform₂`).

Spatial and frequency derivatives are developed in
`TauCeti.Analysis.Pseudodifferential.Symbol.Deriv`, pointwise composition in
`TauCeti.Analysis.Pseudodifferential.Symbol.Comp`, and smoothing symbols in
`TauCeti.Analysis.Pseudodifferential.Symbol.Smoothing`.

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

/-- The symbols `a i` of order `m` satisfy their estimates with constants uniform in the position
and in `i`. This is the version of `TauCeti.Symbol.IsUniform` for families. -/
def HasCommonBounds {ι : Type*} (a : ι → Symbol n V W m) : Prop :=
  ∀ α β : List (Fin n), ∃ C : ℝ, ∀ i x ξ,
    ‖mixedDeriv α β (a i).coefficient x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)

/-- A symbol has compact spatial support if it vanishes, for every frequency, at every position
outside some compact set. -/
def HasCompactSpatialSupport (a : Symbol n V W m) : Prop :=
  ∃ K : Set (CoordinateSpace n), IsCompact K ∧ ∀ x ∉ K, ∀ ξ, a.coefficient (x, ξ) = 0

theorem isUniform_iff {a : Symbol n V W m} :
    a.IsUniform ↔ ∀ α β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ,
      ‖mixedDeriv α β a.coefficient x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := Iff.rfl

theorem hasCommonBounds_iff {ι : Type*} {a : ι → Symbol n V W m} :
    HasCommonBounds a ↔ ∀ α β : List (Fin n), ∃ C : ℝ, ∀ i x ξ,
      ‖mixedDeriv α β (a i).coefficient x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := Iff.rfl

/-- The constant family at a uniform symbol has common bounds. -/
theorem IsUniform.hasCommonBounds {ι : Type*} {a : Symbol n V W m} (ha : a.IsUniform) :
    HasCommonBounds fun _ : ι ↦ a := fun α β ↦
  (ha α β).imp fun _ hC _ ↦ hC.2

/-- Each member of a family with common bounds is uniform. -/
theorem HasCommonBounds.isUniform {ι : Type*} {a : ι → Symbol n V W m} (ha : HasCommonBounds a)
    (i : ι) : (a i).IsUniform := fun α β ↦ by
  obtain ⟨C, hC⟩ := ha α β
  refine ⟨max C 0, le_max_right _ _, fun x ξ ↦ (hC i x ξ).trans ?_⟩
  gcongr
  exact le_max_left _ _

/-- Reindexing a family with common bounds gives a family with common bounds. -/
theorem HasCommonBounds.reindex {ι κ : Type*} {a : ι → Symbol n V W m} (ha : HasCommonBounds a)
    (f : κ → ι) : HasCommonBounds fun k ↦ a (f k) := fun α β ↦
  (ha α β).imp fun _ hC k ↦ hC (f k)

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
  have hS0 : ∀ p, 0 ≤ S p :=
    fun p ↦ Finset.sum_nonneg fun r _ ↦ add_nonneg (hB0 _ _) (hB0 _ _)
  refine ⟨∑ p ∈ Finset.range (N + 1), S p, fun p hp x ξ ↦ ?_⟩
  have hle : S p ≤ ∑ p ∈ Finset.range (N + 1), S p :=
    Finset.single_le_sum (fun q _ ↦ hS0 q) (Finset.mem_range.2 (Nat.lt_succ_of_le hp))
  constructor
  · refine (norm_iteratedFDeriv_le_sum_coordinateDeriv
      (contDiff_infty.1 (a.contDiff_coefficient_slice ξ) p).contDiffAt).trans
      (le_trans (Finset.sum_le_sum fun r _ ↦ ?_) hle)
    have h := hB' (List.ofFn r) [] x ξ
    simp only [mixedDeriv_def, coordinateDeriv_nil] at h
    exact h.trans (le_add_of_nonneg_right (hB0 _ _))
  · refine (norm_iteratedFDeriv_le_sum_coordinateDeriv (contDiff_infty.1
      (a.contDiff_coefficient.comp (contDiff_const.prodMk contDiff_id)) p).contDiffAt).trans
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
    (contDiff_infty.1 (a.contDiff_coefficient_slice ξ) p).contDiffAt).trans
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

/-- Finitely many of the estimates of a uniform symbol hold with a common constant. -/
theorem IsUniform.exists_forall_mem_norm_mixedDeriv_le {a : Symbol n V W m}
    (ha : a.IsUniform) (s : Finset (List (Fin n) × List (Fin n))) :
    ∃ A, 0 ≤ A ∧ ∀ i ∈ s, ∀ x ξ, ‖mixedDeriv i.1 i.2 a.coefficient x ξ‖ ≤
      A * (1 + ‖ξ‖ ^ 2) ^ ((m - i.2.length) / 2) := by
  choose A hA0 hA using ha
  refine ⟨∑ i ∈ s, A i.1 i.2, Finset.sum_nonneg fun i _ ↦ hA0 _ _, fun i hi x ξ ↦
    (hA i.1 i.2 x ξ).trans ?_⟩
  gcongr
  exact Finset.single_le_sum (f := fun i ↦ A i.1 i.2) (fun i _ ↦ hA0 _ _) hi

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

/-- The sums of the members of two families with common bounds have common bounds. -/
theorem HasCommonBounds.add {ι : Type*} {a b : ι → Symbol n V W m} (ha : HasCommonBounds a)
    (hb : HasCommonBounds b) : HasCommonBounds fun i ↦ a i + b i := fun α β ↦ by
  obtain ⟨C, hC⟩ := ha α β
  obtain ⟨D, hD⟩ := hb α β
  exact ⟨C + D, fun i x ξ ↦ norm_mixedDeriv_add_le
    (a i).contDiff_coefficient (b i).contDiff_coefficient (hC i x ξ) (hD i x ξ)⟩

/-- The multiples of the members of a family with common bounds by a fixed scalar have common
bounds. -/
theorem HasCommonBounds.smul {ι : Type*} {a : ι → Symbol n V W m} (ha : HasCommonBounds a)
    (c : ℂ) : HasCommonBounds fun i ↦ c • a i := fun α β ↦ by
  obtain ⟨C, hC⟩ := ha α β
  exact ⟨‖c‖ * C, fun i x ξ ↦ norm_mixedDeriv_smul_le c (hC i x ξ)⟩

/-- The negatives of the members of a family with common bounds have common bounds. -/
theorem HasCommonBounds.neg {ι : Type*} {a : ι → Symbol n V W m} (ha : HasCommonBounds a) :
    HasCommonBounds fun i ↦ -a i := by
  simpa using ha.smul (-1)

/-- The differences of the members of two families with common bounds have common bounds. -/
theorem HasCommonBounds.sub {ι : Type*} {a b : ι → Symbol n V W m} (ha : HasCommonBounds a)
    (hb : HasCommonBounds b) : HasCommonBounds fun i ↦ a i - b i := by
  simpa only [sub_eq_add_neg] using ha.add hb.neg

theorem IsUniform.add {a b : Symbol n V W m} (ha : a.IsUniform) (hb : b.IsUniform) :
    (a + b).IsUniform :=
  (ha.hasCommonBounds (ι := Unit).add hb.hasCommonBounds).isUniform ()

theorem IsUniform.smul {a : Symbol n V W m} (ha : a.IsUniform) (c : ℂ) : (c • a).IsUniform :=
  (ha.hasCommonBounds (ι := Unit).smul c).isUniform ()

theorem IsUniform.neg {a : Symbol n V W m} (ha : a.IsUniform) : (-a).IsUniform :=
  (ha.hasCommonBounds (ι := Unit)).neg.isUniform ()

theorem IsUniform.sub {a b : Symbol n V W m} (ha : a.IsUniform) (hb : b.IsUniform) :
    (a - b).IsUniform := sub_eq_add_neg a b ▸ ha.add hb.neg

theorem isUniform_zero : (0 : Symbol n V W m).IsUniform :=
  fun _ _ => ⟨0, le_rfl, fun x ξ => by simp⟩

/-- The zero family has common bounds. -/
theorem hasCommonBounds_zero {ι : Type*} : HasCommonBounds fun _ : ι ↦ (0 : Symbol n V W m) :=
  isUniform_zero.hasCommonBounds

/-- The sums of finitely many families with common bounds have common bounds. -/
theorem HasCommonBounds.sum {ι κ : Type*} {s : Finset κ} {a : κ → ι → Symbol n V W m}
    (ha : ∀ k ∈ s, HasCommonBounds (a k)) : HasCommonBounds fun i ↦ ∑ k ∈ s, a k i := by
  have h := Finset.sum_induction a HasCommonBounds (fun _ _ ↦ HasCommonBounds.add)
    hasCommonBounds_zero ha
  rwa [Finset.sum_fn] at h

theorem IsUniform.sum {ι : Type*} {s : Finset ι} {a : ι → Symbol n V W m}
    (ha : ∀ i ∈ s, (a i).IsUniform) : (∑ i ∈ s, a i).IsUniform :=
  Finset.sum_induction _ IsUniform (fun _ _ => IsUniform.add) isUniform_zero ha

/-- If the first `k + 1` constants of the uniform symbol `a k`, in an enumeration `f` of the pairs
of words, are at most `A k`, then the estimates of the rescaled symbols `(A k)⁻¹ • a k` have common
constants: each constant is at most `1` for all but finitely many `k`. -/
private theorem hasCommonBounds_inv_smul {f : ℕ → List (Fin n) × List (Fin n)}
    (hf : Function.Surjective f) {a : ℕ → Symbol n V W m} (ha : ∀ k, (a k).IsUniform) {A : ℕ → ℝ}
    (hA : ∀ k, 0 < A k)
    (hb : ∀ k, ∀ i ≤ k, ∀ x ξ, ‖mixedDeriv (f i).1 (f i).2 (a k).coefficient x ξ‖ ≤
      A k * (1 + ‖ξ‖ ^ 2) ^ ((m - (f i).2.length) / 2)) :
    HasCommonBounds fun k ↦ (((A k)⁻¹ : ℝ) : ℂ) • a k := by
  intro α β
  obtain ⟨i, hi⟩ := hf (α, β)
  choose D hD0 hD using fun k ↦ isUniform_iff.1 ((ha k).smul (((A k)⁻¹ : ℝ) : ℂ)) α β
  refine ⟨1 + ∑ k ∈ Finset.range i, D k, fun k x ξ ↦ ?_⟩
  have hsum : 0 ≤ ∑ k ∈ Finset.range i, D k := Finset.sum_nonneg fun k _ ↦ hD0 k
  rcases lt_or_ge k i with hk | hk
  · refine (hD k x ξ).trans ?_
    gcongr
    exact (Finset.single_le_sum (fun k _ ↦ hD0 k) (Finset.mem_range.2 hk)).trans
      (le_add_of_nonneg_left zero_le_one)
  · have h := hb k i hk x ξ
    rw [hi] at h
    refine (norm_mixedDeriv_smul_le _ h).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hA k).le),
      inv_mul_cancel₀ (hA k).ne']
    gcongr
    exact le_add_of_nonneg_right hsum

/-- A bound `A` for finitely many constants of `a`, among them the bound of `a` itself, is
nonnegative, and `A + ε` is also a bound for these constants. -/
private theorem nonneg_and_forall_mem_norm_mixedDeriv_le_add {a : Symbol n V W m}
    {s : Finset (List (Fin n) × List (Fin n))} {A : ℝ} (h0 : ([], []) ∈ s)
    (hA : ∀ i ∈ s, ∀ x ξ, ‖mixedDeriv i.1 i.2 a.coefficient x ξ‖ ≤
      A * (1 + ‖ξ‖ ^ 2) ^ ((m - i.2.length) / 2)) :
    0 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ∀ i ∈ s, ∀ x ξ, ‖mixedDeriv i.1 i.2 a.coefficient x ξ‖ ≤
      (A + ε) * (1 + ‖ξ‖ ^ 2) ^ ((m - i.2.length) / 2) := by
  refine ⟨by simpa using (norm_nonneg _).trans (hA ([], []) h0 0 0), fun ε hε i hi x ξ ↦
    (hA i hi x ξ).trans ?_⟩
  gcongr
  exact le_add_of_nonneg_right hε.le

/-- **From bounded families to finitely many seminorms.** Let `F a x` be positively homogeneous in
the uniform symbol `a`, let `w ≥ 0`, and suppose that for every sequence `aₖ` of symbols whose
estimates have common constants, `F (aₖ) x ≤ C w x` with one constant `C`. Then `F` is estimated by
finitely many of the constants of `a`: otherwise there are symbols `aₖ` with the first `k` constants
at most `1` and `F (aₖ) x > k w x` somewhere, and they violate the hypothesis. -/
theorem exists_finset_forall_le_of_forall_seq_isUniform {X : Type*}
    (F : ∀ a : Symbol n V W m, a.IsUniform → X → ℝ) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hsmul : ∀ (c : ℝ), 0 < c → ∀ a (ha : a.IsUniform) x, F ((c : ℂ) • a) (ha.smul c) x =
      c * F a ha x)
    (hseq : ∀ (a : ℕ → Symbol n V W m) (ha : ∀ k, (a k).IsUniform),
      HasCommonBounds a → ∃ C, ∀ k x, F (a k) (ha k) x ≤ C * w x) :
    ∃ (s : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n V W m) (ha : a.IsUniform) (A : ℝ),
        (∀ i ∈ s, ∀ x ξ, ‖mixedDeriv i.1 i.2 a.coefficient x ξ‖ ≤
          A * (1 + ‖ξ‖ ^ 2) ^ ((m - i.2.length) / 2)) → ∀ x, F a ha x ≤ C * A * w x := by
  classical
  -- It is enough to treat `A > 0`: the bounds extend to `A = 0` by continuity.
  suffices H : ∃ (s : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n V W m) (ha : a.IsUniform) (A : ℝ), 0 < A →
        (∀ i ∈ s, ∀ x ξ, ‖mixedDeriv i.1 i.2 a.coefficient x ξ‖ ≤
          A * (1 + ‖ξ‖ ^ 2) ^ ((m - i.2.length) / 2)) → ∀ x, F a ha x ≤ C * A * w x by
    obtain ⟨s, C, hC0, hC⟩ := H
    refine ⟨insert ([], []) s, C, hC0, fun a ha A hA x ↦ ?_⟩
    obtain ⟨hA0, hA'⟩ := nonneg_and_forall_mem_norm_mixedDeriv_le_add (s.mem_insert_self _) hA
    refine ge_of_tendsto (((by fun_prop : Continuous fun ε ↦ C * (A + ε) * w x).tendsto' 0
      (C * A * w x) (by simp)).mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (U := Set.Ioi 0) self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
    exact hC a ha (A + ε) (by positivity) (fun i hi ↦ hA' ε hε i (Finset.mem_insert_of_mem hi)) x
  by_contra! H
  obtain ⟨f, hf⟩ := exists_surjective_nat (List (Fin n) × List (Fin n))
  choose a ha A hA hb x hx using fun k : ℕ ↦
    H ((Finset.range (k + 1)).image f) k (Nat.cast_nonneg k)
  obtain ⟨C, hC⟩ := hseq _ (fun k ↦ (ha k).smul _)
    (hasCommonBounds_inv_smul hf ha hA fun k i hi ↦
      hb k (f i) (Finset.mem_image_of_mem f (Finset.mem_range.2 (Nat.lt_succ_of_le hi))))
  obtain ⟨k, hk⟩ := exists_nat_ge C
  have h := (hC k (x k)).trans (mul_le_mul_of_nonneg_right hk (hw _))
  rw [hsmul _ (inv_pos.2 (hA k)) _ (ha k), inv_mul_le_iff₀ (hA k)] at h
  exact (hx k).not_ge (h.trans_eq (by ring))

/-- **From bounded families to finitely many seminorms, for two symbols.** Let `F a b x` be
positively homogeneous in each of the uniform symbols `a` and `b`, let `w ≥ 0`, and suppose that for
all sequences `aₖ` and `bₖ` of symbols whose estimates have common constants,
`F (aₖ) (bₖ) x ≤ C w x` with one constant `C`. Then there are finitely many of the constants of `a`
and `b` such that `F a b x ≤ C A B w x` whenever these constants are at most `A` for `a` and at most
`B` for `b`. -/
theorem exists_finset_forall_le_of_forall_seq_isUniform₂ {V' W' : Type*} [NormedAddCommGroup V']
    [NormedSpace ℂ V'] [NormedAddCommGroup W'] [NormedSpace ℂ W'] {X : Type*}
    (F : ∀ (a : Symbol n V W m) (b : Symbol n V' W' m'), a.IsUniform → b.IsUniform → X → ℝ)
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hsmul_left : ∀ (c : ℝ), 0 < c → ∀ a b (ha : a.IsUniform) (hb : b.IsUniform) x,
      F ((c : ℂ) • a) b (ha.smul c) hb x = c * F a b ha hb x)
    (hsmul_right : ∀ (c : ℝ), 0 < c → ∀ a b (ha : a.IsUniform) (hb : b.IsUniform) x,
      F a ((c : ℂ) • b) ha (hb.smul c) x = c * F a b ha hb x)
    (hseq : ∀ (a : ℕ → Symbol n V W m) (b : ℕ → Symbol n V' W' m') (ha : ∀ k, (a k).IsUniform)
      (hb : ∀ k, (b k).IsUniform),
      HasCommonBounds a → HasCommonBounds b →
      ∃ C, ∀ k x, F (a k) (b k) (ha k) (hb k) x ≤ C * w x) :
    ∃ (s : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n V W m) (b : Symbol n V' W' m') (ha : a.IsUniform) (hb : b.IsUniform)
        (A B : ℝ),
        (∀ i ∈ s, ∀ x ξ, ‖mixedDeriv i.1 i.2 a.coefficient x ξ‖ ≤
          A * (1 + ‖ξ‖ ^ 2) ^ ((m - i.2.length) / 2)) →
        (∀ i ∈ s, ∀ x ξ, ‖mixedDeriv i.1 i.2 b.coefficient x ξ‖ ≤
          B * (1 + ‖ξ‖ ^ 2) ^ ((m' - i.2.length) / 2)) →
        ∀ x, F a b ha hb x ≤ C * A * B * w x := by
  classical
  -- It is enough to treat `A, B > 0`: the bounds extend to `A = 0` and `B = 0` by continuity.
  suffices H : ∃ (s : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ (a : Symbol n V W m) (b : Symbol n V' W' m') (ha : a.IsUniform) (hb : b.IsUniform)
        (A B : ℝ), 0 < A → 0 < B →
        (∀ i ∈ s, ∀ x ξ, ‖mixedDeriv i.1 i.2 a.coefficient x ξ‖ ≤
          A * (1 + ‖ξ‖ ^ 2) ^ ((m - i.2.length) / 2)) →
        (∀ i ∈ s, ∀ x ξ, ‖mixedDeriv i.1 i.2 b.coefficient x ξ‖ ≤
          B * (1 + ‖ξ‖ ^ 2) ^ ((m' - i.2.length) / 2)) →
        ∀ x, F a b ha hb x ≤ C * A * B * w x by
    obtain ⟨s, C, hC0, hC⟩ := H
    refine ⟨insert ([], []) s, C, hC0, fun a b ha hb A B hA hB x ↦ ?_⟩
    obtain ⟨hA0, hA'⟩ := nonneg_and_forall_mem_norm_mixedDeriv_le_add (s.mem_insert_self _) hA
    obtain ⟨hB0, hB'⟩ := nonneg_and_forall_mem_norm_mixedDeriv_le_add (s.mem_insert_self _) hB
    refine ge_of_tendsto (((by fun_prop : Continuous fun ε ↦ C * (A + ε) * (B + ε) * w x).tendsto'
      0 (C * A * B * w x) (by simp)).mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (U := Set.Ioi 0) self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_)
    exact hC a b ha hb (A + ε) (B + ε) (by positivity) (by positivity)
      (fun i hi ↦ hA' ε hε i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hB' ε hε i (Finset.mem_insert_of_mem hi)) x
  by_contra! H
  obtain ⟨f, hf⟩ := exists_surjective_nat (List (Fin n) × List (Fin n))
  choose a b ha hb A B hA hB ha' hb' x hx using fun k : ℕ ↦
    H ((Finset.range (k + 1)).image f) k (Nat.cast_nonneg k)
  have hmem {k i : ℕ} (hi : i ≤ k) : f i ∈ (Finset.range (k + 1)).image f :=
    Finset.mem_image_of_mem f (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  obtain ⟨C, hC⟩ := hseq _ _ (fun k ↦ (ha k).smul _) (fun k ↦ (hb k).smul _)
    (hasCommonBounds_inv_smul hf ha hA fun k i hi ↦ ha' k (f i) (hmem hi))
    (hasCommonBounds_inv_smul hf hb hB fun k i hi ↦ hb' k (f i) (hmem hi))
  obtain ⟨k, hk⟩ := exists_nat_ge C
  have h := (hC k (x k)).trans (mul_le_mul_of_nonneg_right hk (hw _))
  rw [hsmul_left _ (inv_pos.2 (hA k)) _ _ (ha k), hsmul_right _ (inv_pos.2 (hB k)) _ _ _ (hb k),
    inv_mul_le_iff₀ (hA k), inv_mul_le_iff₀ (hB k)] at h
  exact (hx k).not_ge (h.trans_eq (by ring))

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

/-- Raising the order of the members of a family with common bounds gives a family with common
bounds. -/
theorem HasCommonBounds.inclusion {ι : Type*} {a : ι → Symbol n V W m} (ha : HasCommonBounds a)
    (h : m ≤ m') : HasCommonBounds fun i ↦ inclusion h (a i) := fun α β ↦ by
  obtain ⟨C, hC⟩ := ha α β
  refine ⟨max C 0, fun i x ξ ↦ (hC i x ξ).trans ?_⟩
  exact mul_le_mul (le_max_left _ _) (rpow_weight_le_rpow_weight ξ (by linarith))
    (rpow_weight_pos ξ _).le (le_max_right _ _)

theorem IsUniform.inclusion {a : Symbol n V W m} (ha : a.IsUniform) (h : m ≤ m') :
    (inclusion h a).IsUniform :=
  (ha.hasCommonBounds (ι := Unit).inclusion h).isUniform ()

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

/-- A frequency-only symbol satisfies its estimates uniformly in the position. -/
theorem isUniform_ofFrequency : (ofFrequency b hb hbound).IsUniform :=
  isUniform_iff.2 fun α β =>
    exists_bound_mixedDeriv_comp_snd (hb.of_le (mod_cast le_top)) (hbound β.length) α

end Frequency

end Symbol

end TauCeti
