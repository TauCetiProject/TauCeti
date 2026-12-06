/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.Deriv

/-!
# Smoothing parameter-dependent symbols

A strongly parameter-dependent symbol `a((x, ξ), z)` (`TauCeti.ParameterSymbol`) is *smoothing*,
or of order `-∞`, when its coefficient belongs to `TauCeti.ParameterSymbol n Λ V W m'` for every
real order `m'`. Equivalently, every dilated derivative decays faster than any power of the
parameter weight `1 + ‖ξ‖ + ‖z‖ ^ (1 / 2)`, locally uniformly in the position.

## Main results

* `TauCeti.ParameterSymbol.IsSmoothing`: the smoothing predicate, characterized by the estimates
  of all real orders (`TauCeti.ParameterSymbol.isSmoothing_iff_forall_exists_bound`) or all
  integer shifts `m - N` (`TauCeti.ParameterSymbol.isSmoothing_iff_forall_nat`);
* Closure of smoothing symbols under the complex vector space operations, order inclusions
  (`TauCeti.ParameterSymbol.isSmoothing_inclusion_iff`), spatial and frequency derivatives
  (`TauCeti.ParameterSymbol.IsSmoothing.spatialDeriv`,
  `TauCeti.ParameterSymbol.IsSmoothing.frequencyDeriv`), and two-sided composition
  (`TauCeti.ParameterSymbol.IsSmoothing.comp_left`,
  `TauCeti.ParameterSymbol.IsSmoothing.comp_right`).

## References

* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, Chapter II, §9.
* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
-/

public section

noncomputable section

namespace TauCeti

namespace ParameterSymbol

variable {n : ℕ} {Λ : TopologicalSpace.Opens ℂ} {V W U : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U]
  [NormedSpace ℂ U] {m m' : ℝ}

/-- A parameter-dependent symbol is *smoothing*, or of order `-∞`, if its coefficient is a
parameter-dependent symbol of every real order: the estimates
`‖∂ₓ^α ∂_ξ^β ∂_z^γ a((x, ξ), z)‖ ≤ C (1 + ‖ξ‖ + ‖z‖ ^ (1 / 2)) ^ (-N)` hold for every `N`, so the
symbol decays rapidly in the frequency and the spectral parameter jointly. -/
def IsSmoothing (a : ParameterSymbol n Λ V W m) : Prop :=
  ∀ m' : ℝ, ∃ b : ParameterSymbol n Λ V W m', b.coefficient = a.coefficient

theorem isSmoothing_iff {a : ParameterSymbol n Λ V W m} :
    a.IsSmoothing ↔ ∀ m' : ℝ, ∃ b : ParameterSymbol n Λ V W m', b.coefficient = a.coefficient :=
  Iff.rfl

/-- The estimates characterizing parameter-dependent smoothing symbols: a symbol is smoothing
exactly when, for every real order `m'`, every compact set `K` of positions and every derivative
order `k`, the dilated derivatives of order `k` are bounded by `C (1 + ‖ξ‖ + ‖z‖ ^ (1 / 2)) ^ m'`
for all `x ∈ K`, all frequencies `ξ` and all `z ∈ Λ`. -/
theorem isSmoothing_iff_forall_exists_bound {a : ParameterSymbol n Λ V W m} :
    a.IsSmoothing ↔ ∀ m' : ℝ, ∀ K : Set (CoordinateSpace n), IsCompact K → ∀ k : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ, ∀ z ∈ Λ,
        ‖parameterIteratedFDeriv k a.coefficient ((x, ξ), z)‖ ≤ C * parameterWeight ξ z ^ m' := by
  refine ⟨fun h m' K hK k => ?_, fun h m' =>
    ⟨⟨a.coefficient, a.contDiffOn_coefficient, a.coefficient_of_notMem, h m'⟩, rfl⟩⟩
  obtain ⟨b, hb⟩ := h m'
  exact hb ▸ b.exists_bound K hK k

/-- A parameter-dependent symbol is smoothing iff for every `N` its coefficient is that of a
parameter-dependent symbol of order `m - N`. -/
theorem isSmoothing_iff_forall_nat {a : ParameterSymbol n Λ V W m} :
    a.IsSmoothing ↔
      ∀ N : ℕ, ∃ b : ParameterSymbol n Λ V W (m - N), b.coefficient = a.coefficient := by
  refine ⟨fun h N => h _, fun h m' => (h ⌈m - m'⌉₊).elim fun b hb => ?_⟩
  exact ⟨inclusion (by linarith [Nat.le_ceil (m - m')]) b, by rw [coefficient_inclusion, hb]⟩

@[simp]
theorem isSmoothing_zero : (0 : ParameterSymbol n Λ V W m).IsSmoothing :=
  fun _ => ⟨0, rfl⟩

theorem IsSmoothing.add {a b : ParameterSymbol n Λ V W m} (ha : a.IsSmoothing)
    (hb : b.IsSmoothing) : (a + b).IsSmoothing := fun m' => by
  obtain ⟨a', ha'⟩ := ha m'
  obtain ⟨b', hb'⟩ := hb m'
  exact ⟨a' + b', by simp [ha', hb']⟩

theorem IsSmoothing.smul {a : ParameterSymbol n Λ V W m} (ha : a.IsSmoothing) (c : ℂ) :
    (c • a).IsSmoothing := fun m' => by
  obtain ⟨a', ha'⟩ := ha m'
  exact ⟨c • a', by simp [ha']⟩

theorem IsSmoothing.neg {a : ParameterSymbol n Λ V W m} (ha : a.IsSmoothing) :
    (-a).IsSmoothing := fun m' => by
  obtain ⟨a', ha'⟩ := ha m'
  exact ⟨-a', by simp [ha']⟩

@[simp]
theorem isSmoothing_neg_iff {a : ParameterSymbol n Λ V W m} : (-a).IsSmoothing ↔ a.IsSmoothing :=
  ⟨fun ha => neg_neg a ▸ ha.neg, IsSmoothing.neg⟩

theorem IsSmoothing.sub {a b : ParameterSymbol n Λ V W m} (ha : a.IsSmoothing)
    (hb : b.IsSmoothing) : (a - b).IsSmoothing := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem IsSmoothing.inclusion {a : ParameterSymbol n Λ V W m} (ha : a.IsSmoothing) (h : m ≤ m') :
    (inclusion h a).IsSmoothing :=
  fun m'' => (ha m'').imp fun _ hb => by rw [hb, coefficient_inclusion]

/-- Including a parameter-dependent symbol into a higher order does not change whether it is
smoothing. -/
@[simp]
theorem isSmoothing_inclusion_iff {a : ParameterSymbol n Λ V W m} {h : m ≤ m'} :
    (inclusion h a).IsSmoothing ↔ a.IsSmoothing :=
  ⟨fun ha m'' => (ha m'').imp fun _ hb => by rw [hb, coefficient_inclusion], (·.inclusion h)⟩

theorem IsSmoothing.spatialDeriv {a : ParameterSymbol n Λ V W m} (ha : a.IsSmoothing)
    (v : CoordinateSpace n) : (a.spatialDeriv v).IsSmoothing := fun m' => by
  obtain ⟨a', ha'⟩ := ha m'
  refine ⟨a'.spatialDeriv v, funext fun ⟨⟨x, ξ⟩, z⟩ => ?_⟩
  by_cases hz : z ∈ Λ
  · simp [coefficient_spatialDeriv_eq_fderiv _ _ _ _ hz, ha']
  · rw [coefficient_of_notMem _ _ hz, coefficient_of_notMem _ _ hz]

theorem IsSmoothing.frequencyDeriv {a : ParameterSymbol n Λ V W m} (ha : a.IsSmoothing)
    (w : CoordinateSpace n) : (a.frequencyDeriv w).IsSmoothing := fun m' => by
  obtain ⟨a', ha'⟩ := ha (m' + 1)
  refine ⟨ParameterSymbol.inclusion (by linarith) (a'.frequencyDeriv w),
    funext fun ⟨⟨x, ξ⟩, z⟩ => ?_⟩
  rw [coefficient_inclusion]
  by_cases hz : z ∈ Λ
  · simp [coefficient_frequencyDeriv_eq_fderiv _ _ _ _ hz, ha']
  · rw [coefficient_of_notMem _ _ hz, coefficient_of_notMem _ _ hz]

/-- Smoothing symbols form a right ideal under composition. -/
theorem IsSmoothing.comp_right {b : ParameterSymbol n Λ W U m'} (hb : b.IsSmoothing)
    (a : ParameterSymbol n Λ V W m) : (b.comp a).IsSmoothing := fun m'' => by
  obtain ⟨b', hb'⟩ := hb (m'' - m)
  exact ⟨ParameterSymbol.inclusion (by linarith) (b'.comp a), funext fun p => by simp [hb']⟩

/-- Smoothing symbols form a left ideal under composition. -/
theorem IsSmoothing.comp_left {a : ParameterSymbol n Λ V W m} (ha : a.IsSmoothing)
    (b : ParameterSymbol n Λ W U m') : (b.comp a).IsSmoothing := fun m'' => by
  obtain ⟨a', ha'⟩ := ha (m'' - m')
  exact ⟨ParameterSymbol.inclusion (by linarith) (b.comp a'), funext fun p => by simp [ha']⟩

end ParameterSymbol

end TauCeti
