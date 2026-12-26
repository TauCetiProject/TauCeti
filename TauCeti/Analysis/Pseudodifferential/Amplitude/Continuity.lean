/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Amplitude.Expansion
import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# Continuity of the reduction of an amplitude to its left symbol

An amplitude `a(x, y, ξ)` of order `m` with proper input support has a left symbol
`c = a.leftSymbol ha`, the symbol of order `m` with the same quantization, and for every `N` a
remainder `R_N(a) = c - ∑_{k < N} leftTerm a k` of its asymptotic expansion
(`TauCeti.Amplitude.leftRemainder`), a symbol of order `m - N`. This file proves that they depend
continuously on `a`, for the topology of `TauCeti.Amplitude n V W m` and those of the symbol
classes:

* `TauCeti.Amplitude.diagonalCLM`, `TauCeti.Amplitude.leftTermCLM`: the restriction to the diagonal
  and the terms `a ↦ leftTerm a k` of the expansion are continuous linear maps on all amplitudes;
* `Filter.Tendsto.amplitude_leftSymbol`, `Continuous.amplitude_leftSymbol`: the left symbols of a
  convergent, respectively continuous, family of amplitudes with locally uniform proper input
  support converge, respectively form a continuous family, in the symbols of order `m`;
* `Filter.Tendsto.amplitude_leftRemainder`, `Continuous.amplitude_leftRemainder`: the same for the
  remainders `R_N`, in the symbols of order `m - N`.

The support condition asks that, for output positions in a compact set `K`, the amplitudes of the
family vanish at input positions outside one compact set `L`. It holds for instance when all of them
vanish at distance more than a fixed `R` from the diagonal. It is needed because the seminorms only
see the amplitudes at input positions in a compact set, while the left symbol integrates over all
of them. Continuity of the remainders in the class of order `m - N` does not follow from that of the
left symbol and of the terms, which only gives it in the class of order `m`. It rests on the
seminorm estimates `TauCeti.Amplitude.exists_seminorm_leftSymbol_le` and
`TauCeti.Amplitude.exists_seminorm_leftRemainder_le`.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (1.21)–(1.28).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Theorem 18.1.7.
-/

public section

noncomputable section

open Filter
open TopologicalSpace (Compacts)
open scoped ContDiff Topology

namespace TauCeti

namespace Amplitude

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m : ℝ}

/-! ### The terms of the expansion -/

/-- **Seminorm estimate for the restriction to the diagonal.** For a compact set `K` of positions
and words `α`, `β`, there is a continuous seminorm `q` on the amplitudes of order `m` with
`p_{K,α,β}(a.diagonal) ≤ q(a)` for every amplitude `a`. -/
theorem exists_seminorm_diagonal_le (K : Compacts (CoordinateSpace n)) (α β : List (Fin n)) :
    ∃ q : Seminorm ℂ (Amplitude n V W m), Continuous q ∧
      ∀ a : Amplitude n V W m, Symbol.seminorm K α β a.diagonal ≤ q a := by
  obtain ⟨q, hq, hqa⟩ := exists_continuous_seminorm_mixedDeriv_le_of_leibniz (V := V) (W := W)
    (fun _ ↦ True) (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
    (fun a _ ↦ a.diagonal.coefficient) (fun a _ ↦ a.diagonal.contDiff_coefficient)
    (fun a _ j x ξ ↦ by
      rw [← Symbol.coefficient_spatialDeriv, spatialDeriv_diagonal, Symbol.coefficient_add,
        Pi.add_apply])
    (fun a _ j x ξ ↦ by rw [← Symbol.coefficient_frequencyDeriv, frequencyDeriv_diagonal])
    0 (K := K)
    (fun m ↦ ⟨Amplitude.seminorm (K ×ˢ K) [] [] [], continuous_seminorm _ _ _ _,
      fun a _ x hx ξ ↦ by
        simpa using norm_coefficient_le_seminorm (K ×ˢ K) a (x := x) (y := x) ⟨hx, hx⟩ ξ⟩)
    α β (m := m)
  exact ⟨q, hq, fun a ↦ Symbol.seminorm_le_bound K α β _ (apply_nonneg _ _) fun x hx ξ ↦ by
    simpa using hqa a trivial x hx ξ⟩

/-- The restriction `a ↦ a(x, x, ξ)` of amplitudes to the diagonal, as a continuous linear map into
the symbols of the same order. -/
def diagonalCLM : Amplitude n V W m →L[ℂ] Symbol n V W m where
  toFun := diagonal
  map_add' := diagonal_add
  map_smul' := diagonal_smul
  cont := by
    set f : Amplitude n V W m →ₗ[ℂ] Symbol n V W m :=
      { toFun := diagonal, map_add' := diagonal_add, map_smul' := diagonal_smul }
    refine Symbol.withSeminorms.continuous_iff_continuous_comp f |>.2 fun ⟨K, α, β⟩ ↦ ?_
    obtain ⟨q, hq, hqa⟩ := exists_seminorm_diagonal_le (V := V) (W := W) (m := m) K α β
    exact Seminorm.continuous_of_le hq fun a ↦ by simpa [f] using hqa a

@[simp]
theorem diagonalCLM_apply (a : Amplitude n V W m) : diagonalCLM a = a.diagonal := (rfl)

/-- The terms of the asymptotic expansion of the left symbol are continuous in the amplitude. -/
theorem continuous_leftTerm (k : ℕ) :
    Continuous fun a : Amplitude n V W m ↦ a.leftTerm k := by
  induction k generalizing m with
  | zero =>
    simp only [leftTerm_zero]
    exact (Symbol.continuous_inclusion _).comp diagonalCLM.continuous
  | succ k ih =>
    simp only [leftTerm_succ]
    have h (j : Fin n) : Continuous fun a : Amplitude n V W m ↦
        (spatialDerivSnd j (frequencyDeriv j a)).leftTerm k := by
      simpa [Function.comp_def] using
        ih.comp ((spatialDerivSndCLM j).comp (frequencyDerivCLM j)).continuous
    exact (Symbol.continuous_inclusion _).comp
      ((continuous_finsetSum _ fun j _ ↦ h j).fun_const_smul _)

/-- The term `a ↦ leftTerm a k` of the asymptotic expansion of the left symbol, as a continuous
linear map from the amplitudes of order `m` to the symbols of order `m - k`. -/
def leftTermCLM (k : ℕ) : Amplitude n V W m →L[ℂ] Symbol n V W (m - k) where
  toFun a := a.leftTerm k
  map_add' a b := leftTerm_add a b k
  map_smul' c a := leftTerm_smul c a k
  cont := continuous_leftTerm k

@[simp]
theorem leftTermCLM_apply (k : ℕ) (a : Amplitude n V W m) : leftTermCLM k a = a.leftTerm k :=
  (rfl)

/-! ### The left symbol and the remainders -/

section Tendsto

variable {ι : Type*} {l : Filter ι} {a : ι → Amplitude n V W m} {b : Amplitude n V W m}

/-- Let `G` send amplitudes with proper input support to symbols, compatibly with differences, and
let every seminorm of `G a` be at most a continuous seminorm of `a`, for the amplitudes `a`
vanishing for output positions near a compact set `K` and input positions outside a compact set
`L`. Then `G` preserves limits along families with locally uniform proper input support. -/
private theorem tendsto_of_seminorm_le {m' : ℝ}
    (G : ∀ a : Amplitude n V W m, a.HasProperInputSupport → Symbol n V W m')
    (hsub : ∀ {a b : Amplitude n V W m} (ha : a.HasProperInputSupport)
      (hb : b.HasProperInputSupport), G (a - b) (ha.sub hb) = G a ha - G b hb)
    (hG : ∀ (K L : Compacts (CoordinateSpace n)) (α β : List (Fin n)),
      ∃ q : Seminorm ℂ (Amplitude n V W m), Continuous q ∧
        ∀ (a : Amplitude n V W m) (ha : a.HasProperInputSupport),
          (∀ᶠ x in 𝓝ˢ (K : Set (CoordinateSpace n)), ∀ y ∉ L, ∀ ξ,
            a.coefficient (x, y, ξ) = 0) → Symbol.seminorm K α β (G a ha) ≤ q a)
    (h : Tendsto a l (𝓝 b)) (ha : ∀ i, (a i).HasProperInputSupport)
    (hb : b.HasProperInputSupport)
    (hsupp : ∀ K : Set (CoordinateSpace n), IsCompact K → ∃ L : Set (CoordinateSpace n),
      IsCompact L ∧ ∀ᶠ i in l, ∀ x ∈ K, ∀ y ∉ L, ∀ ξ, (a i).coefficient (x, y, ξ) = 0) :
    Tendsto (fun i ↦ G (a i) (ha i)) l (𝓝 (G b hb)) := by
  refine Symbol.withSeminorms.tendsto_nhds_iff_tendsto_zero.2 fun ⟨K, α, β⟩ ↦ ?_
  -- On a neighbourhood of `K`, all the differences `a i - b` vanish outside one compact set.
  have hK := K.isCompact.cthickening (r := 1)
  obtain ⟨L, hL, hLa⟩ := hsupp _ hK
  obtain ⟨M, hM, hMb⟩ := hasProperInputSupport_iff.1 hb _ hK
  obtain ⟨q, hq, hqa⟩ := hG K ⟨L ∪ M, hL.union hM⟩ α β
  have hq0 : Tendsto (fun i ↦ q (a i - b)) l (𝓝 0) := by
    simpa [Function.comp_def] using (hq.tendsto _).comp (h.sub_const b)
  refine squeeze_zero' (.of_forall fun _ ↦ apply_nonneg _ _) ?_ hq0
  filter_upwards [hLa] with i hi
  rw [Symbol.seminormFamily_apply, ← hsub]
  refine hqa _ _ (mem_of_superset (Metric.cthickening_mem_nhdsSet _ one_pos) fun x hx y hy ξ ↦ ?_)
  have hy' : y ∉ L ∧ y ∉ M := not_or.1 hy
  simp [hi x hx y hy'.1 ξ, hMb x hx y hy'.2 ξ]

/-- **Continuity of the reduction to left symbols, along a filter.** If amplitudes `a i` of order
`m` converge to `b`, and for output positions in a compact set eventually all of them vanish at
input positions outside one compact set, then their left symbols converge to the left symbol of `b`
in the symbols of order `m`. -/
theorem _root_.Filter.Tendsto.amplitude_leftSymbol (h : Tendsto a l (𝓝 b))
    (ha : ∀ i, (a i).HasProperInputSupport) (hb : b.HasProperInputSupport)
    (hsupp : ∀ K : Set (CoordinateSpace n), IsCompact K → ∃ L : Set (CoordinateSpace n),
      IsCompact L ∧ ∀ᶠ i in l, ∀ x ∈ K, ∀ y ∉ L, ∀ ξ, (a i).coefficient (x, y, ξ) = 0) :
    Tendsto (fun i ↦ (a i).leftSymbol (ha i)) l (𝓝 (b.leftSymbol hb)) :=
  tendsto_of_seminorm_le leftSymbol leftSymbol_sub exists_seminorm_leftSymbol_le h ha hb hsupp

/-- **Continuity of the remainders, along a filter.** If amplitudes `a i` of order `m` converge to
`b`, and for output positions in a compact set eventually all of them vanish at input positions
outside one compact set, then for every `N` the remainders of the expansions of their left symbols
after `N` terms converge to that of `b` in the symbols of order `m - N`. -/
theorem _root_.Filter.Tendsto.amplitude_leftRemainder [CompleteSpace W] (h : Tendsto a l (𝓝 b))
    (ha : ∀ i, (a i).HasProperInputSupport) (hb : b.HasProperInputSupport)
    (hsupp : ∀ K : Set (CoordinateSpace n), IsCompact K → ∃ L : Set (CoordinateSpace n),
      IsCompact L ∧ ∀ᶠ i in l, ∀ x ∈ K, ∀ y ∉ L, ∀ ξ, (a i).coefficient (x, y, ξ) = 0)
    (N : ℕ) :
    Tendsto (fun i ↦ (a i).leftRemainder (ha i) N) l (𝓝 (b.leftRemainder hb N)) :=
  tendsto_of_seminorm_le (fun a ha ↦ a.leftRemainder ha N)
    (fun ha hb ↦ leftRemainder_sub ha hb N)
    (fun K L ↦ exists_seminorm_leftRemainder_le K L N) h ha hb hsupp

end Tendsto

section Continuous

variable {X : Type*} [TopologicalSpace X] {a : X → Amplitude n V W m}

/-- **Continuity of the reduction to left symbols.** Let `t ↦ a t` be a continuous family of
amplitudes of order `m` with locally uniform proper input support: near every parameter, for output
positions in a compact set, the amplitudes vanish at input positions outside one compact set. Then
their left symbols form a continuous family of symbols of order `m`. -/
theorem _root_.Continuous.amplitude_leftSymbol (h : Continuous a)
    (ha : ∀ t, (a t).HasProperInputSupport)
    (hsupp : ∀ (t₀ : X) (K : Set (CoordinateSpace n)), IsCompact K →
      ∃ L : Set (CoordinateSpace n), IsCompact L ∧
        ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K, ∀ y ∉ L, ∀ ξ, (a t).coefficient (x, y, ξ) = 0) :
    Continuous fun t ↦ (a t).leftSymbol (ha t) :=
  continuous_iff_continuousAt.2 fun t₀ ↦
    (h.tendsto t₀).amplitude_leftSymbol ha (ha t₀) (hsupp t₀)

/-- **Continuity of the remainders.** Let `t ↦ a t` be a continuous family of amplitudes of order
`m` with locally uniform proper input support: near every parameter, for output positions in a
compact set, the amplitudes vanish at input positions outside one compact set. Then for every `N`
the remainders of the expansions of their left symbols after `N` terms form a continuous family of
symbols of order `m - N`. -/
theorem _root_.Continuous.amplitude_leftRemainder [CompleteSpace W] (h : Continuous a)
    (ha : ∀ t, (a t).HasProperInputSupport)
    (hsupp : ∀ (t₀ : X) (K : Set (CoordinateSpace n)), IsCompact K →
      ∃ L : Set (CoordinateSpace n), IsCompact L ∧
        ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K, ∀ y ∉ L, ∀ ξ, (a t).coefficient (x, y, ξ) = 0)
    (N : ℕ) :
    Continuous fun t ↦ (a t).leftRemainder (ha t) N :=
  continuous_iff_continuousAt.2 fun t₀ ↦
    (h.tendsto t₀).amplitude_leftRemainder ha (ha t₀) (hsupp t₀) N

end Continuous

end Amplitude

end TauCeti
