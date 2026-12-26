/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GraphStep.Iterated
import TauCeti.Analysis.Sobolev.GraphStep.Derivative
import TauCeti.Analysis.Sobolev.WeakDeriv.Iterated.Local
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Convergence in `W^{k,p}` for families of functions

The Sobolev class `TauCeti.MemWkp k p Ω u μ` consists of functions `u : E → X`, while the Banach
space `(TauCeti.sobolevGraph μ Ω p X k).Carrier` consists of `Lᵖ` classes with their weak
derivatives. For operations defined pointwise on functions, such as products, it is convenient to
express convergence in `W^{k,p}(Ω; X)` for families of functions:
`TauCeti.TendstoWkp k p Ω u u₀ l μ` says that, for every order `n ≤ k` and all directions
`v : Fin n → E`, the iterated weak derivatives along `v` of `u i - u₀` exist eventually and tend to
`0` in `Lᵖ(Ω)`. On elements of the graph this is convergence in its norm
(`TauCeti.tendstoWkp_sobolevGraph_value_iff`). The local notion `TauCeti.TendstoWkpLoc` asks for
convergence in `W^{k,p}(W; X)` on every open `W` whose closure is compact and contained in `Ω`; it
is convergence in the topology of `W^{k,p}_loc(Ω; X)`. The index filter is arbitrary.

## Main declarations

* `TauCeti.TendstoWkp`, `TauCeti.TendstoWkpLoc`: convergence in `W^{k,p}` and in `W^{k,p}_loc`.
* `TauCeti.TendstoWkp.comp_tendsto`, `TauCeti.TendstoWkp.mono_left` and their local forms: change of
  the index filter.
* `TauCeti.tendstoWkp_zero_of_tendsto_eLpNorm`, `TauCeti.tendstoWkp_zero_iff`: convergence in
  `W^{0,p}` is convergence in `Lᵖ` of locally integrable differences.
* `TauCeti.TendstoWkp.of_hasWeakLineDerivOn`, `TauCeti.tendstoWkp_succ`: convergence in
  `W^{k+1,p}` is convergence in `Lᵖ` and of all directional derivatives in `W^{k,p}`.
  `TauCeti.TendstoWkp.exists_hasWeakLineDerivOn` provides the derivatives for families in
  `W^{k+1,p}`, and `TauCeti.memWkp_succ_and_tendstoWkp_succ` shows in addition that the limit is in
  `W^{k+1,p}`.
* `TauCeti.TendstoWkp.of_hasWeakFDerivOn`, `TauCeti.TendstoWkpLoc.of_hasWeakFDerivOn`: the weak
  Fréchet derivatives of a convergent family.
* `TauCeti.TendstoWkp.add`, `TauCeti.TendstoWkp.neg`, `TauCeti.TendstoWkp.sub`,
  `TauCeti.TendstoWkp.sum` and their local forms: linear operations.
* `TauCeti.tendstoWkp_of_le_iSup`, `TauCeti.tendstoWkpLoc_of_forall_mem`: convergence is local.
* `TauCeti.tendstoWkp_sobolevGraph_value_iff`: comparison with the norm of the Sobolev graph.

## References

* L. C. Evans, *Partial Differential Equations*, Chapter 5, §5.2.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace TauCeti

variable {E X Y ι ι' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {k j : ℕ} {p : ℝ≥0∞} {Ω Ω' : Opens E} {u w : ι → E → X} {u₀ w₀ : E → X} {l l₁ : Filter ι}
  {μ : Measure E}

/-! ### Convergence in `W^{k,p}` -/

/-- **Convergence in `W^{k,p}(Ω; X)`** of a family of functions `u i` to `u₀` along a filter: for
every order `n ≤ k` and all directions `v : Fin n → E`, the iterated weak derivatives along `v` of
`u i - u₀` on `Ω` exist eventually and tend to `0` in `Lᵖ(Ω; X)`. -/
def TendstoWkp (k : ℕ) (p : ℝ≥0∞) (Ω : Opens E) (u : ι → E → X) (u₀ : E → X) (l : Filter ι)
    (μ : Measure E := by volume_tac) : Prop :=
  ∀ n ≤ k, ∀ v : Fin n → E, ∃ w : ι → E → X,
    (∀ᶠ i in l, HasWeakIteratedLineDerivOn μ Ω (u i - u₀) (w i) v) ∧
      Tendsto (fun i => eLpNorm (w i) p (μ.restrict Ω)) l (𝓝 0)

/-- **Convergence in `W^{k,p}_loc(Ω; X)`**: convergence in `W^{k,p}(W; X)` on every open `W` whose
closure is compact and contained in `Ω`. -/
def TendstoWkpLoc (k : ℕ) (p : ℝ≥0∞) (Ω : Opens E) (u : ι → E → X) (u₀ : E → X) (l : Filter ι)
    (μ : Measure E := by volume_tac) : Prop :=
  ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
    TendstoWkp k p W u u₀ l μ

/-- The constructor-and-eliminator form of `TauCeti.TendstoWkp`. -/
theorem tendstoWkp_iff : TendstoWkp k p Ω u u₀ l μ ↔ ∀ n ≤ k, ∀ v : Fin n → E, ∃ w : ι → E → X,
    (∀ᶠ i in l, HasWeakIteratedLineDerivOn μ Ω (u i - u₀) (w i) v) ∧
      Tendsto (fun i => eLpNorm (w i) p (μ.restrict Ω)) l (𝓝 0) :=
  Iff.rfl

/-- The constructor-and-eliminator form of `TauCeti.TendstoWkpLoc`. -/
theorem tendstoWkpLoc_iff : TendstoWkpLoc k p Ω u u₀ l μ ↔
    ∀ W : Opens E, IsCompact (closure (W : Set E)) → closure (W : Set E) ⊆ Ω →
      TendstoWkp k p W u u₀ l μ :=
  Iff.rfl

/-- Convergence in `W^{k,p}_loc(Ω; X)` is convergence in `W^{k,p}(W; X)` on every open `W` with
compact closure in `Ω`. -/
theorem TendstoWkpLoc.tendstoWkp (h : TendstoWkpLoc k p Ω u u₀ l μ) {W : Opens E}
    (hW : IsCompact (closure (W : Set E))) (hWΩ : closure (W : Set E) ⊆ Ω) :
    TendstoWkp k p W u u₀ l μ :=
  h W hW hWΩ

/-- Convergence in `W^{k,p}(Ω; X)` implies convergence in `W^{j,p}(Ω; X)` for `j ≤ k`. -/
theorem TendstoWkp.of_le (h : TendstoWkp k p Ω u u₀ l μ) (hjk : j ≤ k) :
    TendstoWkp j p Ω u u₀ l μ :=
  fun n hn => h n (hn.trans hjk)

/-- Convergence in `W^{k,p}_loc(Ω; X)` implies convergence in `W^{j,p}_loc(Ω; X)` for `j ≤ k`. -/
theorem TendstoWkpLoc.of_le (h : TendstoWkpLoc k p Ω u u₀ l μ) (hjk : j ≤ k) :
    TendstoWkpLoc j p Ω u u₀ l μ :=
  fun W hW hWΩ => (h W hW hWΩ).of_le hjk

/-- **Reindexing.** Convergence in `W^{k,p}(Ω; X)` along `l` gives convergence along every filter
`l'` of the family reindexed by a map that tends to `l` along `l'`. -/
theorem TendstoWkp.comp_tendsto (h : TendstoWkp k p Ω u u₀ l μ) {l' : Filter ι'} {φ : ι' → ι}
    (hφ : Tendsto φ l' l) : TendstoWkp k p Ω (fun i => u (φ i)) u₀ l' μ := fun n hn v => by
  obtain ⟨w, hw, hw0⟩ := h n hn v
  exact ⟨fun i => w (φ i), hφ.eventually hw, hw0.comp hφ⟩

/-- **Reindexing.** Convergence in `W^{k,p}_loc(Ω; X)` along `l` gives convergence along every
filter `l'` of the family reindexed by a map that tends to `l` along `l'`. -/
theorem TendstoWkpLoc.comp_tendsto (h : TendstoWkpLoc k p Ω u u₀ l μ) {l' : Filter ι'} {φ : ι' → ι}
    (hφ : Tendsto φ l' l) : TendstoWkpLoc k p Ω (fun i => u (φ i)) u₀ l' μ :=
  fun W hW hWΩ => (h W hW hWΩ).comp_tendsto hφ

/-- Convergence in `W^{k,p}(Ω; X)` along a filter implies convergence along every finer filter. -/
theorem TendstoWkp.mono_left (h : TendstoWkp k p Ω u u₀ l μ) (hl : l₁ ≤ l) :
    TendstoWkp k p Ω u u₀ l₁ μ :=
  h.comp_tendsto (φ := fun i => i) hl

/-- Convergence in `W^{k,p}_loc(Ω; X)` along a filter implies convergence along every finer
filter. -/
theorem TendstoWkpLoc.mono_left (h : TendstoWkpLoc k p Ω u u₀ l μ) (hl : l₁ ≤ l) :
    TendstoWkpLoc k p Ω u u₀ l₁ μ :=
  fun W hW hWΩ => (h W hW hWΩ).mono_left hl

/-- **Restriction.** Convergence in `W^{k,p}(Ω; X)` implies convergence in `W^{k,p}(Ω'; X)` on
every smaller open set. -/
theorem TendstoWkp.mono (h : TendstoWkp k p Ω u u₀ l μ) (hΩ : Ω' ≤ Ω) :
    TendstoWkp k p Ω' u u₀ l μ := fun n hn v => by
  obtain ⟨w, hw, hw0⟩ := h n hn v
  exact ⟨w, hw.mono fun _ hi => hi.mono hΩ, tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hw0 (fun _ => zero_le)
    fun i => eLpNorm_mono_measure (w i) (Measure.restrict_mono_set μ hΩ)⟩

/-- Convergence in `W^{k,p}(Ω; X)` implies convergence in `W^{k,p}_loc(Ω; X)`. -/
theorem TendstoWkp.tendstoWkpLoc (h : TendstoWkp k p Ω u u₀ l μ) : TendstoWkpLoc k p Ω u u₀ l μ :=
  fun _ _ hWΩ => h.mono (subset_closure.trans hWΩ)

/-- **Restriction.** Convergence in `W^{k,p}_loc(Ω; X)` implies convergence in
`W^{k,p}_loc(Ω'; X)` on every smaller open set. -/
theorem TendstoWkpLoc.mono (h : TendstoWkpLoc k p Ω u u₀ l μ) (hΩ : Ω' ≤ Ω) :
    TendstoWkpLoc k p Ω' u u₀ l μ :=
  fun W hW hWΩ => h W hW (hWΩ.trans hΩ)

/-- Convergence in `W^{k,p}(Ω; X)` only depends on the almost everywhere classes on `Ω`. -/
theorem TendstoWkp.congr_ae (h : TendstoWkp k p Ω u u₀ l μ)
    (hu : ∀ᶠ i in l, u i =ᵐ[μ.restrict Ω] w i) (hu₀ : u₀ =ᵐ[μ.restrict Ω] w₀) :
    TendstoWkp k p Ω w w₀ l μ := fun n hn v => by
  obtain ⟨g, hg, hg0⟩ := h n hn v
  exact ⟨g, by filter_upwards [hg, hu] with i hi hi' using hi.congr_ae (hi'.sub hu₀), hg0⟩

/-- Convergence in `W^{k,p}_loc(Ω; X)` only depends on the almost everywhere classes on `Ω`. -/
theorem TendstoWkpLoc.congr_ae (h : TendstoWkpLoc k p Ω u u₀ l μ)
    (hu : ∀ᶠ i in l, u i =ᵐ[μ.restrict Ω] w i) (hu₀ : u₀ =ᵐ[μ.restrict Ω] w₀) :
    TendstoWkpLoc k p Ω w w₀ l μ := fun W hW hWΩ =>
  (h W hW hWΩ).congr_ae
    (hu.mono fun _ hi => ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hWΩ) hi)
    (ae_restrict_of_ae_restrict_of_subset (subset_closure.trans hWΩ) hu₀)

/-- A continuous linear map of the fibres preserves convergence in `W^{k,p}`. -/
theorem TendstoWkp.clm_comp [OpensMeasurableSpace E] [CompleteSpace Y]
    (h : TendstoWkp k p Ω u u₀ l μ) (L : X →L[ℝ] Y) :
    TendstoWkp k p Ω (fun i x => L (u i x)) (fun x => L (u₀ x)) l μ := fun n hn v => by
  obtain ⟨w, hw, hw0⟩ := h n hn v
  refine ⟨fun i x => L (w i x), hw.mono fun i hi => ?_, ?_⟩
  · simpa only [Pi.sub_def, map_sub] using hi.clm_comp L
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul (a := ‖L‖ₑ) hw0 (.inr eNorm_ne_top))
      (fun _ => zero_le) fun _ => L.eLpNorm_comp_le

/-- A continuous linear map of the fibres preserves convergence in `W^{k,p}_loc`. -/
theorem TendstoWkpLoc.clm_comp [OpensMeasurableSpace E] [CompleteSpace Y]
    (h : TendstoWkpLoc k p Ω u u₀ l μ) (L : X →L[ℝ] Y) :
    TendstoWkpLoc k p Ω (fun i x => L (u i x)) (fun x => L (u₀ x)) l μ :=
  fun W hW hWΩ => (h W hW hWΩ).clm_comp L

/-- A constant family converges in `W^{k,p}` to its value, provided the fibre is complete. -/
theorem tendstoWkp_const [CompleteSpace X] (f : E → X) :
    TendstoWkp k p Ω (fun _ : ι => f) f l μ := fun n _ v =>
  ⟨fun _ => 0, .of_forall fun _ => by rw [sub_self]; exact hasWeakIteratedLineDerivOn_zero,
    by simp [tendsto_const_nhds]⟩

/-- A constant family converges in `W^{k,p}_loc` to its value, provided the fibre is complete. -/
theorem tendstoWkpLoc_const [CompleteSpace X] (f : E → X) :
    TendstoWkpLoc k p Ω (fun _ : ι => f) f l μ :=
  fun _ _ _ => tendstoWkp_const f

/-- **Order zero.** If the differences `u i - u₀` are eventually locally integrable on `Ω` and tend
to `0` in `Lᵖ(Ω; X)`, then `u i → u₀` in `W^{0,p}(Ω; X)`. The converse is
`TauCeti.tendstoWkp_zero_iff`. -/
theorem tendstoWkp_zero_of_tendsto_eLpNorm [CompleteSpace X]
    (hu : ∀ᶠ i in l, LocallyIntegrableOn (u i - u₀) Ω μ)
    (h : Tendsto (fun i => eLpNorm (u i - u₀) p (μ.restrict Ω)) l (𝓝 0)) :
    TendstoWkp 0 p Ω u u₀ l μ := fun n hn v => by
  obtain rfl := Nat.le_zero.1 hn
  exact ⟨fun i => u i - u₀, hu.mono fun _ hi => hasWeakIteratedLineDerivOn_self hi v, h⟩

section Derivative

variable [OpensMeasurableSpace E]

/-- **Directional derivatives of a convergent family.** If `u i → u₀` in `W^{k+1,p}(Ω; X)`, then the
weak derivatives in a direction `e` converge in `W^{k,p}(Ω; X)`. -/
theorem TendstoWkp.of_hasWeakLineDerivOn (h : TendstoWkp (k + 1) p Ω u u₀ l μ) {e : E}
    {D : ι → E → X} {D₀ : E → X} (hD : ∀ᶠ i in l, HasWeakLineDerivOn μ Ω (u i) (D i) e)
    (hD₀ : HasWeakLineDerivOn μ Ω u₀ D₀ e) : TendstoWkp k p Ω D D₀ l μ := fun n hn v => by
  obtain ⟨w, hw, hw0⟩ := h (n + 1) (Nat.succ_le_succ hn) (Fin.cons e v)
  exact ⟨w, by filter_upwards [hw, hD] with i hi hi' using hi.of_cons (hi'.sub hD₀), hw0⟩

/-- **Directional derivatives of a locally convergent family.** If `u i → u₀` in
`W^{k+1,p}_loc(Ω; X)`, then the weak derivatives in a direction `e` converge in
`W^{k,p}_loc(Ω; X)`. -/
theorem TendstoWkpLoc.of_hasWeakLineDerivOn (h : TendstoWkpLoc (k + 1) p Ω u u₀ l μ) {e : E}
    {D : ι → E → X} {D₀ : E → X} (hD : ∀ᶠ i in l, HasWeakLineDerivOn μ Ω (u i) (D i) e)
    (hD₀ : HasWeakLineDerivOn μ Ω u₀ D₀ e) : TendstoWkpLoc k p Ω D D₀ l μ := fun W hW hWΩ =>
  (h W hW hWΩ).of_hasWeakLineDerivOn (hD.mono fun _ hi => hi.mono (subset_closure.trans hWΩ))
    (hD₀.mono (subset_closure.trans hWΩ))

/-- **Convergence in `W^{k+1,p}` from directional derivatives.** If `u i → u₀` in `Lᵖ(Ω; X)` and in
every direction there are weak derivatives of the `u i` and of `u₀` that converge in `W^{k,p}`, then
`u i → u₀` in `W^{k+1,p}(Ω; X)`. -/
theorem tendstoWkp_succ (hu : Tendsto (fun i => eLpNorm (u i - u₀) p (μ.restrict Ω)) l (𝓝 0))
    (h : ∀ e : E, ∃ (D : ι → E → X) (D₀ : E → X),
      (∀ᶠ i in l, HasWeakLineDerivOn μ Ω (u i) (D i) e) ∧ HasWeakLineDerivOn μ Ω u₀ D₀ e ∧
        TendstoWkp k p Ω D D₀ l μ) :
    TendstoWkp (k + 1) p Ω u u₀ l μ := fun n hn v => by
  cases n with
  | zero =>
    obtain ⟨D, D₀, hD, hD₀, -⟩ := h 0
    have := hD₀.completeSpace
    exact tendstoWkp_zero_of_tendsto_eLpNorm
      (hD.mono fun i hi => (hi.sub hD₀).locallyIntegrableOn) hu 0 le_rfl v
  | succ n =>
    obtain ⟨D, D₀, hD, hD₀, hDk⟩ := h (v 0)
    obtain ⟨w, hw, hw0⟩ := hDk n (by omega) (Fin.tail v)
    refine ⟨w, ?_, hw0⟩
    filter_upwards [hD, hw] with i hi hi'
    simpa only [Fin.cons_self_tail] using hi'.cons (hi.sub hD₀)

/-- **Existence of convergent directional derivatives.** If functions `u i ∈ W^{k+1,p}(Ω; X)`
converge to `u₀ ∈ W^{k+1,p}(Ω; X)` in this space, then in every direction `e` they have weak
derivatives in `W^{k,p}(Ω; X)`, which converge in `W^{k,p}(Ω; X)` to a weak derivative of `u₀`. -/
theorem TendstoWkp.exists_hasWeakLineDerivOn (h : TendstoWkp (k + 1) p Ω u u₀ l μ)
    (hu : ∀ᶠ i in l, MemWkp (k + 1) p Ω (u i) μ) (hu₀ : MemWkp (k + 1) p Ω u₀ μ) (e : E) :
    ∃ (D : ι → E → X) (D₀ : E → X),
      (∀ᶠ i in l, HasWeakLineDerivOn μ Ω (u i) (D i) e) ∧ HasWeakLineDerivOn μ Ω u₀ D₀ e ∧
        (∀ᶠ i in l, MemWkp k p Ω (D i) μ) ∧ MemWkp k p Ω D₀ μ ∧ TendstoWkp k p Ω D D₀ l μ := by
  obtain ⟨D, hD⟩ := skolem.1 <|
    hu.mono fun _ hi => (memWkp_succ_iff_forall_hasWeakLineDerivOn.1 hi).2 e
  obtain ⟨D₀, hD₀, hD₀k⟩ := (memWkp_succ_iff_forall_hasWeakLineDerivOn.1 hu₀).2 e
  have hDw := hD.mono fun _ hi => hi.1
  exact ⟨D, D₀, hDw, hD₀, hD.mono fun _ hi => hi.2, hD₀k, h.of_hasWeakLineDerivOn hDw hD₀⟩

/-- **Raising the order.** Let `u i → u₀` in `Lᵖ(Ω; X)` with `u₀ ∈ Lᵖ(Ω; X)`. If in every direction
there are weak derivatives of the `u i` that converge in `W^{k,p}(Ω; X)` to a weak derivative of
`u₀` in `W^{k,p}(Ω; X)`, then `u₀ ∈ W^{k+1,p}(Ω; X)` and `u i → u₀` in `W^{k+1,p}(Ω; X)`. -/
theorem memWkp_succ_and_tendstoWkp_succ (hu₀ : MemLp u₀ p (μ.restrict Ω))
    (hu : Tendsto (fun i => eLpNorm (u i - u₀) p (μ.restrict Ω)) l (𝓝 0))
    (h : ∀ e : E, ∃ (D : ι → E → X) (D₀ : E → X),
      (∀ᶠ i in l, HasWeakLineDerivOn μ Ω (u i) (D i) e) ∧ HasWeakLineDerivOn μ Ω u₀ D₀ e ∧
        MemWkp k p Ω D₀ μ ∧ TendstoWkp k p Ω D D₀ l μ) :
    MemWkp (k + 1) p Ω u₀ μ ∧ TendstoWkp (k + 1) p Ω u u₀ l μ := by
  choose D D₀ hD hD₀ hD₀k hDk using h
  exact ⟨memWkp_succ_iff_forall_hasWeakLineDerivOn.2 ⟨hu₀, fun e => ⟨D₀ e, hD₀ e, hD₀k e⟩⟩,
    tendstoWkp_succ hu fun e => ⟨D e, D₀ e, hD e, hD₀ e, hDk e⟩⟩

/-- Convergence in `W^{k,p}` is compatible with addition. -/
theorem TendstoWkp.add (hu : TendstoWkp k p Ω u u₀ l μ)
    (hw : TendstoWkp k p Ω w w₀ l μ) :
    TendstoWkp k p Ω (fun i => u i + w i) (u₀ + w₀) l μ := fun n hn v => by
  obtain ⟨f, hf, hf0⟩ := hu n hn v
  obtain ⟨g, hg, hg0⟩ := hw n hn v
  refine ⟨fun i => f i + g i, ?_, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul (hf0.add hg0) (.inr (ENNReal.LpAddConst_lt_top p).ne))
    (fun _ => zero_le) fun i => eLpNorm_add_le' p⟩
  filter_upwards [hf, hg] with i hi hi'
  simpa only [add_sub_add_comm] using hi.add hi'

/-- Convergence in `W^{k,p}_loc` is compatible with addition. -/
theorem TendstoWkpLoc.add (hu : TendstoWkpLoc k p Ω u u₀ l μ)
    (hw : TendstoWkpLoc k p Ω w w₀ l μ) :
    TendstoWkpLoc k p Ω (fun i => u i + w i) (u₀ + w₀) l μ :=
  fun W hW hWΩ => (hu W hW hWΩ).add (hw W hW hWΩ)

omit [OpensMeasurableSpace E] in
/-- Convergence in `W^{k,p}` is compatible with negation. -/
theorem TendstoWkp.neg (hu : TendstoWkp k p Ω u u₀ l μ) :
    TendstoWkp k p Ω (fun i => -u i) (-u₀) l μ := fun n hn v => by
  obtain ⟨f, hf, hf0⟩ := hu n hn v
  refine ⟨fun i => -f i, hf.mono fun i hi => ?_, by simpa only [eLpNorm_neg] using hf0⟩
  simpa only [neg_sub_neg, neg_sub] using hi.neg

omit [OpensMeasurableSpace E] in
/-- Convergence in `W^{k,p}_loc` is compatible with negation. -/
theorem TendstoWkpLoc.neg (hu : TendstoWkpLoc k p Ω u u₀ l μ) :
    TendstoWkpLoc k p Ω (fun i => -u i) (-u₀) l μ :=
  fun W hW hWΩ => (hu W hW hWΩ).neg

/-- Convergence in `W^{k,p}` is compatible with subtraction. -/
theorem TendstoWkp.sub (hu : TendstoWkp k p Ω u u₀ l μ)
    (hw : TendstoWkp k p Ω w w₀ l μ) :
    TendstoWkp k p Ω (fun i => u i - w i) (u₀ - w₀) l μ := by
  simpa only [sub_eq_add_neg] using hu.add hw.neg

/-- Convergence in `W^{k,p}_loc` is compatible with subtraction. -/
theorem TendstoWkpLoc.sub (hu : TendstoWkpLoc k p Ω u u₀ l μ)
    (hw : TendstoWkpLoc k p Ω w w₀ l μ) :
    TendstoWkpLoc k p Ω (fun i => u i - w i) (u₀ - w₀) l μ :=
  fun W hW hWΩ => (hu W hW hWΩ).sub (hw W hW hWΩ)

/-- Convergence in `W^{k,p}` is compatible with finite sums. -/
theorem TendstoWkp.sum [CompleteSpace X] {κ : Type*} (s : Finset κ)
    {u : κ → ι → E → X} {u₀ : κ → E → X} (h : ∀ j ∈ s, TendstoWkp k p Ω (u j) (u₀ j) l μ) :
    TendstoWkp k p Ω (fun i => ∑ j ∈ s, u j i) (∑ j ∈ s, u₀ j) l μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendstoWkp_const (0 : E → X)
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih fun m hm => h m (Finset.mem_insert_of_mem hm))

/-- Convergence in `W^{k,p}_loc` is compatible with finite sums. -/
theorem TendstoWkpLoc.sum [CompleteSpace X] {κ : Type*} (s : Finset κ)
    {u : κ → ι → E → X} {u₀ : κ → E → X} (h : ∀ j ∈ s, TendstoWkpLoc k p Ω (u j) (u₀ j) l μ) :
    TendstoWkpLoc k p Ω (fun i => ∑ j ∈ s, u j i) (∑ j ∈ s, u₀ j) l μ :=
  fun W hW hWΩ => TendstoWkp.sum s fun j hj => h j hj W hW hWΩ

/-- **The weak derivative of a convergent family.** If `u i → u₀` in `W^{k+1,p}(Ω; X)`, then
the weak Fréchet derivatives converge in `W^{k,p}(Ω; E →L[ℝ] X)`. -/
theorem TendstoWkp.of_hasWeakFDerivOn [FiniteDimensional ℝ E] [CompleteSpace X]
    (h : TendstoWkp (k + 1) p Ω u u₀ l μ) {D : ι → E → E →L[ℝ] X} {D₀ : E → E →L[ℝ] X}
    (hD : ∀ᶠ i in l, HasWeakFDerivOn μ Ω (u i) (D i)) (hD₀ : HasWeakFDerivOn μ Ω u₀ D₀) :
    TendstoWkp k p Ω D D₀ l μ := by
  -- Expand the derivative along a basis of `E`.
  let b := Module.finBasis ℝ E
  have key := TendstoWkp.sum Finset.univ fun j _ =>
    (h.of_hasWeakLineDerivOn (hD.mono fun i hi => hi.hasWeakLineDerivOn (b j))
      (hD₀.hasWeakLineDerivOn (b j))).clm_comp
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E X (b.coord j).toContinuousLinearMap)
  have hfun (T : E → E →L[ℝ] X) : (∑ j, fun x => ContinuousLinearMap.smulRightL ℝ ℝ ℝ E X
      (b.coord j).toContinuousLinearMap (T x (b j))) = T := by
    ext1 x
    simpa only [Finset.sum_apply, ContinuousLinearMap.smulRightL_apply_apply] using
      b.sum_coord_smulRight (T x)
  simpa only [hfun] using key

/-- **The weak derivative of a locally convergent family.** If `u i → u₀` in `W^{k+1,p}_loc(Ω; X)`,
then the weak Fréchet derivatives converge in `W^{k,p}_loc(Ω; E →L[ℝ] X)`. -/
theorem TendstoWkpLoc.of_hasWeakFDerivOn [FiniteDimensional ℝ E] [CompleteSpace X]
    (h : TendstoWkpLoc (k + 1) p Ω u u₀ l μ) {D : ι → E → E →L[ℝ] X} {D₀ : E → E →L[ℝ] X}
    (hD : ∀ᶠ i in l, HasWeakFDerivOn μ Ω (u i) (D i)) (hD₀ : HasWeakFDerivOn μ Ω u₀ D₀) :
    TendstoWkpLoc k p Ω D D₀ l μ := fun W hW hWΩ =>
  (h W hW hWΩ).of_hasWeakFDerivOn (hD.mono fun _ hi => hi.mono (subset_closure.trans hWΩ))
    (hD₀.mono (subset_closure.trans hWΩ))

end Derivative

section FiniteDimensional

variable [FiniteDimensional ℝ E] [BorelSpace E]

/-- Convergence in `W^{k,p}(Ω; X)` implies convergence in `Lᵖ(Ω; X)`. -/
theorem TendstoWkp.tendsto_eLpNorm (h : TendstoWkp k p Ω u u₀ l μ) :
    Tendsto (fun i => eLpNorm (u i - u₀) p (μ.restrict Ω)) l (𝓝 0) := by
  obtain ⟨w, hw, hw0⟩ := h 0 k.zero_le Fin.elim0
  exact hw0.congr' (hw.mono fun i hi =>
    eLpNorm_congr_ae ((hasWeakIteratedLineDerivOn_fin_zero_iff _).1 hi).2.2)

/-- **Order zero.** For a complete fibre, `u i → u₀` in `W^{0,p}(Ω; X)` exactly when the differences
`u i - u₀` are eventually locally integrable on `Ω` and tend to `0` in `Lᵖ(Ω; X)`. -/
theorem tendstoWkp_zero_iff [CompleteSpace X] : TendstoWkp 0 p Ω u u₀ l μ ↔
    (∀ᶠ i in l, LocallyIntegrableOn (u i - u₀) Ω μ) ∧
      Tendsto (fun i => eLpNorm (u i - u₀) p (μ.restrict Ω)) l (𝓝 0) := by
  refine ⟨fun h => ⟨?_, h.tendsto_eLpNorm⟩, fun h => tendstoWkp_zero_of_tendsto_eLpNorm h.1 h.2⟩
  obtain ⟨w, hw, -⟩ := h 0 le_rfl Fin.elim0
  exact hw.mono fun _ hi => hi.locallyIntegrableOn

/-- **Convergence over a finite open cover.** For `1 ≤ p`, if `u i → u₀` in `W^{k,p}(V m; X)` for
finitely many open sets `V m` covering `Ω`, then `u i → u₀` in `W^{k,p}(Ω; X)`. -/
theorem tendstoWkp_of_le_iSup [CompleteSpace X] {κ : Type*} [Finite κ] (hp : 1 ≤ p)
    (V : κ → Opens E) (hΩ : Ω ≤ ⨆ m, V m) (h : ∀ m, TendstoWkp k p (V m) u u₀ l μ) :
    TendstoWkp k p Ω u u₀ l μ := fun n hn v => by
  classical
  have := Fintype.ofFinite κ
  have hΩV : (Ω : Set E) ⊆ ⋃ m, (V m : Set E) := by
    simpa only [← SetLike.coe_subset_coe, Opens.coe_iSup] using hΩ
  choose w hw hw0 using fun m => h m n hn v
  -- For each index `i` for which all local derivatives exist, glue them.
  have hglue (i : ι) (hi : ∀ m, HasWeakIteratedLineDerivOn μ (V m) (u i - u₀) (w m i) v) :=
    exists_hasWeakIteratedLineDerivOn_iSup V (fun m => w m i) hi
  choose! g hg hgw using hglue
  have hev := eventually_all.2 hw
  refine ⟨g, hev.mono fun i hi => (hg i hi).mono hΩ, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_finsetSum Finset.univ fun m _ => hw0 m) (.of_forall fun _ => zero_le) ?_
  filter_upwards [hev] with i hi
  exact (eLpNorm_restrict_le_sum_of_subset_iUnion (g i) hp hΩV).trans_eq
    (Finset.sum_congr rfl fun m _ => eLpNorm_congr_ae (hgw i hi m))

/-- **Convergence in `W^{k,p}_loc` is local.** For `1 ≤ p`, if every point of `Ω` has an open
neighbourhood `V` with `u i → u₀` in `W^{k,p}(V; X)`, then `u i → u₀` in `W^{k,p}_loc(Ω; X)`. -/
theorem tendstoWkpLoc_of_forall_mem [CompleteSpace X] (hp : 1 ≤ p)
    (h : ∀ x ∈ Ω, ∃ V : Opens E, x ∈ V ∧ TendstoWkp k p V u u₀ l μ) :
    TendstoWkpLoc k p Ω u u₀ l μ := fun W hW hWΩ => by
  choose! V hxV hV using h
  obtain ⟨t, ht⟩ := hW.elim_finite_subcover (fun x : closure (W : Set E) => (V x : Set E))
    (fun x => (V x).isOpen) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxV x (hWΩ hx)⟩
  refine tendstoWkp_of_le_iSup hp (fun i : t => V i) (fun x hx => ?_)
    fun i => hV _ (hWΩ i.val.property)
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht (subset_closure hx))
  exact Opens.mem_iSup.2 ⟨⟨i, hi⟩, hxi⟩

/-- **Convergence of functions and convergence in the Sobolev space.** A family of elements of the
Banach space `W^{k,p}(Ω; X)` converges in norm exactly when the underlying functions converge in the
sense of `TauCeti.TendstoWkp`. -/
theorem tendstoWkp_sobolevGraph_value_iff [CompleteSpace X] [IsFiniteMeasureOnCompacts μ]
    [Fact (1 ≤ p)] {U : ι → (sobolevGraph μ Ω p X k).Carrier}
    {U₀ : (sobolevGraph μ Ω p X k).Carrier} :
    TendstoWkp k p Ω (fun i => (sobolevGraph μ Ω p X k).value (U i))
      ((sobolevGraph μ Ω p X k).value U₀) l μ ↔ Tendsto U l (𝓝 U₀) := by
  have hderiv (n) (hn : n ≤ k) (v : Fin n → E) (i : ι) :=
    (hasWeakIteratedLineDerivOn_sobolevGraphIteratedLineDerivL hn v (U i)).sub
      (hasWeakIteratedLineDerivOn_sobolevGraphIteratedLineDerivL hn v U₀)
  simp_rw [tendsto_sobolevGraph_iff_sobolevGraphIteratedLineDerivL,
    Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  refine forall₃_congr fun n hn v => ⟨fun ⟨w, hw, hw0⟩ => ?_, fun h => ⟨_, .of_forall
    (hderiv n hn v), h⟩⟩
  exact hw0.congr' (hw.mono fun i hi => eLpNorm_congr_ae (hi.ae_eq (hderiv n hn v i)))

end FiniteDimensional

end TauCeti
