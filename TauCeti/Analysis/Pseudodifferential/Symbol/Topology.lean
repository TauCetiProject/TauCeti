/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Algebra.UniformFilterBasis
public import Mathlib.Topology.Sets.Compacts
public import TauCeti.Analysis.Normed.Module.Seminorm.WeightedSup
public import TauCeti.Analysis.Pseudodifferential.Symbol.Map
import TauCeti.Analysis.Calculus.CoordinateDeriv.Locality
import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# The topology of the symbol classes `S^m_{1,0}`

For a compact set `K` of positions and words `α`, `β` of coordinate indices, the seminorm
`TauCeti.Symbol.seminorm K α β a` of a symbol `a` of order `m` is the best constant `C` in the
estimate

`‖∂_x^α ∂_ξ^β a(x, ξ)‖ ≤ C ⟨ξ⟩^(m - |β|)` for `x ∈ K` and all `ξ`,

which the definition of `TauCeti.Symbol` asserts to be finite. These seminorms make
`TauCeti.Symbol n V W m` a locally convex topological vector space over `ℂ`; it is Hausdorff and,
since the closed balls of integer radius already define the same topology
(`TauCeti.Symbol.withSeminorms_closedBall`), first countable. Convergence in this topology is
convergence of all mixed derivatives, uniformly for positions in compact sets after division by
the weight `⟨ξ⟩^(m - |β|)`. Continuity of a parameter family `t ↦ a_t` of symbols, as used for
continuous symbol homotopies and parametric asymptotic sums, is continuity into this space.

The main results are:

* `TauCeti.Symbol.le_seminorm`, `TauCeti.Symbol.seminorm_le_iff`: the seminorm is the best
  constant of the estimate;
* `TauCeti.Symbol.withSeminorms`: the topology on `TauCeti.Symbol n V W m` is the one induced by
  the family `TauCeti.Symbol.seminormFamily` of all these seminorms;
* `TauCeti.Symbol.seminorm_le_of_coefficient_eq_zero`: a symbol vanishing at large frequencies
  has, in every order, seminorms bounded by those in its own order;
* `TauCeti.Symbol.continuous_of_coefficient_eq_zero`: hence re-reading the values of a continuous
  linear map, all vanishing at large frequencies, in another order keeps it continuous, and
  `TauCeti.Symbol.continuous_of_coefficient_eq_of_coefficient_eq_zero` does the same for a
  continuous family;
* `TauCeti.Symbol.continuous_inclusion`, `TauCeti.Symbol.continuous_frequencyDeriv`,
  `TauCeti.Symbol.continuous_spatialDeriv`: order inclusions and derivatives are continuous, with
  the exact seminorm identities `TauCeti.Symbol.seminorm_frequencyDeriv` and
  `TauCeti.Symbol.seminorm_spatialDeriv`;
* `TauCeti.Symbol.seminorm_map_le`, `TauCeti.Symbol.continuous_map`: the image `a ↦ a.map Φ`
  under a continuous linear map `Φ` of the coefficients, such as the passage to a scalar entry
  (`TauCeti.Symbol.entryMap`), multiplies each seminorm by at most `C` when `‖Φ T‖ ≤ C ‖T‖`, so it
  is continuous;
* `TauCeti.Symbol.inclusionCLM`, `TauCeti.Symbol.frequencyDerivCLM`,
  `TauCeti.Symbol.spatialDerivCLM`: these operations as continuous linear maps;
* `TauCeti.Symbol.mixedDerivCLM`, `TauCeti.Symbol.continuous_mixedDeriv`,
  `TauCeti.Symbol.continuous_coefficient_apply`: every mixed derivative at a point, and in
  particular the value of the coefficient, is a continuous linear function of the symbol;
* `TauCeti.Symbol.exists_norm_iteratedFDeriv_coefficient_le_seminorm`: the Fréchet
  derivatives of a symbol on a compact set are bounded by a continuous seminorm of the symbol;
* `TauCeti.Symbol.continuous_of_seminorm_sub_le`: a family of symbols is continuous when the
  seminorms of its differences are dominated by seminorms of the differences of a continuous
  family;
* `TauCeti.Symbol.exists_le_sum_seminorm_of_continuous`,
  `TauCeti.Symbol.exists_seminorm_apply_le_sum`: a continuous seminorm on the symbols, and every
  seminorm of a continuous linear map between spaces of symbols, is bounded by a constant times a
  finite sum of the seminorms `p_{K,α,β}`;
* `TauCeti.Symbol.tendsto_inclusion_of_eventually_bound`: symbols of order `m` with eventually
  uniform estimates converge in every larger order `m' > m` once they converge at bounded
  frequencies;
* `TauCeti.Symbol.tendsto_inclusion_of_continuousAt_mixedDeriv`: a parameter family of symbols of
  order `m` with jointly continuous mixed derivatives and locally uniform estimates converges in
  the symbols of every order `m' > m`;
* `TauCeti.Symbol.isUniform_iff_bddAbove_seminorm`: a symbol is uniform exactly when its seminorms
  are bounded independently of the compact set.
* `TauCeti.Symbol.seminorm_comp_le`: the Leibniz estimate bounding the seminorms of a composition
  `b ∘ a` by sums of products of seminorms of `b` and `a`, so that compositions of families with
  uniformly bounded seminorms have uniformly bounded seminorms
  (`TauCeti.Symbol.exists_seminorm_comp_le`), and composition on the left with a fixed symbol
  preserves bounds by finitely many seminorms
  (`TauCeti.Symbol.exists_seminorm_comp_le_sum_seminorm`);
* `TauCeti.Symbol.continuous_comp`: composition of symbols is jointly continuous, so the
  composition of two continuous parameter families is continuous (`Continuous.symbol_comp`);
  with one factor fixed it is a continuous linear map (`TauCeti.Symbol.compLeftCLM`,
  `TauCeti.Symbol.compRightCLM`);
* `TauCeti.Symbol.continuous_smulLeft`: multiplication by a smooth function of the position, the
  composition with a fixed symbol of order `0`, is continuous.

On a nonempty compact set, the constant symbol `T` has seminorm `‖T‖` without derivatives; with
any derivative its seminorms vanish (`TauCeti.Symbol.seminorm_const_nil_nil`,
`TauCeti.Symbol.seminorm_const_eq_zero`). On every compact set its seminorms are at most `‖T‖`
(`TauCeti.Symbol.seminorm_const_le`).

The seminorms are the best constants `Seminorm.weightedSup` of these weighted estimates, as for
Mathlib's seminorms of the Schwartz space (`SchwartzMap.seminorm`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Definition 7.8.1:
  symbol classes with constants depending on a compact set of positions, whose best constants
  are the seminorms used here.
* M. E. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI*, September 2008,
  Lecture I, (1.15).
-/

public section

noncomputable section

open TopologicalSpace (Compacts)

namespace TauCeti

namespace Symbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m m' : ℝ}

section Seminorm

/-- The mixed derivative `a ↦ ∂_x^α ∂_ξ^β a(x, ξ)` at a fixed point, as a linear map. -/
private def mixedDerivLinearMap (α β : List (Fin n)) (x ξ : CoordinateSpace n) :
    Symbol n V W m →ₗ[ℂ] V →L[ℂ] W where
  toFun a := mixedDeriv α β a.coefficient x ξ
  map_add' a b := mixedDeriv_add a.contDiff_coefficient b.contDiff_coefficient α β x ξ
  map_smul' c _ := mixedDeriv_const_smul c α β x ξ

/-- The seminorm `p_{K,α,β}` on the symbols of order `m`: the best constant `C` in the estimate
`‖∂_x^α ∂_ξ^β a(x, ξ)‖ ≤ C ⟨ξ⟩^(m - |β|)` for all positions `x ∈ K` and all frequencies `ξ`,
where `⟨ξ⟩^t = (1 + ‖ξ‖²)^(t/2)`. -/
protected def seminorm (K : Compacts (CoordinateSpace n)) (α β : List (Fin n)) :
    Seminorm ℂ (Symbol n V W m) :=
  Seminorm.weightedSup (fun i : K × CoordinateSpace n => mixedDerivLinearMap α β i.1 i.2)
    (fun i => (1 + ‖i.2‖ ^ 2) ^ ((m - β.length) / 2)) (fun i => rpow_weight_pos i.2 _)

/-- Every symbol satisfies the weighted estimates defining `Symbol.seminorm K α β`. -/
private theorem exists_bound_mixedDerivLinearMap (K : Compacts (CoordinateSpace n))
    (α β : List (Fin n)) (a : Symbol n V W m) :
    ∃ C, ∀ i : K × CoordinateSpace n,
      ‖mixedDerivLinearMap α β i.1 i.2 a‖ ≤ C * (1 + ‖i.2‖ ^ 2) ^ ((m - β.length) / 2) :=
  let ⟨C, _, h⟩ := a.exists_bound K K.isCompact α β; ⟨C, fun i => h i.1 i.1.property i.2⟩

/-- The seminorm `p_{K,α,β}(a)` bounds `‖∂_x^α ∂_ξ^β a(x, ξ)‖ / ⟨ξ⟩^(m - |β|)` for `x ∈ K`. -/
theorem le_seminorm (K : Compacts (CoordinateSpace n)) (α β : List (Fin n))
    (a : Symbol n V W m) {x : CoordinateSpace n} (hx : x ∈ K) (ξ : CoordinateSpace n) :
    ‖mixedDeriv α β a.coefficient x ξ‖ ≤
      Symbol.seminorm K α β a * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) :=
  Seminorm.norm_le_weightedSup (fun i : K × CoordinateSpace n => mixedDerivLinearMap α β i.1 i.2)
    _ _ (exists_bound_mixedDerivLinearMap K α β) a (⟨x, hx⟩, ξ)

/-- A constant in the estimate of `∂_x^α ∂_ξ^β a` on `K` bounds the seminorm `p_{K,α,β}(a)`. -/
theorem seminorm_le_bound (K : Compacts (CoordinateSpace n)) (α β : List (Fin n))
    (a : Symbol n V W m) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β a.coefficient x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)) :
    Symbol.seminorm K α β a ≤ C :=
  Seminorm.weightedSup_le _ _ _ hC fun i => h i.1 i.1.property i.2

/-- The seminorm `p_{K,α,β}(a)` is at most `C ≥ 0` exactly when `C` is a constant in the estimate
of `∂_x^α ∂_ξ^β a` on `K`. -/
theorem seminorm_le_iff {K : Compacts (CoordinateSpace n)} {α β : List (Fin n)}
    {a : Symbol n V W m} {C : ℝ} (hC : 0 ≤ C) :
    Symbol.seminorm K α β a ≤ C ↔ ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β a.coefficient x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
  refine ⟨fun h x hx ξ => (le_seminorm K α β a hx ξ).trans ?_, seminorm_le_bound K α β a hC⟩
  exact mul_le_mul_of_nonneg_right h (rpow_weight_pos ξ _).le

/-- The seminorm `p_{K,[],[]}(a)` bounds `‖a(x, ξ)‖ / ⟨ξ⟩^m` for `x ∈ K`. -/
theorem norm_coefficient_le_seminorm (K : Compacts (CoordinateSpace n)) (a : Symbol n V W m)
    {x : CoordinateSpace n} (hx : x ∈ K) (ξ : CoordinateSpace n) :
    ‖a.coefficient (x, ξ)‖ ≤ Symbol.seminorm K [] [] a * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
  simpa using le_seminorm K [] [] a hx ξ

/-- The seminorms are monotone in the compact set. -/
theorem seminorm_mono {K L : Compacts (CoordinateSpace n)} (hKL : K ≤ L) (α β : List (Fin n))
    (a : Symbol n V W m) : Symbol.seminorm K α β a ≤ Symbol.seminorm L α β a :=
  seminorm_le_bound K α β a (apply_nonneg _ _) fun _ hx ξ => le_seminorm L α β a (hKL hx) ξ

/-- Viewing a symbol of order `m` as one of order `m' ≥ m` does not increase its seminorms. -/
theorem seminorm_inclusion_le (h : m ≤ m') (K : Compacts (CoordinateSpace n))
    (α β : List (Fin n)) (a : Symbol n V W m) :
    Symbol.seminorm K α β (inclusion h a) ≤ Symbol.seminorm K α β a := by
  refine seminorm_le_bound K α β _ (apply_nonneg _ _) fun x hx ξ => ?_
  rw [coefficient_inclusion]
  refine (le_seminorm K α β a hx ξ).trans (mul_le_mul_of_nonneg_left ?_ (apply_nonneg _ _))
  exact rpow_weight_le_rpow_weight ξ (by linarith)

variable {V' W' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V'] [NormedAddCommGroup W']
  [NormedSpace ℂ W'] in
/-- If a continuous linear map `Φ` of the coefficient spaces satisfies `‖Φ T‖ ≤ C ‖T‖`, the
seminorms of the image `a.map Φ` of a symbol are at most `C` times those of `a`. -/
theorem seminorm_map_le {Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')} {C : ℝ} (hC : 0 ≤ C)
    (hΦ : ∀ T, ‖Φ T‖ ≤ C * ‖T‖) (K : Compacts (CoordinateSpace n)) (α β : List (Fin n))
    (a : Symbol n V W m) :
    Symbol.seminorm K α β (a.map Φ) ≤ C * Symbol.seminorm K α β a := by
  refine seminorm_le_bound K α β _ (mul_nonneg hC (apply_nonneg _ _)) fun x hx ξ ↦ ?_
  rw [mixedDeriv_map, mul_assoc]
  exact (hΦ _).trans (mul_le_mul_of_nonneg_left (le_seminorm K α β a hx ξ) hC)

/-- If two families of symbols have uniformly bounded seminorms, so does their difference, taken
at the order of the first. -/
theorem bddAbove_seminorm_sub_inclusion {ι : Type*} (h : m ≤ m') {f : ι → Symbol n V W m'}
    {g : ι → Symbol n V W m} {K : Compacts (CoordinateSpace n)} {α β : List (Fin n)}
    (hf : BddAbove (Set.range fun i ↦ Symbol.seminorm K α β (f i)))
    (hg : BddAbove (Set.range fun i ↦ Symbol.seminorm K α β (g i))) :
    BddAbove (Set.range fun i ↦ Symbol.seminorm K α β (f i - inclusion h (g i))) := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨M', hM'⟩ := hg
  refine ⟨M + M', ?_⟩
  rintro _ ⟨i, rfl⟩
  exact (map_sub_le_add _ _ _).trans (add_le_add (hM ⟨i, rfl⟩)
    ((seminorm_inclusion_le _ _ _ _ _).trans (hM' ⟨i, rfl⟩)))

/-- **Seminorms of a symbol of bounded frequency support.** If the coefficient of a symbol `a` of
order `m` vanishes at all frequencies of norm at least `R`, then the same coefficient, as a
symbol `b` of any order `m'`, has seminorms `p_{K,α,β}(b) ≤ ⟨R⟩ ^ max (m - m') 0 p_{K,α,β}(a)`. -/
theorem seminorm_le_of_coefficient_eq_zero {a : Symbol n V W m} {b : Symbol n V W m'}
    (hab : b.coefficient = a.coefficient) {R : ℝ}
    (ha : ∀ x ξ, R ≤ ‖ξ‖ → a.coefficient (x, ξ) = 0) (K : Compacts (CoordinateSpace n))
    (α β : List (Fin n)) :
    Symbol.seminorm K α β b ≤ (1 + R ^ 2) ^ (max (m - m') 0 / 2) * Symbol.seminorm K α β a := by
  refine seminorm_le_bound K α β b (by positivity) fun x hx ξ => ?_
  rw [hab]
  rcases lt_or_ge R ‖ξ‖ with hξ | hξ
  · -- Beyond the radius `R` the coefficient vanishes near `(x, ξ)`, and so do its derivatives.
    have h0 : a.coefficient =ᶠ[nhds (x, ξ)] 0 := by
      have hU : IsOpen {p : CoordinateSpace n × CoordinateSpace n | R < ‖p.2‖} :=
        isOpen_lt continuous_const (continuous_norm.comp continuous_snd)
      filter_upwards [hU.mem_nhds hξ] with p hp
      exact ha p.1 p.2 hp.le
    rw [h0.mixedDeriv_eq, mixedDeriv_zero, norm_zero]
    positivity
  · -- Within the radius `R` the weights of orders `m` and `m'` differ by at most `⟨R⟩ ^ (m - m')`.
    have hw : (1 + ‖ξ‖ ^ 2) ^ ((m - m') / 2) ≤ (1 + R ^ 2) ^ (max (m - m') 0 / 2) :=
      (rpow_weight_le_rpow_weight ξ (le_max_left _ _)).trans <|
        Real.rpow_le_rpow (by positivity) (by gcongr) (by positivity)
    calc ‖mixedDeriv α β a.coefficient x ξ‖
        ≤ Symbol.seminorm K α β a * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) :=
          le_seminorm K α β a hx ξ
      _ = Symbol.seminorm K α β a * ((1 + ‖ξ‖ ^ 2) ^ ((m - m') / 2) *
          (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2)) := by
          rw [← Real.rpow_add (by positivity)]
          ring_nf
      _ ≤ Symbol.seminorm K α β a * ((1 + R ^ 2) ^ (max (m - m') 0 / 2) *
          (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2)) := by
          gcongr
      _ = _ := by ring

/-- The seminorms of the frequency derivative `∂_{ξ_j} a` are seminorms of `a` with one more
frequency derivative. -/
@[simp]
theorem seminorm_frequencyDeriv (j : Fin n) (K : Compacts (CoordinateSpace n))
    (α β : List (Fin n)) (a : Symbol n V W m) :
    Symbol.seminorm K α β (frequencyDeriv j a) = Symbol.seminorm K α (β ++ [j]) a := by
  refine le_antisymm (seminorm_le_bound K α β _ (apply_nonneg _ _) fun x hx ξ => ?_)
    (seminorm_le_bound K α _ a (apply_nonneg _ _) fun x hx ξ => ?_)
  · rw [mixedDeriv_frequencyDeriv, order_sub_one_sub_length m β j]
    exact le_seminorm K α (β ++ [j]) a hx ξ
  · rw [← mixedDeriv_frequencyDeriv, ← order_sub_one_sub_length m β j]
    exact le_seminorm K α β (frequencyDeriv j a) hx ξ

/-- The seminorms of the spatial derivative `∂_{x_j} a` are seminorms of `a` with one more
position derivative. -/
@[simp]
theorem seminorm_spatialDeriv (j : Fin n) (K : Compacts (CoordinateSpace n))
    (α β : List (Fin n)) (a : Symbol n V W m) :
    Symbol.seminorm K α β (spatialDeriv j a) = Symbol.seminorm K (α ++ [j]) β a := by
  refine le_antisymm (seminorm_le_bound K α β _ (apply_nonneg _ _) fun x hx ξ => ?_)
    (seminorm_le_bound K _ β a (apply_nonneg _ _) fun x hx ξ => ?_)
  · rw [mixedDeriv_spatialDeriv]
    exact le_seminorm K (α ++ [j]) β a hx ξ
  · rw [← mixedDeriv_spatialDeriv]
    exact le_seminorm K α β (spatialDeriv j a) hx ξ

/-- On a nonempty compact set, the constant symbol `T` has seminorm `‖T‖` without derivatives. -/
@[simp]
theorem seminorm_const_nil_nil {K : Compacts (CoordinateSpace n)}
    (hK : (K : Set (CoordinateSpace n)).Nonempty)
    (T : V →L[ℂ] W) : Symbol.seminorm K [] [] (const T : Symbol n V W 0) = ‖T‖ := by
  obtain ⟨x, hx⟩ := hK
  refine le_antisymm (seminorm_le_bound K [] [] _ (norm_nonneg T) fun y _ ξ => by simp) ?_
  simpa using norm_coefficient_le_seminorm K (const T : Symbol n V W 0) hx 0

/-- Every seminorm of the constant symbol `T` involving a derivative vanishes. -/
@[simp]
theorem seminorm_const_eq_zero {α β : List (Fin n)} (h : α ≠ [] ∨ β ≠ [])
    (K : Compacts (CoordinateSpace n)) (T : V →L[ℂ] W) :
    Symbol.seminorm K α β (const T : Symbol n V W 0) = 0 := by
  refine le_antisymm (seminorm_le_bound K α β _ le_rfl fun x _ ξ => ?_) (apply_nonneg _ _)
  have hc : (const T : Symbol n V W 0).coefficient =
      fun p => (fun _ : CoordinateSpace n => T) p.1 :=
    funext (coefficient_const T)
  have hd : mixedDeriv α β (const T : Symbol n V W 0).coefficient x ξ = 0 := by
    rw [hc]
    rcases eq_or_ne β [] with rfl | hβ
    · rw [mixedDeriv_nil_comp_fst (fun _ : CoordinateSpace n => T),
        coordinateDeriv_const T (h.resolve_right (by simp)), Pi.zero_apply]
    · exact mixedDeriv_comp_fst (fun _ : CoordinateSpace n => T) α hβ x ξ
  rw [hd, norm_zero, zero_mul]

/-- Every seminorm of the constant symbol `T` is at most `‖T‖`. -/
theorem seminorm_const_le (K : Compacts (CoordinateSpace n)) (α β : List (Fin n))
    (T : V →L[ℂ] W) : Symbol.seminorm K α β (const T : Symbol n V W 0) ≤ ‖T‖ := by
  by_cases h : α = [] ∧ β = []
  · obtain ⟨rfl, rfl⟩ := h
    exact seminorm_le_bound K [] [] _ (norm_nonneg T) fun y _ ξ => by simp
  · rw [seminorm_const_eq_zero (not_and_or.1 h)]
    exact norm_nonneg T

/-- A symbol satisfies its estimates uniformly in the position exactly when each of its
seminorms `p_{K,α,β}` is bounded independently of the compact set `K`. -/
theorem isUniform_iff_bddAbove_seminorm {a : Symbol n V W m} :
    a.IsUniform ↔ ∀ α β : List (Fin n), BddAbove (Set.range fun K => Symbol.seminorm K α β a) := by
  refine ⟨fun h α β => ?_, fun h => isUniform_iff.2 fun α β => ?_⟩
  · obtain ⟨C, hC, hCa⟩ := isUniform_iff.1 h α β
    exact ⟨C, Set.forall_mem_range.2 fun K =>
      seminorm_le_bound K α β a hC fun x _ ξ => hCa x ξ⟩
  · obtain ⟨C, hC⟩ := h α β
    refine ⟨max C 0, le_max_right _ _, fun x ξ => (le_seminorm {x} α β a rfl ξ).trans ?_⟩
    refine mul_le_mul_of_nonneg_right ((hC ⟨{x}, rfl⟩).trans (le_max_left _ _)) ?_
    exact (rpow_weight_pos ξ _).le

end Seminorm

section Topology

variable (n V W m) in
/-- The family of all seminorms `p_{K,α,β}` on the symbols of order `m`, indexed by the compact
sets `K` of positions and the words `α`, `β` of coordinate indices. -/
def seminormFamily :
    SeminormFamily ℂ (Symbol n V W m)
      (Compacts (CoordinateSpace n) × List (Fin n) × List (Fin n)) :=
  fun i => Symbol.seminorm i.1 i.2.1 i.2.2

@[simp]
theorem seminormFamily_apply (K : Compacts (CoordinateSpace n)) (α β : List (Fin n)) :
    seminormFamily n V W m (K, α, β) = Symbol.seminorm K α β := (rfl)

/-- The topology of the symbol class: the locally convex topology of the seminorms
`p_{K,α,β}`. -/
instance instTopologicalSpace : TopologicalSpace (Symbol n V W m) :=
  (seminormFamily n V W m).moduleFilterBasis.topology'

/-- The topology of the symbol class is induced by the seminorms `p_{K,α,β}`. -/
theorem withSeminorms : WithSeminorms (seminormFamily n V W m) :=
  ⟨rfl⟩

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (Symbol n V W m) :=
  (seminormFamily n V W m).addGroupFilterBasis.isTopologicalAddGroup

instance instContinuousSMul : ContinuousSMul ℂ (Symbol n V W m) :=
  withSeminorms.continuousSMul

instance instUniformSpace : UniformSpace (Symbol n V W m) :=
  fast_instance% (seminormFamily n V W m).addGroupFilterBasis.uniformSpace

instance instIsUniformAddGroup : IsUniformAddGroup (Symbol n V W m) :=
  (seminormFamily n V W m).addGroupFilterBasis.isUniformAddGroup

instance instPolynormableSpace : PolynormableSpace ℂ (Symbol n V W m) :=
  withSeminorms.toPolynormableSpace

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (Symbol n V W m) :=
  withSeminorms.toLocallyConvexSpace

/-- The symbol class is T1, hence Hausdorff: the seminorms `p_{K,α,β}` separate symbols. -/
instance instT1Space : T1Space (Symbol n V W m) := by
  refine withSeminorms.T1_of_separating fun a ha => ?_
  obtain ⟨⟨x, ξ⟩, hxξ⟩ : ∃ p, a.coefficient p ≠ 0 := by
    by_contra! h
    exact ha (Symbol.ext (funext h))
  refine ⟨({x}, [], []), fun h0 => hxξ (norm_le_zero_iff.1 ?_)⟩
  have h := norm_coefficient_le_seminorm {x} a rfl ξ
  rwa [← seminormFamily_apply, h0, zero_mul] at h

/-- The seminorms over the closed balls `closedBall 0 k` of natural radius `k` already induce the
topology of the symbol class. -/
theorem withSeminorms_closedBall :
    WithSeminorms fun i : ℕ × List (Fin n) × List (Fin n) =>
      (Symbol.seminorm ⟨Metric.closedBall 0 i.1, isCompact_closedBall 0 i.1⟩ i.2.1 i.2.2 :
        Seminorm ℂ (Symbol n V W m)) := by
  refine withSeminorms.congr (fun ⟨k, α, β⟩ => ⟨{(⟨_, isCompact_closedBall 0 k⟩, α, β)}, 1,
    by simp⟩) fun ⟨K, α, β⟩ => ?_
  obtain ⟨r, hr⟩ := K.isCompact.isBounded.subset_closedBall 0
  refine ⟨{(⌈r⌉₊, α, β)}, 1, fun a => ?_⟩
  simp only [Finset.sup_singleton, one_smul, Seminorm.comp_id, seminormFamily_apply]
  exact seminorm_mono (hr.trans (Metric.closedBall_subset_closedBall (Nat.le_ceil r))) α β a

instance instFirstCountableTopology : FirstCountableTopology (Symbol n V W m) :=
  withSeminorms_closedBall.firstCountableTopology

/-- Order inclusions are continuous. -/
theorem continuous_inclusion (h : m ≤ m') :
    Continuous (inclusion (n := n) (V := V) (W := W) h) :=
  WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms _
    fun ⟨K, α, β⟩ => ⟨{(K, α, β)}, 1, fun a => by
      simpa using seminorm_inclusion_le h K α β a⟩

/-- The order inclusion `inclusion h` as a continuous linear map. -/
def inclusionCLM (h : m ≤ m') : Symbol n V W m →L[ℂ] Symbol n V W m' where
  toLinearMap := inclusion h
  cont := continuous_inclusion h

@[simp]
theorem inclusionCLM_apply (h : m ≤ m') (a : Symbol n V W m) :
    inclusionCLM h a = inclusion h a := (rfl)

open Filter in
/-- The image `a ↦ a.map Φ` of symbols under a continuous linear map of the coefficients is
continuous for the topology of the symbol class. -/
@[fun_prop]
theorem continuous_map {V' W' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
    [NormedAddCommGroup W'] [NormedSpace ℂ W'] (Φ : (V →L[ℂ] W) →L[ℝ] (V' →L[ℂ] W')) :
    Continuous (map (n := n) (m := m) Φ) := by
  refine continuous_iff_continuousAt.2 fun a₀ ↦ ?_
  rw [ContinuousAt, withSeminorms.tendsto_nhds _ _]
  rintro ⟨K, α, β⟩ ε hε
  have h := (withSeminorms.tendsto_nhds id a₀).1 tendsto_id (K, α, β) (ε / (‖Φ‖ + 1))
    (by positivity)
  filter_upwards [h] with a ha
  simp only [seminormFamily_apply, id] at ha ⊢
  rw [← Symbol.map_sub]
  calc Symbol.seminorm K α β ((a - a₀).map Φ) ≤ ‖Φ‖ * Symbol.seminorm K α β (a - a₀) :=
        seminorm_map_le (norm_nonneg Φ) Φ.le_opNorm K α β _
    _ ≤ (‖Φ‖ + 1) * Symbol.seminorm K α β (a - a₀) := by
        gcongr
        linarith
    _ < ε := by
        rwa [lt_div_iff₀' (by positivity)] at ha

/-- Frequency derivatives are continuous. -/
theorem continuous_frequencyDeriv (j : Fin n) :
    Continuous (frequencyDeriv (n := n) (V := V) (W := W) (m := m) j) :=
  WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms _
    fun ⟨K, α, β⟩ => ⟨{(K, α, β ++ [j])}, 1, fun a => by simp⟩

/-- The frequency derivative `frequencyDeriv j` as a continuous linear map. -/
def frequencyDerivCLM (j : Fin n) : Symbol n V W m →L[ℂ] Symbol n V W (m - 1) where
  toLinearMap := frequencyDeriv j
  cont := continuous_frequencyDeriv j

@[simp]
theorem frequencyDerivCLM_apply (j : Fin n) (a : Symbol n V W m) :
    frequencyDerivCLM j a = frequencyDeriv j a := (rfl)

/-- Spatial derivatives are continuous. -/
theorem continuous_spatialDeriv (j : Fin n) :
    Continuous (spatialDeriv (n := n) (V := V) (W := W) (m := m) j) :=
  WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms _
    fun ⟨K, α, β⟩ => ⟨{(K, α ++ [j], β)}, 1, fun a => by simp⟩

/-- The spatial derivative `spatialDeriv j` as a continuous linear map. -/
def spatialDerivCLM (j : Fin n) : Symbol n V W m →L[ℂ] Symbol n V W m where
  toLinearMap := spatialDeriv j
  cont := continuous_spatialDeriv j

@[simp]
theorem spatialDerivCLM_apply (j : Fin n) (a : Symbol n V W m) :
    spatialDerivCLM j a = spatialDeriv j a := (rfl)

variable (n V W m) in
/-- The mixed derivative `a ↦ ∂_x^α ∂_ξ^β a(x, ξ)` at a fixed point, as a continuous linear map
on the symbols of order `m`; in particular the value `a ↦ a(x, ξ)` for `α = β = []`. -/
def mixedDerivCLM (α β : List (Fin n)) (x ξ : CoordinateSpace n) :
    Symbol n V W m →L[ℂ] V →L[ℂ] W :=
  { toLinearMap := mixedDerivLinearMap α β x ξ
    cont := WithSeminorms.continuous_of_isBounded withSeminorms (norm_withSeminorms ℂ _) _
      (Seminorm.IsBounded.of_real fun _ => ⟨{({x}, α, β)},
        (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2), fun a => by
          simpa [mixedDerivLinearMap, mul_comm] using le_seminorm {x} α β a rfl ξ⟩) }

@[simp]
theorem mixedDerivCLM_apply (α β : List (Fin n)) (x ξ : CoordinateSpace n) (a : Symbol n V W m) :
    mixedDerivCLM n V W m α β x ξ a = mixedDeriv α β a.coefficient x ξ := (rfl)

/-- Every mixed derivative `∂_x^α ∂_ξ^β a(x, ξ)` at a fixed point is a continuous function of the
symbol `a`; in particular so is the value `a(x, ξ)`. -/
theorem continuous_mixedDeriv (α β : List (Fin n)) (x ξ : CoordinateSpace n) :
    Continuous fun a : Symbol n V W m => mixedDeriv α β a.coefficient x ξ :=
  (mixedDerivCLM n V W m α β x ξ).continuous

/-- The value `a(x, ξ)` of the coefficient at a fixed point is a continuous function of the symbol
`a`. -/
theorem continuous_coefficient_apply (q : CoordinateSpace n × CoordinateSpace n) :
    Continuous fun a : Symbol n V W m ↦ a.coefficient q :=
  (continuous_mixedDeriv [] [] q.1 q.2).congr fun a ↦ mixedDeriv_nil_nil a.coefficient q.1 q.2

/-- **Seminorms bound the derivatives on compact sets.** For a compact set `K` of positions and
frequencies, a continuous seminorm on the symbols of order `m` bounds the Fréchet derivative of
order `k` of every symbol at every point of `K`. -/
theorem exists_norm_iteratedFDeriv_coefficient_le_seminorm
    {K : Set (CoordinateSpace n × CoordinateSpace n)} (hK : IsCompact K) (k : ℕ) :
    ∃ q : Seminorm ℂ (Symbol n V W m), Continuous q ∧
      ∀ a, ∀ p ∈ K, ‖iteratedFDeriv ℝ k a.coefficient p‖ ≤ q a := by
  let L : Compacts (CoordinateSpace n) := ⟨Prod.fst '' K, hK.image continuous_fst⟩
  let α (w : Fin k → Fin n ⊕ Fin n) := (List.ofFn w).filterMap Sum.getLeft?
  let β (w : Fin k → Fin n ⊕ Fin n) := (List.ofFn w).filterMap Sum.getRight?
  -- The weight of each mixed derivative of order `k` is continuous.
  have hcont (w) : Continuous fun p : CoordinateSpace n × CoordinateSpace n ↦
      (1 + ‖p.2‖ ^ 2) ^ ((m - (β w).length) / 2) :=
    (continuous_const.add (continuous_snd.norm.pow 2)).rpow_const
      fun p ↦ Or.inl (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖p.2‖)).ne'
  obtain ⟨q, hqc, hq⟩ := Seminorm.exists_continuous_sum_mul_le (E := Symbol n V W m)
    (fun w ↦ withSeminorms.continuous_seminorm (L, α w, β w)) hK fun w ↦ (hcont w).continuousOn
  exact ⟨q, hqc, fun a p hp ↦ (norm_iteratedFDeriv_le_sum_mixedDeriv
    (a.contDiff_coefficient.of_le (by exact_mod_cast le_top)) p).trans
      ((Finset.sum_le_sum fun w _ ↦ le_seminorm L (α w) (β w) a ⟨p, hp, rfl⟩ p.2).trans
        (hq a p hp))⟩

/-- **Continuity in a different order.** A family `t ↦ f t` of symbols of order `m'` is continuous
if each `f t` has the coefficient of `g t`, for a continuous family `g` of symbols of order `m`
all vanishing at frequencies of norm at least `R`: for such symbols the seminorms of the two orders
are comparable. -/
theorem continuous_of_coefficient_eq_of_coefficient_eq_zero {X : Type*} [TopologicalSpace X]
    {f : X → Symbol n V W m'} {g : X → Symbol n V W m} (hg : Continuous g)
    (hfg : ∀ t, (f t).coefficient = (g t).coefficient) {R : ℝ}
    (hR : ∀ t x ξ, R ≤ ‖ξ‖ → (g t).coefficient (x, ξ) = 0) : Continuous f :=
  withSeminorms.continuous_of_seminorm_sub_le withSeminorms hg fun ⟨K, α, β⟩ ↦
    ⟨{(K, α, β)}, (1 + R ^ 2) ^ (max (m - m') 0 / 2), fun t t₀ ↦ by
      simpa using seminorm_le_of_coefficient_eq_zero (a := g t - g t₀) (by simp [hfg])
        (fun x ξ hξ ↦ by simp [hR t x ξ hξ, hR t₀ x ξ hξ]) K α β⟩

/-- **Continuity in a different order.** A linear map `g` into the symbols of order `m'` is
continuous if each `g e` has the coefficient of `L e`, for a continuous linear map `L` into the
symbols of order `m` whose values all vanish at frequencies of norm at least `R`. -/
theorem continuous_of_coefficient_eq_zero {E : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] (L : E →L[ℂ] Symbol n V W m)
    (g : E →ₗ[ℂ] Symbol n V W m') (hg : ∀ e, (g e).coefficient = (L e).coefficient) {R : ℝ}
    (hL : ∀ e x ξ, R ≤ ‖ξ‖ → (L e).coefficient (x, ξ) = 0) : Continuous g :=
  continuous_of_coefficient_eq_of_coefficient_eq_zero L.continuous hg hL

/-- A family `t ↦ F t` of symbols is continuous if every seminorm of `F t - F t₀` is at most a
constant times finitely many seminorms on one compact set `K` of `a t - a t₀`, for a continuous
family `a` of symbols. -/
theorem continuous_of_seminorm_sub_le {V' W' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
    [NormedAddCommGroup W'] [NormedSpace ℂ W'] {X : Type*} [TopologicalSpace X]
    {a : X → Symbol n V W m} (ha : Continuous a) (K : Compacts (CoordinateSpace n))
    {F : X → Symbol n V' W' m'}
    (hF : ∀ (L : Compacts (CoordinateSpace n)) (α β : List (Fin n)),
      ∃ (s : Finset (List (Fin n) × List (Fin n))) (C : ℝ), ∀ t t₀,
        Symbol.seminorm L α β (F t - F t₀) ≤
          C * ∑ i ∈ s, Symbol.seminorm K i.1 i.2 (a t - a t₀)) :
    Continuous F :=
  withSeminorms.continuous_of_seminorm_sub_le withSeminorms ha fun ⟨L, α, β⟩ ↦ by
    obtain ⟨s, C, hC⟩ := hF L α β
    exact ⟨s.map ⟨fun i ↦ (K, i.1, i.2), fun i j hij ↦ by simpa [Prod.ext_iff] using hij⟩, C,
      fun t t₀ ↦ by rw [Finset.sum_map]; exact hC t t₀⟩

/-- **Continuous seminorms on symbols are bounded by finitely many symbol seminorms.** A continuous
seminorm `ρ` on the symbols of order `m` is at most a constant times a finite sum of the seminorms
`p_{K,α,β}`. -/
theorem exists_le_sum_seminorm_of_continuous (ρ : Seminorm ℂ (Symbol n V W m)) (hρ : Continuous ρ) :
    ∃ (s : Finset (Compacts (CoordinateSpace n) × List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ a, ρ a ≤ C * ∑ i ∈ s, Symbol.seminorm i.1 i.2.1 i.2.2 a := by
  obtain ⟨s, C, -, h⟩ := Seminorm.bound_sum_of_continuous withSeminorms ρ hρ
  refine ⟨s, C, C.coe_nonneg, fun a ↦ (h a).trans_eq ?_⟩
  rw [smul_apply, NNReal.smul_def, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply]
  exact congrArg _ <| Finset.sum_congr rfl fun ⟨K, α, β⟩ _ ↦ by rw [seminormFamily_apply]

/-- **Continuous linear maps between symbols are bounded.** For a continuous linear map `L` from the
symbols of order `m` to those of order `m'`, every seminorm of `L a` is at most a constant times a
finite sum of seminorms of `a`. -/
theorem exists_seminorm_apply_le_sum {V' W' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
    [NormedAddCommGroup W'] [NormedSpace ℂ W'] (L : Symbol n V W m →L[ℂ] Symbol n V' W' m')
    (K : Compacts (CoordinateSpace n)) (α β : List (Fin n)) :
    ∃ (s : Finset (Compacts (CoordinateSpace n) × List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ a, Symbol.seminorm K α β (L a) ≤ C * ∑ i ∈ s, Symbol.seminorm i.1 i.2.1 i.2.2 a :=
  exists_le_sum_seminorm_of_continuous ((Symbol.seminorm K α β).comp L.toLinearMap) <| by
    rw [Seminorm.coe_comp, ContinuousLinearMap.coe_coe]
    simpa only [seminormFamily_apply] using
      (withSeminorms.continuous_seminorm (K, α, β)).comp L.continuous

open Filter Topology ContDiff in
/-- **Convergence in a larger order.** For `m < m'`, symbols `f i` of order `m` converge to a
symbol `a` of order `m` in the topology of `S^{m'}` when, on each compact set `K` of positions,

* eventually along `l` the derivatives `∂ₓ^α ∂_ξ^β (f i)` satisfy the estimates of order `m` with
  a constant independent of `i`, and
* for each radius `ρ`, eventually along `l` they are `ε ⟨ξ⟩ ^ (m' - |β|)`-close to those of `a`
  for the frequencies `‖ξ‖ ≤ ρ`.

At large frequencies the order gap `m < m'` makes the difference small. -/
theorem tendsto_inclusion_of_eventually_bound (h : m < m') {ι : Type*} {l : Filter ι}
    {f : ι → Symbol n V W m} {a : Symbol n V W m}
    (hbound : ∀ (K : Compacts (CoordinateSpace n)) (α β : List (Fin n)), ∃ C : ℝ,
      ∀ᶠ i in l, ∀ x ∈ K, ∀ ξ : CoordinateSpace n,
        ‖mixedDeriv α β (f i).coefficient x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2))
    (hnear : ∀ (K : Compacts (CoordinateSpace n)) (α β : List (Fin n)) (ρ ε : ℝ), 0 < ε →
      ∀ᶠ i in l, ∀ x ∈ K, ∀ ξ : CoordinateSpace n, ‖ξ‖ ≤ ρ →
        ‖mixedDeriv α β (f i).coefficient x ξ - mixedDeriv α β a.coefficient x ξ‖ ≤
          ε * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2)) :
    Tendsto (fun i ↦ inclusion h.le (f i)) l (𝓝 (inclusion h.le a)) := by
  rw [withSeminorms.tendsto_nhds]
  rintro ⟨K, α, β⟩ ε hε
  rw [seminormFamily_apply]
  obtain ⟨C, hC⟩ := hbound K α β
  set D := max C 0 + Symbol.seminorm K α β a
  -- The factor `D ⟨ξ⟩ ^ (m - m')` tends to `0`.
  have ht : Tendsto (fun ρ : ℝ ↦ D * (1 + ρ ^ 2) ^ ((m - m') / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun ρ : ℝ ↦ 1 + ρ ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
    have h2 := (tendsto_rpow_neg_atTop (y := (m' - m) / 2) (by linarith)).comp h1
    simpa [Function.comp_def, show -((m' - m) / 2) = (m - m') / 2 by ring] using h2.const_mul D
  -- Split the frequencies at a radius `ρ` beyond which the order gap makes both terms small.
  obtain ⟨ρ, hρ⟩ := eventually_atTop.1 (ht.eventually (ge_mem_nhds (half_pos hε)))
  filter_upwards [hC, hnear K α β ρ _ (half_pos hε)] with i hiC hin
  refine (seminorm_le_bound K α β _ (half_pos hε).le fun x hx ξ ↦ ?_).trans_lt (half_lt_self hε)
  rw [coefficient_sub, mixedDeriv_sub (contDiff_coefficient _) (contDiff_coefficient _),
    coefficient_inclusion, coefficient_inclusion]
  rcases le_or_gt ρ ‖ξ‖ with hξ | hξ
  · have hB : 0 < 1 + ‖ξ‖ ^ 2 := by positivity
    calc _ ≤ ‖mixedDeriv α β (f i).coefficient x ξ‖ + ‖mixedDeriv α β a.coefficient x ξ‖ :=
          norm_sub_le _ _
      _ ≤ D * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
          rw [add_mul]
          exact add_le_add ((hiC x hx ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (by positivity))) (le_seminorm K α β a hx ξ)
      _ = D * (1 + ‖ξ‖ ^ 2) ^ ((m - m') / 2) * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) := by
          rw [mul_assoc, ← Real.rpow_add hB]
          ring_nf
      _ ≤ ε / 2 * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) :=
          mul_le_mul_of_nonneg_right (hρ ‖ξ‖ hξ) (by positivity)
  · exact hin x hx ξ hξ.le

section LargerOrder

open Filter Topology

variable {Y : Type*} [TopologicalSpace Y] {b : Y → Symbol n V W m} {y₀ : Y}

/-- **Bounded frequencies.** If a mixed derivative of `b y` is jointly continuous at every point
`(y₀, x, ξ)`, then for `y` near `y₀` it is uniformly close to that of `b y₀` on a compact set of
positions and a ball of frequencies, relative to the weight of any order `m'`. -/
private theorem eventually_norm_mixedDeriv_sub_le_of_norm_le {α β : List (Fin n)}
    (hcont : ∀ q : CoordinateSpace n × CoordinateSpace n,
      ContinuousAt (fun p : Y × (CoordinateSpace n × CoordinateSpace n) ↦
        mixedDeriv α β (b p.1).coefficient p.2.1 p.2.2) (y₀, q))
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 y₀, ∀ x ∈ K, ∀ ξ, ‖ξ‖ ≤ R →
      ‖mixedDeriv α β (b y).coefficient x ξ - mixedDeriv α β (b y₀).coefficient x ξ‖ ≤
        ε * (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2) := by
  -- Divide the jets by the positive continuous weight, and use the tube lemma on the compact set
  -- `K × closedBall 0 R`.
  set w : CoordinateSpace n → ℝ := fun ξ ↦ (1 + ‖ξ‖ ^ 2) ^ ((m' - β.length) / 2)
  have hwpos (ξ : CoordinateSpace n) : 0 < w ξ := rpow_weight_pos ξ _
  have hwc : Continuous w := (continuous_const.add (continuous_norm.pow 2)).rpow_const
    fun ξ ↦ Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2))
  set g : Y × (CoordinateSpace n × CoordinateSpace n) → V →L[ℂ] W :=
    fun p ↦ (w p.2.2)⁻¹ • mixedDeriv α β (b p.1).coefficient p.2.1 p.2.2
  have hgc (q : CoordinateSpace n × CoordinateSpace n) : ContinuousAt g (y₀, q) :=
    ((hwc.comp (continuous_snd.comp continuous_snd)).inv₀
      fun p ↦ (hwpos p.2.2).ne').continuousAt.smul (hcont q)
  have hQ : IsCompact (K ×ˢ Metric.closedBall (0 : CoordinateSpace n) R) :=
    hK.prod (isCompact_closedBall 0 R)
  have hev := hQ.eventually_forall_of_forall_eventually (x₀ := y₀)
    (P := fun y q ↦ dist (g (y, q)) (g (y₀, q)) < ε) fun q _ ↦ by
      have h1 : Tendsto (fun z : Y × (CoordinateSpace n × CoordinateSpace n) ↦
          dist (g (z.1, z.2)) (g (y₀, z.2))) (𝓝 (y₀, q)) (𝓝 0) := by
        simpa using (hgc q).tendsto.dist
          (((hgc q).comp_of_eq ((continuous_const (y := y₀)).prodMk continuous_snd).continuousAt
            rfl).tendsto)
      exact h1.eventually (gt_mem_nhds hε)
  filter_upwards [hev] with y hy x hx ξ hξ
  have hd := hy (x, ξ) ⟨hx, by simpa using hξ⟩
  rw [dist_eq_norm] at hd
  have heq : mixedDeriv α β (b y).coefficient x ξ - mixedDeriv α β (b y₀).coefficient x ξ =
      w ξ • (g (y, (x, ξ)) - g (y₀, (x, ξ))) := by
    simp only [g, ← smul_sub, smul_smul, mul_inv_cancel₀ (hwpos ξ).ne', one_smul]
  rw [heq, norm_smul, Real.norm_of_nonneg (hwpos ξ).le, mul_comm]
  exact mul_le_mul_of_nonneg_right hd.le (hwpos ξ).le

/-- **Convergence in larger orders.** Let `b y` be symbols of order `m` depending on a parameter
`y`. If every mixed derivative is jointly continuous in `y` and `(x, ξ)` at each point `(y₀, x, ξ)`,
and the estimates of order `m` on each compact set of positions hold with one constant for all `y`
near `y₀`, then `b y → b y₀` in the symbols of every order `m' > m`. At large frequencies the
difference has order `m`, so it is small relative to `⟨ξ⟩ ^ m'`; at bounded frequencies the mixed
derivatives are uniformly continuous on compact sets. The convergence may fail in order `m`. -/
theorem tendsto_inclusion_of_continuousAt_mixedDeriv (h : m < m')
    (hcont : ∀ (α β : List (Fin n)) (q : CoordinateSpace n × CoordinateSpace n),
      ContinuousAt (fun p : Y × (CoordinateSpace n × CoordinateSpace n) ↦
        mixedDeriv α β (b p.1).coefficient p.2.1 p.2.2) (y₀, q))
    (hbound : ∀ (K : Compacts (CoordinateSpace n)) (α β : List (Fin n)), ∃ C : ℝ,
      ∀ᶠ y in 𝓝 y₀, ∀ x ∈ K, ∀ ξ : CoordinateSpace n,
        ‖mixedDeriv α β (b y).coefficient x ξ‖ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)) :
    Tendsto (fun y ↦ inclusion h.le (b y)) (𝓝 y₀) (𝓝 (inclusion h.le (b y₀))) :=
  tendsto_inclusion_of_eventually_bound h hbound fun K α β ρ _ hε ↦
    eventually_norm_mixedDeriv_sub_le_of_norm_le (hcont α β) K.isCompact ρ hε

end LargerOrder

end Topology

section Comp

open Filter Topology

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]

/-- The Leibniz estimate for the seminorms of a composition: `p_{K,α,β}(b ∘ a)` is at most the sum,
over the splittings of `α` and `β` into complementary subwords, of the products
`p_{K,α₁,β₁}(b) p_{K,α₂,β₂}(a)`. -/
theorem seminorm_comp_le (K : Compacts (CoordinateSpace n)) (α β : List (Fin n))
    (b : Symbol n W U m') (a : Symbol n V W m) :
    Symbol.seminorm K α β (b.comp a) ≤
      (β.sublists'.revzip.map fun t => (α.sublists'.revzip.map fun s =>
        Symbol.seminorm K s.1 t.1 b * Symbol.seminorm K s.2 t.2 a).sum).sum := by
  refine seminorm_le_bound K α β _ (List.sum_nonneg fun _ h => ?_) fun x hx ξ => ?_
  · obtain ⟨t, -, rfl⟩ := List.mem_map.1 h
    exact List.sum_nonneg fun _ h' => by
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 h'
      exact mul_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
  · have hc : (b.comp a).coefficient = fun p => (b.coefficient p).comp (a.coefficient p) :=
      funext (coefficient_comp b a)
    rw [hc]
    exact norm_mixedDeriv_comp_le b.contDiff_coefficient a.contDiff_coefficient
      (fun s t => le_seminorm K s t b hx ξ) (fun s t => le_seminorm K s t a hx ξ) α β

/-- Seminorm bounds, uniform in the index, for the compositions `b i ∘ a i` of two families of
symbols with uniformly bounded seminorms, by the Leibniz estimate `seminorm_comp_le`. -/
theorem exists_seminorm_comp_le {ι : Type*} (K : Compacts (CoordinateSpace n))
    {b : ι → Symbol n W U m'} {a : ι → Symbol n V W m}
    (hb : ∀ α β : List (Fin n), ∃ C, ∀ i, Symbol.seminorm K α β (b i) ≤ C)
    (ha : ∀ α β : List (Fin n), ∃ C, ∀ i, Symbol.seminorm K α β (a i) ≤ C)
    (α β : List (Fin n)) :
    ∃ C, ∀ i, Symbol.seminorm K α β ((b i).comp (a i)) ≤ C := by
  choose Cb hCb using hb
  choose Ca hCa using ha
  refine ⟨(β.sublists'.revzip.map fun t => (α.sublists'.revzip.map fun s =>
    Cb s.1 t.1 * Ca s.2 t.2).sum).sum, fun i => (seminorm_comp_le K α β _ _).trans ?_⟩
  refine List.sum_le_sum fun t _ => List.sum_le_sum fun s _ => ?_
  exact mul_le_mul (hCb _ _ i) (hCa _ _ i) (apply_nonneg _ _)
    ((apply_nonneg _ _).trans (hCb _ _ i))

/-- A finite sum `∑ₑ cₑ Gₑ(i)` with nonnegative coefficients, over a list of indices `e`, of
quantities `Gₑ(i)` each of which is at most a constant times finitely many seminorms on `K` of the
symbols `a i`, uniformly in `i`, is itself at most a constant times finitely many seminorms on `K`
of `a i`, uniformly in `i`. -/
theorem exists_listSum_le_sum_seminorm {ι κ E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {m₀ : ℝ} (K : Compacts (CoordinateSpace n))
    (a : ι → Symbol n E F m₀) (l : List κ) (c : κ → ℝ) (hc : ∀ e ∈ l, 0 ≤ c e) (G : κ → ι → ℝ)
    (hG : ∀ e ∈ l, ∃ (s : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ i, G e i ≤ C * ∑ j ∈ s, Symbol.seminorm K j.1 j.2 (a i)) :
    ∃ (s : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ i, (l.map fun e ↦ c e * G e i).sum ≤ C * ∑ j ∈ s, Symbol.seminorm K j.1 j.2 (a i) := by
  classical
  induction l with
  | nil => exact ⟨∅, 0, le_rfl, fun i ↦ by simp⟩
  | cons e l ih =>
    obtain ⟨s, C, hC0, hC⟩ := hG e List.mem_cons_self
    obtain ⟨t, D, hD0, hD⟩ := ih (fun e' he' ↦ hc e' (List.mem_cons_of_mem e he'))
      fun e' he' ↦ hG e' (List.mem_cons_of_mem e he')
    have hce := hc e List.mem_cons_self
    refine ⟨s ∪ t, c e * C + D, add_nonneg (mul_nonneg hce hC0) hD0, fun i ↦ ?_⟩
    have hs : ∑ j ∈ s, Symbol.seminorm K j.1 j.2 (a i) ≤
        ∑ j ∈ s ∪ t, Symbol.seminorm K j.1 j.2 (a i) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ ↦ apply_nonneg _ _
    have ht : ∑ j ∈ t, Symbol.seminorm K j.1 j.2 (a i) ≤
        ∑ j ∈ s ∪ t, Symbol.seminorm K j.1 j.2 (a i) :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun _ _ _ ↦ apply_nonneg _ _
    rw [List.map_cons, List.sum_cons, add_mul, mul_assoc]
    exact add_le_add
      (mul_le_mul_of_nonneg_left ((hC i).trans (mul_le_mul_of_nonneg_left hs hC0)) hce)
      ((hD i).trans (mul_le_mul_of_nonneg_left ht hD0))

/-- Composition on the left with a fixed symbol `b` preserves linear seminorm estimates: if every
seminorm on `L` of `x i` is at most a constant times finitely many seminorms on `K` of `a i`,
uniformly in `i`, then so is every seminorm on `L` of `b ∘ x i`, by the Leibniz estimate
`seminorm_comp_le`. -/
theorem exists_seminorm_comp_le_sum_seminorm {ι E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {m₀ : ℝ}
    (K L : Compacts (CoordinateSpace n)) (b : Symbol n W U m') (x : ι → Symbol n V W m)
    (a : ι → Symbol n E F m₀)
    (hx : ∀ γ δ : List (Fin n), ∃ (s : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ i, Symbol.seminorm L γ δ (x i) ≤ C * ∑ j ∈ s, Symbol.seminorm K j.1 j.2 (a i))
    (α β : List (Fin n)) :
    ∃ (s : Finset (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ i, Symbol.seminorm L α β (b.comp (x i)) ≤ C * ∑ j ∈ s, Symbol.seminorm K j.1 j.2 (a i) := by
  obtain ⟨s, C, hC0, hC⟩ := exists_listSum_le_sum_seminorm K a β.sublists'.revzip (fun _ ↦ 1)
    (fun _ _ ↦ zero_le_one)
    (fun t i ↦ (α.sublists'.revzip.map fun s ↦
      Symbol.seminorm L s.1 t.1 b * Symbol.seminorm L s.2 t.2 (x i)).sum)
    fun t _ ↦ exists_listSum_le_sum_seminorm K a α.sublists'.revzip
      (fun s ↦ Symbol.seminorm L s.1 t.1 b) (fun _ _ ↦ apply_nonneg _ _)
      (fun s i ↦ Symbol.seminorm L s.2 t.2 (x i)) fun s _ ↦ hx s.2 t.2
  exact ⟨s, C, hC0, fun i ↦ (seminorm_comp_le L α β b (x i)).trans (by simpa using hC i)⟩

/-- If all products `p_{K,α₁,β₁}(b_i) p_{K,α₂,β₂}(a_i)` tend to zero, then so does
`p_{K,α,β}(b_i ∘ a_i)`, by the Leibniz estimate `seminorm_comp_le`. -/
private theorem tendsto_seminorm_comp {ι : Type*} {l : Filter ι} (K : Compacts (CoordinateSpace n))
    (α β : List (Fin n)) {b : ι → Symbol n W U m'} {a : ι → Symbol n V W m}
    (h : ∀ s₁ t₁ s₂ t₂, Tendsto (fun i =>
      Symbol.seminorm K s₁ t₁ (b i) * Symbol.seminorm K s₂ t₂ (a i)) l (𝓝 0)) :
    Tendsto (fun i => Symbol.seminorm K α β ((b i).comp (a i))) l (𝓝 0) := by
  refine squeeze_zero (fun _ => apply_nonneg _ _) (fun i => seminorm_comp_le K α β (b i) (a i)) ?_
  have := tendsto_list_sum (a := fun _ => (0 : ℝ)) β.sublists'.revzip fun t _ => by
    simpa using tendsto_list_sum (a := fun _ => (0 : ℝ)) α.sublists'.revzip
      fun s _ => h s.1 t.1 s.2 t.2
  simpa using this

/-- Composition of symbols is jointly continuous for the symbol topologies. -/
theorem continuous_comp :
    Continuous fun p : Symbol n W U m' × Symbol n V W m => p.1.comp p.2 := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  rw [ContinuousAt, withSeminorms.tendsto_nhds]
  rintro ⟨K, α, β⟩ ε hε
  have hb : ∀ s t, Tendsto (fun p : Symbol n W U m' × Symbol n V W m =>
      Symbol.seminorm K s t (p.1 - p₀.1)) (𝓝 p₀) (𝓝 0) := fun s t =>
    ((withSeminorms.continuous_seminorm (K, s, t)).comp
      (continuous_fst.sub continuous_const)).tendsto' p₀ 0 (by simp)
  have ha : ∀ s t, Tendsto (fun p : Symbol n W U m' × Symbol n V W m =>
      Symbol.seminorm K s t (p.2 - p₀.2)) (𝓝 p₀) (𝓝 0) := fun s t =>
    ((withSeminorms.continuous_seminorm (K, s, t)).comp
      (continuous_snd.sub continuous_const)).tendsto' p₀ 0 (by simp)
  -- `b ∘ a - b₀ ∘ a₀ = (b - b₀) ∘ (a - a₀) + (b - b₀) ∘ a₀ + b₀ ∘ (a - a₀)`.
  have h₁ := tendsto_seminorm_comp K α β fun s₁ t₁ s₂ t₂ => by
    simpa using (hb s₁ t₁).mul (ha s₂ t₂)
  have h₂ := tendsto_seminorm_comp K α β (a := fun _ => p₀.2) fun s₁ t₁ s₂ t₂ => by
    simpa using (hb s₁ t₁).mul_const (Symbol.seminorm K s₂ t₂ p₀.2)
  have h₃ := tendsto_seminorm_comp K α β (b := fun _ => p₀.1) fun s₁ t₁ s₂ t₂ => by
    simpa using (ha s₂ t₂).const_mul (Symbol.seminorm K s₁ t₁ p₀.1)
  have key : Tendsto (fun p : Symbol n W U m' × Symbol n V W m =>
      Symbol.seminorm K α β (p.1.comp p.2 - p₀.1.comp p₀.2)) (𝓝 p₀) (𝓝 0) := by
    refine squeeze_zero (fun _ => apply_nonneg _ _) (fun p => ?_) (by
      simpa using (h₁.add h₂).add h₃)
    have hp : p.1.comp p.2 - p₀.1.comp p₀.2 =
        (p.1 - p₀.1).comp (p.2 - p₀.2) + (p.1 - p₀.1).comp p₀.2 + p₀.1.comp (p.2 - p₀.2) := by
      simp only [sub_comp, comp_sub]
      abel
    rw [hp]
    exact (map_add_le_add _ _ _).trans (add_le_add_left (map_add_le_add _ _ _) _)
  simpa using (tendsto_order.1 key).2 ε hε

/-- Composition on the left with a fixed symbol `b`, `a ↦ b ∘ a`, as a continuous linear map. -/
def compLeftCLM (b : Symbol n W U m') : Symbol n V W m →L[ℂ] Symbol n V U (m' + m) where
  toFun a := b.comp a
  map_add' := comp_add b
  map_smul' c a := comp_smul c b a
  cont := continuous_comp.comp (continuous_const.prodMk continuous_id)

@[simp]
theorem compLeftCLM_apply (b : Symbol n W U m') (a : Symbol n V W m) :
    compLeftCLM b a = b.comp a := (rfl)

/-- Composition on the right with a fixed symbol `a`, `b ↦ b ∘ a`, as a continuous linear map. -/
def compRightCLM (a : Symbol n V W m) : Symbol n W U m' →L[ℂ] Symbol n V U (m' + m) where
  toFun b := b.comp a
  map_add' b₁ b₂ := add_comp b₁ b₂ a
  map_smul' c b := smul_comp c b a
  cont := continuous_comp.comp (continuous_id.prodMk continuous_const)

@[simp]
theorem compRightCLM_apply (a : Symbol n V W m) (b : Symbol n W U m') :
    compRightCLM a b = b.comp a := (rfl)

/-- The pointwise composition of two continuous families of symbols is a continuous family of
symbols. -/
@[continuity, fun_prop]
theorem _root_.Continuous.symbol_comp {X : Type*} [TopologicalSpace X] {b : X → Symbol n W U m'}
    {a : X → Symbol n V W m} (hb : Continuous b) (ha : Continuous a) :
    Continuous fun x => (b x).comp (a x) :=
  continuous_comp.comp (hb.prodMk ha)

end Comp

section SmulLeft

open scoped ContDiff

/-- Multiplication `a ↦ ψ(x) a(x, ξ)` by a smooth function `ψ` of the position
(`TauCeti.Symbol.smulLeft`) is continuous: it is the composition with a fixed symbol of
order `0`. -/
@[continuity, fun_prop]
theorem continuous_smulLeft {ψ : CoordinateSpace n → ℂ} (hψ : ContDiff ℝ ∞ ψ) :
    Continuous (smulLeft hψ : Symbol n V W m → Symbol n V W m) := by
  have h : smulLeft hψ = fun a : Symbol n V W m ↦ inclusionCLM (zero_add m).le
      (compLeftCLM (ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ W)
        (hψ.smul contDiff_const)) a) :=
    funext fun a ↦ Symbol.ext (funext fun p ↦ by
      simp [coefficient_inclusion, coefficient_comp, coefficient_ofSpatial,
        ContinuousLinearMap.smul_comp])
  rw [h]
  fun_prop

/-- Multiplying a family of symbols whose seminorms on `K` are bounded uniformly by a fixed smooth
function of the position keeps every seminorm on `K` uniformly bounded. -/
theorem bddAbove_seminorm_smulLeft {ι : Type*} {a : ι → Symbol n V W m}
    {K : Compacts (CoordinateSpace n)}
    (ha : ∀ α β, BddAbove (Set.range fun i ↦ Symbol.seminorm K α β (a i)))
    {ψ : CoordinateSpace n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (α β : List (Fin n)) :
    BddAbove (Set.range fun i ↦ Symbol.seminorm K α β (smulLeft hψ (a i))) := by
  set b := ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ W) (hψ.smul contDiff_const)
  obtain ⟨C, hC⟩ := exists_seminorm_comp_le K (b := fun _ : ι ↦ b) (a := a)
    (fun α β ↦ ⟨_, fun _ ↦ le_rfl⟩) (fun α β ↦ (ha α β).imp fun _ h i ↦ h ⟨i, rfl⟩) α β
  refine ⟨C, ?_⟩
  rintro _ ⟨i, rfl⟩
  dsimp only
  have he : smulLeft hψ (a i) = inclusion (zero_add m).le (b.comp (a i)) :=
    Symbol.ext (funext fun p ↦ by simp [b, ContinuousLinearMap.smul_comp])
  rw [he]
  exact (seminorm_inclusion_le _ K α β _).trans (hC i)

end SmulLeft

end Symbol

end TauCeti
