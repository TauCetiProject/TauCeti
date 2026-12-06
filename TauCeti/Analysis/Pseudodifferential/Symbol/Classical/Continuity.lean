/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Comp
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Deriv
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Topology
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# Continuity of the operations on classical symbols

The classical symbols of order `m` carry the topology of their homogeneous terms and of their
remainders `a - ∑_{j<N} χ(ξ) a_{m-j}` in the symbol classes of order `m - N`
(`TauCeti.ClassicalSymbol.instTopologicalSpace`). This file shows that the operations of the
classical symbol calculus are continuous for it, and so for the topology of the homogeneous
symbols (`TauCeti.HomogeneousSymbol.instTopologicalSpace`): continuous families of classical symbols
stay continuous, with their whole asymptotic expansions, under

* the pointwise composition `(x, ξ) ↦ b(x, ξ) ∘ a(x, ξ)` (`Continuous.classicalSymbol_comp`,
  and `Continuous.homogeneousSymbol_comp` for homogeneous symbols);
* the derivatives in the position and in the frequency
  (`TauCeti.ClassicalSymbol.spatialDerivCLM`, `TauCeti.ClassicalSymbol.frequencyDerivCLM`, and
  `TauCeti.HomogeneousSymbol.continuous_spatialDeriv`,
  `TauCeti.HomogeneousSymbol.continuous_frequencyDeriv` for homogeneous symbols);
* asymptotic summation: a family of classical symbols `F t ∼ ∑ₖ c_k t` is continuous when the
  classical symbols `c_k t` of orders `m - k` and the remainders `F t - ∑_{k<N} c_k t` of orders
  `m - N` are continuous families (`TauCeti.ClassicalSymbol.continuous_of_continuous_sub_sum`).

The composition of symbols, whose quantization is the composition of the operators, is an
asymptotic sum of compositions of derivatives, so these results show that it is continuous in the
topology of the classical symbols too (`Continuous.classicalSymbol_sharp` in
`TauCeti.Analysis.Pseudodifferential.Composition.Continuity`).

## The argument

The topology of the symbols of order `m` controls homogeneous symbols at large frequencies: a
homogeneous symbol of degree `m` that agrees with a symbol `b` of order `m` at frequencies of norm
greater than `2` has its seminorms bounded by those of `b`
(`TauCeti.HomogeneousSymbol.seminorm_le_seminorm_of_coefficient_eq`). So an operation on homogeneous
symbols is continuous as soon as the corresponding operation on their cut-off terms `χ(ξ) a(x, ξ)`
is (`TauCeti.HomogeneousSymbol.continuous_of_coefficient_eq`); there the cutoff `χ` is identically
`1`, and the operation is continuous by `TauCeti.Analysis.Pseudodifferential.Symbol.Topology`.

The remainder after `N` terms of a classical symbol `F` is a symbol of order `m - N`. To show that
it depends continuously on the parameter in that order, it is enough to find a continuous family of
symbols of order `m - N` agreeing with it at large frequencies, as long as the full symbols and the
terms of `F` are continuous: the difference then vanishes at large frequencies and is continuous in
the order `m`, and for such symbols the seminorms of all orders are comparable
(`TauCeti.ClassicalSymbol.continuous_remainder_of_coefficient_eq`). For the derivatives and the
pointwise composition, these comparison families come from the proofs that the remainders have the
right order (`TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Deriv`,
`TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Comp`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Definition 18.1.5:
  classical symbols, with the remainder estimates whose best constants are the seminorms here.
-/

public section

noncomputable section

open Filter Topology

namespace TauCeti

variable {n : ℕ} {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U] {m m' : ℝ}
  {X : Type*} [TopologicalSpace X]

/-! ### Homogeneous symbols -/

namespace HomogeneousSymbol

/-- **The pointwise composition of homogeneous symbols is continuous.** At frequencies of norm
greater than `2` it is the composition of the cut-off terms. -/
@[fun_prop]
theorem _root_.Continuous.homogeneousSymbol_comp
    {b : X → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) W U m'}
    {a : X → HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m}
    (hb : Continuous b) (ha : Continuous a) : Continuous fun t ↦ (b t).comp (a t) :=
  continuous_of_coefficient_eq (((continuous_cutoffSymbol W U m' default).comp hb).symbol_comp
    ((continuous_cutoffSymbol V W m default).comp ha)) fun t x ξ hξ ↦ by
      simp [coefficient_cutoffSymbol_of_two_le_norm _ _ hξ.le]

/-- A spatial derivative is the combination `∑ⱼ vⱼ ∂_{x_j} a` of the coordinate spatial
derivatives. -/
private theorem spatialDeriv_eq_sum
    (a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) (v : CoordinateSpace n) :
    a.spatialDeriv v = ∑ j, (v j : ℂ) • a.spatialDeriv (EuclideanSpace.single j 1) :=
  ext_of_ne_zero fun x ξ _ ↦ by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
    simp [coefficient_sum, Complex.coe_smul]

/-- A frequency derivative is the combination `∑ⱼ wⱼ ∂_{ξ_j} a` of the coordinate frequency
derivatives. -/
private theorem frequencyDeriv_eq_sum
    (a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) (w : CoordinateSpace n) :
    a.frequencyDeriv w = ∑ j, (w j : ℂ) • a.frequencyDeriv (EuclideanSpace.single j 1) :=
  ext_of_ne_zero fun x ξ hξ ↦ by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w]
    simp [coefficient_sum, coefficient_frequencyDeriv _ _ hξ, Complex.coe_smul]

/-- **The spatial derivatives of homogeneous symbols are continuous.** In a coordinate direction,
the spatial derivative of the cut-off term is the cut-off term of the spatial derivative. -/
theorem continuous_spatialDeriv (v : CoordinateSpace n) :
    Continuous fun a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m ↦
      a.spatialDeriv v := by
  have h (j : Fin n) : Continuous fun a : HomogeneousSymbol (CoordinateSpace n)
      (CoordinateSpace n) V W m ↦ a.spatialDeriv (EuclideanSpace.single j 1) :=
    continuous_of_coefficient_eq
      ((Symbol.continuous_spatialDeriv j).comp (continuous_cutoffSymbol V W m default))
      fun a _ _ hξ ↦ by
        simp only [Function.comp_apply, spatialDeriv_cutoffSymbol]
        exact coefficient_cutoffSymbol_of_two_le_norm _ _ hξ.le
  simp only [spatialDeriv_eq_sum _ v]
  exact continuous_finsetSum _ fun j _ ↦ (continuous_const_smul _).comp' (h j)

/-- **The frequency derivatives of homogeneous symbols are continuous.** At frequencies of norm
greater than `2`, a coordinate frequency derivative of the cut-off term is that of the homogeneous
symbol. -/
theorem continuous_frequencyDeriv (w : CoordinateSpace n) :
    Continuous fun a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m ↦
      a.frequencyDeriv w := by
  have h (j : Fin n) : Continuous fun a : HomogeneousSymbol (CoordinateSpace n)
      (CoordinateSpace n) V W m ↦ a.frequencyDeriv (EuclideanSpace.single j 1) :=
    continuous_of_coefficient_eq
      ((Symbol.continuous_frequencyDeriv j).comp (continuous_cutoffSymbol V W m default))
      fun a _ _ hξ ↦ coefficient_frequencyDeriv_cutoffSymbol_of_two_lt_norm _ j a hξ
  simp only [frequencyDeriv_eq_sum _ w]
  exact continuous_finsetSum _ fun j _ ↦ (continuous_const_smul _).comp' (h j)

end HomogeneousSymbol

/-! ### Remainders of continuous families of classical symbols -/

namespace ClassicalSymbol

open HomogeneousSymbol

/-- **Continuity of a remainder from a comparison family.** Let `F` be a family of classical symbols
of order `m` whose full symbols and homogeneous terms are continuous families. If the remainders of
`F t` after `N` terms agree at frequencies of norm at least `R` with a continuous family `G` of
symbols of order `m - N`, then they form a continuous family of symbols of order `m - N`: their
difference with `G` vanishes at large frequencies and is continuous in the order `m`. -/
theorem continuous_remainder_of_coefficient_eq (χ : FrequencyCutoff (CoordinateSpace n))
    {F : X → ClassicalSymbol n V W m} (hs : Continuous fun t ↦ (F t).toSymbol)
    (ht : ∀ j, Continuous fun t ↦ (F t).term j) (N : ℕ) {G : X → Symbol n V W (m - N)}
    (hG : Continuous G) {R : ℝ}
    (hFG : ∀ t x ξ, R ≤ ‖ξ‖ → ((F t).remainder χ N).coefficient (x, ξ) = (G t).coefficient (x, ξ)) :
    Continuous fun t ↦ (F t).remainder χ N := by
  have hle : m - N ≤ m := sub_le_self m N.cast_nonneg
  have hD : Continuous fun t ↦ (F t).remainder χ N - G t := by
    refine Symbol.continuous_of_continuous_inclusion_of_coefficient_eq_zero hle ?_
      (R := R) fun t x ξ hξ ↦ by rw [Symbol.coefficient_sub, Pi.sub_apply, hFG t x ξ hξ, sub_self]
    simp only [map_sub, inclusion_remainder]
    exact (hs.sub (continuous_finsetSum _ fun k _ ↦ (Symbol.continuous_inclusion _).comp
      ((continuous_cutoffSymbol V W _ χ).comp (ht k)))).sub
      ((Symbol.continuous_inclusion hle).comp hG)
  exact (hD.add hG).congr fun t ↦ sub_add_cancel _ _

/-! ### Derivatives -/

/-- The remainders of a spatial derivative are the spatial derivatives of the remainders: the
cutoff does not depend on the position. -/
@[simp]
theorem remainder_spatialDeriv (χ : FrequencyCutoff (CoordinateSpace n)) (j : Fin n)
    (a : ClassicalSymbol n V W m) (N : ℕ) :
    (spatialDeriv j a).remainder χ N = Symbol.spatialDeriv j (a.remainder χ N) :=
  Symbol.ext <| funext fun p ↦ by
    rw [coefficient_remainder]
    simpa using (congrArg (fun s ↦ (Symbol.spatialDeriv j s).coefficient p)
      (a.inclusion_remainder χ N)).symm

/-- **The spatial derivatives of classical symbols are continuous.** -/
theorem continuous_spatialDeriv (j : Fin n) :
    Continuous (spatialDeriv j : ClassicalSymbol n V W m → ClassicalSymbol n V W m) := by
  refine (continuous_iff_of_cutoff default).2 ⟨fun k ↦ ?_, fun N ↦ ?_⟩
  · simpa only [term_spatialDeriv] using
      (HomogeneousSymbol.continuous_spatialDeriv _).comp' (continuous_term k)
  · simpa only [remainder_spatialDeriv] using
      (Symbol.continuous_spatialDeriv j).comp' (continuous_remainder default N)

variable (n V W m) in
/-- The spatial derivative `∂_{x_j}` of classical symbols, as a continuous linear map. -/
def spatialDerivCLM (j : Fin n) : ClassicalSymbol n V W m →L[ℂ] ClassicalSymbol n V W m where
  toLinearMap := spatialDeriv j
  cont := continuous_spatialDeriv j

@[simp]
theorem spatialDerivCLM_apply (j : Fin n) (a : ClassicalSymbol n V W m) :
    spatialDerivCLM n V W m j a = spatialDeriv j a :=
  (rfl)

/-- At frequencies of norm at least `3`, the remainder of a frequency derivative is the frequency
derivative of the remainder. -/
private theorem coefficient_remainder_frequencyDeriv_of_three_le_norm
    (χ : FrequencyCutoff (CoordinateSpace n)) (j : Fin n) (a : ClassicalSymbol n V W m) (N : ℕ)
    {x ξ : CoordinateSpace n} (hξ : 3 ≤ ‖ξ‖) :
    ((frequencyDeriv j a).remainder χ N).coefficient (x, ξ) =
      (Symbol.frequencyDeriv j (a.remainder χ N)).coefficient (x, ξ) := by
  have h := congrArg (fun s ↦ (Symbol.frequencyDeriv j s).coefficient (x, ξ))
    (a.inclusion_remainder χ N)
  simp only [Symbol.frequencyDeriv_inclusion, Symbol.coefficient_inclusion, map_sub, map_sum,
    Symbol.coefficient_sub, Symbol.coefficient_sum, Pi.sub_apply, Finset.sum_apply] at h
  have hξ2 : 2 < ‖ξ‖ := by linarith
  simp only [h, coefficient_remainder, toSymbol_frequencyDeriv, term_frequencyDeriv,
    coefficient_castDegree, χ.apply_eq_one_of_two_le_norm hξ2.le, one_smul,
    coefficient_frequencyDeriv_cutoffSymbol_of_two_lt_norm χ j _ hξ2]

/-- **The frequency derivatives of classical symbols are continuous.** -/
theorem continuous_frequencyDeriv (j : Fin n) :
    Continuous (frequencyDeriv j : ClassicalSymbol n V W m → ClassicalSymbol n V W (m - 1)) := by
  have ht (k : ℕ) : Continuous fun a : ClassicalSymbol n V W m ↦ (frequencyDeriv j a).term k := by
    simpa only [term_frequencyDeriv] using (continuous_castDegree (by ring)).comp'
      ((HomogeneousSymbol.continuous_frequencyDeriv _).comp' (continuous_term k))
  refine (continuous_iff_of_cutoff default).2 ⟨ht, fun N ↦ ?_⟩
  exact continuous_remainder_of_coefficient_eq default
    (by simpa only [toSymbol_frequencyDeriv] using
      (Symbol.continuous_frequencyDeriv j).comp' continuous_toSymbol) ht N
    ((Symbol.continuous_inclusion (le_of_eq (by ring))).comp'
      ((Symbol.continuous_frequencyDeriv j).comp' (continuous_remainder default N))) (R := 3)
    fun a x ξ hξ ↦ by
      simpa using coefficient_remainder_frequencyDeriv_of_three_le_norm default j a N hξ

variable (n V W m) in
/-- The frequency derivative `∂_{ξ_j}` of classical symbols, as a continuous linear map. -/
def frequencyDerivCLM (j : Fin n) :
    ClassicalSymbol n V W m →L[ℂ] ClassicalSymbol n V W (m - 1) where
  toLinearMap := frequencyDeriv j
  cont := continuous_frequencyDeriv j

@[simp]
theorem frequencyDerivCLM_apply (j : Fin n) (a : ClassicalSymbol n V W m) :
    frequencyDerivCLM n V W m j a = frequencyDeriv j a :=
  (rfl)

/-! ### Pointwise composition -/

/-- The terms `cₖ = ∑_{i + j = k} bᵢ ∘ aⱼ` of the pointwise composition of continuous families of
classical symbols are continuous families. -/
private theorem continuous_compTerms {b : X → ClassicalSymbol n W U m'}
    {a : X → ClassicalSymbol n V W m} (hb : Continuous b) (ha : Continuous a) (k : ℕ) :
    Continuous fun t ↦ compTerms (b t).term (a t).term k := by
  have h (t : X) : compTerms (b t).term (a t).term k = ∑ i ∈ Finset.range (k + 1),
      if h : i ≤ k then (((b t).term i).comp ((a t).term (k - i))).castDegree
        (by rw [Nat.cast_sub h]; ring) else 0 :=
    HomogeneousSymbol.ext_of_ne_zero fun x ξ _ ↦ by
      rw [coefficient_compTerms, HomogeneousSymbol.coefficient_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [Nat.le_of_lt_succ (Finset.mem_range.1 hi)]
  simp only [h]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  by_cases hi : i ≤ k
  · simp only [hi, ↓reduceDIte]
    exact (continuous_castDegree _).comp' (((continuous_term i).comp' hb).homogeneousSymbol_comp
      ((continuous_term (k - i)).comp' ha))
  · simpa only [hi, ↓reduceDIte] using continuous_const

/-- The full symbols of the pointwise composition of continuous families of classical symbols are a
continuous family. -/
private theorem continuous_toSymbol_comp {b : X → ClassicalSymbol n W U m'}
    {a : X → ClassicalSymbol n V W m} (hb : Continuous b) (ha : Continuous a) :
    Continuous fun t ↦ ((b t).comp (a t)).toSymbol := by
  simpa only [toSymbol_comp] using
    (continuous_toSymbol.comp' hb).symbol_comp (continuous_toSymbol.comp' ha)

/-- The remainders of the pointwise composition of continuous families of classical symbols are
continuous families, by induction on the number of terms: as in the proof that they have the right
order, after `N + 1` terms the remainder of `b ∘ a` agrees at frequencies of norm at least `2` with
`χ(ξ) b_{m'} ∘ r_{N+1}(a) + r_N((b - χ(ξ) b_{m'}) ∘ a)`. -/
private theorem continuous_remainder_comp {a : X → ClassicalSymbol n V W m} (ha : Continuous a)
    (χ : FrequencyCutoff (CoordinateSpace n)) (N : ℕ) :
    ∀ {m' : ℝ} {b : X → ClassicalSymbol n W U m'}, Continuous b →
      Continuous fun t ↦ ((b t).comp (a t)).remainder χ N := by
  induction N with
  | zero =>
    intro m' b hb
    have h (t : X) : ((b t).comp (a t)).remainder χ 0 =
        Symbol.inclusion (le_of_eq (by simp)) ((b t).comp (a t)).toSymbol :=
      Symbol.ext <| funext fun p ↦ by simp
    simp only [h]
    exact (Symbol.continuous_inclusion _).comp' (continuous_toSymbol_comp hb ha)
  | succ N ih =>
    intro m' b hb
    refine continuous_remainder_of_coefficient_eq χ (continuous_toSymbol_comp hb ha)
      (fun k ↦ by simpa only [term_comp] using continuous_compTerms hb ha k) (N + 1)
      (((Symbol.continuous_inclusion (le_of_eq (by push_cast; ring))).comp'
        (((continuous_cutoffSymbol W U m' χ).comp' (continuous_principal.comp' hb)).symbol_comp
          ((continuous_remainder χ (N + 1)).comp' ha))).add
        ((Symbol.continuous_inclusion (le_of_eq (by push_cast; ring))).comp'
          (ih ((continuous_tail χ).comp' hb)))) (R := 2) fun t x ξ hξ ↦ ?_
    have hχ := χ.apply_eq_one_of_two_le_norm hξ
    have ht := funext ((b t).term_tail χ)
    simp only [Symbol.coefficient_add, Pi.add_apply,
      Symbol.coefficient_inclusion, Symbol.coefficient_comp, coefficient_remainder, ht,
      coefficient_toSymbol_tail, coefficient_cutoffSymbol, coefficient_principal, hχ, one_smul,
      Finset.sum_range_succ' _ N, coefficient_compTerms_succ, coefficient_compTerms_zero,
      toSymbol_comp, term_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_add,
      ContinuousLinearMap.comp_finsetSum, Finset.sum_add_distrib]
    abel

/-- **The pointwise composition of classical symbols is continuous.** If `t ↦ b t` and `t ↦ a t`
are continuous families of classical symbols of orders `m'` and `m`, then so is
`t ↦ (b t) ∘ (a t)`, with its homogeneous terms and its remainders. -/
@[fun_prop]
theorem _root_.Continuous.classicalSymbol_comp {b : X → ClassicalSymbol n W U m'}
    {a : X → ClassicalSymbol n V W m} (hb : Continuous b) (ha : Continuous a) :
    Continuous fun t ↦ (b t).comp (a t) :=
  (continuous_iff_of_cutoff default).2
    ⟨fun k ↦ by simpa only [term_comp] using continuous_compTerms hb ha k,
      fun N ↦ continuous_remainder_comp ha default N hb⟩

/-! ### Asymptotic sums -/

/-- **Continuity of asymptotic sums.** Let `F` be a family of classical symbols of order `m`, and
`c t k` classical symbols of orders `m - k` such that the homogeneous term of degree `m - j` of
`F t` is the sum `∑_{k ≤ j} (c t k)_{m-j}` of the terms of that degree of the `c t k`, as for an
asymptotic sum `F t ∼ ∑ₖ c t k`. If each `t ↦ c t k` is continuous and the remainders
`F t - ∑_{k<N} c t k` form continuous families `r N` of symbols of orders `m - N`, then `F` is
continuous: its remainder after `N` terms is `r N t` plus the remainders of the `c t k` after
`N - k` terms. -/
theorem continuous_of_continuous_sub_sum {F : X → ClassicalSymbol n V W m}
    {c : X → (k : ℕ) → ClassicalSymbol n V W (m - k)} (hc : ∀ k, Continuous fun t ↦ c t k)
    (hterm : ∀ t j p, ((F t).term j).coefficient p =
      ∑ k ∈ Finset.range (j + 1), ((c t k).term (j - k)).coefficient p)
    {r : (N : ℕ) → X → Symbol n V W (m - N)} (hr : ∀ N, Continuous (r N))
    (hFr : ∀ N t p, (r N t).coefficient p =
      (F t).toSymbol.coefficient p - ∑ k ∈ Finset.range N, (c t k).toSymbol.coefficient p) :
    Continuous F := by
  set χ : FrequencyCutoff (CoordinateSpace n) := default
  -- The remainder of `c t k` after `N - k` terms has order `m - N` for `k ≤ N`.
  have hord (N k : ℕ) : m - k - ((N - k : ℕ) : ℝ) ≤ m - N := by
    have : (N : ℝ) ≤ k + ((N - k : ℕ) : ℝ) := by exact_mod_cast le_add_tsub
    linarith
  refine (continuous_iff_of_cutoff χ).2 ⟨fun j ↦ ?_, fun N ↦ ?_⟩
  · have h (t : X) : (F t).term j = ∑ k ∈ Finset.range (j + 1), if h : k ≤ j then
        ((c t k).term (j - k)).castDegree (by rw [Nat.cast_sub h]; ring) else 0 :=
      HomogeneousSymbol.ext_of_ne_zero fun x ξ _ ↦ by
        rw [hterm, HomogeneousSymbol.coefficient_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp [Nat.le_of_lt_succ (Finset.mem_range.1 hk)]
    simp only [h]
    refine continuous_finsetSum _ fun k _ ↦ ?_
    by_cases hk : k ≤ j
    · simp only [hk, ↓reduceDIte]
      exact (continuous_castDegree _).comp' ((continuous_term (j - k)).comp' (hc k))
    · simpa only [hk, ↓reduceDIte] using continuous_const
  · have h (t : X) : (F t).remainder χ N = r N t + ∑ k ∈ Finset.range N,
        Symbol.inclusion (hord N k) ((c t k).remainder χ (N - k)) :=
      Symbol.ext <| funext fun p ↦ by
        simp only [coefficient_remainder, hterm, Symbol.coefficient_add, Symbol.coefficient_sum,
          Symbol.coefficient_inclusion, Pi.add_apply, Finset.sum_apply, hFr, Finset.smul_sum,
          Finset.sum_sub_distrib]
        -- Reindex the double sum over `k + i = j < N` by `k < N`, `i < N - k`.
        rw [Finset.sum_range_diag_flip N fun k i ↦ χ p.2 • ((c t k).term i).coefficient p]
        abel
    simp only [h]
    exact (hr N).add (continuous_finsetSum _ fun k _ ↦ (Symbol.continuous_inclusion _).comp'
      ((continuous_remainder χ (N - k)).comp' (hc k)))

end ClassicalSymbol

end TauCeti
