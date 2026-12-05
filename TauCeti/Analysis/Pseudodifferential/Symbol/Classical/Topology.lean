/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.Topology
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Remainder

/-!
# The topology of the classical symbols

A classical symbol `a ∼ ∑ⱼ χ(ξ) a_{m-j}` of order `m` is described by its homogeneous terms
`a_{m-j}` and its remainders `a - ∑_{j<N} χ(ξ) a_{m-j}`, symbols of order `m - N`. The
classical symbols of order `m` therefore carry the locally convex topology of the
**coefficient seminorms** `p_{K,α,β}(a_{m-j})`, the seminorms of the homogeneous terms on compact
sets of positions times the unit sphere (`TauCeti.HomogeneousSymbol.seminorm`), and the
**remainder seminorms** `p_{K,α,β}(a - ∑_{j<N} χ(ξ) a_{m-j})` of the remainders in `S^{m-N}`
(`TauCeti.Symbol.seminorm`). The full symbol is the remainder after no terms, so this topology is
finer than the one induced from `S^m`: a family converges in it exactly when its full symbols
converge in `S^m` and each of its terms and remainders converges in its own class. Continuity of a
family of classical symbols in this topology is what it means for the whole asymptotic expansion,
with its remainder estimates, to depend continuously on a parameter.

The remainder seminorms are defined for every frequency cutoff `χ`, but the remainders for a single
cutoff already decide which families are continuous: changing the cutoff changes the remainder
after `N` terms by `∑_{j<N} (χ(ξ) - χ'(ξ)) a_{m-j}`, a sum of symbols vanishing at frequencies of
norm at least `2` (`TauCeti.ClassicalSymbol.remainder_eq_remainder_add_sum_cutoffSymbolSubCLM`).
Such a symbol lies in every class `S^{m'}`, with seminorms bounded by those of `a_{m-j}`
(`TauCeti.HomogeneousSymbol.cutoffSymbolSubCLM`).

## Main results

* `TauCeti.ClassicalSymbol.seminormFamily`, `TauCeti.ClassicalSymbol.withSeminorms`: the
  coefficient and remainder seminorms, and the topology they induce on the classical symbols of
  order `m`, a Hausdorff locally convex topological vector space over `ℂ`.
* `TauCeti.ClassicalSymbol.termCLM`, `TauCeti.ClassicalSymbol.remainderCLM`,
  `TauCeti.ClassicalSymbol.toSymbolCLM`, `TauCeti.ClassicalSymbol.principalCLM`: the homogeneous
  terms, the remainders, the full symbol and the principal symbol as continuous linear maps.
* `TauCeti.ClassicalSymbol.continuous_iff`: a family of classical symbols is continuous exactly
  when all its homogeneous terms and all its remainders are continuous families;
  `TauCeti.ClassicalSymbol.continuous_iff_of_cutoff`: the remainders for one cutoff suffice.
* `TauCeti.ClassicalSymbol.ofHomogeneousCLM`: the classical symbol `χ(ξ) a(x, ξ)` of a
  homogeneous symbol `a` depends continuously on `a`, and is a continuous right inverse of the
  principal symbol (`TauCeti.ClassicalSymbol.principalCLM_comp_ofHomogeneousCLM`).
* `TauCeti.ClassicalSymbol.inclusionCLM`, `TauCeti.ClassicalSymbol.continuous_tail`: the
  inclusion of the classical symbols of order `m - k` into those of order `m`, and the removal of
  the leading term, are continuous.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Definition 18.1.5:
  classical symbols, with the remainder estimates whose best constants are the seminorms here.
* R. B. Melrose, *Introduction to Microlocal Analysis*, §5.3, Proposition 5.2: the quantization of
  principal symbols by frequency cutoffs.
-/

public section

noncomputable section

open Filter Topology
open TopologicalSpace (Compacts)

namespace TauCeti

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {m m' : ℝ}

namespace ClassicalSymbol

open HomogeneousSymbol

section CutoffChange

variable (χ : FrequencyCutoff (CoordinateSpace n)) (N : ℕ) (a : ClassicalSymbol n V W m)

/-- **Changing the cutoff in the remainders.** The remainders after `N` terms for two cutoffs `χ`,
`χ'` differ by the sum of the differences `(χ(ξ) - χ'(ξ)) a_{m-j}` of the cut-off terms, `j < N`,
which vanish at frequencies of norm at least `2`. -/
theorem remainder_eq_remainder_add_sum_cutoffSymbolSubCLM
    (χ' : FrequencyCutoff (CoordinateSpace n)) :
    a.remainder χ' N =
      a.remainder χ N + ∑ j ∈ Finset.range N, cutoffSymbolSubCLM (m - N) χ χ' (a.term j) :=
  Symbol.ext <| funext fun p => by
    simp only [coefficient_remainder, Symbol.coefficient_add, Pi.add_apply,
      Symbol.coefficient_sum, Finset.sum_apply, coefficient_cutoffSymbolSubCLM,
      Finset.sum_sub_distrib]
    abel

end CutoffChange

/-! ### The topology -/

section Topology

variable (n V W m) in
/-- The seminorms of the classical symbols of order `m`, indexed by `(i, K, α, β)` for compact
sets `K` of positions and words `α`, `β` of coordinate indices:

* for `i = Sum.inl j`, the **coefficient seminorm** `p_{K,α,β}(a_{m-j})` of the homogeneous term of
  degree `m - j`;
* for `i = Sum.inr (χ, N)`, the **remainder seminorm** `p_{K,α,β}(a - ∑_{j<N} χ(ξ) a_{m-j})` of the
  remainder after `N` terms, in the symbols of order `m - N`. -/
def seminormFamily :
    SeminormFamily ℂ (ClassicalSymbol n V W m)
      ((ℕ ⊕ FrequencyCutoff (CoordinateSpace n) × ℕ) × Compacts (CoordinateSpace n) ×
        List (Fin n) × List (Fin n))
  | (.inl j, K, α, β) =>
    (HomogeneousSymbol.seminorm K α β).comp ((LinearMap.proj j).comp (termsLinearMap n V W m))
  | (.inr (χ, N), K, α, β) => (Symbol.seminorm K α β).comp (remainderLinearMap n V W m χ N)

@[simp]
theorem seminormFamily_inl_apply (j : ℕ) (K : Compacts (CoordinateSpace n)) (α β : List (Fin n))
    (a : ClassicalSymbol n V W m) :
    seminormFamily n V W m (.inl j, K, α, β) a = HomogeneousSymbol.seminorm K α β (a.term j) := by
  simp [seminormFamily]

@[simp]
theorem seminormFamily_inr_apply (χ : FrequencyCutoff (CoordinateSpace n)) (N : ℕ)
    (K : Compacts (CoordinateSpace n)) (α β : List (Fin n)) (a : ClassicalSymbol n V W m) :
    seminormFamily n V W m (.inr (χ, N), K, α, β) a = Symbol.seminorm K α β (a.remainder χ N) := by
  simp [seminormFamily]

/-- The topology of the classical symbols of order `m`: the locally convex topology of the
coefficient and remainder seminorms. -/
instance instTopologicalSpace : TopologicalSpace (ClassicalSymbol n V W m) :=
  (seminormFamily n V W m).moduleFilterBasis.topology'

/-- The topology of the classical symbols is induced by the coefficient and remainder
seminorms. -/
theorem withSeminorms : WithSeminorms (seminormFamily n V W m) :=
  ⟨rfl⟩

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (ClassicalSymbol n V W m) :=
  (seminormFamily n V W m).addGroupFilterBasis.isTopologicalAddGroup

instance instContinuousSMul : ContinuousSMul ℂ (ClassicalSymbol n V W m) :=
  withSeminorms.continuousSMul

instance instUniformSpace : UniformSpace (ClassicalSymbol n V W m) :=
  fast_instance% (seminormFamily n V W m).addGroupFilterBasis.uniformSpace

instance instIsUniformAddGroup : IsUniformAddGroup (ClassicalSymbol n V W m) :=
  (seminormFamily n V W m).addGroupFilterBasis.isUniformAddGroup

instance instPolynormableSpace : PolynormableSpace ℂ (ClassicalSymbol n V W m) :=
  withSeminorms.toPolynormableSpace

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (ClassicalSymbol n V W m) :=
  withSeminorms.toLocallyConvexSpace

/-- The classical symbols form a T1, hence Hausdorff, space: a classical symbol is determined by
its full symbol, the remainder after no terms, which the seminorms of `S^m` separate. -/
instance instT1Space : T1Space (ClassicalSymbol n V W m) := by
  refine withSeminorms.T1_of_separating fun a ha => ?_
  have h0 : a.remainder default 0 ≠ 0 := fun h => ha <| ext <| Symbol.ext <| funext fun p => by
    simpa using congrArg (fun s => s.coefficient p) h
  obtain ⟨⟨K, α, β⟩, hi⟩ := Symbol.withSeminorms.separating_of_T1 _ h0
  exact ⟨(.inr (default, 0), K, α, β), by simpa using hi⟩

end Topology

/-! ### Continuity of the terms, the remainders and the principal symbol -/

section Continuity

variable (n V W m) in
/-- The homogeneous term `a ↦ a_{m-j}` of degree `m - j`, as a continuous linear map. -/
def termCLM (j : ℕ) :
    ClassicalSymbol n V W m →L[ℂ]
      HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W (m - j) where
  toLinearMap := (LinearMap.proj j).comp (termsLinearMap n V W m)
  cont := WithSeminorms.continuous_of_isBounded withSeminorms HomogeneousSymbol.withSeminorms _
    fun ⟨K, α, β⟩ => ⟨{(.inl j, K, α, β)}, 1, fun a => by simp⟩

@[simp]
theorem termCLM_apply (j : ℕ) (a : ClassicalSymbol n V W m) : termCLM n V W m j a = a.term j := by
  simp [termCLM]

theorem continuous_term (j : ℕ) : Continuous fun a : ClassicalSymbol n V W m => a.term j :=
  (termCLM n V W m j).continuous.congr (termCLM_apply j)

variable (n V W m) in
/-- The remainder `a ↦ a - ∑_{j<N} χ(ξ) a_{m-j}` after `N` terms, as a continuous linear map to the
symbols of order `m - N`. -/
def remainderCLM (χ : FrequencyCutoff (CoordinateSpace n)) (N : ℕ) :
    ClassicalSymbol n V W m →L[ℂ] Symbol n V W (m - N) where
  toLinearMap := remainderLinearMap n V W m χ N
  cont := WithSeminorms.continuous_of_isBounded withSeminorms Symbol.withSeminorms _
    fun ⟨K, α, β⟩ => ⟨{(.inr (χ, N), K, α, β)}, 1, fun a => by simp⟩

@[simp]
theorem remainderCLM_apply (χ : FrequencyCutoff (CoordinateSpace n)) (N : ℕ)
    (a : ClassicalSymbol n V W m) : remainderCLM n V W m χ N a = a.remainder χ N := by
  simp [remainderCLM]

theorem continuous_remainder (χ : FrequencyCutoff (CoordinateSpace n)) (N : ℕ) :
    Continuous fun a : ClassicalSymbol n V W m => a.remainder χ N :=
  (remainderCLM n V W m χ N).continuous.congr (remainderCLM_apply χ N)

variable (n V W m) in
/-- The full symbol, as a continuous linear map to the symbols of order `m`. It is the remainder
after no terms, so the topology of the classical symbols is finer than the one induced from
`S^m`. -/
def toSymbolCLM : ClassicalSymbol n V W m →L[ℂ] Symbol n V W m :=
  let f : ClassicalSymbol n V W m →ₗ[ℂ] Symbol n V W m :=
    { toFun := toSymbol, map_add' := toSymbol_add, map_smul' := fun c a => toSymbol_smul a c }
  { toLinearMap := f
    cont := WithSeminorms.continuous_of_isBounded withSeminorms Symbol.withSeminorms f
      fun ⟨K, α, β⟩ => ⟨{(Sum.inr (default, 0), K, α, β)}, 1, fun a => by
        -- The full symbol is the remainder after no terms.
        have h := a.inclusion_remainder default 0
        rw [Finset.sum_range_zero, sub_zero] at h
        simpa [f, ← h] using Symbol.seminorm_inclusion_le _ K α β (a.remainder default 0)⟩ }

@[simp]
theorem toSymbolCLM_apply (a : ClassicalSymbol n V W m) : toSymbolCLM n V W m a = a.toSymbol := by
  simp [toSymbolCLM]

theorem continuous_toSymbol : Continuous (toSymbol : ClassicalSymbol n V W m → Symbol n V W m) :=
  (toSymbolCLM n V W m).continuous.congr toSymbolCLM_apply

variable (n V W m) in
/-- The principal symbol, as a continuous linear map to the homogeneous symbols of degree `m`. -/
def principalCLM :
    ClassicalSymbol n V W m →L[ℂ] HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m
    where
  toLinearMap := principalLinearMap n V W m
  cont := WithSeminorms.continuous_of_isBounded withSeminorms HomogeneousSymbol.withSeminorms _
    fun ⟨K, α, β⟩ => ⟨{(.inl 0, K, α, β)}, 1, fun a => by simp [principal_def]⟩

@[simp]
theorem principalCLM_apply (a : ClassicalSymbol n V W m) :
    principalCLM n V W m a = a.principal := by
  simp [principalCLM]

theorem continuous_principal :
    Continuous (principal : ClassicalSymbol n V W m → HomogeneousSymbol _ _ V W m) :=
  (principalCLM n V W m).continuous.congr principalCLM_apply

end Continuity

/-! ### Continuous families of classical symbols -/

section Families

variable {X : Type*} [TopologicalSpace X] {f : X → ClassicalSymbol n V W m}

/-- **Continuous families of classical symbols.** A family of classical symbols is continuous
exactly when its homogeneous terms and its remainders, for every cutoff and every number of terms,
are continuous families of homogeneous symbols and of symbols. -/
theorem continuous_iff :
    Continuous f ↔ (∀ j, Continuous fun x => (f x).term j) ∧
      ∀ χ N, Continuous fun x => (f x).remainder χ N := by
  refine ⟨fun hf => ⟨fun j => (continuous_term j).comp hf,
    fun χ N => (continuous_remainder χ N).comp hf⟩, fun ⟨ht, hr⟩ => ?_⟩
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  rw [ContinuousAt, withSeminorms.tendsto_nhds]
  rintro ⟨j | ⟨χ, N⟩, K, α, β⟩ ε hε
  · simpa using (HomogeneousSymbol.withSeminorms.tendsto_nhds _ _).1 ((ht j).tendsto x₀)
      (K, α, β) ε hε
  · simpa using (Symbol.withSeminorms.tendsto_nhds _ _).1 ((hr χ N).tendsto x₀) (K, α, β) ε hε

/-- **One cutoff suffices.** A family of classical symbols is continuous exactly when its
homogeneous terms and its remainders for one fixed cutoff `χ` are continuous families: the
remainders for another cutoff differ from these by continuous functions of the terms. -/
theorem continuous_iff_of_cutoff (χ : FrequencyCutoff (CoordinateSpace n)) :
    Continuous f ↔ (∀ j, Continuous fun x => (f x).term j) ∧
      ∀ N, Continuous fun x => (f x).remainder χ N := by
  rw [continuous_iff]
  refine ⟨fun h => ⟨h.1, fun N => h.2 χ N⟩, fun h => ⟨h.1, fun χ' N => ?_⟩⟩
  simp_rw [remainder_eq_remainder_add_sum_cutoffSymbolSubCLM χ N _ χ']
  exact (h.2 N).add (continuous_finsetSum _ fun j _ =>
    (cutoffSymbolSubCLM (m - N) χ χ').continuous.comp (h.1 j))

end Families

/-! ### Continuity of the operations on classical symbols -/

section Operations

variable (χ : FrequencyCutoff (CoordinateSpace n))

/-- The leading term of the classical symbol `χ(ξ) a(x, ξ)` is `a`. -/
private theorem term_zero_ofHomogeneous
    (a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) :
    (ofHomogeneous χ a).term 0 = a.castDegree (by simp) := by
  ext1
  rw [← coefficient_principal, principal_ofHomogeneous, coefficient_castDegree]

/-- The remainder of the classical symbol `χ(ξ) a(x, ξ)` after its leading term vanishes. -/
private theorem remainder_ofHomogeneous_succ
    (a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) (N : ℕ) :
    (ofHomogeneous χ a).remainder χ (N + 1) = 0 :=
  Symbol.ext <| funext fun p => by
    simp [Finset.sum_range_succ', term_zero_ofHomogeneous]

/-- **Continuous quantization of principal symbols.** The classical symbol `χ(ξ) a(x, ξ)` of a
homogeneous symbol `a` of degree `m` depends continuously on `a`. -/
theorem continuous_ofHomogeneous :
    Continuous (ofHomogeneous χ : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m →
      ClassicalSymbol n V W m) := by
  refine (continuous_iff_of_cutoff χ).2 ⟨fun j => ?_, fun N => ?_⟩
  · cases j with
    | zero => simpa only [term_zero_ofHomogeneous] using continuous_castDegree (V := V) (W := W) _
    | succ j => simpa only [term_ofHomogeneous_succ] using continuous_const
  · cases N with
    | zero =>
      -- Before any term is removed, the remainder is the cut-off term itself.
      have h (a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) :
          (ofHomogeneous χ a).remainder χ 0 = Symbol.inclusion (by simp) (cutoffSymbol χ a) :=
        Symbol.ext <| funext fun p => by simp
      simp only [h]
      exact (Symbol.continuous_inclusion _).comp (continuous_cutoffSymbol V W m χ)
    | succ N => simpa only [remainder_ofHomogeneous_succ] using continuous_const

variable (n V W m) in
/-- The classical symbol `a ↦ χ(ξ) a(x, ξ)` of a homogeneous symbol, as a continuous linear map. -/
def ofHomogeneousCLM :
    HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m →L[ℂ] ClassicalSymbol n V W m
    where
  toFun := ofHomogeneous χ
  map_add' a b := ext (by simp)
  map_smul' c a := ext (by simp)
  cont := continuous_ofHomogeneous χ

@[simp]
theorem ofHomogeneousCLM_apply
    (a : HomogeneousSymbol (CoordinateSpace n) (CoordinateSpace n) V W m) :
    ofHomogeneousCLM n V W m χ a = ofHomogeneous χ a :=
  (rfl)

/-- The quantization `a ↦ χ(ξ) a(x, ξ)` is a continuous right inverse of the principal symbol. -/
@[simp]
theorem principalCLM_comp_ofHomogeneousCLM :
    (principalCLM n V W m).comp (ofHomogeneousCLM n V W m χ) = ContinuousLinearMap.id ℂ _ :=
  ContinuousLinearMap.ext fun a => by simp

variable (k : ℕ) (hk : m' = m - k) (b : ClassicalSymbol n V W m')

/-- After `k + M` terms, the remainder of the inclusion of a classical symbol `b` of order
`m - k` is the remainder of `b` after `M` terms. -/
theorem remainder_inclusion_add (M : ℕ) :
    (inclusion k hk b).remainder χ (k + M) =
      Symbol.inclusion (le_of_eq (by rw [hk]; push_cast; ring)) (b.remainder χ M) :=
  Symbol.ext <| funext fun p => by
    simp only [coefficient_remainder, toSymbol_inclusion, Symbol.coefficient_inclusion,
      Finset.sum_range_add]
    rw [Finset.sum_eq_zero fun j hj => by
      simp [term_inclusion_of_lt k hk b (Finset.mem_range.1 hj)], zero_add]
    simp

/-- Before `k` terms, the remainder of the inclusion of a classical symbol `b` of order `m - k` is
the full symbol of `b`. -/
theorem remainder_inclusion_of_lt {N : ℕ} (hN : N < k) :
    (inclusion k hk b).remainder χ N =
      Symbol.inclusion (by rw [hk]; gcongr) b.toSymbol :=
  Symbol.ext <| funext fun p => by
    simp only [coefficient_remainder, toSymbol_inclusion, Symbol.coefficient_inclusion]
    rw [Finset.sum_eq_zero fun j hj => by
      simp [term_inclusion_of_lt k hk b ((Finset.mem_range.1 hj).trans hN)], sub_zero]

/-- The inclusion of the classical symbols of order `m - k` into those of order `m` is
continuous. -/
theorem continuous_inclusion : Continuous (inclusion (n := n) (V := V) (W := W) k hk) := by
  refine (continuous_iff_of_cutoff default).2 ⟨fun j => ?_, fun N => ?_⟩
  · by_cases h : k ≤ j
    · simp only [term_inclusion, h, ↓reduceDIte]
      exact (continuous_castDegree (V := V) (W := W) _).comp (continuous_term (j - k))
    · simpa only [term_inclusion, h, ↓reduceDIte] using continuous_const
  · rcases lt_or_ge N k with hN | hN
    · simp only [remainder_inclusion_of_lt default k hk _ hN]
      exact (Symbol.continuous_inclusion _).comp continuous_toSymbol
    · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
      simp only [remainder_inclusion_add default k hk]
      exact (Symbol.continuous_inclusion _).comp (continuous_remainder default M)

variable (n V W) in
/-- The inclusion of the classical symbols of order `m - k` into those of order `m`, as a
continuous linear map. -/
def inclusionCLM : ClassicalSymbol n V W m' →L[ℂ] ClassicalSymbol n V W m where
  toLinearMap := inclusion k hk
  cont := continuous_inclusion k hk

@[simp]
theorem inclusionCLM_apply : inclusionCLM n V W k hk b = inclusion k hk b :=
  (rfl)

/-- The remainders of the tail `a - χ(ξ) a_m` for the same cutoff are those of `a` after one
more term. -/
theorem remainder_tail (a : ClassicalSymbol n V W m) (N : ℕ) :
    (a.tail χ).remainder χ N =
      Symbol.inclusion (le_of_eq (by push_cast; ring)) (a.remainder χ (N + 1)) :=
  Symbol.ext <| funext fun p => by
    simp only [coefficient_remainder, coefficient_toSymbol_tail, term_tail,
      coefficient_castDegree, Symbol.coefficient_inclusion, Finset.sum_range_succ' _ N]
    abel

/-- Removing the leading term of a classical symbol is continuous. -/
theorem continuous_tail : Continuous (tail χ : ClassicalSymbol n V W m → _) := by
  refine (continuous_iff_of_cutoff χ).2 ⟨fun j => ?_, fun N => ?_⟩
  · simp only [term_tail]
    exact (continuous_castDegree (V := V) (W := W) _).comp (continuous_term (j + 1))
  · simp only [remainder_tail]
    exact (Symbol.continuous_inclusion _).comp (continuous_remainder χ (N + 1))

end Operations

end ClassicalSymbol

end TauCeti
