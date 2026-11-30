/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Composition.Expansion
public import TauCeti.Analysis.Pseudodifferential.Sobolev
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Parametrix

/-!
# The left parametrix of `1 - r Op(p)` as an operator

Let `p` be a symbol of order `d` with values in the endomorphisms of a Banach space `V`, vanishing
at the positions outside a compact set, and parameter-elliptic on an open set `R` of reciprocal
spectral parameters `r = 1 / λ` (`TauCeti.Symbol.IsParameterElliptic`). In the weakly parametric
calculus of Grubb and Seeley, the normalized resolvent `(1 - r A)⁻¹ = -λ (A - λ)⁻¹` of the operator
`A = Op(p)` is approximated by the quantization of a left parametrix of `1 - r p`: the truncation
`Bₙ = ∑_{j < N} qⱼ` of its formal left parametrix
(`TauCeti.WeakParameterSymbol.leftNormalizedResolventParametrix`), or an asymptotic sum `b` of all
its terms `qⱼ`, both weakly parameter-dependent symbols of frequency order `0`. This file turns the
symbol identities of `TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Parametrix` into
identities of operators on Schwartz functions, with remainders controlled uniformly in the
parameter: for every `r ∈ R`,

`Op(Bₙ(r)) (u - r Op(p) u) = u + r Op(T(r)) u`,

where the symbols `T(r)` of order `d - N` have every seminorm bounded uniformly in `r ∈ R`, and
similarly `Op(b(r)) (u - r Op(p) u) = u + Op(ρ(r)) u + r Op(T(r)) u` with `ρ` weakly
parameter-dependent of frequency order `-K` and `T(r)` of order `d - K`. When `V` is a Hilbert
space and `ψ` is a smooth function of compact support in the position, the remainder operators
`Op(ψ T(r)) : H^s → H^{s + N - d}` have norms bounded uniformly in `r ∈ R`
(`TauCeti.Symbol.exists_norm_quantizeSobolev_smulLeft_le`): the error of the truncated parametrix
is `O(‖r‖) = O(‖λ‖⁻¹)`, with a gain of `N - d` Sobolev orders.

Two expansions enter. The composition `Op(Bₙ(r)) Op(p) = Op(Bₙ(r) # p)` is expanded to `N` terms
with the remainder `R_N(Bₙ(r), p)` of order `d - N`. Its seminorms are bounded by products of
seminorms of `Bₙ(r)` and of `p` (`TauCeti.Symbol.exists_seminorm_sharpRemainder_le`), hence
uniformly in `r`. The first `N` terms of the expansion of `Bₙ(r)` with the symbol `1 - r p` add up
to `1 + r σ(r)` for a weakly parameter-dependent `σ` of frequency order `d - N`, and only the term
without derivatives sees the constant `1`. The remainder symbol is `T(r) = σ(r) - R_N(Bₙ(r), p)`.

## Main results

* `TauCeti.WeakParameterSymbol.bddAbove_seminorm_sharpRemainder_toSymbol`: the remainders of the
  composition expansions of the values of a weakly parameter-dependent symbol with a fixed symbol
  of compact spatial support are bounded uniformly in the parameter.
* `exists_quantizeSchwartzValue_leftNormalizedResolventParametrix_eq_add`, in the namespace
  `TauCeti.WeakParameterSymbol`: the truncated left parametrix identity, with a remainder of order
  `d - N` bounded uniformly in the parameter.
* `exists_quantizeSchwartzValue_eq_add_of_isAsymptoticSum_leftNormalizedResolventTerms`, in the
  namespace `TauCeti.WeakParameterSymbol`: the same for an asymptotic sum of the terms of the
  formal left parametrix.

## References

* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1 (the parametrix of a
  parameter-elliptic family).
* G. Grubb and L. Hansen, *Complex powers of resolvents of pseudodifferential operators*,
  Comm. Partial Differential Equations 27 (2002), §2.
-/

public section

noncomputable section

open Finset TopologicalSpace
open scoped SchwartzMap

namespace TauCeti

namespace WeakParameterSymbol

variable {n : ℕ} {R : Opens ℂ}

/-! ### Uniform bounds for the composition remainder -/

section Remainder

variable {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [CompleteSpace W] [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
  {d μ ν : ℝ}

/-- **Uniform bounds for the composition remainder.** For a weakly parameter-dependent symbol `c`
and a symbol `b` with compact spatial support, the remainders
`R_N(c(r), b) = c(r) # b - ∑_{k < N} sharpTerm c(r) b k` of the composition expansions of the
values of `c` with `b`, symbols of order `μ + ν - N`, have every seminorm bounded uniformly in the
parameter `r ∈ R`. -/
theorem bddAbove_seminorm_sharpRemainder_toSymbol (c : WeakParameterSymbol n R W U d μ)
    {b : Symbol n V W ν} (hb : b.HasCompactSpatialSupport) (N : ℕ)
    (K : Compacts (CoordinateSpace n)) (α β : List (Fin n)) :
    BddAbove (Set.range fun r : R ↦
      Symbol.seminorm K α β ((c.toSymbol r.property).sharpRemainder b hb N)) := by
  obtain ⟨K₀, hK₀, hbK₀⟩ := Symbol.hasCompactSpatialSupport_iff.1 hb
  obtain ⟨s, t, C, hC, hR⟩ := Symbol.exists_seminorm_sharpRemainder_le (U := U) (V := V)
    (W := W) (m' := μ) (m := ν) ⟨K₀, hK₀⟩ K N α β
  choose M hM using fun i : List (Fin n) × List (Fin n) ↦ c.bddAbove_seminorm_toSymbol K i.1 i.2
  refine ⟨C * (∑ i ∈ s, M i) * ∑ i ∈ t, Symbol.seminorm ⟨K₀, hK₀⟩ i.1 i.2 b, ?_⟩
  rintro _ ⟨r, rfl⟩
  refine (hR _ _ _ hbK₀).trans ?_
  gcongr with i
  exact hM i ⟨r, rfl⟩

end Remainder

/-! ### The left parametrix as an operator -/

section Operator

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {d : ℝ}
  {p : Symbol n V V d} {hp : p.IsParameterElliptic R}

omit [CompleteSpace V] in
/-- A symbol with coefficient `1 - r p`, at the order `max 0 d`. -/
private theorem exists_coefficient_eq_one_sub_smul (r : ℂ) :
    ∃ a : Symbol n V V (max 0 d), a.coefficient = fun q ↦ 1 - r • p.coefficient q :=
  ⟨Symbol.inclusion (le_max_left 0 d) (Symbol.const 1) - r • Symbol.inclusion (le_max_right 0 d) p,
    funext fun q ↦ by simp [Symbol.coefficient_const]⟩

omit [CompleteSpace V] in
/-- If two families of symbols have uniformly bounded seminorms, so does their difference, taken
at the order of the first. -/
private theorem bddAbove_seminorm_sub_inclusion {ι : Type*} {μ ν : ℝ} (h : μ ≤ ν)
    {f : ι → Symbol n V V ν} {g : ι → Symbol n V V μ} {K : Compacts (CoordinateSpace n)}
    {α β : List (Fin n)} (hf : BddAbove (Set.range fun i ↦ Symbol.seminorm K α β (f i)))
    (hg : BddAbove (Set.range fun i ↦ Symbol.seminorm K α β (g i))) :
    BddAbove (Set.range fun i ↦ Symbol.seminorm K α β (f i - Symbol.inclusion h (g i))) := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨M', hM'⟩ := hg
  refine ⟨M + M', ?_⟩
  rintro _ ⟨i, rfl⟩
  exact (map_sub_le_add _ _ _).trans (add_le_add (hM ⟨i, rfl⟩)
    ((Symbol.seminorm_inclusion_le _ _ _ _ _).trans (hM' ⟨i, rfl⟩)))

/-- The operator identity behind both parametrices. Let `c` be weakly parameter-dependent, and
suppose that at `r ∈ R` the first `N` composition terms of `c(r)` with `1 - r p` add up to the
identity plus a symbol `E`. Then `Op(c(r)) (u - r Op(p) u) = u + Op(E) u - r Op(R_N(c(r), p)) u`,
where `R_N(c(r), p)` is the remainder of the composition expansion of `c(r)` with `p`. -/
private theorem quantizeSchwartzValue_sub_smul_eq_add {μ ν : ℝ}
    (c : WeakParameterSymbol n R V V d μ) (hpc : p.HasCompactSpatialSupport) (N : ℕ) {r : ℂ}
    (hr : r ∈ R) (E : Symbol n V V ν)
    (hE : ∀ q, c.coefficient q r - r • ∑ k ∈ range N,
      (c.sharpTerm (ofSymbol p : WeakParameterSymbol n R V V d d) k).coefficient q r =
        ContinuousLinearMap.id ℂ V + E.coefficient q)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (c.toSymbol hr).coefficient
        (u - r • (hpc.hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
          (p.contDiff_quantizeSchwartzValue u)) x =
      u x + quantizeSchwartzValue E.coefficient u x -
        r • quantizeSchwartzValue ((c.toSymbol hr).sharpRemainder p hpc N).coefficient u x := by
  set cr := c.toSymbol hr
  -- The symbol identity `c(r) - r (c(r) # p) = 1 + E - r R_N(c(r), p)`.
  have hsym (q : CoordinateSpace n × CoordinateSpace n) :
      cr.coefficient q + (-r) • (cr.sharp p hpc).coefficient q =
        ContinuousLinearMap.id ℂ V + E.coefficient q +
          (-r) • (cr.sharpRemainder p hpc N).coefficient q := by
    have h : (cr.sharp p hpc).coefficient q = ∑ k ∈ range N,
        (c.sharpTerm (ofSymbol p : WeakParameterSymbol n R V V d d) k).coefficient q r +
          (cr.sharpRemainder p hpc N).coefficient q := by
      rw [Symbol.coefficient_sharpRemainder, Pi.sub_apply, Finset.sum_apply]
      simp [cr, ← coefficient_toSymbol _ hr, toSymbol_sharpTerm, toSymbol_ofSymbol]
    rw [h, ← hE q, coefficient_toSymbol]
    simp only [neg_smul, smul_add]
    abel
  obtain ⟨C, -, hC⟩ := cr.exists_bound_coefficient_slice x
  -- `E - r R_N(c(r), p)`, at a common order.
  set F := Symbol.inclusion (le_max_left ν (μ + d - N)) E +
    Symbol.inclusion (le_max_right ν (μ + d - N)) ((-r) • cr.sharpRemainder p hpc N)
  calc _ = quantizeSchwartzValue (cr.coefficient + ((-r) • cr.sharp p hpc).coefficient) u x := by
        rw [Symbol.quantizeSchwartzValue_coefficient_add, Symbol.coefficient_smul,
          quantizeSchwartzValue_smul_left,
          Symbol.quantizeSchwartzValue_sharp_eq_quantizeSchwartzValue hpc, sub_eq_add_neg,
          ← neg_smul, quantizeSchwartzValue_add_right
            (cr.continuous_coefficient_slice x).aestronglyMeasurable hC,
          quantizeSchwartzValue_smul_right]
    _ = quantizeSchwartzValue ((Symbol.const (ContinuousLinearMap.id ℂ V)).coefficient +
        F.coefficient) u x := by
        congr 1
        funext q
        simpa [F, Symbol.coefficient_const, add_assoc] using hsym q
    _ = _ := by
        rw [Symbol.quantizeSchwartzValue_coefficient_add, Symbol.coefficient_add,
          Symbol.quantizeSchwartzValue_coefficient_add]
        simp only [Symbol.quantizeSchwartzValue_const, Symbol.coefficient_inclusion,
          Symbol.coefficient_smul, quantizeSchwartzValue_smul_left, ContinuousLinearMap.id_apply]
        module

/-- **The truncated left parametrix of `1 - r Op(p)`.** Let `p` be a symbol of order `d`,
vanishing at the positions outside a compact set and parameter-elliptic on `R`, and let `N ≥ 1`.
There are symbols `T(r)` of order `d - N`, one for each `r ∈ R`, with every seminorm bounded
uniformly in `r`, such that the quantization of the truncated left parametrix `Bₙ` of `1 - r p`
satisfies, for every Schwartz function `u`,

`Op(Bₙ(r)) (u - r Op(p) u) = u + r Op(T(r)) u`. -/
theorem exists_quantizeSchwartzValue_leftNormalizedResolventParametrix_eq_add
    (hpc : p.HasCompactSpatialSupport) {N : ℕ} (hN : N ≠ 0) :
    ∃ T : R → Symbol n V V (d - N),
      (∀ (K : Compacts (CoordinateSpace n)) (α β : List (Fin n)),
        BddAbove (Set.range fun r ↦ Symbol.seminorm K α β (T r))) ∧
      ∀ (r : R) (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n),
        quantizeSchwartzValue
            ((leftNormalizedResolventParametrix p hp N).toSymbol r.property).coefficient
            (u - (r : ℂ) • (hpc.hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
              (p.contDiff_quantizeSchwartzValue u)) x =
          u x + (r : ℂ) • quantizeSchwartzValue (T r).coefficient u x := by
  obtain ⟨σ, hσ⟩ :=
    exists_sum_coefficient_sharpTerm_leftNormalizedResolventParametrix_eq_add (hp := hp) hN hN
  set B := leftNormalizedResolventParametrix p hp N
  set σ' := inclusion (by simp : d - ((min N N : ℕ) : ℝ) ≤ d - N) le_rfl σ
  have hrem : (0 : ℝ) + d - N ≤ d - N := by simp
  refine ⟨fun r ↦ σ'.toSymbol r.property -
    Symbol.inclusion hrem ((B.toSymbol r.property).sharpRemainder p hpc N),
    fun K α β ↦ bddAbove_seminorm_sub_inclusion hrem (σ'.bddAbove_seminorm_toSymbol K α β)
      (B.bddAbove_seminorm_sharpRemainder_toSymbol hpc N K α β), fun ⟨r, hr⟩ u x ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_coefficient_eq_one_sub_smul (p := p) r
  rw [quantizeSchwartzValue_sub_smul_eq_add B hpc N hr (r • σ'.toSymbol hr) fun q ↦ by
      rw [← sum_coefficient_sharpTerm_of_coefficient_eq_one_sub_smul B hr ha hN q, hσ hr ha q]
      simp [σ']]
  simp only [Symbol.coefficient_smul, quantizeSchwartzValue_smul_left, Symbol.coefficient_sub,
    Symbol.quantizeSchwartzValue_coefficient_sub, Symbol.coefficient_inclusion, smul_sub]
  abel

/-- **A left parametrix of `1 - r Op(p)`.** Let `p` be a symbol of order `d`, vanishing at the
positions outside a compact set and parameter-elliptic on `R`, and let `b` be an asymptotic sum of
the terms `qⱼ` of the formal left parametrix of `1 - r p`. For every `K ≥ 1` there are a weakly
parameter-dependent symbol `ρ` of frequency order `-K` and symbols `T(r)` of order `d - K`, one for
each `r ∈ R`, with every seminorm bounded uniformly in `r`, such that for every Schwartz function
`u`

`Op(b(r)) (u - r Op(p) u) = u + Op(ρ(r)) u + r Op(T(r)) u`. -/
theorem exists_quantizeSchwartzValue_eq_add_of_isAsymptoticSum_leftNormalizedResolventTerms
    (hpc : p.HasCompactSpatialSupport) {b : WeakParameterSymbol n R V V d (-((0 : ℕ) : ℝ))}
    (hb : b.IsAsymptoticSum (leftNormalizedResolventTerms p hp)) {K : ℕ} (hK : K ≠ 0) :
    ∃ (ρ : WeakParameterSymbol n R V V d (-(K : ℝ))) (T : R → Symbol n V V (d - K)),
      (∀ (L : Compacts (CoordinateSpace n)) (α β : List (Fin n)),
        BddAbove (Set.range fun r ↦ Symbol.seminorm L α β (T r))) ∧
      ∀ (r : R) (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n),
        quantizeSchwartzValue (b.toSymbol r.property).coefficient
            (u - (r : ℂ) • (hpc.hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
              (p.contDiff_quantizeSchwartzValue u)) x =
          u x + quantizeSchwartzValue (ρ.toSymbol r.property).coefficient u x +
            (r : ℂ) • quantizeSchwartzValue (T r).coefficient u x := by
  obtain ⟨ρ, σ, hσ⟩ :=
    exists_sum_coefficient_sharpTerm_eq_add_of_isAsymptoticSum_leftNormalizedResolventTerms hb hK
  have hrem : -((0 : ℕ) : ℝ) + d - K ≤ d - K := by simp
  refine ⟨ρ, fun r ↦
    σ.toSymbol r.property -
      Symbol.inclusion hrem ((b.toSymbol r.property).sharpRemainder p hpc K),
    fun L α β ↦ bddAbove_seminorm_sub_inclusion hrem (σ.bddAbove_seminorm_toSymbol L α β)
      (b.bddAbove_seminorm_sharpRemainder_toSymbol hpc K L α β), fun ⟨r, hr⟩ u x ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_coefficient_eq_one_sub_smul (p := p) r
  -- `ρ(r) + r σ(r)`, at a common order.
  set E := Symbol.inclusion (le_max_left (-(K : ℝ)) (d - K)) (ρ.toSymbol hr) +
    Symbol.inclusion (le_max_right (-(K : ℝ)) (d - K)) (r • σ.toSymbol hr)
  rw [quantizeSchwartzValue_sub_smul_eq_add b hpc K hr E fun q ↦ by
      rw [← sum_coefficient_sharpTerm_of_coefficient_eq_one_sub_smul b hr ha hK q, hσ hr ha q]
      simp [E, add_assoc],
    Symbol.coefficient_add, Symbol.quantizeSchwartzValue_coefficient_add]
  simp only [Symbol.coefficient_inclusion, Symbol.coefficient_smul, quantizeSchwartzValue_smul_left,
    Symbol.coefficient_sub, Symbol.quantizeSchwartzValue_coefficient_sub, smul_sub]
  abel

end Operator

end WeakParameterSymbol

end TauCeti
