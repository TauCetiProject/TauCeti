/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Adjoint.Uniform.Symbol
public import TauCeti.Analysis.Pseudodifferential.Lp.BesselPotentialSpace
public import TauCeti.Analysis.Pseudodifferential.Quantization.Uniform
import TauCeti.Analysis.Pseudodifferential.Lp.SymbolContinuity

/-!
# The adjoint of a uniform symbol depends continuously on the symbol

Let `V` and `W` be complex Hilbert spaces, and give the uniform symbols of order `m` on `ℝⁿ` with
values in `V →L[ℂ] W` their Fréchet topology (`TauCeti.UniformSymbol`), whose seminorms `p_{α,β}(a)`
are the best constants in the estimates `‖∂_x^α ∂_ξ^β a(x, ξ)‖ ≤ C ⟨ξ⟩^(m - |β|)`. The formal
adjoint of `Op(a)` is the quantization of a uniform symbol `a*` of order `m`. This file shows that
`a ↦ a*` is a conjugate-linear homeomorphism, and that every truncation of the asymptotic expansion

`a* = ∑_{k < N} a_k + R_N(a)`, `a_k = ((-i)^k / k!) ∑_{|w| = k} (∂_x^w ∂_ξ^w a)†`,

depends continuously on `a` with the orders it claims: the term `a_k` in the uniform symbols of
order `m - k`, and the remainder `R_N(a)` in those of order `m - N`. The statement about `R_N` is
stronger than what follows from the continuity of `a*` and of the terms, which only gives continuity
in the uniform symbols of order `m`.

On operators this says that the error `Op(a*) - ∑_{k < N} Op(a_k)` maps `H^{s,p}` to
`H^{s - m + N,p}` for `1 < p < ∞`, with norm at most a constant times finitely many of the
seminorms of `a`.

No support condition is imposed. For symbols vanishing outside a fixed compact set the corresponding
statements are in `TauCeti.Analysis.Pseudodifferential.Adjoint.Continuity`.

## Main definitions

* `TauCeti.UniformSymbol.adjoint`: the map `a ↦ a*`, as a conjugate-linear homeomorphism.
* `TauCeti.UniformSymbol.adjointRemainder`: the map `a ↦ R_N(a)`, as a continuous conjugate-linear
  map to the uniform symbols of order `m - N`.
* `TauCeti.UniformSymbol.adjointTerm`: the map `a ↦ a_k`, as a continuous conjugate-linear map to
  the uniform symbols of order `m - k`.

## Main results

* `TauCeti.UniformSymbol.integral_inner_quantizeCLM_adjoint`: `∫ ⟪Op(a) u, v⟫ = ∫ ⟪u, Op(a*) v⟫`.
* `TauCeti.UniformSymbol.adjoint_eq_sum_adjointTerm_add_adjointRemainder`: the expansion of `a*`.
* `TauCeti.UniformSymbol.exists_seminorm_adjoint_le` and
  `TauCeti.UniformSymbol.exists_seminorm_adjointRemainder_le`: each seminorm of `a*` and of `R_N(a)`
  is bounded by finitely many seminorms of `a`.
* `TauCeti.UniformSymbol.exists_norm_quantizeCLM_adjoint_sub_sum_le`: the estimate of
  `Op(a*) - ∑_{k < N} Op(a_k)` from `H^{s,p}` to `H^{s - m + N,p}`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Definition 18.1.1 and
  Theorem 18.1.7.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (2.3).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal SchwartzMap

namespace TauCeti

namespace UniformSymbol

variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W] {m m' : ℝ}

/-! ### The remainders -/

variable (n V W m) in
/-- The remainder `a ↦ R_N(a)` of the adjoint expansion, as a conjugate-linear map. -/
private def adjointRemainderLinearMap (N : ℕ) :
    UniformSymbol n V W m →ₗ⋆[ℂ] UniformSymbol n W V (m - N) where
  toFun a := ⟨a.toSymbol.uniformAdjointRemainder a.isUniform N,
    Symbol.isUniform_uniformAdjointRemainder _ _ N⟩
  map_add' a b := UniformSymbol.ext (Symbol.uniformAdjointRemainder_add a.isUniform b.isUniform N)
  map_smul' c a := UniformSymbol.ext (Symbol.uniformAdjointRemainder_smul c a.isUniform N)

private theorem isBounded_adjointRemainderLinearMap (N : ℕ) :
    Seminorm.IsBounded (seminormFamily n V W m) (seminormFamily n W V (m - N))
      (adjointRemainderLinearMap n V W m N) := by
  refine Seminorm.IsBounded.of_real fun ⟨α, β⟩ ↦ ?_
  obtain ⟨s, C, hC, h⟩ :=
    Symbol.exists_norm_mixedDeriv_uniformAdjointRemainder_le (V := V) (W := W) (m := m) N α β
  refine ⟨s, C, fun a ↦ ?_⟩
  rw [seminormFamily_apply]
  refine seminorm_le_bound α β _ (mul_nonneg hC (apply_nonneg _ _)) <|
    h a.toSymbol a.isUniform _ fun i hi x ξ ↦ (le_seminorm i.1 i.2 a x ξ).trans ?_
  gcongr
  rw [← seminormFamily_apply]
  exact Seminorm.le_finset_sup_apply (p := seminormFamily n V W m) hi

/-- **The remainders of the adjoint expansion, as continuous maps.** The remainder
`R_N(a) = a* - ∑_{k < N} a_k` of the expansion of the adjoint of a uniform symbol `a` of order `m`,
as a continuous conjugate-linear map to the uniform symbols of order `m - N`. -/
def adjointRemainder (N : ℕ) : UniformSymbol n V W m →L⋆[ℂ] UniformSymbol n W V (m - N) where
  toLinearMap := adjointRemainderLinearMap n V W m N
  cont := WithSeminorms.continuous_of_isBounded withSeminorms withSeminorms _
    (isBounded_adjointRemainderLinearMap N)

@[simp]
theorem toSymbol_adjointRemainder (N : ℕ) (a : UniformSymbol n V W m) :
    (adjointRemainder N a).toSymbol = a.toSymbol.uniformAdjointRemainder a.isUniform N := (rfl)

/-- **Seminorm estimate of the remainders of the adjoint expansion.** Each seminorm of `R_N(a)`, as
a uniform symbol of order `m - N`, is at most a constant times finitely many seminorms of `a`. -/
theorem exists_seminorm_adjointRemainder_le (N : ℕ) (α β : List (Fin n)) :
    ∃ (s : Finset (List (Fin n) × List (Fin n))) (C : ℝ≥0), ∀ a : UniformSymbol n V W m,
      UniformSymbol.seminorm α β (adjointRemainder N a) ≤ C * s.sup (seminormFamily n V W m) a := by
  obtain ⟨s, C, h⟩ := isBounded_adjointRemainderLinearMap (V := V) (W := W) (m := m) N (α, β)
  exact ⟨s, C, fun a ↦ by simpa [adjointRemainder, NNReal.smul_def] using h a⟩

/-! ### The adjoint -/

variable (n V W m) in
/-- The adjoint `a ↦ a*` of uniform symbols, as a conjugate-linear map. -/
private def adjointLinearMap : UniformSymbol n V W m →ₗ⋆[ℂ] UniformSymbol n W V m where
  toFun a := ⟨a.toSymbol.uniformAdjoint a.isUniform, Symbol.isUniform_uniformAdjoint _ _⟩
  map_add' a b := UniformSymbol.ext (Symbol.uniformAdjoint_add a.isUniform b.isUniform)
  map_smul' c a := UniformSymbol.ext (Symbol.uniformAdjoint_smul c a.isUniform)

private theorem adjointLinearMap_eq_inclusion (a : UniformSymbol n V W m) :
    adjointLinearMap n V W m a = inclusion (by simp) (adjointRemainder 0 a) :=
  UniformSymbol.ext <| Symbol.ext <| by simp [adjointLinearMap]

private theorem continuous_adjointLinearMap : Continuous (adjointLinearMap n V W m) :=
  ((continuous_inclusion _).comp (adjointRemainder 0).continuous).congr
    fun a ↦ (adjointLinearMap_eq_inclusion a).symm

/-- **The adjoint of uniform symbols, as a homeomorphism.** The map `a ↦ a*` taking a uniform symbol
of order `m` to the symbol of the formal adjoint of its quantization, as a conjugate-linear
homeomorphism. Its inverse is again the adjoint (`adjoint_symm`). -/
def adjoint : UniformSymbol n V W m ≃L⋆[ℂ] UniformSymbol n W V m where
  toLinearMap := adjointLinearMap n V W m
  invFun := adjointLinearMap n W V m
  left_inv a := UniformSymbol.ext (Symbol.uniformAdjoint_uniformAdjoint a.toSymbol a.isUniform)
  right_inv a := UniformSymbol.ext (Symbol.uniformAdjoint_uniformAdjoint a.toSymbol a.isUniform)
  continuous_toFun := continuous_adjointLinearMap
  continuous_invFun := continuous_adjointLinearMap

@[simp]
theorem toSymbol_adjoint (a : UniformSymbol n V W m) :
    (adjoint a).toSymbol = a.toSymbol.uniformAdjoint a.isUniform := (rfl)

@[simp]
theorem adjoint_symm :
    (adjoint : UniformSymbol n V W m ≃L⋆[ℂ] UniformSymbol n W V m).symm = adjoint := (rfl)

/-- The adjoint is an involution: `(a*)* = a`. -/
@[simp]
theorem adjoint_adjoint (a : UniformSymbol n V W m) : adjoint (adjoint a) = a :=
  adjoint.symm_apply_apply a

/-- `Op(a*)` is the formal adjoint of `Op(a)`: `∫ ⟪Op(a) u, v⟫ = ∫ ⟪u, Op(a*) v⟫` for Schwartz
functions `u` and `v`. -/
theorem integral_inner_quantizeCLM_adjoint (a : UniformSymbol n V W m)
    (u : 𝓢(CoordinateSpace n, V)) (v : 𝓢(CoordinateSpace n, W)) :
    ∫ x, inner ℂ (quantizeCLM n V W m a u x) (v x) =
      ∫ x, inner ℂ (u x) (quantizeCLM n W V m (adjoint a) v x) := by
  simpa only [quantizeCLM_apply, toSymbol_adjoint] using
    Symbol.integral_inner_quantizeUniformCLM_uniformAdjoint a.toSymbol a.isUniform u v

/-- The adjoint commutes with the order inclusions. -/
@[simp]
theorem adjoint_inclusion (h : m ≤ m') (a : UniformSymbol n V W m) :
    adjoint (inclusion h a) = inclusion h (adjoint a) :=
  UniformSymbol.ext <| by
    simpa only [toSymbol_adjoint, toSymbol_inclusion] using
      Symbol.uniformAdjoint_inclusion h a.toSymbol a.isUniform

/-- Frequency derivatives commute with the adjoint: `∂_{ξⱼ} a* = (∂_{ξⱼ} a)*`. -/
@[simp]
theorem frequencyDeriv_adjoint (j : Fin n) (a : UniformSymbol n V W m) :
    frequencyDeriv j (adjoint a) = adjoint (frequencyDeriv j a) :=
  UniformSymbol.ext (by simp)

/-- Position derivatives commute with the adjoint: `∂_{xⱼ} a* = (∂_{xⱼ} a)*`. -/
@[simp]
theorem spatialDeriv_adjoint (j : Fin n) (a : UniformSymbol n V W m) :
    spatialDeriv j (adjoint a) = adjoint (spatialDeriv j a) :=
  UniformSymbol.ext (by simp)

/-- **Seminorm estimate of the adjoint.** Each seminorm of `a*` is at most a constant times finitely
many seminorms of the uniform symbol `a`. -/
theorem exists_seminorm_adjoint_le (α β : List (Fin n)) :
    ∃ (s : Finset (List (Fin n) × List (Fin n))) (C : ℝ≥0), ∀ a : UniformSymbol n V W m,
      UniformSymbol.seminorm α β (adjoint a) ≤ C * s.sup (seminormFamily n V W m) a := by
  obtain ⟨s, C, h⟩ := exists_seminorm_adjointRemainder_le (V := V) (W := W) (m := m) 0 α β
  refine ⟨s, C, fun a ↦ le_trans ?_ (h a)⟩
  exact (congrArg _ (adjointLinearMap_eq_inclusion a)).trans_le (seminorm_inclusion_le _ α β _)

/-! ### The terms and the expansion -/

variable (n V W m) in
/-- The term `a ↦ a_k` of the adjoint expansion, as a conjugate-linear map. -/
private def adjointTermLinearMap (k : ℕ) :
    UniformSymbol n V W m →ₗ⋆[ℂ] UniformSymbol n W V (m - k) where
  toFun a := ⟨a.toSymbol.adjointTerm k, a.isUniform.adjointTerm k⟩
  map_add' a b := UniformSymbol.ext (Symbol.adjointTerm_add a.toSymbol b.toSymbol k)
  map_smul' c a := UniformSymbol.ext (Symbol.adjointTerm_smul c a.toSymbol k)

/-- The term `a_k` is the difference of two successive remainders. -/
private theorem adjointTermLinearMap_eq_sub (k : ℕ) (a : UniformSymbol n V W m) :
    adjointTermLinearMap n V W m k a =
      adjointRemainder k a - inclusion (by push_cast; linarith) (adjointRemainder (k + 1) a) :=
  UniformSymbol.ext <| Symbol.ext <| by
    simp [adjointTermLinearMap, Finset.sum_range_succ]

/-- **The terms of the adjoint expansion, as continuous maps.** The term
`a_k = ((-i)^k / k!) ∑_{|w| = k} (∂_x^w ∂_ξ^w a)†` of the expansion of the adjoint of a uniform
symbol `a` of order `m`, as a continuous conjugate-linear map to the uniform symbols of order
`m - k`. -/
def adjointTerm (k : ℕ) : UniformSymbol n V W m →L⋆[ℂ] UniformSymbol n W V (m - k) where
  toLinearMap := adjointTermLinearMap n V W m k
  cont := ((adjointRemainder k).continuous.sub
    ((continuous_inclusion _).comp (adjointRemainder (k + 1)).continuous)).congr
      fun a ↦ (adjointTermLinearMap_eq_sub k a).symm

@[simp]
theorem toSymbol_adjointTerm (k : ℕ) (a : UniformSymbol n V W m) :
    (adjointTerm k a).toSymbol = a.toSymbol.adjointTerm k := (rfl)

/-- Passing from the remainder after `k` terms to the one after `k + 1` terms splits off the term
`a_k`: `R_k(a) = a_k + R_{k + 1}(a)`. -/
theorem adjointRemainder_eq_adjointTerm_add (k : ℕ) (a : UniformSymbol n V W m) :
    adjointRemainder k a = adjointTerm k a +
      inclusion (by push_cast; linarith) (adjointRemainder (k + 1) a) :=
  sub_eq_iff_eq_add.1 (adjointTermLinearMap_eq_sub k a).symm

/-- **The expansion of the adjoint with remainder.** For every `N`, the adjoint of a uniform symbol
`a` of order `m` is `a* = ∑_{k < N} a_k + R_N(a)`, where the term `a_k = adjointTerm k a` has order
`m - k` and the remainder `R_N(a) = adjointRemainder N a` has order `m - N`. -/
theorem adjoint_eq_sum_adjointTerm_add_adjointRemainder (N : ℕ) (a : UniformSymbol n V W m) :
    adjoint a = ∑ k ∈ Finset.range N, inclusion (sub_le_self _ (Nat.cast_nonneg k))
      (adjointTerm k a) + inclusion (sub_le_self _ (Nat.cast_nonneg N)) (adjointRemainder N a) :=
  UniformSymbol.ext <| by
    simpa using Symbol.uniformAdjoint_eq_sum_adjointTerm_add_uniformAdjointRemainder
      a.toSymbol a.isUniform N

/-! ### The truncated expansion on operators -/

/-- The error of the truncated adjoint expansion on Schwartz functions is the quantization of the
remainder: `Op(a*) - ∑_{k < N} Op(a_k) = Op(R_N(a))`. -/
theorem quantizeCLM_adjoint_sub_sum (N : ℕ) (a : UniformSymbol n V W m) :
    quantizeCLM n W V m (adjoint a) -
        ∑ k ∈ Finset.range N, quantizeCLM n W V (m - k) (adjointTerm k a) =
      quantizeCLM n W V (m - N) (adjointRemainder N a) := by
  rw [adjoint_eq_sum_adjointTerm_add_adjointRemainder N a, map_add, map_sum]
  simp only [quantizeCLM_inclusion, add_sub_cancel_left]

/-- **The truncated adjoint expansion on `H^{s,p}`.** Let `1 < p < ∞` and let `s` be real. For every
`N`, the error `Op(a*) - ∑_{k < N} Op(a_k)` maps `H^{s,p}` to `H^{s - (m - N),p}`, with norm at most
a constant times finitely many seminorms of the uniform symbol `a` of order `m`. -/
theorem exists_norm_quantizeCLM_adjoint_sub_sum_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ ∞) (s : ℝ) (N : ℕ) :
    ∃ (t : Finset (List (Fin n) × List (Fin n))) (C : ℝ≥0), ∀ (a : UniformSymbol n V W m)
      (u : 𝓢(CoordinateSpace n, W)),
      ‖SchwartzMap.toBesselPotentialSpaceCLM (s - (m - N)) p
          (quantizeCLM n W V m (adjoint a) u -
            ∑ k ∈ Finset.range N, quantizeCLM n W V (m - k) (adjointTerm k a) u)‖ ≤
        C * t.sup (seminormFamily n V W m) a * ‖SchwartzMap.toBesselPotentialSpaceCLM s p u‖ := by
  obtain ⟨t', C', h'⟩ := exists_norm_quantizeUniformBesselPotentialSpace_le (n := n) (V := W)
    (W := V) (m := m - N) s hp hp_top
  obtain ⟨C, t, h⟩ := Seminorm.isBounded_sup
    (isBounded_adjointRemainderLinearMap (n := n) (V := V) (W := W) (m := m) N) t'
  refine ⟨t, C' * C, fun a u ↦ ?_⟩
  have hu := congr($(quantizeCLM_adjoint_sub_sum N a) u)
  rw [sub_apply, sum_apply] at hu
  rw [hu, quantizeCLM_apply,
    ← Symbol.quantizeUniformBesselPotentialSpace_toBesselPotentialSpaceCLM _ s hp hp_top u]
  refine ContinuousLinearMap.le_of_opNorm_le _ ((h' (adjointRemainder N a)).trans ?_) _
  rw [NNReal.coe_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h a) C'.coe_nonneg

end UniformSymbol

end TauCeti
