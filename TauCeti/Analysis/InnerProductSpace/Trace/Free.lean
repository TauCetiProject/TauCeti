/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Trace
public import TauCeti.LinearAlgebra.Trace.Basic
public import TauCeti.Topology.Algebra.Module.Trace
import TauCeti.Algebra.Star.SelfAdjoint.BaseChange
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Trace
import TauCeti.Analysis.InnerProductSpace.Positive.Definite
import TauCeti.LinearAlgebra.Complex.Module

/-!
# Trace-free self-adjoint endomorphisms

For a finite-dimensional inner product space `E` over `𝕜 = ℝ` or `ℂ`, the trace of the adjoint
of an endomorphism is the conjugate of its trace (`LinearMap.trace_adjoint`), so the trace pairing
`tr (T U)` of two self-adjoint endomorphisms is real. Consequently the
**trace-free part** `T - (tr T / n) Id`, `n = dim E`, of an endomorphism `T`
(`TauCeti.traceFreePart`) is again self-adjoint when `T` is. It is the projection of `T` onto the
trace-free endomorphisms along the scalars: it is idempotent, kills `Id` and fixes every
trace-free `T`, and it is orthogonal for the trace pairing `(T, U) ↦ tr (T U)` and for the
Hilbert–Schmidt product `(T, U) ↦ tr (T* U)`.

Over `ℂ`, the trace-free self-adjoint endomorphisms form a real subspace
`TauCeti.traceFreeSelfAdjoint E` of dimension `n² - 1`: the self-adjoint endomorphisms are a real
form of all endomorphisms, so they have real dimension `n²`, and the real trace is a nonzero real
functional on them. In complex dimension two this is the three-dimensional real space
`{T : T* = T, tr T = 0}`, the target of Clifford multiplication by imaginary self-dual two-forms on
the positive half-spinors of a four-dimensional `Spinᶜ` structure, on which the Hilbert–Schmidt
pairing `tr (T* U) = tr (T U)` is real.

## Main definitions

* `TauCeti.traceFreePart 𝕜 E`: the linear projection `T ↦ T - (tr T / n) Id` onto the trace-free
  endomorphisms.
* `TauCeti.traceFreeSelfAdjoint E`: the real subspace of trace-free self-adjoint endomorphisms of a
  complex inner product space.

## Main results

* `LinearMap.trace_adjoint`, `ContinuousLinearMap.trace_adjoint`: `tr T* = conj (tr T)`.
* `LinearMap.trace_adjoint_comp_eq_sum_inner`: `tr (A† B) = ∑ᵢ ⟪A bᵢ, B bᵢ⟫` for every
  orthonormal basis `(bᵢ)`.
* `LinearMap.trace_adjoint_comp_self_eq_sum_norm_apply_sq`: `tr (A† A) = ∑ᵢ ‖A bᵢ‖²` for every
  orthonormal basis `(bᵢ)`.
* `LinearMap.trace_eq_zero_of_inner_left_eq_neg`: a skew-adjoint endomorphism of a real inner
  product space has trace zero.
* `LinearMap.trace_comp_eq_zero_of_inner_left_eq_neg`: so does its composite `A H` with a symmetric
  endomorphism `H`.
* `IsSelfAdjoint.conj_trace`, `IsSelfAdjoint.conj_trace_mul`: the trace of a self-adjoint
  endomorphism, and the trace pairing `tr (T U)` of two of them, are real.
* `ContinuousLinearMap.traceCLM_symmPart_comp`: over `ℝ`, only the symmetric part of `A` enters
  the trace pairing `tr (A M)` with a self-adjoint `M`.
* `ContinuousLinearMap.sum_toMatrix_symmPart_mul_repr`: in an orthonormal basis, the matrix of
  the symmetric part computes the trace pairing with a self-adjoint endomorphism.
* `ContinuousLinearMap.traceCLM_comp_adjoint_comp_comp_of_comp_eq_id`: if `M N = 1`, then
  `tr ((N A N†) (M† D M)) = tr (A D)`.
* `ContinuousLinearMap.traceCLM_conj_symmPart_comp_of_comp_eq_id`: over `ℝ`, if `M N = 1` and `D`
  is self-adjoint, then `tr ((N ((A + A†) / 2) N†) (M† D M)) = tr (A D)`.
* `ContinuousLinearMap.traceCLM_comp_eq_sum_inner`: if `H f = (T f)† g`, then
  `tr (A H) = ⟪∑ᵢ T eᵢ (A† eᵢ), g⟫` for any orthonormal basis `(eᵢ)`.
* `InnerProductSpace.trace_rankOne_mul`, `InnerProductSpace.trace_mul_rankOne`: the trace pairing
  of `T` with a rank-one endomorphism, `tr (x y* T) = tr (T x y*) = ⟪y, T x⟫`.
* `TauCeti.trace_traceFreePart`, `TauCeti.traceFreePart_of_trace_eq_zero`,
  `TauCeti.traceFreePart_id`: `traceFreePart` projects onto the trace-free endomorphisms along the
  scalars.
* `TauCeti.trace_traceFreePart_mul`: the projection is orthogonal for the trace pairing, and
  `TauCeti.trace_adjoint_traceFreePart_mul`: for the Hilbert–Schmidt product `tr (T* U)`.
* `ContinuousLinearEquiv.traceFreePart_conjContinuousAlgEquiv`: conjugation by a continuous linear
  equivalence commutes with the projection.
* `TauCeti.finrank_traceFreeSelfAdjoint`: the trace-free self-adjoint endomorphisms of a complex
  inner product space of dimension `n` have real dimension `n² - 1`.
-/

public section

noncomputable section

open Module (finrank)
open scoped ComplexConjugate InnerProductSpace

namespace LinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- The trace of the adjoint of an endomorphism is the conjugate of its trace. -/
@[simp]
theorem trace_adjoint (T : E →ₗ[𝕜] E) : trace 𝕜 E T.adjoint = conj (trace 𝕜 E T) := by
  let b := stdOrthonormalBasis 𝕜 E
  simp [trace_eq_sum_inner _ b, adjoint_inner_right, map_sum]

/-- **The Hilbert–Schmidt inner product as a trace.** In an orthonormal basis `(bᵢ)` of the
source, `tr (A† B) = ∑ᵢ ⟪A bᵢ, B bᵢ⟫`. -/
theorem trace_adjoint_comp_eq_sum_inner {F ι : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] [Fintype ι] (b : OrthonormalBasis ι 𝕜 E)
    (A B : E →ₗ[𝕜] F) :
    trace 𝕜 E (A.adjoint ∘ₗ B) = ∑ i, ⟪A (b i), B (b i)⟫_𝕜 := by
  rw [trace_eq_sum_inner _ b]
  exact Finset.sum_congr rfl fun i _ ↦ adjoint_inner_right A _ _

/-- The trace of `A† A` is `∑ᵢ ‖A bᵢ‖²` for every orthonormal basis `(bᵢ)` of the source. -/
theorem trace_adjoint_comp_self_eq_sum_norm_apply_sq {F ι : Type*} [NormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F] [Fintype ι] (A : E →ₗ[𝕜] F)
    (b : OrthonormalBasis ι 𝕜 E) :
    trace 𝕜 E (adjoint A ∘ₗ A) = ((∑ i, ‖A (b i)‖ ^ 2 : ℝ) : 𝕜) := by
  rw [trace_eq_sum_inner _ b, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]

/-- A skew-adjoint endomorphism of a real inner product space, one with
`⟪A u, w⟫ = -⟪u, A w⟫`, has trace zero. -/
theorem trace_eq_zero_of_inner_left_eq_neg {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {A : V →ₗ[ℝ] V}
    (hA : ∀ u w, ⟪A u, w⟫_ℝ = -⟪u, A w⟫_ℝ) : trace ℝ V A = 0 := by
  by_cases hV : Module.Finite ℝ V
  · let b := stdOrthonormalBasis ℝ V
    rw [trace_eq_sum_inner A b]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h := hA (b i) (b i)
    rw [real_inner_comm] at h
    linarith
  · exact DFunLike.congr_fun (TauCeti.LinearMap.trace_eq_zero_of_not_finite hV) A

/-- The trace pairing `tr (A H)` of a skew-adjoint endomorphism `A`, one with
`⟪A u, w⟫ = -⟪u, A w⟫`, and a symmetric endomorphism `H` of a real inner product space vanishes. -/
theorem trace_comp_eq_zero_of_inner_left_eq_neg {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {A H : V →ₗ[ℝ] V}
    (hA : ∀ u w, ⟪A u, w⟫_ℝ = -⟪u, A w⟫_ℝ) (hH : H.IsSymmetric) : trace ℝ V (A ∘ₗ H) = 0 := by
  by_cases hV : Module.Finite ℝ V
  · -- In an orthonormal basis, `tr (A H) = -∑ᵢ ⟪A bᵢ, H bᵢ⟫`, a vanishing contraction.
    let b := stdOrthonormalBasis ℝ V
    have hAH (i) : ⟪b i, (A ∘ₗ H) (b i)⟫_ℝ = -⟪A (b i), H (b i)⟫_ℝ := by
      rw [comp_apply, hA, neg_neg]
    rw [trace_eq_sum_inner _ b]
    simpa only [hAH, Finset.sum_neg_distrib, neg_eq_zero, id_apply] using
      b.sum_inner_map_map_symmetric_eq_zero LinearMap.id A H hA hH
  · exact DFunLike.congr_fun (TauCeti.LinearMap.trace_eq_zero_of_not_finite hV) _

end LinearMap

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- The trace of the adjoint of an endomorphism is the conjugate of its trace. -/
@[simp]
theorem trace_adjoint [CompleteSpace E] (T : E →L[𝕜] E) :
    LinearMap.trace 𝕜 E (adjoint T) = conj (LinearMap.trace 𝕜 E T) := by
  let b := stdOrthonormalBasis 𝕜 E
  simp [LinearMap.trace_eq_sum_inner _ b, adjoint_inner_right, map_sum]

/-- The trace of a self-adjoint endomorphism is real. -/
theorem _root_.IsSelfAdjoint.conj_trace [CompleteSpace E] {T : E →L[𝕜] E} (hT : IsSelfAdjoint T) :
    conj (LinearMap.trace 𝕜 E T) = LinearMap.trace 𝕜 E T := by
  rw [← trace_adjoint, ← star_eq_adjoint, hT.star_eq]

/-- The trace pairing `tr (T U)` of two self-adjoint endomorphisms is real. -/
theorem _root_.IsSelfAdjoint.conj_trace_mul [CompleteSpace E] {T U : E →L[𝕜] E}
    (hT : IsSelfAdjoint T) (hU : IsSelfAdjoint U) :
    conj (LinearMap.trace 𝕜 E (T * U)) = LinearMap.trace 𝕜 E (T * U) := by
  rw [← toLinearMap_mul, ← trace_adjoint, ← star_eq_adjoint, star_mul, hT.star_eq, hU.star_eq]
  simpa using LinearMap.trace_mul_comm 𝕜 (U : E →ₗ[𝕜] E) T

open TauCeti in
/-- Only the symmetric part `(A + A†) / 2` of `A` enters the trace pairing `tr (A M)` with a
self-adjoint endomorphism `M` of a real inner product space. -/
theorem traceCLM_symmPart_comp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (A M : V →L[ℝ] V) (hM : M.adjoint = M) :
    traceCLM ℝ V (((2⁻¹ : ℝ) • (A + A.adjoint)) ∘L M) = traceCLM ℝ V (A ∘L M) := by
  -- `tr (A† M) = tr ((M A)†) = tr (M A) = tr (A M)`
  have h : traceCLM ℝ V (A.adjoint ∘L M) = traceCLM ℝ V (A ∘L M) := by
    conv_lhs => rw [← hM, ← adjoint_comp]
    rw [traceCLM_apply, trace_adjoint, RCLike.conj_to_real, ← traceCLM_apply, traceCLM_comp_comm]
  rw [smul_comp, add_comp, map_smul, map_add, h, smul_eq_mul]
  ring

open TauCeti in
/-- In an orthonormal basis `(bᵢ)`, the entries `⟪bᵢ, S bⱼ⟫` of the symmetric part
`S = (A + A†) / 2` of `A`, paired with those of a self-adjoint `H`, sum to `tr (A ∘ H)`. -/
theorem sum_toMatrix_symmPart_mul_repr {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (A H : V →L[ℝ] V) (hH : H.adjoint = H)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ V) :
    ∑ i, ∑ j, LinearMap.toMatrix b.toBasis b.toBasis
        (((2⁻¹ : ℝ) • (A + A.adjoint) : V →L[ℝ] V) : V →ₗ[ℝ] V) i j * b.repr (H (b j)) i =
      traceCLM ℝ V (A ∘L H) := by
  rw [← traceCLM_symmPart_comp A H hH, traceCLM_apply, LinearMap.trace_eq_sum_inner _ b,
    Finset.sum_comm]
  set S : V →L[ℝ] V := (2⁻¹ : ℝ) • (A + A.adjoint)
  refine Finset.sum_congr rfl fun j _ => ?_
  have hS : ∀ x y, ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ := A.isSymmetric_two_inv_smul_add_adjoint
  simp only [LinearMap.toMatrix_orthonormalBasis_apply, b.repr_apply_apply, coe_coe, coe_comp,
    Function.comp_apply, ← hS (b j)]
  simpa only [real_inner_comm (b _) (S (b j))] using b.sum_inner_mul_inner (S (b j)) (H (b j))

open TauCeti in
/-- Conjugating the trace pairing by a one-sided inverse pair and its adjoint: if `M ∘ N = 1`,
then `tr ((N A N†) ∘ (M† D M)) = tr (A D)`. -/
theorem traceCLM_comp_adjoint_comp_comp_of_comp_eq_id [CompleteSpace E] {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W] [CompleteSpace W]
    {M : W →L[𝕜] E} {N : E →L[𝕜] W} (h : M ∘L N = ContinuousLinearMap.id 𝕜 E)
    (A D : E →L[𝕜] E) :
    traceCLM 𝕜 W ((N ∘L A ∘L N.adjoint) ∘L (M.adjoint ∘L D ∘L M)) =
      traceCLM 𝕜 E (A ∘L D) := by
  have hNM (y : E) : N.adjoint (M.adjoint y) = y := by
    simpa using congrArg (fun T => T y)
      (show N.adjoint ∘L M.adjoint = ContinuousLinearMap.id 𝕜 E by
        rw [← adjoint_comp, h, adjoint_id])
  rw [← traceCLM_comp_comp_of_comp_eq_id h (A ∘L D)]
  congr 1
  ext z
  simp [hNM]

open TauCeti in
/-- **The trace pairing after a linear change of variables.** Over `ℝ`, if `M ∘ N = 1` and `D` is
self-adjoint, then `tr ((N ((A + A†) / 2) N†) ∘ (M† D M)) = tr (A D)`. With `M = e` and
`N = e⁻¹`, this turns an equation `tr (A D²u) = f` into one for `u ∘ e`, whose Hessian is
`e† D²u(e ·) e`, with the coefficient `e⁻¹ ((A + A†) / 2) e⁻†`. -/
theorem traceCLM_conj_symmPart_comp_of_comp_eq_id {V W : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {M : W →L[ℝ] V} {N : V →L[ℝ] W}
    (h : M ∘L N = ContinuousLinearMap.id ℝ V) (A D : V →L[ℝ] V) (hD : D.adjoint = D) :
    traceCLM ℝ W ((N ∘L ((2⁻¹ : ℝ) • (A + A.adjoint)) ∘L N.adjoint) ∘L (M.adjoint ∘L D ∘L M)) =
      traceCLM ℝ V (A ∘L D) := by
  rw [traceCLM_comp_adjoint_comp_comp_of_comp_eq_id h, traceCLM_symmPart_comp _ _ hD]

open TauCeti in
/-- The trace of `A ∘ H` for an endomorphism of the form `H f = (T f)† g`: in any orthonormal
basis `(eᵢ)`, `tr (A ∘ H) = ⟪∑ᵢ T eᵢ (A† eᵢ), g⟫`. -/
theorem traceCLM_comp_eq_sum_inner [CompleteSpace E] (A : E →L[𝕜] E) {H : E →L[𝕜] E}
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι 𝕜 E) (T : E →L[𝕜] E →L[𝕜] E) (g : E)
    (hH : ∀ f, H f = (T f).adjoint g) :
    traceCLM 𝕜 E (A ∘L H) = ⟪∑ i, T (e i) (A.adjoint (e i)), g⟫_𝕜 := by
  rw [traceCLM_apply, LinearMap.trace_eq_sum_inner _ e, sum_inner]
  simp only [coe_coe, comp_apply, hH, ← adjoint_inner_left A, adjoint_inner_right]

end ContinuousLinearMap

namespace InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- The trace pairing of `T` with a rank-one endomorphism: `tr (T x y*) = ⟪y, T x⟫`. -/
theorem trace_mul_rankOne (T : E →L[𝕜] E) (x y : E) :
    LinearMap.trace 𝕜 E (T * rankOne 𝕜 x y) = ⟪y, T x⟫_𝕜 := by
  rw [← ContinuousLinearMap.toLinearMap_mul, ContinuousLinearMap.mul_def,
    comp_rankOne, trace_rankOne]

/-- The trace pairing of a rank-one endomorphism with `T`: `tr (x y* T) = ⟪y, T x⟫`. -/
theorem trace_rankOne_mul (x y : E) (T : E →L[𝕜] E) :
    LinearMap.trace 𝕜 E (rankOne 𝕜 x y * T) = ⟪y, T x⟫_𝕜 := by
  rw [LinearMap.trace_mul_comm, trace_mul_rankOne]

end InnerProductSpace

namespace TauCeti

section TraceFreePart

variable (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The trace-free part `T - (tr T / n) Id` of an endomorphism `T` of an `n`-dimensional space,
as a linear projection onto the trace-free endomorphisms. -/
def traceFreePart : (E →L[𝕜] E) →ₗ[𝕜] E →L[𝕜] E :=
  LinearMap.id - ((finrank 𝕜 E : 𝕜)⁻¹ • (LinearMap.trace 𝕜 E ∘ₗ
    (ContinuousLinearMap.coeLM 𝕜 : (E →L[𝕜] E) →ₗ[𝕜] E →ₗ[𝕜] E)).smulRight
      (ContinuousLinearMap.id 𝕜 E))

variable {𝕜 E}

/-- `traceFreePart T = T - (tr T / n) Id`. -/
theorem traceFreePart_apply (T : E →L[𝕜] E) :
    traceFreePart 𝕜 E T =
      T - (LinearMap.trace 𝕜 E T / finrank 𝕜 E) • ContinuousLinearMap.id 𝕜 E := by
  simp [traceFreePart, div_eq_inv_mul, mul_smul]

/-- The trace-free part of an endomorphism is trace free. -/
@[simp]
theorem trace_traceFreePart (T : E →L[𝕜] E) :
    LinearMap.trace 𝕜 E (traceFreePart 𝕜 E T) = 0 := by
  by_cases hE : Module.Finite 𝕜 E
  swap
  · exact DFunLike.congr_fun (LinearMap.trace_eq_zero_of_not_finite hE) _
  rcases eq_or_ne (finrank 𝕜 E) 0 with h | h
  · have : Subsingleton E := Module.finrank_zero_iff.mp h
    simp [Subsingleton.elim (traceFreePart 𝕜 E T) 0]
  · simp [traceFreePart_apply, h]

/-- `traceFreePart` fixes every trace-free endomorphism. -/
theorem traceFreePart_of_trace_eq_zero {T : E →L[𝕜] E} (hT : LinearMap.trace 𝕜 E T = 0) :
    traceFreePart 𝕜 E T = T := by
  simp [traceFreePart_apply, hT]

/-- `traceFreePart` kills the scalars. -/
@[simp]
theorem traceFreePart_id [FiniteDimensional 𝕜 E] :
    traceFreePart 𝕜 E (ContinuousLinearMap.id 𝕜 E) = 0 := by
  rcases eq_or_ne (finrank 𝕜 E) 0 with h | h
  · have : Subsingleton E := Module.finrank_zero_iff.mp h
    exact Subsingleton.elim _ _
  · simp [traceFreePart_apply, h]

/-- `traceFreePart` is idempotent. -/
@[simp]
theorem traceFreePart_traceFreePart (T : E →L[𝕜] E) :
    traceFreePart 𝕜 E (traceFreePart 𝕜 E T) = traceFreePart 𝕜 E T :=
  traceFreePart_of_trace_eq_zero (trace_traceFreePart T)

/-- `traceFreePart` is orthogonal for the trace pairing: against a trace-free `U`, the trace-free
part of `T` pairs as `T` does. -/
theorem trace_traceFreePart_mul {U : E →L[𝕜] E} (hU : LinearMap.trace 𝕜 E U = 0)
    (T : E →L[𝕜] E) :
    LinearMap.trace 𝕜 E (traceFreePart 𝕜 E T * U) = LinearMap.trace 𝕜 E (T * U) := by
  simp [traceFreePart_apply, sub_mul, hU, Module.End.mul_eq_comp]

/-- `traceFreePart` is orthogonal for the Hilbert–Schmidt product `(T, U) ↦ tr (T* U)`: against a
trace-free `U`, the trace-free part of `T` pairs as `T` does. -/
theorem trace_adjoint_traceFreePart_mul [CompleteSpace E] {U : E →L[𝕜] E}
    (hU : LinearMap.trace 𝕜 E U = 0) (T : E →L[𝕜] E) :
    LinearMap.trace 𝕜 E (ContinuousLinearMap.adjoint (traceFreePart 𝕜 E T) * U) =
      LinearMap.trace 𝕜 E (ContinuousLinearMap.adjoint T * U) := by
  simp [traceFreePart_apply, sub_mul, hU, map_smulₛₗ, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.toLinearMap_smul, Module.End.mul_eq_comp]

/-- The trace-free part of a self-adjoint endomorphism is self-adjoint. -/
theorem _root_.IsSelfAdjoint.traceFreePart [CompleteSpace E]
    {T : E →L[𝕜] E} (hT : IsSelfAdjoint T) : IsSelfAdjoint (traceFreePart 𝕜 E T) := by
  by_cases hE : FiniteDimensional 𝕜 E
  swap
  · rwa [traceFreePart_apply, Module.finrank_of_not_finite hE, Nat.cast_zero, div_zero, zero_smul,
      sub_zero]
  have htr : IsSelfAdjoint (LinearMap.trace 𝕜 E T) := hT.conj_trace
  rw [traceFreePart_apply]
  exact hT.sub ((htr.div (.natCast _)).smul (by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_id]))

/-- Conjugation `T ↦ e ∘ T ∘ e⁻¹` by a continuous linear equivalence commutes with taking trace-free
parts, as it is unital and preserves traces and dimensions. -/
@[simp]
theorem _root_.ContinuousLinearEquiv.traceFreePart_conjContinuousAlgEquiv {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (e : E ≃L[𝕜] F) (T : E →L[𝕜] E) :
    traceFreePart 𝕜 F (e.conjContinuousAlgEquiv T) =
      e.conjContinuousAlgEquiv (traceFreePart 𝕜 E T) := by
  rw [traceFreePart_apply, traceFreePart_apply, map_sub, map_smul,
    ContinuousLinearEquiv.trace_conjContinuousAlgEquiv, e.toLinearEquiv.finrank_eq,
    ← ContinuousLinearMap.one_def, ← ContinuousLinearMap.one_def, map_one]

end TraceFreePart

section TraceFreeSelfAdjoint

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The real subspace `{T : T* = T, tr T = 0}` of trace-free self-adjoint endomorphisms of a complex
inner product space. -/
def traceFreeSelfAdjoint : Submodule ℝ (E →L[ℂ] E) where
  carrier := {T | IsSelfAdjoint T ∧ LinearMap.trace ℂ E T = 0}
  add_mem' hS hT := ⟨hS.1.add hT.1, by simp [hS.2, hT.2]⟩
  zero_mem' := ⟨.zero _, by simp⟩
  smul_mem' r T hT := ⟨(IsSelfAdjoint.all r).smul hT.1, by simp [hT.2]⟩

variable {E}

/-- An endomorphism lies in `traceFreeSelfAdjoint E` exactly when it is self-adjoint and trace
free. -/
@[simp]
theorem mem_traceFreeSelfAdjoint {T : E →L[ℂ] E} :
    T ∈ traceFreeSelfAdjoint E ↔ IsSelfAdjoint T ∧ LinearMap.trace ℂ E T = 0 :=
  (Iff.rfl)

/-- The trace-free part of a self-adjoint endomorphism is a trace-free self-adjoint
endomorphism. -/
theorem _root_.IsSelfAdjoint.traceFreePart_mem {T : E →L[ℂ] E}
    (hT : IsSelfAdjoint T) : traceFreePart ℂ E T ∈ traceFreeSelfAdjoint E :=
  mem_traceFreeSelfAdjoint.2 ⟨hT.traceFreePart, trace_traceFreePart T⟩

/-- If a complex inner product space is not finite-dimensional, the real vector space of its
trace-free self-adjoint endomorphisms is not finite-dimensional either. -/
theorem not_finite_traceFreeSelfAdjoint (hE : ¬Module.Finite ℂ E) :
    ¬Module.Finite ℝ (traceFreeSelfAdjoint E) := by
  intro hfin
  have hS : traceFreeSelfAdjoint E = selfAdjoint.submodule ℝ (E →L[ℂ] E) := by
    ext T
    exact ⟨fun h ↦ h.1,
      fun h ↦ ⟨h, DFunLike.congr_fun (LinearMap.trace_eq_zero_of_not_finite hE) _⟩⟩
  rw [hS] at hfin
  have : Module.Finite ℝ (selfAdjoint (E →L[ℂ] E)) := hfin
  have hA : Module.Finite ℝ (E →L[ℂ] E) :=
    Module.Finite.of_injective
      ((_root_.realPart : (E →L[ℂ] E) →ₗ[ℝ] selfAdjoint (E →L[ℂ] E)).prod _root_.imaginaryPart)
      fun _ _ h ↦ ComplexStarModule.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hA' : Module.Finite ℂ (E →L[ℂ] E) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  have : Nontrivial E := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact hE inferInstance
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  refine hE (Module.Finite.of_injective
    (ContinuousLinearMap.smulRightL ℂ ℂ ℂ E E (innerSL ℂ e)).toLinearMap ?_)
  rw [injective_iff_map_eq_zero]
  intro x hx
  have := DFunLike.congr_fun hx e
  simpa [he] using this

/-- The trace-free self-adjoint endomorphisms of an `n`-dimensional complex inner product space
form a real vector space of dimension `n² - 1`. -/
theorem finrank_traceFreeSelfAdjoint :
    finrank ℝ (traceFreeSelfAdjoint E) = finrank ℂ E ^ 2 - 1 := by
  by_cases hE : FiniteDimensional ℂ E
  swap
  · rw [Module.finrank_of_not_finite hE, Module.finrank_of_not_finite]
    · rfl
    · exact not_finite_traceFreeSelfAdjoint hE
  -- The trace-free self-adjoint endomorphisms are the kernel of the real part of the trace on the
  -- self-adjoint ones, which have real dimension `n²`.
  set S := selfAdjoint.submodule ℝ (E →L[ℂ] E)
  let φ : S →ₗ[ℝ] ℝ := Complex.reLm ∘ₗ (LinearMap.trace ℂ E).restrictScalars ℝ ∘ₗ
    (ContinuousLinearMap.coeLM ℂ).restrictScalars ℝ ∘ₗ S.subtype
  have hφ (T : S) : φ T = (LinearMap.trace ℂ E (T : E →L[ℂ] E)).re := rfl
  have hker : LinearMap.ker φ = (traceFreeSelfAdjoint E).comap S.subtype := by
    ext ⟨T, hT : IsSelfAdjoint T⟩
    have him : (LinearMap.trace ℂ E T).im = 0 := Complex.conj_eq_iff_im.1 hT.conj_trace
    simp [hφ, hT, Complex.ext_iff, him]
  have hS : finrank ℝ S = finrank ℂ E ^ 2 := by
    rw [finrank_selfAdjoint_submodule_eq ℝ _ Complex.mem_range_algebraMap_of_isSelfAdjoint
        Complex.val_mk0_I_mem_skewAdjoint,
      ← (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := E) (F' := E)).finrank_eq,
      Module.finrank_linearMap, sq]
  have : FiniteDimensional ℝ (E →L[ℂ] E) := Module.Finite.trans ℂ _
  have hle : traceFreeSelfAdjoint E ≤ S := fun T hT ↦ hT.1
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [← (Submodule.comapSubtypeEquivOfLe hle).finrank_eq, ← hker]
  rcases eq_or_ne (finrank ℂ E) 0 with h | h
  · rw [hS] at hrk
    rw [h, zero_pow two_ne_zero] at hrk ⊢
    omega
  · have hrange : LinearMap.range φ = ⊤ := by
      refine LinearMap.range_eq_top.2 fun r ↦ ⟨(r / finrank ℂ E : ℝ) • ⟨_, .one _⟩, ?_⟩
      simp [hφ, h]
    rw [hrange, finrank_top, Module.finrank_self, hS] at hrk
    omega

end TraceFreeSelfAdjoint

end TauCeti
