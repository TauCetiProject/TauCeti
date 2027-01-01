/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.Exponential.MulVec
import TauCeti.LinearAlgebra.Basis.ToMatrix

/-!
# Operators acting as the exponential of a locally finite operator

Let `A` be an endomorphism of a vector space `V` without a topology, of any dimension. The
exponential of `A` makes sense on every finite-dimensional subspace stable under `A`, where `A` is
given by a matrix. This file defines the relation that an endomorphism `T` of `V` acts in this way
as the exponential of `A`. For example, right translation by `exp X` on smooth functions on a Lie
group is the exponential of the derivative along `X` in this sense.

## Main definitions

* `Module.End.IsExpOf`: `T` acts as the exponential of `A` on every finite family of vectors on
  which `A` acts through a matrix.

## Main statements

* `Module.End.IsExpOf.of_injective`: the relation passes to stable subspaces.
* `Module.End.IsExpOf.apply_mem`: `T` preserves every finite-dimensional subspace stable under `A`.
* `Module.End.IsExpOf.map_apply_eq_smul`: if `A` acts by the scalar `c` on a quotient of a subspace
  `U`, then `T` acts by `exp c` on the image of every finite-dimensional subspace of `U` stable
  under `A`.
-/

public section

open NormedSpace

namespace Module.End

variable {𝕜 V : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]
  {T A : Module.End 𝕜 V} {S : Submodule 𝕜 V}

/-- The operator `T` acts as the exponential of `A` on every finite family of vectors on which `A`
acts through a matrix. -/
def IsExpOf (T A : Module.End 𝕜 V) : Prop :=
  ∀ (n : ℕ) (b : Fin n → V) (Q : Matrix (Fin n) (Fin n) 𝕜), (∀ i, A (b i) = ∑ j, Q i j • b j) →
    ∀ i, T (b i) = ∑ j, exp Q i j • b j

/-- The definition of `Module.End.IsExpOf`, as an equivalence. -/
theorem isExpOf_iff : T.IsExpOf A ↔
    ∀ (n : ℕ) (b : Fin n → V) (Q : Matrix (Fin n) (Fin n) 𝕜), (∀ i, A (b i) = ∑ j, Q i j • b j) →
      ∀ i, T (b i) = ∑ j, exp Q i j • b j :=
  Iff.rfl

/-- If `e : V → V'` is injective and intertwines `T` with `T'` and `A` with `A'`, and `T'` acts as
the exponential of `A'`, then `T` acts as the exponential of `A`. -/
theorem IsExpOf.of_injective {V' : Type*} [AddCommGroup V'] [Module 𝕜 V']
    {T' A' : Module.End 𝕜 V'} (h : T'.IsExpOf A') {e : V →ₗ[𝕜] V'} (he : Function.Injective e)
    (hT : ∀ x, e (T x) = T' (e x)) (hA : ∀ x, e (A x) = A' (e x)) : T.IsExpOf A :=
  isExpOf_iff.2 fun n b Q hb i ↦ he <| by
    simpa [hT] using isExpOf_iff.1 h n (fun i ↦ e (b i)) Q (fun i ↦ by simp [← hA, hb]) i

/-- If `T` acts as the exponential of `A`, then it preserves every finite-dimensional subspace
stable under `A`. -/
theorem IsExpOf.apply_mem (h : T.IsExpOf A) [FiniteDimensional 𝕜 S]
    (hS : ∀ x ∈ S, A x ∈ S) {x : V} (hx : x ∈ S) : T x ∈ S :=
  S.apply_mem_of_forall_mem_span_range (fun n b Q hb i ↦ isExpOf_iff.1 h n b Q hb i ▸
    Submodule.sum_smul_mem _ _ fun j _ ↦ Submodule.subset_span (Set.mem_range_self j)) hS hx

/-- Let `T` act as the exponential of `A`, and let `q` be a linear map on a subspace `U` through
which `A` acts by the scalar `c`. Then `T` acts through `q` by the scalar `exp c` on every
finite-dimensional subspace of `U` stable under `A`. -/
theorem IsExpOf.map_apply_eq_smul [NormedAlgebra ℚ 𝕜] [CompleteSpace 𝕜] (h : T.IsExpOf A)
    [FiniteDimensional 𝕜 S] (hS : ∀ x ∈ S, A x ∈ S) {U : Submodule 𝕜 V} (hSU : S ≤ U) {W : Type*}
    [AddCommGroup W] [Module 𝕜 W] (q : U →ₗ[𝕜] W) {c : 𝕜}
    (hA : ∀ (x : U) (hx : A x ∈ U), q ⟨A x, hx⟩ = c • q x) {x : V} (hx : x ∈ S) (hTx : T x ∈ U) :
    q ⟨T x, hTx⟩ = exp c • q ⟨x, hSU hx⟩ := by
  obtain ⟨n, b, Q, hb⟩ := Submodule.exists_basis_forall_apply_eq_sum hS
  let v (i : Fin n) : U := ⟨b i, hSU (b i).property⟩
  have hv (i) : ∑ j, Q i j • q (v j) = c • q (v i) := by
    rw [← hA (v i) (hSU (hS _ (b i).property))]
    simp only [← map_smul, ← map_sum]
    exact congrArg q (Subtype.ext (by simp [v, hb]))
  let L : S →ₗ[𝕜] W := q ∘ₗ Submodule.inclusion hSU
  let L' : S →ₗ[𝕜] W := q ∘ₗ T.restrict (p := S) (q := U) fun x hx ↦ hSU (h.apply_mem hS hx)
  have hL : L' = exp c • L := b.ext fun i ↦ by
    refine Eq.trans ?_ (Matrix.sum_exp_smul_eq_of_sum_smul_eq hv i)
    simp only [← map_smul, ← map_sum]
    exact congrArg q (Subtype.ext ((isExpOf_iff.1 h n (fun i ↦ b i) Q hb i).trans (by simp [v])))
  exact LinearMap.congr_fun hL ⟨x, hx⟩

end Module.End
