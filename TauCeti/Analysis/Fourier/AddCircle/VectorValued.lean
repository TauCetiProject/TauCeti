/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Topology.ContinuousMap.Units
import TauCeti.Analysis.Convex.PartitionOfUnity

/-!
# Density of vector-valued trigonometric polynomials

Let `E` be a complex normed space. The continuous loops `x ↦ fourier n x • v`, for `n : ℤ` and
`v : E`, span a uniformly dense subspace of `C(AddCircle T, E)`
(`AddCircle.span_fourier_smul_const_closure_eq_top`). This extends Mathlib's
`AddCircle.span_fourier_closure_eq_top` from scalar functions to functions with values in `E`, with
no completeness assumption on `E`: a continuous loop is uniformly close to a finite sum
`∑ ρₖ • vₖ` with scalar continuous coefficients, by a partition of unity on the circle.

A trigonometric polynomial becomes an ordinary polynomial in `z = fourier 1` after multiplication
by a power of `z`. In this form, density says that the loops `f` for which some `zᴺ • f` is a
polynomial `∑ zᵏ • aₖ` with coefficients in `E` are dense
(`AddCircle.dense_setOf_fourier_smul_eq_sum`). Applied to the Banach algebra of paths in a Banach
algebra, this gives, for a homotopy of invertible loops, another homotopy of invertible loops with
the same ends which is polynomial in `z` and `z⁻¹` up to an affine correction
(`AddCircle.exists_fourier_smul_eq_sum_and_isUnit`).

## Main statements

* `AddCircle.span_fourier_smul_const_closure_eq_top`: trigonometric polynomials with coefficients
  in `E` are dense in `C(AddCircle T, E)`.
* `AddCircle.dense_setOf_fourier_smul_eq_sum`: the same statement for polynomials in `z` and `z⁻¹`,
  written as `z⁻ᴺ` times a polynomial in `z`.
* `AddCircle.exists_fourier_smul_eq_sum_and_isUnit`: a homotopy of Laurent polynomial loops in a
  Banach algebra that is invertible once corrected to have the ends of a given homotopy of
  invertible loops.
-/

public section

open Submodule Set unitInterval

namespace AddCircle

variable {T : ℝ} [Fact (0 < T)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Vector-valued trigonometric polynomials are dense**: the linear span of the loops
`x ↦ fourier n x • v`, for `n : ℤ` and `v : E`, is uniformly dense in the continuous functions from
the circle to the complex normed space `E`. -/
theorem span_fourier_smul_const_closure_eq_top :
    (span ℂ (range fun p : ℤ × E ↦
      fourier (T := T) p.1 • ContinuousMap.const (AddCircle T) p.2)).topologicalClosure = ⊤ := by
  set R := span ℂ (range fun p : ℤ × E ↦
    fourier (T := T) p.1 • ContinuousMap.const (AddCircle T) p.2)
  set P : Submodule ℂ C(AddCircle T, E) := R.topologicalClosure
  have hPcl : IsClosed (P : Set C(AddCircle T, E)) := R.isClosed_topologicalClosure
  -- The loops `g(x) v`, for `g` scalar and `v ∈ E`, are uniform limits of trigonometric
  -- polynomials with coefficients in `ℂ v`.
  have hsmul (v : E) (g : C(AddCircle T, ℂ)) :
      g • ContinuousMap.const (AddCircle T) v ∈ P := by
    set m := ContinuousLinearMap.compLeftContinuous ℂ (AddCircle T)
      ((ContinuousLinearMap.id ℂ ℂ).smulRight v)
    have hm (f : C(AddCircle T, ℂ)) : m f = f • ContinuousMap.const (AddCircle T) v :=
      ContinuousMap.ext fun _ ↦ by simp [m]
    rw [← hm]
    have hle : span ℂ (range (fourier (T := T))) ≤ P.comap m.toLinearMap :=
      span_le.2 <| by
        rintro _ ⟨n, rfl⟩
        refine R.le_topologicalClosure ?_
        rw [ContinuousLinearMap.coe_coe, hm]
        exact subset_span ⟨(n, v), rfl⟩
    have hcl : (P.comap m.toLinearMap).topologicalClosure = P.comap m.toLinearMap :=
      (hPcl.preimage m.continuous).submodule_topologicalClosure_eq
    have := topologicalClosure_mono hle
    rw [span_fourier_closure_eq_top, hcl] at this
    exact this mem_top
  -- Every continuous loop is a uniform limit of finite sums of such loops, via a partition of
  -- unity on the circle.
  refine eq_top_iff.2 fun ψ _ ↦ ?_
  rw [← SetLike.mem_coe, ← hPcl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨u, ρ, hρ⟩ := ψ.exists_partitionOfUnity_dist_finsum_smul_le (half_pos hε)
  refine ⟨∑ k : u, (⟨fun x ↦ (ρ k x : ℂ), Complex.continuous_ofReal.comp (ρ k).continuous⟩ :
      C(AddCircle T, ℂ)) • ContinuousMap.const (AddCircle T) (ψ k),
    SetLike.mem_coe.2 (P.sum_mem fun k _ ↦ hsmul _ _), ?_⟩
  calc dist ψ _
      ≤ ε / 2 := (ContinuousMap.dist_le (half_pos hε).le).2 fun x ↦ by
        rw [dist_comm]
        simpa only [FunLike.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply',
          ContinuousMap.coe_mk, ContinuousMap.const_apply, Complex.coe_smul,
          finsum_eq_sum_of_fintype] using hρ x
    _ < ε := half_lt_self hε

/-- **Laurent polynomial loops are dense**: writing `z = fourier 1`, the continuous loops `f` in
the complex normed space `E` for which some `zᴺ • f` is a polynomial `∑ zᵏ • aₖ` in `z`, with
coefficients `aₖ` in `E`, are uniformly dense in `C(AddCircle T, E)`. -/
theorem dense_setOf_fourier_smul_eq_sum :
    Dense {f : C(AddCircle T, E) | ∃ (N : ℕ) (a : ℕ → E), ∀ x, fourier N x • f x =
      ∑ k ∈ Finset.range (2 * N + 1), fourier (k : ℤ) x • a k} := by
  -- Every large enough power of `z` serves, so that the property is stable under sums.
  let Q (f : C(AddCircle T, E)) : Prop := ∃ N : ℕ, ∀ M ≥ N, ∃ a : ℕ → E, ∀ x,
    fourier (M : ℤ) x • f x = ∑ k ∈ Finset.range (2 * M + 1), fourier (k : ℤ) x • a k
  refine (dense_iff_topologicalClosure_eq_top.2
    (span_fourier_smul_const_closure_eq_top (T := T) (E := E))).mono fun f hf ↦ ?_
  suffices hQ : Q f by
    obtain ⟨N, hN⟩ := hQ
    exact ⟨N, hN N le_rfl⟩
  induction hf using span_induction with
  | mem f hf =>
    obtain ⟨⟨n, v⟩, rfl⟩ := hf
    refine ⟨n.natAbs, fun M hM ↦ ⟨fun k ↦ if k = (n + M).toNat then v else 0, fun x ↦ ?_⟩⟩
    have hk : (((n + M).toNat : ℕ) : ℤ) = M + n := by lia
    have hmem : (n + M).toNat ∈ Finset.range (2 * M + 1) := Finset.mem_range.2 (by lia)
    simp only [smul_ite, smul_zero, Finset.sum_ite_eq', hmem, ite_true, hk, fourier_add,
      ContinuousMap.smul_apply', ContinuousMap.const_apply, mul_smul]
  | zero => exact ⟨0, fun M _ ↦ ⟨0, fun x ↦ by simp⟩⟩
  | add f g _ _ hf hg =>
    obtain ⟨N, hN⟩ := hf
    obtain ⟨N', hN'⟩ := hg
    refine ⟨max N N', fun M hM ↦ ?_⟩
    obtain ⟨a, ha⟩ := hN M (le_of_max_le_left hM)
    obtain ⟨b, hb⟩ := hN' M (le_of_max_le_right hM)
    exact ⟨fun k ↦ a k + b k, fun x ↦ by
      simp only [add_apply, smul_add, ha, hb, Finset.sum_add_distrib]⟩
  | smul c f _ hf =>
    obtain ⟨N, hN⟩ := hf
    refine ⟨N, fun M hM ↦ ?_⟩
    obtain ⟨a, ha⟩ := hN M hM
    exact ⟨fun k ↦ c • a k, fun x ↦ by
      simp only [smul_apply, smul_comm _ c, ha, Finset.smul_sum]⟩

/-! ### Homotopies of invertible loops -/

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]

/-- **Laurent polynomial homotopies with prescribed ends.** For a homotopy `w` of loops of
invertible elements of a complex Banach algebra there is a homotopy `G` whose values are Laurent
polynomials in `z = fourier 1`, with coefficients depending continuously on the parameter `s`, such
that the correction of `G` by the affine homotopy which gives it the ends of `w` has invertible
values. -/
theorem exists_fourier_smul_eq_sum_and_isUnit (w : C(AddCircle T, C(I, R)))
    (hw : ∀ x s, IsUnit (w x s)) :
    ∃ (G : C(AddCircle T, C(I, R))) (N : ℕ) (a : ℕ → C(I, R)),
      (∀ x, fourier N x • G x =
        ∑ k ∈ Finset.range (2 * N + 1), fourier (k : ℤ) x • a k) ∧
      ∀ (x) (s : I), IsUnit (G x s - (1 - (s : ℝ)) • (G x 0 - w x 0) -
        (s : ℝ) • (G x 1 - w x 1)) := by
  let τ : C(I, ℝ) := ⟨fun s ↦ s, by fun_prop⟩
  let ρ (g : C(I, R)) : C(I, R) :=
    g - (1 - τ) • ContinuousMap.const I (g 0) - τ • ContinuousMap.const I (g 1)
  have hρ : Continuous ρ := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    simp only [ρ, τ, Function.uncurry_def, sub_apply, ContinuousMap.smul_apply',
      ContinuousMap.const_apply, ContinuousMap.coe_mk, one_apply]
    fun_prop
  -- The correction `Φ` is continuous and fixes `w`.
  let Φ (G : C(AddCircle T, C(I, R))) : C(AddCircle T, C(I, R)) :=
    (⟨ρ, hρ⟩ : C(C(I, R), C(I, R))).comp G + (w - (⟨ρ, hρ⟩ : C(C(I, R), C(I, R))).comp w)
  have hΦc : Continuous Φ := (ContinuousMap.continuous_postcomp _).add continuous_const
  have hΦ (G x) (s : I) : Φ G x s = G x s - (1 - (s : ℝ)) • (G x 0 - w x 0) -
      (s : ℝ) • (G x 1 - w x 1) := by
    simp [Φ, ρ, τ]
    module
  have hunit (g : C(AddCircle T, C(I, R))) : IsUnit g ↔ ∀ x s, IsUnit (g x s) := by
    simp only [ContinuousMap.isUnit_iff_forall_isUnit]
  have hwu : IsUnit (Φ w) := (hunit _).2 fun x s ↦ by simpa [hΦ] using hw x s
  -- Laurent polynomials are dense and invertible loops are open.
  obtain ⟨G, hG, N, a, ha⟩ := dense_setOf_fourier_smul_eq_sum.inter_open_nonempty _
    ((Units.isOpen (R := C(AddCircle T, C(I, R)))).preimage hΦc) ⟨w, hwu⟩
  exact ⟨G, N, a, ha, fun x s ↦ hΦ G x s ▸ (hunit _).1 hG x s⟩

end AddCircle
