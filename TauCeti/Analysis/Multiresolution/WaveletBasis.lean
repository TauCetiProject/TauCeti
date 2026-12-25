/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Multiresolution.MotherWavelet
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic

/-!
# Orthonormal wavelet bases of `L²(ℝ)`

Let `V` be an orthonormal multiresolution analysis of `L²(ℝ)` with scaling function `φ`, refinement
mask `h` and mother wavelet `ψ`. The detail spaces `V (j + 1) ⊓ (V j)ᗮ` are mutually orthogonal and
fill `L²(ℝ)`, since the union of the `V j` is dense and their intersection is trivial. The wavelet
atoms `ψ_{j,k} = 2^{j/2} ψ(2^j · - k)`, `j, k ∈ ℤ`, are therefore a Hilbert basis of `L²(ℝ)`.
Starting from a level `j₀` instead, the atoms `φ_{j₀,k}` and the `ψ_{j,k}` with `j ≥ j₀` form one
too; the first group resolves a function up to the scale `2^{-j₀}` and the second adds the details.

## Main results

* `TauCeti.exists_hilbertBasis_wavelet`: the basis `(ψ_{j,k})`.
* `TauCeti.exists_hilbertBasis_scaling_wavelet`: the basis `(φ_{j₀,k}) ∪ (ψ_{j,k})_{j ≥ j₀}`.

## References

* A. Cohen, *Numerical Analysis of Wavelet Methods*, Studies in Mathematics and its Applications
  32, North-Holland, 2003, pp. 78–79.
* R. A. DeVore, *Nonlinear approximation*, Acta Numerica 7 (1998), 51–150, §7.
-/

public section

open Set
open scoped InnerProductSpace

namespace TauCeti

variable {V : ℤ → Submodule ℝ L2R} {φ : L2R}

namespace IsOrthonormalMRA

/-- A function orthogonal to the wavelet atoms `ψ_{j,k}` of all levels and positions vanishes. -/
theorem eq_zero_of_forall_inner_motherWavelet (hV : IsOrthonormalMRA V φ) {h : ℤ → ℝ}
    (hφ : HasSum (fun n : ℤ ↦ (h n / √2) • waveletAtom 1 n φ) φ) {f : L2R}
    (hf : ∀ j k, ⟪f, waveletAtom j k (motherWavelet h φ)⟫_ℝ = 0) : f = 0 := by
  have hc (j : ℤ) : CompleteSpace (V j) := (hV.isClosed j).completeSpace_coe
  -- The projections of `f` to the spaces `V j` agree, so they lie in the trivial intersection.
  have hstep (j : ℤ) : (V (j + 1)).starProjection f = (V j).starProjection f := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hV.le_succ j (Submodule.starProjection_apply_mem _ f)) fun w hw ↦ ?_
    refine Submodule.inner_left_of_mem_orthogonal hw (hV.mem_orthogonal_succ hφ
      (Submodule.sub_starProjection_mem_orthogonal f) fun k ↦ ?_)
    rw [inner_sub_left, hf, zero_sub, neg_eq_zero]
    exact hV.inner_waveletAtom_motherWavelet_of_mem hφ le_rfl
      (Submodule.starProjection_apply_mem _ f) k
  have hconst (j : ℤ) : (V j).starProjection f = (V 0).starProjection f := by
    induction j using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [hstep, ih]
    | pred i ih => rw [← ih, ← hstep, sub_add_cancel]
  have h0 : (V 0).starProjection f = 0 := by
    rw [← Submodule.mem_bot ℝ, ← hV.iInf_eq_bot, Submodule.mem_iInf]
    exact fun j ↦ hconst j ▸ Submodule.starProjection_apply_mem _ f
  refine hV.eq_zero_of_forall_mem_orthogonal 0 fun j _ ↦ ?_
  simpa [hconst, h0] using (V j).sub_starProjection_mem_orthogonal f

end IsOrthonormalMRA

/-- **Wavelet basis.** The wavelet atoms `ψ_{j,k}`, `j, k ∈ ℤ`, of an orthonormal multiresolution
analysis are a Hilbert basis of `L²(ℝ)`. -/
theorem exists_hilbertBasis_wavelet (hV : IsOrthonormalMRA V φ) {h : ℤ → ℝ}
    (hφ : HasSum (fun n : ℤ ↦ (h n / √2) • waveletAtom 1 n φ) φ) :
    ∃ b : HilbertBasis (ℤ × ℤ) ℝ L2R, ∀ jk : ℤ × ℤ,
      b jk = waveletAtom jk.1 jk.2 (motherWavelet h φ) := by
  refine ⟨.mkOfOrthogonalEqBot (hV.orthonormal_motherWavelet_prod hφ) ?_,
    fun jk ↦ by rw [HilbertBasis.coe_mkOfOrthogonalEqBot]⟩
  refine (Submodule.eq_bot_iff _).2 fun f hf ↦
    hV.eq_zero_of_forall_inner_motherWavelet hφ fun j k ↦ ?_
  exact Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (mem_range_self (j, k))) hf

/-- **Wavelet basis from level `j₀`.** The scaling atoms `φ_{j₀,k}` of one level and the wavelet
atoms `ψ_{j,k}` of the levels `j ≥ j₀` are together a Hilbert basis of `L²(ℝ)`. -/
theorem exists_hilbertBasis_scaling_wavelet (hV : IsOrthonormalMRA V φ) {h : ℤ → ℝ}
    (hφ : HasSum (fun n : ℤ ↦ (h n / √2) • waveletAtom 1 n φ) φ) (j₀ : ℤ) :
    ∃ b : HilbertBasis (ℤ ⊕ (ℕ × ℤ)) ℝ L2R,
      (∀ k : ℤ, b (.inl k) = waveletAtom j₀ k φ) ∧
        ∀ (m : ℕ) (k : ℤ), b (.inr (m, k)) = waveletAtom (j₀ + m) k (motherWavelet h φ) := by
  have ho : Orthonormal ℝ (Sum.elim (fun k : ℤ ↦ waveletAtom j₀ k φ)
      fun mk : ℕ × ℤ ↦ waveletAtom (j₀ + mk.1) mk.2 (motherWavelet h φ)) := by
    refine orthonormal_sumElim_iff.2 ⟨orthonormal_waveletAtom hV.orthonormal j₀,
      (hV.orthonormal_motherWavelet_prod hφ).comp
        (fun mk : ℕ × ℤ ↦ (j₀ + mk.1, mk.2)) fun a b hab ↦ ?_, fun k mk ↦ ?_⟩
    · simpa [Prod.ext_iff] using hab
    · exact hV.inner_waveletAtom_motherWavelet_of_mem hφ (by lia) (hV.waveletAtom_mem j₀ k) mk.2
  refine ⟨.mkOfOrthogonalEqBot ho ((Submodule.eq_bot_iff _).2 fun f hf ↦ ?_),
    fun k ↦ by simp [HilbertBasis.coe_mkOfOrthogonalEqBot],
    fun m k ↦ by simp [HilbertBasis.coe_mkOfOrthogonalEqBot]⟩
  refine hV.eq_zero_of_forall_mem_orthogonal j₀ fun j hj ↦ ?_
  induction j, hj using Int.leInduction with
  | base =>
    rw [← hV.topologicalClosure_span_waveletAtom j₀, Submodule.orthogonal_closure]
    refine Submodule.orthogonal_le (Submodule.span_mono ?_) hf
    exact range_subset_iff.2 fun k ↦ ⟨.inl k, rfl⟩
  | succ j hj ih =>
    refine hV.mem_orthogonal_succ hφ ih fun k ↦
      Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span ?_) hf
    exact ⟨.inr ((j - j₀).toNat, k), by simp [Int.toNat_of_nonneg (sub_nonneg.2 hj)]⟩

end TauCeti
