/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Wavelet.Multiresolution
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.QuadratureMirror
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.Analysis.InnerProductSpace.Projection.SupSpan
import TauCeti.Analysis.Normed.Module.BoundedCoefficients

/-!
# The wavelet of an orthonormal multiresolution analysis

Let `φ` be the scaling function of an orthonormal multiresolution analysis `V`, with refinement
mask `h`, so that `φ = ∑ₙ hₙ φ(2 · - n)`. The *mother wavelet* is
`ψ = ∑ₙ (-1)ⁿ h₁₋ₙ φ(2 · - n)`. On every level `j`, its atoms
`ψ_{j,k} = 2^{j/2} ψ(2^j · - k)` are an orthonormal basis of the detail space
`V (j + 1) ⊓ (V j)ᗮ`, the functions that have to be added to `V j` to reach the next resolution.
For Haar, `ψ` is `1` on `[0, 1/2)` and `-1` on `[1/2, 1)`.

The coefficients `(-1)ⁿ h₁₋ₙ` are the quadrature mirror filter of the mask, and the statement on
one level is that of a two-channel filter bank.

## Main definitions

* `TauCeti.motherWavelet`: the mother wavelet of a mask.

## Main results

* `TauCeti.motherWavelet_eq_sum`: for a finite mask it is a finite sum.
* `Summable.hasSum_motherWavelet`: its series converges whenever the refinement series does.
* `Orthonormal.waveletAtom_motherWavelet` and
  `TauCeti.IsOrthonormalMRA.topologicalClosure_span_motherWavelet`: the wavelet atoms of level `j`
  are an orthonormal basis of `V (j + 1) ⊓ (V j)ᗮ`.
* `Orthonormal.waveletAtom_motherWavelet_prod`: the wavelet atoms of all levels are orthonormal.
  This needs only orthonormal integer translates of `φ` and the refinement equation, not an
  analysis.

## References

* A. Cohen, *Numerical Analysis of Wavelet Methods*, Studies in Mathematics and its Applications
  32, North-Holland, 2003, Theorem 2.6.1.
* R. A. DeVore, *Nonlinear approximation*, Acta Numerica 7 (1998), 51–150, §7.
-/

public section

noncomputable section

open Set
open scoped InnerProductSpace

namespace TauCeti

variable {V : ℤ → Submodule ℝ L2R} {φ : L2R}

/-- The **mother wavelet** `ψ = ∑ₙ (-1)ⁿ h₁₋ₙ φ(2 · - n)` of a function `φ` and a mask `h`. The
sum is taken in `L²(ℝ)`, and its value is `0` if the series does not converge. -/
def motherWavelet (h : ℤ → ℝ) (φ : L2R) : L2R :=
  ∑' n : ℤ, ((-1 : ℝ) ^ n * h (1 - n) / √2) • waveletAtom 1 n φ

/-- The defining series of the mother wavelet. -/
theorem motherWavelet_def (h : ℤ → ℝ) (φ : L2R) :
    motherWavelet h φ = ∑' n : ℤ, ((-1 : ℝ) ^ n * h (1 - n) / √2) • waveletAtom 1 n φ := (rfl)

/-- For a mask `h` with finitely many nonzero entries, the mother wavelet
`ψ = ∑ₙ (−1)ⁿ h_{1−n} φ(2 · − n)` is a finite sum over the entries of `h`. -/
theorem motherWavelet_eq_sum {h : ℤ → ℝ} {s : Finset ℤ} (hh : ∀ n, h n ≠ 0 → n ∈ s) (φ : L2R) :
    motherWavelet h φ = ∑ n ∈ s, ((-1 : ℝ) ^ (1 - n) * h n / √2) • waveletAtom 1 (1 - n) φ := by
  rw [motherWavelet_def, ← (Equiv.subLeft (1 : ℤ)).tsum_eq, tsum_eq_sum (s := s)]
  · simp only [Equiv.subLeft_apply, sub_sub_cancel]
  · intro n hn
    simp only [Equiv.subLeft_apply, sub_sub_cancel]
    rw [not_imp_comm.1 (hh n) hn, mul_zero, zero_div, zero_smul]

/-- The atoms `φ_{1,n}` and their reflections `φ_{1,1-n}` have the same Gram matrix. -/
private theorem inner_waveletAtom_one_reflect (φ : L2R) (n m : ℤ) :
    ⟪waveletAtom 1 (1 - n) φ, waveletAtom 1 (1 - m) φ⟫_ℝ =
      ⟪waveletAtom 1 n φ, waveletAtom 1 m φ⟫_ℝ := by
  -- The Gram matrix does not depend on the level, and on level `0` it is translation invariant.
  have hlevel (k l : ℤ) : ⟪waveletAtom 1 k φ, waveletAtom 1 l φ⟫_ℝ =
      ⟪waveletAtom 0 k φ, waveletAtom 0 l φ⟫_ℝ := by
    simpa using (waveletAtom 1 0).inner_map_map (waveletAtom 0 k φ) (waveletAtom 0 l φ)
  have htranslate (a k l : ℤ) : ⟪waveletAtom 0 (k + a) φ, waveletAtom 0 (l + a) φ⟫_ℝ =
      ⟪waveletAtom 0 k φ, waveletAtom 0 l φ⟫_ℝ := by
    simpa using (waveletAtom 0 a).inner_map_map (waveletAtom 0 k φ) (waveletAtom 0 l φ)
  calc ⟪waveletAtom 1 (1 - n) φ, waveletAtom 1 (1 - m) φ⟫_ℝ
      = ⟪waveletAtom 0 (m + (1 - n - m)) φ, waveletAtom 0 (n + (1 - n - m)) φ⟫_ℝ := by
        rw [hlevel]; congr 3 <;> ring
    _ = ⟪waveletAtom 0 n φ, waveletAtom 0 m φ⟫_ℝ := by
        rw [htranslate, real_inner_comm]
    _ = ⟪waveletAtom 1 n φ, waveletAtom 1 m φ⟫_ℝ := (hlevel n m).symm

/-- If the refinement series `∑ₙ hₙ φ(2 · - n)` converges, then so does the series of the mother
wavelet. -/
theorem _root_.Summable.hasSum_motherWavelet {h : ℤ → ℝ}
    (hs : Summable fun n : ℤ ↦ (h n / √2) • waveletAtom 1 n φ) :
    HasSum (fun n : ℤ ↦ ((-1 : ℝ) ^ n * h (1 - n) / √2) • waveletAtom 1 n φ)
      (motherWavelet h φ) := by
  refine Summable.hasSum ?_
  -- Reflecting the atoms does not change the norms of the partial sums.
  have h1 : Summable fun n : ℤ ↦ (h (1 - n) / √2) • waveletAtom 1 n φ := by
    have h2 := (Equiv.subLeft (1 : ℤ)).summable_iff.2 hs
    rw [summable_iff_vanishing_norm] at h2 ⊢
    refine fun ε hε ↦ (h2 ε hε).imp fun s hs' t ht ↦ ?_
    convert hs' t ht using 1
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, Function.comp_apply,
      Equiv.subLeft_apply, real_inner_smul_left, real_inner_smul_right,
      inner_waveletAtom_one_reflect]
  exact (h1.smul_of_norm_bounded (a := fun n : ℤ ↦ (-1 : ℝ) ^ n) (M := 1) fun n ↦ by simp).congr
    fun n ↦ by rw [smul_smul, mul_div_assoc]

/-- The wavelet atoms of level `j` in terms of the scaling atoms of level `j + 1`, in the form of a
quadrature mirror filter. -/
private theorem hasSum_waveletAtom_motherWavelet {h : ℤ → ℝ}
    (hφ : HasSum (fun n : ℤ ↦ (h n / √2) • waveletAtom 1 n φ) φ) (j k : ℤ) :
    HasSum (fun n : ℤ ↦ ((-1) ^ n * starRingEnd ℝ ((fun m ↦ h m / √2) (1 - n))) •
      waveletAtom (j + 1) (n + 2 * k) φ) (waveletAtom j k (motherWavelet h φ)) := by
  simpa only [mul_div_assoc, conj_trivial] using
    hφ.summable.hasSum_motherWavelet.smul_waveletAtom j k

/-- A function orthogonal to every `f n` is orthogonal to the sum of a series `∑ₙ cₙ fₙ`. -/
private theorem inner_eq_zero_of_hasSum {c : ℤ → ℝ} {f : ℤ → L2R} {g y : L2R}
    (hg : HasSum (fun n ↦ c n • f n) g) (hf : ∀ n, ⟪f n, y⟫_ℝ = 0) : ⟪g, y⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_left.1 <|
    hg.mem (Submodule.isClosed_orthogonal _) fun n ↦
      Submodule.smul_mem _ _ (Submodule.mem_orthogonal_singleton_iff_inner_left.2 (hf n))

section Orthonormal

variable (ho : Orthonormal ℝ fun k : ℤ ↦ waveletAtom 0 k φ) {h : ℤ → ℝ}
  (hφ : HasSum (fun n : ℤ ↦ (h n / √2) • waveletAtom 1 n φ) φ)
include ho hφ

/-- If the integer translates of `φ` are orthonormal, then on every level `j` the scaling atoms
`φ_{j,k}` and the wavelet atoms `ψ_{j,k}` together are orthonormal. -/
theorem _root_.Orthonormal.sumElim_motherWavelet (j : ℤ) :
    Orthonormal ℝ (Sum.elim (fun k : ℤ ↦ waveletAtom j k φ)
      fun k : ℤ ↦ waveletAtom j k (motherWavelet h φ)) :=
  (orthonormal_waveletAtom ho (j + 1)).sumElim_quadratureMirror (orthonormal_waveletAtom ho j)
    (hφ.smul_waveletAtom j) (hasSum_waveletAtom_motherWavelet hφ j)

/-- If the integer translates of `φ` are orthonormal, then on every level `j` the wavelet atoms
`ψ_{j,k}` are orthonormal. -/
theorem _root_.Orthonormal.waveletAtom_motherWavelet (j : ℤ) :
    Orthonormal ℝ fun k : ℤ ↦ waveletAtom j k (motherWavelet h φ) :=
  (orthonormal_sumElim_iff.1 (ho.sumElim_motherWavelet hφ j)).2.1

/-- If the integer translates of `φ` are orthonormal, then the wavelet atoms of level `j` are
orthogonal to the scaling atoms of every level `i ≤ j`. -/
theorem _root_.Orthonormal.inner_waveletAtom_motherWavelet {i j : ℤ} (hij : i ≤ j) (k l : ℤ) :
    ⟪waveletAtom i k φ, waveletAtom j l (motherWavelet h φ)⟫_ℝ = 0 := by
  induction i, hij using Int.leInductionDown generalizing k with
  | base => exact (orthonormal_sumElim_iff.1 (ho.sumElim_motherWavelet hφ j)).2.2 k l
  | pred i _ ih =>
    -- The refinement equation expands `φ_{i-1,k}` along the scaling atoms of level `i`.
    have hi := hφ.smul_waveletAtom (i - 1) k
    rw [sub_add_cancel] at hi
    exact inner_eq_zero_of_hasSum hi fun n ↦ ih _

/-- If the integer translates of `φ` are orthonormal, then the wavelet atoms `ψ_{j,k}` of all
levels `j` and positions `k` are orthonormal. -/
theorem _root_.Orthonormal.waveletAtom_motherWavelet_prod :
    Orthonormal ℝ fun jk : ℤ × ℤ ↦ waveletAtom jk.1 jk.2 (motherWavelet h φ) := by
  refine ⟨fun jk ↦ (ho.waveletAtom_motherWavelet hφ jk.1).1 jk.2, ?_⟩
  rintro ⟨i, k⟩ ⟨j, l⟩ hne
  have hlt {i j : ℤ} (hij : i < j) (k l : ℤ) : ⟪waveletAtom i k (motherWavelet h φ),
      waveletAtom j l (motherWavelet h φ)⟫_ℝ = 0 :=
    inner_eq_zero_of_hasSum (hasSum_waveletAtom_motherWavelet hφ i k) fun _ ↦
      ho.inner_waveletAtom_motherWavelet hφ (Int.add_one_le_iff.2 hij) _ l
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact hlt hij k l
  · exact (ho.waveletAtom_motherWavelet hφ i).2 (by simpa using hne)
  · exact inner_eq_zero_symm.1 (hlt hij l k)

end Orthonormal

namespace IsOrthonormalMRA

variable (hV : IsOrthonormalMRA V φ) {h : ℤ → ℝ}
  (hφ : HasSum (fun n : ℤ ↦ (h n / √2) • waveletAtom 1 n φ) φ)
include hV hφ

/-- On every level `j`, the closed span of the scaling atoms `φ_{j,k}` and the wavelet atoms
`ψ_{j,k}` is `V (j + 1)`. -/
theorem topologicalClosure_span_sumElim_motherWavelet (j : ℤ) :
    (Submodule.span ℝ (range (Sum.elim (fun k : ℤ ↦ waveletAtom j k φ)
      fun k : ℤ ↦ waveletAtom j k (motherWavelet h φ)))).topologicalClosure = V (j + 1) := by
  have ho := orthonormal_waveletAtom hV.orthonormal
  rw [(ho (j + 1)).topologicalClosure_span_sumElim_quadratureMirror (ho j)
    (hφ.smul_waveletAtom j) (hasSum_waveletAtom_motherWavelet hφ j),
    hV.topologicalClosure_span_waveletAtom]

/-- **The detail spaces.** On every level `j`, the closed span of the wavelet atoms `ψ_{j,k}` is the
orthogonal complement of `V j` in `V (j + 1)`. -/
theorem topologicalClosure_span_motherWavelet (j : ℤ) :
    (Submodule.span ℝ (range fun k : ℤ ↦ waveletAtom j k (motherWavelet h φ))).topologicalClosure =
      V (j + 1) ⊓ (V j)ᗮ := by
  rw [← hV.topologicalClosure_span_sumElim_motherWavelet hφ j,
    ← hV.topologicalClosure_span_waveletAtom j, Submodule.orthogonal_closure,
    Set.Sum.elim_range, Submodule.span_union]
  refine (Submodule.IsOrtho.topologicalClosure_sup_inf_orthogonal ?_).symm
  rw [Submodule.isOrtho_span]
  rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
  exact (orthonormal_sumElim_iff.1 (hV.orthonormal.sumElim_motherWavelet hφ j)).2.2 k l

/-- The wavelet atoms `ψ_{j,k}` lie in the orthogonal complement of `V j` in `V (j + 1)`. -/
theorem waveletAtom_motherWavelet_mem (j k : ℤ) :
    waveletAtom j k (motherWavelet h φ) ∈ V (j + 1) ⊓ (V j)ᗮ :=
  hV.topologicalClosure_span_motherWavelet hφ j ▸
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)

/-- The wavelet atoms of level `j` are orthogonal to `V i` for `i ≤ j`. -/
theorem inner_waveletAtom_motherWavelet_of_mem {i j : ℤ} (hij : i ≤ j) {f : L2R}
    (hf : f ∈ V i) (k : ℤ) : ⟪f, waveletAtom j k (motherWavelet h φ)⟫_ℝ = 0 :=
  (hV.waveletAtom_motherWavelet_mem hφ j k).2 f (hV.monotone hij hf)

/-- A function orthogonal to `V j` and to the wavelet atoms of level `j` is orthogonal to
`V (j + 1)`. -/
theorem mem_orthogonal_succ {j : ℤ} {f : L2R} (hf : f ∈ (V j)ᗮ)
    (hψ : ∀ k, ⟪f, waveletAtom j k (motherWavelet h φ)⟫_ℝ = 0) : f ∈ (V (j + 1))ᗮ := by
  have h1 : f ∈ (V j ⊔ Submodule.span ℝ
      (range fun k ↦ waveletAtom j k (motherWavelet h φ)))ᗮ :=
    Submodule.mem_orthogonal_sup_span_iff.2 ⟨hf, forall_mem_range.2 hψ⟩
  rw [← hV.topologicalClosure_span_sumElim_motherWavelet hφ j,
    Submodule.orthogonal_closure, Set.Sum.elim_range]
  refine Submodule.orthogonal_le (Submodule.span_le.2 (union_subset ?_ ?_)) h1
  · exact range_subset_iff.2 fun k ↦ Submodule.mem_sup_left (hV.waveletAtom_mem j k)
  · exact Submodule.subset_span.trans (SetLike.coe_subset_coe.2 le_sup_right)

end IsOrthonormalMRA

end TauCeti
