/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Multiresolution.Atom

/-!
# Orthonormal multiresolution analyses of `L²(ℝ)`

A multiresolution analysis is an increasing sequence `⋯ ⊆ V₋₁ ⊆ V₀ ⊆ V₁ ⊆ ⋯` of closed subspaces
of `L²(ℝ)`, with dense union and trivial intersection, in which `V (j + 1)` consists of the
functions `f(2 ·)` with `f ∈ V j`. It is orthonormal with scaling function `φ` when the integer
translates of `φ` are an orthonormal basis of `V 0`. By dilation, the atoms
`φ_{j,k} = 2^{j/2} φ(2^j · - k)` are then an orthonormal basis of `V j` for every `j ∈ ℤ`. The
standard example is the Haar analysis, where `V j` consists of the functions constant on the dyadic
intervals of length `2^{-j}` and `φ` is the indicator of `[0, 1)`.

## Main definitions

* `TauCeti.IsOrthonormalMRA`: `V` is an orthonormal multiresolution analysis with scaling
  function `φ`.

## Main results

* `TauCeti.IsOrthonormalMRA.orthonormal_waveletAtom`,
  `TauCeti.IsOrthonormalMRA.topologicalClosure_span_waveletAtom`: the atoms `φ_{j,k}`, `k ∈ ℤ`, are
  an orthonormal basis of `V j`.

## References

* A. Cohen, *Numerical Analysis of Wavelet Methods*, Studies in Mathematics and its Applications
  32, North-Holland, 2003, Definition 2.2.1 and §2.6.
* R. A. DeVore, *Nonlinear approximation*, Acta Numerica 7 (1998), 51–150, §7.
-/

public section

open Set
open scoped InnerProductSpace

namespace TauCeti

/-- An **orthonormal multiresolution analysis** of `L²(ℝ)` with scaling function `φ`: closed nested
subspaces `V j` with dense union and trivial intersection, each obtained from the previous one by
the dilation `f ↦ f(2 ·)`, such that the integer translates of `φ` are an orthonormal basis of
`V 0`. -/
structure IsOrthonormalMRA (V : ℤ → Submodule ℝ L2R) (φ : L2R) : Prop where
  /-- The spaces are nested. -/
  le_succ : ∀ j, V j ≤ V (j + 1)
  /-- The spaces are closed. -/
  isClosed : ∀ j, IsClosed (V j : Set L2R)
  /-- The union of the spaces is dense. -/
  dense : (⨆ j, V j).topologicalClosure = ⊤
  /-- The intersection of the spaces is trivial. -/
  iInf_eq_bot : ⨅ j, V j = ⊥
  /-- `f` lies in `V j` exactly when `f(2 ·)` lies in `V (j + 1)`. -/
  scale : ∀ j (f : L2R), f ∈ V j ↔ waveletAtom 1 0 f ∈ V (j + 1)
  /-- The integer translates of the scaling function are orthonormal. -/
  orthonormal : Orthonormal ℝ (fun k : ℤ ↦ waveletAtom 0 k φ)
  /-- The integer translates of the scaling function span a dense subspace of `V 0`. -/
  span_eq : (Submodule.span ℝ (range fun k : ℤ ↦ waveletAtom 0 k φ)).topologicalClosure = V 0

namespace IsOrthonormalMRA

variable {V : ℤ → Submodule ℝ L2R} {φ : L2R} (hV : IsOrthonormalMRA V φ)
include hV

/-- The spaces of a multiresolution analysis increase with the level. -/
protected theorem monotone : Monotone V := monotone_int_of_le_succ hV.le_succ

/-- Dilation by `2^{-i}` carries `V j` onto `V (j + i)`. -/
theorem waveletAtom_zero_mem_iff (i j : ℤ) {f : L2R} :
    waveletAtom i 0 f ∈ V (j + i) ↔ f ∈ V j := by
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [← ih, hV.scale (j + i), waveletAtom_zero_waveletAtom, add_comm 1 (i : ℤ), add_assoc]
  | pred i ih =>
    rw [← ih, hV.scale, waveletAtom_zero_waveletAtom]
    ring_nf

/-- On every level `j`, the atoms `φ_{j,k}` of the scaling function are orthonormal. -/
theorem orthonormal_waveletAtom (j : ℤ) : Orthonormal ℝ (fun k : ℤ ↦ waveletAtom j k φ) := by
  simpa [Function.comp_def] using
    hV.orthonormal.comp_linearIsometryEquiv (waveletAtom j 0)

/-- The atoms `φ_{j,k}` of the scaling function lie in `V j`. -/
theorem waveletAtom_mem (j k : ℤ) : waveletAtom j k φ ∈ V j := by
  have h0 : waveletAtom 0 k φ ∈ V 0 :=
    hV.span_eq ▸ Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
  simpa using (hV.waveletAtom_zero_mem_iff j 0).2 h0

/-- On every level `j`, the closed span of the atoms `φ_{j,k}` of the scaling function is `V j`. -/
theorem topologicalClosure_span_waveletAtom (j : ℤ) :
    (Submodule.span ℝ (range fun k : ℤ ↦ waveletAtom j k φ)).topologicalClosure = V j := by
  refine le_antisymm (Submodule.topologicalClosure_minimal _
    (Submodule.span_le.2 (range_subset_iff.2 (hV.waveletAtom_mem j))) (hV.isClosed j)) ?_
  intro f hf
  have h0 : waveletAtom (-j) 0 f ∈ V 0 := by
    simpa using (hV.waveletAtom_zero_mem_iff (-j) j).2 hf
  rw [← hV.span_eq] at h0
  have h1 := Submodule.topologicalClosure_map (waveletAtom j 0 : L2R →L[ℝ] L2R) _
    (Submodule.mem_map_of_mem h0)
  rw [Submodule.map_span, ← range_comp] at h1
  simpa [Function.comp_def] using h1

/-- A function orthogonal to all `V j` of level at least `j₀` vanishes. -/
theorem eq_zero_of_forall_mem_orthogonal {f : L2R} (j₀ : ℤ)
    (hf : ∀ j ≥ j₀, f ∈ (V j)ᗮ) : f = 0 := by
  have h1 : f ∈ (⨆ j, V j)ᗮ := by
    rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    exact fun j ↦
      Submodule.orthogonal_le (hV.monotone (le_max_left j j₀)) (hf _ (le_max_right _ _))
  rwa [← Submodule.orthogonal_closure, hV.dense, Submodule.top_orthogonal_eq_bot,
    Submodule.mem_bot] at h1

end IsOrthonormalMRA

end TauCeti
