/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.Analysis.Fredholm.ContinuousFamily
import TauCeti.Analysis.Fredholm.Criteria
import TauCeti.Analysis.Normed.Operator.Compact.Estimate

/-!
# The method of continuity for estimates with a compact error

Let `E` and `F` be real or complex Banach spaces, `M` a complete subspace of `E` (for instance the
functions satisfying a boundary condition) and `L₀, L₁ : E →L[𝕜] F`. The classical method of
continuity (`ContinuousLinearMap.existsUnique_mem_apply_eq_of_forall_norm_le_lineMap`) asks for an
estimate `‖x‖ ≤ C ‖L t x‖` on `M` along the segment `L t = (1 - t) L₀ + t L₁`, which already
contains the uniqueness of solutions of `L t x = y`. Elliptic regularity often gives only an
estimate with a compact error,

`‖x‖ ≤ C (‖L t x‖ + ‖K x‖)` for `x ∈ M`, with `K` compact,

for instance with `K` the inclusion `W^{2,p}(Ω) → Lᵖ(Ω)`. This file proves that such estimates still
carry injectivity from `L₀` to `L₁`, provided that every `L t` can be solved for each datum in a
fixed dense subset of `F`
(`ContinuousLinearMap.existsUnique_mem_apply_eq_of_compact_estimate_lineMap`).

By Peetre's argument each `L t` restricted to `M` has finite-dimensional kernel and closed range
(`ContinuousLinearMap.finiteDimensional_ker_of_compact_estimate`,
`ContinuousLinearMap.isClosed_range_of_compact_estimate`). A closed range containing a dense set is
all of `F`, so `L t` is onto and therefore Fredholm, of index `dim ker (L t)`. The index is
constant along a continuous family of Fredholm operators
(`ContinuousLinearMap.index_eq_of_segment`). If `L₀` is injective on `M` its index is `0`, hence so
is the index of `L₁`, and being onto, `L₁` is injective on `M`.

Solvability for a dense set of data thus replaces the regularity of solutions that a proof of
uniqueness would otherwise need. In the `W^{2,p}` theory of the Dirichlet problem it gives
uniqueness for small `p`, where solutions are not regular enough for the maximum principle, from
existence for large exponents, whose solutions lie in every `W^{2,p}`.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, second edition, Chapter IV, §5 (stability of
  the index of semi-Fredholm operators).
* J. Peetre, *Another approach to elliptic boundary problems*, Comm. Pure Appl. Math. 14 (1961),
  711–731.
-/

public section

open Function Set

namespace ContinuousLinearMap

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedSpace ℝ F] [SMulCommClass 𝕜 ℝ F] [CompleteSpace F] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G]

/-- **The method of continuity for estimates with a compact error.** Let `M` be a complete subspace
of `E`, let `L₀, L₁ : E →L[𝕜] F` with `F` complete, and write `L t = (1 - t) L₀ + t L₁`. Suppose
that for every `t ∈ [0, 1]`

* `‖x‖ ≤ C (‖L t x‖ + ‖K x‖)` for `x ∈ M`, with `C` depending on `t` and `K` compact, and
* `L t x = y` has a solution `x ∈ M` for every `y` in a dense set `S ⊆ F`.

If `L₀` is injective on `M`, then for every `f ∈ F` there is exactly one `x ∈ M` with `L₁ x = f`.
-/
theorem existsUnique_mem_apply_eq_of_compact_estimate_lineMap {L₀ L₁ : E →L[𝕜] F}
    (M : Submodule 𝕜 E) [CompleteSpace M] {K : E →L[𝕜] G} (hK : IsCompactOperator K)
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ∃ C : ℝ, ∀ x ∈ M,
      ‖x‖ ≤ C * (‖AffineMap.lineMap L₀ L₁ t x‖ + ‖K x‖))
    {S : Set F} (hS : Dense S)
    (hsolve : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ S, ∃ x ∈ M, AffineMap.lineMap L₀ L₁ t x = y)
    (h₀ : ∀ x ∈ M, L₀ x = 0 → x = 0) (f : F) : ∃! x, x ∈ M ∧ L₁ x = f := by
  -- The segment restricted to `M`.
  set T : ℝ → M →L[𝕜] F := fun t => (AffineMap.lineMap L₀ L₁ t).comp M.subtypeL
  have hT : ∀ t (x : M), T t x = AffineMap.lineMap L₀ L₁ t (x : E) := fun _ _ => rfl
  -- Each `T t` is onto with finite-dimensional kernel, by Peetre's argument and density.
  have hsemi : ∀ t ∈ Icc (0 : ℝ) 1, Surjective (T t) ∧ FiniteDimensional 𝕜 (T t).ker := by
    intro t ht
    obtain ⟨C, hCt⟩ := hC t ht
    obtain ⟨C', K', hK', hbound⟩ := exists_compact_estimate_of_norm_le_mul_add_norm
      (T := T t) (C := C) (K := K.comp M.subtypeL) (hK.comp_clm M.subtypeL) fun x =>
        hCt x x.property
    refine ⟨fun y => ?_, (T t).finiteDimensional_ker_of_compact_estimate hK' hbound⟩
    have hSrange : S ⊆ ((T t).range : Set F) := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hsolve t ht y hy
      exact ⟨⟨x, hx⟩, rfl⟩
    exact (closure_minimal hSrange ((T t).isClosed_range_of_compact_estimate hK' hbound))
      (hS y)
  -- So every `T t` is Fredholm, and `T 0` and `T 1` have the same index.
  have hindex : (T 0).index = (T 1).index := by
    refine index_eq_of_segment (T 0) (T 1) fun t => ?_
    have ht : (1 - (t : ℝ)) • T 0 + (t : ℝ) • T 1 = T t := by
      ext x
      simp [hT, AffineMap.lineMap_apply_module]
    -- `hfin` is the finite-dimensional-kernel instance that `IsFredholm.of_surjective` needs.
    obtain ⟨hsurj, hfin⟩ := hsemi t t.property
    rw [ht]
    exact IsFredholm.of_surjective hsurj
  -- `T 0` is bijective, so both indices vanish, and the onto map `T 1` is bijective.
  obtain ⟨hsurj₀, -⟩ := hsemi 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨hsurj₁, hfin₁⟩ := hsemi 1 (right_mem_Icc.2 zero_le_one)
  have hinj₀ : Injective (T 0) := (injective_iff_map_eq_zero _).2 fun x hx =>
    Subtype.ext (h₀ x x.property (by simpa [hT] using hx))
  have hbij := (T 1).bijective_of_surjective_of_index_eq_zero hfin₁ hsurj₁
    (hindex ▸ (T 0).index_eq_zero_of_bijective ⟨hinj₀, hsurj₀⟩)
  obtain ⟨x, hx⟩ := hsurj₁ f
  simp only [hT, AffineMap.lineMap_apply_one] at hx
  refine ⟨x, ⟨x.property, hx⟩, fun y ⟨hy, hyf⟩ => ?_⟩
  have h := hbij.1 (a₁ := ⟨y, hy⟩) (a₂ := x) (by simp [hT, hyf, hx])
  exact congrArg Subtype.val h

end ContinuousLinearMap
