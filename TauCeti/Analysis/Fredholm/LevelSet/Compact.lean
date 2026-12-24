/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import TauCeti.Analysis.Fredholm.LevelSet.Basic
import TauCeti.Analysis.Fredholm.Proper
import TauCeti.Analysis.Fredholm.Stabilization
import TauCeti.Topology.Maps.IsClosedEmbedding

/-!
# Compact and finite level sets of a family of Fredholm problems

Let `E` and `F` be Banach spaces, `Λ` a finite-dimensional space of parameters and
`f : E × Λ → F` a family of equations `f (x, l) = y` in the unknown `x`. This file bounds the
solution sets of the equations of the family near a compact set `Z ⊆ E × Λ` at whose points the
derivative of `f` in `x` is Fredholm.

At such a point the full derivative of `f` is Fredholm as well, since `Λ` adds only finitely many
directions (`ContinuousLinearMap.IsFredholm.coprod_of_finiteDimensional`). So `f` is proper on
arbitrarily small neighbourhoods `N` of `Z`
(`IsCompact.exists_mem_nhdsSet_forall_isCompact_inter_preimage`), and the solutions in `N` at each
fixed parameter form a compact set. If moreover the derivative in `x` at each of these solutions is
injective with closed range, the solutions are isolated, and there are only finitely many. The
neighbourhood `N` does not depend on the parameter. In a transversality argument, where the
solutions in a neighbourhood of `Z` are nondegenerate only for generic parameters, this makes the
number of solutions near `Z` finite for each generic parameter.

## Main results

* `IsCompact.exists_mem_nhdsSet_forall_isCompact_setOf_mem`: near `Z` the solutions at each
  parameter form a compact set.
* `IsCompact.exists_mem_nhdsSet_forall_finite_setOf_eq`: near `Z` there are finitely many
  solutions at each parameter at which they are nondegenerate.

## References

* S. Smale, *An infinite dimensional version of Sard's theorem*, Amer. J. Math. 87 (1965), 861–866.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Appendix A.
-/

public section

open Set Topology Function

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
  {E F Λ : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ] [FiniteDimensional 𝕜 Λ]
  {f : E × Λ → F} {D : E × Λ → E × Λ →L[𝕜] F} {Z U : Set (E × Λ)}

/-- **Compact solution sets in a family of Fredholm problems.** Let `Λ` be finite-dimensional, let
`f : E × Λ → F` be strictly differentiable at each point of a compact set `Z`, and let its
derivative there in the direction of `E` be Fredholm. Then every neighbourhood `U` of `Z` contains a
neighbourhood `N` of `Z` such that for every compact `L ⊆ F` and every parameter `l`, the points
`x` with `(x, l) ∈ N` and `f (x, l) ∈ L` form a compact set. -/
theorem _root_.IsCompact.exists_mem_nhdsSet_forall_isCompact_setOf_mem (hZ : IsCompact Z)
    (hU : U ∈ 𝓝ˢ Z) (hf : ∀ z ∈ Z, HasStrictFDerivAt f (D z) z)
    (hD : ∀ z ∈ Z, ((D z).comp (ContinuousLinearMap.inl 𝕜 E Λ)).IsFredholm) :
    ∃ N ∈ 𝓝ˢ Z, N ⊆ U ∧ ∀ L : Set F, IsCompact L → ∀ l : Λ,
      IsCompact {x | (x, l) ∈ N ∧ f (x, l) ∈ L} := by
  have : CompleteSpace Λ := FiniteDimensional.completeSpace 𝕜 Λ
  -- Finitely many parameter directions keep the derivative Fredholm.
  have hF (z) (hz : z ∈ Z) : (D z).IsFredholm := by
    simpa using (hD z hz).coprod_of_finiteDimensional ((D z).comp (.inr 𝕜 E Λ))
  obtain ⟨N, hN, hNU, hprop⟩ := hZ.exists_mem_nhdsSet_forall_isCompact_inter_preimage hU hf
    (fun z hz ↦ (hF z hz).isClosed_range) (fun z hz ↦ (hF z hz).finite_ker)
    fun z hz ↦ (hF z hz).closedComplemented_ker
  exact ⟨N, hN, hNU, fun L hL l ↦ (isClosedEmbedding_prodMkLeft l).isCompact_preimage (hprop L hL)⟩

/-- **Finitely many nondegenerate solutions in a family of Fredholm problems.** Let `Λ` be
finite-dimensional, let `f : E × Λ → F` be strictly differentiable at each point of a compact set
`Z`, and let its derivative there in the direction of `E` be Fredholm. Then every neighbourhood `U`
of `Z` contains a neighbourhood `N` of `Z`, independent of the parameter, such that the equation
`f (x, l) = y` has finitely many solutions `x` with `(x, l) ∈ N`, for every right-hand side `y` and
every parameter `l` at which the derivative of `f (·, l)` at each of these solutions is injective
with closed range. -/
theorem _root_.IsCompact.exists_mem_nhdsSet_forall_finite_setOf_eq (hZ : IsCompact Z)
    (hU : U ∈ 𝓝ˢ Z) (hf : ∀ z ∈ Z, HasStrictFDerivAt f (D z) z)
    (hD : ∀ z ∈ Z, ((D z).comp (ContinuousLinearMap.inl 𝕜 E Λ)).IsFredholm) :
    ∃ N ∈ 𝓝ˢ Z, N ⊆ U ∧ ∀ (y : F) (l : Λ) (A : E → E →L[𝕜] F),
      (∀ x, (x, l) ∈ N → f (x, l) = y → HasFDerivAt (fun x ↦ f (x, l)) (A x) x ∧
        Injective (A x) ∧ IsClosed (range (A x))) →
      {x | (x, l) ∈ N ∧ f (x, l) = y}.Finite := by
  obtain ⟨N, hN, hNU, hcpt⟩ := hZ.exists_mem_nhdsSet_forall_isCompact_setOf_mem hU hf hD
  refine ⟨N, hN, hNU, fun y l A hA ↦ ?_⟩
  have h : {x | (x, l) ∈ N ∧ f (x, l) = y} = {x | f (x, l) = y} ∩ {x | (x, l) ∈ N} := by
    ext x
    exact and_comm
  have hK := hcpt {y} isCompact_singleton l
  simp only [mem_singleton_iff, h] at hK ⊢
  exact finite_levelSet_inter_of_injective_of_isClosed_range hK (fun x hx ↦ (hA x hx.2 hx.1).1)
    (fun x hx ↦ (hA x hx.2 hx.1).2.1) fun x hx ↦ (hA x hx.2 hx.1).2.2

end TauCeti
