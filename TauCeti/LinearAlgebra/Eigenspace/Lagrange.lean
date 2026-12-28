/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Idempotents
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.LinearAlgebra.Lagrange

/-!
# Lagrange projectors of a diagonalizable endomorphism

Let `f` be an endomorphism of a vector space over a field `K`, and let `v j`, `j ∈ s`, be finitely
many distinct scalars. For `i ∈ s`, the value at `f` of the Lagrange basis polynomial at `v i`,
`∏ (f - v j) / (v i - v j)` over the `j ∈ s` other than `i`, fixes the eigenvectors of `f` for `v i`
and kills those for the other `v j`. Hence, if the eigenspaces for the `v j` span the space, it is
the projection onto the eigenspace for `v i` along the others.

The space may have infinite dimension. The spanning condition is stated for subspaces `W j` of the
eigenspaces, so that the results apply directly to simultaneous eigenspaces of several operators.

For the projection onto the eigenspace of one isolated root, where the other eigenvalues may be
repeated, see `Module.End.isolatedRootProjection`.

## Main results

* `Module.End.isProj_aeval_lagrangeBasis`: if the other nodes differ from `v i` and the eigenspaces
  span, the value of the Lagrange basis polynomial at `v i` is a projection onto the eigenspace.
* `Module.End.completeOrthogonalIdempotents_aeval_lagrangeBasis`: if all the nodes are distinct and
  the eigenspaces span, the projections for `i ∈ s` are complete orthogonal idempotents.
-/

public section

open Polynomial

namespace Module.End

variable {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M] [DecidableEq ι] {f : End K M}
  {s : Finset ι} {v : ι → K} {i j : ι} {x : M}

/-- The Lagrange basis polynomial at `v i` fixes the eigenvectors of `f` for `v i`, if the other
nodes differ from `v i`. The index `i` need not belong to `s`. -/
theorem aeval_lagrangeBasis_apply_of_mem_eigenspace (hv : ∀ j ∈ s, j ≠ i → v j ≠ v i)
    (hx : x ∈ f.eigenspace (v i)) : aeval f (Lagrange.basis s v i) x = x := by
  rw [aeval_apply_of_mem_apply_eq_smul (mem_eigenspace_iff.1 hx), Lagrange.eval_basis,
    Finset.prod_eq_one, one_smul]
  intro j hj
  obtain ⟨hji, hj⟩ := Finset.mem_erase.1 hj
  exact div_self (sub_ne_zero.2 (hv j hj hji).symm)

/-- The Lagrange basis polynomial at `v i` kills the eigenvectors of `f` for the other nodes. -/
theorem aeval_lagrangeBasis_apply_of_mem_eigenspace_of_ne (hj : j ∈ s) (hij : i ≠ j)
    (hx : x ∈ f.eigenspace (v j)) : aeval f (Lagrange.basis s v i) x = 0 := by
  rw [aeval_apply_of_mem_apply_eq_smul (mem_eigenspace_iff.1 hx), Lagrange.eval_basis_of_ne hij hj,
    zero_smul]

variable {W : ι → Submodule K M}

/-- Let `W j` consist of eigenvectors of `f` for `v j`, for `j ∈ s` and for `j = i`, and let the
`W j`, `j ∈ s`, span the space. If the other nodes differ from `v i`, the value at `f` of the
Lagrange basis polynomial at `v i` is a projection onto `W i`. In particular this applies to the
eigenspaces `W j` themselves. -/
theorem isProj_aeval_lagrangeBasis (hv : ∀ j ∈ s, j ≠ i → v j ≠ v i)
    (hWi : W i ≤ f.eigenspace (v i)) (hW : ∀ j ∈ s, W j ≤ f.eigenspace (v j))
    (htop : ⨆ j ∈ s, W j = ⊤) :
    LinearMap.IsProj (W i) (aeval f (Lagrange.basis s v i)) where
  map_mem x := by
    suffices h : ⨆ j ∈ s, W j ≤ (W i).comap (aeval f (Lagrange.basis s v i)) from
      h (htop ▸ Submodule.mem_top)
    refine iSup₂_le fun j hj y hy ↦ ?_
    rw [Submodule.mem_comap]
    rcases eq_or_ne i j with rfl | hij
    · rwa [aeval_lagrangeBasis_apply_of_mem_eigenspace hv (hWi hy)]
    · rw [aeval_lagrangeBasis_apply_of_mem_eigenspace_of_ne hj hij (hW j hj hy)]
      exact zero_mem _
  map_id _ hx := aeval_lagrangeBasis_apply_of_mem_eigenspace hv (hWi hx)

/-- Let `W j`, `j ∈ s`, consist of eigenvectors of `f` for `v j`, and let them span the space.
If the scalars `v j`, `j ∈ s`, are distinct, the values at `f` of their Lagrange basis polynomials
are orthogonal idempotents with sum `1`. -/
theorem completeOrthogonalIdempotents_aeval_lagrangeBasis (hv : Set.InjOn v s)
    (hW : ∀ j ∈ s, W j ≤ f.eigenspace (v j)) (htop : ⨆ j ∈ s, W j = ⊤) :
    CompleteOrthogonalIdempotents fun i : s ↦ aeval f (Lagrange.basis s v i) := by
  have hproj (i : s) : LinearMap.IsProj (W i) (aeval f (Lagrange.basis s v i)) :=
    isProj_aeval_lagrangeBasis (fun j hj hji ↦ hv.ne hj i.property hji) (hW i i.property) hW htop
  refine ⟨⟨fun i ↦ (hproj i).isIdempotentElem, fun i j hij ↦ LinearMap.ext fun x ↦ ?_⟩, ?_⟩
  · exact aeval_lagrangeBasis_apply_of_mem_eigenspace_of_ne j.property (Subtype.coe_ne_coe.2 hij)
      (hW j j.property ((hproj j).map_mem x))
  · rcases s.eq_empty_or_nonempty with rfl | hs
    · have : Subsingleton M := (Submodule.subsingleton_iff K).1
        (subsingleton_of_bot_eq_top (by simpa using htop))
      exact Subsingleton.elim _ _
    · rw [Finset.sum_coe_sort s fun i ↦ aeval f (Lagrange.basis s v i), ← map_sum,
        Lagrange.sum_basis hv hs, map_one]

end Module.End
