/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Trace

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Trace.Basic

/-!
# The centralizer of an idempotent endomorphism

An idempotent endomorphism `f` of a module `M` over a commutative ring splits `M` as the direct
sum of its range and its kernel. An endomorphism commutes with `f` exactly when it preserves both
summands (Mathlib's `LinearMap.IsIdempotentElem.commute_iff`), so the centralizer of `f` is the
algebra of endomorphisms that are block diagonal for this splitting. This file identifies it, as
an algebra, with the product `End(range f) × End(ker f)`: an endomorphism commuting with `f`
corresponds to its pair of restrictions.

The trace of an endomorphism commuting with `f` is the sum of the traces of its two blocks, and
when both summands are free of finite ranks `a` and `b`, the centralizer has finrank
`a ^ 2 + b ^ 2`. Applied to the idempotent `½ (1 + c)` of an involution `c`, this is the
dimension count for the centralizer of an involution with eigenspaces of dimensions `a` and `b`.

## Main definitions

* `LinearMap.IsIdempotentElem.centralizerAlgEquiv`: for an idempotent `f`, the algebra
  equivalence between the centralizer of `f` and `End(range f) × End(ker f)`, sending an
  endomorphism to its restrictions.

## Main results

* `LinearMap.IsIdempotentElem.coe_centralizerAlgEquiv_fst_apply`,
  `LinearMap.IsIdempotentElem.coe_centralizerAlgEquiv_snd_apply`: the two components are the
  restrictions to the range and to the kernel.
* `LinearMap.IsIdempotentElem.centralizerAlgEquiv_symm_apply_apply`: the inverse sends `(A, B)`
  to `x ↦ A (f x) + B (x - f x)`.
* `LinearMap.IsIdempotentElem.trace_eq_trace_fst_add_trace_snd`: the trace of an endomorphism
  commuting with `f` is the sum of the traces of its restrictions.
* `LinearMap.IsIdempotentElem.finrank_centralizer`: the centralizer has rank
  `rank (range f) ^ 2 + rank (ker f) ^ 2`.
* `LinearMap.IsIdempotentElem.range_trace_comp_subtype_centralizer`: over a field, the trace is
  onto on the centralizer of an idempotent of a nonzero finite-dimensional space.
* `LinearMap.IsIdempotentElem.finrank_centralizer_inf_ker_trace`: over a field, the trace-zero part
  of the centralizer has dimension `a ^ 2 + b ^ 2 - 1`, where `a` and `b` are the dimensions of
  `range f` and `ker f`.
-/

public section

open Module Submodule

namespace LinearMap.IsIdempotentElem

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {f : Module.End R M}

/-- The block-diagonal endomorphism of `M` with blocks `A` on `range f` and `B` on `ker f`. -/
private noncomputable def blockDiag (hf : IsIdempotentElem f) :
    Module.End R (range f) × Module.End R (ker f) →ₐ[R] Module.End R M :=
  ((prodEquivOfIsCompl _ _ (LinearMap.IsIdempotentElem.isCompl hf)).conjAlgEquiv R).toAlgHom.comp
    (LinearMap.prodMapAlgHom R _ _)

/-- `blockDiag` conjugates the product map of the blocks by the decomposition
`range f × ker f ≃ M`. -/
private theorem blockDiag_eq_conj (hf : IsIdempotentElem f)
    (p : Module.End R (range f) × Module.End R (ker f)) :
    blockDiag hf p = (prodEquivOfIsCompl _ _ (LinearMap.IsIdempotentElem.isCompl hf)).conj
      (prodMap p.1 p.2) := by
  rw [LinearEquiv.conj_apply]
  exact LinearEquiv.conjAlgEquiv_apply (R := R) _ (prodMap p.1 p.2)

private theorem blockDiag_apply_of_mem_range (hf : IsIdempotentElem f)
    (A : Module.End R (range f)) (B : Module.End R (ker f)) (x : range f) :
    blockDiag hf (A, B) x = A x := by
  simp [blockDiag, LinearEquiv.conjAlgEquiv_apply]

private theorem blockDiag_apply_of_mem_ker (hf : IsIdempotentElem f)
    (A : Module.End R (range f)) (B : Module.End R (ker f)) (x : ker f) :
    blockDiag hf (A, B) x = B x := by
  simp [blockDiag, LinearEquiv.conjAlgEquiv_apply]

private theorem blockDiag_apply (hf : IsIdempotentElem f) (A : Module.End R (range f))
    (B : Module.End R (ker f)) (x : M) :
    blockDiag hf (A, B) x =
      A ⟨f x, mem_range_self f x⟩ + B ⟨x - f x, ker_eq_range hf ▸ ⟨x, rfl⟩⟩ := by
  conv_lhs => rw [← add_sub_cancel (f x) x]
  rw [map_add, ← blockDiag_apply_of_mem_range hf A B ⟨f x, mem_range_self f x⟩,
    ← blockDiag_apply_of_mem_ker hf A B ⟨x - f x, ker_eq_range hf ▸ ⟨x, rfl⟩⟩]

private theorem blockDiag_injective (hf : IsIdempotentElem f) :
    Function.Injective (blockDiag hf) := by
  rintro ⟨A, B⟩ ⟨A', B'⟩ h
  refine Prod.ext (LinearMap.ext fun x ↦ Subtype.ext ?_) (LinearMap.ext fun x ↦ Subtype.ext ?_)
  · rw [← blockDiag_apply_of_mem_range hf, ← blockDiag_apply_of_mem_range hf, h]
  · rw [← blockDiag_apply_of_mem_ker hf, ← blockDiag_apply_of_mem_ker hf, h]

private theorem range_blockDiag (hf : IsIdempotentElem f) :
    (blockDiag hf).range = Subalgebra.centralizer R {f} := by
  ext T
  simp only [AlgHom.mem_range, Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  constructor
  · rintro ⟨⟨A, B⟩, rfl⟩
    have h := congrArg (blockDiag hf) (show ((1, 0) : _ × Module.End R (ker f)) * (A, B) =
      (A, B) * (1, 0) by simp)
    rwa [map_mul, map_mul, blockDiag_eq_conj hf (1, 0), Module.End.one_eq_id,
      ← (isProj_range f hf).eq_conj_prodMap] at h
  · intro hT
    obtain ⟨hr, hk⟩ := (commute_iff hf).1 hT
    rw [Module.End.mem_invtSubmodule] at hr hk
    refine ⟨(T.restrict fun x hx ↦ hr hx, T.restrict fun x hx ↦ hk hx), LinearMap.ext fun x ↦ ?_⟩
    rw [blockDiag_apply]
    simp

/-- **The centralizer of an idempotent is a product of endomorphism algebras.** For an idempotent
endomorphism `f` of `M`, an endomorphism commuting with `f` preserves `range f` and `ker f`, and
sending it to its pair of restrictions is an algebra equivalence between the centralizer of `f` and
`End(range f) × End(ker f)`. -/
noncomputable def centralizerAlgEquiv (hf : IsIdempotentElem f) :
    Subalgebra.centralizer R {f} ≃ₐ[R] Module.End R (range f) × Module.End R (ker f) :=
  ((AlgEquiv.ofInjective (blockDiag hf) (blockDiag_injective hf)).trans
    (Subalgebra.equivOfEq _ _ (range_blockDiag hf))).symm

private theorem coe_centralizerAlgEquiv_symm (hf : IsIdempotentElem f)
    (p : Module.End R (range f) × Module.End R (ker f)) :
    ((centralizerAlgEquiv hf).symm p : Module.End R M) = blockDiag hf p := by
  rw [centralizerAlgEquiv, AlgEquiv.symm_symm, AlgEquiv.trans_apply, Subalgebra.equivOfEq_apply,
    AlgEquiv.ofInjective_apply]

/-- The inverse of `LinearMap.IsIdempotentElem.centralizerAlgEquiv` sends `(A, B)` to the
endomorphism `x ↦ A (f x) + B (x - f x)`, which is `A` on `range f` and `B` on `ker f`. -/
theorem centralizerAlgEquiv_symm_apply_apply (hf : IsIdempotentElem f)
    (A : Module.End R (range f)) (B : Module.End R (ker f)) (x : M) :
    ((centralizerAlgEquiv hf).symm (A, B) : Module.End R M) x =
      A ⟨f x, mem_range_self f x⟩ + B ⟨x - f x, ker_eq_range hf ▸ ⟨x, rfl⟩⟩ := by
  rw [coe_centralizerAlgEquiv_symm, blockDiag_apply]

/-- On `range f`, the endomorphism with blocks `A` and `B` acts by `A`. -/
@[simp]
theorem centralizerAlgEquiv_symm_apply_coe_range (hf : IsIdempotentElem f)
    (A : Module.End R (range f)) (B : Module.End R (ker f)) (x : range f) :
    ((centralizerAlgEquiv hf).symm (A, B) : Module.End R M) x = A x := by
  rw [coe_centralizerAlgEquiv_symm, blockDiag_apply_of_mem_range]

/-- On `ker f`, the endomorphism with blocks `A` and `B` acts by `B`. -/
@[simp]
theorem centralizerAlgEquiv_symm_apply_coe_ker (hf : IsIdempotentElem f)
    (A : Module.End R (range f)) (B : Module.End R (ker f)) (x : ker f) :
    ((centralizerAlgEquiv hf).symm (A, B) : Module.End R M) x = B x := by
  rw [coe_centralizerAlgEquiv_symm, blockDiag_apply_of_mem_ker]

/-- The first component of `LinearMap.IsIdempotentElem.centralizerAlgEquiv` is the restriction to
`range f`. -/
@[simp]
theorem coe_centralizerAlgEquiv_fst_apply (hf : IsIdempotentElem f)
    (T : Subalgebra.centralizer R {f}) (x : range f) :
    ((centralizerAlgEquiv hf T).1 x : M) = (T : Module.End R M) x := by
  conv_rhs => rw [← (centralizerAlgEquiv hf).symm_apply_apply T]
  rw [← Prod.mk.eta (p := (centralizerAlgEquiv hf) T), centralizerAlgEquiv_symm_apply_coe_range]

/-- The second component of `LinearMap.IsIdempotentElem.centralizerAlgEquiv` is the restriction to
`ker f`. -/
@[simp]
theorem coe_centralizerAlgEquiv_snd_apply (hf : IsIdempotentElem f)
    (T : Subalgebra.centralizer R {f}) (x : ker f) :
    ((centralizerAlgEquiv hf T).2 x : M) = (T : Module.End R M) x := by
  conv_rhs => rw [← (centralizerAlgEquiv hf).symm_apply_apply T]
  rw [← Prod.mk.eta (p := (centralizerAlgEquiv hf) T), centralizerAlgEquiv_symm_apply_coe_ker]

section Finite

variable [Module.Free R (range f)] [Module.Finite R (range f)] [Module.Free R (ker f)]
  [Module.Finite R (ker f)]

/-- The trace of the endomorphism with blocks `A` on `range f` and `B` on `ker f` is
`trace A + trace B`. -/
@[simp]
theorem trace_centralizerAlgEquiv_symm_apply (hf : IsIdempotentElem f)
    (A : Module.End R (range f)) (B : Module.End R (ker f)) :
    trace R M ((centralizerAlgEquiv hf).symm (A, B)) = trace R _ A + trace R _ B := by
  rw [coe_centralizerAlgEquiv_symm, blockDiag_eq_conj, trace_conj', trace_prodMap']

/-- **The trace of an endomorphism commuting with an idempotent `f`** is the sum of the traces of
its restrictions to `range f` and to `ker f`. -/
theorem trace_eq_trace_fst_add_trace_snd (hf : IsIdempotentElem f)
    (T : Subalgebra.centralizer R {f}) :
    trace R M T =
      trace R _ (centralizerAlgEquiv hf T).1 + trace R _ (centralizerAlgEquiv hf T).2 := by
  rw [← trace_centralizerAlgEquiv_symm_apply hf, Prod.mk.eta, AlgEquiv.symm_apply_apply]

/-- **The rank of the centralizer of an idempotent.** If `range f` and `ker f` are free of finite
ranks `a` and `b`, the centralizer of `f` has finrank `a ^ 2 + b ^ 2`. -/
theorem finrank_centralizer [StrongRankCondition R] (hf : IsIdempotentElem f) :
    finrank R (Subalgebra.centralizer R {f}) = finrank R (range f) ^ 2 + finrank R (ker f) ^ 2 := by
  rw [(centralizerAlgEquiv hf).toLinearEquiv.finrank_eq, finrank_prod, finrank_linearMap,
    finrank_linearMap, sq, sq]

end Finite

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {f : Module.End K V}

/-- The trace takes every value on the centralizer of an idempotent of a nonzero
finite-dimensional vector space: some block of a block-diagonal endomorphism lives on a nonzero
summand, where the trace is onto. -/
theorem range_trace_comp_subtype_centralizer [Nontrivial V] (hf : IsIdempotentElem f) :
    range (trace K V ∘ₗ (Subalgebra.toSubmodule (Subalgebra.centralizer K {f})).subtype) = ⊤ := by
  refine range_eq_top.2 fun r ↦ ?_
  rcases subsingleton_or_nontrivial (range f) with hr | hr
  · have : Nontrivial (ker f) := by
      rw [← not_subsingleton_iff_nontrivial]
      intro
      exact not_subsingleton V
        (prodEquivOfIsCompl _ _ (LinearMap.IsIdempotentElem.isCompl hf)).symm.toEquiv.subsingleton
    obtain ⟨B, hB⟩ := LinearMap.trace_surjective (R := K) (M := ker f) r
    exact ⟨(centralizerAlgEquiv hf).symm (0, B),
      (trace_centralizerAlgEquiv_symm_apply hf 0 B).trans (by rw [map_zero, zero_add, hB])⟩
  · obtain ⟨A, hA⟩ := LinearMap.trace_surjective (R := K) (M := range f) r
    exact ⟨(centralizerAlgEquiv hf).symm (A, 0),
      (trace_centralizerAlgEquiv_symm_apply hf A 0).trans (by rw [map_zero, add_zero, hA])⟩

/-- **The trace-zero part of the centralizer of an idempotent.** For an idempotent `f` of a
finite-dimensional vector space whose range and kernel have dimensions `a` and `b`, the
endomorphisms of trace zero commuting with `f` form a space of dimension `a ^ 2 + b ^ 2 - 1`. The
trace is onto on the centralizer, so it cuts the dimension by exactly one, with no condition on
the characteristic. When the space is zero both sides vanish. -/
theorem finrank_centralizer_inf_ker_trace (hf : IsIdempotentElem f) :
    finrank K ↥(Subalgebra.toSubmodule (Subalgebra.centralizer K {f}) ⊓ ker (trace K V)) =
      finrank K (range f) ^ 2 + finrank K (ker f) ^ 2 - 1 := by
  set C := Subalgebra.toSubmodule (Subalgebra.centralizer K {f})
  have hrn := finrank_range_add_finrank_ker (trace K V ∘ₗ C.subtype)
  have hk : finrank K ↥(C ⊓ ker (trace K V)) = finrank K ↥(comap C.subtype (ker (trace K V))) := by
    rw [← map_comap_subtype]
    exact (equivMapOfInjective _ C.injective_subtype _).finrank_eq.symm
  rw [ker_comp, ← hk] at hrn
  have hC : finrank K C = finrank K (range f) ^ 2 + finrank K (ker f) ^ 2 :=
    finrank_centralizer hf
  rcases subsingleton_or_nontrivial V with hV | hV
  · have h₁ : finrank K (range f) = 0 := finrank_zero_of_subsingleton
    have h₂ : finrank K (ker f) = 0 := finrank_zero_of_subsingleton
    rw [h₁, h₂]
    exact finrank_zero_of_subsingleton
  · rw [range_trace_comp_subtype_centralizer hf, finrank_top, finrank_self] at hrn
    omega

end Field

end LinearMap.IsIdempotentElem
