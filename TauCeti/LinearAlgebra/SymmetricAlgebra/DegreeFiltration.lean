/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading

/-!
# The degree filtration of a symmetric algebra and its grading

The degree filtration of `SymmetricAlgebra R M` is the word filtration
`TauCeti.Algebra.wordFiltration` of the generator map: its `k`-th step is spanned by the products of
at most `k` generators. Since every such product is homogeneous of degree at most `k`, an element of
the `k`-th step has no homogeneous component of degree above `k`
(`TauCeti.SymmetricAlgebra.coe_decompose_eq_zero_of_mem_wordFiltration`), and conversely
(`TauCeti.SymmetricAlgebra.mem_wordFiltration_iff_coe_decompose_eq_zero`). In particular a nonzero
homogeneous element of degree `n` does not have degree below `n`
(`TauCeti.SymmetricAlgebra.disjoint_homogeneousSubmodule_wordFiltrationPrevious`), which is how
leading terms are read off in degree inductions on the symmetric algebra. A linear map
`f : M → N` preserves degrees under `SymmetricAlgebra.map f : S(M) → S(N)`, and a linear
equivalence does so in both directions (`TauCeti.SymmetricAlgebra.map_mem_wordFiltration_iff`).

## Main results

* `TauCeti.SymmetricAlgebra.coe_decompose_eq_zero_of_mem_wordFiltration`: an element of degree at
  most `k` has zero homogeneous component in every degree above `k`.
* `TauCeti.SymmetricAlgebra.mem_wordFiltration_iff_coe_decompose_eq_zero`: an element has degree at
  most `k` exactly when its homogeneous components above `k` vanish.
* `TauCeti.SymmetricAlgebra.disjoint_homogeneousSubmodule_wordFiltrationPrevious`: the homogeneous
  elements of degree `n` meet the elements of degree below `n` only in zero.
* `TauCeti.SymmetricAlgebra.coe_decompose_eq_of_sub_mem_wordFiltrationPrevious`: an element equal
  to a homogeneous `p` of degree `n` up to lower degree has degree-`n` component `p`.
* `TauCeti.SymmetricAlgebra.map_mem_wordFiltration`,
  `TauCeti.SymmetricAlgebra.map_mem_wordFiltration_iff`: induced maps preserve degrees.
-/

public section

namespace TauCeti.SymmetricAlgebra

open TauCeti.Algebra

universe u v

variable {R : Type u} {M : Type v} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- **An element of degree at most `k` has no homogeneous component above `k`**: if `x` lies in the
`k`-th step of the degree filtration of the symmetric algebra and `k < n`, then the degree-`n`
homogeneous component of `x` is zero. -/
theorem coe_decompose_eq_zero_of_mem_wordFiltration {k n : ℕ} (hkn : k < n)
    {x : _root_.SymmetricAlgebra R M} (hx : x ∈ wordFiltration (_root_.SymmetricAlgebra.ι R M) k) :
    (DirectSum.decompose (homogeneousSubmodule R M) x n : _root_.SymmetricAlgebra R M) = 0 := by
  rw [wordFiltration_eq_iSup_pow] at hx
  induction hx using Submodule.iSup_induction' with
  | mem i y hy =>
      exact DirectSum.decompose_of_mem_ne _ hy (i.property.trans_lt hkn).ne
  | zero => simp
  | add y z _ _ hy hz => simp [DirectSum.decompose_add, hy, hz]

/-- **An element has degree at most `k` exactly when it has no homogeneous component above `k`**:
`x` lies in the `k`-th step of the degree filtration of the symmetric algebra if and only if its
degree-`n` homogeneous component is zero for every `n > k`. -/
theorem mem_wordFiltration_iff_coe_decompose_eq_zero {k : ℕ} {x : _root_.SymmetricAlgebra R M} :
    x ∈ wordFiltration (_root_.SymmetricAlgebra.ι R M) k ↔
      ∀ n, k < n →
        (DirectSum.decompose (homogeneousSubmodule R M) x n : _root_.SymmetricAlgebra R M) = 0 := by
  classical
  refine ⟨fun hx _ hkn ↦ coe_decompose_eq_zero_of_mem_wordFiltration hkn hx, fun hx ↦ ?_⟩
  rw [← DirectSum.sum_support_decompose (homogeneousSubmodule R M) x]
  refine Submodule.sum_mem _ fun n _ ↦ ?_
  rcases le_or_gt n k with hnk | hkn
  · exact wordFiltration_mono _ hnk (range_pow_le_wordFiltration _ n (SetLike.coe_mem _))
  · rw [hx n hkn]
    exact zero_mem _

/-- **A homogeneous element of degree `n` has degree below `n` only if it is zero**: the degree-`n`
homogeneous submodule of the symmetric algebra is disjoint from the step of the degree filtration
preceding degree `n`. -/
theorem disjoint_homogeneousSubmodule_wordFiltrationPrevious (n : ℕ) :
    Disjoint (homogeneousSubmodule R M n)
      (wordFiltrationPrevious (_root_.SymmetricAlgebra.ι R M) n) := by
  refine Submodule.disjoint_def.mpr fun x hxn hx ↦ ?_
  cases n with
  | zero => rwa [wordFiltrationPrevious_zero, Submodule.mem_bot] at hx
  | succ k =>
      rw [wordFiltrationPrevious_succ] at hx
      rw [← DirectSum.decompose_of_mem_same _ hxn]
      exact coe_decompose_eq_zero_of_mem_wordFiltration (Nat.lt_succ_self k) hx

section Map

variable {N : Type*} [AddCommMonoid N] [Module R N]

/-- A linear map `f : M → N` preserves degrees under `S(M) → S(N)`. -/
theorem map_mem_wordFiltration (f : M →ₗ[R] N) {n : ℕ} {p : _root_.SymmetricAlgebra R M}
    (hp : p ∈ wordFiltration (_root_.SymmetricAlgebra.ι R M) n) :
    _root_.SymmetricAlgebra.map R f p ∈ wordFiltration (_root_.SymmetricAlgebra.ι R N) n :=
  TauCeti.Algebra.map_mem_wordFiltration _ _ _ (fun m ↦ by
    rw [_root_.SymmetricAlgebra.map_apply_ι]; exact apply_mem_wordFiltration_one _ _) hp

/-- A linear equivalence `e : M ≃ N` preserves degrees under `S(M) ≃ S(N)`, in both directions. -/
theorem map_mem_wordFiltration_iff (e : M ≃ₗ[R] N) {n : ℕ} {p : _root_.SymmetricAlgebra R M} :
    _root_.SymmetricAlgebra.map R e.toLinearMap p ∈
        wordFiltration (_root_.SymmetricAlgebra.ι R N) n ↔
      p ∈ wordFiltration (_root_.SymmetricAlgebra.ι R M) n := by
  refine ⟨fun h ↦ ?_, map_mem_wordFiltration _⟩
  have := map_mem_wordFiltration e.symm.toLinearMap h
  simpa [← AlgHom.comp_apply, _root_.SymmetricAlgebra.map_comp_map] using this

end Map

section Ring

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

/-- **The leading term of an element is read off from its degree-`n` component**: if `x` agrees with
the homogeneous element `p` of degree `n` up to degree below `n`, then the degree-`n` homogeneous
component of `x` is `p`. -/
theorem coe_decompose_eq_of_sub_mem_wordFiltrationPrevious {n : ℕ}
    {x p : _root_.SymmetricAlgebra R M} (hp : p ∈ homogeneousSubmodule R M n)
    (hx : x - p ∈ wordFiltrationPrevious (_root_.SymmetricAlgebra.ι R M) n) :
    (DirectSum.decompose (homogeneousSubmodule R M) x n : _root_.SymmetricAlgebra R M) = p := by
  cases n with
  | zero =>
      rw [wordFiltrationPrevious_zero, Submodule.mem_bot, sub_eq_zero] at hx
      rw [hx, DirectSum.decompose_of_mem_same _ hp]
  | succ k =>
      rw [wordFiltrationPrevious_succ] at hx
      have h := coe_decompose_eq_zero_of_mem_wordFiltration (Nat.lt_succ_self k) hx
      rwa [DirectSum.decompose_sub, DirectSum.sub_apply, Submodule.coe_sub,
        DirectSum.decompose_of_mem_same _ hp, sub_eq_zero] at h

end Ring

end TauCeti.SymmetricAlgebra
