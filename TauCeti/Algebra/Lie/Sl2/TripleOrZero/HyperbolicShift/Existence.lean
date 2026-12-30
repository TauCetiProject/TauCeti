/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.HyperbolicShift.Basic
public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.InvariantForm
import TauCeti.Algebra.Lie.SkewAdjoint
import TauCeti.Algebra.Lie.Sl2.TripleOrZero.PrimitivePair
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.Flip
import TauCeti.LinearAlgebra.QuadraticForm.SepClosed

/-!
# Existence of hyperbolic shifts in orthogonal and symplectic Lie algebras

Let `B` be a symmetric or alternating bilinear form on a finite-dimensional vector space `M` over a
field `K` of characteristic zero, and let `(h, e, f)` be a zero-inclusive `sl₂` triple in its Lie
algebra `skewAdjointLieSubalgebra B` of skew-adjoint endomorphisms, which is `so(M)` or `sp(M)`
when `B` is nondegenerate. This file constructs elements `y` of the same Lie algebra that commute
with the triple and act on the spaces `U_n` of primitive vectors of weight `n` with the eigenvalues
`1` and `-1` once each and `0` otherwise for `n` in a given finite set `J`, and by zero for the
other `n` (`TauCeti.IsHyperbolicShift`).

The space `U_n` carries the form `γ_n(u, v) = B(u, fⁿ v)` (`LinearMap.BilinForm.primitiveForm`). For
nondegenerate `B`, the eigenvectors of `y` in `U_n` for `1` and `-1`, suitably scaled, form a
hyperbolic pair: `γ_n(u, u) = 0`, `γ_n(v, v) = 0` and `γ_n(u, v) = 1`. This is
`TauCeti.IsHyperbolicShift.exists_primitiveForm_eq_one`, proved in
`TauCeti/Algebra/Lie/Sl2/TripleOrZero/HyperbolicShift/Classification.lean`, whose study of the
eigenvectors in `U_n` applies to small integral shifts as well. Conversely such a pair for each
`n ∈ J` gives a hyperbolic shift: the operator `T_n(u, v)` of
`TauCeti/Algebra/Lie/Sl2/TripleOrZero/PrimitivePair.lean` is skew-adjoint, commutes with the triple,
kills `U_m` for `m ≠ n` and maps `p ∈ U_n` to `γ_n(p, v) u - γ_n(u, p) v`. The shift is
`∑_{n ∈ J} T_n(u_n, v_n)`.

Over a separably closed field and for nondegenerate `B`, a hyperbolic pair exists in `U_n` as soon
as `dim U_n ≥ 2`. The Jordan type of `e` has `dim U_n` blocks of size `n + 1`. In the lists of
extraneous points of Ciubotaru and Harris for the symplectic and spin groups, the sizes `n + 1` with
`n ∈ J` occur at least three times, and are even for alternating `B` and odd for symmetric `B`;
neither restriction is needed here. They characterize the shifts that are small integral shifts, by
`TauCeti/Algebra/Lie/Sl2/TripleOrZero/HyperbolicShift/Classification.lean`.

## Main results

* `TauCeti.IsSl2TripleOrZero.exists_isHyperbolicShift`: a hyperbolic pair in `U_n` for every
  `n ∈ J` gives a hyperbolic shift for `J` in `skewAdjointLieSubalgebra B`.
* `TauCeti.IsSl2TripleOrZero.exists_isHyperbolicShift_of_two_le_finrank`: over a separably closed
  field and for nondegenerate `B`, a hyperbolic shift for `J` exists as soon as `dim U_n ≥ 2` for
  every `n ∈ J`.

## References

* D. Ciubotaru and M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §8.2, Theorem 8.5 and Remark 8.6.
* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, Van
  Nostrand Reinhold, 1993, Chapter 5, §5.1.
-/

public section

open LieModule Module LinearMap.BilinForm

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

section Field

variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] {B : LinearMap.BilinForm K M} {h e f : skewAdjointLieSubalgebra B}

/-- **Hyperbolic shifts from hyperbolic pairs.** Let `(h, e, f)` be a zero-inclusive triple of
skew-adjoint endomorphisms for a symmetric or alternating form `B`. If for every `n ∈ J` the form
`γ_n(u, v) = B(u, fⁿ v)` on the primitive vectors of weight `n` has a hyperbolic pair, then there is
a skew-adjoint endomorphism that is a hyperbolic shift of the triple for `J`. -/
theorem IsSl2TripleOrZero.exists_isHyperbolicShift (t : IsSl2TripleOrZero h e f)
    (hB : B.IsSymm ∨ B.IsAlt) {J : Finset ℕ}
    (hJ : ∀ n ∈ J, ∃ u v, B.primitiveForm h e f n u u = 0 ∧ B.primitiveForm h e f n v v = 0 ∧
      B.primitiveForm h e f n u v = 1) :
    ∃ y : skewAdjointLieSubalgebra B, IsHyperbolicShift K M h e f y J := by
  obtain ⟨ε, -, hBε⟩ := exists_forall_apply_swap_eq_mul hB
  choose! u v huu hvv huv using hJ
  simp only [LinearMap.BilinForm.primitiveForm_apply] at huu hvv huv
  have hu (n : ℕ) := (Submodule.mem_inf.mp (u n).property).2
  have hv (n : ℕ) := (Submodule.mem_inf.mp (v n).property).2
  let y : skewAdjointLieSubalgebra B :=
    ∑ n ∈ J, skewAdjointOfPrimitivePair hBε f n (u n : M) (v n : M)
  -- On the primitive vectors of weight `n`, only the term of `y` at `n` acts.
  have hy {n : ℕ} (hn : n ∈ J) {p : M}
      (hp : p ∈ LinearMap.ker (toEnd K (skewAdjointLieSubalgebra B) M e) ⊓
        (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K)) :
      ⁅y, p⁆ = B p ((toEnd K (skewAdjointLieSubalgebra B) M f ^ n) (v n)) • (u n : M) -
        B (u n) ((toEnd K (skewAdjointLieSubalgebra B) M f ^ n) p) • (v n : M) := by
    rw [sum_lie, ← t.skewAdjointOfPrimitivePair_lie hBε (hu n) (hv n) hp]
    exact Finset.sum_eq_single_of_mem n hn fun k _ hkn ↦
      t.skewAdjointOfPrimitivePair_lie_eq_zero hBε (hu k) (hv k) hp hkn.symm
  refine ⟨y, .of_forall_lie_mem_span t ?_ ?_ (fun n hn ↦ ?_) fun n hn p hp ↦ ?_⟩
  · rw [lie_sum]
    exact Finset.sum_eq_zero fun n _ ↦
      t.lie_e_skewAdjointOfPrimitivePair hBε (u n).property (v n).property
  · rw [lie_sum]
    exact Finset.sum_eq_zero fun n _ ↦
      t.lie_f_skewAdjointOfPrimitivePair hBε (u n).property (v n).property
  · refine ⟨u n, (u n).property, v n, (v n).property, fun h ↦ ?_, fun h ↦ ?_, ?_, ?_,
      fun p hp ↦ ?_⟩
    · simpa [h] using huv n hn
    · simpa [h] using huv n hn
    · simp [hy hn (u n).property, huu n hn, huv n hn]
    · simp [hy hn (v n).property, hvv n hn, huv n hn]
    · rw [hy hn hp]
      exact sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [sum_lie]
    exact Finset.sum_eq_zero fun k hk ↦
      t.skewAdjointOfPrimitivePair_lie_eq_zero hBε (hu k) (hv k) hp fun h ↦ hn (h ▸ hk)

/-- **Hyperbolic shifts over a separably closed field.** Let `(h, e, f)` be a zero-inclusive triple
in the orthogonal or symplectic Lie algebra of a nondegenerate form `B` over a separably closed
field of characteristic zero. If for every `n ∈ J` the primitive vectors of weight `n` form a space
of dimension at least two, that is, if `e` has at least two Jordan blocks of size `n + 1`, then the
Lie algebra contains a hyperbolic shift of the triple for `J`. -/
theorem IsSl2TripleOrZero.exists_isHyperbolicShift_of_two_le_finrank [IsSepClosed K]
    (t : IsSl2TripleOrZero h e f) (hB : B.IsSymm ∨ B.IsAlt) (hnd : B.Nondegenerate) {J : Finset ℕ}
    (hJ : ∀ n ∈ J, 2 ≤ finrank K ↥(LinearMap.ker (toEnd K (skewAdjointLieSubalgebra B) M e) ⊓
      (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K))) :
    ∃ y : skewAdjointLieSubalgebra B, IsHyperbolicShift K M h e f y J := by
  have hinv := B.lieInvariant_skewAdjointLieSubalgebra
  refine t.exists_isHyperbolicShift hB fun n hn ↦ ?_
  have hγ := t.nondegenerate_primitiveForm hinv hnd n
  rcases isSymm_or_isAlt_primitiveForm hinv hB n with hs | ha
  · exact hγ.exists_isotropic_pair_of_isSepClosed hs (hJ n hn)
  · -- For an alternating form every vector is isotropic, so a pair with `γ_n(u, v) = 1` suffices.
    have := Module.nontrivial_of_finrank_pos (R := K) (two_pos.trans_le (hJ n hn))
    obtain ⟨u, v, huv⟩ := LinearMap.BilinForm.exists_apply_eq_one_of_ne_zero hγ.ne_zero
    exact ⟨u, v, ha u, ha v, huv⟩

end Field

end TauCeti
