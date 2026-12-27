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
import TauCeti.Algebra.Lie.SkewAdjoint.OfPair
import TauCeti.Algebra.Lie.Sl2.TripleOrZero.EigenspaceMap
import TauCeti.LinearAlgebra.BilinearForm.Basic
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
hyperbolic pair: `γ_n(u, u) = 0`, `γ_n(v, v) = 0` and `γ_n(u, v) = 1`. Conversely such a pair for
each `n ∈ J` gives a hyperbolic shift. If `B(y, x) = ε B(x, y)` with `ε = ±1`, the endomorphism
`S(a, b) : x ↦ B(x, b) a - ε B(x, a) b` is skew-adjoint
(`LinearMap.BilinForm.skewAdjointOfPair`), and

`y_n = ∑_{k ≤ n} (-1)ᵏ S(fᵏ u, fⁿ⁻ᵏ v)`

commutes with `h` because each term has weight zero, and with `f` because the bracket telescopes to
terms containing `fⁿ⁺¹ u` or `fⁿ⁺¹ v`, which vanish; it then commutes with `e` as well. On a
primitive vector `p` only the terms `B(p, fⁿ v) u` and `B(p, fⁿ u) v` survive, and only if `p` has
weight `n` (`TauCeti.IsSl2TripleOrZero.apply_toEnd_f_pow_apply_eq_zero`). The shift is
`∑_{n ∈ J} y_n`.

Over a separably closed field and for nondegenerate `B`, a hyperbolic pair exists in `U_n` as soon
as `dim U_n ≥ 2`. The Jordan type of `e` has `dim U_n` blocks of size `n + 1`. In the lists of
extraneous points of Ciubotaru and Harris for the symplectic and spin groups, the sizes `n + 1` with
`n ∈ J` occur at least three times, and are even for alternating `B` and odd for symmetric `B`;
neither restriction is needed here.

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

open LieModule Module

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The operator attached to a pair of primitive vectors -/

section CommRing

variable {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M] {B : LinearMap.BilinForm K M}
  {ε : K} (hB : ∀ x y, B y x = ε * B x y) {h e f : skewAdjointLieSubalgebra B}

/-- The operator `∑ₖ (-1)ᵏ S(fᵏ u, fⁿ⁻ᵏ v)`. For `u` and `v` primitive of weight `n` it commutes
with the triple. -/
private def shift (f : skewAdjointLieSubalgebra B) (n : ℕ) (u v : M) :
    skewAdjointLieSubalgebra B :=
  ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k •
    LinearMap.BilinForm.skewAdjointOfPair hB ((toEnd K (skewAdjointLieSubalgebra B) M f ^ k) u)
      ((toEnd K (skewAdjointLieSubalgebra B) M f ^ (n - k)) v)

variable {n : ℕ} {u v : M}

private theorem lie_h_shift (t : IsSl2TripleOrZero h e f)
    (hu : u ∈ (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K))
    (hv : v ∈ (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K)) :
    ⁅h, shift hB f n u v⁆ = 0 := by
  rw [shift, lie_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  -- The two entries of the `k`-th term have the opposite weights `n - 2k` and `n - 2(n - k)`.
  have hu := t.toEnd_f_pow_apply_mem_eigenspace hu k
  have hv := t.toEnd_f_pow_apply_mem_eigenspace hv (n - k)
  rw [End.mem_eigenspace_iff, toEnd_apply_apply] at hu hv
  have hc : (n : K) - 2 * k + (n - 2 * (n - k : ℕ)) = 0 := by
    rw [Nat.cast_sub (by grind)]
    ring
  simp only [lie_smul, LinearMap.BilinForm.lie_skewAdjointOfPair, hu, hv, map_smul,
    LinearMap.smul_apply, ← add_smul, hc, zero_smul, smul_zero]

private theorem lie_f_shift (hu : (toEnd K (skewAdjointLieSubalgebra B) M f ^ (n + 1)) u = 0)
    (hv : (toEnd K (skewAdjointLieSubalgebra B) M f ^ (n + 1)) v = 0) :
    ⁅f, shift hB f n u v⁆ = 0 := by
  -- The bracket telescopes along `G k = (-1)ᵏ S(fᵏ u, fⁿ⁺¹⁻ᵏ v)`, and `G 0 = G (n + 1) = 0`.
  let G (k : ℕ) : skewAdjointLieSubalgebra B := (-1 : K) ^ k •
    LinearMap.BilinForm.skewAdjointOfPair hB ((toEnd K (skewAdjointLieSubalgebra B) M f ^ k) u)
      ((toEnd K (skewAdjointLieSubalgebra B) M f ^ (n + 1 - k)) v)
  rw [shift, lie_sum, Finset.sum_congr rfl (g := fun k ↦ G k - G (k + 1)) fun k hk ↦ ?_,
    Finset.sum_range_sub']
  · simp [G, hu, hv]
  · have hk : n + 1 - k = n - k + 1 := by grind
    simp only [G, lie_smul, LinearMap.BilinForm.lie_skewAdjointOfPair, hk, Nat.add_sub_add_right,
      pow_succ', mul_apply_eq_comp, toEnd_apply_apply]
    module

end CommRing

section Field

variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] {B : LinearMap.BilinForm K M} {h e f : skewAdjointLieSubalgebra B}

/-- The action of the shift operator on the primitive vectors `p`: it vanishes unless `p` has the
weight `n`, and maps `p` to `γ_n(p, v) u - (-1)ⁿ ε γ_n(p, u) v` if it does. -/
private theorem shift_lie {ε : K} (hB : ∀ x y, B y x = ε * B x y) {n : ℕ}
    {u v : M} (t : IsSl2TripleOrZero h e f)
    (hu : u ∈ (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K))
    (hv : v ∈ (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K)) {m : ℕ} {p : M}
    (hp : p ∈ LinearMap.ker (toEnd K (skewAdjointLieSubalgebra B) M e) ⊓
      (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (m : K)) :
    ⁅shift hB f n u v, p⁆ =
      B p ((toEnd K (skewAdjointLieSubalgebra B) M f ^ n) v) • u -
        ((-1) ^ n * (ε * B p ((toEnd K (skewAdjointLieSubalgebra B) M f ^ n) u))) • v := by
  have hinv := B.lieInvariant_skewAdjointLieSubalgebra
  -- Only the extreme terms of the two halves of the sum survive.
  simp only [shift, sum_lie, smul_lie, LinearMap.BilinForm.skewAdjointOfPair_lie, smul_sub,
    Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single_of_mem 0 (by simp) fun k hk hk0 ↦ by
      rw [t.apply_toEnd_f_pow_apply_eq_zero hinv hp hv (by omega) (by grind), zero_smul,
        smul_zero]]
    simp
  · rw [Finset.sum_eq_single_of_mem n (by simp) fun k hk hkn ↦ by
      rw [t.apply_toEnd_f_pow_apply_eq_zero hinv hp hu (by grind) (by tauto), mul_zero, zero_smul,
        smul_zero]]
    simp [smul_smul]

/-- The shift operator kills the primitive vectors of the weights `m ≠ n`. -/
private theorem shift_lie_eq_zero {ε : K} (hB : ∀ x y, B y x = ε * B x y) {n : ℕ}
    {u v : M} (t : IsSl2TripleOrZero h e f)
    (hu : u ∈ (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K))
    (hv : v ∈ (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K)) {m : ℕ} {p : M}
    (hp : p ∈ LinearMap.ker (toEnd K (skewAdjointLieSubalgebra B) M e) ⊓
      (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (m : K)) (hmn : m ≠ n) :
    ⁅shift hB f n u v, p⁆ = 0 := by
  have hinv := B.lieInvariant_skewAdjointLieSubalgebra
  rw [shift_lie hB t hu hv hp, t.apply_toEnd_f_pow_apply_eq_zero hinv hp hv le_rfl (by tauto),
    t.apply_toEnd_f_pow_apply_eq_zero hinv hp hu le_rfl (by tauto)]
  simp

/-- For a hyperbolic pair `u, v` of primitive vectors of weight `n`, the shift operator fixes
`u`. -/
private theorem shift_lie_left {ε : K} (hB : ∀ x y, B y x = ε * B x y) {n : ℕ} {u v : M}
    (t : IsSl2TripleOrZero h e f)
    (hu : u ∈ LinearMap.ker (toEnd K (skewAdjointLieSubalgebra B) M e) ⊓
      (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K))
    (hv : v ∈ (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K))
    (huu : B u ((toEnd K (skewAdjointLieSubalgebra B) M f ^ n) u) = 0)
    (huv : B u ((toEnd K (skewAdjointLieSubalgebra B) M f ^ n) v) = 1) :
    ⁅shift hB f n u v, u⁆ = u := by
  rw [shift_lie hB t (Submodule.mem_inf.mp hu).2 hv hu, huv, huu]
  simp

/-- For a hyperbolic pair `u, v` of primitive vectors of weight `n`, the shift operator negates
`v`. -/
private theorem shift_lie_right {ε : K} (hB : ∀ x y, B y x = ε * B x y) {n : ℕ} {u v : M}
    (t : IsSl2TripleOrZero h e f)
    (hu : u ∈ (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K))
    (hv : v ∈ LinearMap.ker (toEnd K (skewAdjointLieSubalgebra B) M e) ⊓
      (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K))
    (hvv : B v ((toEnd K (skewAdjointLieSubalgebra B) M f ^ n) v) = 0)
    (huv : B u ((toEnd K (skewAdjointLieSubalgebra B) M f ^ n) v) = 1) :
    ⁅shift hB f n u v, v⁆ = -v := by
  -- By `hB` and invariance, the coefficient of `v` is `γ_n(u, v) = 1`.
  have hc : (-1) ^ n * (ε * B v ((toEnd K (skewAdjointLieSubalgebra B) M f ^ n) u)) = 1 := by
    refine Eq.trans ?_ huv
    rw [hB _ u, LinearMap.BilinForm.apply_toEnd_pow_apply_of_lieInvariant
      B.lieInvariant_skewAdjointLieSubalgebra, mul_left_comm]
  rw [shift_lie hB t hu (Submodule.mem_inf.mp hv).2 hv, hvv, hc, zero_smul, zero_sub, one_smul]

/-- The shift operator maps the primitive vectors of weight `n` into the span of `u` and `v`. -/
private theorem shift_lie_mem_span {ε : K} (hB : ∀ x y, B y x = ε * B x y) {n : ℕ} {u v : M}
    (t : IsSl2TripleOrZero h e f)
    (hu : u ∈ (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K))
    (hv : v ∈ (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K)) {p : M}
    (hp : p ∈ LinearMap.ker (toEnd K (skewAdjointLieSubalgebra B) M e) ⊓
      (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K)) :
    ⁅shift hB f n u v, p⁆ ∈ Submodule.span K {u, v} := by
  rw [shift_lie hB t hu hv hp]
  exact sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- **Hyperbolic shifts from hyperbolic pairs.** Let `(h, e, f)` be a zero-inclusive triple of
skew-adjoint endomorphisms for a symmetric or alternating form `B`. If for every `n ∈ J` the form
`γ_n(u, v) = B(u, fⁿ v)` on the primitive vectors of weight `n` has a hyperbolic pair, then there is
a skew-adjoint endomorphism that is a hyperbolic shift of the triple for `J`. -/
theorem IsSl2TripleOrZero.exists_isHyperbolicShift (t : IsSl2TripleOrZero h e f)
    (hB : B.IsSymm ∨ B.IsAlt) {J : Finset ℕ}
    (hJ : ∀ n ∈ J, ∃ u v, B.primitiveForm h e f n u u = 0 ∧ B.primitiveForm h e f n v v = 0 ∧
      B.primitiveForm h e f n u v = 1) :
    ∃ y : skewAdjointLieSubalgebra B, IsHyperbolicShift K M h e f y J := by
  obtain ⟨ε, hBε⟩ : ∃ ε : K, ∀ x y, B y x = ε * B x y := by
    rcases hB with hB | hB
    · exact ⟨1, fun x y ↦ by rw [one_mul, hB.eq]⟩
    · exact ⟨-1, fun x y ↦ by rw [neg_one_mul, hB.neg_eq]⟩
  choose! u v huu hvv huv using hJ
  simp only [LinearMap.BilinForm.primitiveForm_apply] at huu hvv huv
  have hu (n : ℕ) := (Submodule.mem_inf.mp (u n).property).2
  have hv (n : ℕ) := (Submodule.mem_inf.mp (v n).property).2
  let y : skewAdjointLieSubalgebra B := ∑ n ∈ J, shift hBε f n (u n : M) (v n : M)
  have hhy : ⁅h, y⁆ = 0 := by
    rw [lie_sum]
    exact Finset.sum_eq_zero fun n _ ↦ lie_h_shift hBε t (hu n) (hv n)
  have hfy : ⁅f, y⁆ = 0 := by
    rw [lie_sum]
    exact Finset.sum_eq_zero fun n _ ↦
      lie_f_shift hBε (t.toEnd_f_pow_succ_apply_eq_zero (u n).property)
        (t.toEnd_f_pow_succ_apply_eq_zero (v n).property)
  have hey : ⁅e, y⁆ = 0 := by
    -- In the adjoint module, `-h` and `f` kill `y`. For the triple `(-h, f, e)` it is thus a
    -- primitive vector of weight zero, so `e` kills it as well.
    simpa using t.symm.ker_toEnd_h_inf_ker_toEnd_e_le_ker_toEnd_f (K := K)
      (M := skewAdjointLieSubalgebra B)
      (Submodule.mem_inf.mpr ⟨by simp [hhy], by simp [hfy]⟩ : y ∈ _ ⊓ _)
  -- On the primitive vectors of weight `n`, only the term of `y` at `n` acts.
  have hy {n : ℕ} (hn : n ∈ J) {p : M}
      (hp : p ∈ LinearMap.ker (toEnd K (skewAdjointLieSubalgebra B) M e) ⊓
        (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K)) :
      ⁅y, p⁆ = ⁅shift hBε f n (u n : M) (v n : M), p⁆ := by
    rw [sum_lie]
    exact Finset.sum_eq_single_of_mem n hn fun k _ hkn ↦
      shift_lie_eq_zero hBε t (hu k) (hv k) hp hkn.symm
  refine ⟨y, .of_forall_lie_mem_span t hey hfy (fun n hn ↦ ?_) fun n hn p hp ↦ ?_⟩
  · refine ⟨u n, (u n).property, v n, (v n).property, fun h ↦ ?_, fun h ↦ ?_, ?_, ?_,
      fun p hp ↦ ?_⟩
    · simpa [h] using huv n hn
    · simpa [h] using huv n hn
    · rw [hy hn (u n).property,
        shift_lie_left hBε t (u n).property (hv n) (huu n hn) (huv n hn)]
    · rw [hy hn (v n).property,
        shift_lie_right hBε t (hu n) (v n).property (hvv n hn) (huv n hn)]
    · rw [hy hn hp]
      exact shift_lie_mem_span hBε t (hu n) (hv n) hp
  · rw [sum_lie]
    exact Finset.sum_eq_zero fun k hk ↦
      shift_lie_eq_zero hBε t (hu k) (hv k) hp fun h ↦ hn (h ▸ hk)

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
  have hsymm (hs : (B.primitiveForm h e f n).IsSymm) :=
    hγ.exists_isotropic_pair_of_isSepClosed hs (hJ n hn)
  -- For an alternating form every vector is isotropic, so a pair with `γ_n(u, v) = 1` suffices.
  have halt (ha : (B.primitiveForm h e f n).IsAlt) : ∃ u v, B.primitiveForm h e f n u u = 0 ∧
      B.primitiveForm h e f n v v = 0 ∧ B.primitiveForm h e f n u v = 1 := by
    have := Module.nontrivial_of_finrank_pos (R := K) (two_pos.trans_le (hJ n hn))
    obtain ⟨u, v, huv⟩ := LinearMap.BilinForm.exists_apply_eq_one_of_ne_zero hγ.ne_zero
    exact ⟨u, v, ha u, ha v, huv⟩
  rcases hB with hB | hB <;> rcases n.even_or_odd with hn | hn
  · exact hsymm (LinearMap.BilinForm.isSymm_primitiveForm_of_isSymm hinv hB hn)
  · exact halt (LinearMap.BilinForm.isAlt_primitiveForm_of_isSymm hinv hB hn)
  · exact halt (LinearMap.BilinForm.isAlt_primitiveForm_of_isAlt hinv hB hn)
  · exact hsymm (LinearMap.BilinForm.isSymm_primitiveForm_of_isAlt hinv hB hn)

end Field

end TauCeti
