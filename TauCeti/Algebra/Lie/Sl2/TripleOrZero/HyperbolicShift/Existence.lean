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
import TauCeti.Algebra.Lie.Sl2.TripleOrZero.EigenspaceMap
import TauCeti.Algebra.Lie.Symplectic.Transvection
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
`a ∧ b : x ↦ B(x, b) a - ε B(x, a) b` is skew-adjoint, and

`y_n = ∑_{k ≤ n} (-1)ᵏ fᵏ u ∧ fⁿ⁻ᵏ v`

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

/-! ### Skew-adjoint operators of rank two -/

section CommRing

variable {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M] {B : LinearMap.BilinForm K M}
  {ε : K}

/-- For a form with `B(y, x) = ε B(x, y)`, where `ε² = 1`, the skew-adjoint endomorphism
`a ∧ b : x ↦ B(x, b) a - ε B(x, a) b`, as a bilinear function of `a` and `b`. -/
private def wedge (hε : ε * ε = 1) (hB : ∀ x y, B y x = ε * B x y) :
    M →ₗ[K] M →ₗ[K] skewAdjointLieSubalgebra B :=
  LinearMap.mk₂ K
    (fun a b ↦ ⟨(B.flip b).smulRight a - ε • (B.flip a).smulRight b, by
      rw [← LieSubalgebra.mem_toSubmodule, skewAdjointLieSubalgebra_toSubmodule,
        LinearMap.mem_skewAdjointSubmodule]
      intro x y
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
        LinearMap.BilinForm.flip_apply, map_sub, map_smul, smul_eq_mul, Pi.neg_apply, map_neg,
        hB y a, hB y b]
      linear_combination -(B x a * B y b) * hε⟩)
    (fun a a' b ↦ by ext x; simp; module)
    (fun c a b ↦ by ext x; simp; module)
    (fun a b b' ↦ by ext x; simp; module)
    (fun c a b ↦ by ext x; simp; module)

variable (hε : ε * ε = 1) (hB : ∀ x y, B y x = ε * B x y)

private theorem coe_wedge (a b : M) : (wedge hε hB a b : End K M) =
    (B.flip b).smulRight a - ε • (B.flip a).smulRight b := (rfl)

private theorem wedge_lie (a b x : M) :
    ⁅wedge hε hB a b, x⁆ = B x b • a - (ε * B x a) • b := by
  rw [LieSubalgebra.coe_bracket_of_module, coe_wedge]
  simp [smul_smul]

/-- `a ∧ b` is equivariant for the skew-adjoint endomorphisms. -/
private theorem lie_wedge (X : skewAdjointLieSubalgebra B) (a b : M) :
    ⁅X, wedge hε hB a b⁆ = wedge hε hB ⁅X, a⁆ b + wedge hε hB a ⁅X, b⁆ := by
  have hX : (X : End K M) ∈ B.skewAdjointSubmodule := by
    rw [← skewAdjointLieSubalgebra_toSubmodule]
    exact X.property
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, AddMemClass.coe_add, coe_wedge, coe_wedge, coe_wedge, lie_sub,
    lie_smul, B.lie_smulRight_flip_of_mem_skewAdjointSubmodule _ hX,
    B.lie_smulRight_flip_of_mem_skewAdjointSubmodule _ hX, LieSubalgebra.coe_bracket_of_module,
    LieSubalgebra.coe_bracket_of_module, Module.End.lie_apply, Module.End.lie_apply]
  module

/-! ### The operator attached to a pair of primitive vectors -/

/-- The form `B` is invariant under its skew-adjoint endomorphisms. -/
private theorem lieInvariant_skewAdjointLieSubalgebra :
    B.lieInvariant (skewAdjointLieSubalgebra B) := fun X a b ↦
  skewAdjointLieSubalgebra.apply_left X a b

variable {h e f : skewAdjointLieSubalgebra B}

/-- The operator `∑ₖ (-1)ᵏ fᵏ u ∧ fⁿ⁻ᵏ v`. For `u` and `v` primitive of weight `n` it commutes with
the triple. -/
private def shift (f : skewAdjointLieSubalgebra B) (n : ℕ) (u v : M) :
    skewAdjointLieSubalgebra B :=
  ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k •
    wedge hε hB ((toEnd K (skewAdjointLieSubalgebra B) M f ^ k) u)
      ((toEnd K (skewAdjointLieSubalgebra B) M f ^ (n - k)) v)

variable {n : ℕ} {u v : M}

private theorem lie_h_shift (t : IsSl2TripleOrZero h e f)
    (hu : u ∈ (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K))
    (hv : v ∈ (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K)) :
    ⁅h, shift hε hB f n u v⁆ = 0 := by
  rw [shift, lie_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  -- The two entries of the `k`-th term have the opposite weights `n - 2k` and `n - 2(n - k)`.
  have hu := t.toEnd_f_pow_apply_mem_eigenspace hu k
  have hv := t.toEnd_f_pow_apply_mem_eigenspace hv (n - k)
  rw [End.mem_eigenspace_iff, toEnd_apply_apply] at hu hv
  rw [lie_smul, lie_wedge, hu, hv, map_smul, map_smul, LinearMap.smul_apply, ← add_smul,
    Nat.cast_sub (by grind)]
  ring_nf
  simp

private theorem lie_f_shift (hu : (toEnd K (skewAdjointLieSubalgebra B) M f ^ (n + 1)) u = 0)
    (hv : (toEnd K (skewAdjointLieSubalgebra B) M f ^ (n + 1)) v = 0) :
    ⁅f, shift hε hB f n u v⁆ = 0 := by
  -- The bracket telescopes along `G k = (-1)ᵏ fᵏ u ∧ fⁿ⁺¹⁻ᵏ v`, and `G 0 = G (n + 1) = 0`.
  let G (k : ℕ) : skewAdjointLieSubalgebra B := (-1 : K) ^ k •
    wedge hε hB ((toEnd K (skewAdjointLieSubalgebra B) M f ^ k) u)
      ((toEnd K (skewAdjointLieSubalgebra B) M f ^ (n + 1 - k)) v)
  rw [shift, lie_sum, Finset.sum_congr rfl (g := fun k ↦ G k - G (k + 1)) fun k hk ↦ ?_,
    Finset.sum_range_sub']
  · simp [G, hu, hv]
  · have hk : n + 1 - k = n - k + 1 := by grind
    simp only [G, lie_smul, lie_wedge, hk, Nat.add_sub_add_right, pow_succ', mul_apply_eq_comp,
      toEnd_apply_apply]
    module

end CommRing

section Field

variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] {B : LinearMap.BilinForm K M} {h e f : skewAdjointLieSubalgebra B}

/-- The action of the shift operator on the primitive vectors `p`: it vanishes unless `p` has the
weight `n`, and maps `p` to `γ_n(p, v) u - (-1)ⁿ ε γ_n(p, u) v` if it does. -/
private theorem shift_lie {ε : K} (hε : ε * ε = 1) (hB : ∀ x y, B y x = ε * B x y) {n : ℕ}
    {u v : M} (t : IsSl2TripleOrZero h e f)
    (hu : u ∈ (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K))
    (hv : v ∈ (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K)) {m : ℕ} {p : M}
    (hp : p ∈ LinearMap.ker (toEnd K (skewAdjointLieSubalgebra B) M e) ⊓
      (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (m : K)) :
    ⁅shift hε hB f n u v, p⁆ =
      B p ((toEnd K (skewAdjointLieSubalgebra B) M f ^ n) v) • u -
        ((-1) ^ n * (ε * B p ((toEnd K (skewAdjointLieSubalgebra B) M f ^ n) u))) • v := by
  have hinv := lieInvariant_skewAdjointLieSubalgebra (B := B)
  -- Only the extreme terms of the two halves of the sum survive.
  simp only [shift, sum_lie, smul_lie, wedge_lie, smul_sub, Finset.sum_sub_distrib]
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
private theorem shift_lie_eq_zero {ε : K} (hε : ε * ε = 1) (hB : ∀ x y, B y x = ε * B x y) {n : ℕ}
    {u v : M} (t : IsSl2TripleOrZero h e f)
    (hu : u ∈ (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K))
    (hv : v ∈ (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K)) {m : ℕ} {p : M}
    (hp : p ∈ LinearMap.ker (toEnd K (skewAdjointLieSubalgebra B) M e) ⊓
      (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (m : K)) (hmn : m ≠ n) :
    ⁅shift hε hB f n u v, p⁆ = 0 := by
  have hinv := lieInvariant_skewAdjointLieSubalgebra (B := B)
  rw [shift_lie hε hB t hu hv hp, t.apply_toEnd_f_pow_apply_eq_zero hinv hp hv le_rfl (by tauto),
    t.apply_toEnd_f_pow_apply_eq_zero hinv hp hu le_rfl (by tauto)]
  simp

/-- **Hyperbolic shifts from hyperbolic pairs.** Let `(h, e, f)` be a zero-inclusive triple of
skew-adjoint endomorphisms for a symmetric or alternating form `B`. If for every `n ∈ J` the form
`γ_n(u, v) = B(u, fⁿ v)` on the primitive vectors of weight `n` has a hyperbolic pair, then there is
a skew-adjoint endomorphism that is a hyperbolic shift of the triple for `J`. -/
theorem IsSl2TripleOrZero.exists_isHyperbolicShift (t : IsSl2TripleOrZero h e f)
    (hB : B.IsSymm ∨ B.IsAlt) {J : Finset ℕ}
    (hJ : ∀ n ∈ J, ∃ u v, B.primitiveForm h e f n u u = 0 ∧ B.primitiveForm h e f n v v = 0 ∧
      B.primitiveForm h e f n u v = 1) :
    ∃ y : skewAdjointLieSubalgebra B, IsHyperbolicShift K M h e f y J := by
  obtain ⟨ε, hε, hBε⟩ : ∃ ε : K, ε * ε = 1 ∧ ∀ x y, B y x = ε * B x y := by
    rcases hB with hB | hB
    · exact ⟨1, one_mul 1, fun x y ↦ by rw [one_mul, hB.eq]⟩
    · exact ⟨-1, by ring, fun x y ↦ by rw [neg_one_mul, hB.neg_eq]⟩
  choose! u v huu hvv huv using hJ
  simp only [LinearMap.BilinForm.primitiveForm_apply] at huu hvv huv
  have hu (n : ℕ) := (Submodule.mem_inf.mp (u n).property).2
  have hv (n : ℕ) := (Submodule.mem_inf.mp (v n).property).2
  let y : skewAdjointLieSubalgebra B := ∑ n ∈ J, shift hε hBε f n (u n : M) (v n : M)
  have hhy : ⁅h, y⁆ = 0 := by
    rw [lie_sum]
    exact Finset.sum_eq_zero fun n _ ↦ lie_h_shift hε hBε t (hu n) (hv n)
  have hfy : ⁅f, y⁆ = 0 := by
    rw [lie_sum]
    exact Finset.sum_eq_zero fun n _ ↦
      lie_f_shift hε hBε (t.toEnd_f_pow_succ_apply_eq_zero (u n).property)
        (t.toEnd_f_pow_succ_apply_eq_zero (v n).property)
  have hey : ⁅e, y⁆ = 0 := by
    simpa using t.symm.ker_toEnd_h_inf_ker_toEnd_e_le_ker_toEnd_f (K := K)
      (M := skewAdjointLieSubalgebra B) (x := y) (by simp [hhy, hfy])
  -- On the primitive vectors of weight `n`, only the term of `y` at `n` acts.
  have hy {n : ℕ} (hn : n ∈ J) {p : M}
      (hp : p ∈ LinearMap.ker (toEnd K (skewAdjointLieSubalgebra B) M e) ⊓
        (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K)) :
      ⁅y, p⁆ = ⁅shift hε hBε f n (u n : M) (v n : M), p⁆ := by
    rw [sum_lie]
    exact Finset.sum_eq_single_of_mem n hn fun k _ hkn ↦
      shift_lie_eq_zero hε hBε t (hu k) (hv k) hp hkn.symm
  refine ⟨y, .of_forall_lie_mem_span t hey hfy (fun n hn ↦ ?_) fun n hn p hp ↦ ?_⟩
  · refine ⟨u n, (u n).property, v n, (v n).property, fun h ↦ ?_, fun h ↦ ?_, ?_, ?_,
      fun p hp ↦ ?_⟩
    · simpa [h] using huv n hn
    · simpa [h] using huv n hn
    · rw [hy hn (u n).property, shift_lie hε hBε t (hu n) (hv n) (u n).property, huv n hn, huu n hn]
      simp
    · rw [hy hn (v n).property, shift_lie hε hBε t (hu n) (hv n) (v n).property, hvv n hn, hBε,
        LinearMap.BilinForm.apply_toEnd_pow_apply_of_lieInvariant
          lieInvariant_skewAdjointLieSubalgebra, huv n hn, mul_one, ← mul_assoc ε, hε, one_mul,
        ← mul_pow, neg_one_mul, neg_neg, one_pow]
      simp
    · rw [hy hn hp, shift_lie hε hBε t (hu n) (hv n) hp]
      exact sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [sum_lie]
    exact Finset.sum_eq_zero fun k hk ↦
      shift_lie_eq_zero hε hBε t (hu k) (hv k) hp fun h ↦ hn (h ▸ hk)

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
  have hinv := lieInvariant_skewAdjointLieSubalgebra (B := B)
  refine t.exists_isHyperbolicShift hB fun n hn ↦
    (t.nondegenerate_primitiveForm hinv hnd n).exists_isotropic_pair_of_isSepClosed ?_ (hJ n hn)
  rcases hB with hB | hB <;> rcases n.even_or_odd with hn | hn
  · exact .inl (LinearMap.BilinForm.isSymm_primitiveForm_of_isSymm hinv hB hn)
  · exact .inr (LinearMap.BilinForm.isAlt_primitiveForm_of_isSymm hinv hB hn)
  · exact .inr (LinearMap.BilinForm.isAlt_primitiveForm_of_isAlt hinv hB hn)
  · exact .inl (LinearMap.BilinForm.isSymm_primitiveForm_of_isAlt hinv hB hn)

end Field

end TauCeti
