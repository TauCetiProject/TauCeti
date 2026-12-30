/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.SkewAdjoint.OfPair
public import TauCeti.Algebra.Lie.Sl2.TripleOrZero.InvariantForm
import TauCeti.Algebra.Lie.SkewAdjoint
import TauCeti.Algebra.Lie.Sl2.TripleOrZero.EigenspaceMap
import TauCeti.Algebra.Lie.ToEndPow
import TauCeti.Algebra.Ring.Parity

/-!
# Skew-adjoint operators of pairs of primitive vectors

Let `B` be a symmetric or alternating bilinear form on a finite-dimensional vector space `M` over a
field `K` of characteristic zero, and let `(h, e, f)` be a zero-inclusive `sl₂` triple in the Lie
algebra `skewAdjointLieSubalgebra B` of skew-adjoint endomorphisms. Let `U_n` be the space of
primitive vectors of weight `n`, with the form `γ_n(u, v) = B(u, fⁿ v)`
(`LinearMap.BilinForm.primitiveForm`). This file attaches to `u, v ∈ U_n` the skew-adjoint
endomorphism

`T_n(u, v) = ∑_{k ≤ n} (-1)ᵏ S(fᵏ u, fⁿ⁻ᵏ v)`,

where `S(a, b)` is the skew-adjoint operator of a pair of vectors
(`LinearMap.BilinForm.skewAdjointOfPair`). It commutes with the triple: with `h` because each term
has weight zero, and with `f` because the bracket telescopes to terms containing `fⁿ⁺¹ u` or
`fⁿ⁺¹ v`, which vanish. It kills `U_m` for `m ≠ n`, and acts on `U_n` by

`p ↦ γ_n(p, v) u - γ_n(u, p) v`,

which is the operator of the pair `u, v` for the form `γ_n`. An element `x` that commutes with `f`
acts on these operators as a derivation, `⁅x, T_n(u, v)⁆ = T_n(x u, v) + T_n(u, x v)`. So if `u` and
`v` are eigenvectors of `x` for `a` and `b`, then `⁅x, T_n(u, v)⁆ = (a + b) T_n(u, v)`. That the
operators `T_n(u, v)` span the centralizer of the triple is not proved here.

The definition, the exchange of `u` and `v`, the derivation property and the commutation with `h`
hold over every commutative ring, and so does the commutation with `f` if `fⁿ⁺¹` kills `u` and `v`.
Characteristic zero and finite dimension are used for this property of primitive vectors, for the
commutation with `e` and for the action on the spaces `U_m`.

## Main definitions

* `LinearMap.BilinForm.skewAdjointOfPrimitivePair`: the operator `T_n(u, v)`, as a bilinear map.

## Main results

* `LinearMap.BilinForm.skewAdjointOfPrimitivePair_swap`: `T_n(v, u) = -(-1)ⁿ ε T_n(u, v)`, for a
  form with `B y x = ε * B x y`.
* `LinearMap.BilinForm.lie_skewAdjointOfPrimitivePair`: elements commuting with `f` act as
  derivations.
* `LinearMap.BilinForm.lie_f_skewAdjointOfPrimitivePair_of_pow_succ_eq_zero`: `T_n(u, v)` commutes
  with `f` if `fⁿ⁺¹` kills `u` and `v`.
* `TauCeti.IsSl2TripleOrZero.lie_h_skewAdjointOfPrimitivePair`,
  `TauCeti.IsSl2TripleOrZero.lie_e_skewAdjointOfPrimitivePair` and
  `TauCeti.IsSl2TripleOrZero.lie_f_skewAdjointOfPrimitivePair`: `T_n(u, v)` commutes with the
  triple.
* `TauCeti.IsSl2TripleOrZero.skewAdjointOfPrimitivePair_lie`: the action on `U_n`.
* `TauCeti.IsSl2TripleOrZero.skewAdjointOfPrimitivePair_lie_eq_zero`: the action on `U_m` for
  `m ≠ n`.

## References

* D. H. Collingwood and W. M. McGovern, *Nilpotent Orbits in Semisimple Lie Algebras*, Van
  Nostrand Reinhold, 1993, Chapter 5, §5.1, and Chapter 6, §6.1, for the centralizer of a triple.
-/

public section

open LieModule Module

namespace LinearMap.BilinForm

variable {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M] {B : LinearMap.BilinForm K M}
  {ε : K} (hB : ∀ x y, B y x = ε * B x y) (f : skewAdjointLieSubalgebra B) (n : ℕ)

/-- **The skew-adjoint operator `T_n(u, v) = ∑ₖ (-1)ᵏ S(fᵏ u, fⁿ⁻ᵏ v)` of a pair of primitive
vectors.** It is defined for all `u` and `v`. If `M` is a finite-dimensional vector space over a
field of characteristic zero, and `u` and `v` are primitive of weight `n` for a zero-inclusive
triple `(h, e, f)`, then it commutes with the triple
(`TauCeti.IsSl2TripleOrZero.lie_h_skewAdjointOfPrimitivePair`,
`TauCeti.IsSl2TripleOrZero.lie_e_skewAdjointOfPrimitivePair` and
`TauCeti.IsSl2TripleOrZero.lie_f_skewAdjointOfPrimitivePair`). -/
def skewAdjointOfPrimitivePair : M →ₗ[K] M →ₗ[K] skewAdjointLieSubalgebra B :=
  ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k • (skewAdjointOfPair hB).compl₁₂
    (toEnd K (skewAdjointLieSubalgebra B) M f ^ k)
    (toEnd K (skewAdjointLieSubalgebra B) M f ^ (n - k))

theorem skewAdjointOfPrimitivePair_apply (u v : M) : skewAdjointOfPrimitivePair hB f n u v =
    ∑ k ∈ Finset.range (n + 1), (-1 : K) ^ k •
      skewAdjointOfPair hB ((toEnd K (skewAdjointLieSubalgebra B) M f ^ k) u)
        ((toEnd K (skewAdjointLieSubalgebra B) M f ^ (n - k)) v) := by
  simp [skewAdjointOfPrimitivePair, LinearMap.sum_apply]

/-- Exchanging the two vectors multiplies `T_n(u, v)` by `-(-1)ⁿ ε`. -/
theorem skewAdjointOfPrimitivePair_swap (u v : M) : skewAdjointOfPrimitivePair hB f n v u =
    -(((-1) ^ n * ε) • skewAdjointOfPrimitivePair hB f n u v) := by
  simp only [skewAdjointOfPrimitivePair_apply, Finset.smul_sum, ← Finset.sum_neg_distrib]
  -- The `k`-th term on the left is the `(n - k)`-th term on the right.
  rw [← Finset.sum_flip]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk : k ≤ n := by grind
  have hsign : (-1 : K) ^ (n - k) = (-1) ^ n * (-1) ^ k := by
    rw [← TauCeti.neg_one_pow_add_eq_sub hk, add_comm, pow_add]
  rw [Nat.sub_sub_self hk, skewAdjointOfPair_swap, hsign]
  module

variable {f} in
/-- **Elements commuting with `f` act as derivations.** If `x` commutes with `f`, then
`⁅x, T_n(u, v)⁆ = T_n(x u, v) + T_n(u, x v)`. -/
theorem lie_skewAdjointOfPrimitivePair {x : skewAdjointLieSubalgebra B} (hx : ⁅f, x⁆ = 0)
    (u v : M) : ⁅x, skewAdjointOfPrimitivePair hB f n u v⁆ =
      skewAdjointOfPrimitivePair hB f n ⁅x, u⁆ v + skewAdjointOfPrimitivePair hB f n u ⁅x, v⁆ := by
  have hxf : ⁅x, f⁆ = 0 := by rw [← lie_skew, hx, neg_zero]
  simp only [skewAdjointOfPrimitivePair_apply, lie_sum, lie_smul, lie_skewAdjointOfPair,
    TauCeti.lie_pow_toEnd_of_lie_eq_zero hxf, smul_add, Finset.sum_add_distrib]

/-- The operator `T_n(u, v)` commutes with `f` if `fⁿ⁺¹` kills `u` and `v`. -/
theorem lie_f_skewAdjointOfPrimitivePair_of_pow_succ_eq_zero {u v : M}
    (hu : (toEnd K (skewAdjointLieSubalgebra B) M f ^ (n + 1)) u = 0)
    (hv : (toEnd K (skewAdjointLieSubalgebra B) M f ^ (n + 1)) v = 0) :
    ⁅f, skewAdjointOfPrimitivePair hB f n u v⁆ = 0 := by
  -- The bracket telescopes along `G k = (-1)ᵏ S(fᵏ u, fⁿ⁺¹⁻ᵏ v)`, and `G 0 = G (n + 1) = 0`.
  let G (k : ℕ) : skewAdjointLieSubalgebra B := (-1 : K) ^ k •
    skewAdjointOfPair hB ((toEnd K (skewAdjointLieSubalgebra B) M f ^ k) u)
      ((toEnd K (skewAdjointLieSubalgebra B) M f ^ (n + 1 - k)) v)
  rw [skewAdjointOfPrimitivePair_apply, lie_sum,
    Finset.sum_congr rfl (g := fun k ↦ G k - G (k + 1)) fun k hk ↦ ?_, Finset.sum_range_sub']
  · simp [G, hu, hv]
  · have hk : n + 1 - k = n - k + 1 := by grind
    simp only [G, lie_smul, lie_skewAdjointOfPair, hk, Nat.add_sub_add_right,
      pow_succ', mul_apply_eq_comp, toEnd_apply_apply]
    module

end LinearMap.BilinForm

namespace TauCeti.IsSl2TripleOrZero

open LinearMap.BilinForm

section CommRing

variable {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M] {B : LinearMap.BilinForm K M}
  {ε : K} (hB : ∀ x y, B y x = ε * B x y) {h e f : skewAdjointLieSubalgebra B} {n : ℕ} {u v : M}

/-- For `u` and `v` of weight `n`, the operator `T_n(u, v)` commutes with `h`. -/
theorem lie_h_skewAdjointOfPrimitivePair (t : IsSl2TripleOrZero h e f)
    (hu : u ∈ (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K))
    (hv : v ∈ (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K)) :
    ⁅h, skewAdjointOfPrimitivePair hB f n u v⁆ = 0 := by
  rw [skewAdjointOfPrimitivePair_apply, lie_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  -- The two entries of the `k`-th term have the opposite weights `n - 2k` and `n - 2(n - k)`.
  have hu := t.toEnd_f_pow_apply_mem_eigenspace hu k
  have hv := t.toEnd_f_pow_apply_mem_eigenspace hv (n - k)
  rw [End.mem_eigenspace_iff, toEnd_apply_apply] at hu hv
  have hc : (n : K) - 2 * k + (n - 2 * (n - k : ℕ)) = 0 := by
    rw [Nat.cast_sub (by grind)]
    ring
  simp only [lie_smul, lie_skewAdjointOfPair, hu, hv, map_smul, LinearMap.smul_apply, ← add_smul,
    hc, zero_smul, smul_zero]

end CommRing

section Field

variable {K M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] {B : LinearMap.BilinForm K M} {h e f : skewAdjointLieSubalgebra B}
  {ε : K} (hB : ∀ x y, B y x = ε * B x y) {n : ℕ} {u v : M}

/-- For primitive `u` and `v` of weight `n`, the operator `T_n(u, v)` commutes with `f`. -/
theorem lie_f_skewAdjointOfPrimitivePair (t : IsSl2TripleOrZero h e f)
    (hu : u ∈ LinearMap.ker (toEnd K (skewAdjointLieSubalgebra B) M e) ⊓
      (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K))
    (hv : v ∈ LinearMap.ker (toEnd K (skewAdjointLieSubalgebra B) M e) ⊓
      (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K)) :
    ⁅f, skewAdjointOfPrimitivePair hB f n u v⁆ = 0 :=
  lie_f_skewAdjointOfPrimitivePair_of_pow_succ_eq_zero hB f n
    (t.toEnd_f_pow_succ_apply_eq_zero hu) (t.toEnd_f_pow_succ_apply_eq_zero hv)

/-- For primitive `u` and `v` of weight `n`, the operator `T_n(u, v)` commutes with `e`. -/
theorem lie_e_skewAdjointOfPrimitivePair (t : IsSl2TripleOrZero h e f)
    (hu : u ∈ LinearMap.ker (toEnd K (skewAdjointLieSubalgebra B) M e) ⊓
      (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K))
    (hv : v ∈ LinearMap.ker (toEnd K (skewAdjointLieSubalgebra B) M e) ⊓
      (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K)) :
    ⁅e, skewAdjointOfPrimitivePair hB f n u v⁆ = 0 := by
  -- In the adjoint module, `-h` and `f` kill `T_n(u, v)`. For the triple `(-h, f, e)` it is thus a
  -- primitive vector of weight zero, so `e` kills it as well.
  simpa using t.symm.ker_toEnd_h_inf_ker_toEnd_e_le_ker_toEnd_f (K := K)
    (M := skewAdjointLieSubalgebra B)
    (Submodule.mem_inf.mpr ⟨by simp [t.lie_h_skewAdjointOfPrimitivePair hB hu.2 hv.2],
      by simp [t.lie_f_skewAdjointOfPrimitivePair hB hu hv]⟩ :
        skewAdjointOfPrimitivePair hB f n u v ∈ _ ⊓ _)

/-- The action of `T_n(u, v)` on a primitive vector `p` of any weight `m`. -/
private theorem skewAdjointOfPrimitivePair_lie_aux (t : IsSl2TripleOrZero h e f)
    (hu : u ∈ (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K))
    (hv : v ∈ (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K)) {m : ℕ} {p : M}
    (hp : p ∈ LinearMap.ker (toEnd K (skewAdjointLieSubalgebra B) M e) ⊓
      (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (m : K)) :
    ⁅skewAdjointOfPrimitivePair hB f n u v, p⁆ =
      B p ((toEnd K (skewAdjointLieSubalgebra B) M f ^ n) v) • u -
        ((-1) ^ n * (ε * B p ((toEnd K (skewAdjointLieSubalgebra B) M f ^ n) u))) • v := by
  have hinv := B.lieInvariant_skewAdjointLieSubalgebra
  -- Only the extreme terms of the two halves of the sum survive.
  simp only [skewAdjointOfPrimitivePair_apply, sum_lie, smul_lie, skewAdjointOfPair_lie, smul_sub,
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

/-- **The action on the primitive vectors of weight `n`.** For the form `γ_n(u, v) = B(u, fⁿ v)`,
the operator `T_n(u, v)` maps a primitive vector `p` of weight `n` to `γ_n(p, v) u - γ_n(u, p) v`.
-/
theorem skewAdjointOfPrimitivePair_lie (t : IsSl2TripleOrZero h e f)
    (hu : u ∈ (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K))
    (hv : v ∈ (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K)) {p : M}
    (hp : p ∈ LinearMap.ker (toEnd K (skewAdjointLieSubalgebra B) M e) ⊓
      (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K)) :
    ⁅skewAdjointOfPrimitivePair hB f n u v, p⁆ =
      B p ((toEnd K (skewAdjointLieSubalgebra B) M f ^ n) v) • u -
        B u ((toEnd K (skewAdjointLieSubalgebra B) M f ^ n) p) • v := by
  rw [t.skewAdjointOfPrimitivePair_lie_aux hB hu hv hp, ← hB p,
    apply_toEnd_pow_apply_of_lieInvariant B.lieInvariant_skewAdjointLieSubalgebra]
  rw [TauCeti.neg_one_pow_mul_neg_one_pow_mul]

/-- The operator `T_n(u, v)` kills the primitive vectors of the weights `m ≠ n`. -/
theorem skewAdjointOfPrimitivePair_lie_eq_zero (t : IsSl2TripleOrZero h e f)
    (hu : u ∈ (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K))
    (hv : v ∈ (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (n : K)) {m : ℕ} {p : M}
    (hp : p ∈ LinearMap.ker (toEnd K (skewAdjointLieSubalgebra B) M e) ⊓
      (toEnd K (skewAdjointLieSubalgebra B) M h).eigenspace (m : K)) (hmn : m ≠ n) :
    ⁅skewAdjointOfPrimitivePair hB f n u v, p⁆ = 0 := by
  have hinv := B.lieInvariant_skewAdjointLieSubalgebra
  rw [t.skewAdjointOfPrimitivePair_lie_aux hB hu hv hp,
    t.apply_toEnd_f_pow_apply_eq_zero hinv hp hv le_rfl (by tauto),
    t.apply_toEnd_f_pow_apply_eq_zero hinv hp hu le_rfl (by tauto)]
  simp

end Field

end TauCeti.IsSl2TripleOrZero
