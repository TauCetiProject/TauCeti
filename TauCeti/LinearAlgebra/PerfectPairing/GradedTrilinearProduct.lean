/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Data.ZMod.IntUnitsPower
public import TauCeti.LinearAlgebra.PerfectPairing.TrilinearProduct

/-!
# The product of a graded-symmetric trilinear form

Let `p : M × N → R` be a perfect pairing and `I : V × W × N → R` a trilinear form, with product
`a ⋆ b = LinearMap.trilinearProduct p I a b`, characterised by `p (a ⋆ b) c = I a b c`. This file
relates gradings and graded symmetries of `I` to the corresponding properties of `⋆`. It is the
algebra by which the small quantum product of a closed symplectic manifold, read off from the
genus-zero three-point Gromov–Witten correlator through the Poincaré pairing, becomes a graded
commutative, associative and unital product: the derivation of Kontsevich–Manin's
Theorem-Definition 4.5 from the axioms of the correlator.

* **Degrees.** Let `M`, `N`, `V`, `W` be graded by an additive cancellative monoid of degrees,
  and let `p` have degree `n`, in the sense that `p a c = 0` for homogeneous `a`, `c` of degrees
  `i`, `k` with `i + k ≠ n`. Then an element of `M` lies in the piece of degree `m` as soon as it
  pairs to zero with every homogeneous element whose degree `k` has `m + k ≠ n`
  (`LinearMap.mem_of_forall_mem_apply_eq_zero`). Consequently, if `I` has degree `n'`, the product
  of homogeneous elements of degrees `i`, `j` is homogeneous of the degree `m` with
  `i + j + n = m + n'` (`LinearMap.trilinearProduct_mem`). For the Poincaré pairing of a closed
  manifold of dimension `2d` and a correlator of degree `2d`, as for the cup product, this is
  `deg (a ⋆ b) = deg a + deg b`.
* **Super symmetry.** Over Novikov coefficients the correlator is not homogeneous for the
  cohomological degree, but it is even for its parity, as is the Poincaré pairing of an
  even-dimensional manifold. So from here on `M = N = V = W` is graded by `ZMod 2`, as a
  superspace, with `p` and `I` even, and the symmetric group `S₃` acts on the arguments of `I` with
  Koszul signs: on homogeneous elements of parities `i`, `j`, `k`,
  `I a b c = (-1)^(i j) I b a c` and `I a b c = (-1)^(i (j + k)) I b c a`.
  - The product is graded commutative, `a ⋆ b = (-1)^(i j) b ⋆ a`
    (`LinearMap.trilinearProduct_apply_eq_neg_one_pow_smul`).
  - An even `u` with `I a b u = p a b` for all `a` and `b`, the three-point rule
    `⟨I(γ₁, γ₂, 1)⟩ = ∫ γ₁ ⌣ γ₂` for the fundamental class `1`, is a two-sided unit
    (`LinearMap.trilinearProduct_apply_eq_self_left_of_cyclic`,
    `LinearMap.trilinearProduct_apply_eq_self_right_of_cyclic`).
  - The product is associative as soon as, on homogeneous elements of parities `i`, `j`, `k`, `l`,
    `I (a ⋆ b) c d = (-1)^(l (j + k)) I (a ⋆ d) b c` (`LinearMap.trilinearProduct_assoc`).

The last identity is the splitting axiom on the moduli space `\overline{M}_(0,4)` of four-pointed
stable curves of genus zero, integrated over the equal classes of its boundary divisors `D(12|34)`
and `D(14|23)`. In a finite basis `e` with left dual basis `e^j`, `I (a ⋆ b) c d` is the Casimir
contraction `∑_j I(a, b, e_j) I(e^j, c, d)` of the two three-point correlators at the node of
`D(12|34)` (`LinearMap.trilinearProduct_apply_eq_sum`); on `D(14|23)` the insertions are reordered
to `a, d, b, c`, which costs the Koszul sign `(-1)^(l (j + k))`.

## References

* M. Kontsevich and Yu. Manin, *Gromov–Witten classes, quantum cohomology, and enumerative
  geometry*, Comm. Math. Phys. **164** (1994), 525–562, Theorem-Definition 4.5 (p. 19).
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 11.1, on the quantum product defined through the
  Poincaré pairing and its associativity.
-/

public section

namespace LinearMap

open DirectSum

variable {ι R M N V W : Type*}

section Degree

variable [DecidableEq ι] [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
  (p : M →ₗ[R] N →ₗ[R] R) [p.IsPerfPair] {𝒜 : ι → Submodule R M} {ℬ : ι → Submodule R N}
  [Decomposition ℬ]

/-- An element of `M` which pairs to zero with every homogeneous element of `N` is zero. -/
theorem eq_zero_of_forall_mem_apply_eq_zero {x : M} (hx : ∀ k, ∀ c ∈ ℬ k, p x c = 0) : x = 0 := by
  have h : p x = 0 := decompose_lhom_ext ℬ fun k ↦ LinearMap.ext fun c ↦ hx k c c.property
  exact (IsPerfPair.bijective_left p).injective (by rw [h, map_zero])

variable [AddCancelCommMonoid ι] [Decomposition 𝒜]

/-- **Homogeneity through a graded pairing.** Let `p` have degree `n`: it vanishes on homogeneous
elements of degrees `i` and `k` with `i + k ≠ n`. Then `x ∈ M` has degree `m` as soon as it pairs to
zero with every homogeneous element of `N` whose degree `k` has `m + k ≠ n`. -/
theorem mem_of_forall_mem_apply_eq_zero {n : ι}
    (hp : ∀ i k, ∀ a ∈ 𝒜 i, ∀ c ∈ ℬ k, i + k ≠ n → p a c = 0) {x : M} {m : ι}
    (hx : ∀ k, m + k ≠ n → ∀ c ∈ ℬ k, p x c = 0) : x ∈ 𝒜 m := by
  classical
  -- Every component of `x` of a degree `τ ≠ m` vanishes: it pairs only with the degree `k` with
  -- `τ + k = n`, and there it pairs as `x` does, which is zero since `m + k ≠ n`.
  have hτ (τ : ι) (hτm : τ ≠ m) : (decompose 𝒜 x τ : M) = 0 := by
    refine eq_zero_of_forall_mem_apply_eq_zero p (ℬ := ℬ) fun k c hc ↦ ?_
    by_cases hk : τ + k = n
    · have hmk : m + k ≠ n := fun h ↦ hτm (add_right_cancel (hk.trans h.symm))
      rw [← hx k hmk c hc]
      conv_rhs => rw [← sum_support_decompose 𝒜 x]
      rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single τ]
      · intro σ _ hστ
        exact hp σ k _ (decompose 𝒜 x σ).property c hc
          fun h ↦ hστ (add_right_cancel (h.trans hk.symm))
      · intro hτs
        rw [DFinsupp.notMem_support_iff.mp hτs, ZeroMemClass.coe_zero, map_zero,
          LinearMap.zero_apply]
    · exact hp τ k _ (decompose 𝒜 x τ).property c hc hk
  rw [← sum_support_decompose 𝒜 x]
  refine Submodule.sum_mem _ fun σ _ ↦ ?_
  by_cases hσ : σ = m
  · exact hσ ▸ (decompose 𝒜 x σ).property
  · rw [hτ σ hσ]
    exact zero_mem _

/-- **The degree of the product.** Let `p` have degree `n` and `I` have degree `n'`: `I` vanishes on
homogeneous elements of degrees `i`, `j`, `k` with `i + j + k ≠ n'`. Then the product of homogeneous
elements of degrees `i` and `j` has the degree `m` with `i + j + n = m + n'`. -/
theorem trilinearProduct_mem {n n' : ι}
    (hp : ∀ i k, ∀ a ∈ 𝒜 i, ∀ c ∈ ℬ k, i + k ≠ n → p a c = 0) {𝒱 : ι → Submodule R V}
    {𝒲 : ι → Submodule R W} {I : V →ₗ[R] W →ₗ[R] N →ₗ[R] R}
    (hI : ∀ i j k, ∀ a ∈ 𝒱 i, ∀ b ∈ 𝒲 j, ∀ c ∈ ℬ k, i + j + k ≠ n' → I a b c = 0)
    {i j m : ι} (hm : i + j + n = m + n') {a : V} {b : W} (ha : a ∈ 𝒱 i) (hb : b ∈ 𝒲 j) :
    p.trilinearProduct I a b ∈ 𝒜 m := by
  refine mem_of_forall_mem_apply_eq_zero p hp fun k hk c hc ↦ ?_
  rw [apply_trilinearProduct]
  refine hI i j k a ha b hb c hc fun h ↦ hk (add_right_cancel (b := n') ?_)
  rw [add_right_comm, ← hm, add_right_comm, h, add_comm]

end Degree

section Super

variable [CommRing R] [AddCommGroup M] [Module R M] (p : M →ₗ[R] M →ₗ[R] R) [p.IsPerfPair]
  {𝒜 : ZMod 2 → Submodule R M} [Decomposition 𝒜] {I : M →ₗ[R] M →ₗ[R] M →ₗ[R] R}

/-- A sign `±1` acting on a value of a bilinear form. -/
private theorem map_units_smul_apply (f : M →ₗ[R] M →ₗ[R] R) (s : ℤˣ) (x y : M) :
    f (s • x) y = s • f x y := by
  simp [Units.smul_def]

/-- A sign `±1` acting on a value of a trilinear form. -/
private theorem map_units_smul_apply_apply (f : M →ₗ[R] M →ₗ[R] M →ₗ[R] R) (s : ℤˣ)
    (x y z : M) : f (s • x) y z = s • f x y z := by
  simp [Units.smul_def]

/-- **Graded commutativity.** If exchanging the first two arguments of `I` costs the Koszul sign on
homogeneous elements, then so does exchanging the factors of the product:
`a ⋆ b = (-1)^(i j) • b ⋆ a` for `a` and `b` of parities `i` and `j`. -/
theorem trilinearProduct_apply_eq_neg_one_pow_smul
    (hswap : ∀ i j k, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, ∀ c ∈ 𝒜 k,
      I a b c = ((-1 : ℤˣ) ^ (i * j)) • I b a c)
    {i j : ZMod 2} {a b : M} (ha : a ∈ 𝒜 i) (hb : b ∈ 𝒜 j) :
    p.trilinearProduct I a b = ((-1 : ℤˣ) ^ (i * j)) • p.trilinearProduct I b a := by
  rw [eq_comm, eq_trilinearProduct_apply_iff]
  intro c
  rw [map_units_smul_apply, apply_trilinearProduct]
  induction c using Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous c => rw [hswap i j _ a ha b hb c c.property]
  | add c c' hc hc' => rw [map_add, map_add, smul_add, hc, hc']

/-- **The unit on the left.** If an even element `u` satisfies the three-point rule
`I a b u = p a b`, and the cyclic permutation of the arguments of `I` costs the Koszul sign on
homogeneous elements, then `u ⋆ b = b`. -/
theorem trilinearProduct_apply_eq_self_left_of_cyclic
    (hcyc : ∀ i j k, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, ∀ c ∈ 𝒜 k,
      I a b c = ((-1 : ℤˣ) ^ (i * (j + k))) • I b c a)
    {u : M} (hu : u ∈ 𝒜 0) (hunit : ∀ a b, I a b u = p a b) (b : M) :
    p.trilinearProduct I u b = b := by
  refine p.trilinearProduct_apply_eq_self_left I (fun b c ↦ ?_) b
  induction b using Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add b b' hb hb' => simp only [map_add, LinearMap.add_apply, hb, hb']
  | homogeneous b =>
    induction c using Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add c c' hc hc' => simp only [map_add, hc, hc']
    | homogeneous c =>
      rw [hcyc 0 _ _ u hu b b.property c c.property, zero_mul, uzpow_zero, one_smul, hunit]

/-- **The unit on the right.** If an even element `u` satisfies the three-point rule
`I a b u = p a b`, and the transposition of the first two arguments and the cyclic permutation of
the arguments of `I` cost their Koszul signs on homogeneous elements, then `a ⋆ u = a`. -/
theorem trilinearProduct_apply_eq_self_right_of_cyclic
    (hswap : ∀ i j k, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, ∀ c ∈ 𝒜 k,
      I a b c = ((-1 : ℤˣ) ^ (i * j)) • I b a c)
    (hcyc : ∀ i j k, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, ∀ c ∈ 𝒜 k,
      I a b c = ((-1 : ℤˣ) ^ (i * (j + k))) • I b c a)
    {u : M} (hu : u ∈ 𝒜 0) (hunit : ∀ a b, I a b u = p a b) (a : M) :
    p.trilinearProduct I a u = a := by
  refine p.trilinearProduct_apply_eq_self_right I (fun a c ↦ ?_) a
  induction a using Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | @homogeneous i a =>
    induction c using Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add c c' hc hc' => simp only [map_add, hc, hc']
    | @homogeneous k c =>
      -- `I(a, u, c) = ± I(u, c, a) = ± I(c, a, u) = ± p(c, a)`, and `p(c, a) = I(c, a, u)` is
      -- `(-1)^(k i) I(a, c, u) = (-1)^(k i) p(a, c)`: the two signs cancel.
      rw [hcyc i 0 k a a.property u hu c c.property, hcyc 0 k i u hu c c.property a a.property,
        zero_mul, uzpow_zero, one_smul, hswap k i 0 c c.property a a.property u hu, hunit,
        smul_smul, zero_add, mul_comm k i, Int.units_mul_self, one_smul]

/-- **Associativity from the splitting axiom.** Let `p` and `I` be even, let the transposition of
the first two arguments and the cyclic permutation of the arguments of `I` cost their Koszul signs
on homogeneous elements, and let `I (a ⋆ b) c d = (-1)^(l (j + k)) I (a ⋆ d) b c` for homogeneous
`a`, `b`, `c`, `d` of parities `i`, `j`, `k`, `l`: the equality of the contractions of the
splitting axiom on the boundary divisors `D(12|34)` and `D(14|23)` of `\overline{M}_(0,4)`. Then the
product is associative. -/
theorem trilinearProduct_assoc
    (hp : ∀ i k, ∀ a ∈ 𝒜 i, ∀ c ∈ 𝒜 k, i + k ≠ 0 → p a c = 0)
    (hI : ∀ i j k, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, ∀ c ∈ 𝒜 k, i + j + k ≠ 0 → I a b c = 0)
    (hswap : ∀ i j k, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, ∀ c ∈ 𝒜 k,
      I a b c = ((-1 : ℤˣ) ^ (i * j)) • I b a c)
    (hcyc : ∀ i j k, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, ∀ c ∈ 𝒜 k,
      I a b c = ((-1 : ℤˣ) ^ (i * (j + k))) • I b c a)
    (hsplit : ∀ i j k l, ∀ a ∈ 𝒜 i, ∀ b ∈ 𝒜 j, ∀ c ∈ 𝒜 k, ∀ d ∈ 𝒜 l,
      I (p.trilinearProduct I a b) c d =
        ((-1 : ℤˣ) ^ (l * (j + k))) • I (p.trilinearProduct I a d) b c)
    (a b c : M) :
    p.trilinearProduct I (p.trilinearProduct I a b) c =
      p.trilinearProduct I a (p.trilinearProduct I b c) := by
  -- On homogeneous `a`, `b`, `c`, `d` of parities `i`, `j`, `k`, `l`, by the cyclic symmetry, the
  -- splitting identity and graded commutativity,
  -- `I(a, b ⋆ c, d) = ± I(b ⋆ c, d, a) = ± I(b ⋆ a, c, d) = ± I(a ⋆ b, c, d)`,
  -- and the three signs cancel.
  have hsign : ∀ i j k l : ZMod 2, i * (j + k + l) + i * (k + l) + j * i = 0 := by decide
  have hmem {i j k l : ZMod 2} {a b c d : M} (ha : a ∈ 𝒜 i) (hb : b ∈ 𝒜 j) (hc : c ∈ 𝒜 k)
      (hd : d ∈ 𝒜 l) :
      I (p.trilinearProduct I a b) c d = I a (p.trilinearProduct I b c) d := by
    rw [hcyc i (j + k) l a ha _ (p.trilinearProduct_mem hp hI rfl hb hc) d hd,
      hsplit j k l i b hb c hc d hd a ha, p.trilinearProduct_apply_eq_neg_one_pow_smul hswap hb ha,
      map_units_smul_apply_apply, smul_smul, smul_smul, ← uzpow_add, ← uzpow_add, hsign,
      uzpow_zero, one_smul]
  -- Both sides are additive in each of `a`, `b`, `c`, `d`.
  refine (p.trilinearProduct_assoc_iff I).mpr (fun a b c d ↦ ?_) a b c
  induction a using Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | homogeneous a =>
    induction b using Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add b b' hb hb' => simp only [map_add, LinearMap.add_apply, hb, hb']
    | homogeneous b =>
      induction c using Decomposition.inductionOn 𝒜 with
      | zero => simp
      | add c c' hc hc' => simp only [map_add, LinearMap.add_apply, hc, hc']
      | homogeneous c =>
        induction d using Decomposition.inductionOn 𝒜 with
        | zero => simp
        | add d d' hd hd' => simp only [map_add, hd, hd']
        | homogeneous d => exact hmem a.property b.property c.property d.property

end Super

end LinearMap
