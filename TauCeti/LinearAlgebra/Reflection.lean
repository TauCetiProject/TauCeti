/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.Reflection
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import TauCeti.Algebra.Module.Equiv.IntLinear
public import TauCeti.QuantumGroups.QuantumInteger.TwoColored
public import TauCeti.RingTheory.Polynomial.Chebyshev.Growth
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Module
import TauCeti.LinearAlgebra.Dual.Basis
import TauCeti.LinearAlgebra.Finsupp.LMapDomain

/-!
# Module reflections

This file computes the determinant of Mathlib's `Module.reflection` on a finite free module, and
records that a reflection negates the linear form defining it. Consequently a free module of
positive `Module.finrank` has a linear automorphism of determinant `-1`.

Pre-reflections are compatible with duality and with extension of scalars: the transpose of
`y ↦ y - f y • x` is the pre-reflection of the dual module in `f` and evaluation at `x`
(`Module.transpose_preReflection`), and its base change is the pre-reflection in `1 ⊗ x` and the
base change of `f` (`Module.baseChange_preReflection`). On finitely supported functions, the
pre-reflection in `e_a - e_b` along `e_a^* - e_b^*` is the transposition of the coordinates `a` and
`b` (`Module.preReflection_single_sub_single`).

The pre-reflection of an integral character along evaluation at a chosen point can be written
using natural scalar multiples, as in `AddMonoidHom.preReflection_eval_of_nonneg` and
`AddMonoidHom.preReflection_eval_of_nonpos`.

It also computes the fixed vectors of a product of reflections `y ↦ y - fᵢ(y) • vᵢ` along
linearly independent vectors `vᵢ`, each used at most once: they are exactly the common zeros of the
linear forms `fᵢ` (`Module.list_prod_map_preReflection_apply_eq_self_iff`). Applied to the simple
roots of a base of a root pairing, this computes the fixed vectors of a Coxeter element.

Finally it computes the order of the product `r₁ r₂` of two reflections `r₁ z = z - f(z) x` and
`r₂ z = z - g(z) y` from their Cartan product `c = f(y) g(x)`, with no root system or inner
product around. If `f(y) = g(x) = 0`, or `c = 1, 2, 3`, then `(r₁ r₂)ᵐ = 1` for `m = 2, 3, 4, 6`.
For `c = 1, 2, 3` these are the exact orders as soon as `3 ≠ 0` and `4 ≠ 0` (as far as they are
needed), read off the `f`-coordinate of `(r₁ r₂)ⁿ x`, which avoids the value `f(x) = 2`; for
`f(y) = g(x) = 0` the order is exactly `2` as soon as `2 • x ≠ 0`. Over a ring of characteristic
zero, an integral Cartan product `c ≥ 4` gives infinite order for linearly independent `x` and `y`.
This is the rank-two computation behind the Weyl group of a Kac–Moody realization, where the
simple roots need not belong to any finite root system.

The same iterates of `r₁ r₂` on `x` and `y` have as coefficients the two-colored quantum numbers
`TauCeti.twoColoredQInt` at the two values `f(y)` and `g(x)`
(`Module.preReflection_mul_preReflection_pow_apply_self` and
`Module.preReflection_mul_preReflection_pow_succ_apply_right`).

Two reflections in the same vector, `y ↦ y - f y • x` and `y ↦ y - g y • x`, have as product the
shear `y ↦ y + (g y - f y) • x`. Over a ring without additive torsion it has finite order only if
`f = g` (`Module.Dual.eq_of_isOfFinOrder_reflection_mul_reflection`), so a finite group of linear
automorphisms contains at most one reflection in a given vector
(`Module.Dual.eq_of_reflection_mem`). Mathlib's `Module.Dual.eq_of_preReflection_mapsTo` draws the
same conclusion from a finite spanning set stable under both reflections. The version here needs no
spanning set: it determines the coroots of a root datum on the whole weight lattice, which its roots
need not span.

Likewise, if the module has no additive torsion, a finite group contains at most one reflection with
a given linear form (`Module.eq_of_reflection_mem`). If a finite group contains the reflections in
`x` and `y` with the linear forms `f` and `g`, and a reflection in the image of `y` under the first
one, then this last reflection has the linear form `g - g x • f`
(`Module.Dual.sub_smul_eq_of_reflection_mem`). These determine a root pairing from a finite group
containing its reflections, in `RootPairing.ofFiniteReflectionGroup`.

For a lattice `M`, the automorphism of the group `Multiplicative M` attached to a reflection is
recognized by the formula for the reflection
(`Module.mulAutMultiplicativeEquivIntLinearEquiv_symm_reflection_eq_iff`).

## References

* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge University Press (1990),
  § 3.16, for the argument by linear independence in the case of the simple roots.
* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, Proposition 3.13, for the orders
  of products of two simple reflections read off the Cartan product.

The iterates of `r₁ r₂` are Mathlib's `Module.reflection_mul_reflection_pow_apply` and
`Module.reflection_mul_reflection_pow_apply_self`, in terms of the Chebyshev polynomials
`Polynomial.Chebyshev.S`, evaluated here at `c - 2 = -1, 0, 1`. The braid relations of a root
pairing in `TauCeti.LinearAlgebra.RootSystem.BraidRelation` are derived from these.

Over a field, a reflection along a vector `c` that is orthogonal to the hyperplane `ker f` for a
bilinear form `B` changes `B (x₀, ·)` by `-f x * f x₀ * B (c, c) / 2`
(`Module.bilinForm_apply_reflection_right`). This is the height computation behind closed chambers
of finite reflection groups.
-/

public section

universe u v

/-- The reflection `y ↦ y - f y • x` is involutive when `f x = 2`.
This extends `Module.involutive_preReflection` to possibly noncommutative semirings. -/
theorem LinearMap.involutive_id_sub_smulRight {R M : Type*} [Semiring R]
    [AddCommGroup M] [Module R M]
    {f : M →ₗ[R] R} {x : M} (h : f x = 2) :
    Function.Involutive (LinearMap.id - f.smulRight x : M →ₗ[R] M) := by
  intro y
  simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub]
  simp [h, two_smul]

namespace Module

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]
  {x : M} {f : Module.Dual R M} (h : f x = 2)

/-- If `f x = 1`, applying `preReflection x f` sends every vector into the kernel of `f`. -/
theorem apply_preReflection_of_eq_one (h : f x = 1) (y : M) :
    f (preReflection x f y) = 0 := by
  rw [preReflection_apply, map_sub, map_smul, h, smul_eq_mul, mul_one, sub_self]

/-- A pre-reflection fixes vectors in the kernel of its defining linear form. -/
theorem preReflection_apply_of_eq_zero {y : M} (h : f y = 0) : preReflection x f y = y := by
  rw [preReflection_apply, h, zero_smul, sub_zero]

/-- The transpose of the pre-reflection `y ↦ y - f y • x` is the pre-reflection of the dual module
in the form `f` and evaluation at `x`. -/
theorem transpose_preReflection (x : M) (f : Dual R M) :
    Dual.transpose (R := R) (preReflection x f) = preReflection f (Dual.eval R M x) := by
  ext g y
  simp [Dual.transpose_apply, preReflection_apply, mul_comm]

open TensorProduct in
/-- The base change of the pre-reflection `y ↦ y - f y • x` is the pre-reflection in `1 ⊗ x` and
the base change of `f`. -/
theorem baseChange_preReflection (A : Type*) [CommRing A] [Algebra R A] (x : M) (f : Dual R M) :
    (preReflection x f).baseChange A = preReflection (1 ⊗ₜ[R] x) (f.baseChange A) := by
  ext y
  simp [preReflection_apply, tmul_sub, smul_tmul']

/-- The pre-reflection of `ι →₀ R` in the root `e_a - e_b` with coroot `e_a^* - e_b^*` permutes
the coordinates by the transposition of `a` and `b`. For `a = b` both sides are the identity. -/
theorem preReflection_single_sub_single {ι : Type*} [DecidableEq ι] (a b : ι) :
    preReflection (Finsupp.single a 1 - Finsupp.single b 1 : ι →₀ R)
        (FunLike.evalLinearMap R (ι →₀ R) a - FunLike.evalLinearMap R (ι →₀ R) b) =
      Finsupp.lmapDomain R R (Equiv.swap a b) := by
  refine LinearMap.ext fun m ↦ ?_
  rw [preReflection_apply, LinearMap.sub_apply, FunLike.evalLinearMap_apply,
    FunLike.evalLinearMap_apply, ← Finsupp.sub_lmapDomain_swap, sub_sub_cancel]

section IntegralCharacters

variable {N : Type*} [AddZeroClass N] {v : N}

/-- For a character with nonnegative value at `v`, pre-reflection subtracts a natural multiple
of the splitting character. -/
theorem _root_.AddMonoidHom.preReflection_eval_of_nonneg
    (e : N →+ ℤ) (a : N →+ ℤ) (ha : 0 ≤ a v) :
    (Module.preReflection e (AddMonoidHom.eval v).toIntLinearMap) a = a - (a v).toNat • e := by
  rw [← natCast_zsmul, Int.toNat_of_nonneg ha]
  simp [Module.preReflection_apply]

/-- For a character with nonpositive value at `v`, pre-reflection adds a natural multiple
of the splitting character. -/
theorem _root_.AddMonoidHom.preReflection_eval_of_nonpos
    (e : N →+ ℤ) (a : N →+ ℤ) (ha : a v ≤ 0) :
    (Module.preReflection e (AddMonoidHom.eval v).toIntLinearMap) a = a + (-a v).toNat • e := by
  rw [← natCast_zsmul, Int.toNat_of_nonneg (neg_nonneg.mpr ha), neg_smul, ← sub_eq_add_neg]
  simp [Module.preReflection_apply]

end IntegralCharacters

/-- The determinant of a module reflection is `-1` on a finite free module. -/
@[simp]
theorem det_reflection [Module.Free R M] [Module.Finite R M] :
    LinearEquiv.det (reflection h) = (-1 : Rˣ) := by
  apply Units.ext
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix (Module.Free.chooseBasis R M)]
  let b := Module.Free.chooseBasis R M
  rw [reflection]
  -- Unfold the reflection into its rank-one perturbation before applying the determinant lemma.
  change Matrix.det (LinearMap.toMatrix b b (LinearMap.id - f.smulRight x)) = -1
  rw [map_sub, LinearMap.toMatrix_id, LinearMap.toMatrix_smulRight]
  -- The rank-one determinant lemma is stated for a column matrix times a row matrix.
  rw [show Matrix.vecMulVec (b.repr x) (f ∘ b) =
      Matrix.replicateCol Unit (b.repr x) * Matrix.replicateRow Unit (f ∘ b) by
      ext i j
      simp [Matrix.mul_apply, Matrix.vecMulVec_apply]]
  rw [sub_eq_add_neg, ← Matrix.neg_mul]
  -- Put the matrix in the exact Schur-complement rank-one form.
  change Matrix.det
    (1 + Matrix.replicateCol Unit (-b.repr x) * Matrix.replicateRow Unit (f ∘ b)) = -1
  rw [Matrix.det_one_add_replicateCol_mul_replicateRow]
  -- The remaining scalar is `1 - f x = -1`.
  change 1 + ∑ i, f (b i) * -(b.repr x i) = -1
  simp_rw [mul_neg, mul_comm (f (b _))]
  rw [Finset.sum_neg_distrib]
  rw [b.sum_repr_mul_apply f x, h]
  ring

include h in
/-- The reflection `Module.preReflection x f` negates the linear form `f` defining it. -/
@[simp]
theorem apply_preReflection (y : M) : f (preReflection x f y) = -f y := by
  rw [preReflection_apply, map_sub, map_smul, smul_eq_mul, h]
  ring

/-- A free module of positive `Module.finrank` has a linear automorphism of determinant `-1`, namely
a reflection in a basis vector. Over a nontrivial ring such a module is finite. -/
theorem exists_det_eq_neg_one [Module.Free R M]
    (hM : 0 < finrank R M) : ∃ g : M ≃ₗ[R] M, LinearEquiv.det g = -1 := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨LinearEquiv.refl R M, Subsingleton.elim _ _⟩
  have := Module.finite_of_finrank_pos hM
  let b := Module.Free.chooseBasis R M
  have := Module.nontrivial_of_finrank_pos (R := R) hM
  obtain ⟨i⟩ := b.index_nonempty
  have hf : (2 • b.coord i) (b i) = 2 := by simp
  exact ⟨reflection hf, det_reflection hf⟩

section ListProd

variable {ι : Type*} {v : ι → M} {g : ι → Dual R M}

/-- A product of reflections along the vectors `v i`, `i ∈ l`, moves every vector by an element of
the span of those vectors. -/
theorem list_prod_map_preReflection_apply_sub_mem_span (l : List ι) (y : M) :
    (l.map fun i ↦ preReflection (v i) (g i)).prod y - y ∈
      Submodule.span R (v '' {i | i ∈ l}) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, preReflection_apply, sub_right_comm]
    refine sub_mem (Submodule.span_mono (Set.image_mono fun j hj ↦ ?_) ih)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simp, rfl⟩))
    exact List.mem_cons_of_mem i hj

/-- **Fixed vectors of a product of reflections in linearly independent vectors.** Let `l` list
distinct indices, and let the vectors `v i` be linearly independent. The product of the
reflections `y ↦ y - g i y • v i` over `i ∈ l`, in the order of `l`, fixes `y` exactly when every
linear form `g i` with `i ∈ l` vanishes on `y`. Thus its fixed space is the intersection of the
kernels of the `g i`. -/
theorem list_prod_map_preReflection_apply_eq_self_iff (hv : LinearIndependent R v) {l : List ι}
    (hl : l.Nodup) {y : M} :
    (l.map fun i ↦ preReflection (v i) (g i)).prod y = y ↔ ∀ i ∈ l, g i y = 0 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, preReflection_apply, List.forall_mem_cons,
      ← ih hl.2]
    set z := (l.map fun i ↦ preReflection (v i) (g i)).prod y
    -- The vectors `g i z • v i` and `z - y` lie in the spans of disjoint sets of the `v j`.
    have hdisj := hv.disjoint_span_image (s := {i}) (t := {j | j ∈ l})
      (Set.disjoint_singleton_left.mpr hl.1)
    refine ⟨fun h ↦ ?_, fun ⟨hi, hz⟩ ↦ by rw [hz, hi, zero_smul, sub_zero]⟩
    have hzero : g i z • v i = 0 := by
      refine Submodule.disjoint_def.mp hdisj _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl, rfl⟩)) ?_
      rw [show g i z • v i = z - y by rw [← h, sub_sub_cancel]]
      exact list_prod_map_preReflection_apply_sub_mem_span l y
    have hgz : g i z = 0 := hv.smul_left_injective i (by simp only [hzero, zero_smul])
    rw [hgz, zero_smul, sub_zero] at h
    exact ⟨h ▸ hgz, h⟩

end ListProd

section Pair

open Polynomial.Chebyshev TauCeti

variable {x y : M} {f g : Dual R M} (hf : f x = 2) (hg : g y = 2)

include hf in
/-- The pre-reflection in `x` on a combination of `x` and `y`. -/
private theorem preReflection_smul_sub_smul (a b : R) :
    preReflection x f (a • x - b • y) = (f y * b - a) • x - b • y := by
  rw [preReflection_apply, map_sub, map_smul, map_smul, hf, smul_eq_mul, smul_eq_mul]
  module

include hg in
/-- The pre-reflection in `y` on a combination of `x` and `y`. -/
private theorem preReflection_smul_sub_smul' (a b : R) :
    preReflection y g (a • x - b • y) = a • x - (g x * a - b) • y := by
  rw [preReflection_apply, map_sub, map_smul, map_smul, hg, smul_eq_mul, smul_eq_mul]
  module

include hf hg in
/-- **The iterates of a product of two reflections on the first vector**, with two-colored quantum
numbers as coefficients: `(r₁ r₂)ⁿ x = [2n + 1]₁ x - [2n]₂ y` for `[2]₁ = f y` and `[2]₂ = g x`.
Mathlib's `Module.reflection_mul_reflection_pow_apply_self` writes the same vector in terms of
Chebyshev polynomials at `f y * g x - 2`. -/
theorem preReflection_mul_preReflection_pow_apply_self (n : ℕ) :
    ((preReflection x f * preReflection y g) ^ n) x =
      twoColoredQInt (f y) (g x) (2 * n + 1) • x - twoColoredQInt (g x) (f y) (2 * n) • y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by ring, show 2 * (n + 1) = 2 * n + 2 by ring,
      pow_succ', mul_apply_eq_comp, ih, mul_apply_eq_comp, preReflection_smul_sub_smul' hg,
      preReflection_smul_sub_smul hf, ← twoColoredQInt_add_two, ← twoColoredQInt_add_two]

include hf hg in
/-- One more reflection applied to the iterates on the first vector:
`r₂ (r₁ r₂)ⁿ x = [2n + 1]₁ x - [2n + 2]₂ y` for `[2]₁ = f y` and `[2]₂ = g x`. -/
theorem preReflection_preReflection_mul_preReflection_pow_apply_self (n : ℕ) :
    preReflection y g (((preReflection x f * preReflection y g) ^ n) x) =
      twoColoredQInt (f y) (g x) (2 * n + 1) • x -
        twoColoredQInt (g x) (f y) (2 * n + 2) • y := by
  rw [preReflection_mul_preReflection_pow_apply_self hf hg, preReflection_smul_sub_smul' hg,
    ← twoColoredQInt_add_two]

include hf hg in
/-- **The iterates of a product of two reflections on the second vector**:
`(r₁ r₂)ⁿ⁺¹ y = [2n + 2]₁ x - [2n + 1]₂ y` for `[2]₁ = f y` and `[2]₂ = g x`. -/
theorem preReflection_mul_preReflection_pow_succ_apply_right (n : ℕ) :
    ((preReflection x f * preReflection y g) ^ (n + 1)) y =
      twoColoredQInt (f y) (g x) (2 * n + 2) • x -
        twoColoredQInt (g x) (f y) (2 * n + 1) • y := by
  have h : (preReflection x f * preReflection y g) ^ (n + 1) =
      preReflection x f * (preReflection y g * preReflection x f) ^ n * preReflection y g := by
    rw [pow_succ, ← mul_assoc, mul_pow_mul]
  rw [h, mul_apply_eq_comp, mul_apply_eq_comp, preReflection_apply_self hg, map_neg, map_neg,
    preReflection_preReflection_mul_preReflection_pow_apply_self hg hf, neg_sub]

/-- **Two reflections each fixing the other's vector commute**, and their product is an
involution: if `f y = 0` and `g x = 0`, then `(r₁ r₂)² = 1`. -/
theorem reflection_mul_reflection_pow_two_eq_one (hfy : f y = 0) (hgx : g x = 0) :
    (reflection hf * reflection hg) ^ 2 = 1 := by
  ext z
  -- At `t = -2` the two coefficients of the general formula are `1` and `-1`, and the two
  -- displacement terms cancel because `f y = g x = 0`.
  rw [reflection_mul_reflection_pow_apply hf hg 2 z (-2) (by rw [hfy]; ring)]
  norm_num [hfy, hgx, S_zero, S_one, S_neg_one]
  abel

/-- **The braid relation at Cartan product `1`**: if `f y * g x = 1`, then `(r₁ r₂)³ = 1`, the
`A₂` configuration. -/
theorem reflection_mul_reflection_pow_three_eq_one (h : f y * g x = 1) :
    (reflection hf * reflection hg) ^ 3 = 1 := by
  ext z
  -- At `t = -1` both coefficients of the general formula carry the factor `S₁(t) + S₀(t) = 0`.
  rw [reflection_mul_reflection_pow_apply hf hg 3 z (-1) (by rw [h]; ring)]
  norm_num [S_zero, S_one]

/-- **The braid relation at Cartan product `2`**: if `f y * g x = 2`, then `(r₁ r₂)⁴ = 1`, the
`B₂` configuration. -/
theorem reflection_mul_reflection_pow_four_eq_one (h : f y * g x = 2) :
    (reflection hf * reflection hg) ^ 4 = 1 := by
  ext z
  -- At `t = 0` both coefficients of the general formula carry the factor `S₁(t) = t = 0`.
  rw [reflection_mul_reflection_pow_apply hf hg 4 z 0 (by rw [h]; ring)]
  norm_num [S_zero, S_one]

/-- **The braid relation at Cartan product `3`**: if `f y * g x = 3`, then `(r₁ r₂)⁶ = 1`, the
`G₂` configuration. -/
theorem reflection_mul_reflection_pow_six_eq_one (h : f y * g x = 3) :
    (reflection hf * reflection hg) ^ 6 = 1 := by
  ext z
  -- At `t = 1` both coefficients of the general formula carry the factor `S₂(t) = t² - 1 = 0`.
  rw [reflection_mul_reflection_pow_apply hf hg 6 z 1 (by rw [h]; ring)]
  norm_num [S_two]

/-- **The `f`-coordinate of an iterate of `r₁ r₂` on `x`**: with `c = f y * g x` and `t = c - 2`,
`f((r₁ r₂)ⁿ x) = 2 (Sₙ(t) + Sₙ₋₁(t)) - Sₙ₋₁(t) c`. Comparing it with `f x = 2` bounds the order of
`r₁ r₂` from below, with no linear independence of `x` and `y` needed. -/
theorem apply_reflection_mul_reflection_pow_apply_self (n : ℕ) (t : R := f y * g x - 2)
    (ht : t = f y * g x - 2 := by rfl) :
    f (((reflection hf * reflection hg) ^ n) x) =
      2 * ((S R n).eval t + (S R (n - 1)).eval t) - (S R (n - 1)).eval t * (f y * g x) := by
  rw [reflection_mul_reflection_pow_apply_self hf hg n t ht, map_add, map_smul, map_smul, hf,
    smul_eq_mul, smul_eq_mul]
  ring

variable {hf hg}

/-- If `(r₁ r₂)ⁿ = 1`, the `f`-coordinate of `(r₁ r₂)ⁿ x` is that of `x`, namely `2`. -/
private theorem two_mul_S_eval_add_S_eval_sub_eq_two {n : ℕ}
    (hn : (reflection hf * reflection hg) ^ n = 1) (t : R) (ht : t = f y * g x - 2) :
    2 * ((S R n).eval t + (S R (n - 1)).eval t) - (S R (n - 1)).eval t * (f y * g x) = 2 := by
  rw [← apply_reflection_mul_reflection_pow_apply_self hf hg n t ht, hn]
  exact hf

/-- **When `(r₁ r₂)ⁿ` fixes `x`**, for linearly independent `x` and `y`: exactly when the two
Chebyshev coefficients of `(r₁ r₂)ⁿ x` are those of `x` itself, `1` and `0`. -/
theorem reflection_mul_reflection_pow_apply_self_eq_self_iff (hxy : LinearIndependent R ![x, y])
    (n : ℕ) :
    ((reflection hf * reflection hg) ^ n) x = x ↔
      (S R n).eval (f y * g x - 2) + (S R (n - 1)).eval (f y * g x - 2) = 1 ∧
        (S R (n - 1)).eval (f y * g x - 2) * g x = 0 := by
  rw [reflection_mul_reflection_pow_apply_self hf hg n]
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ by
    rw [h₁, mul_neg, h₂, neg_zero, one_smul, zero_smul, add_zero]⟩
  have h' : ((S R n).eval (f y * g x - 2) + (S R (n - 1)).eval (f y * g x - 2)) • x +
      ((S R (n - 1)).eval (f y * g x - 2) * -g x) • y = (1 : R) • x + (0 : R) • y := by
    rw [one_smul, zero_smul, add_zero]
    exact h
  obtain ⟨h₁, h₂⟩ := hxy.eq_of_pair h'
  exact ⟨h₁, by linear_combination -h₂⟩

/-- **The product of two reflections each fixing the other's vector has order `2`**: if
`f y = 0`, `g x = 0` and `2 • x ≠ 0`, then `r₁ r₂` has order exactly `2`. -/
theorem orderOf_reflection_mul_reflection_eq_two (hx : (2 : R) • x ≠ 0) (hfy : f y = 0)
    (hgx : g x = 0) :
    orderOf (reflection hf * reflection hg) = 2 := by
  refine orderOf_eq_prime (reflection_mul_reflection_pow_two_eq_one hf hg hfy hgx) fun h1 ↦ hx ?_
  -- Since `g x = 0`, the product `r₁ r₂` sends `x` to `r₁ x = x - 2 • x`, which is `x` only if
  -- `2 • x = 0`.
  have h : -x = x := by simpa [reflection_apply, hgx, hf] using LinearEquiv.congr_fun h1 x
  rw [two_smul, ← neg_eq_iff_add_eq_zero, h]

/-- **At Cartan product `1` the product of two reflections has order exactly `3`**, provided
`3 ≠ 0`. -/
theorem orderOf_reflection_mul_reflection_eq_three (h : f y * g x = 1) (h3 : (3 : R) ≠ 0) :
    orderOf (reflection hf * reflection hg) = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine orderOf_eq_prime (reflection_mul_reflection_pow_three_eq_one hf hg h) fun h1 ↦ ?_
  -- The `f`-coordinate of `r₁ r₂ x` is `2 (S₁(-1) + S₀(-1)) - S₀(-1) = -1`, not `2`.
  have := two_mul_S_eval_add_S_eval_sub_eq_two (hf := hf) (hg := hg) (n := 1)
    (by rw [pow_one, h1]) (-1) (by rw [h]; ring)
  norm_num [h, S_zero, S_one] at this
  exact h3 (by linear_combination -this)

/-- **At Cartan product `2` the product of two reflections has order exactly `4`**, provided
`4 ≠ 0`. -/
theorem orderOf_reflection_mul_reflection_eq_four (h : f y * g x = 2) (h4 : (4 : R) ≠ 0) :
    orderOf (reflection hf * reflection hg) = 4 := by
  refine orderOf_eq_of_pow_and_pow_div_prime
    (reflection_mul_reflection_pow_four_eq_one hf hg h) fun p hp hpd ↦ ?_
  obtain rfl : p = 2 :=
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow (n := 2) hpd)
  intro h2
  -- The `f`-coordinate of `(r₁ r₂)² x` is `2 (S₂(0) + S₁(0)) = -2`, not `2`.
  have := two_mul_S_eval_add_S_eval_sub_eq_two (n := 2) h2 0 (by rw [h]; ring)
  norm_num [h, S_one, S_two] at this
  exact h4 (by linear_combination -this)

/-- **At Cartan product `3` the product of two reflections has order exactly `6`**, provided
`3 ≠ 0` and `4 ≠ 0`. -/
theorem orderOf_reflection_mul_reflection_eq_six (h : f y * g x = 3) (h3 : (3 : R) ≠ 0)
    (h4 : (4 : R) ≠ 0) :
    orderOf (reflection hf * reflection hg) = 6 := by
  refine orderOf_eq_of_pow_and_pow_div_prime
    (reflection_mul_reflection_pow_six_eq_one hf hg h) fun p hp hpd ↦ ?_
  have hp' : p = 2 ∨ p = 3 := by
    have hpd' : p ∣ 2 * 3 := by simpa using hpd
    rcases (Nat.Prime.dvd_mul hp).mp hpd' with h' | h'
    · exact .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h')
    · exact .inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h')
  intro hpow
  rcases hp' with rfl | rfl
  · -- The `f`-coordinate of `(r₁ r₂)³ x` is `2 (S₃(1) + S₂(1)) = -2`, not `2`.
    have := two_mul_S_eval_add_S_eval_sub_eq_two (n := 3) hpow 1 (by rw [h]; ring)
    norm_num [h, S_three_eval_one, S_two] at this
    exact h4 (by linear_combination -this)
  · -- The `f`-coordinate of `(r₁ r₂)² x` is `2 (S₂(1) + S₁(1)) - 3 S₁(1) = -1`, not `2`.
    have := two_mul_S_eval_add_S_eval_sub_eq_two (n := 2) hpow 1 (by rw [h]; ring)
    norm_num [h, S_one, S_two] at this
    exact h3 (by linear_combination -this)

/-- **Two reflections with Cartan product at least `4` generate an infinite dihedral group**:
if the vectors are linearly independent and `f y * g x` is the image of an integer `c ≥ 4`, in a
ring of characteristic zero, the product `r₁ r₂` has infinite order. For `c = 4` it is a shear,
and for `c > 4` a hyperbolic transformation. -/
theorem orderOf_reflection_mul_reflection_eq_zero [CharZero R]
    (hxy : LinearIndependent R ![x, y]) {c : ℤ} (h : f y * g x = c) (hc : 4 ≤ c) :
    orderOf (reflection hf * reflection hg) = 0 := by
  refine orderOf_eq_zero_iff'.mpr fun n hn hpow ↦ ?_
  have key := ((reflection_mul_reflection_pow_apply_self_eq_self_iff hxy n).mp
    (LinearEquiv.congr_fun hpow x)).1
  -- Transport the coefficient identity to the integers, where the growth bound applies.
  rw [show f y * g x - 2 = ((c - 2 : ℤ) : R) by rw [h]; push_cast; ring, S_eval_intCast,
    S_eval_intCast] at key
  have key' : (S ℤ n).eval (c - 2) + (S ℤ (n - 1)).eval (c - 2) = 1 := by exact_mod_cast key
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have ht : (2 : ℤ) ≤ c - 2 := by linarith
  have h₁ := natCast_add_one_le_S_eval ht (m + 1)
  have h₂ := natCast_add_one_le_S_eval ht m
  push_cast at key' h₁
  rw [add_sub_cancel_right] at key'
  linarith [(Nat.cast_nonneg m : (0 : ℤ) ≤ m)]

end Pair

section SameVector

variable {x : M} {f g : Dual R M}

/-- The powers of a product of two reflections in the same vector are shears. -/
theorem Dual.reflection_mul_reflection_pow_apply_of_same (hf : f x = 2) (hg : g x = 2) (n : ℕ)
    (y : M) :
    ((reflection hf * reflection hg) ^ n) y = y + (n : R) • (g y - f y) • x := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ih]
    simp only [mul_apply_eq_comp, reflection_apply, map_sub, map_smul, hf, hg,
      smul_eq_mul, Nat.cast_succ]
    module

variable [IsAddTorsionFree R]

/-- **Two reflections in the same vector whose product has finite order are equal.** -/
theorem Dual.eq_of_isOfFinOrder_reflection_mul_reflection (hf : f x = 2) (hg : g x = 2)
    (h : IsOfFinOrder (reflection hf * reflection hg)) : f = g := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  ext y
  have hy := Dual.reflection_mul_reflection_pow_apply_of_same hf hg n y
  rw [hpow, FunLike.coe_one_eq_id, id_eq, left_eq_add] at hy
  -- Evaluating `f` turns `n • (g y - f y) • x = 0` into `(n * 2) • (g y - f y) = 0`.
  have h2 : (n * 2) • (g y - f y) = 0 := by
    simpa [hf, nsmul_eq_mul, mul_assoc, mul_comm] using congrArg f hy
  exact (sub_eq_zero.mp ((nsmul_eq_zero_iff_right (by positivity)).mp h2)).symm

/-- **A finite group contains at most one reflection in a given vector.** -/
theorem Dual.eq_of_reflection_mem (W : Subgroup (M ≃ₗ[R] M)) [Finite W] (hf : f x = 2)
    (hg : g x = 2) (hfW : reflection hf ∈ W) (hgW : reflection hg ∈ W) : f = g :=
  Dual.eq_of_isOfFinOrder_reflection_mul_reflection hf hg <|
    W.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨_, W.mul_mem hfW hgW⟩ : W))

/-- **Conjugating a reflection by a reflection, in a finite group.** Let a finite group `W` contain
the reflections in `x` and `y` with the linear forms `f` and `g`. If it also contains a reflection
in the image `y - f y • x` of `y` under the first one, then the linear form of that reflection is
`g - g x • f`. -/
theorem Dual.sub_smul_eq_of_reflection_mem {y : M} {h : Dual R M} (W : Subgroup (M ≃ₗ[R] M))
    [Finite W] (hf : f x = 2) (hg : g y = 2) (hh : h (reflection hf y) = 2)
    (hfW : reflection hf ∈ W) (hgW : reflection hg ∈ W) (hhW : reflection hh ∈ W) :
    g - g x • f = h := by
  have h2 : (g - g x • f) (reflection hf y) = 2 := by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, reflection_apply, map_sub, map_smul,
      smul_eq_mul, hf, hg]
    ring
  refine Dual.eq_of_reflection_mem W h2 hh ?_ hhW
  convert W.mul_mem (W.mul_mem hfW hgW) hfW using 1
  -- This is Mathlib's formula for the conjugate of a pre-reflection by a pre-reflection.
  ext z
  simpa only [mul_apply_eq_comp, reflection_apply, preReflection_apply, LinearMap.comp_apply,
    Dual.eval_apply] using LinearMap.congr_fun (preReflection_preReflection y g hf) z

end SameVector

section SameDual

variable {x y : M} {f g : Dual R M} [IsAddTorsionFree M]

/-- **Two reflections whose product has finite order are in the same vector**, if each linear form
takes the value `2` at both vectors, for example if the two linear forms are equal. Compare
`Module.Dual.eq_of_isOfFinOrder_reflection_mul_reflection`, for the linear forms of two reflections
in the same vector. -/
theorem eq_of_isOfFinOrder_reflection_mul_reflection (hf : f x = 2) (hg : g y = 2) (hgx : g x = 2)
    (hfy : f y = 2) (h : IsOfFinOrder (reflection hf * reflection hg)) : x = y := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have hfix : (reflection hf * reflection hg)^[n] y = y := by
    rw [← FunLike.coe_pow_eq_iterate, hpow, FunLike.coe_one_eq_id, id_eq]
  have h0 : n • (f y • x - (2 : R) • y) = 0 := left_eq_add.mp <|
    hfix.symm.trans (reflection_reflection_iterate hf hg (by rw [hfy, hgx]; norm_num) n)
  have h2 : (n * 2) • (x - y) = 0 := by
    simpa only [hfy, ← smul_sub, ofNat_smul_eq_nsmul, mul_nsmul'] using h0
  exact sub_eq_zero.mp ((nsmul_eq_zero_iff_right (by positivity)).mp h2)

/-- **Two reflections in a finite group are in the same vector**, if each linear form takes the
value `2` at both vectors, for example if the two linear forms are equal. So a finite group contains
at most one reflection with a given linear form. -/
theorem eq_of_reflection_mem (W : Subgroup (M ≃ₗ[R] M)) [Finite W] (hf : f x = 2) (hg : g y = 2)
    (hgx : g x = 2) (hfy : f y = 2) (hfW : reflection hf ∈ W) (hgW : reflection hg ∈ W) : x = y :=
  eq_of_isOfFinOrder_reflection_mul_reflection hf hg hgx hfy <|
    W.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨_, W.mul_mem hfW hgW⟩ : W))

end SameDual

section Multiplicative

/-- The automorphism of the group `Multiplicative M` attached to a reflection of `M` is the one
given by the formula for the reflection. -/
theorem mulAutMultiplicativeEquivIntLinearEquiv_symm_reflection_eq_iff {M : Type*} [AddCommGroup M]
    {x : M} {f : Dual ℤ M} (hf : f x = 2) {w : MulAut (Multiplicative M)} :
    (TauCeti.mulAutMultiplicativeEquivIntLinearEquiv M).symm (reflection hf) = w ↔
      ∀ y, (w (Multiplicative.ofAdd y)).toAdd = y - f y • x := by
  rw [MulEquiv.symm_apply_eq, LinearEquiv.ext_iff]
  simp only [TauCeti.mulAutMultiplicativeEquivIntLinearEquiv_apply_apply, reflection_apply, eq_comm]

end Multiplicative

section BilinForm

variable {K : Type u} {M : Type v} [Field K] [NeZero (2 : K)] [AddCommGroup M] [Module K M]
  {a : Dual K M} {c : M} {B : LinearMap.BilinForm K M}

/-- A reflection `x ↦ x - a x • c` along a vector `c` that is `B`-orthogonal to the hyperplane
`ker a` changes `B (x₀, ·)` by `-a x * a x₀ * B (c, c) / 2`. -/
theorem bilinForm_apply_reflection_right (hc : a c = 2) (horth : ∀ x, a x = 0 → B x c = 0)
    (x₀ x : M) : B x₀ (reflection hc x) = B x₀ x - a x * a x₀ * B c c / 2 := by
  have h : B x₀ c = a x₀ / 2 * B c c := by
    simpa [sub_eq_zero] using horth (x₀ - (a x₀ / 2) • c)
      (by simp [hc, div_mul_cancel₀ _ (two_ne_zero' K)])
  rw [reflection_apply, map_sub, map_smul, smul_eq_mul, h]
  ring

end BilinForm

end Module
