/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Transvection.Multitwist
public import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
public import TauCeti.LinearAlgebra.Matrix.CyclicLaplacian
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Multitwists along the adjacent differences of a cyclic family

Let `B` be an alternating form on a module `M` over a commutative ring `R`, and let
`a : ℤ/m → M` be a family whose *adjacent differences* `δ_i = a_i - a_{i+1}` are pairwise
orthogonal, as they are when `a` spans an isotropic submodule
(`LinearMap.BilinForm.pairwise_apply_sub_apply_add_one_eq_zero`). The multitwist along the `δ_i`
with all multiplicities equal to `c` is `T x = x + c ∑_i B(x, δ_i) δ_i`. Collecting the
coefficient of each `a_i` turns this sum into the cyclic Laplacian `L = 2 - u - u⁻¹` applied to
the vector of pairings `f_j = B(x, a_j)`:

```text
T x = x + c ∑_i (L f)_i a_i,      (L f)_i = 2 f_i - f_{i-1} - f_{i+1}
```

(`LinearMap.BilinForm.IsAlt.multitwist_apply_sub_apply_add_one_apply`). In particular `T` fixes
every vector orthogonal to all `a_j`, and so every `a_j` when `a` is isotropic.

Now let `e` be a basis of `M` indexed by `ℤ/m ⊕ ℤ/m` in which `B` has the standard symplectic Gram
matrix `Matrix.J`, with `a_i = e (inl i)` and `b_i = e (inr i)`, so `B(b_i, a_j) = δ_{ij}` and `B`
is alternating (`LinearMap.BilinForm.isAlt_of_toMatrix_eq_J`). The adjacent differences of either
half of `e` are then pairwise orthogonal
(`LinearMap.BilinForm.pairwise_apply_sub_apply_add_one_eq_zero_inl` and
`LinearMap.BilinForm.pairwise_apply_sub_apply_add_one_eq_zero_inr`), so the two multitwists below
are defined from the Gram matrix alone. The multitwist along the differences `a_i - a_{i+1}` with
multiplicity `c` fixes each `a_j` and sends `b_j` to `b_j + c (2 a_j - a_{j-1} - a_{j+1})`; the
multitwist along the differences `b_i - b_{i+1}` with multiplicity `d` fixes each `b_j` and sends
`a_j` to `a_j - d (2 b_j - b_{j-1} - b_{j+1})`. So their matrices in `e` are the block unipotents

```text
[[1, c L], [0, 1]]   and   [[1, 0], [-d L, 1]]
```

(`LinearMap.BilinForm.toMatrix_multitwist_apply_sub_apply_add_one_inl` and
`LinearMap.BilinForm.toMatrix_multitwist_apply_sub_apply_add_one_inr`). Writing `T_a` and `T_b`
for these two multitwists, the word `T_a T_bᵏ` has the corresponding word
`[[1, c L], [0, 1]] [[1, 0], [-d L, 1]]ᵏ` in these blocks as its matrix
(`LinearMap.BilinForm.toMatrix_multitwist_apply_sub_apply_add_one_inl_mul_inr_pow`).

This is the linear algebra that turns Picard–Lefschetz into the common-basis form of the two
monodromies of a cyclic cover of degree `m` of an elliptic curve with two branch points. Its
first homology has an integral symplectic basis `(a_i, b_i)_{i ∈ ℤ/m}` on which the deck
generator acts by `i ↦ i + 1`. At each of two nodal degenerations the vanishing cycles are the
adjacent differences of the `a_i`, respectively of the `b_i`, each node has smoothing order one,
and the local monodromy is the multitwist along the vanishing cycles with multiplicity a common
sign. The block unipotents above are then the two monodromies in one basis.

## References

* OpenAI, *Modularity of elliptic curves over imaginary quadratic fields*, preprint dated
  4 October 2026, Lemma 4.4 and Theorem 4.5.
-/

public section

open Matrix TauCeti

namespace LinearMap.BilinForm

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : LinearMap.BilinForm R M}
  {m : ℕ}

/-- The adjacent differences `a i - a (i + 1)` of a family spanning an isotropic submodule are
pairwise orthogonal. -/
theorem pairwise_apply_sub_apply_add_one_eq_zero {a : ZMod m → M}
    (ha : ∀ i j, B (a i) (a j) = 0) :
    Pairwise fun i j ↦ B (a i - a (i + 1)) (a j - a (j + 1)) = 0 :=
  fun i j _ ↦ by simp only [map_sub, LinearMap.sub_apply, ha, sub_zero]

namespace IsAlt

variable (hB : B.IsAlt) [NeZero m]

/-- **The multitwist along adjacent differences is the cyclic Laplacian**: the multitwist along
the differences `a i - a (i + 1)`, with all multiplicities `c`, sends `x` to
`x + c ∑_i (L f)_i a_i`, where `L` is the cyclic Laplacian and `f_j = B x (a j)`. -/
theorem multitwist_apply_sub_apply_add_one_apply {a : ZMod m → M}
    (hu : Pairwise fun i j ↦ B (a i - a (i + 1)) (a j - a (j + 1)) = 0) (c : R) (x : M) :
    (hB.multitwist (fun i ↦ a i - a (i + 1)) hu fun _ ↦ c).val x =
      x + c • ∑ i, (cyclicLaplacian m R *ᵥ fun j ↦ B x (a j)) i • a i := by
  rw [hB.multitwist_apply]
  congr 1
  -- Shifting the index moves the coefficient of `a (i + 1)` onto `a i`.
  have hshift : ∑ i, (c * (B x (a i) - B x (a (i + 1)))) • a (i + 1) =
      ∑ i, (c * (B x (a (i - 1)) - B x (a i))) • a i :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i ↦ by simp
  simp only [map_sub, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul,
    cyclicLaplacian_mulVec_apply]
  rw [hshift, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← sub_smul]; congr 1; ring

/-- The multitwist along the adjacent differences of `a` fixes every vector orthogonal to all
`a j`. -/
theorem multitwist_apply_sub_apply_add_one_apply_eq_self {a : ZMod m → M}
    (hu : Pairwise fun i j ↦ B (a i - a (i + 1)) (a j - a (j + 1)) = 0) (c : R) {x : M}
    (hx : ∀ j, B x (a j) = 0) :
    (hB.multitwist (fun i ↦ a i - a (i + 1)) hu fun _ ↦ c).val x = x := by
  rw [hB.multitwist_apply_sub_apply_add_one_apply, show (fun j ↦ B x (a j)) = 0 from funext hx,
    mulVec_zero]
  simp

/-- If `B x (a j)` is `r` for `j = k` and `0` otherwise, the multitwist along the adjacent
differences of `a` sends `x` to `x + c r ∑_i L i k a_i`, that is, to
`x + c r (2 a_k - a_{k-1} - a_{k+1})`. -/
theorem multitwist_apply_sub_apply_add_one_apply_of_apply_eq_single {a : ZMod m → M}
    (hu : Pairwise fun i j ↦ B (a i - a (i + 1)) (a j - a (j + 1)) = 0) (c : R) {x : M}
    {k : ZMod m} {r : R} (hx : ∀ j, B x (a j) = (Pi.single k r : ZMod m → R) j) :
    (hB.multitwist (fun i ↦ a i - a (i + 1)) hu fun _ ↦ c).val x =
      x + (c * r) • ∑ i, cyclicLaplacian m R i k • a i := by
  rw [hB.multitwist_apply_sub_apply_add_one_apply, Finset.smul_sum, Finset.smul_sum]
  refine congrArg (x + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [show (fun j ↦ B x (a j)) = Pi.single k r from funext hx, mulVec_single]
  simp only [Pi.smul_apply, col_apply, op_smul_eq_smul, smul_eq_mul, smul_smul]
  congr 1
  ring

end IsAlt

section Basis

variable [NeZero m] {e : Module.Basis (ZMod m ⊕ ZMod m) R M} (he : B.toMatrix e = J (ZMod m) R)

include he in
/-- If `B` has Gram matrix `J` in the basis `e`, the adjacent differences
`e (inl i) - e (inl (i + 1))` of the first half of `e` are pairwise orthogonal. -/
theorem pairwise_apply_sub_apply_add_one_eq_zero_inl :
    Pairwise fun i j ↦ B (e (.inl i) - e (.inl (i + 1))) (e (.inl j) - e (.inl (j + 1))) = 0 :=
  pairwise_apply_sub_apply_add_one_eq_zero (coordinate_pairings_of_toMatrix_eq_J he).1

include he in
/-- If `B` has Gram matrix `J` in the basis `e`, the adjacent differences
`e (inr i) - e (inr (i + 1))` of the second half of `e` are pairwise orthogonal. -/
theorem pairwise_apply_sub_apply_add_one_eq_zero_inr :
    Pairwise fun i j ↦ B (e (.inr i) - e (.inr (i + 1))) (e (.inr j) - e (.inr (j + 1))) = 0 :=
  pairwise_apply_sub_apply_add_one_eq_zero fun i j ↦ by simp [← toMatrix_apply, he, J]

/-- **The multitwist along the differences of the first half of a symplectic basis**: if `B` has
Gram matrix `J` in the basis `e`, the multitwist along the differences
`e (inl i) - e (inl (i + 1))`, with all multiplicities `c`, has matrix `[[1, c L], [0, 1]]` in `e`,
for `L` the cyclic Laplacian. -/
theorem toMatrix_multitwist_apply_sub_apply_add_one_inl (c : R) :
    LinearMap.toMatrix e e ((isAlt_of_toMatrix_eq_J he).multitwist
        (fun i ↦ e (.inl i) - e (.inl (i + 1)))
        (pairwise_apply_sub_apply_add_one_eq_zero_inl he) fun _ ↦ c).val.toLinearMap =
      fromBlocks 1 (c • cyclicLaplacian m R) 0 1 := by
  classical
  have hB := isAlt_of_toMatrix_eq_J he
  have hu := pairwise_apply_sub_apply_add_one_eq_zero_inl he
  refine (LinearMap.toMatrix_eq_fromBlocks_iff e e _ _ _ _ _).2 ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [LinearEquiv.coe_toLinearMap,
      hB.multitwist_apply_sub_apply_add_one_apply_eq_self hu c fun j ↦ by
        simp [← toMatrix_apply, he, J]]
    simp [Matrix.one_apply]
  · rw [LinearEquiv.coe_toLinearMap,
      hB.multitwist_apply_sub_apply_add_one_apply_of_apply_eq_single hu c (k := k) (r := 1)
        fun j ↦ by simp [← toMatrix_apply, he, J, Matrix.one_apply, Pi.single_apply, eq_comm]]
    simp [Matrix.one_apply, Finset.smul_sum, smul_smul, add_comm]

/-- **The multitwist along the differences of the second half of a symplectic basis**: if `B` has
Gram matrix `J` in the basis `e`, the multitwist along the differences
`e (inr i) - e (inr (i + 1))`, with all multiplicities `d`, has matrix `[[1, 0], [-d L, 1]]` in
`e`, for `L` the cyclic Laplacian. -/
theorem toMatrix_multitwist_apply_sub_apply_add_one_inr (d : R) :
    LinearMap.toMatrix e e ((isAlt_of_toMatrix_eq_J he).multitwist
        (fun i ↦ e (.inr i) - e (.inr (i + 1)))
        (pairwise_apply_sub_apply_add_one_eq_zero_inr he) fun _ ↦ d).val.toLinearMap =
      fromBlocks 1 0 (-d • cyclicLaplacian m R) 1 := by
  classical
  have hB := isAlt_of_toMatrix_eq_J he
  have hu := pairwise_apply_sub_apply_add_one_eq_zero_inr he
  refine (LinearMap.toMatrix_eq_fromBlocks_iff e e _ _ _ _ _).2 ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [LinearEquiv.coe_toLinearMap,
      hB.multitwist_apply_sub_apply_add_one_apply_of_apply_eq_single hu d (k := k) (r := -1)
        fun j ↦ by
          simp only [← toMatrix_apply, he, J, fromBlocks_apply₁₂, Pi.single_apply,
            eq_comm (a := j)]
          split_ifs with h <;> simp [h]]
    simp [Matrix.one_apply, Finset.smul_sum, smul_smul]
  · rw [LinearEquiv.coe_toLinearMap,
      hB.multitwist_apply_sub_apply_add_one_apply_eq_self hu d fun j ↦ by
        simp [← toMatrix_apply, he, J]]
    simp [Matrix.one_apply]

/-- **The two multitwists of a symplectic basis in one matrix form**: if `B` has Gram matrix `J`
in the basis `e`, let `T_a` be the multitwist along the differences `e (inl i) - e (inl (i + 1))`
with multiplicities `c`, and `T_b` the multitwist along the differences
`e (inr i) - e (inr (i + 1))` with multiplicities `d`. Then `T_a T_bᵏ` has matrix
`[[1, c L], [0, 1]] [[1, 0], [-d L, 1]]ᵏ` in `e`, for `L` the cyclic Laplacian. -/
theorem toMatrix_multitwist_apply_sub_apply_add_one_inl_mul_inr_pow (c d : R) (k : ℕ) :
    LinearMap.toMatrix e e
        ((isAlt_of_toMatrix_eq_J he).multitwist (fun i ↦ e (.inl i) - e (.inl (i + 1)))
            (pairwise_apply_sub_apply_add_one_eq_zero_inl he) (fun _ ↦ c) *
          (isAlt_of_toMatrix_eq_J he).multitwist (fun i ↦ e (.inr i) - e (.inr (i + 1)))
            (pairwise_apply_sub_apply_add_one_eq_zero_inr he) (fun _ ↦ d) ^ k
          ).val.toLinearMap =
      fromBlocks 1 (c • cyclicLaplacian m R) 0 1 *
        fromBlocks 1 0 (-d • cyclicLaplacian m R) 1 ^ k := by
  -- Passing from an isometry to its underlying linear map is a monoid homomorphism.
  let φ : B.isometryGroup →* Module.End R M :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp B.isometryGroup.subtype
  have hφ (g : B.isometryGroup) : g.val.toLinearMap = φ g := by
    simp only [φ, MonoidHom.comp_apply, Subgroup.coe_subtype,
      LinearEquiv.automorphismGroup.toLinearMapMonoidHom_apply]
  rw [hφ, map_mul, map_pow, LinearMap.toMatrix_mul, ← LinearMap.toMatrix_pow, ← hφ, ← hφ,
    toMatrix_multitwist_apply_sub_apply_add_one_inl he,
    toMatrix_multitwist_apply_sub_apply_add_one_inr he]

end Basis

end LinearMap.BilinForm
