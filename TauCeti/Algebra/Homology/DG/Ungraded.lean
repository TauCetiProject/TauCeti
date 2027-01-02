/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.CharP.Two
public import TauCeti.Algebra.Homology.SquareZero
public import TauCeti.Algebra.Homology.DG.Twisted.Continuation
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic
import TauCeti.Algebra.Ring.NegOnePow

/-!
# Ungraded differential algebras and modules, and matrices over them

An **ungraded differential algebra** is an `R`-algebra `A` with an `R`-linear map `d` which
squares to zero and satisfies the Leibniz rule `d (a * b) = d a * b + a * d b` with no sign
(`TauCeti.IsUngradedDGAlgebra`). An **ungraded differential right module** over it is a right
`A`-module `M`, written as a module over `Aᵐᵒᵖ`, with a square-zero `R`-linear map `dM` such that
`dM (m * a) = dM m * a + m * d a` (`TauCeti.IsUngradedDGRightModule`).

These are the algebraic objects of bordered Heegaard Floer homology over `𝔽₂`, whose strands
algebras are graded by noncommutative groups rather than by `ℤ`. Tau Ceti's differential
graded algebras (`TauCeti.IsDGAlgebra`) are internally `ℤ`-graded with a differential of degree
one, so an ungraded differential does not fit them: placing an algebra in degree zero forces the
differential to vanish. Over a ring of characteristic two the Koszul signs of the graded theory
all disappear, which is why the ungraded Leibniz rule is the right one there: forgetting the
grading, the differential of a nonunital DG algebra is then an ungraded differential
(`TauCeti.IsNonUnitalDGAlgebra.isUngradedDGAlgebra`).

The differential acts on matrices over `A` entrywise, through `Matrix.map`, and satisfies the
Leibniz rule for matrix products (`TauCeti.IsUngradedDGAlgebra.map_mul_matrix`) and for the action
`TauCeti.continuationMap` of matrices on row vectors with entries in a right module
(`TauCeti.IsUngradedDGRightModule.map_continuationMap`). Matrices are how type `D` structures and
their morphisms are written in a basis.

The tensor product `A ⊗[R] B` of two algebras with ungraded differentials `d` and `d'` carries the
differential `d ⊗ 1 + 1 ⊗ d'` (`TauCeti.ungradedTensorDifferential`). It always satisfies the
Leibniz rule, and over a ring of characteristic two, where the Koszul sign of the graded tensor
product disappears, it also squares to zero (`TauCeti.IsUngradedDGAlgebra.tensorProduct`). This is
the algebra over which bordered Heegaard Floer homology writes its type `DD` bimodules.

The balanced tensor product `M ⊗_A N` of a right module `(M, dM)` and a left module `(N, dN)`
satisfying the ungraded Leibniz rules carries the differential
`d (m ⊗ n) = dM m ⊗ n + m ⊗ dN n` (`TauCeti.BalancedTensorProduct.ungradedDifferential`). The
two Leibniz rules are what make this formula balanced; its square is `dM² ⊗ 1 + 1 ⊗ dN²` plus
twice `dM ⊗ dN`, so it squares to zero over a ring of characteristic two. This is the
characteristic-two counterpart of the signed tensor differential of
`TauCeti.Algebra.Homology.DG.Module.TensorProduct.Differential`.

## Main definitions

* `TauCeti.IsUngradedDGAlgebra`: an ungraded differential on an algebra.
* `TauCeti.IsUngradedDGRightModule`: an ungraded differential on a right module.
* `TauCeti.ungradedTensorDifferential`: the differential `d ⊗ 1 + 1 ⊗ d'` of a tensor product.
* `TauCeti.BalancedTensorProduct.ungradedDifferential`: the tensor differential
  `dM ⊗ 1 + 1 ⊗ dN` on a balanced tensor product.

## Main results

* `TauCeti.IsUngradedDGAlgebra.op`: the opposite of an ungraded differential algebra is an ungraded
  differential algebra.
* `TauCeti.IsUngradedDGAlgebra.isUngradedDGRightModule`: an ungraded differential algebra is an
  ungraded differential right module over itself.
* `TauCeti.IsNonUnitalDGAlgebra.isUngradedDGAlgebra`: in characteristic two, the differential of a
  `ℤ`-graded nonunital DG algebra is an ungraded differential, and
  `TauCeti.IsDGRightModule.isUngradedDGRightModule`: so is that of a `ℤ`-graded DG right module.
* `TauCeti.IsUngradedDGRightModule.mappingCone`: in characteristic two, the mapping cone of an
  equivariant chain map of differential right modules is a differential right module.
* `TauCeti.IsUngradedDGAlgebra.map_mul_matrix`: `d (F * G) = d F * G + F * d G` for matrices.
* `TauCeti.IsUngradedDGRightModule.map_continuationMap`: `dM (φ ⬝ F) = dM φ ⬝ F + φ ⬝ d F`.
* `TauCeti.IsUngradedDGAlgebra.tensorProduct`: in characteristic two, the tensor product of
  ungraded differential algebras is an ungraded differential algebra.
* `Matrix.kroneckerTMul_map_ungradedTensorDifferential`: `d (F ⊗ₖₜ G) = d F ⊗ₖₜ G + F ⊗ₖₜ d' G`.
* `TauCeti.BalancedTensorProduct.ungradedDifferential_ungradedDifferential`: over a ring of
  characteristic two the tensor differential squares to zero.
* `TauCeti.BalancedTensorProduct.ungradedDifferential_comp_map`: tensoring equivariant maps
  which commute with the differentials commutes with the tensor differential.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bordered Heegaard Floer homology*, Mem. Amer.
  Math. Soc. **254** (2018), no. 1216, [arXiv:0810.0687](https://arxiv.org/abs/0810.0687),
  Chapter 2 (differential algebras and modules over `𝔽₂`).
* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), 525–724, [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), §2.2
  (type `DD` structures as type `D` structures over a tensor product of algebras).
-/

public section

open MulOpposite

namespace TauCeti

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- `d` is an **ungraded differential** on the `R`-algebra `A`: it squares to zero and satisfies
the Leibniz rule `d (a * b) = d a * b + a * d b`, with no sign. -/
structure IsUngradedDGAlgebra (d : A →ₗ[R] A) : Prop where
  /-- The Leibniz rule. -/
  map_mul (a b : A) : d (a * b) = d a * b + a * d b
  /-- The differential squares to zero. -/
  map_map (a : A) : d (d a) = 0

/-- **The opposite of an ungraded differential algebra**: if `d` is an ungraded differential on `A`,
then `op ∘ d ∘ unop` is one on `Aᵐᵒᵖ`. -/
theorem IsUngradedDGAlgebra.op {d : A →ₗ[R] A} (hd : IsUngradedDGAlgebra d) :
    IsUngradedDGAlgebra ((opLinearEquiv R).conj d) where
  map_mul a b := by
    simp [LinearEquiv.conj_apply_apply, hd.map_mul, add_comm]
  map_map a := by simp [LinearEquiv.conj_apply_apply, hd.map_map]

/-- `dM` is an **ungraded differential** on the right `A`-module `M` over the ungraded
differential `d` of `A`: it squares to zero and satisfies `dM (m * a) = dM m * a + m * d a`, the
right action being written `MulOpposite.op a • m`. -/
structure IsUngradedDGRightModule [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M]
    (d : A →ₗ[R] A) (dM : M →ₗ[R] M) : Prop where
  /-- The Leibniz rule for the right action. -/
  map_smul (a : A) (m : M) : dM (op a • m) = op a • dM m + op (d a) • m
  /-- The differential squares to zero. -/
  map_map (m : M) : dM (dM m) = 0

namespace IsUngradedDGAlgebra

/-- The zero map is a differential on any algebra. -/
@[simp]
theorem zero : IsUngradedDGAlgebra (0 : A →ₗ[R] A) := ⟨by simp, by simp⟩

variable {d : A →ₗ[R] A}

/-- The differential of an ungraded differential algebra kills the unit. -/
@[simp]
theorem map_one (hd : IsUngradedDGAlgebra d) : d 1 = 0 := by
  have h := hd.map_mul 1 1
  simp only [mul_one, one_mul] at h
  simpa using h

/-- The Leibniz rule of an ungraded differential algebra for its left action on itself:
`d (a • x) = a • d x + d a • x`. -/
theorem map_smul_left (hd : IsUngradedDGAlgebra d) (a x : A) : d (a • x) = a • d x + d a • x := by
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, hd.map_mul, add_comm]

/-- An ungraded differential algebra is an ungraded differential right module over itself. -/
theorem isUngradedDGRightModule (hd : IsUngradedDGAlgebra d) : IsUngradedDGRightModule d d where
  map_smul a b := by simp [hd.map_mul]
  map_map := hd.map_map

variable {m n o : Type*}

/-- **The Leibniz rule for matrices.** The entrywise differential of a product of matrices is
`d (F * G) = d F * G + F * d G`. -/
theorem map_mul_matrix [Fintype n] (hd : IsUngradedDGAlgebra d) (F : Matrix m n A)
    (G : Matrix n o A) :
    (F * G).map d = F.map d * G + F * G.map d := by
  ext x z
  simp [Matrix.mul_apply, hd.map_mul, Finset.sum_add_distrib]

/-- The entrywise differential of a matrix squares to zero. -/
theorem map_map_matrix (hd : IsUngradedDGAlgebra d) (F : Matrix m n A) :
    (F.map d).map d = 0 := by
  ext x y
  simp [hd.map_map]

end IsUngradedDGAlgebra

namespace IsNonUnitalDGAlgebra

variable {𝒜 : ℤ → Submodule R A} [SetLike.GradedMul 𝒜] [DirectSum.Decomposition 𝒜]
  {d : A →ₗ[R] A}

/-- **Forgetting the grading of a DG algebra in characteristic two.** Over a ring of
characteristic two, the differential of a `ℤ`-graded nonunital DG algebra is an ungraded
differential: the Koszul sign `(-1) ^ p` of the graded Leibniz rule `d (a * b) = d a * b +
(-1) ^ p a * d b`, for `a` of degree `p`, is `1`, and both sides of the ungraded Leibniz rule are
additive in `a`, which is a sum of homogeneous elements. -/
theorem isUngradedDGAlgebra [CharP R 2] (h : IsNonUnitalDGAlgebra 𝒜 d) :
    IsUngradedDGAlgebra d where
  map_mul a b := by
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | homogeneous a =>
      rw [h.leibniz a.property b,
        negOnePow_smul_eq_self_of_neg_one_eq_one (R := R) (CharTwo.neg_eq 1)]
    | add a a' ha ha' =>
      rw [add_mul, map_add, ha, ha', map_add, add_mul, add_mul]
      abel
  map_map := h.sq_zero

end IsNonUnitalDGAlgebra

namespace IsDGRightModule

variable [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d}
  {ℳ : ℤ → Submodule R M} [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ]
  [DirectSum.Decomposition ℳ] {dM : M →ₗ[R] M}

/-- **Forgetting the grading of a DG right module in characteristic two.** Over a ring of
characteristic two, the differential of a `ℤ`-graded DG right module is an ungraded differential
over the underlying ungraded differential algebra: the Koszul sign `(-1) ^ q` of the graded
Leibniz rule `dM (x * a) = dM x * a + (-1) ^ q x * d a`, for `x` of degree `q`, is `1`, and both
sides of the ungraded Leibniz rule are additive in `x`, which is a sum of homogeneous elements. -/
theorem isUngradedDGRightModule [CharP R 2] (hM : IsDGRightModule h ℳ dM) :
    IsUngradedDGRightModule d dM where
  map_smul a m := by
    induction m using DirectSum.Decomposition.inductionOn ℳ with
    | zero => simp
    | homogeneous m =>
      rw [hM.leibniz m.property a,
        negOnePow_smul_eq_self_of_neg_one_eq_one (R := R) (CharTwo.neg_eq 1)]
    | add m m' hm hm' =>
      rw [smul_add, map_add, hm, hm', map_add, smul_add, smul_add]
      abel
  map_map := hM.sq_zero

end IsDGRightModule


namespace IsUngradedDGRightModule

variable {R A M : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [SMulCommClass R Aᵐᵒᵖ M] {d : A →ₗ[R] A} {dM : M →ₗ[R] M} {m n : Type*}
  [Fintype m]

/-- **The Leibniz rule for the action of matrices.** Applying the differential to the row vector
`φ ⬝ F = continuationMap R M F φ` gives `dM φ ⬝ F + φ ⬝ d F`. -/
theorem map_continuationMap (hM : IsUngradedDGRightModule d dM) (φ : m → M) (F : Matrix m n A)
    (y : n) :
    dM (continuationMap R M F φ y) =
      continuationMap R M F (fun x => dM (φ x)) y + continuationMap R M (F.map d) φ y := by
  simp [continuationMap_apply (R := R) (M := M) F,
    continuationMap_apply (R := R) (M := M) (F.map d), hM.map_smul, Finset.sum_add_distrib]

end IsUngradedDGRightModule

namespace IsUngradedDGRightModule

variable {R A M M' : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [Module Aᵐᵒᵖ M] [AddCommGroup M'] [Module R M'] [Module Aᵐᵒᵖ M'] {d : A →ₗ[R] A}
  {dM : M →ₗ[R] M} {dM' : M' →ₗ[R] M'}

/-- The differential of a differential right module squares to zero, as an equation of linear
maps. -/
theorem comp_self_eq_zero (hM : IsUngradedDGRightModule d dM) : dM ∘ₗ dM = 0 :=
  LinearMap.ext hM.map_map

/-- **The mapping cone of a map of differential right modules.** Over a ring of characteristic
two, an equivariant map `f : M → M'` commuting with the differentials has a mapping cone
`(m, m') ↦ (-dM m, f m + dM' m')` (`LinearMap.mappingCone`), which is a differential on the right
module `M × M'`. It is acyclic exactly when `f` induces a bijection on homology
(`LinearMap.ker_le_range_mappingCone_iff`). -/
theorem mappingCone [CharP R 2] (hM : IsUngradedDGRightModule d dM)
    (hM' : IsUngradedDGRightModule d dM') (f : M →ₗ[R] M')
    (hf : ∀ (a : A) m, f (op a • m) = op a • f m) (hfd : f ∘ₗ dM = dM' ∘ₗ f) :
    IsUngradedDGRightModule d (LinearMap.mappingCone dM dM' f) where
  map_smul a m := by
    -- The sign of `-dM` is invisible in characteristic two.
    refine Prod.ext ?_ ?_ <;>
      simp only [LinearMap.mappingCone_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
        Prod.snd_add, hM.map_smul, hM'.map_smul, hf, smul_add, neg_eq_self_of_charTwo R,
        add_assoc]
  map_map m :=
    congr($(LinearMap.mappingCone_comp_self f hM.comp_self_eq_zero hM'.comp_self_eq_zero hfd) m)

end IsUngradedDGRightModule

/-! ### Tensor products -/

section TensorProduct

open scoped TensorProduct

variable {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [AddCommMonoid B]
  [Module R B]

/-- The map `d ⊗ 1 + 1 ⊗ d'` on the tensor product `A ⊗[R] B` of two modules with linear
endomorphisms `d` and `d'`, with no Koszul sign. For algebras with differentials it satisfies the
Leibniz rule (`TauCeti.ungradedTensorDifferential_mul`), and in characteristic two it is an
ungraded differential (`TauCeti.IsUngradedDGAlgebra.tensorProduct`). -/
noncomputable def ungradedTensorDifferential (d : A →ₗ[R] A) (d' : B →ₗ[R] B) :
    A ⊗[R] B →ₗ[R] A ⊗[R] B :=
  TensorProduct.map d LinearMap.id + TensorProduct.map LinearMap.id d'

@[simp]
theorem ungradedTensorDifferential_tmul (d : A →ₗ[R] A) (d' : B →ₗ[R] B) (a : A) (b : B) :
    ungradedTensorDifferential d d' (a ⊗ₜ b) = d a ⊗ₜ b + a ⊗ₜ d' b := by
  simp [ungradedTensorDifferential]

/-- `d ⊗ 1 + 1 ⊗ d'` vanishes on a pure tensor of cycles of `d` and `d'`. -/
theorem ungradedTensorDifferential_tmul_eq_zero {d : A →ₗ[R] A} {d' : B →ₗ[R] B} {a : A} {b : B}
    (ha : d a = 0) (hb : d' b = 0) : ungradedTensorDifferential d d' (a ⊗ₜ b) = 0 := by
  rw [ungradedTensorDifferential_tmul, ha, hb, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
    add_zero]

end TensorProduct

section TensorProductAlgebra

open scoped TensorProduct

variable {R A B : Type*} [CommRing R] [Ring A] [Algebra R A] [Ring B] [Algebra R B]

/-- **The Leibniz rule on a tensor product.** If `d` and `d'` satisfy the ungraded Leibniz rule,
then so does `d ⊗ 1 + 1 ⊗ d'`; no hypothesis on the characteristic is needed. -/
theorem ungradedTensorDifferential_mul {d : A →ₗ[R] A} {d' : B →ₗ[R] B}
    (hd : ∀ a a', d (a * a') = d a * a' + a * d a')
    (hd' : ∀ b b', d' (b * b') = d' b * b' + b * d' b') (x y : A ⊗[R] B) :
    ungradedTensorDifferential d d' (x * y) =
      ungradedTensorDifferential d d' x * y + x * ungradedTensorDifferential d d' y := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' =>
    simp only [add_mul, map_add, hx, hx']
    abel
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' =>
      simp only [mul_add, map_add, hy, hy']
      abel
    | tmul a' b' =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, ungradedTensorDifferential_tmul, hd, hd',
        add_mul, mul_add, TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel

/-- **The tensor product of ungraded differential algebras.** Over a ring of characteristic two,
`d ⊗ 1 + 1 ⊗ d'` is an ungraded differential on `A ⊗[R] B`. Its square is `2 (d ⊗ d')`, which is
why the characteristic matters. -/
theorem IsUngradedDGAlgebra.tensorProduct [CharP R 2] {d : A →ₗ[R] A} {d' : B →ₗ[R] B}
    (hd : IsUngradedDGAlgebra d) (hd' : IsUngradedDGAlgebra d') :
    IsUngradedDGAlgebra (ungradedTensorDifferential d d') where
  map_mul := ungradedTensorDifferential_mul hd.map_mul hd'.map_mul
  map_map x := by
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' => simp only [map_add, hx, hx', add_zero]
    | tmul a b =>
      simp only [ungradedTensorDifferential_tmul, map_add, hd.map_map, hd'.map_map,
        TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add, add_zero]
      exact add_self_eq_zero_of_charTwo R _

end TensorProductAlgebra

namespace BalancedTensorProduct

/-! ### The tensor differential -/

variable {R A M N : Type*} [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [AddCommGroup N] [Module R N] [Module A N]
  {d : A →ₗ[R] A} {dM : M →ₗ[R] M} {dN : N →ₗ[R] N}
  (hM : ∀ (a : A) (m : M), dM (op a • m) = op a • dM m + op (d a) • m)
  (hN : ∀ (a : A) (n : N), dN (a • n) = d a • n + a • dN n)

/-- The **tensor differential** `d (m ⊗ n) = dM m ⊗ n + m ⊗ dN n` on the balanced tensor product
`M ⊗_A N` of a right module and a left module whose differentials obey the ungraded Leibniz
rules `dM (m * a) = dM m * a + m * d a` and `dN (a * n) = d a * n + a * dN n`. These rules make
the formula balanced; no square law is needed to define it. -/
noncomputable def ungradedDifferential : Module.End R (BalancedTensorProduct R A M N) :=
  lift ((mk R A).comp dM + (mk R A).compl₂ dN) fun a m n => by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.compl₂_apply, mk_apply, hM,
      hN, add_tmul, tmul_add, balance]
    abel

@[simp]
theorem ungradedDifferential_tmul (m : M) (n : N) :
    ungradedDifferential hM hN (tmul R A m n) = tmul R A (dM m) n + tmul R A m (dN n) := by
  simp [ungradedDifferential]

/-- **The tensor differential squares to zero** over a ring of characteristic two, when `dM` and
`dN` do: the two mixed terms `dM m ⊗ dN n` cancel. -/
@[simp]
theorem ungradedDifferential_ungradedDifferential [CharP R 2] (hM₂ : ∀ m, dM (dM m) = 0)
    (hN₂ : ∀ n, dN (dN n) = 0) (z : BalancedTensorProduct R A M N) :
    ungradedDifferential hM hN (ungradedDifferential hM hN z) = 0 := by
  induction z using induction_on with
  | ht m n =>
    simp only [ungradedDifferential_tmul, map_add, hM₂, hN₂, zero_tmul, tmul_zero, zero_add,
      add_zero]
    exact add_self_eq_zero_of_charTwo R _
  | ha x y hx hy => simp only [map_add, hx, hy, add_zero]

/-- The tensor differential squares to zero, as an equation of linear maps. -/
theorem ungradedDifferential_comp_self [CharP R 2] (hM₂ : ∀ m, dM (dM m) = 0)
    (hN₂ : ∀ n, dN (dN n) = 0) :
    ungradedDifferential hM hN ∘ₗ ungradedDifferential hM hN = 0 :=
  LinearMap.ext (ungradedDifferential_ungradedDifferential hM hN hM₂ hN₂)

variable {M' N' : Type*} [AddCommGroup M'] [Module R M'] [Module Aᵐᵒᵖ M'] [AddCommGroup N']
  [Module R N'] [Module A N'] {dM' : M' →ₗ[R] M'} {dN' : N' →ₗ[R] N'}
  (hM' : ∀ (a : A) (m : M'), dM' (op a • m) = op a • dM' m + op (d a) • m)
  (hN' : ∀ (a : A) (n : N'), dN' (a • n) = d a • n + a • dN' n)

/-- **Naturality**: tensoring equivariant maps `f`, `g` which commute with the differentials
commutes with the tensor differentials. -/
theorem ungradedDifferential_comp_map (f : M →ₗ[R] M') (g : N →ₗ[R] N')
    (hf : ∀ (a : A) m, f (op a • m) = op a • f m) (hg : ∀ (a : A) n, g (a • n) = a • g n)
    (hfd : dM' ∘ₗ f = f ∘ₗ dM) (hgd : dN' ∘ₗ g = g ∘ₗ dN) :
    ungradedDifferential hM' hN' ∘ₗ map f g hf hg = map f g hf hg ∘ₗ ungradedDifferential hM hN :=
  hom_ext fun m n => by
    simp only [LinearMap.comp_apply, map_tmul, ungradedDifferential_tmul, map_add,
      ← LinearMap.comp_apply dM' f, ← LinearMap.comp_apply dN' g, hfd, hgd]

end BalancedTensorProduct

end TauCeti

namespace Matrix

open scoped Kronecker TensorProduct

variable {R A B : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [AddCommMonoid B]
  [Module R B]

/-- **The Leibniz rule for Kronecker products.** The entrywise differential `d ⊗ 1 + 1 ⊗ d'` of
the Kronecker product `F ⊗ₖₜ G` of matrices over `A` and over `B` is `d F ⊗ₖₜ G + F ⊗ₖₜ d' G`. -/
@[simp]
theorem kroneckerTMul_map_ungradedTensorDifferential {l m n p : Type*} {d : A →ₗ[R] A}
    {d' : B →ₗ[R] B} (F : Matrix l m A) (G : Matrix n p B) :
    (F ⊗ₖₜ[R] G).map (TauCeti.ungradedTensorDifferential d d') =
      F.map d ⊗ₖₜ[R] G + F ⊗ₖₜ[R] G.map d' := by
  ext ⟨i, k⟩ ⟨j, o⟩
  simp

end Matrix
