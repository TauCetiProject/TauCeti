/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.LinearAlgebra.Matrix.Charpoly.Resultant
import TauCeti.LinearAlgebra.Matrix.Idempotent.Conjugacy

/-!
# A coprime factorisation of the characteristic polynomial

Let `f` be an endomorphism of a finite-dimensional vector space `V` over a field `K` whose
characteristic polynomial is a product `A * B` of coprime polynomials. Then `V` is the direct sum
of the kernels of `A(f)` and `B(f)`, and the restriction of `f` to the kernel of `A(f)` has
characteristic polynomial `A` up to a unit, so this kernel has dimension `deg A`. For a Bézout
relation `u * A + v * B = 1`, the polynomial `v * B` evaluated at `f` is the projection onto the
kernel of `A(f)` along the kernel of `B(f)`. No hypothesis on the characteristic of `K` is needed.

For a square matrix `y` with characteristic polynomial `A * B`, the idempotent `(v * B)(y)`
therefore has rank `deg A`. Two idempotent matrices of the same rank over a field are conjugate,
so `(v * B)(y)` is conjugate to the diagonal projector onto any set of `deg A` coordinates.

The key input is that `p(f)` is invertible exactly when `p` is coprime to the characteristic
polynomial of `f` (`LinearMap.isUnit_aeval_iff_isCoprime_charpoly`, for a finite free module over
any commutative ring). This follows by expressing the determinant of `p(f)` as the resultant
of the characteristic polynomial and `p`, which is a unit exactly when they are coprime. The kernel
decomposition and the projection hold for any endomorphism of a module over a commutative semiring
killed by `A * B` (`Module.End.isCompl_ker_aeval_of_isCoprime` and
`Module.End.range_aeval_mul_eq_ker_aeval` in `TauCeti.LinearAlgebra.End.Aeval`), and the
conjugacy of idempotents of equal rank is `Matrix.exists_semiconjBy_of_isIdempotentElem` in
`TauCeti.LinearAlgebra.Matrix.Idempotent.Conjugacy`.

This is the linear algebra behind the slice of block diagonal elements used to show that
invariant distributions supported on elements whose characteristic polynomial has two coprime
factors vanish on test functions that are cuspidal at a split place (the simple trace formula,
after Deligne and Kazhdan). The statements `Polynomial.isIdempotentElem_aeval_mul_of_add_eq_one`,
`Matrix.rank_aeval_mul_of_charpoly_eq_mul` and `Matrix.exists_semiconjBy_diagonal_aeval_mul`
correspond to `New.isIdempotentElem_aeval_of_charpoly_eq`, `New.rank_aeval_eq_natDegree` and the
conjugation step of `New.isSlice_blockLocus` in `src/Lib/Adelic/TraceFormula/CoprimeFactors.lean`
of grh-lean (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026 Anthropic, PBC),
where the rank is computed from traces over an algebraic closure in characteristic zero. Here it is
computed as the dimension of a kernel, over any field.

## Main results

* `Matrix.isUnit_aeval_iff_isCoprime_charpoly`, `LinearMap.isUnit_aeval_iff_isCoprime_charpoly`:
  `p(f)` is invertible if and only if `p` is coprime to the characteristic polynomial of `f`.
* `Module.End.eq_zero_of_comp_eq_of_isCoprime_charpoly`: a linear map intertwining two
  endomorphisms with coprime characteristic polynomials is zero.
* `LinearMap.dvd_minpoly_of_irreducible_of_dvd_charpoly`: the irreducible factors of the
  characteristic polynomial of `f` divide its minimal polynomial.
* `LinearMap.aeval_minpoly_eq_zero_of_aeval_charpoly_eq_zero`: the roots of the characteristic
  polynomial of `f` in a field extension are roots of its minimal polynomial.
* `LinearMap.associated_charpoly_restrict_ker_aeval`,
  `LinearMap.charpoly_restrict_ker_aeval`: if the characteristic polynomial of `f` is `A * B`
  with `A`, `B` coprime, the restriction of `f` to the kernel of `A(f)` has characteristic
  polynomial associated to `A`, and equal to `A` when `A` is monic.
* `LinearMap.finrank_ker_aeval_of_charpoly_eq_mul`: that kernel has dimension `deg A`.
* `Matrix.rank_aeval_mul_of_charpoly_eq_mul`: for a matrix `y` with characteristic polynomial
  `A * B`, the idempotent `(v * B)(y)` has rank `deg A`.
* `Matrix.exists_semiconjBy_diagonal_aeval_mul`: `(v * B)(y)` is conjugate to the diagonal
  projector onto any set of `deg A` coordinates.
-/

public section

open Polynomial Module

/-! ### Invertible values of polynomials and coprimality -/

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- `p(M)` is invertible if and only if `p` is coprime to the characteristic polynomial of `M`. -/
theorem isUnit_aeval_iff_isCoprime_charpoly {M : Matrix n n R} {p : R[X]} :
    IsUnit (aeval M p) ↔ IsCoprime M.charpoly p := by
  by_cases hR : Subsingleton R
  · let := hR
    exact iff_of_true (isUnit_of_subsingleton _) ⟨0, 0, Subsingleton.elim _ _⟩
  have : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_aeval_eq_resultant M p le_rfl,
    ← Matrix.charpoly_natDegree_eq_dim M]
  exact Polynomial.isUnit_resultant_iff_isCoprime M.charpoly_monic

end Matrix

namespace LinearMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M]

/-- `p(f)` is invertible if and only if `p` is coprime to the characteristic polynomial of `f`. -/
theorem isUnit_aeval_iff_isCoprime_charpoly {f : Module.End R M} {p : R[X]} :
    IsUnit (aeval f p) ↔ IsCoprime f.charpoly p := by
  refine ⟨fun hp ↦ ?_, isUnit_aeval_of_isCoprime (aeval_self_charpoly f)⟩
  let b := Module.Free.chooseBasis R M
  rw [← f.charpoly_toMatrix b]
  refine Matrix.isUnit_aeval_iff_isCoprime_charpoly.1 ?_
  have hb : toMatrix b b f = toMatrixAlgEquiv b f := by
    ext i j
    rw [toMatrix_apply, toMatrixAlgEquiv_apply]
  rw [hb, aeval_algEquiv, AlgHom.comp_apply]
  exact hp.map (toMatrixAlgEquiv b)

/-- A linear map intertwining two endomorphisms of finite free modules with coprime
characteristic polynomials is zero. Over a field, coprimality means that the two endomorphisms
have no common characteristic root in an algebraic closure. -/
theorem _root_.Module.End.eq_zero_of_comp_eq_of_isCoprime_charpoly {M₂ : Type*} [AddCommGroup M₂]
    [Module R M₂] [Module.Free R M₂] [Module.Finite R M₂] {f : M →ₗ[R] M₂}
    {g : Module.End R M} {g₂ : Module.End R M₂} (h : g₂ ∘ₗ f = f ∘ₗ g)
    (hc : IsCoprime g.charpoly g₂.charpoly) : f = 0 := by
  have hu := (Module.End.isUnit_iff _).1 <|
    isUnit_aeval_of_isCoprime (aeval_self_charpoly g₂) hc.symm
  have hf : (aeval g₂ g.charpoly) ∘ₗ f = 0 := by
    rw [Module.End.aeval_comp_of_comp_eq h, aeval_self_charpoly, LinearMap.comp_zero]
  ext x
  exact hu.1 (by simpa using LinearMap.congr_fun hf x)

end LinearMap

namespace LinearMap

variable {K V L : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Field L]
  [Algebra K L]

/-- **Irreducible factors of the characteristic polynomial divide the minimal polynomial.** -/
theorem dvd_minpoly_of_irreducible_of_dvd_charpoly {f : Module.End K V} {q : K[X]}
    (hq : Irreducible q) (h : q ∣ f.charpoly) : q ∣ minpoly K f := by
  -- `q(f)` is not invertible, so `q` is not coprime to the minimal polynomial of `f`.
  have hcop : ¬IsCoprime q (minpoly K f) := fun hc ↦
    hq.not_isUnit ((isUnit_aeval_iff_isCoprime_charpoly.1
      (isUnit_aeval_of_isCoprime (minpoly.aeval K f) hc.symm)).symm.isUnit_of_dvd' dvd_rfl h)
  exact (hq.coprime_iff_not_dvd).not_left.1 hcop

/-- **Every root of the characteristic polynomial is a root of the minimal polynomial.** If `z`
lies in a field extension `L` of `K` and is a root of the characteristic polynomial of `f`, then
it is a root of the minimal polynomial of `f`. -/
theorem aeval_minpoly_eq_zero_of_aeval_charpoly_eq_zero {f : Module.End K V} {z : L}
    (h : aeval z f.charpoly = 0) : aeval z (minpoly K f) = 0 := by
  have hz : IsIntegral K z := ⟨f.charpoly, f.charpoly_monic, by rwa [← aeval_def]⟩
  -- The minimal polynomial of `z` is an irreducible factor of the characteristic polynomial.
  exact aeval_eq_zero_of_dvd_aeval_eq_zero
    (dvd_minpoly_of_irreducible_of_dvd_charpoly (minpoly.irreducible hz) (minpoly.dvd K z h))
    (minpoly.aeval K z)

end LinearMap

/-! ### The characteristic polynomial on the kernel of a coprime factor -/

namespace LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {f : Module.End K V} {A B : K[X]}

/-- If `A` and `B` are coprime, the characteristic polynomial of `f` on the kernel of `A(f)` is
coprime to `B`: there `B(f)` is invertible. -/
theorem isCoprime_charpoly_restrict_ker_aeval (hAB : IsCoprime A B) :
    IsCoprime (f.restrict (Module.End.mapsTo_ker_aeval f A)).charpoly B := by
  rw [← isUnit_aeval_iff_isCoprime_charpoly]
  exact isUnit_aeval_of_isCoprime (Module.End.aeval_restrict_ker_aeval f A) hAB

/-- If the characteristic polynomial of `f` is `A * B` with `A` and `B` coprime, then the
characteristic polynomial of `f` on the kernel of `A(f)` is associated to `A`. -/
theorem associated_charpoly_restrict_ker_aeval (hf : f.charpoly = A * B) (hAB : IsCoprime A B) :
    Associated (f.restrict (Module.End.mapsTo_ker_aeval f A)).charpoly A := by
  set F := f.restrict (Module.End.mapsTo_ker_aeval f A)
  set G := f.restrict (Module.End.mapsTo_ker_aeval f B)
  have hAB0 : A * B ≠ 0 := hf ▸ f.charpoly_monic.ne_zero
  have hA0 : A ≠ 0 := left_ne_zero_of_mul hAB0
  have hB0 : B ≠ 0 := right_ne_zero_of_mul hAB0
  -- Both restricted characteristic polynomials divide `A * B`.
  have hFdvd : F.charpoly ∣ A * B := hf ▸ charpoly_dvd_of_injective_of_comp_eq_comp F f
    (Submodule.subtype _) Subtype.val_injective (by ext; simp [F])
  have hGdvd : G.charpoly ∣ A * B := hf ▸ charpoly_dvd_of_injective_of_comp_eq_comp G f
    (Submodule.subtype _) Subtype.val_injective (by ext; simp [G])
  have hFA : F.charpoly ∣ A :=
    (isCoprime_charpoly_restrict_ker_aeval hAB).dvd_of_dvd_mul_right hFdvd
  have hGB : G.charpoly ∣ B :=
    (isCoprime_charpoly_restrict_ker_aeval hAB.symm).dvd_of_dvd_mul_left hGdvd
  -- The two kernels are complementary, so the degrees add up to `deg A + deg B`.
  have hcompl := Module.End.isCompl_ker_aeval_of_isCoprime hAB (hf ▸ aeval_self_charpoly f)
  have hdeg : F.charpoly.natDegree + G.charpoly.natDegree = A.natDegree + B.natDegree := by
    rw [charpoly_natDegree, charpoly_natDegree, Submodule.finrank_add_eq_of_isCompl hcompl,
      ← natDegree_mul hA0 hB0, ← hf, charpoly_natDegree]
  have hFle := natDegree_le_of_dvd hFA hA0
  have hGle := natDegree_le_of_dvd hGB hB0
  exact associated_of_dvd_of_natDegree_le hFA hA0 (by omega)

/-- If the characteristic polynomial of `f` is `A * B` with `A` and `B` coprime and `A` monic,
then the characteristic polynomial of `f` on the kernel of `A(f)` is `A`. -/
theorem charpoly_restrict_ker_aeval (hf : f.charpoly = A * B) (hAB : IsCoprime A B)
    (hA : A.Monic) : (f.restrict (Module.End.mapsTo_ker_aeval f A)).charpoly = A :=
  eq_of_monic_of_associated (charpoly_monic _) hA (associated_charpoly_restrict_ker_aeval hf hAB)

/-- If the characteristic polynomial of `f` is `A * B` with `A` and `B` coprime, the kernel of
`A(f)` has dimension `deg A`. -/
theorem finrank_ker_aeval_of_charpoly_eq_mul (hf : f.charpoly = A * B) (hAB : IsCoprime A B) :
    finrank K (LinearMap.ker (aeval f A)) = A.natDegree := by
  rw [← charpoly_natDegree (f.restrict (Module.End.mapsTo_ker_aeval f A)),
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated
      (associated_charpoly_restrict_ker_aeval hf hAB))]

end LinearMap

namespace Matrix

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {y : Matrix n n K} {A B u v : K[X]}

/-- If `y` has characteristic polynomial `A * B` and `u * A + v * B = 1`, the idempotent
`(v * B)(y)` has rank `deg A`. -/
theorem rank_aeval_mul_of_charpoly_eq_mul (hy : y.charpoly = A * B) (huv : u * A + v * B = 1) :
    (aeval y (v * B)).rank = A.natDegree := by
  -- Polynomials in `y` act on column vectors through the algebra isomorphism `toLinAlgEquiv'`.
  have hlin (M : Matrix n n K) : toLinAlgEquiv' M = M.mulVecLin :=
    LinearMap.ext (toLinAlgEquiv'_apply M)
  have hf : (toLinAlgEquiv' y).charpoly = A * B := by rw [hlin, charpoly_mulVecLin, hy]
  rw [← finrank_range_mulVecLin, ← hlin, ← aeval_algHom_apply,
    Module.End.range_aeval_mul_eq_ker_aeval huv (hf ▸ LinearMap.aeval_self_charpoly _),
    LinearMap.finrank_ker_aeval_of_charpoly_eq_mul hf ⟨u, v, huv⟩]

/-- If `y` has characteristic polynomial `A * B` and `u * A + v * B = 1`, the projection
`(v * B)(y)` onto the kernel of `A(y)` is conjugate to the diagonal projector onto any set `T` of
`deg A` coordinates: `g * diagonal 1_T = (v * B)(y) * g` for some invertible `g`. -/
theorem exists_semiconjBy_diagonal_aeval_mul (hy : y.charpoly = A * B) (huv : u * A + v * B = 1)
    {T : Finset n} (hT : T.card = A.natDegree) :
    ∃ g : GL n K, SemiconjBy (g : Matrix n n K) (diagonal fun i ↦ if i ∈ T then 1 else 0)
      (aeval y (v * B)) := by
  classical
  refine exists_semiconjBy_of_isIdempotentElem
    (Polynomial.isIdempotentElem_aeval_mul_of_add_eq_one huv (hy ▸ aeval_self_charpoly y))
    (by simp [IsIdempotentElem, diagonal_mul_diagonal]) ?_
  rw [rank_aeval_mul_of_charpoly_eq_mul hy huv, rank_diagonal, ← hT]
  simp [Fintype.card_subtype]

end Matrix
