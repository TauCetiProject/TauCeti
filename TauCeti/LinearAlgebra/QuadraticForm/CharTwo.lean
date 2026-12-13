/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.QuadraticForm.Binary.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.CharP.Two
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Basis
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.Dimension.Basis
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.LinearAlgebra.LinearIndependent.Fin
import TauCeti.LinearAlgebra.PerfectPairing.Basis
import TauCeti.LinearAlgebra.QuadraticForm.Basic

/-!
# Nonsingular quadratic forms in characteristic two

In characteristic two, the polarization `QuadraticMap.polar Q` of a quadratic map satisfies
`polar Q x x = 2 • Q x = 0` (`QuadraticMap.polar_self_eq_zero_of_charTwo`), so `Q.polarBilin` is
alternating (`QuadraticMap.isAlt_polarBilin`) rather than recovering `Q`. In particular,
nondegeneracy of the polar bilinear form (`Q.polarBilin.Nondegenerate`, called *nonsingularity* or
*ordinary nondegeneracy* by Elman--Karpenko--Merkurjev) is strictly stronger than
`QuadraticMap.Nondegenerate` in odd dimension, where the latter permits a rank-one polar kernel:
`Q.polarBilin` is a symplectic form on the ambient space, forcing even dimension and symplectic
coordinates. In even dimension the two notions agree over every field
(`QuadraticMap.nondegenerate_polar_iff_of_even_finrank`).

The characteristic-free polar-kernel descent, product, totally isotropic dimension, and binary
quadratic form `[a, b]` APIs live in `TauCeti.LinearAlgebra.QuadraticForm.Radical`,
`TauCeti.LinearAlgebra.QuadraticForm.Prod`, `TauCeti.LinearAlgebra.QuadraticForm.Isometry`,
`TauCeti.LinearAlgebra.QuadraticForm.TotallyIsotropic`, and
`TauCeti.LinearAlgebra.QuadraticForm.Binary.Basic`. This file builds the characteristic-two
structure that underpins the Arf invariant:

1. **Characteristic-two diagonals and binary forms `[a, b]`.** In characteristic two, the diagonal
   submodule of `M × M` is `(Q.prod Q)`-totally-isotropic and equals its own polar orthogonal
   complement whenever `Q.polarBilin` is left-separating, `Q.polarBilin` is alternating, every
   binary form `TauCeti.binaryQuadraticForm R a b` has nondegenerate polar pairing
   `x 0 * y 1 + x 1 * y 0` with polar-self-orthogonal first coordinate axis, and the orthogonal sum
   of two copies of `binaryQuadraticForm R 1 1` is explicitly isometric to the orthogonal sum of two
   hyperbolic planes `binaryQuadraticForm R 0 0`.
2. **Symplectic-basis decomposition.** Whenever `b : Module.Basis (ι ⊕ ι) R M` puts `Q.polarBilin`
   in standard symplectic form `Matrix.J ι R`, `Q` decomposes isometrically as the orthogonal sum of
   the binary forms `binaryQuadraticForm R (Q (b (Sum.inl i))) (Q (b (Sum.inr i)))`.
3. **Characteristic-two quadratic Lagrangians.** Over any field of characteristic two, a
   finite-dimensional quadratic space with nondegenerate polar form has even dimension, admits a
   symplectic basis, and splits into hyperbolic planes `binaryQuadraticForm K 0 0` if and only if it
   contains a `Q`-totally-isotropic subspace equal to its own polar orthogonal complement
   (equivalently, of half the ambient dimension).
4. **Binary planes and the even-dimensional comparison.** In characteristic two, `[1, a]` is
   isotropic exactly when `a` lies in the Artin--Schreier image `℘(K) = {x ^ 2 + x}`. Over any
   field, nonsingularity agrees with `QuadraticMap.Nondegenerate` in even dimension, because a
   nondegenerate alternating form on a complement of the polar kernel forces that kernel to have
   even dimension. The characteristic-free normal form `[a, b]` of a nonsingular plane representing
   `a ≠ 0` is `QuadraticMap.exists_equivalent_binaryQuadraticForm_of_represents` in
   `TauCeti.LinearAlgebra.QuadraticForm.Binary.Basic`.

## Main definitions

* `TauCeti.isometryEquivBinaryQuadraticFormOneProd`: explicit characteristic-two isometry from
  `(binaryQuadraticForm R 1 1).prod (binaryQuadraticForm R 1 1)` to
  `(binaryQuadraticForm R 0 0).prod (binaryQuadraticForm R 0 0)`.
* `QuadraticMap.isometryEquivPiBinaryQuadraticForm`: decomposition of `Q` along any symplectic basis
  of `Q.polarBilin` into an orthogonal sum of binary quadratic forms `[a, b]`.

## Main results

* `QuadraticMap.isTotallyIsotropic_range_inl_add_inr_prod_self` and
  `QuadraticMap.orthogonal_range_inl_add_inr_prod_self`: in characteristic two, the diagonal
  submodule of `M × M` is `(Q.prod Q)`-totally-isotropic, and equals its own polar orthogonal
  complement when `Q.polarBilin` is left-separating.
* `QuadraticMap.polar_self_eq_zero_of_charTwo`, `QuadraticMap.isAlt_polarBilin`: in
  characteristic two, `polar Q x x = 0`, so `Q.polarBilin` is alternating.
* `QuadraticMap.map_add_eq_polar_of_map_eq`: in characteristic two, `Q (x + y) = polar Q x y`
  when `Q x = Q y`.
* `LinearMap.BilinForm.isAlt_iff_exists_polarBilin_eq`,
  `LinearMap.BilinForm.toQuadraticMap_eq_iff_exists_add_polarBilin_eq`: in characteristic two, the
  alternating bilinear forms on a projective module are exactly the polar forms of quadratic forms,
  so two bilinear forms have the same diagonal quadratic form exactly when they differ by a polar
  form.
* `QuadraticMap.eq_sum_polar_smul_add_polar_smul`: in any characteristic, dual families that
  are each polar-orthogonal give a coordinate expansion when their sizes sum to the dimension.
* `QuadraticMap.IsTotallyIsotropic.exists_singular_pair_of_le_orthogonal_span_pair`: in
  characteristic two, a totally isotropic subspace in the orthogonal complement of a pair
  with nonzero polar pairing supplies two more independent vectors if its rank is at least two.
* `QuadraticMap.toMatrix_polarBilin_eq_J_iff`: in characteristic two, `toMatrix b Q.polarBilin = J`
  if and only if each half is polar-isotropic and opposite halves pair by the Kronecker delta.
* `TauCeti.nondegenerate_polarBilin_binaryQuadraticForm`: in characteristic two, every binary form
  `binaryQuadraticForm R a b` has nondegenerate polar bilinear form.
* `TauCeti.orthogonal_polarBilin_binaryQuadraticForm_span_one_zero`: in characteristic two, the
  first coordinate axis `R ∙ ![1, 0]` equals its own polar orthogonal complement.
* `QuadraticMap.even_finrank_of_nondegenerate_polarBilin`,
  `QuadraticMap.exists_basis_toMatrix_polarBilin_eq_J`,
  `QuadraticMap.exists_basis_toMatrix_polarBilin_eq_J_of_finrank_eq`: over a field of characteristic
  two, a finite-dimensional space with nondegenerate polar form has even dimension and a symplectic
  basis.
* `QuadraticMap.equivalent_pi_binaryQuadraticForm_zero_iff_exists_isTotallyIsotropic_orthogonal_eq`:
  over a field of characteristic two, splitting into hyperbolic planes is equivalent to the
  existence of a `Q`-totally-isotropic subspace equal to its polar orthogonal complement.
* `QuadraticMap.equivalent_prod_self_pi_binaryQuadraticForm_zero`: over a field of characteristic
  two, `Q ⊥ Q` is hyperbolic when `Q` has nondegenerate polar form.
* `TauCeti.not_anisotropic_binaryQuadraticForm_one_iff`: in characteristic two, `[1, a]` is
  isotropic if and only if `a = x ^ 2 + x` for some `x`.
* `QuadraticMap.finrank_ker_polarBilin_eq_mod_two_of_le_one`: for a finite-dimensional quadratic
  form in characteristic two with polar kernel of dimension at most one, that dimension equals
  the ambient parity, by `LinearMap.BilinForm.IsAlt.finrank_ker_mod_two`.
* `QuadraticMap.nondegenerate_iff_finrank_ker_polarBilin_eq_one_and_anisotropic_of_odd_finrank`:
  in characteristic two and odd dimension, nondegeneracy is equivalent to an anisotropic
  restriction on a one-dimensional polar kernel.
* `QuadraticMap.exists_equivalent_restrict_prod_smul_sq_of_isCompl_ker_polarBilin`:
  a form with an anisotropic polar-kernel line splits into its restriction to a polar-kernel
  complement and a unit-scaled square on the kernel line, using
  `QuadraticMap.IsometryEquiv.prodRestrictOrthogonal` and `isRepresentedBy_smul_sq_iff`.
* `QuadraticMap.nondegenerate_polar_iff_of_even_finrank`: on an even-dimensional space over any
  field, nonsingularity (nondegenerate polar form) agrees with `QuadraticMap.Nondegenerate`.

## References

* C. Arf, *Untersuchungen über quadratische Formen in Körpern der Charakteristik 2 (Teil I)*, J.
  Reine Angew. Math. **183** (1941), 148--167.
* R. Elman, N. Karpenko, and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  American Mathematical Society Colloquium Publications 56 (2008), Chapter II, §§7--8.
* A. Pyronneau, *The Arf and Rohklin's invariant* (January 2024), §2.1, Lemma 2.13 and
  Theorem 2.15, pp. 4--5.
-/

public section

universe u

/-! ### Characteristic-two diagonals and alternating polarization -/

namespace QuadraticMap

section CharTwoSemiring

variable {R M P : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid P] [Module R P]

/-- In characteristic two, the diagonal submodule `{(x, x) | x : M}` is totally isotropic for
`Q.prod Q`. -/
theorem isTotallyIsotropic_range_inl_add_inr_prod_self [CharP R 2] (Q : QuadraticMap R M P) :
    (Q.prod Q).IsTotallyIsotropic
      (LinearMap.range (LinearMap.inl R M M + LinearMap.inr R M M)) := by
  rw [isTotallyIsotropic_iff]
  rintro _ ⟨x, rfl⟩
  simp only [LinearMap.add_apply, LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk_add_mk,
    add_zero, zero_add, QuadraticMap.prod_apply, ← two_nsmul, ← Nat.cast_smul_eq_nsmul R,
    CharP.cast_eq_zero, zero_smul]

end CharTwoSemiring

section CharTwoRing

variable {R M P : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]

/-- In characteristic two, the polar form of any quadratic map vanishes on the diagonal. -/
theorem polar_self_eq_zero_of_charTwo [CharP R 2] (Q : QuadraticMap R M P) (x : M) :
    polar Q x x = 0 := by
  rw [polar_self, ← Nat.cast_smul_eq_nsmul R, CharP.cast_eq_zero, zero_smul]

/-- In characteristic two, the polar bilinear map of any quadratic map is alternating. -/
theorem isAlt_polarBilin [CharP R 2] (Q : QuadraticMap R M P) : Q.polarBilin.IsAlt := fun x ↦ by
  rw [polarBilin_apply_apply, polar_self_eq_zero_of_charTwo]

/-- In characteristic two, `Q (x + y)` is the polar pairing of `x` and `y` when `Q x = Q y`. -/
theorem map_add_eq_polar_of_map_eq [CharP R 2] (Q : QuadraticMap R M P) {x y : M}
    (hxy : Q x = Q y) : Q (x + y) = polar Q x y := by
  rw [QuadraticMap.map_add (⇑Q), hxy, TauCeti.add_self_eq_zero_of_charTwo R, zero_add]

/-- In characteristic two, when `Q.polarBilin` is left-separating, the diagonal submodule
`{(x, x) | x : M}` equals its own `(Q.prod Q).polarBilin`-orthogonal complement. -/
theorem orthogonal_range_inl_add_inr_prod_self [CharP R 2] {Q : QuadraticForm R M}
    (hQ : Q.polarBilin.SeparatingLeft) :
    LinearMap.BilinForm.orthogonal (Q.prod Q).polarBilin
      (LinearMap.range (LinearMap.inl R M M + LinearMap.inr R M M)) =
      LinearMap.range (LinearMap.inl R M M + LinearMap.inr R M M) := by
  ext ⟨x, y⟩
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.mem_range, LinearMap.add_apply,
    LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.injEq,
    forall_exists_index, polarBilin_prod, LinearMap.compl₁₂_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, polarBilin_apply_apply]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hsum : x + y = 0 := hQ (x + y) fun m ↦ by
      have hm := h (m, m) m rfl
      rwa [polarBilin_apply_apply, polar_add_left, polar_comm Q x m, polar_comm Q y m]
    have hyy : y + y = 0 := by rw [← two_smul R y, CharTwo.two_eq_zero, zero_smul]
    exact ⟨y, (add_right_cancel (hsum.trans hyy.symm)).symm, rfl⟩
  · rintro ⟨m, rfl, rfl⟩ _ n rfl
    exact CharTwo.add_self_eq_zero _

end CharTwoRing

end QuadraticMap

namespace LinearMap.BilinForm

variable {R M : Type*} [CommRing R] [CharP R 2] [AddCommGroup M] [Module R M]
  [Module.Projective R M]

/-- In characteristic two, the alternating bilinear forms on a projective module are exactly the
polar forms of quadratic forms: `B - B.flip` is the polar form of `x ↦ B x x`. -/
theorem isAlt_iff_exists_polarBilin_eq {A : LinearMap.BilinForm R M} :
    A.IsAlt ↔ ∃ Q : QuadraticForm R M, Q.polarBilin = A := by
  refine ⟨fun hA ↦ ?_, ?_⟩
  · obtain ⟨B, rfl⟩ := hA.exists_sub_flip_eq
    refine ⟨B.toQuadraticMap, LinearMap.ext₂ fun x y ↦ ?_⟩
    rw [QuadraticMap.polarBilin_apply_apply, LinearMap.BilinMap.polar_toQuadraticMap,
      LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.BilinForm.flip_apply, sub_eq_add_neg,
      TauCeti.neg_eq_self_of_charTwo R]
  · rintro ⟨Q, rfl⟩
    exact Q.isAlt_polarBilin

/-- In characteristic two, two bilinear forms on a projective module have the same diagonal
quadratic form exactly when they differ by the polar form of a quadratic form. -/
theorem toQuadraticMap_eq_iff_exists_add_polarBilin_eq {B B' : LinearMap.BilinForm R M} :
    B.toQuadraticMap = B'.toQuadraticMap ↔ ∃ Q : QuadraticForm R M, B + Q.polarBilin = B' := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hA : (B' - B).IsAlt := LinearMap.BilinMap.toQuadraticMap_eq_zero.mp <| by
      rw [LinearMap.BilinMap.toQuadraticMap_sub, h, sub_self]
    obtain ⟨Q, hQ⟩ := isAlt_iff_exists_polarBilin_eq.mp hA
    exact ⟨Q, by rw [hQ]; abel⟩
  · rintro ⟨Q, rfl⟩
    rw [LinearMap.BilinMap.toQuadraticMap_add,
      LinearMap.BilinMap.toQuadraticMap_eq_zero.mpr Q.isAlt_polarBilin, add_zero]

end LinearMap.BilinForm

/-! ### Characteristic-two binary quadratic forms `[a, b]` -/

namespace TauCeti

section CommRing

variable {R : Type u} [CommRing R]

/-- In characteristic two, the polarization of `binaryQuadraticForm R a b` is
`x 0 * y 1 + x 1 * y 0`, independent of `a` and `b`. -/
@[simp]
theorem polar_binaryQuadraticForm_of_charTwo [CharP R 2] (a b : R) (x y : Fin 2 → R) :
    QuadraticMap.polar (binaryQuadraticForm R a b) x y = x 0 * y 1 + x 1 * y 0 := by
  rw [polar_binaryQuadraticForm, CharTwo.two_eq_zero, zero_mul, zero_add]

/-- In characteristic two, the polar bilinear form of `binaryQuadraticForm R a b` coincides with
that of the hyperbolic plane `binaryQuadraticForm R 0 0`. -/
theorem polarBilin_binaryQuadraticForm_of_charTwo [CharP R 2] (a b : R) :
    (binaryQuadraticForm R a b).polarBilin = (binaryQuadraticForm R 0 0).polarBilin :=
  polarBilin_binaryQuadraticForm_of_two_mul_eq_zero
    (by rw [CharTwo.two_eq_zero, zero_mul]) (by rw [CharTwo.two_eq_zero, zero_mul])

/-- In characteristic two, `binaryQuadraticForm R a b` has nondegenerate polar bilinear form for all
`a, b : R`. -/
@[simp]
theorem nondegenerate_polarBilin_binaryQuadraticForm [CharP R 2] (a b : R) :
    (binaryQuadraticForm R a b).polarBilin.Nondegenerate :=
  nondegenerate_polarBilin_binaryQuadraticForm_of_two_mul_eq_zero
    (by rw [CharTwo.two_eq_zero, zero_mul]) (by rw [CharTwo.two_eq_zero, zero_mul])

/-- In characteristic two, the first coordinate axis `R ∙ ![1, 0]` equals its own
`(binaryQuadraticForm R a b).polarBilin`-orthogonal complement. -/
theorem orthogonal_polarBilin_binaryQuadraticForm_span_one_zero [CharP R 2] (a b : R) :
    LinearMap.BilinForm.orthogonal (binaryQuadraticForm R a b).polarBilin (R ∙ ![(1 : R), 0]) =
      R ∙ ![(1 : R), 0] :=
  orthogonal_polarBilin_binaryQuadraticForm_span_one_zero_of_two_mul_eq_zero b
    (by rw [CharTwo.two_eq_zero, zero_mul])

/-- In characteristic two, the orthogonal sum of two copies of `binaryQuadraticForm R 1 1` is
explicitly isometric to the orthogonal sum of two hyperbolic planes
`binaryQuadraticForm R 0 0`. -/
def isometryEquivBinaryQuadraticFormOneProd [CharP R 2] :
    ((binaryQuadraticForm R 1 1).prod (binaryQuadraticForm R 1 1)).IsometryEquiv
      ((binaryQuadraticForm R 0 0).prod (binaryQuadraticForm R 0 0)) where
  toFun p := (![p.1 0 + p.2 1, p.1 1 + p.2 1],
    ![p.2 0 + p.1 0 + p.1 1, p.2 1 + p.2 0 + p.1 0 + p.1 1])
  invFun q := (![q.1 0 + q.2 0 + q.2 1, q.1 1 + q.2 0 + q.2 1],
    ![q.1 0 + q.1 1 + q.2 0, q.2 0 + q.2 1])
  map_add' p q := by
    ext i <;> fin_cases i <;> simp <;> ring
  map_smul' c p := by
    ext i <;> fin_cases i <;> simp [mul_add]
  left_inv p := by
    ext i <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    · linear_combination (p.1 0 + p.1 1 + p.2 0 + p.2 1) * CharTwo.two_eq_zero (R := R)
    · linear_combination (p.1 0 + p.1 1 + p.2 0 + p.2 1) * CharTwo.two_eq_zero (R := R)
    · linear_combination (p.1 0 + p.1 1 + p.2 1) * CharTwo.two_eq_zero (R := R)
    · linear_combination (p.1 0 + p.1 1 + p.2 0) * CharTwo.two_eq_zero (R := R)
  right_inv q := by
    ext i <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    · linear_combination (q.2 0 + q.2 1) * CharTwo.two_eq_zero (R := R)
    · linear_combination (q.2 0 + q.2 1) * CharTwo.two_eq_zero (R := R)
    · linear_combination (q.1 0 + q.1 1 + q.2 0 + q.2 1) * CharTwo.two_eq_zero (R := R)
    · linear_combination (q.1 0 + q.1 1 + 2 * q.2 0 + q.2 1) * CharTwo.two_eq_zero (R := R)
  map_app' p := by
    simp only [QuadraticMap.prod_apply, binaryQuadraticForm_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination
      (p.1 0 * p.1 1 + p.1 0 * p.2 0 + p.1 0 * p.2 1 + p.1 1 * p.2 0 + p.1 1 * p.2 1) *
        CharTwo.two_eq_zero (R := R)

/-- Coordinates of `TauCeti.isometryEquivBinaryQuadraticFormOneProd`. -/
@[simp]
theorem isometryEquivBinaryQuadraticFormOneProd_apply [CharP R 2]
    (p : (Fin 2 → R) × (Fin 2 → R)) :
    isometryEquivBinaryQuadraticFormOneProd p = (![p.1 0 + p.2 1, p.1 1 + p.2 1],
      ![p.2 0 + p.1 0 + p.1 1, p.2 1 + p.2 0 + p.1 0 + p.1 1]) :=
  (rfl)

/-- Coordinates of the inverse of `TauCeti.isometryEquivBinaryQuadraticFormOneProd`. -/
@[simp]
theorem isometryEquivBinaryQuadraticFormOneProd_symm_apply [CharP R 2]
    (q : (Fin 2 → R) × (Fin 2 → R)) :
    isometryEquivBinaryQuadraticFormOneProd.symm q =
      (![q.1 0 + q.2 0 + q.2 1, q.1 1 + q.2 0 + q.2 1],
        ![q.1 0 + q.1 1 + q.2 0, q.2 0 + q.2 1]) :=
  (rfl)

/-- An orthogonal sum of binary forms `[0, b i]` vanishes on a subspace of dimension
`Fintype.card ι`, spanned by the first coordinate vectors `![1, 0]` of the summands. -/
theorem exists_isTotallyIsotropic_finrank_eq_pi_binaryQuadraticForm_zero_left
    [StrongRankCondition R] {ι : Type*} [Fintype ι] (b : ι → R) :
    ∃ U : Submodule R (ι → Fin 2 → R),
      (QuadraticMap.pi fun i ↦ binaryQuadraticForm R 0 (b i)).IsTotallyIsotropic U ∧
        Module.finrank R U = Fintype.card ι := by
  let f : (ι → R) →ₗ[R] (ι → Fin 2 → R) :=
    { toFun := fun c i ↦ ![c i, 0]
      map_add' := fun x y ↦ by ext i j; fin_cases j <;> simp
      map_smul' := fun r x ↦ by ext i j; fin_cases j <;> simp }
  have hf : Function.Injective f := fun x y hxy ↦ funext fun i ↦ by
    simpa [f] using congrFun (congrFun hxy i) 0
  refine ⟨LinearMap.range f, ?_, ?_⟩
  · rw [QuadraticMap.isTotallyIsotropic_iff]
    rintro _ ⟨c, rfl⟩
    simp [f, QuadraticMap.pi_apply]
  · rw [LinearMap.finrank_range_of_inj hf, Module.finrank_fintype_fun_eq_card]

end CommRing

/-- Over a field of characteristic two, `binaryQuadraticForm K 1 a` is isotropic if and only if
`a` lies in the image `℘ K = {x ^ 2 + x}` of the Artin--Schreier map. -/
theorem not_anisotropic_binaryQuadraticForm_one_iff {K : Type u} [Field K] [CharP K 2] (a : K) :
    ¬(binaryQuadraticForm K 1 a).Anisotropic ↔ ∃ x, x ^ 2 + x = a := by
  simp [anisotropic_binaryQuadraticForm_one_iff, ← CharTwo.sub_eq_add, sub_eq_zero]

end TauCeti

/-! ### Symplectic-basis decomposition and characteristic-two quadratic Lagrangians -/

namespace QuadraticMap

open TauCeti

section SymplecticDecomposition

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- In characteristic two, the matrix of `Q.polarBilin` in a basis `b` indexed by `ι ⊕ ι` is
`Matrix.J ι R` if and only if each half is polar-isotropic and `b (Sum.inl i)` pairs with
`b (Sum.inr j)` by the Kronecker delta. Because `-1 = 1` in `R`, both off-diagonal blocks of
`Matrix.J` are the identity matrix. -/
theorem toMatrix_polarBilin_eq_J_iff [CharP R 2] (Q : QuadraticForm R M)
    (b : Module.Basis (ι ⊕ ι) R M) :
    LinearMap.BilinForm.toMatrix b Q.polarBilin = Matrix.J ι R ↔
      (∀ i j, polar Q (b (.inl i)) (b (.inl j)) = 0) ∧
      (∀ i j, polar Q (b (.inr i)) (b (.inr j)) = 0) ∧
      (∀ i j, polar Q (b (.inl i)) (b (.inr j)) = if i = j then 1 else 0) := by
  refine ⟨fun hb ↦ ?_, ?_⟩
  · have hentry (x y : ι ⊕ ι) : polar Q (b x) (b y) = Matrix.J ι R x y := by
      simpa [LinearMap.BilinForm.toMatrix_apply] using congrFun₂ hb x y
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · simpa [Matrix.J, Matrix.fromBlocks] using hentry (.inl i) (.inl j)
    · simpa [Matrix.J, Matrix.fromBlocks] using hentry (.inr i) (.inr j)
    · rw [polar_comm, hentry (.inr j) (.inl i)]
      simp [Matrix.J, Matrix.fromBlocks, Matrix.one_apply, eq_comm]
  · rintro ⟨hll, hrr, hlr⟩
    ext x y
    rw [LinearMap.BilinForm.toMatrix_apply, polarBilin_apply_apply]
    rcases x with i | i <;> rcases y with j | j
    · simp [Matrix.J, Matrix.fromBlocks, hll i j]
    · simp [Matrix.J, Matrix.fromBlocks, Matrix.one_apply, hlr i j, CharTwo.neg_eq]
    · rw [polar_comm, hlr j i]
      simp [Matrix.J, Matrix.fromBlocks, Matrix.one_apply, eq_comm]
    · simp [Matrix.J, Matrix.fromBlocks, hrr i j]

/-- In a basis `b : Module.Basis (ι ⊕ ι) R M` in which `Q.polarBilin` has matrix `Matrix.J ι R`,
`Q v` expands as the sum over `i : ι` of the binary quadratic forms
`[Q (b (inl i)), Q (b (inr i))]` on the `i`-th coordinates. -/
theorem apply_eq_sum_of_toMatrix_polarBilin_eq_J (Q : QuadraticForm R M)
    {b : Module.Basis (ι ⊕ ι) R M}
    (hb : LinearMap.BilinForm.toMatrix b Q.polarBilin = Matrix.J ι R) (v : M) :
    Q v = ∑ i : ι, (Q (b (Sum.inl i)) * b.repr v (Sum.inl i) ^ 2 +
      b.repr v (Sum.inl i) * b.repr v (Sum.inr i) +
      Q (b (Sum.inr i)) * b.repr v (Sum.inr i) ^ 2) := by
  have hentry (x y : ι ⊕ ι) : polar Q (b x) (b y) = Matrix.J ι R x y := by
    simpa [polarBilin_apply_apply] using congrFun (congrFun hb x) y
  have hinl (i j : ι) : polar Q (b (Sum.inl i)) (b (Sum.inl j)) = 0 := by
    simpa [Matrix.J, Matrix.fromBlocks] using hentry (Sum.inl i) (Sum.inl j)
  have hinr (i j : ι) : polar Q (b (Sum.inr i)) (b (Sum.inr j)) = 0 := by
    simpa [Matrix.J, Matrix.fromBlocks] using hentry (Sum.inr i) (Sum.inr j)
  have hpair' (i j : ι) : polar Q (b (Sum.inr i)) (b (Sum.inl j)) = if i = j then 1 else 0 := by
    simpa [Matrix.J, Matrix.fromBlocks, Matrix.one_apply] using hentry (Sum.inr i) (Sum.inl j)
  have hpair (i j : ι) : polar Q (b (Sum.inl i)) (b (Sum.inr j)) = if j = i then 1 else 0 := by
    rw [polar_comm, hpair']
  let u (i : ι) : M := b.repr v (Sum.inl i) • b (Sum.inl i) + b.repr v (Sum.inr i) • b (Sum.inr i)
  have hv : v = ∑ i : ι, u i := by
    conv_lhs => rw [← b.sum_repr v]
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  have hortho : Set.Pairwise (↑(Finset.univ : Finset ι)) fun i j ↦ Q.IsOrtho (u i) (u j) := by
    intro i _ j _ hij
    rw [← isOrtho_polarBilin, polarBilin_apply_apply]
    simp only [u, polar_add_left, polar_add_right, polar_smul_left, polar_smul_right,
      hinl, hinr, hpair, hpair', hij, hij.symm, ↓reduceIte, smul_zero, add_zero]
  conv_lhs => rw [hv]
  rw [Q.map_sum_of_pairwise_isOrtho Finset.univ u hortho]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [u, QuadraticMap.map_add Q, QuadraticMap.map_smul, polar_smul_left, polar_smul_right,
    hpair, ↓reduceIte, smul_eq_mul]
  ring

/-- A basis `b : Module.Basis (ι ⊕ ι) R M` putting `Q.polarBilin` in standard symplectic form
`Matrix.J ι R` decomposes `Q` isometrically into the orthogonal sum of the binary quadratic forms
`binaryQuadraticForm R (Q (b (Sum.inl i))) (Q (b (Sum.inr i)))`. -/
noncomputable def isometryEquivPiBinaryQuadraticForm (Q : QuadraticForm R M)
    (b : Module.Basis (ι ⊕ ι) R M)
    (hb : LinearMap.BilinForm.toMatrix b Q.polarBilin = Matrix.J ι R) :
    Q.IsometryEquiv
      (QuadraticMap.pi fun i : ι ↦
        binaryQuadraticForm R (Q (b (Sum.inl i))) (Q (b (Sum.inr i)))) where
  toFun v i := ![b.repr v (Sum.inl i), b.repr v (Sum.inr i)]
  invFun c := b.equivFun.symm (Sum.elim (fun i ↦ c i 0) (fun i ↦ c i 1))
  map_add' x y := by
    ext i k
    fin_cases k <;> simp
  map_smul' r x := by
    ext i k
    fin_cases k <;> simp
  left_inv v := by
    apply b.equivFun.injective
    rw [b.equivFun.apply_symm_apply]
    ext (i | i) <;> simp [Module.Basis.equivFun_apply]
  right_inv c := by
    have h := b.equivFun.apply_symm_apply (Sum.elim (fun i ↦ c i 0) (fun i ↦ c i 1))
    ext i k
    fin_cases k
    · simpa [Module.Basis.equivFun_apply] using congrFun h (Sum.inl i)
    · simpa [Module.Basis.equivFun_apply] using congrFun h (Sum.inr i)
  map_app' v := by
    rw [pi_apply, Q.apply_eq_sum_of_toMatrix_polarBilin_eq_J hb v]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [binaryQuadraticForm_apply]

/-- Coordinates of `QuadraticMap.isometryEquivPiBinaryQuadraticForm`. -/
@[simp]
theorem isometryEquivPiBinaryQuadraticForm_apply (Q : QuadraticForm R M)
    (b : Module.Basis (ι ⊕ ι) R M)
    (hb : LinearMap.BilinForm.toMatrix b Q.polarBilin = Matrix.J ι R) (v : M) (i : ι) :
    Q.isometryEquivPiBinaryQuadraticForm b hb v i =
      ![b.repr v (Sum.inl i), b.repr v (Sum.inr i)] :=
  (rfl)

/-- Inverse of `QuadraticMap.isometryEquivPiBinaryQuadraticForm`. -/
@[simp]
theorem isometryEquivPiBinaryQuadraticForm_symm_apply (Q : QuadraticForm R M)
    (b : Module.Basis (ι ⊕ ι) R M)
    (hb : LinearMap.BilinForm.toMatrix b Q.polarBilin = Matrix.J ι R) (c : ι → Fin 2 → R) :
    (Q.isometryEquivPiBinaryQuadraticForm b hb).symm c =
      b.equivFun.symm (Sum.elim (fun i ↦ c i 0) (fun i ↦ c i 1)) :=
  (rfl)

/-- In a finite-dimensional space, a full set of hyperbolic pairs for the polar form
gives coordinates by pairing against the opposite half. This works in any characteristic.
In characteristic two the vectors need not be isotropic for `Q`. -/
theorem eq_sum_polar_smul_add_polar_smul {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {Q : QuadraticForm K V} {x y : ι → V}
    (hxy : ∀ i j, polar Q (x i) (y j) = if i = j then 1 else 0)
    (hxx : ∀ i j, polar Q (x i) (x j) = 0) (hyy : ∀ i j, polar Q (y i) (y j) = 0)
    (hn : Module.finrank K V = 2 * Fintype.card ι) (u : V) :
    u = ∑ i, (polar Q u (y i) • x i + polar Q u (x i) • y i) := by
  have h := LinearMap.eq_sum_apply_smul (B := Q.polarBilin) (v := Sum.elim x y)
    (w := Sum.elim y x) (fun a b ↦ by
      rw [polarBilin_apply_apply]
      rcases a with i | i <;> rcases b with j | j
      · simp [hxy]
      · simp [hxx]
      · simp [hyy]
      · rw [Sum.elim_inr, Sum.elim_inr, polar_comm, hxy]
        simp [eq_comm])
    (by simp [hn, two_mul]) u
  simp only [polarBilin_apply_apply] at h
  rwa [Fintype.sum_sum_type, ← Finset.sum_add_distrib] at h

end SymplecticDecomposition

/-- In characteristic two, a pair with nonzero polar pairing can be extended by two
independent singular vectors from any totally isotropic subspace of rank at least two
in its polar orthogonal complement. The ambient space may be infinite-dimensional. -/
theorem IsTotallyIsotropic.exists_singular_pair_of_le_orthogonal_span_pair
    {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} {U : Submodule K V} (hU : Q.IsTotallyIsotropic U)
    {e f : V} (hef : polar Q e f ≠ 0)
    (hUW : U ≤ LinearMap.BilinForm.orthogonal Q.polarBilin (Submodule.span K {e, f}))
    (hdim : 2 ≤ Module.rank K U) :
    ∃ s₁ ∈ U, ∃ s₂ ∈ U, polar Q e s₁ = 0 ∧ polar Q f s₁ = 0 ∧ polar Q e s₂ = 0 ∧
      polar Q f s₂ = 0 ∧ Q s₁ = 0 ∧ Q s₂ = 0 ∧ polar Q s₁ s₂ = 0 ∧
      LinearIndependent K ![e, f, s₁, s₂] := by
  obtain ⟨P, hPU, hP⟩ := Submodule.exists_le_rank_eq (M := U) (k := 2) (by simpa using hdim)
  obtain ⟨s₁, hs₁, s₂, hs₂, hli₂⟩ :=
    Submodule.exists_linearIndependent_pair_of_two_le_finrank (Module.finrank_eq_of_rank_eq hP).ge
  have hu₁ := hPU hs₁
  have hu₂ := hPU hs₂
  obtain ⟨hes₁, hfs₁⟩ := LinearMap.BilinForm.mem_orthogonal_span_pair_iff.mp (hUW hu₁)
  obtain ⟨hes₂, hfs₂⟩ := LinearMap.BilinForm.mem_orthogonal_span_pair_iff.mp (hUW hu₂)
  rw [polarBilin_apply_apply] at hes₁ hfs₁ hes₂ hfs₂
  refine ⟨s₁, hu₁, s₂, hu₂, hes₁, hfs₁, hes₂, hfs₂, hU.apply_eq_zero hu₁, hU.apply_eq_zero hu₂,
    hU.polar_eq_zero hu₁ hu₂, ?_⟩
  have hne : Q.polarBilin e f ≠ 0 := by rwa [polarBilin_apply_apply]
  have hd := mem_nonZeroDivisors_of_ne_zero hne
  have htuple : ![e, f, s₁, s₂] = Fin.append ![e, f] ![s₁, s₂] := by
    funext i
    fin_cases i <;> rfl
  rw [htuple]
  refine linearIndependent_fin_append.mpr
    ⟨LinearMap.BilinForm.IsAlt.linearIndependent_pair_of_mem_nonZeroDivisors
      Q.isAlt_polarBilin hd, hli₂, ?_⟩
  rw [Matrix.range_cons_cons_empty, Matrix.range_cons_cons_empty]
  have hcompl := LinearMap.BilinForm.IsAlt.isCompl_span_pair_orthogonal_of_dvd
    Q.isAlt_polarBilin hd fun _ ↦ ⟨hne.isUnit.dvd, hne.isUnit.dvd⟩
  have hspan : Submodule.span K {s₁, s₂} ≤ U :=
    Submodule.span_le.mpr (Set.insert_subset hu₁ (Set.singleton_subset_iff.mpr hu₂))
  exact hcompl.disjoint.mono_right (hspan.trans hUW)

section CharTwoField

variable {K V : Type*} [Field K] [CharP K 2] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Over a field of characteristic two, a finite-dimensional quadratic space with nondegenerate
polar form admits a symplectic basis `b : Module.Basis (Fin m ⊕ Fin m) K V`. -/
theorem exists_basis_toMatrix_polarBilin_eq_J {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) :
    ∃ (m : ℕ) (b : Module.Basis (Fin m ⊕ Fin m) K V),
      LinearMap.BilinForm.toMatrix b Q.polarBilin = Matrix.J (Fin m) K :=
  LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J Q.isAlt_polarBilin hQ

/-- Over a field of characteristic two, a finite-dimensional quadratic space of dimension `2 * m`
with nondegenerate polar form admits a symplectic basis `b : Module.Basis (Fin m ⊕ Fin m) K V`. -/
theorem exists_basis_toMatrix_polarBilin_eq_J_of_finrank_eq {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) {m : ℕ} (hdim : Module.finrank K V = 2 * m) :
    ∃ b : Module.Basis (Fin m ⊕ Fin m) K V,
      LinearMap.BilinForm.toMatrix b Q.polarBilin = Matrix.J (Fin m) K := by
  obtain ⟨k, b, hb⟩ := Q.exists_basis_toMatrix_polarBilin_eq_J hQ
  have hkm : k = m := by
    have hcard := Module.finrank_eq_two_mul_card_of_basis_sum b
    rw [Fintype.card_fin] at hcard
    omega
  exact hkm ▸ ⟨b, hb⟩

/-- Over a field of characteristic two, a finite-dimensional quadratic space with nondegenerate
polar form has even dimension. -/
theorem even_finrank_of_nondegenerate_polarBilin {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) : Even (Module.finrank K V) :=
  LinearMap.BilinForm.IsAlt.even_finrank Q.isAlt_polarBilin hQ

/-- Over a field of characteristic two, a finite-dimensional quadratic form `Q` with nondegenerate
polar form and `Module.finrank K V = 2 * m` is isometric to the orthogonal sum of `m` hyperbolic
planes `binaryQuadraticForm K 0 0` if and only if `V` contains a `Q`-totally-isotropic subspace of
dimension `m`. -/
theorem equivalent_pi_binaryQuadraticForm_zero_iff_exists_isTotallyIsotropic_finrank_eq
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate) {m : ℕ}
    (hdim : Module.finrank K V = 2 * m) :
    Q.Equivalent (QuadraticMap.pi fun _ : Fin m ↦ binaryQuadraticForm K 0 0) ↔
      ∃ U : Submodule K V, Q.IsTotallyIsotropic U ∧ Module.finrank K U = m := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨U, hU, hUm⟩ ↦ ?_⟩
  · obtain ⟨U, hU, hUm⟩ :=
      exists_isTotallyIsotropic_finrank_eq_pi_binaryQuadraticForm_zero_left
        (fun _ : Fin m ↦ (0 : K))
    exact ⟨_, hU.map_isometryEquiv e.symm, by
      rw [e.symm.toLinearEquiv.finrank_map_eq, hUm, Fintype.card_fin]⟩
  · have hrad : Q.radical = ⊥ :=
      eq_bot_mono Q.radical_le_ker_polarBilin (LinearMap.BilinForm.Nondegenerate.ker_eq_bot hQ)
    have hU_orth : U = LinearMap.BilinForm.orthogonal Q.polarBilin U :=
      ((hU.orthogonal_polarBilin_eq_self_iff hrad).mpr (by omega)).symm
    let eU : Module.Basis (Fin m) K U := Module.finBasisOfFinrankEq K U hUm
    obtain ⟨b, hb, hbinl⟩ :=
      LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J_inl_eq Q.isAlt_polarBilin hQ eU hU_orth
    have hQinl (i : Fin m) : Q (b (Sum.inl i)) = 0 := by
      rw [hbinl i]
      exact hU.apply_eq_zero (eU i).property
    refine ⟨(Q.isometryEquivPiBinaryQuadraticForm b hb).trans
      (IsometryEquiv.pi fun i ↦ ?_)⟩
    rw [hQinl i]
    exact isometryEquivBinaryQuadraticFormRight (Q (b (Sum.inr i)))

/-- Over a field of characteristic two, a finite-dimensional quadratic form `Q` with nondegenerate
polar form and `Module.finrank K V = 2 * m` is isometric to `m` hyperbolic planes if and only if
`V` contains a `Q`-totally-isotropic subspace equal to its own polar orthogonal complement. -/
theorem equivalent_pi_binaryQuadraticForm_zero_iff_exists_isTotallyIsotropic_orthogonal_eq
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate) {m : ℕ}
    (hdim : Module.finrank K V = 2 * m) :
    Q.Equivalent (QuadraticMap.pi fun _ : Fin m ↦ binaryQuadraticForm K 0 0) ↔
      ∃ U : Submodule K V,
        Q.IsTotallyIsotropic U ∧ LinearMap.BilinForm.orthogonal Q.polarBilin U = U := by
  rw [equivalent_pi_binaryQuadraticForm_zero_iff_exists_isTotallyIsotropic_finrank_eq hQ hdim]
  have hrad : Q.radical = ⊥ :=
    eq_bot_mono Q.radical_le_ker_polarBilin (LinearMap.BilinForm.Nondegenerate.ker_eq_bot hQ)
  refine ⟨fun ⟨U, hU, hUm⟩ ↦ ⟨U, hU, (hU.orthogonal_polarBilin_eq_self_iff hrad).mpr (by omega)⟩,
    fun ⟨U, hU, hUorth⟩ ↦ ⟨U, hU, ?_⟩⟩
  have := (hU.orthogonal_polarBilin_eq_self_iff hrad).mp hUorth
  omega

/-- Over a field of characteristic two, a finite-dimensional quadratic form `Q` with nondegenerate
polar form and `Module.finrank K V = 2 * m` is isometric to `m` hyperbolic planes if and only if
`V` contains a `Q`-totally-isotropic subspace of half the ambient dimension. -/
theorem equivalent_pi_binaryQuadraticForm_zero_iff_exists_isTotallyIsotropic_two_mul_finrank_eq
    {Q : QuadraticForm K V} (hQ : Q.polarBilin.Nondegenerate) {m : ℕ}
    (hdim : Module.finrank K V = 2 * m) :
    Q.Equivalent (QuadraticMap.pi fun _ : Fin m ↦ binaryQuadraticForm K 0 0) ↔
      ∃ U : Submodule K V, Q.IsTotallyIsotropic U ∧
        2 * Module.finrank K U = Module.finrank K V := by
  rw [equivalent_pi_binaryQuadraticForm_zero_iff_exists_isTotallyIsotropic_finrank_eq hQ hdim]
  exact ⟨fun ⟨U, hU, hUm⟩ ↦ ⟨U, hU, by omega⟩, fun ⟨U, hU, hU2⟩ ↦ ⟨U, hU, by omega⟩⟩

/-- Over a field of characteristic two, the orthogonal sum `Q ⊥ Q` of a finite-dimensional
quadratic form with nondegenerate polar form with itself is hyperbolic: the diagonal is a
totally isotropic subspace equal to its own polar orthogonal complement. -/
theorem equivalent_prod_self_pi_binaryQuadraticForm_zero {Q : QuadraticForm K V}
    (hQ : Q.polarBilin.Nondegenerate) :
    (Q.prod Q).Equivalent
      (QuadraticMap.pi fun _ : Fin (Module.finrank K V) ↦ binaryQuadraticForm K 0 0) :=
  (equivalent_pi_binaryQuadraticForm_zero_iff_exists_isTotallyIsotropic_orthogonal_eq
    (nondegenerate_polarBilin_prod_iff.mpr ⟨hQ, hQ⟩)
    (by rw [Module.finrank_prod, two_mul])).mpr
    ⟨_, Q.isTotallyIsotropic_range_inl_add_inr_prod_self,
      orthogonal_range_inl_add_inr_prod_self hQ.1⟩

end CharTwoField

section PolarKernel

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- In characteristic two, the polar kernel of a finite-dimensional quadratic form has
dimension `finrank K V % 2` if its dimension is at most one
(SGA 7 II, Exposé XII, §1.1). -/
theorem finrank_ker_polarBilin_eq_mod_two_of_le_one [CharP K 2] [FiniteDimensional K V]
    {Q : QuadraticForm K V} (hker : Module.rank K (LinearMap.ker Q.polarBilin) ≤ 1) :
    Module.finrank K (LinearMap.ker Q.polarBilin) = Module.finrank K V % 2 := by
  have hparity := LinearMap.BilinForm.IsAlt.finrank_ker_mod_two Q.isAlt_polarBilin
  have hdim : Module.finrank K (LinearMap.ker Q.polarBilin) ≤ 1 :=
    Module.finrank_le_of_rank_le (by simpa only [Nat.cast_one] using hker)
  lia

/-- In characteristic two, an odd-dimensional quadratic form is nondegenerate exactly when
the polar kernel is a line and the restriction to it is anisotropic
(SGA 7 II, Exposé XII, §1.1). -/
theorem nondegenerate_iff_finrank_ker_polarBilin_eq_one_and_anisotropic_of_odd_finrank
    [CharP K 2] {Q : QuadraticForm K V} (hV : Odd (Module.finrank K V)) :
    Q.Nondegenerate ↔ Module.finrank K (LinearMap.ker Q.polarBilin) = 1 ∧
      (Q.restrict (LinearMap.ker Q.polarBilin)).Anisotropic := by
  obtain ⟨m, hm⟩ := hV
  have : FiniteDimensional K V := Module.finite_of_finrank_eq_succ hm
  constructor
  · intro hQ
    refine ⟨by rw [finrank_ker_polarBilin_eq_mod_two_of_le_one hQ.rank_rad_polar_le, hm]; lia,
      fun x hx ↦ ?_⟩
    have hxrad : (x : V) ∈ Q.radical := mem_radical_iff.mpr
      ⟨(restrict_apply Q _ x).symm.trans hx, LinearMap.mem_ker.mp x.property⟩
    rw [hQ.radical_eq_bot, Submodule.mem_bot] at hxrad
    exact Subtype.ext hxrad
  · rintro ⟨hdim, hA⟩
    refine ⟨(Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_, ?_⟩
    · obtain ⟨hzero, hpolar⟩ := mem_radical_iff.mp hx
      let y : LinearMap.ker Q.polarBilin := ⟨x, LinearMap.mem_ker.mpr hpolar⟩
      exact congrArg Subtype.val (hA y ((restrict_apply Q _ y).trans hzero))
    · rw [← Module.finrank_eq_rank', hdim, Nat.cast_one]

/-- A quadratic form over a field with a one-dimensional, anisotropic polar kernel splits as its
restriction to any complement of that kernel and a unit-scaled square on the kernel line
(SGA 7 II, Exposé XII, §1.1). -/
theorem exists_equivalent_restrict_prod_smul_sq_of_isCompl_ker_polarBilin
    {Q : QuadraticForm K V} (hL : Module.finrank K (LinearMap.ker Q.polarBilin) = 1)
    (hA : (Q.restrict (LinearMap.ker Q.polarBilin)).Anisotropic)
    {W : Submodule K V} (hW : IsCompl W (LinearMap.ker Q.polarBilin)) :
    ∃ a : Kˣ, Q.Equivalent ((Q.restrict W).prod ((a : K) • QuadraticMap.sq)) := by
  let L := LinearMap.ker Q.polarBilin
  have : FiniteDimensional K L := Module.finite_of_finrank_eq_succ hL
  have hdim : Module.finrank K K = Module.finrank K L := (Module.finrank_self K).trans hL.symm
  have hpos : 0 < Module.finrank K L := hL.symm ▸ Nat.one_pos
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have ha : Q (v : V) ≠ 0 := fun h ↦ hv (hA v ((restrict_apply Q L v).trans h))
  have hrep : (Q (v : V) • QuadraticMap.sq).IsRepresentedBy (Q.restrict L) :=
    (isRepresentedBy_smul_sq_iff (Q.restrict L) ha).mpr
      ((represents_iff _ _).mpr ⟨v, restrict_apply _ _ _⟩)
  have horth : LinearMap.BilinForm.orthogonal Q.polarBilin W = L :=
    LinearMap.BilinForm.IsRefl.orthogonal_eq_ker_of_sup_eq_top Q.isRefl_polarBilin hW.sup_eq_top
  have hsplit : Q.Equivalent ((Q.restrict W).prod (Q.restrict L)) :=
    horth ▸ ⟨(IsometryEquiv.prodRestrictOrthogonal Q W (horth.symm ▸ hW)).symm⟩
  refine ⟨Units.mk0 _ ha, hsplit.trans ((Equivalent.refl _).prod ?_)⟩
  simpa only [Units.val_mk0] using (hrep.equivalent_of_finrank_eq hdim).symm

/-- On an even-dimensional space over a field, a quadratic form is nonsingular, that is its polar
bilinear form is nondegenerate, if and only if it is nondegenerate in the sense of
`QuadraticMap.Nondegenerate`. In characteristic two the even dimension is needed: the polar form is
alternating, so its kernel has the parity of the dimension and cannot be a line. -/
theorem nondegenerate_polar_iff_of_even_finrank [FiniteDimensional K V] {Q : QuadraticForm K V}
    (hV : Even (Module.finrank K V)) : Q.polarBilin.Nondegenerate ↔ Q.Nondegenerate := by
  refine ⟨nondegenerate_of_nondegenerate_polarBilin, fun hQ ↦ ?_⟩
  by_cases h2 : (2 : K) = 0
  · have : CharP K 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
    apply (LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot (B := Q.polarBilin)).mpr
    rw [← Submodule.finrank_eq_zero,
      finrank_ker_polarBilin_eq_mod_two_of_le_one hQ.rank_rad_polar_le]
    exact Nat.even_iff.mp hV
  · have := invertibleOfNonzero h2
    exact nondegenerate_polar_iff.mpr hQ

end PolarKernel

end QuadraticMap
