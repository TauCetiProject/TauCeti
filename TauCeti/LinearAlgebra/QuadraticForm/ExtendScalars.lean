/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import TauCeti.LinearAlgebra.QuadraticForm.Binary.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.MvPolynomial
public import TauCeti.LinearAlgebra.TensorProduct.Pi.Basic
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.LinearAlgebra.QuadraticForm.Basis
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
import TauCeti.RingTheory.TensorProduct.IsBaseChange
import TauCeti.Algebra.Algebra.Pi
import TauCeti.Algebra.DualNumber.Matrix
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic
import TauCeti.LinearAlgebra.QuadraticForm.ScalarExtension
import TauCeti.LinearAlgebra.QuadraticForm.Isometry
import TauCeti.Logic.Function.Extend
import TauCeti.RingTheory.MvPolynomial.TrivSqZeroExt

/-!
# Coordinate scalar extension of quadratic forms

For a commutative ring `K`, a commutative `K`-algebra `L` and a quadratic form `Q` on `ι → K`
with `ι` finite, `QuadraticForm.extendScalars L Q` is the quadratic form on `ι → L` given by the
coordinate polynomial of `Q` with its coefficients mapped into `L`:
`x ↦ ∑ᵢ Q(eᵢ) xᵢ² + ∑_{i<j} b_Q(eᵢ, eⱼ) xᵢ xⱼ`, where `b_Q` is the polar form
(Elman--Karpenko--Merkurjev, §7, before Lemma 7.15).

Mathlib's `QuadraticForm.baseChange` needs `2` to be invertible, because it is built from the
associated symmetric bilinear form. The coordinate extension needs no such hypothesis, so it is
the scalar extension used for quadratic forms in characteristic two. A form on an arbitrary space
with a finite basis `b` is extended through its coordinate form `Q.basisRepr b`; the result does
not depend on the basis up to isometry.

The construction extends the Gram matrix of any bilinear form `B` with `B x x = Q x`. The
extension is characterized by its values on vectors with coordinates in `K`
(`QuadraticForm.extendScalars_apply_algebraMap_comp`), because an `L`-quadratic map on `ι → L` is
determined by those values (`QuadraticMap.ext_algebraMap_comp`); every other property below is
derived from this characterization. Anisotropy is not preserved in general: the norm form
`x² + x y + y²` of `𝔽₄ / 𝔽₂` is anisotropic over `𝔽₂` and isotropic over `𝔽₄`.

## Main definitions

* `QuadraticForm.extendScalars L Q`: the coordinate scalar extension of `Q` to `L`.
* `QuadraticForm.extendScalarsOfBasis L Q b`: for a form `Q` on a space `V` with a finite basis
  `b`, the extension of its coordinate form, read on `L ⊗[K] V`.
* `QuadraticMap.IsometryEquiv.extendScalars`: the isometry of extensions induced by an isometry.

## Main results

* `QuadraticMap.ext_algebraMap_comp`: when `ι` is finite, a quadratic map on `ι → L` is determined
  by its values on vectors obtained by applying `algebraMap K L` coordinatewise.
* `QuadraticForm.extendScalars_toQuadraticMap`: the extension of `x ↦ B x x` is read off the Gram
  matrix of `B` mapped into `L`, for every bilinear form `B`.
* `QuadraticForm.extendScalars_apply`, `QuadraticForm.toMvPolynomial_extendScalars`: the
  coordinate formula for the extension; its coordinate polynomial is that of `Q` with the
  coefficients mapped into `L`, and the extension evaluates the coordinate polynomial of `Q`
  (`QuadraticForm.extendScalars_apply_eq_aeval`).
* `QuadraticMap.toMvPolynomial_proj`: the coordinate product `x ↦ xᵢ xⱼ` has polynomial `Xᵢ Xⱼ`.
* `QuadraticMap.range_toMvPolynomialLinearMap`: the polynomials of coordinate quadratic forms are
  exactly the homogeneous polynomials of degree two.
* `QuadraticForm.map_extendScalars`, `QuadraticForm.map_polar_extendScalars`: algebra
  homomorphisms carry values and polar pairings of the extension to `L` to those of the extension
  to their codomain.
* `QuadraticMap.Represents.map_algHom`, `QuadraticMap.Represents.map_of_isFractionRing`: a value
  of the extension to `L` is carried to a value of the extension to `M` by an algebra homomorphism
  `L →ₐ[K] M`, and a value `h ∈ A` of the extension to a model `L` of the fraction ring of `A` to
  a value `f h` of the extension to a field `F`, along any injective algebra map `f : A →ₐ[K] F`.
* `QuadraticForm.natDegree_extendScalars_le`, `QuadraticForm.natDegree_polar_extendScalars_le`:
  over the polynomial ring `K[X]`, the value of the extension at a polynomial vector of degree at
  most `D` has degree at most `2 D`, and the polar pairing of polynomial vectors of degrees at most
  `D₁` and `D₂` has degree at most `D₁ + D₂`.
* `QuadraticForm.algebraMap_comp_mem_radical_extendScalars`: the radical of `Q` lies in the radical
  of every extension.
* `QuadraticForm.represents_extendScalars_of_apply_eq_zero_of_polarBilin_ne_zero`: over a field, a
  form with an isotropic vector outside its polar kernel represents every element of every
  commutative `K`-algebra.
* `QuadraticForm.extendScalars_apply_eq_comp_extendByZero`: restricting `Q` to a coordinate
  hyperplane along a radical vector does not change the values of any extension.
* `QuadraticForm.extendScalars_apply_algebraMap_comp`,
  `QuadraticForm.extendScalars_apply_smul_algebraMap_comp`: the extension agrees with `Q` on
  `K`-points and scales by `c²` along scalars.
* `QuadraticForm.polar_extendScalars_algebraMap_comp_left`: the polar pairing of the extension
  with a vector with coordinates in `K` is the linear form with coefficients `b_Q(a, eᵢ)`.
* `QuadraticForm.extendScalars_apply_inl_add_inr`: over the dual numbers, the coefficient of
  `ε` is the polar pairing.
* `QuadraticForm.polar_map_snd_mulVec_eq_zero_of_dualNumber`: if `1 + ε M` preserves the extension
  to the dual numbers, then `x` and `M x` are orthogonal for the polar form.
* `QuadraticForm.toMatrix'_polarBilin_extendScalars`: the Gram matrix of the polar form of the
  extension is the image of the Gram matrix of the polar form of `Q`.
* `QuadraticForm.extendScalars_self`, `QuadraticForm.extendScalars_extendScalars`: extension to
  `K` is the identity, and extensions along a tower `K → L → M` compose.
* `QuadraticForm.extendScalars_comp`: precomposition with a linear map commutes with extension;
  `QuadraticForm.extendScalars_comp_of_apply_algebraMap_comp` reads the base change as any linear
  map which agrees with the given one on `K`-points;
  `QuadraticForm.extendScalars_comp_extendByZero` is the explicit form for extension by zero along
  a map of coordinates, and `QuadraticForm.extendScalars_comp_funCongrLeft` the one for a
  relabelling of the coordinates.
* `QuadraticForm.extendScalars_prod`: the extension of an orthogonal sum is the orthogonal sum of
  the extensions.
* `QuadraticForm.extendScalars_binaryQuadraticForm`: the extension of `[a, b]` is `[a, b]`; in
  particular the hyperbolic plane `x y` extends to the hyperbolic plane.
* `QuadraticForm.extendScalars_weightedSumSquares`: the extension of a diagonal form is
  diagonal.
* `QuadraticMap.IsometryEquiv.toLinearEquiv_extendScalars`: the underlying linear equivalence of
  the induced isometry.
* `QuadraticMap.IsometryEquiv.extendScalars_refl`, `QuadraticMap.IsometryEquiv.extendScalars_trans`,
  `QuadraticMap.IsometryEquiv.extendScalars_symm`: functoriality of the induced isometries.
* `QuadraticMap.Equivalent.extendScalars`: isometric forms have isometric extensions.
* `QuadraticMap.Isometry.represents_extendScalars`: along an isometry `Q₁ → Q₂`, not necessarily
  injective, every value of the extension of `Q₁` is a value of the extension of `Q₂`.
* `QuadraticForm.nondegenerate_polarBilin_extendScalars_iff`: along an injective map of domains,
  in particular over fields, extension preserves and reflects nonsingularity.
* `QuadraticForm.equivalent_extendScalars_basisRepr`, `QuadraticForm.extendScalarsOfBasis_eq`:
  independence of the chosen basis, up to isometry in coordinates and as an equality on
  `L ⊗[K] V`, where `a ⊗ v` goes to `a² Q(v)` (`QuadraticForm.extendScalarsOfBasis_tmul`).
* `QuadraticForm.not_anisotropic_extendScalars`: isotropy persists under extension.
* `QuadraticForm.extendScalars_comp_piScalarRight`,
  `QuadraticForm.isometryEquivBaseChangeExtendScalars`,
  `QuadraticForm.extendScalarsOfBasis_eq_baseChange`: with `2` invertible, the extension agrees
  with Mathlib's `QuadraticForm.baseChange`.

## References

* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  §7.
-/

public section

noncomputable section

open scoped Matrix Polynomial TensorProduct

open LinearMap (BilinForm)

open QuadraticMap

namespace QuadraticMap

variable {K L N ι : Type*} [CommSemiring K] [CommSemiring L] [Algebra K L]
variable [AddCancelCommMonoid N] [Module L N] [Finite ι]

/-- When `ι` is finite, a quadratic map on `ι → L` is determined by its values on the vectors
obtained from `ι → K` by applying `algebraMap K L` coordinatewise. -/
theorem ext_algebraMap_comp ⦃Q₁ Q₂ : QuadraticMap L (ι → L) N⦄
    (h : ∀ v : ι → K, Q₁ (algebraMap K L ∘ v) = Q₂ (algebraMap K L ∘ v)) : Q₁ = Q₂ :=
  ext_of_span_range_eq_top ((Algebra.linearMap K L).compLeft ι)
    ((IsBaseChange.linearMap K L).finitePow ι).span_range_eq_top h

end QuadraticMap

namespace QuadraticForm

section CommRing

variable {K : Type*} (L : Type*) [CommRing K] [CommRing L] [Algebra K L]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The coordinate scalar extension of a quadratic form `Q` on `ι → K` to a commutative
`K`-algebra `L`: the quadratic form on `ι → L` whose coordinate polynomial is that of `Q` with
coefficients mapped into `L`, `x ↦ ∑ᵢ Q(eᵢ) xᵢ² + ∑_{i<j} b_Q(eᵢ, eⱼ) xᵢ xⱼ`
(`QuadraticForm.extendScalars_apply`).

It is built from the Gram matrix of a bilinear form `B` with `B x x = Q x`; the result does not
depend on the choice of `B` (`QuadraticForm.extendScalars_toQuadraticMap`). Unlike
`QuadraticForm.baseChange`, it does not need `2` to be invertible. -/
def extendScalars (Q : QuadraticForm K (ι → K)) : QuadraticForm L (ι → L) :=
  (Matrix.toBilin' ((BilinForm.toMatrix'
    (LinearMap.BilinMap.toQuadraticMap_surjective Q).choose).map (algebraMap K L))).toQuadraticMap

/-- The extension agrees with `Q` on vectors with coordinates in `K`. This characterizes the
extension, by `QuadraticMap.ext_algebraMap_comp`. -/
@[simp]
theorem extendScalars_apply_algebraMap_comp (Q : QuadraticForm K (ι → K)) (v : ι → K) :
    extendScalars L Q (algebraMap K L ∘ v) = algebraMap K L (Q v) := by
  rw [extendScalars, LinearMap.BilinMap.toQuadraticMap_apply, ← RingHom.map_toBilin'_apply,
    Matrix.toBilin'_toMatrix', ← LinearMap.BilinMap.toQuadraticMap_apply,
    (LinearMap.BilinMap.toQuadraticMap_surjective Q).choose_spec]

/-- A quadratic form on `ι → L` which agrees with `Q` on vectors with coordinates in `K` is the
extension of `Q`. -/
theorem eq_extendScalars_iff {Q : QuadraticForm K (ι → K)} {Q' : QuadraticForm L (ι → L)} :
    Q' = extendScalars L Q ↔ ∀ v : ι → K, Q' (algebraMap K L ∘ v) = algebraMap K L (Q v) :=
  ⟨fun h v ↦ by rw [h, extendScalars_apply_algebraMap_comp],
    fun h ↦ QuadraticMap.ext_algebraMap_comp fun v ↦ by
      rw [h, extendScalars_apply_algebraMap_comp]⟩

/-- The extension scales by `c²` along the scalar multiples of a vector with coordinates in `K`:
`(extendScalars L Q)(c ⊗ v) = c² Q(v)`. -/
theorem extendScalars_apply_smul_algebraMap_comp (Q : QuadraticForm K (ι → K)) (c : L) (v : ι → K) :
    extendScalars L Q (c • (algebraMap K L ∘ v)) = c ^ 2 * algebraMap K L (Q v) := by
  rw [QuadraticMap.map_smul, extendScalars_apply_algebraMap_comp, smul_eq_mul, pow_two]

/-- The extension of `B x x` is computed by extending the Gram matrix of `B`, for every bilinear
form `B`: the definition of `QuadraticForm.extendScalars` does not depend on the chosen bilinear
form. -/
theorem extendScalars_toQuadraticMap (B : BilinForm K (ι → K)) :
    extendScalars L B.toQuadraticMap =
      (Matrix.toBilin' ((BilinForm.toMatrix' B).map (algebraMap K L))).toQuadraticMap := by
  refine ((eq_extendScalars_iff L).2 fun v ↦ ?_).symm
  rw [LinearMap.BilinMap.toQuadraticMap_apply, ← RingHom.map_toBilin'_apply,
    Matrix.toBilin'_toMatrix', LinearMap.BilinMap.toQuadraticMap_apply]

/-- The coordinate formula for the extension:
`x ↦ ∑ᵢ Q(eᵢ) xᵢ² + ∑_{i<j} b_Q(eᵢ, eⱼ) xᵢ xⱼ`, with the coefficients mapped into `L`. -/
theorem extendScalars_apply [LinearOrder ι] (Q : QuadraticForm K (ι → K)) (x : ι → L) :
    extendScalars L Q x =
      ∑ i, algebraMap K L (Q (Pi.single i 1)) * x i ^ 2 +
        ∑ i, ∑ j with i < j,
          algebraMap K L (polar Q (Pi.single i 1) (Pi.single j 1)) * x i * x j := by
  conv_lhs => rw [← QuadraticMap.toQuadraticMap_toBilin Q (Pi.basisFun K ι)]
  rw [extendScalars_toQuadraticMap, LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply]
  simp only [Matrix.map_apply, BilinForm.toMatrix'_apply]
  simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsplit (j : ι) : x i * algebraMap K L
      (Q.toBilin (Pi.basisFun K ι) (Pi.single i 1) (Pi.single j 1)) * x j =
      (if i = j then algebraMap K L (Q (Pi.single i 1)) * x i ^ 2 else 0) +
        if i < j then algebraMap K L (polar Q (Pi.single i 1) (Pi.single j 1)) * x i * x j
        else 0 := by
    rw [← Pi.basisFun_apply K ι i, ← Pi.basisFun_apply K ι j, QuadraticMap.toBilin_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [h, h.ne, ite_false, ite_true, zero_add]
      ring
    · simp only [ite_true, lt_irrefl, ite_false, add_zero]
      ring
    · simp [h.ne', h.not_gt]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The polar form of the extension agrees with the polar form of `Q` on vectors with
coordinates in `K`. -/
@[simp]
theorem polar_extendScalars_algebraMap_comp (Q : QuadraticForm K (ι → K)) (v w : ι → K) :
    polar (extendScalars L Q) (algebraMap K L ∘ v) (algebraMap K L ∘ w) =
      algebraMap K L (polar Q v w) := by
  have hadd : algebraMap K L ∘ v + algebraMap K L ∘ w = algebraMap K L ∘ (v + w) := by
    ext i
    simp
  simp only [polar, hadd, extendScalars_apply_algebraMap_comp, map_sub]

/-- The polar pairing of the extension with a vector `a` with coordinates in `K` is the linear form
on `ι → L` with coefficients `b_Q(a, eᵢ)`. -/
theorem polar_extendScalars_algebraMap_comp_left (Q : QuadraticForm K (ι → K)) (a : ι → K)
    (z : ι → L) :
    polar (extendScalars L Q) (algebraMap K L ∘ a) z =
      (algebraMap K L ∘ fun i ↦ polar Q a (Pi.single i 1)) ⬝ᵥ z := by
  conv_lhs => rw [← Finset.univ_sum_single z]
  rw [← polarBilin_apply_apply, map_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : (Pi.single i (z i) : ι → L) = z i • Pi.single i 1 := by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [hi, map_smul, polarBilin_apply_apply, Pi.single_one_eq_algebraMap_comp K i,
    polar_extendScalars_algebraMap_comp, smul_eq_mul, Function.comp_apply, mul_comm]

/-- Over the dual numbers, the coefficient of `ε` in `Q (v + ε w)` is the polar pairing of
`v` and `w`. -/
theorem extendScalars_apply_inl_add_inr (Q : QuadraticForm K (ι → K)) (v w : ι → K) :
    Q.extendScalars (DualNumber K) (fun j ↦ TrivSqZeroExt.inl (v j) + TrivSqZeroExt.inr (w j)) =
      TrivSqZeroExt.inl (Q v) + TrivSqZeroExt.inr (polar Q v w) := by
  let f := algebraMap K (DualNumber K)
  let ε : DualNumber K := DualNumber.eps
  have hinr (r : K) : TrivSqZeroExt.inr r = ε * f r := by
    rw [DualNumber.inr_eq_smul_eps, mul_comm, TrivSqZeroExt.algebraMap_eq_inl,
      TrivSqZeroExt.inl_mul_eq_smul]
  have hpoint : (fun j ↦ TrivSqZeroExt.inl (v j) + TrivSqZeroExt.inr (w j)) =
      f ∘ v + ε • (f ∘ w) := by
    funext j
    simp only [hinr, f, Pi.add_apply, Pi.smul_apply, Function.comp_apply,
      TrivSqZeroExt.algebraMap_eq_inl, smul_eq_mul]
  rw [hpoint, QuadraticMap.map_add (Q.extendScalars (DualNumber K)),
    extendScalars_apply_algebraMap_comp, extendScalars_apply_smul_algebraMap_comp,
    polar_smul_right, polar_extendScalars_algebraMap_comp]
  simp only [hinr, f, smul_eq_mul, ε, DualNumber.eps_pow_two, zero_mul, add_zero,
    TrivSqZeroExt.algebraMap_eq_inl]

/-- If the matrix `N = 1 + ε M` over the dual numbers preserves the extension of `Q`, then `x` and
`M x` are orthogonal for the polar form of `Q`, for every `x`. -/
theorem polar_map_snd_mulVec_eq_zero_of_dualNumber (Q : QuadraticForm K (ι → K))
    {N : Matrix ι ι (DualNumber K)} (hN : N.map TrivSqZeroExt.fst = 1)
    (h : ∀ x, Q.extendScalars (DualNumber K) (N *ᵥ x) = Q.extendScalars (DualNumber K) x)
    (x : ι → K) : polar Q x (N.map TrivSqZeroExt.snd *ᵥ x) = 0 := by
  have hx : N *ᵥ (algebraMap K (DualNumber K) ∘ x) = fun i ↦
      TrivSqZeroExt.inl (x i) + TrivSqZeroExt.inr ((N.map TrivSqZeroExt.snd *ᵥ x) i) := by
    have hN' : 1 + (N.map TrivSqZeroExt.snd).map TrivSqZeroExt.inr = N := by
      rw [← Matrix.map_one TrivSqZeroExt.inl (TrivSqZeroExt.inl_zero K)
        (TrivSqZeroExt.inl_one K), ← hN]
      ext i j <;> simp
    have h1 := Matrix.one_add_map_inr_mulVec (N.map TrivSqZeroExt.snd) x 0
    simpa only [hN', Pi.zero_apply, TrivSqZeroExt.inr_zero, add_zero, Function.comp_def,
      TrivSqZeroExt.algebraMap_eq_inl] using h1
  have h2 := h (algebraMap K (DualNumber K) ∘ x)
  rw [hx, extendScalars_apply_inl_add_inr, extendScalars_apply_algebraMap_comp] at h2
  simpa [TrivSqZeroExt.algebraMap_eq_inl] using congrArg TrivSqZeroExt.snd h2

/-- The Gram matrix of the polar form of the extension is the image of the Gram matrix of the
polar form of `Q`. -/
@[simp]
theorem toMatrix'_polarBilin_extendScalars (Q : QuadraticForm K (ι → K)) :
    BilinForm.toMatrix' (polarBilin (extendScalars L Q)) =
      (BilinForm.toMatrix' (polarBilin Q)).map (algebraMap K L) := by
  ext i j
  rw [Matrix.map_apply, BilinForm.toMatrix'_apply, BilinForm.toMatrix'_apply,
    polarBilin_apply_apply, polarBilin_apply_apply, Pi.single_one_eq_algebraMap_comp K i,
    Pi.single_one_eq_algebraMap_comp K j, polar_extendScalars_algebraMap_comp]

/-- The coordinate polynomial of the extension is the coordinate polynomial of `Q` with its
coefficients mapped into `L`. -/
theorem toMvPolynomial_extendScalars (Q : QuadraticForm K (ι → K)) :
    (extendScalars L Q).toMvPolynomial = MvPolynomial.map (algebraMap K L) Q.toMvPolynomial := by
  rw [toMvPolynomial_def, toMvPolynomial_def, map_add, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.single_one_eq_algebraMap_comp K i, extendScalars_apply_algebraMap_comp]
    simp
  · refine Finset.sum_congr rfl fun ij _ ↦ ?_
    induction ij using Sym2.ind with
    | _ i j =>
      simp only [Sym2.lift_mk]
      rw [Pi.single_one_eq_algebraMap_comp K i,
        Pi.single_one_eq_algebraMap_comp K j, polar_extendScalars_algebraMap_comp]
      simp

/-- The extension evaluates the coordinate polynomial of `Q` at points of `L`. -/
theorem extendScalars_apply_eq_aeval (Q : QuadraticForm K (ι → K)) (x : ι → L) :
    extendScalars L Q x = MvPolynomial.aeval x Q.toMvPolynomial := by
  rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map, ← toMvPolynomial_extendScalars,
    eval_toMvPolynomial]

/-- The quadratic form `x ↦ xᵢ xⱼ` has the coordinate polynomial `Xᵢ Xⱼ`. -/
@[simp]
theorem _root_.QuadraticMap.toMvPolynomial_proj (i j : ι) :
    (proj i j : QuadraticForm K (ι → K)).toMvPolynomial = MvPolynomial.X i * MvPolynomial.X j := by
  -- evaluate the extension of the form to `MvPolynomial ι K` at the vector of variables
  have h : proj i j = extendScalars (MvPolynomial ι K) (proj i j : QuadraticForm K (ι → K)) :=
    (eq_extendScalars_iff _).2 fun v ↦ by simp
  rw [← MvPolynomial.aeval_X_left_apply (toMvPolynomial _), ← extendScalars_apply_eq_aeval, ← h,
    proj_apply]

/-- **Quadratic forms are the homogeneous polynomials of degree two**: over any commutative ring,
the coordinate polynomials of the quadratic forms on `ι → K` are exactly the homogeneous
polynomials of degree two. -/
@[simp]
theorem _root_.QuadraticMap.range_toMvPolynomialLinearMap :
    (toMvPolynomialLinearMap K ι).range = MvPolynomial.homogeneousSubmodule ι K 2 := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨Q, rfl⟩
    simpa using Q.toMvPolynomial_isHomogeneous
  · rw [← MvPolynomial.homogeneousSubmodule_one_pow, pow_two,
      MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact ⟨proj i j, by simp⟩

/-- Every homogeneous polynomial of degree two is the coordinate polynomial of a quadratic form. -/
theorem _root_.MvPolynomial.IsHomogeneous.exists_toMvPolynomial_eq {f : MvPolynomial ι K}
    (hf : f.IsHomogeneous 2) : ∃ Q : QuadraticForm K (ι → K), Q.toMvPolynomial = f := by
  simpa [← MvPolynomial.mem_homogeneousSubmodule, ← range_toMvPolynomialLinearMap] using hf

/-- The partial derivative in coordinate `i` at `x` is the polar pairing of `x`
with the `i`-th basis vector. -/
@[simp]
theorem _root_.QuadraticMap.eval_pderiv_toMvPolynomial (Q : QuadraticForm K (ι → K))
    (x : ι → K) (i : ι) :
    MvPolynomial.eval x (MvPolynomial.pderiv i Q.toMvPolynomial) =
      Q.polarBilin x (Pi.single i 1) := by
  let e : ι → K := Pi.single i 1
  have h := MvPolynomial.aeval_inl_add_inr Q.toMvPolynomial x e
  rw [← Q.extendScalars_apply_eq_aeval (DualNumber K), Q.extendScalars_apply_inl_add_inr] at h
  simpa [e, Pi.single_apply] using (congrArg TrivSqZeroExt.snd h).symm

/-- An algebra homomorphism `L →ₐ[K] M` carries values of the extension to `L` to values of the
extension to `M`. -/
theorem map_extendScalars {M : Type*} [CommRing M] [Algebra K M] (Q : QuadraticForm K (ι → K))
    (f : L →ₐ[K] M) (x : ι → L) : f (extendScalars L Q x) = extendScalars M Q (f ∘ x) := by
  rw [extendScalars_apply_eq_aeval, extendScalars_apply_eq_aeval, MvPolynomial.comp_aeval_apply]
  rfl

/-- An algebra homomorphism `L →ₐ[K] M` carries polar pairings of the extension to `L` to polar
pairings of the extension to `M`. -/
theorem map_polar_extendScalars {M : Type*} [CommRing M] [Algebra K M]
    (Q : QuadraticForm K (ι → K)) (f : L →ₐ[K] M) (x y : ι → L) :
    f (polar (extendScalars L Q) x y) = polar (extendScalars M Q) (f ∘ x) (f ∘ y) := by
  have hadd : f ∘ (x + y) = f ∘ x + f ∘ y := funext fun i ↦ map_add f (x i) (y i)
  simp only [polar, map_sub, map_extendScalars, hadd]

variable {L} in
/-- An algebra homomorphism `L →ₐ[K] M` carries values of the extension of `Q` to `L` to values of
its extension to `M`. -/
theorem _root_.QuadraticMap.Represents.map_algHom {M : Type*} [CommRing M] [Algebra K M]
    {Q : QuadraticForm K (ι → K)} {a : L} (ha : (extendScalars L Q).Represents a)
    (f : L →ₐ[K] M) : (extendScalars M Q).Represents (f a) := by
  obtain ⟨v, rfl⟩ := (represents_iff _ _).1 ha
  exact (represents_iff _ _).2 ⟨f ∘ v, (map_extendScalars L Q f v).symm⟩

variable {L} in
/-- A value `h ∈ A` of the extension of `Q` to a model `L` of the fraction ring of `A` maps, along
any injective `K`-algebra map `f : A →ₐ[K] F` into a field, to a value of the extension of `Q`
to `F`. -/
theorem _root_.QuadraticMap.Represents.map_of_isFractionRing {A : Type*} [CommRing A]
    [Algebra K A] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L] {F : Type*} [Field F]
    [Algebra K F] {Q : QuadraticForm K (ι → K)} {h : A}
    (hv : (extendScalars L Q).Represents (algebraMap A L h)) {f : A →ₐ[K] F}
    (hf : Function.Injective f) : (extendScalars F Q).Represents (f h) := by
  have hφ := hv.map_algHom (IsLocalization.liftAlgHom (M := nonZeroDivisors A)
    fun y ↦ IsFractionRing.isUnit_map_of_injective hf y)
  rwa [IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe] at hφ

/-- The value of the extension of `Q` to the polynomial ring `K[X]` at a polynomial vector of
degree at most `D` has degree at most `2 D`. -/
theorem natDegree_extendScalars_le (Q : QuadraticForm K (ι → K)) {r : ι → K[X]} {D : ℕ}
    (hr : ∀ i, (r i).natDegree ≤ D) : (extendScalars K[X] Q r).natDegree ≤ 2 * D := by
  rw [extendScalars_apply_eq_aeval]
  exact MvPolynomial.aeval_natDegree_le _ Q.totalDegree_toMvPolynomial_le r hr

/-- The polar pairing of the extension of `Q` to the polynomial ring `K[X]` at polynomial vectors
of degrees at most `D₁` and `D₂` has degree at most `D₁ + D₂`. -/
theorem natDegree_polar_extendScalars_le (Q : QuadraticForm K (ι → K)) {x y : ι → K[X]}
    {D₁ D₂ : ℕ} (hx : ∀ i, (x i).natDegree ≤ D₁) (hy : ∀ i, (y i).natDegree ≤ D₂) :
    (polar (extendScalars K[X] Q) x y).natDegree ≤ D₁ + D₂ := by
  rw [← polarBilin_apply_apply, ← Matrix.toBilin'_toMatrix' (polarBilin (extendScalars K[X] Q)),
    toMatrix'_polarBilin_extendScalars]
  exact Matrix.natDegree_toBilin'_map_le _ hx hy

/-- A vector of the radical of `Q` lies in the radical of every extension of `Q`. -/
theorem algebraMap_comp_mem_radical_extendScalars {Q : QuadraticForm K (ι → K)} {e : ι → K}
    (he : e ∈ Q.radical) : algebraMap K L ∘ e ∈ (extendScalars L Q).radical := by
  obtain ⟨he0, hpe⟩ := mem_radical_iff.mp he
  refine mem_radical_iff.mpr ⟨by rw [extendScalars_apply_algebraMap_comp, he0, map_zero],
    LinearMap.pi_ext fun i c ↦ ?_⟩
  have hsingle : (Pi.single i c : ι → L) = c • (algebraMap K L ∘ Pi.single i 1) := by
    rw [← Pi.single_one_eq_algebraMap_comp K i, ← Pi.single_smul, smul_eq_mul, mul_one]
  have hpol : polar Q e (Pi.single i 1) = 0 := by
    rw [← polarBilin_apply_apply, hpe, LinearMap.zero_apply]
  simp [hsingle, polar_extendScalars_algebraMap_comp, hpol]

/-- Precomposition commutes with extension along any `L`-linear map `g` which agrees with a
`K`-linear map `f` on vectors with coordinates in `K`: then the extension of `Q ∘ f` is the
extension of `Q` composed with `g`. -/
theorem extendScalars_comp_of_apply_algebraMap_comp (Q : QuadraticForm K (ι → K))
    {f : (κ → K) →ₗ[K] ι → K} {g : (κ → L) →ₗ[L] ι → L}
    (h : ∀ v, g (algebraMap K L ∘ v) = algebraMap K L ∘ f v) :
    extendScalars L (Q.comp f) = (extendScalars L Q).comp g :=
  ((eq_extendScalars_iff L).2 fun v ↦ by
    rw [QuadraticMap.comp_apply, QuadraticMap.comp_apply, h,
      extendScalars_apply_algebraMap_comp]).symm

/-- Extension by zero along a map `s : κ → ι` commutes with extension of scalars: composing `Q`
with extension by zero along `s` and then extending gives the extension of `Q` composed with
extension by zero along `s`. For injective `s` (such as `Subtype.val`), this says that restricting
`Q` to the vectors supported on the range of `s` commutes with extension of scalars. -/
theorem extendScalars_comp_extendByZero (Q : QuadraticForm K (ι → K)) (s : κ → ι) :
    extendScalars L (Q.comp (Function.ExtendByZero.linearMap K K s)) =
      (extendScalars L Q).comp (Function.ExtendByZero.linearMap L L s) :=
  extendScalars_comp_of_apply_algebraMap_comp L Q fun v ↦ by
    funext j
    rw [Function.ExtendByZero.linearMap_apply,
      ← Function.comp_extend_zero (algebraMap K L) (map_zero _), Function.comp_apply,
      Function.comp_apply, Function.ExtendByZero.linearMap_apply]

/-- Restricting `Q` to the coordinate hyperplane `x k = 0` does not change the values of any
extension of `Q`: subtracting from `x` the multiple `c • e` of a vector `e` of the radical of `Q`
with the same `k`-th coordinate moves `x` into the hyperplane without changing the value. -/
theorem extendScalars_apply_eq_comp_extendByZero {Q : QuadraticForm K (ι → K)} {e : ι → K}
    (he : e ∈ Q.radical) {k : ι} {x : ι → L} {c : L} (hk : c * algebraMap K L (e k) = x k) :
    extendScalars L Q x =
      extendScalars L (Q.comp (Function.ExtendByZero.linearMap K K (Subtype.val (p := (· ≠ k)))))
        ((x - c • (algebraMap K L ∘ e)) ∘ Subtype.val) := by
  rw [extendScalars_comp_extendByZero]
  exact apply_eq_comp_extendByZero_of_mem_radical
    (Submodule.smul_mem _ c (algebraMap_comp_mem_radical_extendScalars L he))
    (by rw [Pi.smul_apply, Function.comp_apply, smul_eq_mul, hk])

/-- Extending scalars from `K` to itself does nothing. -/
@[simp]
theorem extendScalars_self (Q : QuadraticForm K (ι → K)) : extendScalars K Q = Q :=
  ((eq_extendScalars_iff K).2 fun v ↦ by simp).symm

/-- Extending scalars along a tower `K → L → M` in two steps is extending them in one step. -/
@[simp]
theorem extendScalars_extendScalars (M : Type*) [CommRing M] [Algebra K M] [Algebra L M]
    [IsScalarTower K L M] (Q : QuadraticForm K (ι → K)) :
    extendScalars M (extendScalars L Q) = extendScalars M Q := by
  refine (eq_extendScalars_iff M).2 fun v ↦ ?_
  have hcomp : algebraMap K M ∘ v = algebraMap L M ∘ (algebraMap K L ∘ v) := by
    ext i
    simp [← IsScalarTower.algebraMap_apply]
  rw [hcomp, extendScalars_apply_algebraMap_comp, extendScalars_apply_algebraMap_comp,
    ← IsScalarTower.algebraMap_apply]

@[simp]
theorem extendScalars_zero : extendScalars L (0 : QuadraticForm K (ι → K)) = 0 :=
  ((eq_extendScalars_iff L).2 fun v ↦ by simp).symm

@[simp]
theorem extendScalars_add (Q₁ Q₂ : QuadraticForm K (ι → K)) :
    extendScalars L (Q₁ + Q₂) = extendScalars L Q₁ + extendScalars L Q₂ :=
  ((eq_extendScalars_iff L).2 fun v ↦ by simp).symm

@[simp]
theorem extendScalars_smul (c : K) (Q : QuadraticForm K (ι → K)) :
    extendScalars L (c • Q) = algebraMap K L c • extendScalars L Q :=
  ((eq_extendScalars_iff L).2 fun v ↦ by simp [Algebra.smul_def]).symm

/-- The extension of a diagonal form is the diagonal form with the coefficients mapped into
`L`. -/
@[simp]
theorem extendScalars_weightedSumSquares (w : ι → K) :
    extendScalars L (weightedSumSquares K w) = weightedSumSquares L (algebraMap K L ∘ w) :=
  ((eq_extendScalars_iff L).2 fun v ↦ by simp [weightedSumSquares_apply]).symm

/-- The extension of the binary form `[a, b] = a x² + x y + b y²` is `[a, b]` with the
coefficients mapped into `L`; the mixed term `x y` survives. In particular the hyperbolic plane
`x y = [0, 0]` extends to the hyperbolic plane. -/
@[simp]
theorem extendScalars_binaryQuadraticForm (a b : K) :
    extendScalars L (TauCeti.binaryQuadraticForm K a b) =
      TauCeti.binaryQuadraticForm L (algebraMap K L a) (algebraMap K L b) :=
  ((eq_extendScalars_iff L).2 fun v ↦ by simp [TauCeti.binaryQuadraticForm_apply]).symm

/-- Read on `L ⊗[K] (ι → K)`, the extension sends `c ⊗ v` to `c² Q(v)`. -/
theorem extendScalars_piScalarRight_tmul (Q : QuadraticForm K (ι → K)) (c : L) (v : ι → K) :
    extendScalars L Q (TensorProduct.piScalarRight K L L ι (c ⊗ₜ v)) =
      c ^ 2 * algebraMap K L (Q v) := by
  rw [TensorProduct.piScalarRight_tmul_eq_smul, extendScalars_apply_smul_algebraMap_comp]

/-- Precomposition with a linear map commutes with extension: the extension of `Q ∘ f` is the
extension of `Q` composed with the base change of `f`, read in coordinates. -/
theorem extendScalars_comp (Q : QuadraticForm K (κ → K)) (f : (ι → K) →ₗ[K] κ → K) :
    extendScalars L (Q.comp f) = (extendScalars L Q).comp
      ((TensorProduct.piScalarRight K L L κ).toLinearMap ∘ₗ f.baseChange L ∘ₗ
        (TensorProduct.piScalarRight K L L ι).symm.toLinearMap) :=
  extendScalars_comp_of_apply_algebraMap_comp L Q fun v ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.coe_toLinearMap, TensorProduct.piScalarRight_symm_algebraMap_comp,
      LinearMap.baseChange_tmul, TensorProduct.piScalarRight_one_tmul]

/-- Relabelling the coordinates commutes with extension: for `e : κ ≃ ι`, the extension of the form
`x ↦ Q (x ∘ e)` on `ι → K` is the form `x ↦ (extendScalars L Q) (x ∘ e)` on `ι → L`. -/
theorem extendScalars_comp_funCongrLeft (Q : QuadraticForm K (κ → K)) (e : κ ≃ ι) :
    extendScalars L (Q.comp (LinearEquiv.funCongrLeft K K e).toLinearMap) =
      (extendScalars L Q).comp (LinearEquiv.funCongrLeft L L e).toLinearMap :=
  extendScalars_comp_of_apply_algebraMap_comp L Q fun v ↦ by
    funext i
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply,
      LinearMap.funLeft_apply, Function.comp_apply]

/-- The extension of an orthogonal sum `Q₁ ⊥ Q₂`, written in the coordinates `ι ⊕ κ`, is the
orthogonal sum of the extensions. -/
theorem extendScalars_prod (Q₁ : QuadraticForm K (ι → K)) (Q₂ : QuadraticForm K (κ → K)) :
    extendScalars L
        ((Q₁.prod Q₂).comp (LinearEquiv.sumArrowLequivProdArrow ι κ K K).toLinearMap) =
      ((extendScalars L Q₁).prod (extendScalars L Q₂)).comp
        (LinearEquiv.sumArrowLequivProdArrow ι κ L L).toLinearMap := by
  refine ((eq_extendScalars_iff L).2 fun v ↦ ?_).symm
  simp [LinearEquiv.sumArrowLequivProdArrow, Equiv.sumArrowEquivProdArrow, Function.comp_assoc]

/-- An isometry `Q₁ ≅ Q₂` of quadratic forms on coordinate spaces induces an isometry of their
extensions to `L`. The underlying linear equivalence is the scalar extension
`LinearEquiv.extendScalarsPi` of the given one; it carries `algebraMap K L ∘ v` to
`algebraMap K L ∘ e v`. -/
def _root_.QuadraticMap.IsometryEquiv.extendScalars {Q₁ : QuadraticForm K (ι → K)}
    {Q₂ : QuadraticForm K (κ → K)} (e : Q₁.IsometryEquiv Q₂) :
    (QuadraticForm.extendScalars L Q₁).IsometryEquiv (QuadraticForm.extendScalars L Q₂) where
  toLinearEquiv := e.toLinearEquiv.extendScalarsPi L
  map_app' x := by
    have h : (QuadraticForm.extendScalars L Q₂).comp
        (e.toLinearEquiv.extendScalarsPi L).toLinearMap = QuadraticForm.extendScalars L Q₁ := by
      refine (eq_extendScalars_iff L).2 fun v ↦ ?_
      rw [QuadraticMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.extendScalarsPi_apply_algebraMap_comp, extendScalars_apply_algebraMap_comp,
        QuadraticMap.IsometryEquiv.coe_toLinearEquiv, e.map_app]
    exact DFunLike.congr_fun h x

/-- The linear equivalence underlying the induced isometry of extensions is the scalar extension
`LinearEquiv.extendScalarsPi` of the linear equivalence underlying the given isometry. -/
@[simp]
theorem _root_.QuadraticMap.IsometryEquiv.toLinearEquiv_extendScalars
    {Q₁ : QuadraticForm K (ι → K)} {Q₂ : QuadraticForm K (κ → K)} (e : Q₁.IsometryEquiv Q₂) :
    (e.extendScalars L).toLinearEquiv = e.toLinearEquiv.extendScalarsPi L :=
  (rfl)

/-- The induced isometry of extensions carries a vector with coordinates in `K` to the image of
that vector. -/
@[simp]
theorem _root_.QuadraticMap.IsometryEquiv.extendScalars_apply_algebraMap_comp
    {Q₁ : QuadraticForm K (ι → K)} {Q₂ : QuadraticForm K (κ → K)} (e : Q₁.IsometryEquiv Q₂)
    (v : ι → K) : e.extendScalars L (algebraMap K L ∘ v) = algebraMap K L ∘ e v :=
  e.toLinearEquiv.extendScalarsPi_apply_algebraMap_comp L v

/-- The identity isometry induces the identity isometry of extensions. -/
@[simp]
theorem _root_.QuadraticMap.IsometryEquiv.extendScalars_refl (Q : QuadraticForm K (ι → K)) :
    (QuadraticMap.IsometryEquiv.refl Q).extendScalars L =
      QuadraticMap.IsometryEquiv.refl (extendScalars L Q) :=
  DFunLike.ext _ _ fun x ↦ by
    rw [← QuadraticMap.IsometryEquiv.coe_toLinearEquiv,
      QuadraticMap.IsometryEquiv.toLinearEquiv_extendScalars]
    exact DFunLike.congr_fun (LinearEquiv.extendScalarsPi_refl (R := K) L) x

/-- A composite of isometries induces the composite of the induced isometries. -/
theorem _root_.QuadraticMap.IsometryEquiv.extendScalars_trans {μ : Type*} [Fintype μ]
    [DecidableEq μ] {Q₁ : QuadraticForm K (ι → K)} {Q₂ : QuadraticForm K (κ → K)}
    {Q₃ : QuadraticForm K (μ → K)} (e : Q₁.IsometryEquiv Q₂) (f : Q₂.IsometryEquiv Q₃) :
    (e.trans f).extendScalars L = (e.extendScalars L).trans (f.extendScalars L) :=
  DFunLike.ext _ _ fun x ↦ by
    rw [← QuadraticMap.IsometryEquiv.coe_toLinearEquiv,
      QuadraticMap.IsometryEquiv.toLinearEquiv_extendScalars]
    exact DFunLike.congr_fun (e.toLinearEquiv.extendScalarsPi_trans L f.toLinearEquiv) x

/-- The inverse of an isometry induces the inverse of the induced isometry. -/
theorem _root_.QuadraticMap.IsometryEquiv.extendScalars_symm {Q₁ : QuadraticForm K (ι → K)}
    {Q₂ : QuadraticForm K (κ → K)} (e : Q₁.IsometryEquiv Q₂) :
    e.symm.extendScalars L = (e.extendScalars L).symm :=
  DFunLike.ext _ _ fun x ↦ by
    rw [← QuadraticMap.IsometryEquiv.coe_toLinearEquiv,
      QuadraticMap.IsometryEquiv.toLinearEquiv_extendScalars]
    exact DFunLike.congr_fun (e.toLinearEquiv.extendScalarsPi_symm L) x

/-- Isometric forms have isometric extensions. -/
theorem _root_.QuadraticMap.Equivalent.extendScalars {Q₁ : QuadraticForm K (ι → K)}
    {Q₂ : QuadraticForm K (κ → K)} (h : Q₁.Equivalent Q₂) :
    (QuadraticForm.extendScalars L Q₁).Equivalent (QuadraticForm.extendScalars L Q₂) :=
  let ⟨e⟩ := h
  ⟨e.extendScalars L⟩

/-- An isometry `Q₁ → Q₂` of forms on coordinate spaces, not necessarily injective, carries values
to values after extension: every value of the extension of `Q₁` to `L` is a value of the extension
of `Q₂` to `L`. -/
theorem _root_.QuadraticMap.Isometry.represents_extendScalars {Q₁ : QuadraticForm K (ι → K)}
    {Q₂ : QuadraticForm K (κ → K)} (f : Q₁ →qᵢ Q₂) (x : ι → L) :
    (QuadraticForm.extendScalars L Q₂).Represents (QuadraticForm.extendScalars L Q₁ x) := by
  have h : Q₁ = Q₂.comp f.toLinearMap := QuadraticMap.ext fun y ↦ (f.map_app y).symm
  rw [h, extendScalars_comp, represents_iff]
  exact Set.mem_range_self _

/-- The extension of a form on a space with a finite basis, computed in the coordinates of a
basis, does not depend on the basis up to isometry. -/
theorem equivalent_extendScalars_basisRepr {V : Type*} [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (b : Module.Basis ι K V) (b' : Module.Basis κ K V) :
    (extendScalars L (Q.basisRepr b)).Equivalent (extendScalars L (Q.basisRepr b')) :=
  ⟨((Q.isometryEquivBasisRepr b).symm.trans (Q.isometryEquivBasisRepr b')).extendScalars L⟩

/-- If `Q` is isotropic over `K`, then its extension is isotropic over any faithful
`K`-algebra. -/
theorem not_anisotropic_extendScalars [FaithfulSMul K L] {Q : QuadraticForm K (ι → K)}
    (hQ : ¬ Q.Anisotropic) : ¬ (extendScalars L Q).Anisotropic := by
  intro h
  refine hQ fun v hv ↦ ?_
  have hinj := FaithfulSMul.algebraMap_injective K L
  have : algebraMap K L ∘ v = 0 := h _ (by rw [extendScalars_apply_algebraMap_comp, hv, map_zero])
  ext i
  exact hinj (by simpa using congr_fun this i)

/-- The extension of `Q` is anisotropic exactly when the coordinate polynomial of `Q`, with its
coefficients mapped into `L`, is anisotropic. -/
theorem anisotropic_extendScalars_iff_map_toMvPolynomial {Q : QuadraticForm K (ι → K)} :
    (extendScalars L Q).Anisotropic ↔
      (MvPolynomial.map (algebraMap K L) Q.toMvPolynomial).Anisotropic := by
  rw [← anisotropic_toMvPolynomial_iff, toMvPolynomial_extendScalars]

/-- With `2` invertible, the coordinate extension, read on `L ⊗[K] (ι → K)`, is Mathlib's
`QuadraticForm.baseChange`. -/
theorem extendScalars_comp_piScalarRight [Invertible (2 : K)] (Q : QuadraticForm K (ι → K)) :
    (extendScalars L Q).comp (TensorProduct.piScalarRight K L L ι).toLinearMap =
      Q.baseChange L :=
  baseChange_ext fun v ↦ by
    rw [QuadraticMap.comp_apply, LinearEquiv.coe_toLinearMap,
      TensorProduct.piScalarRight_one_tmul,
      extendScalars_apply_algebraMap_comp, baseChange_tmul, mul_one,
      Algebra.algebraMap_eq_smul_one]

/-- With `2` invertible, the coordinate extension is isometric to Mathlib's
`QuadraticForm.baseChange`, through the identification `L ⊗[K] (ι → K) ≃ (ι → L)`. -/
def isometryEquivBaseChangeExtendScalars [Invertible (2 : K)] (Q : QuadraticForm K (ι → K)) :
    (Q.baseChange L).IsometryEquiv (extendScalars L Q) where
  toLinearEquiv := TensorProduct.piScalarRight K L L ι
  map_app' x := DFunLike.congr_fun (extendScalars_comp_piScalarRight L Q) x

@[simp]
theorem isometryEquivBaseChangeExtendScalars_tmul [Invertible (2 : K)]
    (Q : QuadraticForm K (ι → K)) (c : L) (v : ι → K) :
    isometryEquivBaseChangeExtendScalars L Q (c ⊗ₜ v) = c • (algebraMap K L ∘ v) := by
  rw [← QuadraticMap.IsometryEquiv.coe_toLinearEquiv]
  simp only [isometryEquivBaseChangeExtendScalars]
  ext i
  simp [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
    Algebra.smul_def, mul_comm]

section Basis

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The scalar extension of a quadratic form `Q` on a space `V` with a finite basis `b` to
`L ⊗[K] V`: the coordinate extension of `Q.basisRepr b`, transported along the base change of the
coordinates of `b`. It does not depend on `b` (`QuadraticForm.extendScalarsOfBasis_eq`). -/
def extendScalarsOfBasis (Q : QuadraticForm K V) (b : Module.Basis ι K V) :
    QuadraticForm L (L ⊗[K] V) :=
  (extendScalars L (Q.basisRepr b)).comp
    ((TensorProduct.piScalarRight K L L ι).toLinearMap ∘ₗ b.equivFun.toLinearMap.baseChange L)

/-- The scalar extension through a basis sends `c ⊗ v` to `c² Q(v)`. -/
@[simp]
theorem extendScalarsOfBasis_tmul (Q : QuadraticForm K V) (b : Module.Basis ι K V) (c : L)
    (v : V) : extendScalarsOfBasis L Q b (c ⊗ₜ v) = c ^ 2 * algebraMap K L (Q v) := by
  rw [extendScalarsOfBasis, QuadraticMap.comp_apply, LinearMap.comp_apply,
    LinearMap.baseChange_tmul, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    extendScalars_piScalarRight_tmul, ← (Q.isometryEquivBasisRepr b).map_app v]
  rfl

/-- **Independence of the basis.** The scalar extension through a basis does not depend on the
basis: both extensions send `c ⊗ v` to `c² Q(v)`, and quadratic forms on `L ⊗[K] V` agreeing on
pure tensors are equal. -/
theorem extendScalarsOfBasis_eq (Q : QuadraticForm K V) (b : Module.Basis ι K V)
    (b' : Module.Basis κ K V) : extendScalarsOfBasis L Q b = extendScalarsOfBasis L Q b' :=
  baseChange_ext fun v ↦ by rw [extendScalarsOfBasis_tmul, extendScalarsOfBasis_tmul]

/-- With `2` invertible, the scalar extension through a basis is Mathlib's
`QuadraticForm.baseChange`. -/
theorem extendScalarsOfBasis_eq_baseChange [Invertible (2 : K)] (Q : QuadraticForm K V)
    (b : Module.Basis ι K V) : extendScalarsOfBasis L Q b = Q.baseChange L :=
  baseChange_ext fun v ↦ by
    rw [extendScalarsOfBasis_tmul, baseChange_tmul, one_pow, one_mul, mul_one,
      Algebra.algebraMap_eq_smul_one]

end Basis

end CommRing

section Field

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Nondegeneracy in coordinates is preserved and reflected by scalar extension
from a field to a nonzero reduced algebra. -/
@[simp]
theorem nondegenerate_extendScalars_iff (A : Type*) [CommRing A] [Algebra K A]
    [Nontrivial A] [IsReduced A] (Q : QuadraticForm K (ι → K)) :
    (Q.extendScalars A).Nondegenerate ↔ Q.Nondegenerate := by
  let e := TensorProduct.piScalarRight K A A ι
  have he : (Q.extendScalars A).comp e.toLinearMap = Q.scalarExtension A :=
    eq_scalarExtension_iff.mpr fun v ↦ by
      rw [QuadraticMap.comp_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.piScalarRight_one_tmul, extendScalars_apply_algebraMap_comp]
  have hnd := ((Q.extendScalars A).isometryEquivOfCompLinearEquiv e).nondegenerate_iff
  simpa only [he, nondegenerate_scalarExtension_iff] using hnd

/-- A quadratic form with an isotropic vector `x` outside the kernel of its polar form represents
every element of every commutative `K`-algebra after extension of scalars: if `b_Q(x, y) = 1`, then
`Q((c - Q(y)) x + y) = c`. -/
theorem represents_extendScalars_of_apply_eq_zero_of_polarBilin_ne_zero
    {Q : QuadraticForm K (ι → K)} {x : ι → K} (hx : Q x = 0) (hpx : polarBilin Q x ≠ 0)
    (L : Type*) [CommRing L] [Algebra K L] (c : L) : (extendScalars L Q).Represents c := by
  obtain ⟨y, hxy⟩ := LinearMap.surjective_iff_ne_zero.mpr hpx 1
  rw [polarBilin_apply_apply] at hxy
  refine represents_of_apply_eq_zero_of_isUnit_polar _ (x := algebraMap K L ∘ x)
    (y := algebraMap K L ∘ y) ?_ ?_ c
  · rw [extendScalars_apply_algebraMap_comp, hx, map_zero]
  · rw [polar_extendScalars_algebraMap_comp, hxy, map_one]
    exact isUnit_one

end Field

section IsDomain

variable {K : Type*} (L : Type*) [CommRing K] [IsDomain K] [CommRing L] [IsDomain L]
variable [Algebra K L] [FaithfulSMul K L] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Extension from a domain to a domain along an injective algebra map preserves and reflects
nonsingularity: the polar form of the extension is nondegenerate exactly when the polar form of
`Q` is. This covers every extension of fields. -/
theorem nondegenerate_polarBilin_extendScalars_iff {Q : QuadraticForm K (ι → K)} :
    (polarBilin (extendScalars L Q)).Nondegenerate ↔ (polarBilin Q).Nondegenerate := by
  refine BilinForm.nondegenerate_toMatrix'_iff.symm.trans
    (Iff.trans ?_ BilinForm.nondegenerate_toMatrix'_iff)
  rw [Matrix.nondegenerate_iff_det_ne_zero, Matrix.nondegenerate_iff_det_ne_zero,
    toMatrix'_polarBilin_extendScalars, ← (algebraMap K L).mapMatrix_apply,
    ← RingHom.map_det, ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K L)]

end IsDomain

end QuadraticForm
