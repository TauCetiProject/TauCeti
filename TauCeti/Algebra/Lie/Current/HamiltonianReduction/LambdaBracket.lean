/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.HamiltonianReduction.DrinfeldSokolov
public import TauCeti.Algebra.Lie.Current.LambdaBracket
public import TauCeti.Algebra.Lie.Current.PolynomialConnection
public import TauCeti.Algebra.Lie.Killing.InvariantForm
public import TauCeti.RingTheory.DifferentialPolynomial.LambdaBracket.Virasoro
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Oper.LambdaBracket
import TauCeti.Algebra.Lie.Current.HamiltonianReduction.Virasoro

/-!
# The λ-bracket of the Drinfeld–Sokolov reduction

Let `𝔤` be a split semisimple Lie algebra over a field `K` of characteristic zero with principal
`sl₂` triple `(2ρ^∨, e, f)`, let `κ` be a nondegenerate invariant form on `𝔤`, and let `p` be a
basis of `ker (ad e)`. A connection `d + A dt` for which `A - f` has nonnegative weight for
`ad (2ρ^∨)`, that is, a connection in the level set of the reduction, has a normal form
`d + (f + ∑ j, q_j(t) ⊗ p_j) dt`. Its coefficients `q_j` are the Drinfeld–Sokolov coordinates of the
connection, and the functions of tuples `q` carry the Drinfeld–Sokolov bracket
`TauCeti.CurrentAlgebra.drinfeldSokolovOperPoisson`, a Poisson bracket on the topological algebra
`TauCeti.LaurentCoordinateAlgebra ν K`. This file constructs a λ-bracket on the differential
polynomials in the `q_j` and proves that it computes the Drinfeld–Sokolov brackets of all modes, the
functions `q ↦ Res tᵐ P(q) dt` of differential polynomials `P`.

**Construction.** The reduction of a connection in the level set to its normal form makes sense over
every commutative differential `K`-algebra. Over the differential polynomials in the coordinates
`y_i = κ(A, c_i)` of a connection `d + A dt`, for a basis `c` of `𝔤`, there is a connection of which
all others are specializations (`TauCeti.CurrentAlgebra.polynomialConnection`). It does not lie in
the level set, so it is first projected there, by the linear projection of `𝔤` onto the part of
nonnegative weight along the part of negative weight (`Submodule.affineProjection`). The coordinates
of the normal form of the projected connection are differential polynomials `Q_j` in the `y_i`.
Conversely, a differential polynomial in the `y_i` restricts to the slice of the normal forms, where
`y_i` is `κ(f, c_i) + ∑ l, κ(p_l, c_i) q_l`. The λ-bracket of the generators is

`{q_i λ q_j} = ({Q_i λ Q_j} restricted to the slice)`,

where the bracket on the right is the affine λ-bracket `{J_x λ J_y} = J_[x,y] + κ(x, y) λ`. The
bracket of arbitrary differential polynomials is defined by sesquilinearity and the Leibniz rules
(`TauCeti.DifferentialPolynomial.lambdaBracket`).

**Proof.** The homomorphism `q_j ↦ Q_j` corresponds on modes to the invariant extension of functions
`TauCeti.CurrentAlgebra.extendSlice`, and restriction of differential polynomials to restriction of
functions `TauCeti.CurrentAlgebra.restrictSlice`. As the affine λ-bracket computes the affine
Poisson brackets of modes, the formula for `{q_i λ q_j}` computes the Drinfeld–Sokolov brackets of
the coordinates. A λ-bracket is determined by the brackets of modes, and the Jacobi identity is
inherited from the Poisson bracket.

**Generality.** The restriction to the slice, the invariant extension, the matrix of the brackets
`{q_i λ q_j}`, their formula for all differential polynomials and their skew-symmetry need only an
`sl₂` triple `(h, e, f)` and a nondegenerate form (a symmetric one for the skew-symmetry). Nothing
is claimed about the relation of this matrix to a reduction if `ad h` has odd weights, nor for a
form which is not invariant. The mode bracket, the Jacobi identity and the comparison with the
Virasoro λ-bracket are proved for the principal triple of a split semisimple Lie algebra and an
invariant form.

## Main definitions

* `TauCeti.CurrentAlgebra.restrictSlicePolynomial`, `TauCeti.CurrentAlgebra.restrictSliceOperator`:
  restriction to a slice of differential polynomials, and of differential operators which have them
  as coefficients.
* `TauCeti.CurrentAlgebra.extendSlicePolynomial`: the invariant extension `q_j ↦ Q_j`.
* `TauCeti.CurrentAlgebra.drinfeldSokolovMatrix`: the matrix of the brackets `{q_i λ q_j}`.

## Main results

* `TauCeti.CurrentAlgebra.lift_restrictSlicePolynomial`,
  `TauCeti.CurrentAlgebra.lift_extendSlicePolynomial`: the values of the restriction to a slice and
  of the invariant extension at connections over commutative differential `K`-algebras.
* `TauCeti.CurrentAlgebra.isModeBracket_drinfeldSokolovOperPoisson`: the Drinfeld–Sokolov bracket is
  the bracket of modes of this λ-bracket.
* `TauCeti.CurrentAlgebra.lambdaBracket_drinfeldSokolovMatrix`: the formula for `{q_i λ q_j}` holds
  for all pairs of differential polynomials in the `q_j`.
* `TauCeti.CurrentAlgebra.lambdaBracket_drinfeldSokolovMatrix_restrictSlicePolynomial`: the bracket
  of the restrictions of two invariant differential polynomials is the restriction of their affine
  λ-bracket.
* `TauCeti.CurrentAlgebra.formalAdjoint_drinfeldSokolovMatrix`,
  `TauCeti.CurrentAlgebra.coeff_lambdaBracket_drinfeldSokolovMatrix_jacobi`: skew-symmetry and the
  Jacobi identity.
* `TauCeti.CurrentAlgebra.drinfeldSokolovMatrix_eq_virasoroMatrix`: in rank one, for the coordinate
  `q` of `d + (f + q(t) ⊗ e) dt`, this is the Virasoro λ-bracket
  `{q λ q} = κ(f, e)⁻¹ (2 q λ + q' - (1/2) λ³)`.

## References

* V. G. Drinfeld and V. V. Sokolov, *Lie algebras and equations of Korteweg–de Vries type*,
  J. Soviet Math. **30** (1985), 1975–2036.
* A. De Sole, V. G. Kac and D. Valeri, *Classical W-algebras and generalized Drinfeld–Sokolov
  bi-Hamiltonian systems within the theory of Poisson vertex algebras*, Comm. Math. Phys. **323**
  (2013), 663–711, for the description of the reduction by λ-brackets.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. **103** (2007),
  §4.2.4 and §8.3.2.
-/

public section

noncomputable section

open Module
open MvPolynomial (C X)
open scoped TensorProduct LaurentSeries

namespace TauCeti.CurrentAlgebra

open DifferentialPolynomial LaurentCoordinateAlgebra _root_.LieAlgebra _root_.LieAlgebra.IsKilling
open CompletedLaurentSeries (ofLaurentSeries)
open Derivation.OperatorRing (formalAdjoint)

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

/-! ### Restriction of differential polynomials to a slice -/

section Restrict

section Semiring

variable {ι ν K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V] [Fintype ν]
  (c : ι → V) (κ : LinearMap.BilinForm K V) (f : V) (p : ν → V)

/-- **Restriction of differential polynomials to the slice** `d + (f + ∑ j, q j ⊗ p j) dt`. A
differential polynomial in the functions `y_i = κ(A, c i)` of the connections `d + A dt`, for any
family `c`, restricts to one in the `q j`, by the substitution of `κ(f, c i) + ∑ l, κ(p l, c i) q l`
for `y_i`. -/
def restrictSlicePolynomial : DifferentialPolynomial K ι →ₐ[K] DifferentialPolynomial K ν :=
  lift (deriv K ν) fun i ↦ C (κ f (c i)) + ∑ l, κ (p l) (c i) • X (l, 0)

/-- Restriction to the slice is a substitution. -/
theorem restrictSlicePolynomial_def : restrictSlicePolynomial c κ f p =
    lift (deriv K ν) fun i ↦ C (κ f (c i)) + ∑ l, κ (p l) (c i) • X (l, 0) :=
  (rfl)

/-- The restrictions of the derivatives of the indeterminates. -/
@[simp]
theorem restrictSlicePolynomial_X (q : ι × ℕ) : restrictSlicePolynomial c κ f p (X q) =
    (deriv K ν)^[q.2] (C (κ f (c q.1)) + ∑ l, κ (p l) (c q.1) • X (l, 0)) :=
  lift_X _ _ q

/-- Restriction to the slice commutes with translation. -/
@[simp]
theorem restrictSlicePolynomial_deriv (P : DifferentialPolynomial K ι) :
    restrictSlicePolynomial c κ f p (deriv K ι P) =
      deriv K ν (restrictSlicePolynomial c κ f p P) :=
  lift_deriv ..

/-- Restriction to the slice commutes with the iterates of translation. -/
@[simp]
theorem restrictSlicePolynomial_iterate_deriv (n : ℕ) (P : DifferentialPolynomial K ι) :
    restrictSlicePolynomial c κ f p ((deriv K ι)^[n] P) =
      (deriv K ν)^[n] (restrictSlicePolynomial c κ f p P) :=
  Function.Semiconj.iterate_right (restrictSlicePolynomial_deriv c κ f p) n P

/-- **Restriction to the slice of differential operators** which have differential polynomials as
coefficients: the coefficients are restricted. The values of λ-brackets are such operators. -/
def restrictSliceOperator : (deriv K ι).OperatorRing →+* (deriv K ν).OperatorRing :=
  Derivation.OperatorRing.map
    (restrictSlicePolynomial c κ f p : DifferentialPolynomial K ι →+* DifferentialPolynomial K ν)
    (restrictSlicePolynomial_deriv c κ f p)

/-- Restriction of differential operators to the slice is `Derivation.OperatorRing.map`. -/
theorem restrictSliceOperator_def : restrictSliceOperator c κ f p = Derivation.OperatorRing.map
    (restrictSlicePolynomial c κ f p : DifferentialPolynomial K ι →+* DifferentialPolynomial K ν)
    (restrictSlicePolynomial_deriv c κ f p) :=
  (rfl)

@[simp]
theorem coeff_restrictSliceOperator (P : (deriv K ι).OperatorRing) (r : ℕ) :
    OreExtension.coeff (restrictSliceOperator c κ f p P) r =
      restrictSlicePolynomial c κ f p (OreExtension.coeff P r) :=
  Derivation.OperatorRing.coeff_map ..

@[simp]
theorem restrictSliceOperator_C (P : DifferentialPolynomial K ι) :
    restrictSliceOperator c κ f p (OreExtension.C P) =
      OreExtension.C (restrictSlicePolynomial c κ f p P) :=
  Derivation.OperatorRing.map_C ..

@[simp]
theorem restrictSliceOperator_X :
    restrictSliceOperator c κ f p OreExtension.X = OreExtension.X :=
  Derivation.OperatorRing.map_X ..

@[simp]
theorem restrictSliceOperator_monomial (n : ℕ) (P : DifferentialPolynomial K ι) :
    restrictSliceOperator c κ f p (OreExtension.monomial n P) =
      OreExtension.monomial n (restrictSlicePolynomial c κ f p P) :=
  Derivation.OperatorRing.map_monomial ..

/-- Restriction to the slice of a multiple of a differential operator by a differential polynomial:
both factors are restricted. -/
@[simp]
theorem restrictSliceOperator_polynomial_smul (a : DifferentialPolynomial K ι)
    (P : (deriv K ι).OperatorRing) : restrictSliceOperator c κ f p (a • P) =
      restrictSlicePolynomial c κ f p a • restrictSliceOperator c κ f p P :=
  Derivation.OperatorRing.map_smul ..

/-- Restriction of differential operators to the slice is linear over the constants. -/
@[simp]
theorem restrictSliceOperator_smul (r : K) (P : (deriv K ι).OperatorRing) :
    restrictSliceOperator c κ f p (r • P) = r • restrictSliceOperator c κ f p P := by
  rw [← algebraMap_smul (DifferentialPolynomial K ι) r P, restrictSliceOperator_polynomial_smul,
    AlgHom.commutes, algebraMap_smul]

/-- **The values of the restriction to the slice**: the value of the restriction of `P` at a tuple
`q` in a commutative differential `K`-algebra is the value of `P` at the coordinates of the
connection `f + ∑ j, q j ⊗ p j`. -/
@[simp]
theorem lift_restrictSlicePolynomial {B : Type*} [CommSemiring B] [Algebra K B]
    (D : Derivation K B B) (q : ν → B) (P : DifferentialPolynomial K ι) :
    lift D q (restrictSlicePolynomial c κ f p P) =
      lift D (fun i ↦ LinearMap.BilinForm.baseChange B κ (sliceConnection f p q) (1 ⊗ₜ c i)) P := by
  rw [restrictSlicePolynomial_def, map_lift _ _ (lift_deriv D q)]
  congr 2 with i
  simp [sliceConnection_def, LinearMap.BilinForm.baseChange_tmul, Algebra.algebraMap_eq_smul_one]

end Semiring

variable {ι ν K V : Type*} [CommRing K] [AddCommMonoid V] [Module K V] [Fintype ν]
  (c : ι → V) (κ : LinearMap.BilinForm K V) (f : V) (p : ν → V)

/-- Restriction to the slice commutes with formal adjoints. -/
theorem formalAdjoint_restrictSliceOperator (P : (deriv K ι).OperatorRing) :
    formalAdjoint (restrictSliceOperator c κ f p P) =
      restrictSliceOperator c κ f p (formalAdjoint P) :=
  (Derivation.OperatorRing.map_formalAdjoint ..).symm

end Restrict

section RestrictMode

variable {ι ν K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] [Fintype ν]
  (c : ι → V) (κ : LinearMap.BilinForm K V) (f : V) (p : ν → V)

/-- **Restriction to the slice is compatible with modes**: the restriction of the function
`Res tᵐ P dt` is the mode of the restriction of `P`. -/
@[simp]
theorem restrictSlice_mode (m : ℤ) (P : DifferentialPolynomial K ι) :
    restrictSlice c κ f p (mode m P) = mode m (restrictSlicePolynomial c κ f p P) :=
  map_mode (restrictSlicePolynomial_deriv c κ f p) (continuous_restrictSlice c κ f p)
    (fun r m ↦ by by_cases hm : m = -1 <;> simp [hm, MvPolynomial.algHom_C]) (fun i m ↦ by
      by_cases hm : m = -1 <;> simp [hm, show -1 - m = 0 ↔ m = -1 by omega]) m P

/-- The values of a differential operator at the monomials `tᵐ` restrict to those of its
restriction to the slice. -/
theorem restrictSlice_coeff_universalOperator_smul_single (P : (deriv K ι).OperatorRing)
    (m n : ℤ) :
    restrictSlice c κ f p (CompletedLaurentSeries.coeff n
        (universalOperator K ι P • ofLaurentSeries ι K (HahnSeries.single m 1))) =
      CompletedLaurentSeries.coeff n (universalOperator K ν (restrictSliceOperator c κ f p P) •
        ofLaurentSeries ν K (HahnSeries.single m 1)) :=
  map_coeff_universalOperator_smul_single _ (fun m _ ↦ restrictSlice_mode c κ f p m _) m n

end RestrictMode

/-! ### Invariant extensions of differential polynomials -/

section Extend

variable {ι ν K 𝔤 : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [FiniteDimensional K 𝔤] [Fintype ν] (c : Basis ι K 𝔤) {κ : LinearMap.BilinForm K 𝔤}
  (hκb : Function.Bijective κ) {h e f : 𝔤} (t : IsSl2Triple h e f) (p : Basis ν K (ad K 𝔤 e).ker)

/-- **The invariant extension of differential polynomials** in the Drinfeld–Sokolov coordinates
`q_j`: the substitution for `q_j` of the coordinate `Q_j` of the normal form of the universal
connection, a differential polynomial in the coordinates of all connections. As for the extension of
functions `TauCeti.CurrentAlgebra.extendSlice`, the connection is first projected onto the part
where the normal form is defined, along the part of negative weight. -/
def extendSlicePolynomial : DifferentialPolynomial K ν →ₐ[K] DifferentialPolynomial K ι :=
  lift (deriv K ι) (t.normalFormCoordinates (deriv K ι) p
    (Submodule.affineProjection _ _ t.isCompl_ofEigenspaceAd_layer_zero_neg_layer_one f
      (polynomialConnection c hκb)))

/-- The invariant extension is a substitution. -/
theorem extendSlicePolynomial_def : extendSlicePolynomial c hκb t p =
    lift (deriv K ι) (t.normalFormCoordinates (deriv K ι) p
      (Submodule.affineProjection _ _ t.isCompl_ofEigenspaceAd_layer_zero_neg_layer_one f
        (polynomialConnection c hκb))) :=
  (rfl)

/-- The invariant extensions of the derivatives of the coordinates `q_j` are the derivatives of the
differential polynomials `Q_j`. -/
@[simp]
theorem extendSlicePolynomial_X (q : ν × ℕ) : extendSlicePolynomial c hκb t p (X q) =
    (deriv K ι)^[q.2] (t.normalFormCoordinates (deriv K ι) p
      (Submodule.affineProjection _ _ t.isCompl_ofEigenspaceAd_layer_zero_neg_layer_one f
        (polynomialConnection c hκb)) q.1) :=
  lift_X _ _ q

/-- The invariant extension commutes with translation. -/
@[simp]
theorem extendSlicePolynomial_deriv (P : DifferentialPolynomial K ν) :
    extendSlicePolynomial c hκb t p (deriv K ν P) =
      deriv K ι (extendSlicePolynomial c hκb t p P) :=
  lift_deriv ..

/-- The invariant extension commutes with the iterates of translation. -/
@[simp]
theorem extendSlicePolynomial_iterate_deriv (n : ℕ) (P : DifferentialPolynomial K ν) :
    extendSlicePolynomial c hκb t p ((deriv K ν)^[n] P) =
      (deriv K ι)^[n] (extendSlicePolynomial c hκb t p P) :=
  Function.Semiconj.iterate_right (extendSlicePolynomial_deriv c hκb t p) n P

/-- **The values of the invariant extension at an arbitrary connection** `a` over a commutative
differential `K`-algebra `B`: the value of the invariant extension of `P` at the coordinates of `a`
is the value of `P` at the Drinfeld–Sokolov coordinates of the projection of `a` onto the part where
`a - f` has nonnegative weight, along the part of negative weight. -/
theorem lift_extendSlicePolynomial_eq_lift_affineProjection {B : Type*} [CommRing B] [Algebra K B]
    (D : Derivation K B B) (a : B ⊗[K] 𝔤) (P : DifferentialPolynomial K ν) :
    lift D (fun i ↦ LinearMap.BilinForm.baseChange B κ a (1 ⊗ₜ c i))
        (extendSlicePolynomial c hκb t p P) =
      lift D (t.normalFormCoordinates D p
        (Submodule.affineProjection _ _ t.isCompl_ofEigenspaceAd_layer_zero_neg_layer_one f a))
          P := by
  -- Specialize the universal connection to `a`; normal forms are natural.
  rw [extendSlicePolynomial_def, map_lift _ _ (lift_deriv _ _),
    ← t.normalFormCoordinates_affineProjection_rTensor p _ (fun b ↦ (lift_deriv _ _ b).symm),
    rTensor_polynomialConnection c hκb D a]

/-- **The values of the invariant extension**: at the coordinates of a connection `a` for which
`a - f` has nonnegative weight, the value of the invariant extension of `P` is the value of `P` at
the Drinfeld–Sokolov coordinates of `a`. -/
theorem lift_extendSlicePolynomial {B : Type*} [CommRing B] [Algebra K B] (D : Derivation K B B)
    {a : B ⊗[K] 𝔤} (ha : a - 1 ⊗ₜ f ∈ ((LieFiltration.ofEigenspaceAd K h).layer 0).baseChange B)
    (P : DifferentialPolynomial K ν) :
    lift D (fun i ↦ LinearMap.BilinForm.baseChange B κ a (1 ⊗ₜ c i))
        (extendSlicePolynomial c hκb t p P) = lift D (t.normalFormCoordinates D p a) P := by
  rw [lift_extendSlicePolynomial_eq_lift_affineProjection, Submodule.affineProjection_eq_self ha]

/-- **The invariant extension is compatible with modes**: the invariant extension of the function
`Res tᵐ P dt` is the mode of the invariant extension of `P`. -/
@[simp]
theorem extendSlice_mode (m : ℤ) (P : DifferentialPolynomial K ν) :
    extendSlice c hκb t p (mode m P) = mode m (extendSlicePolynomial c hκb t p P) := by
  refine map_mode (extendSlicePolynomial_deriv c hκb t p) (continuous_extendSlice c hκb t p)
    (fun r m ↦ by by_cases hm : m = -1 <;> simp [hm, MvPolynomial.algHom_C])
    (fun j m ↦ ext_of_forall_evalConnection_eq c hκb fun A ↦ ?_) m P
  rw [evalConnection_extendSlice_eq_eval_affineProjection, eval_coord,
    evalConnection_eq_eval c κ rfl (exists_isPoleBound_connectionCoordinates c κ A), eval_mode,
    _root_.funext (connectionCoordinates_apply c κ A),
    lift_extendSlicePolynomial_eq_lift_affineProjection, lift_X, Function.iterate_zero_apply]

/-- **The invariant extensions of the coordinate functions** `q_(j,n)` are the modes of the
differential polynomials `Q_j`. -/
@[simp]
theorem extendSlice_coord (j : ν) (n : ℤ) : extendSlice c hκb t p (coord j n) =
    mode (-1 - n) (extendSlicePolynomial c hκb t p (X (j, 0))) := by
  rw [← extendSlice_mode, mode_X_zero, sub_sub_cancel]

/-- The restriction to the slice of the invariant extension of `P` is `P`. -/
@[simp]
theorem restrictSlicePolynomial_extendSlicePolynomial (P : DifferentialPolynomial K ν) :
    restrictSlicePolynomial c κ f (fun j ↦ (p j : 𝔤)) (extendSlicePolynomial c hκb t p P) = P := by
  refine mode_neg_one_injective K ν ?_
  rw [← restrictSlice_mode, ← extendSlice_mode, restrictSlice_extendSlice]

/-- The differential polynomial `Q_j` which extends the coordinate `q_j` restricts to `q_j` on the
slice. -/
@[simp]
theorem restrictSlicePolynomial_normalFormCoordinates (j : ν) :
    restrictSlicePolynomial c κ f (fun j ↦ (p j : 𝔤)) (t.normalFormCoordinates (deriv K ι) p
      (Submodule.affineProjection _ _ t.isCompl_ofEigenspaceAd_layer_zero_neg_layer_one f
        (polynomialConnection c hκb)) j) = X (j, 0) := by
  simpa only [extendSlicePolynomial_X, Function.iterate_zero_apply] using
    restrictSlicePolynomial_extendSlicePolynomial c hκb t p (X (j, 0))

/-! ### The λ-bracket -/

/-- **The matrix of the Drinfeld–Sokolov λ-bracket**. Its entry `{q_i λ q_j}` is the restriction to
the slice of the affine λ-bracket `{Q_i λ Q_j}` of the invariant extensions of `q_i` and `q_j`. The
bracket itself is `lambdaBracket (drinfeldSokolovMatrix c hκb t p)`.

The formula makes sense for every `sl₂` triple `(h, e, f)` and every nondegenerate form `κ`. For the
principal triple of a split semisimple Lie algebra and an invariant form `κ` the bracket is
identified with the Drinfeld–Sokolov reduction in
`TauCeti.CurrentAlgebra.isModeBracket_drinfeldSokolovOperPoisson`. For other triples and forms no
relation to a reduction is claimed. -/
def drinfeldSokolovMatrix : Matrix ν ν (deriv K ν).OperatorRing := .of fun i j ↦
  restrictSliceOperator c κ f (fun j ↦ (p j : 𝔤))
    (lambdaBracket (affineMatrix c κ) (extendSlicePolynomial c hκb t p (X (i, 0)))
      (extendSlicePolynomial c hκb t p (X (j, 0))))

theorem drinfeldSokolovMatrix_apply (i j : ν) : drinfeldSokolovMatrix c hκb t p i j =
    restrictSliceOperator c κ f (fun j ↦ (p j : 𝔤))
      (lambdaBracket (affineMatrix c κ) (extendSlicePolynomial c hκb t p (X (i, 0)))
        (extendSlicePolynomial c hκb t p (X (j, 0)))) :=
  (rfl)

/-- **The matrix is skew-adjoint**. By `TauCeti.DifferentialPolynomial.formalAdjoint_lambdaBracket`
the λ-bracket is skew-symmetric. -/
theorem formalAdjoint_drinfeldSokolovMatrix (hκs : κ.IsSymm) (i j : ν) :
    formalAdjoint (drinfeldSokolovMatrix c hκb t p i j) = -drinfeldSokolovMatrix c hκb t p j i := by
  rw [drinfeldSokolovMatrix_apply, formalAdjoint_restrictSliceOperator,
    formalAdjoint_lambdaBracket (formalAdjoint_affineMatrix c hκs), map_neg,
    drinfeldSokolovMatrix_apply]

/-- **The Drinfeld–Sokolov λ-bracket in terms of invariant extensions.** The formula which defines
`{q_i λ q_j}` holds for all differential polynomials `P` and `Q` in the Drinfeld–Sokolov
coordinates: `{P λ Q}` is the restriction to the slice of the affine λ-bracket of their invariant
extensions. Like the definition, this makes sense for every `sl₂` triple, principal or not. The
restriction itself does not preserve the λ-brackets of arbitrary differential polynomials. -/
theorem lambdaBracket_drinfeldSokolovMatrix (P Q : DifferentialPolynomial K ν) :
    lambdaBracket (drinfeldSokolovMatrix c hκb t p) P Q =
      restrictSliceOperator c κ f (fun j ↦ (p j : 𝔤)) (lambdaBracket (affineMatrix c κ)
        (extendSlicePolynomial c hκb t p P) (extendSlicePolynomial c hκb t p Q)) :=
  lambdaBracket_eq_map_of_leftInverse
    (φ := (restrictSlicePolynomial c κ f fun j ↦ (p j : 𝔤) :
      DifferentialPolynomial K ι →+* DifferentialPolynomial K ν))
    (ψ := (extendSlicePolynomial c hκb t p :
      DifferentialPolynomial K ν →+* DifferentialPolynomial K ι))
    (restrictSlicePolynomial_deriv _ κ f _) (extendSlicePolynomial_deriv c hκb t p)
    (restrictSlicePolynomial_extendSlicePolynomial c hκb t p)
    (drinfeldSokolovMatrix_apply c hκb t p) P Q

end Extend

section Mode

-- A Lie algebra with nondegenerate Killing form is finite-dimensional; this supplies the finiteness
-- instance that Mathlib's root system and the reduction take.
attribute [local instance] TauCeti.finite_of_isKilling

variable {ι ν K 𝔤 : Type*} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤]
  [IsKilling K 𝔤] {H : LieSubalgebra K 𝔤} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable K H 𝔤] {b : (rootSystem H).Base} (c : Basis ι K 𝔤)
  {κ : LinearMap.BilinForm K 𝔤} (hκ : κ.lieInvariant 𝔤) (hκb : Function.Bijective κ)
  {e f : 𝔤} (t : IsSl2Triple ((twoWeylVector (rootSystem H).flip b.flip : H) : 𝔤) e f)
  [Fintype ν] (p : Basis ν K (ad K 𝔤 e).ker)

/-- **The Drinfeld–Sokolov bracket is the mode bracket of the Drinfeld–Sokolov λ-bracket.** So the
brackets of the functions `q ↦ Res tᵐ P(q) dt` of the Drinfeld–Sokolov coordinates, for differential
polynomials `P`, are computed by the λ-bracket: for `{P λ Q} = ∑ Fᵣ λʳ`,
`{P[m], Q[n]} = ∑ᵣ m (m - 1) ⋯ (m - r + 1) Fᵣ[m + n - r]`, by
`TauCeti.DifferentialPolynomial.IsModeBracket.mode_mode`. -/
theorem isModeBracket_drinfeldSokolovOperPoisson :
    IsModeBracket (drinfeldSokolovMatrix c hκb t p)
      (drinfeldSokolovOperPoisson c hκ hκ.isSymm_of_isKilling hκb t p) where
  continuous_apply u := (continuous_drinfeldSokolovOperPoisson c hκ _ hκb t p).comp
    (.prodMk_right u)
  coord_coord i j m n := by
    -- The coordinates are modes of the indeterminates.
    have hn : coord j n = mode (k := K) (-1 - n) (X (j, 0)) := by rw [mode_X_zero, sub_sub_cancel]
    rw [← mode_X_zero, hn, drinfeldSokolovOperPoisson_apply, extendSlice_mode, extendSlice_mode,
      drinfeldSokolovMatrix_apply, ← restrictSlice_coeff_universalOperator_smul_single,
      (isModeBracket_affinePoisson c hκ
        hκ.isSymm_of_isKilling).coeff_universalOperator_lambdaBracket_smul_single]

/-- **The λ-bracket of restrictions of invariant differential polynomials.** If all modes of `P` and
`Q` are invariant functions, that is, if they lie in the normalizer of the ideal of the level set,
then the Drinfeld–Sokolov λ-bracket of the restrictions of `P` and `Q` to the slice is the
restriction of their affine λ-bracket. It suffices that the mode `Q[-1]` is invariant, and the modes
`P[m]` for the powers `λᵐ` which occur in the difference of the two operators. -/
theorem lambdaBracket_drinfeldSokolovMatrix_restrictSlicePolynomial
    {P Q : DifferentialPolynomial K ι}
    (hP : ∀ m ∈ (restrictSliceOperator c κ f (fun j ↦ (p j : 𝔤))
          (lambdaBracket (affineMatrix c κ) P Q) -
        lambdaBracket (drinfeldSokolovMatrix c hκb t p)
          (restrictSlicePolynomial c κ f (fun j ↦ (p j : 𝔤)) P)
          (restrictSlicePolynomial c κ f (fun j ↦ (p j : 𝔤)) Q)).toFinsupp.support,
      mode m P ∈ (affinePoisson c hκ hκ.isSymm_of_isKilling).normalizer
        (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f)))
    (hQ : mode (-1) Q ∈ (affinePoisson c hκ hκ.isSymm_of_isKilling).normalizer
      (levelIdeal c κ (positiveNilradical H b) (1 ⊗ₜ f))) :
    lambdaBracket (drinfeldSokolovMatrix c hκb t p)
        (restrictSlicePolynomial c κ f (fun j ↦ (p j : 𝔤)) P)
        (restrictSlicePolynomial c κ f (fun j ↦ (p j : 𝔤)) Q) =
      restrictSliceOperator c κ f (fun j ↦ (p j : 𝔤)) (lambdaBracket (affineMatrix c κ) P Q) :=
  ((isModeBracket_affinePoisson c hκ hκ.isSymm_of_isKilling).map_lambdaBracket
    (isModeBracket_drinfeldSokolovOperPoisson c hκ hκb t p) _
    (fun m _ ↦ restrictSlice_mode c κ f (fun j ↦ (p j : 𝔤)) m _) fun m hm ↦ by
      rw [← drinfeldSokolovOperPoisson_restrictSlice c hκ _ hκb t p (hP m hm) hQ,
        restrictSlice_mode, restrictSlice_mode]).symm

include hκ in
/-- **The Jacobi identity for the Drinfeld–Sokolov λ-bracket**
`{P λ {Q μ R}} - {Q μ {P λ R}} = {{P λ Q} (λ+μ) R}`, as an identity of the coefficients of `λᵐ μⁿ`.
The coefficients of the brackets `{q_i λ q_j}` are in general not constant. -/
theorem coeff_lambdaBracket_drinfeldSokolovMatrix_jacobi (m n : ℕ)
    (P Q R : DifferentialPolynomial K ν) :
    let B := lambdaBracket (drinfeldSokolovMatrix c hκb t p)
    OreExtension.coeff (B P (OreExtension.coeff (B Q R) n)) m -
        OreExtension.coeff (B Q (OreExtension.coeff (B P R) m)) n =
      ∑ i ∈ Finset.HasAntidiagonal.antidiagonal (m + n),
        i.2.choose n • OreExtension.coeff (B (OreExtension.coeff (B P Q) i.1) R) i.2 :=
  (isModeBracket_drinfeldSokolovOperPoisson c hκ hκb t p).coeff_lambdaBracket_jacobi m n P Q R

include hκ in
/-- **The Drinfeld–Sokolov λ-bracket in rank one is the Virasoro λ-bracket.** If `ker (ad e)` is
spanned by `e` and has the basis `p () = e`, so that `q` is the coordinate of the normal form
`d + (f + q(t) ⊗ e) dt`, then `{q λ q} = (2 κ(f, e))⁻¹ (4 q λ + 2 q' - λ³)`. Here `κ(f, e) ≠ 0`, by
`IsSl2Triple.apply_f_e_ne_zero_of_ker_ad_e_le_span`. -/
theorem drinfeldSokolovMatrix_eq_virasoroMatrix (p : Basis Unit K (ad K 𝔤 e).ker)
    (hp : (p () : 𝔤) = e) :
    drinfeldSokolovMatrix c hκb t p = virasoroMatrix (2 * κ f e)⁻¹ := by
  have h := isModeBracket_drinfeldSokolovOperPoisson c hκ hκb t p
  rw [drinfeldSokolovOperPoisson_eq_smul_completedOperPoisson c hκ hκb t p hp] at h
  rw [h.matrix_unique ((ProjectiveGeneralLinear.isModeBracket_completedOperPoisson K).smul _)]
  ext i j : 2
  simp [smul_smul, mul_comm]

end Mode

end TauCeti.CurrentAlgebra
