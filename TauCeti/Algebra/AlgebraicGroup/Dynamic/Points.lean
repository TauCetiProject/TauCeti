/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Polynomial
import Mathlib.Algebra.Group.End
import TauCeti.Algebra.Bialgebra.Hom.Convolution
import TauCeti.Algebra.Polynomial.Laurent.Detection
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Polynomial and Laurent-valued points of a bialgebra

For an `R`-bialgebra `H`, write `M(A) = WithConv (H →ₐ[R] A)` for its convolution-points
monoid over a commutative `R`-algebra `A`. If `H` is commutative, this is the functor of points
of the affine monoid scheme `M = Spec H`.

The structure maps of the affine line and the punctured affine line induce constant-point
inclusions, the injective map `M(A[X]) → M(A[T;T⁻¹])`, and evaluation at the origin. These maps
are natural in `A`. A bialgebra morphism `l : H →ₐc[R] R[T;T⁻¹]` also induces the map
`Aˣ → M(A)` on multiplicative-group points and its generic value `l(T)`.

These constructions use no antipode. For a commutative Hopf algebra `H`, `M` is an affine
group scheme and `l` is a cocharacter. The polynomial and Laurent point maps then provide the
extension and evaluation operations used to define dynamic parabolic subgroups and their limits.
The antipode gives inverses of points and hence conjugation by the generic point `l(T)`.

## Main declarations

* `TauCeti.Cocharacter.constPoint` and `TauCeti.Cocharacter.constPolyPoint`: constant points.
* `TauCeti.Cocharacter.ofPolyPoint`: inclusion of polynomial-valued points into Laurent-valued
  points, with injectivity given by `TauCeti.Cocharacter.ofPolyPoint_injective` and image by
  `TauCeti.Cocharacter.exists_ofPolyPoint_eq_iff`.
* `TauCeti.Cocharacter.evalZeroPoint`: evaluation of polynomial-valued points at the origin, which
  is the constant Laurent coefficient (`WithConv.coeff_zero_ofPolyPoint_ofConv_apply`).
* `TauCeti.Cocharacter.pointsHom` and `TauCeti.Cocharacter.genericPoint`: the map from
  multiplicative-group points and its generic value, which determines the cocharacter
  (`TauCeti.Cocharacter.genericPoint_injective`). Over a domain, so do its values at infinitely
  many units (`BialgHom.eq_of_infinite_setOf_pointsHom_eq`) and its value at one unit of infinite
  order (`BialgHom.eq_of_pointsHom_eq`), and only the trivial cocharacter has finitely many values
  if there are infinitely many units (`BialgHom.finite_range_pointsHom_iff`). The value of the
  generic point at a unit `u` is `BialgHom.mapValue_laurentEval_genericPoint`, and rescaling its
  variable by `u` multiplies it by `l(u)` (`BialgHom.mapValue_rescale_genericPoint`).
* `BialgHom.mapValue_mul_pointsHom_of_constPoint_mul_genericPoint`: if `n l(T) = l'(T) n` for the
  generic point `T` of `𝔾ₘ`, then `n l(u) = l'(u) n` for every unit `u`.
* `BialgHom.oppositeCocharacter`: the opposite cocharacter, compatible with composition
  (`BialgHom.oppositeCocharacter_comp`), with its point formulas
  `TauCeti.Cocharacter.pointsHom_oppositeCocharacter` and
  `TauCeti.Cocharacter.genericPoint_oppositeCocharacter`. For a bialgebra, its generic
  point is a left and right inverse of the generic point of the original cocharacter
  (`TauCeti.Cocharacter.genericPoint_oppositeCocharacter_mul_genericPoint` and
  `BialgHom.genericPoint_mul_genericPoint_oppositeCocharacter`), and it is obtained by inverting the
  variable (`BialgHom.mapValue_invert_genericPoint`), which does not change a constant point
  (`WithConv.mapValue_invert_constPoint`).
* `BialgHom.powCocharacter`: the power `t ↦ λ(tⁿ)` of a cocharacter, with
  `BialgHom.powCocharacter_one`, `BialgHom.powCocharacter_powCocharacter`,
  `BialgHom.powCocharacter_neg_one` (the power `λ⁻¹` is the opposite cocharacter),
  `BialgHom.powCocharacter_apply_eq_zero_iff` (nonzero powers have the same kernel) and the
  point formula `BialgHom.pointsHom_powCocharacter`. A cocharacter is determined by any of its
  nonzero powers (`BialgHom.powCocharacter_left_injective`). For a cocommutative bialgebra these
  are the powers for the convolution product (`BialgHom.toConv_powCocharacter`), and the opposite is
  the inverse (`BialgHom.toConv_oppositeCocharacter_mul_toConv`).
* `TauCeti.Cocharacter.pointsHom_convMul`: for a cocommutative bialgebra, the values of a
  convolution product of cocharacters are the products of their values.
* `TauCeti.trivialCocharacter`: the trivial cocharacter, whose points are trivial
  (`TauCeti.Cocharacter.pointsHom_trivialCocharacter`). It is the power with exponent `0` of every
  cocharacter (`BialgHom.powCocharacter_zero`).
* `TauCeti.Cocharacter.conjugate` sends `g` to `l(T) · g · l(T)⁻¹` over the Laurent polynomials.
  Characters take the same value at `g` and at its conjugate
  (`BialgHom.conjugate_ofConv_groupLike`).
* `TauCeti.Cocharacter.mapValue_ofPolyPoint` and `TauCeti.Cocharacter.mapValue_evalZeroPoint`:
  naturality of inclusion and evaluation.
* `WithConv.comap_antipodeAlgHom_polynomialSubalgebra`: the inverse image under the antipode
  of the polynomial locus of a point is the polynomial locus of its inverse.
-/

public section

open WithConv

namespace BialgHom

variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]

/-- The opposite cocharacter, obtained by precomposing the group morphism with `t ↦ t⁻¹`. -/
noncomputable def oppositeCocharacter (l : H →ₐc[R] LaurentPolynomial R) :
    H →ₐc[R] LaurentPolynomial R :=
  (AddMonoidAlgebra.domCongrBialgEquiv R R (AddEquiv.neg ℤ)).toBialgHom.comp l

/-- The opposite cocharacter is precomposition with negation on `ℤ`. -/
theorem oppositeCocharacter_eq_comp_domCongrBialgEquiv_neg
    (l : H →ₐc[R] LaurentPolynomial R) :
    l.oppositeCocharacter =
      (AddMonoidAlgebra.domCongrBialgEquiv R R (AddEquiv.neg ℤ)).toBialgHom.comp l :=
  (rfl)

/-- The opposite of a composite cocharacter `λ ∘ φ` is the opposite of `λ` composed with `φ`. -/
@[simp]
theorem oppositeCocharacter_comp {K : Type*} [Semiring K] [Bialgebra R K]
    (l : H →ₐc[R] LaurentPolynomial R) (φ : K →ₐc[R] H) :
    (l.comp φ).oppositeCocharacter = l.oppositeCocharacter.comp φ := by
  rw [oppositeCocharacter_eq_comp_domCongrBialgEquiv_neg,
    oppositeCocharacter_eq_comp_domCongrBialgEquiv_neg, BialgHom.comp_assoc]

/-- On coordinates the opposite cocharacter inverts the Laurent variable. -/
@[simp]
theorem oppositeCocharacter_apply (l : H →ₐc[R] LaurentPolynomial R) (h : H) :
    l.oppositeCocharacter h = LaurentPolynomial.invert (l h) := (rfl)

/-- Taking the opposite cocharacter twice recovers the original one. -/
@[simp]
theorem oppositeCocharacter_oppositeCocharacter (l : H →ₐc[R] LaurentPolynomial R) :
    l.oppositeCocharacter.oppositeCocharacter = l := by
  ext h : 1
  simpa only [oppositeCocharacter_apply] using LaurentPolynomial.involutive_invert (l h)

/-- The `n`-th power `t ↦ λ(tⁿ)` of a cocharacter `λ`: its composite with the `n`-th power
map of the multiplicative group. -/
noncomputable def powCocharacter (l : H →ₐc[R] LaurentPolynomial R) (n : ℤ) :
    H →ₐc[R] LaurentPolynomial R :=
  (AddMonoidAlgebra.mapDomainBialgHom R (AddMonoidHom.mulRight n)).comp l

/-- On coordinates the `n`-th power of a cocharacter substitutes `Tⁿ` for the Laurent
variable. -/
@[simp]
theorem powCocharacter_apply (l : H →ₐc[R] LaurentPolynomial R) (n : ℤ) (h : H) :
    l.powCocharacter n h = AddMonoidAlgebra.mapDomain (· * n) (l h) := (rfl)

/-- The first power of a cocharacter is the cocharacter itself. -/
@[simp]
theorem powCocharacter_one (l : H →ₐc[R] LaurentPolynomial R) : l.powCocharacter 1 = l := by
  ext h k : 2
  simp

/-- Powers of a cocharacter compose by multiplying the exponents: `(λᵐ)ⁿ = λ^{mn}`. -/
@[simp]
theorem powCocharacter_powCocharacter (l : H →ₐc[R] LaurentPolynomial R) (m n : ℤ) :
    (l.powCocharacter m).powCocharacter n = l.powCocharacter (m * n) := by
  ext h k : 2
  simp only [powCocharacter_apply, AddMonoidAlgebra.coeff_mapDomain, ← Finsupp.mapDomain_comp,
    Function.comp_def, mul_assoc]

/-- The power `λ⁻¹` of a cocharacter is its opposite cocharacter. -/
@[simp]
theorem powCocharacter_neg_one (l : H →ₐc[R] LaurentPolynomial R) :
    l.powCocharacter (-1) = l.oppositeCocharacter := by
  ext h k : 2
  simpa using Finsupp.mapDomain_apply_of_injective neg_injective (l h).coeff (-k)

/-- A nonzero power of a cocharacter has the same kernel as the cocharacter: substituting `Tⁿ`
for the Laurent variable is injective for `n ≠ 0`. -/
theorem powCocharacter_apply_eq_zero_iff (l : H →ₐc[R] LaurentPolynomial R) {n : ℤ} (hn : n ≠ 0)
    (h : H) : l.powCocharacter n h = 0 ↔ l h = 0 := by
  rw [powCocharacter_apply]
  exact (AddMonoidAlgebra.mapDomain_injective (mul_left_injective₀ hn)).eq_iff'
    (AddMonoidAlgebra.mapDomain_zero _)

/-- A cocharacter is determined by any of its nonzero powers. -/
theorem powCocharacter_left_injective {n : ℤ} (hn : n ≠ 0) :
    Function.Injective fun l : H →ₐc[R] LaurentPolynomial R ↦ l.powCocharacter n :=
  fun l l' h ↦ BialgHom.ext fun x ↦
    AddMonoidAlgebra.mapDomain_injective (mul_left_injective₀ hn) <| by
      simpa using DFunLike.congr_fun h x

end BialgHom

namespace TauCeti

section Trivial

variable (R H : Type*) [CommSemiring R] [Semiring H] [Bialgebra R H]

/-- The trivial cocharacter of the affine monoid with coordinate algebra `H` over `R`. It is the
unit for the convolution product of bialgebra morphisms. -/
noncomputable abbrev trivialCocharacter : H →ₐc[R] LaurentPolynomial R :=
  (1 : WithConv (H →ₐc[R] LaurentPolynomial R)).ofConv

/-- The trivial cocharacter is the counit followed by the unit. -/
theorem trivialCocharacter_def : trivialCocharacter R H =
    (Bialgebra.unitBialgHom R (LaurentPolynomial R)).comp (Bialgebra.counitBialgHom R H) :=
  (rfl)

variable {R H}

/-- The trivial cocharacter on coordinates is the counit. -/
theorem trivialCocharacter_apply (h : H) :
    trivialCocharacter R H h = LaurentPolynomial.C (Coalgebra.counit h) := by
  rw [LaurentPolynomial.C_eq_algebraMap]
  exact BialgHom.convOne_apply h

/-- The power of a cocharacter with exponent `0` is trivial. -/
@[simp]
theorem _root_.BialgHom.powCocharacter_zero (l : H →ₐc[R] LaurentPolynomial R) :
    l.powCocharacter 0 = trivialCocharacter R H := by
  ext h : 1
  rw [BialgHom.powCocharacter_apply, trivialCocharacter_apply,
    ← CoalgHomClass.counit_comp_apply l h]
  induction l h using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [AddMonoidAlgebra.mapDomain_add, map_add, hp, hq]
  | single n r =>
    rw [AddMonoidAlgebra.mapDomain_single, mul_zero, LaurentPolynomial.single_eq_C]
    simp

/-- The powers of the trivial cocharacter are trivial. -/
@[simp]
theorem _root_.BialgHom.powCocharacter_trivialCocharacter (n : ℤ) :
    (trivialCocharacter R H).powCocharacter n = trivialCocharacter R H := by
  rw [← (trivialCocharacter R H).powCocharacter_zero, BialgHom.powCocharacter_powCocharacter,
    zero_mul]

/-- The opposite of the trivial cocharacter is trivial. -/
@[simp]
theorem _root_.BialgHom.oppositeCocharacter_trivialCocharacter :
    (trivialCocharacter R H).oppositeCocharacter = trivialCocharacter R H := by
  rw [← BialgHom.powCocharacter_neg_one, BialgHom.powCocharacter_trivialCocharacter]

end Trivial

end TauCeti

namespace TauCeti.Cocharacter

variable {R H A B : Type*} [CommSemiring R] [Semiring H]
variable [CommSemiring A] [Algebra R A] [CommSemiring B] [Algebra R B]

section Bialgebra

variable [_root_.Bialgebra R H]

/-! ### Points over the line and the punctured line -/

variable (A) in
/-- The constant-point inclusion `M(A) → M(A[T;T⁻¹])`, pullback of points along the structure
map `A → A[T;T⁻¹]`. -/
noncomputable def constPoint :
    WithConv (H →ₐ[R] A) →* WithConv (H →ₐ[R] LaurentPolynomial A) :=
  AlgHom.mapValue (IsScalarTower.toAlgHom R A (LaurentPolynomial A))

variable (A) in
/-- The constant-point inclusion `M(A) → M(A[X])`, pullback of points along `A → A[X]`. -/
noncomputable def constPolyPoint :
    WithConv (H →ₐ[R] A) →* WithConv (H →ₐ[R] Polynomial A) :=
  AlgHom.mapValue (IsScalarTower.toAlgHom R A (Polynomial A))

variable (A) in
/-- The inclusion `M(A[X]) → M(A[T;T⁻¹])` of points over the affine line into points over the
punctured affine line, pullback along `Polynomial.toLaurent`. -/
noncomputable def ofPolyPoint :
    WithConv (H →ₐ[R] Polynomial A) →* WithConv (H →ₐ[R] LaurentPolynomial A) :=
  AlgHom.mapValue (Polynomial.toLaurentAlg.restrictScalars R)

variable (A) in
/-- Evaluation at the origin, `M(A[X]) → M(A)`. -/
noncomputable def evalZeroPoint :
    WithConv (H →ₐ[R] Polynomial A) →* WithConv (H →ₐ[R] A) :=
  AlgHom.mapValue ((Polynomial.aeval (0 : A)).restrictScalars R)

variable (A) in
/-- The constant-point inclusion post-composes a point with the structure map `A → A[T;T⁻¹]`. -/
theorem constPoint_apply (g : WithConv (H →ₐ[R] A)) :
    constPoint A g = toConv ((IsScalarTower.toAlgHom R A (LaurentPolynomial A)).comp g.ofConv) := by
  rw [constPoint, AlgHom.mapValue_apply]

variable (A) in
/-- The constant point attached to `g` takes the constant value `g h` at each function `h`. -/
@[simp]
theorem constPoint_ofConv_apply (g : WithConv (H →ₐ[R] A)) (h : H) :
    (constPoint A g).ofConv h = LaurentPolynomial.C (g.ofConv h) := by
  rw [constPoint_apply, ofConv_toConv, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
    LaurentPolynomial.C_eq_algebraMap]

variable (A) in
/-- On a rational point, the constant-point inclusion agrees with pullback along the structure
map `R → A[T;T⁻¹]`. -/
theorem constPoint_mapValue_ofId (g : WithConv (H →ₐ[R] R)) :
    constPoint A (AlgHom.mapValue (Algebra.ofId R A) g) =
      AlgHom.mapValue (Algebra.ofId R (LaurentPolynomial A)) g := by
  rw [constPoint_apply, AlgHom.mapValue_apply, AlgHom.mapValue_apply, ofConv_toConv,
    ← AlgHom.comp_assoc, Algebra.comp_ofId]

variable (A) in
/-- The constant-point inclusion post-composes a point with the structure map `A → A[X]`. -/
theorem constPolyPoint_apply (g : WithConv (H →ₐ[R] A)) :
    constPolyPoint A g = toConv ((IsScalarTower.toAlgHom R A (Polynomial A)).comp g.ofConv) := by
  rw [constPolyPoint, AlgHom.mapValue_apply]

variable (A) in
/-- The constant-point inclusion `M(A) → M(A[X])` is the map of points induced by the structure
map `A → A[X]`. -/
theorem constPolyPoint_def :
    constPolyPoint (R := R) (H := H) A =
      AlgHom.mapValue (IsScalarTower.toAlgHom R A (Polynomial A)) :=
  (rfl)

variable (A) in
/-- The inclusion of points over the affine line is the map of points induced by
`Polynomial.toLaurent`. -/
theorem ofPolyPoint_def :
    ofPolyPoint (R := R) (H := H) A = AlgHom.mapValue (Polynomial.toLaurentAlg.restrictScalars R) :=
  (rfl)

variable (A) in
/-- The inclusion of points over the affine line post-composes with `Polynomial.toLaurent`. -/
theorem ofPolyPoint_apply (F : WithConv (H →ₐ[R] Polynomial A)) :
    ofPolyPoint A F = toConv ((Polynomial.toLaurentAlg.restrictScalars R).comp F.ofConv) := by
  rw [ofPolyPoint, AlgHom.mapValue_apply]

variable (A) in
/-- Evaluation at the origin is the map of points induced by `X ↦ 0`. -/
theorem evalZeroPoint_def :
    evalZeroPoint (R := R) (H := H) A =
      AlgHom.mapValue ((Polynomial.aeval (0 : A)).restrictScalars R) :=
  (rfl)

variable (A) in
/-- Evaluation at the origin post-composes a point over `A[X]` with `X ↦ 0`. -/
theorem evalZeroPoint_apply (F : WithConv (H →ₐ[R] Polynomial A)) :
    evalZeroPoint A F = toConv (((Polynomial.aeval (0 : A)).restrictScalars R).comp F.ofConv) := by
  rw [evalZeroPoint, AlgHom.mapValue_apply]

variable (A) in
/-- A point over `A[X]` is determined by the point over `A[T;T⁻¹]` that it induces. -/
theorem ofPolyPoint_injective :
    Function.Injective (ofPolyPoint (R := R) (H := H) A) :=
  AlgHom.mapValue_injective Polynomial.toLaurent_injective

/-- A point over `A[T;T⁻¹]` comes from a point over `A[X]` exactly when all its negative
coefficients vanish. -/
theorem exists_ofPolyPoint_eq_iff {p : WithConv (H →ₐ[R] LaurentPolynomial A)} :
    (∃ F : WithConv (H →ₐ[R] Polynomial A), ofPolyPoint A F = p) ↔
      ∀ h : H, ∀ n : ℤ, n < 0 → (p.ofConv h).coeff n = 0 := by
  rw [← exists_algHom_toLaurent_comp_eq_iff]
  constructor
  · rintro ⟨F, rfl⟩
    exact ⟨F.ofConv, by rw [ofPolyPoint_apply, ofConv_toConv]⟩
  · rintro ⟨F, hF⟩
    exact ⟨toConv F, by rw [ofPolyPoint_apply, ofConv_toConv, hF, toConv_ofConv]⟩

/-- The constant coefficient of the point over `A[T;T⁻¹]` induced by a point over `A[X]` is the
value of that point at the origin. -/
@[simp]
theorem _root_.WithConv.coeff_zero_ofPolyPoint_ofConv_apply (F : WithConv (H →ₐ[R] Polynomial A))
    (h : H) : ((ofPolyPoint A F).ofConv h).coeff 0 = (evalZeroPoint A F).ofConv h := by
  simp only [ofPolyPoint_apply, evalZeroPoint_apply, ofConv_toConv, AlgHom.comp_apply,
    AlgHom.restrictScalars_apply, Polynomial.coe_toLaurentAlg, Polynomial.coe_aeval_eq_eval,
    ← Polynomial.coeff_zero_eq_eval_zero]
  exact LaurentPolynomial.coeff_toLaurent_natCast (F.ofConv h) 0

variable (A) in
/-- A constant point over `A[X]` induces the constant point over `A[T;T⁻¹]`. -/
@[simp]
theorem ofPolyPoint_constPolyPoint (g : WithConv (H →ₐ[R] A)) :
    ofPolyPoint A (constPolyPoint A g) = constPoint A g := by
  ext h
  simp [ofPolyPoint_apply, constPolyPoint_apply, constPoint_apply]

variable (A) in
/-- A constant point over `A[X]` evaluates at the origin to the point it came from. -/
@[simp]
theorem evalZeroPoint_constPolyPoint (g : WithConv (H →ₐ[R] A)) :
    evalZeroPoint A (constPolyPoint A g) = g := by
  ext h
  simp [evalZeroPoint_apply, constPolyPoint_apply]

/-! ### Multiplicative-group morphisms on points -/

variable (A) in
/-- The map `𝔾ₘ(A) = Aˣ → M(A)` induced by a multiplicative-group morphism into the
convolution-points monoid, presented contravariantly as a bialgebra homomorphism
`H →ₐc[R] R[T;T⁻¹]`. For commutative `H`, this is the map on points of the monoid-scheme
morphism `𝔾ₘ → Spec H`. -/
noncomputable def pointsHom (l : H →ₐc[R] LaurentPolynomial R) :
    Aˣ →* WithConv (H →ₐ[R] A) :=
  (BialgHom.mapDomain l).comp
    (MultiplicativeGroup.pointsMulEquiv (R := R) (A := A)).symm.toMonoidHom

/-- A multiplicative-group morphism sends a unit to the `𝔾ₘ`-point precomposed with `l`. -/
theorem pointsHom_apply (l : H →ₐc[R] LaurentPolynomial R) (u : Aˣ) :
    pointsHom A l u = BialgHom.mapDomain l (toConv (laurentEval (R := R) u)) := by
  rw [pointsHom, MonoidHom.comp_apply]
  exact congrArg (BialgHom.mapDomain l)
    (MultiplicativeGroup.pointsMulEquiv_symm_apply (R := R) u)

/-- The value of a multiplicative-group morphism at the unit of a `𝔾ₘ`-point `x` is the image of
`x`. -/
@[simp↓] -- Apply before the unit of `x` is unfolded.
theorem pointsHom_pointsMulEquiv (l : H →ₐc[R] LaurentPolynomial R)
    (x : WithConv (LaurentPolynomial R →ₐ[R] A)) :
    pointsHom A l (MultiplicativeGroup.pointsMulEquiv x) = BialgHom.mapDomain l x := by
  rw [pointsHom_apply, ← MultiplicativeGroup.pointsMulEquiv_symm_apply, MulEquiv.symm_apply_apply]

/-- The points of a cocharacter `l` followed by a morphism `f` are the images under `f` of the
points of `l`. -/
theorem pointsHom_comp {K : Type*} [Semiring K] [Bialgebra R K] (l : H →ₐc[R] LaurentPolynomial R)
    (f : K →ₐc[R] H) (u : Aˣ) :
    pointsHom A (l.comp f) u = BialgHom.mapDomain f (pointsHom A l u) := by
  rw [pointsHom_apply, pointsHom_apply, BialgHom.mapDomain_comp, MonoidHom.comp_apply]

variable (R H A) in
/-- The trivial cocharacter has trivial values. -/
@[simp]
theorem pointsHom_trivialCocharacter : pointsHom A (trivialCocharacter R H) = 1 := by
  ext1 u
  rw [pointsHom_apply, trivialCocharacter_def, BialgHom.mapDomain_unitBialgHom_comp_counitBialgHom,
    one_apply]

/-- The opposite cocharacter evaluates at the inverse unit. -/
@[simp]
theorem pointsHom_oppositeCocharacter (l : H →ₐc[R] LaurentPolynomial R) (u : Aˣ) :
    pointsHom A l.oppositeCocharacter u = pointsHom A l u⁻¹ := by
  ext h
  simp [pointsHom_apply, BialgHom.mapDomain_apply, laurentEval_invert]

/-- The `n`-th power of a cocharacter evaluates at the `n`-th power of a unit. -/
@[simp]
theorem _root_.BialgHom.pointsHom_powCocharacter (l : H →ₐc[R] LaurentPolynomial R) (n : ℤ)
    (u : Aˣ) :
    pointsHom A (l.powCocharacter n) u = pointsHom A l (u ^ n) := by
  ext h
  rw [pointsHom_apply, pointsHom_apply, ← laurentEval_comp_mapDomainAlgHom_mulRight]
  simp only [BialgHom.mapDomain_apply, ofConv_toConv, AlgHom.comp_apply, BialgHom.coe_toAlgHom,
    BialgHom.powCocharacter_apply, AddMonoidAlgebra.mapDomainAlgHom_apply,
    AddMonoidHom.coe_mulRight]

/-- Images of multiplicative-group points commute: they lie in the image of the commutative
group `𝔾ₘ(A)`. -/
theorem pointsHom_commute (l : H →ₐc[R] LaurentPolynomial R) (u v : Aˣ) :
    Commute (pointsHom A l u) (pointsHom A l v) :=
  (Commute.all u v).map (pointsHom A l)

variable (A) in
/-- The point `l(T)` with values in `A[T;T⁻¹]`, obtained by evaluating the multiplicative-group
morphism `l` at the tautological unit `T`. For commutative `H`, it is a point of the affine
monoid scheme `Spec H`. -/
noncomputable def genericPoint (l : H →ₐc[R] LaurentPolynomial R) :
    WithConv (H →ₐ[R] LaurentPolynomial A) :=
  pointsHom (LaurentPolynomial A) l (LaurentPolynomial.genericUnit A)

/-- The generic point is the image of the generic unit `T`. -/
theorem genericPoint_eq_pointsHom (l : H →ₐc[R] LaurentPolynomial R) :
    genericPoint A l =
      pointsHom (LaurentPolynomial A) l (LaurentPolynomial.genericUnit A) := by
  rw [genericPoint]

/-- The generic cocharacter point is its coordinate map with coefficients extended to the
value algebra. -/
theorem genericPoint_ofConv (l : H →ₐc[R] LaurentPolynomial R) :
    (genericPoint A l).ofConv =
      (AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId R A)).comp l.toAlgHom := by
  have he : laurentEval (R := R) (LaurentPolynomial.genericUnit A) =
      AddMonoidAlgebra.mapAlgHom ℤ (Algebra.ofId R A) := by
    apply Eq.symm
    apply laurentEval_unique
    simp [LaurentPolynomial.genericUnit_val]
  rw [genericPoint_eq_pointsHom, pointsHom_apply, BialgHom.mapDomain_apply,
    ofConv_toConv, he]

/-- Over the base ring, the generic point is the cocharacter itself, as a point with values in
`R[T;T⁻¹]`. This is not a `simp` lemma, because the formulas for opposite and conjugate cocharacters
are stated for `genericPoint`. -/
theorem _root_.BialgHom.genericPoint_self (l : H →ₐc[R] LaurentPolynomial R) :
    genericPoint R l = toConv (l : H →ₐ[R] LaurentPolynomial R) := by
  ext h
  simp [genericPoint_ofConv]

/-- A cocharacter is determined by its generic point `l(T)` with values in `R[T;T⁻¹]`. -/
theorem genericPoint_injective :
    Function.Injective (genericPoint (R := R) (H := H) R) := by
  intro l l' hll'
  have h := congrArg WithConv.ofConv hll'
  rw [genericPoint_ofConv, genericPoint_ofConv, Algebra.ofId_self,
    AddMonoidAlgebra.mapAlgHom_id] at h
  exact BialgHom.ext fun x ↦ DFunLike.congr_fun h x

/-- **A cocharacter is determined by infinitely many values.** Over a domain `A` containing `R`, two
cocharacters with the same value at infinitely many units are equal. -/
theorem _root_.BialgHom.eq_of_infinite_setOf_pointsHom_eq {A : Type*} [CommRing A] [IsDomain A]
    [Algebra R A] (hA : Function.Injective (algebraMap R A)) {l l' : H →ₐc[R] LaurentPolynomial R}
    (h : {u : Aˣ | pointsHom A l u = pointsHom A l' u}.Infinite) : l = l' := by
  ext x : 1
  refine RingHom.laurent_eval₂_family_injective (algebraMap R A) hA
    (Subtype.val : {u : Aˣ | pointsHom A l u = pointsHom A l' u} → Aˣ)
    (by rwa [Subtype.range_coe]) (funext fun u ↦ ?_)
  simpa [pointsHom_apply, BialgHom.mapDomain_apply, laurentEval_eq_eval₂] using
    DFunLike.congr_fun (congrArg WithConv.ofConv u.property) x

/-- A cocharacter is determined by its points over an extension domain with infinitely
many units. -/
theorem pointsHom_injective {A : Type*} [CommRing A] [IsDomain A] [Infinite Aˣ] [Algebra R A]
    (hA : Function.Injective (algebraMap R A)) :
    Function.Injective (pointsHom (H := H) A (R := R)) := by
  intro l l' h
  exact BialgHom.eq_of_infinite_setOf_pointsHom_eq hA
    (Set.infinite_univ.mono fun u _ ↦ DFunLike.congr_fun h u)

/-- **A cocharacter is determined by one value.** Over a domain `A` containing `R`, two
cocharacters with the same value at a unit of infinite order are equal. -/
theorem _root_.BialgHom.eq_of_pointsHom_eq {A : Type*} [CommRing A] [IsDomain A] [Algebra R A]
    (hA : Function.Injective (algebraMap R A)) {l l' : H →ₐc[R] LaurentPolynomial R} {u : Aˣ}
    (hu : ¬IsOfFinOrder u) (h : pointsHom A l u = pointsHom A l' u) : l = l' := by
  refine BialgHom.eq_of_infinite_setOf_pointsHom_eq hA <|
    (Set.infinite_range_of_injective (injective_pow_iff_not_isOfFinOrder.2 hu)).mono ?_
  rintro _ ⟨n, rfl⟩
  rw [Set.mem_ofPred_eq, map_pow, map_pow, h]

/-- **A cocharacter with finitely many values is trivial.** Over a domain `A` containing `R` with
infinitely many units, only the trivial cocharacter takes finitely many values. -/
theorem _root_.BialgHom.finite_range_pointsHom_iff {A : Type*} [CommRing A] [IsDomain A]
    [Algebra R A] [Infinite Aˣ] (hA : Function.Injective (algebraMap R A))
    {l : H →ₐc[R] LaurentPolynomial R} :
    (Set.range (pointsHom A l)).Finite ↔ l = trivialCocharacter R H := by
  refine ⟨fun h ↦ BialgHom.eq_of_infinite_setOf_pointsHom_eq hA ?_, ?_⟩
  · -- Some value is taken infinitely often. Dividing by one of its arguments gives the value `1`.
    have := h.to_subtype
    obtain ⟨⟨_, u, rfl⟩, hu⟩ :=
      Finite.exists_infinite_fiber (Set.rangeFactorization (pointsHom A l))
    refine ((Set.infinite_coe_iff.mp hu).image (div_left_injective (b := u)).injOn).mono ?_
    rintro _ ⟨v, hv, rfl⟩
    have hv' : pointsHom A l v = pointsHom A l u := by
      simpa only [Set.subtypeVal_rangeFactorization] using congrArg Subtype.val hv
    -- The points of `H` form only a monoid, so `map_div` is not available.
    simpa [div_eq_mul_inv, hv'] using map_mul_eq_one (pointsHom A l) (mul_inv_cancel u)
  · rintro rfl
    exact (Set.finite_singleton 1).subset (by simp)

/-! ### Naturality in the value algebra -/

section Naturality

variable (φ : A →ₐ[R] B) (l : H →ₐc[R] LaurentPolynomial R)

/-- The map from multiplicative-group points is natural in the value algebra. -/
theorem mapValue_pointsHom (u : Aˣ) :
    AlgHom.mapValue φ (pointsHom A l u) = pointsHom B l (Units.map φ.toMonoidHom u) := by
  rw [pointsHom_apply, pointsHom_apply, ← MonoidHom.comp_apply,
    ← BialgHom.mapValue_mapDomain, MonoidHom.comp_apply]
  congr 1
  simp [AlgHom.mapValue_apply, comp_laurentEval]

/-- The value of the generic point at a unit `u` is the value of the cocharacter at `u`. -/
theorem _root_.BialgHom.mapValue_laurentEval_genericPoint (u : Aˣ) :
    AlgHom.mapValue ((laurentEval (R := A) u).restrictScalars R) (genericPoint A l) =
      pointsHom A l u := by
  rw [genericPoint_eq_pointsHom, mapValue_pointsHom]
  congr 1
  ext
  simp

/-- Evaluating a constant point at any unit gives the point back. -/
theorem mapValue_laurentEval_constPoint (u : Aˣ) (g : WithConv (H →ₐ[R] A)) :
    AlgHom.mapValue ((laurentEval (R := A) u).restrictScalars R) (constPoint A g) = g := by
  ext h
  simp [constPoint_apply]

/-- Rescaling the variable of the generic point multiplies it by a constant point:
`l(u T) = l(u) l(T)`. -/
theorem _root_.BialgHom.mapValue_rescale_genericPoint (u : Aˣ) :
    AlgHom.mapValue ((LaurentPolynomial.rescale A u).restrictScalars R) (genericPoint A l) =
      constPoint A (pointsHom A l u) * genericPoint A l := by
  rw [genericPoint_eq_pointsHom, constPoint, mapValue_pointsHom, mapValue_pointsHom, ← map_mul]
  refine congrArg _ (Units.ext ?_)
  simp only [Units.coe_map, Units.val_mul, LaurentPolynomial.genericUnit_val,
    AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, RingHom.coe_coe,
    AlgHom.restrictScalars_apply, IsScalarTower.toAlgHom_apply, LaurentPolynomial.rescale_T,
    zpow_one, LaurentPolynomial.C_eq_algebraMap]

/-- The constant point `l(u)` commutes with the generic point `l(T)`. -/
theorem _root_.BialgHom.constPoint_pointsHom_commute_genericPoint (u : Aˣ) :
    Commute (constPoint A (pointsHom A l u)) (genericPoint A l) := by
  rw [genericPoint_eq_pointsHom, constPoint, mapValue_pointsHom]
  exact pointsHom_commute l _ _

/-- Rescaling the variable does not change a constant point. -/
theorem mapValue_rescale_constPoint (u : Aˣ) (g : WithConv (H →ₐ[R] A)) :
    AlgHom.mapValue ((LaurentPolynomial.rescale A u).restrictScalars R) (constPoint A g) =
      constPoint A g := by
  ext h
  simp [constPoint_apply, ← LaurentPolynomial.C_eq_algebraMap]

/-- The constant-point inclusion is natural in the value algebra. -/
theorem mapValue_constPoint (g : WithConv (H →ₐ[R] A)) :
    AlgHom.mapValue (AddMonoidAlgebra.mapAlgHom ℤ φ) (constPoint A g) =
      constPoint B (AlgHom.mapValue φ g) := by
  ext h
  simp [constPoint_apply]

/-- The image of the generic multiplicative-group point is natural in the value algebra. -/
theorem mapValue_genericPoint :
    AlgHom.mapValue (AddMonoidAlgebra.mapAlgHom ℤ φ) (genericPoint A l) = genericPoint B l := by
  rw [genericPoint, genericPoint, mapValue_pointsHom]
  congr 1
  apply Units.ext
  simp only [Units.coe_map, LaurentPolynomial.genericUnit_val]
  exact LaurentPolynomial.mapAlgHom_T φ 1

/-- The inclusion of points over the affine line is natural in the value algebra. -/
theorem mapValue_ofPolyPoint (F : WithConv (H →ₐ[R] Polynomial A)) :
    AlgHom.mapValue (AddMonoidAlgebra.mapAlgHom ℤ φ) (ofPolyPoint A F) =
      ofPolyPoint B (AlgHom.mapValue (Polynomial.mapAlgHom φ) F) := by
  ext h : 2
  simp [ofPolyPoint_apply]
  induction F.ofConv h using Polynomial.induction_on' <;> simp_all

/-- Evaluation at the origin is natural in the value algebra. -/
theorem mapValue_evalZeroPoint (F : WithConv (H →ₐ[R] Polynomial A)) :
    AlgHom.mapValue φ (evalZeroPoint A F) =
      evalZeroPoint B (AlgHom.mapValue (Polynomial.mapAlgHom φ) F) := by
  ext h
  simp [evalZeroPoint_apply]

end Naturality

/-- If a point `n` satisfies `n l(T) = l'(T) n` for the generic point `T` of `𝔾ₘ`, then it satisfies
`n l(u) = l'(u) n` for every unit `u`, also after a change `φ` of the ring of values. When `n` is a
unit and `l' = l.oppositeCocharacter`, the hypothesis says that `n` inverts `l`. -/
theorem _root_.BialgHom.mapValue_mul_pointsHom_of_constPoint_mul_genericPoint
    {l l' : H →ₐc[R] LaurentPolynomial R} {n : WithConv (H →ₐ[R] A)}
    (hn : constPoint A n * genericPoint A l = genericPoint A l' * constPoint A n)
    (φ : A →ₐ[R] B) (u : Bˣ) :
    _root_.AlgHom.mapValue φ n * pointsHom B l u =
      pointsHom B l' u * _root_.AlgHom.mapValue φ n := by
  have h := congrArg (_root_.AlgHom.mapValue ((laurentEval (R := B) u).restrictScalars R))
    (congrArg (_root_.AlgHom.mapValue (AddMonoidAlgebra.mapAlgHom ℤ φ)) hn)
  simpa only [map_mul, mapValue_constPoint, mapValue_genericPoint, mapValue_laurentEval_constPoint,
    BialgHom.mapValue_laurentEval_genericPoint] using h

/-- The generic point of the opposite cocharacter is a left inverse of the generic point. -/
@[simp]
theorem genericPoint_oppositeCocharacter_mul_genericPoint (l : H →ₐc[R] LaurentPolynomial R) :
    genericPoint A l.oppositeCocharacter * genericPoint A l = 1 := by
  rw [genericPoint_eq_pointsHom, genericPoint_eq_pointsHom, pointsHom_oppositeCocharacter,
    ← map_mul, inv_mul_cancel, map_one]

/-- The generic point of the opposite cocharacter is a right inverse of the generic point. -/
@[simp]
theorem _root_.BialgHom.genericPoint_mul_genericPoint_oppositeCocharacter
    (l : H →ₐc[R] LaurentPolynomial R) :
    genericPoint A l * genericPoint A l.oppositeCocharacter = 1 := by
  simpa only [BialgHom.oppositeCocharacter_oppositeCocharacter] using
    genericPoint_oppositeCocharacter_mul_genericPoint (A := A) l.oppositeCocharacter

/-- Inverting the variable does not change a constant point. -/
theorem _root_.WithConv.mapValue_invert_constPoint (g : WithConv (H →ₐ[R] A)) :
    AlgHom.mapValue (LaurentPolynomial.invert.toAlgHom.restrictScalars R) (constPoint A g) =
      constPoint A g := by
  ext h
  simp [constPoint_apply]

/-- Reversing the cocharacter inverts the variable of the generic point. -/
theorem _root_.BialgHom.mapValue_invert_genericPoint (l : H →ₐc[R] LaurentPolynomial R) :
    AlgHom.mapValue (LaurentPolynomial.invert.toAlgHom.restrictScalars R) (genericPoint A l) =
      genericPoint A l.oppositeCocharacter := by
  rw [genericPoint_eq_pointsHom, mapValue_pointsHom, genericPoint_eq_pointsHom,
    pointsHom_oppositeCocharacter]
  congr 1
  ext
  simp [LaurentPolynomial.genericUnit_val, LaurentPolynomial.genericUnit_inv]

/-- For a cocommutative bialgebra, the values of a convolution product of cocharacters are the
products of their values. -/
@[simp]
theorem pointsHom_convMul [Coalgebra.IsCocomm R H]
    (l l' : WithConv (H →ₐc[R] LaurentPolynomial R)) (u : Aˣ) :
    pointsHom A (l * l').ofConv u = pointsHom A l.ofConv u * pointsHom A l'.ofConv u := by
  simp only [pointsHom_apply, BialgHom.mapDomain_toConv, BialgHom.toAlgHom_convMul, map_mul]

/-- For a cocommutative bialgebra, the opposite of a cocharacter is its inverse for the convolution
product. -/
@[simp]
theorem _root_.BialgHom.toConv_oppositeCocharacter_mul_toConv [Coalgebra.IsCocomm R H]
    (l : H →ₐc[R] LaurentPolynomial R) : toConv l.oppositeCocharacter * toConv l = 1 := by
  apply BialgHom.convToAlgHom_injective
  simp only [map_mul, map_one, BialgHom.convToAlgHom_apply, ← BialgHom.genericPoint_self,
    genericPoint_oppositeCocharacter_mul_genericPoint]

/-- For a cocommutative bialgebra, the opposite of a cocharacter is its right inverse for the
convolution product. -/
@[simp]
theorem _root_.BialgHom.toConv_mul_toConv_oppositeCocharacter [Coalgebra.IsCocomm R H]
    (l : H →ₐc[R] LaurentPolynomial R) : toConv l * toConv l.oppositeCocharacter = 1 := by
  rw [mul_comm, BialgHom.toConv_oppositeCocharacter_mul_toConv]

/-- For a cocommutative bialgebra, the powers of a cocharacter are its powers for the convolution
product. -/
@[simp]
theorem _root_.BialgHom.toConv_powCocharacter [Coalgebra.IsCocomm R H]
    (l : H →ₐc[R] LaurentPolynomial R) (n : ℕ) :
    toConv (l.powCocharacter n) = toConv l ^ n := by
  apply BialgHom.convToAlgHom_injective
  simp only [map_pow, BialgHom.convToAlgHom_apply, ← BialgHom.genericPoint_self,
    genericPoint_eq_pointsHom, BialgHom.pointsHom_powCocharacter, zpow_natCast]

end Bialgebra

section HopfAlgebra

variable [HopfAlgebra R H]

/-- The generic value of the opposite cocharacter is the inverse generic value. -/
@[simp]
theorem genericPoint_oppositeCocharacter (l : H →ₐc[R] LaurentPolynomial R) :
    genericPoint A l.oppositeCocharacter = (genericPoint A l)⁻¹ :=
  eq_inv_of_mul_eq_one_left (genericPoint_oppositeCocharacter_mul_genericPoint l)

variable (A) in
/-- **Conjugation by the generic point of a cocharacter**: the group homomorphism
`G(A) → G(A[T;T⁻¹])` sending an `A`-point `g` to `l(T) · g · l(T)⁻¹`. -/
noncomputable def conjugate (l : H →ₐc[R] LaurentPolynomial R) :
    WithConv (H →ₐ[R] A) →* WithConv (H →ₐ[R] LaurentPolynomial A) :=
  (MulAut.conj (genericPoint A l)).toMonoidHom.comp (constPoint A)

/-- Conjugation by the generic point acts as `g ↦ l(T) · g · l(T)⁻¹`. -/
@[simp]
theorem conjugate_apply (l : H →ₐc[R] LaurentPolynomial R) (g : WithConv (H →ₐ[R] A)) :
    conjugate A l g = genericPoint A l * constPoint A g * (genericPoint A l)⁻¹ := by
  rw [conjugate, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]

/-- **Characters are unchanged by conjugation.** A character takes the same value at a point `g`
and at its conjugate `l(T) · g · l(T)⁻¹`. The rule is `simp↓`, so that it applies before
`conjugate_apply` expands the conjugate. -/
@[simp↓]
theorem _root_.BialgHom.conjugate_ofConv_groupLike (l : H →ₐc[R] LaurentPolynomial R)
    (g : WithConv (H →ₐ[R] A)) (χ : GroupLike R H) :
    (conjugate A l g).ofConv χ = LaurentPolynomial.C (g.ofConv χ) := by
  rw [← GroupLike.val_characterValue]
  simp only [conjugate_apply, map_mul, map_inv, mul_inv_cancel_comm]
  simp [constPoint_apply]

end HopfAlgebra

end TauCeti.Cocharacter

namespace BialgHom

open TauCeti.Cocharacter

variable {R H K A : Type*} [CommSemiring R] [Semiring H] [Semiring K]
variable [Bialgebra R H] [Bialgebra R K] [CommSemiring A] [Algebra R A]

/-- Inclusion of polynomial-valued points commutes with a group homomorphism. -/
theorem mapDomain_ofPolyPoint (φ : H →ₐc[R] K)
    (F : WithConv (K →ₐ[R] Polynomial A)) :
    BialgHom.mapDomain φ (ofPolyPoint A F) =
      ofPolyPoint A (BialgHom.mapDomain φ F) := by
  ext h
  simp [ofPolyPoint_apply, BialgHom.mapDomain_apply]

/-- Evaluation at the origin commutes with a group homomorphism. -/
theorem mapDomain_evalZeroPoint (φ : H →ₐc[R] K)
    (F : WithConv (K →ₐ[R] Polynomial A)) :
    BialgHom.mapDomain φ (evalZeroPoint A F) =
      evalZeroPoint A (BialgHom.mapDomain φ F) := by
  ext h
  simp [evalZeroPoint_apply, BialgHom.mapDomain_apply]

end BialgHom

namespace WithConv

variable {R H A : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [CommSemiring A] [Algebra R A]

/-- The antipode pulls the subalgebra where a Laurent-valued point takes polynomial values
back to the corresponding subalgebra for its inverse. -/
@[simp]
theorem comap_antipodeAlgHom_polynomialSubalgebra (f : WithConv (H →ₐ[R] LaurentPolynomial A)) :
    f.ofConv.polynomialSubalgebra.comap (HopfAlgebra.antipodeAlgHom R H) =
      (f⁻¹).ofConv.polynomialSubalgebra := by
  ext h
  simp only [Subalgebra.mem_comap, AlgHom.mem_polynomialSubalgebra,
    HopfAlgebra.antipodeAlgHom_apply, algHom_inv_apply]

end WithConv
