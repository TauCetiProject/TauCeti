/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints
public import TauCeti.Algebra.AlgebraicGroup.Tangent.DerivationMap
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Naturality
public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.AlgebraicGroup.Tangent.Map

/-!
# The tangent Lie algebra of the multiplicative group

The tangent module at the identity of the multiplicative group is free of rank one. A tangent
derivation of the Laurent polynomial Hopf algebra `R[T;T⁻¹]` is determined by its value on `T`,
and every value in a coefficient ring `B` occurs. The resulting equivalence is `B`-linear,
even when `B` is noncommutative. For commutative `B`, the tangent Lie bracket vanishes.

## Main declarations

* `TauCeti.MultiplicativeGroup.derivation_T_zsmul`: tangent derivations evaluate every
  Laurent monomial by its exponent times their value on `T`.
* `TauCeti.MultiplicativeGroup.tangentLinearEquiv`: the tangent space of `𝔾ₘ` is linearly
  equivalent to `B`.
* `TauCeti.MultiplicativeGroup.derivationToTrivSqZeroExtEquivLift_tangentLinearEquiv_symm` and
  `TauCeti.MultiplicativeGroup.derivationMulEquivTangentKer_tangentLinearEquiv_symm`: the
  dual-number point attached to `tangentLinearEquiv.symm b` is Laurent evaluation at the
  dual-number unit `1 + ε b`.
* `TauCeti.MultiplicativeGroup.dualNumberPoint_tangentLinearEquiv_symm` and
  `BialgHom.dualNumberPoint_derivationComp_tangentLinearEquiv_symm`: the same two computations for
  `Derivation.dualNumberPoint`, whose dual numbers have coefficients in `B` itself.
* `BialgHom.derivationMulEquivTangentKer_derivationComp_tangentLinearEquiv_symm`: the dual-number
  tangent point of a cocharacter's differential at `b` is `Cocharacter.pointsHom` at `1 + ε b`.
* `TauCeti.MultiplicativeGroup.tangent_bracket_eq_zero`: the tangent Lie bracket of `𝔾ₘ`
  vanishes.
* `TauCeti.MultiplicativeGroup.mapValue_derivationComp_tangentLinearEquiv_symm_one`:
  coefficient change preserves a cocharacter's unit tangent differential.
* `TauCeti.MultiplicativeGroup.span_singleton_cotangentMap_T_one_eq_top`,
  `TauCeti.MultiplicativeGroup.finrank_cotangentSpace`: the cotangent space of `𝔾ₘ` at the identity
  has rank one and is spanned by the class of `T`.
* `TauCeti.MultiplicativeGroup.derivationComp_invert`: pulling a tangent derivation of `𝔾ₘ`
  back along inversion `T ↦ T⁻¹` negates it.

## References

The construction follows the formal pattern of
`TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Tangent`.
Laurent evaluation at a unit and the dual-number derivation dictionary construct the inverse
equivalence. Laurent-polynomial induction and the counit formula for `T` come from Mathlib's
`Mathlib.Algebra.Polynomial.Laurent` and `Mathlib.RingTheory.Bialgebra.MonoidAlgebra`.
-/

public section

open scoped LaurentPolynomial

namespace TauCeti

namespace MultiplicativeGroup

open TauCeti.Bialgebra _root_.TrivSqZeroExt

universe u w

noncomputable section

variable {R : Type u} [CommSemiring R]
variable {B : Type w}

local notation "H" => R[T;T⁻¹]
local notation "C" => CounitAlgebra R H B

section Semiring

variable [Semiring B] [Algebra R B]

private lemma derivation_T_add (d : Derivation R H C) (m n : ℤ) :
    d (LaurentPolynomial.T (m + n)) =
      d (LaurentPolynomial.T m) + d (LaurentPolynomial.T n) := by
  rw [LaurentPolynomial.T_add, Derivation.leibniz]
  apply (CounitAlgebra.algEquivSelf R H B).injective
  simp only [map_add, CounitAlgebra.algEquivSelf_smul, LaurentPolynomial.counit_T,
    map_one, one_mul, add_comm]

private def monomialValues (d : Derivation R H C) : ℤ →+ C where
  toFun n := d (LaurentPolynomial.T n)
  map_zero' := by simp
  map_add' := derivation_T_add d

private lemma monomialValues_apply (d : Derivation R H C) (n : ℤ) :
    monomialValues d n = d (LaurentPolynomial.T n) :=
  rfl

/-- Two tangent derivations of the Laurent polynomial algebra are equal if they agree on `T`. -/
@[ext]
theorem derivation_ext {d e : Derivation R H C}
    (h : d (LaurentPolynomial.T 1) = e (LaurentPolynomial.T 1)) : d = e := by
  have hT (n : ℤ) : d (LaurentPolynomial.T n) = e (LaurentPolynomial.T n) :=
    DFunLike.congr_fun
      (AddMonoidHom.ext_int (f := monomialValues d) (g := monomialValues e) h) n
  apply Derivation.ext
  intro p
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n a =>
      rw [Derivation.leibniz, Derivation.leibniz, hT]
      rw [LaurentPolynomial.C_eq_algebraMap, Derivation.map_algebraMap,
        Derivation.map_algebraMap]

private noncomputable def tangentCoordinate : Derivation R H C →ₗ[B] B where
  toFun d := CounitAlgebra.algEquivSelf R H B (d (LaurentPolynomial.T 1))
  map_add' _d _e := (CounitAlgebra.algEquivSelf R H B).map_add _ _
  map_smul' b d := algEquivSelf_derivation_smul_apply b d _

private lemma tangentCoordinate_apply (d : Derivation R H C) :
    tangentCoordinate d =
      CounitAlgebra.algEquivSelf R H B (d (LaurentPolynomial.T 1)) :=
  rfl

end Semiring

section Ring

variable [Ring B] [Algebra R B]

/-- A tangent derivation takes `Tⁿ` to the integer multiple `n • d(T)` of its value on `T`. -/
theorem derivation_T_zsmul (d : Derivation R H C) (n : ℤ) :
    d (LaurentPolynomial.T n) = n • d (LaurentPolynomial.T 1) := by
  simpa only [zsmul_one, Int.cast_id, monomialValues_apply] using
    map_zsmul (monomialValues d) n (1 : ℤ)

private theorem tangentCoordinate_surjective :
    Function.Surjective (tangentCoordinate (R := R) (B := B)) := by
  intro b
  let c : C := (CounitAlgebra.algEquivSelf R H B).symm b
  let q : H →ₐ[R] DualNumber C := laurentEval (dualNumberUnit c)
  have hq : (fstHom R C C).comp q = IsScalarTower.toAlgHom R H C := by
    simp only [q, comp_laurentEval, map_fstHom_dualNumberUnit]
    apply (laurentEval_unique 1 _ ?_).symm
    simp only [IsScalarTower.toAlgHom_apply, CounitAlgebra.algebraMap_apply,
      LaurentPolynomial.counit_T, ← CounitAlgebra.algebraMap_base R H B, map_one,
      Units.val_one]
  let d : Derivation R H C :=
    (derivationToTrivSqZeroExtEquivLift R H C).symm ⟨q, hq⟩
  refine ⟨d, ?_⟩
  rw [tangentCoordinate_apply]
  dsimp only [d]
  rw [derivationToTrivSqZeroExtEquivLift_symm_apply]
  simp only [q, laurentEval_T_one, coe_dualNumberUnit, snd_add, snd_one,
    snd_inr, zero_add, c, AlgEquiv.apply_symm_apply]

/-- **The tangent module at the identity of `𝔾ₘ` is free of rank one.** The equivalence sends
a counit-valued derivation to its value on the Laurent generator `T`. -/
noncomputable def tangentLinearEquiv : Derivation R H C ≃ₗ[B] B :=
  LinearEquiv.ofBijective tangentCoordinate
    ⟨fun _ _ h => derivation_ext ((CounitAlgebra.algEquivSelf R H B).injective h),
      tangentCoordinate_surjective⟩

/-- The tangent equivalence evaluates a derivation on the Laurent generator `T`. -/
@[simp]
theorem tangentLinearEquiv_apply (d : Derivation R H C) :
    tangentLinearEquiv d =
      CounitAlgebra.algEquivSelf R H B (d (LaurentPolynomial.T 1)) := by
  rfl

/-- The derivation corresponding to `b : B` takes the Laurent monomial `Tⁿ` to `n • b`.
Values are transported to `B` through `CounitAlgebra.algEquivSelf`; in particular, the values
on `T` and `T⁻¹` are `b` and `-b`. -/
-- Evaluate before simplification removes the coefficient equivalence or changes `T 0`.
@[simp↓]
theorem tangentLinearEquiv_symm_apply_T (b : B) (n : ℤ) :
    CounitAlgebra.algEquivSelf R H B
      ((tangentLinearEquiv (R := R) (B := B)).symm b (LaurentPolynomial.T n)) = n • b := by
  have h : CounitAlgebra.algEquivSelf R H B
      ((tangentLinearEquiv (R := R) (B := B)).symm b (LaurentPolynomial.T 1)) = b := by
    simpa only [tangentLinearEquiv_apply] using
      (tangentLinearEquiv (R := R) (B := B)).apply_symm_apply b
  rw [derivation_T_zsmul, map_zsmul, h]

/-- The dual-number algebra homomorphism corresponding to the tangent derivation
`tangentLinearEquiv.symm b` of `𝔾ₘ` is Laurent evaluation at the dual-number unit `1 + ε b`. -/
theorem derivationToTrivSqZeroExtEquivLift_tangentLinearEquiv_symm (b : B) :
    (derivationToTrivSqZeroExtEquivLift R H C
        ((tangentLinearEquiv (R := R) (B := B)).symm b)).val =
      laurentEval (R := R) (dualNumberUnit ((CounitAlgebra.algEquivSelf R H B).symm b)) := by
  apply laurentEval_unique; refine TrivSqZeroExt.ext ?_ ?_
  · rw [derivationToTrivSqZeroExtEquivLift_apply_fst, CounitAlgebra.algebraMap_apply,
      LaurentPolynomial.counit_T, ← CounitAlgebra.algebraMap_base R H B, map_one,
      coe_dualNumberUnit, fst_add, fst_one, fst_inr, add_zero]
  · rw [derivationToTrivSqZeroExtEquivLift_apply_snd, coe_dualNumberUnit, snd_add, snd_one,
      snd_inr, zero_add]
    apply (CounitAlgebra.algEquivSelf R H B).injective
    rw [tangentLinearEquiv_symm_apply_T, one_zsmul, AlgEquiv.apply_symm_apply]

/-- Coefficient change preserves the image of the multiplicative unit tangent vector under
any cocharacter's differential. -/
theorem mapValue_derivationComp_tangentLinearEquiv_symm_one
    {D A : Type*} [Ring D] [Algebra R D] [CommSemiring A] [Bialgebra R A]
    (ψ : B →ₐ[R] D) (φ : A →ₐc[R] H) :
    Derivation.mapValue ψ (derivationComp (B := B) φ
      ((tangentLinearEquiv (R := R) (B := B)).symm 1)) =
      derivationComp (B := D) φ ((tangentLinearEquiv (R := R) (B := D)).symm 1) := by
  have hgm : Derivation.mapValue ψ ((tangentLinearEquiv (R := R) (B := B)).symm 1) =
      (tangentLinearEquiv (R := R) (B := D)).symm 1 := by
    apply (tangentLinearEquiv (R := R) (B := D)).injective
    simp only [tangentLinearEquiv_apply, Derivation.mapValue_apply,
      CounitAlgebra.algEquivSelf_map, tangentLinearEquiv_symm_apply_T, one_zsmul, map_one]
  rw [Derivation.mapValue_derivationComp, hgm]

end Ring

/-- Applying `domCongrBialgEquiv` along `ℤ`-negation equals `LaurentPolynomial.invert`. -/
@[simp] theorem domCongrBialgEquiv_neg_apply {R : Type u} [CommSemiring R] (p : R[T;T⁻¹]) :
    AddMonoidAlgebra.domCongrBialgEquiv R R (AddEquiv.neg ℤ) p = LaurentPolynomial.invert p := rfl

/-- Pulling a tangent derivation of `𝔾ₘ` back along inversion `T ↦ T⁻¹` negates it. -/
theorem derivationComp_invert {R : Type u} [CommRing R] [Ring B] [Algebra R B]
    (d : Derivation R R[T;T⁻¹] (CounitAlgebra R R[T;T⁻¹] B)) :
    derivationComp (B := B)
      (AddMonoidAlgebra.domCongrBialgEquiv R R (AddEquiv.neg ℤ)).toBialgHom d = -d := by
  apply (tangentLinearEquiv (R := R) (B := B)).injective
  rw [tangentLinearEquiv_apply, algEquivSelf_derivationComp_apply, BialgHom.coe_toAlgHom,
    BialgEquiv.coe_toBialgHom, domCongrBialgEquiv_neg_apply,
    LaurentPolynomial.invert_T, derivation_T_zsmul, map_zsmul, neg_one_zsmul, map_neg,
    tangentLinearEquiv_apply]

section Lie

variable [CommRing B] [Algebra R B]

/-- The dual-number tangent point corresponding to `tangentLinearEquiv.symm b` on `𝔾ₘ` is
Laurent evaluation at the dual-number unit `1 + ε b`. -/
theorem derivationMulEquivTangentKer_tangentLinearEquiv_symm (b : B) :
    (derivationMulEquivTangentKer R H B
        (Multiplicative.ofAdd ((tangentLinearEquiv (R := R) (B := B)).symm b))).val =
      WithConv.toConv
        (laurentEval (R := R) (dualNumberUnit ((CounitAlgebra.algEquivSelf R H B).symm b))) :=
  WithConv.ofConv_injective <| by
    rw [derivationMulEquivTangentKer_apply_ofConv, WithConv.ofConv_toConv, toAdd_ofAdd]
    exact derivationToTrivSqZeroExtEquivLift_tangentLinearEquiv_symm b

/-- The dual-number point `1 + ε d` of the tangent vector `d = tangentLinearEquiv.symm b` of `𝔾ₘ`
is the dual-number unit `1 + ε b`. -/
@[simp]
theorem dualNumberPoint_tangentLinearEquiv_symm {R : Type u} [CommRing R] [Algebra R B] (b : B) :
    ((tangentLinearEquiv (R := R) (B := B)).symm b).dualNumberPoint =
      WithConv.toConv (laurentEval (dualNumberUnit b)) := by
  refine WithConv.ofConv_injective (laurentEval_unique _ _ ?_)
  rw [Derivation.dualNumberPoint_apply, tangentLinearEquiv_symm_apply_T, coe_dualNumberUnit,
    LaurentPolynomial.counit_T, map_one, inl_one, one_zsmul]

/-- **The tangent Lie algebra of `𝔾ₘ` is abelian.** -/
@[simp]
theorem tangent_bracket_eq_zero (d e : Derivation R H C) : ⁅d, e⁆ = 0 :=
  trivial_lie_zero _ _ d e

end Lie

section Cotangent

variable (R : Type u) [CommRing R]

/-- The cotangent class of `Tⁿ` is `n` times the class of `T`. -/
theorem cotangentMap_T (n : ℤ) :
    cotangentMap R R[T;T⁻¹] (LaurentPolynomial.T n) =
      n • cotangentMap R R[T;T⁻¹] (LaurentPolynomial.T 1) := by
  let f : ℤ →+ CotangentSpace R R[T;T⁻¹] :=
    AddMonoidHom.mk' (fun n ↦ cotangentMap R R[T;T⁻¹] (LaurentPolynomial.T n)) fun m n ↦ by
      rw [LaurentPolynomial.T_add, cotangentMap_mul]
      simp [add_comm]
  simpa [f] using map_zsmul f n 1

/-- The cotangent class of the coordinate `T` spans the cotangent space of `𝔾ₘ`. -/
theorem span_singleton_cotangentMap_T_one_eq_top :
    Submodule.span R {cotangentMap R R[T;T⁻¹] (LaurentPolynomial.T 1)} = ⊤ := by
  rw [eq_top_iff]
  rintro c -
  obtain ⟨a, rfl⟩ := cotangentMap_surjective R R[T;T⁻¹] c
  induction a using LaurentPolynomial.induction_on' with
  | add a b ha hb => simpa only [map_add] using Submodule.add_mem _ ha hb
  | C_mul_T n r =>
    rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, cotangentMap_T R n]
    exact Submodule.smul_mem _ r
      (Submodule.smul_of_tower_mem _ n (Submodule.mem_span_singleton_self _))

/-- Some linear functional on the cotangent space of `𝔾ₘ` takes the value one on the class of `T`:
the one which belongs to the tangent vector with parameter one. -/
private theorem exists_apply_cotangentMap_T_one_eq_one :
    ∃ φ : CotangentSpace R R[T;T⁻¹] →ₗ[R] R,
      φ (cotangentMap R R[T;T⁻¹] (LaurentPolynomial.T 1)) = 1 := by
  obtain ⟨φ, hφ⟩ := (Derivation.cotangentLinearEquiv (R := R) (A := R[T;T⁻¹]) (B := R)).surjective
    ((tangentLinearEquiv (R := R) (B := R)).symm 1)
  refine ⟨φ, ?_⟩
  rw [← Derivation.algEquivSelf_cotangentLinearEquiv_apply, hφ, ← tangentLinearEquiv_apply,
    LinearEquiv.apply_symm_apply]

/-- The cotangent space of `𝔾ₘ` at the identity has rank one. -/
theorem finrank_cotangentSpace [Nontrivial R] :
    Module.finrank R (CotangentSpace R R[T;T⁻¹]) = 1 := by
  obtain ⟨φ, hφ⟩ := exists_apply_cotangentMap_T_one_eq_one R
  refine (LinearEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero φ).2 fun c hc ↦ ?_, fun r ↦
    ⟨r • _, by rw [map_smul, hφ, smul_eq_mul, mul_one]⟩⟩).finrank_eq.trans (Module.finrank_self R)
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1
    (span_singleton_cotangentMap_T_one_eq_top R ▸ Submodule.mem_top (x := c))
  rw [map_smul, hφ, smul_eq_mul, mul_one] at hc
  rw [hc, zero_smul]

/-- The cotangent class of the coordinate `T` of `𝔾ₘ` is not zero. -/
theorem cotangentMap_T_one_ne_zero [Nontrivial R] :
    cotangentMap R R[T;T⁻¹] (LaurentPolynomial.T 1) ≠ 0 := fun h ↦ by
  obtain ⟨φ, hφ⟩ := exists_apply_cotangentMap_T_one_eq_one R
  simp [h] at hφ

end Cotangent

end

end MultiplicativeGroup

end TauCeti

namespace BialgHom

open TauCeti TauCeti.Cocharacter WithConv

variable {R H B : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [CommRing B] [Algebra R B]

/-- The dual-number tangent point attached to the differential of a cocharacter `l` on a tangent
vector `b` of `𝔾ₘ` is the image of the dual-number unit `1 + ε b` under `l`. -/
theorem derivationMulEquivTangentKer_derivationComp_tangentLinearEquiv_symm
    (l : H →ₐc[R] LaurentPolynomial R) (b : B) :
    (derivationMulEquivTangentKer R H B
        (Multiplicative.ofAdd (derivationComp (B := B) l
          ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := B)).symm b)))).val =
      Cocharacter.pointsHom (DualNumber (Bialgebra.CounitAlgebra R H B)) l
        (dualNumberUnit ((Bialgebra.CounitAlgebra.algEquivSelf R H B).symm b)) := by
  have hmap := congrArg Subtype.val <|
    tangentKerMap_derivationMulEquivTangentKer (B := B) l
      (Multiplicative.ofAdd ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := B)).symm b))
  rw [toAdd_ofAdd] at hmap; rw [← hmap, tangentKerMap_apply_val, Cocharacter.pointsHom_apply]
  have hgm :=
    MultiplicativeGroup.derivationMulEquivTangentKer_tangentLinearEquiv_symm (R := R) (B := B) b
  have hb : ((Bialgebra.CounitAlgebra.algEquivSelf R (LaurentPolynomial R) B).symm b :
      Bialgebra.CounitAlgebra R H B) = (Bialgebra.CounitAlgebra.algEquivSelf R H B).symm b := by
    rw [Bialgebra.CounitAlgebra.algEquivSelf_symm_apply,
      Bialgebra.CounitAlgebra.algEquivSelf_symm_apply]
  -- `CounitAlgebra R (LaurentPolynomial R) B` and `CounitAlgebra R H B` are definitionally `B`.
  exact (congrArg
    (BialgHom.mapDomain (A := DualNumber (Bialgebra.CounitAlgebra R H B)) l) hgm).trans
    (by rw [hb]; rfl)

/-- The dual-number point `1 + ε dl(b)` attached to the differential of a cocharacter `l` on the
tangent vector `b` of `𝔾ₘ` is the image of the dual-number unit `1 + ε b` under `l`. -/
@[simp]
theorem dualNumberPoint_derivationComp_tangentLinearEquiv_symm {R H B : Type*} [CommRing R]
    [CommRing H] [HopfAlgebra R H] [CommRing B] [Algebra R B] (l : H →ₐc[R] LaurentPolynomial R)
    (b : B) :
    (derivationComp (B := B) l
        ((MultiplicativeGroup.tangentLinearEquiv (R := R) (B := B)).symm b)).dualNumberPoint =
      Cocharacter.pointsHom (DualNumber B) l (dualNumberUnit b) := by
  rw [← Derivation.mapDomain_dualNumberPoint,
    MultiplicativeGroup.dualNumberPoint_tangentLinearEquiv_symm, Cocharacter.pointsHom_apply]

end BialgHom
