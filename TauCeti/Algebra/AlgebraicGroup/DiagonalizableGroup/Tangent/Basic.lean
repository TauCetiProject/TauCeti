/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.Tangent.DerivationMap
import TauCeti.Algebra.Module.Equiv.AddMonoidHom

/-!
# Tangent vectors at the counit of a monoid algebra

A tangent derivation of the monoid algebra of a commutative monoid is determined by
its values on coefficient-one monomials. These values form an additive function on
the exponents. Differentiation sends each exponent to the corresponding evaluation
functional on the tangent module.

The differential of characters is additive: `Derivation.algEquivSelf_apply_single_mul`,
`Derivation.algEquivSelf_apply_single_inv` and `Derivation.algEquivSelf_apply_single_prod` give the
values of a tangent vector at products and inverses.

`tangentAddHomEquiv` identifies tangent derivations with additive maps
`Additive X →+ B` by a `B`-linear equivalence. When `B` is a ring, taking
exponents in `ℤ` and evaluating at `1` identifies the tangent space of `𝔾ₘ`
with `B`. See `TauCeti.MultiplicativeGroup.tangentLinearEquiv`.

For an additive character group `X` and a coefficient ring `B`, `tangentLinearEquiv`
expresses the same correspondence using `ℤ`-linear maps on `X`. Changing the character
group by an additive map acts by precomposition on these maps.
-/

public section

namespace TauCeti.DiagonalizableGroup

open TauCeti.Bialgebra

/-- The differential of the trivial character is zero. -/
@[simp↓]
theorem _root_.Derivation.algEquivSelf_apply_single_one {R B X : Type*} [CommSemiring R]
    [Semiring B] [Algebra R B] [CommMonoid X]
    (d : Derivation R (MonoidAlgebra R X) (Bialgebra.CounitAlgebra R (MonoidAlgebra R X) B)) :
    Bialgebra.CounitAlgebra.algEquivSelf R (MonoidAlgebra R X) B
      (d (MonoidAlgebra.single 1 1)) = 0 := by
  rw [← MonoidAlgebra.one_def, d.map_one_eq_zero, map_zero]

/-- The differential of a product of characters is the sum of their differentials. -/
theorem _root_.Derivation.algEquivSelf_apply_single_mul {R B X : Type*} [CommSemiring R]
    [Semiring B] [Algebra R B] [CommMonoid X]
    (d : Derivation R (MonoidAlgebra R X) (Bialgebra.CounitAlgebra R (MonoidAlgebra R X) B))
    (x y : X) :
    Bialgebra.CounitAlgebra.algEquivSelf R (MonoidAlgebra R X) B
        (d (MonoidAlgebra.single (x * y) 1)) =
      Bialgebra.CounitAlgebra.algEquivSelf R (MonoidAlgebra R X) B
          (d (MonoidAlgebra.single x 1)) +
        Bialgebra.CounitAlgebra.algEquivSelf R (MonoidAlgebra R X) B
          (d (MonoidAlgebra.single y 1)) := by
  have h : MonoidAlgebra.single (x * y) (1 : R) =
      MonoidAlgebra.single x 1 * MonoidAlgebra.single y 1 := by
    rw [MonoidAlgebra.single_mul_single, mul_one]
  rw [h, Bialgebra.CounitAlgebra.algEquivSelf_apply_mul, add_comm]
  simp only [MonoidAlgebra.counit_single, CommSemiring.counit_apply, map_one, one_mul]

/-- The differential of an inverse character is the negative of its differential. -/
theorem _root_.Derivation.algEquivSelf_apply_single_inv {R B X : Type*} [CommSemiring R]
    [Ring B] [Algebra R B] [CommGroup X]
    (d : Derivation R (MonoidAlgebra R X) (Bialgebra.CounitAlgebra R (MonoidAlgebra R X) B))
    (x : X) :
    Bialgebra.CounitAlgebra.algEquivSelf R (MonoidAlgebra R X) B
        (d (MonoidAlgebra.single x⁻¹ 1)) =
      -Bialgebra.CounitAlgebra.algEquivSelf R (MonoidAlgebra R X) B
        (d (MonoidAlgebra.single x 1)) := by
  rw [eq_neg_iff_add_eq_zero, ← d.algEquivSelf_apply_single_mul, inv_mul_cancel,
    d.algEquivSelf_apply_single_one]

/-- The differential of a finite product of characters is the sum of their differentials. -/
theorem _root_.Derivation.algEquivSelf_apply_single_prod {R B X ι : Type*} [CommSemiring R]
    [Semiring B] [Algebra R B] [CommMonoid X]
    (d : Derivation R (MonoidAlgebra R X) (Bialgebra.CounitAlgebra R (MonoidAlgebra R X) B))
    (s : Finset ι) (x : ι → X) :
    Bialgebra.CounitAlgebra.algEquivSelf R (MonoidAlgebra R X) B
        (d (MonoidAlgebra.single (∏ i ∈ s, x i) 1)) =
      ∑ i ∈ s, Bialgebra.CounitAlgebra.algEquivSelf R (MonoidAlgebra R X) B
        (d (MonoidAlgebra.single (x i) 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, d.algEquivSelf_apply_single_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, d.algEquivSelf_apply_single_mul, ih]

noncomputable section

variable {R B : Type*}

section

variable {X : Type*} [CommMonoid X] [CommSemiring R] [Semiring B] [Algebra R B]

local notation "A" => MonoidAlgebra R X
local notation "C" => CounitAlgebra R A B

variable (R B) in
/-- Differentiation at the identity takes a monomial to a linear functional on the tangent space.
Multiplication of monomials becomes addition of functionals. -/
def characterToTangentDual : Additive X →+ Module.Dual B (Derivation R A C) where
  toFun m :=
    { toFun := fun d ↦ CounitAlgebra.algEquivSelf R A B (d (MonoidAlgebra.single m.toMul 1))
      map_add' := fun _ _ ↦ (CounitAlgebra.algEquivSelf R A B).map_add _ _
      map_smul' := fun b d ↦ algEquivSelf_derivation_smul_apply b d _ }
  map_zero' := by
    apply LinearMap.ext
    intro d
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
    rw [toMul_zero, ← MonoidAlgebra.one_def, d.map_one_eq_zero, map_zero]
  map_add' m n := by
    apply LinearMap.ext
    intro d
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [toMul_add, d.algEquivSelf_apply_single_mul]

/-- The character differential evaluates a derivation on the coefficient-one monomial
of its exponent and transports the value to `B`. -/
@[simp]
theorem characterToTangentDual_apply (m : Additive X) (d : Derivation R A C) :
    characterToTangentDual R B m d = CounitAlgebra.algEquivSelf R A B
      (d (MonoidAlgebra.single m.toMul 1)) := by
  simp only [characterToTangentDual, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk]

private def monomialValues : Derivation R A C →ₗ[B] (Additive X →+ B) where
  toFun d := (LinearMap.evalAddMonoidHom d).comp (characterToTangentDual R B)
  map_add' d e := by
    apply AddMonoidHom.ext
    intro m
    simp only [add_apply, AddMonoidHom.comp_apply, LinearMap.evalAddMonoidHom_apply,
      map_add]
  map_smul' b d := by
    apply AddMonoidHom.ext
    intro m
    simp only [AddMonoidHom.comp_apply, LinearMap.evalAddMonoidHom_apply, AddMonoidHom.smul_apply,
      map_smul, RingHom.id_apply]

private theorem monomialValues_apply (d : Derivation R A C) (m : Additive X) :
    monomialValues d m = characterToTangentDual R B m d := by
  simp only [monomialValues, LinearMap.coe_mk, AddHom.coe_mk, AddMonoidHom.comp_apply,
    LinearMap.evalAddMonoidHom_apply]

private theorem monomialValues_injective :
    Function.Injective (monomialValues (R := R) (B := B) (X := X)) := by
  intro d e h
  suffices he : d.toLinearMap = e.toLinearMap from
    Derivation.ext fun x ↦ LinearMap.congr_fun he x
  apply (MonoidAlgebra.basis X R).ext
  intro m
  rw [MonoidAlgebra.basis_apply]
  apply (CounitAlgebra.algEquivSelf R A B).injective
  simpa only [monomialValues_apply, characterToTangentDual_apply, toMul_ofMul,
    Derivation.coeFn_coe] using
    DFunLike.congr_fun h (Additive.ofMul m)

open TrivSqZeroExt in
private theorem monomialValues_surjective :
    Function.Surjective (monomialValues (R := R) (B := B) (X := X)) := by
  intro f
  let c := (CounitAlgebra.algEquivSelf R A B).symm
  -- The lift only needs a monoid map, so neither negatives nor units are needed.
  let v : X →* DualNumber C :=
    { toFun := fun m ↦ 1 + inr (c (f (Additive.ofMul m)))
      map_one' := by rw [ofMul_one, map_zero, map_zero, inr_zero, add_zero]
      map_mul' := by
        intro m n
        ext <;> simp [add_comm] }
  let q : A →ₐ[R] DualNumber C := MonoidAlgebra.lift R _ _ v
  have hsingle (m : X) :
      q (MonoidAlgebra.single m 1) = 1 + inr (c (f (Additive.ofMul m))) := by
    simp only [q, MonoidAlgebra.lift_single, one_smul, v, MonoidHom.coe_mk, OneHom.coe_mk]
  have hq : (fstHom R C C).comp q = IsScalarTower.toAlgHom R A C := by
    apply MonoidAlgebra.algHom_ext
    · intro m
      simp only [AlgHom.comp_apply, hsingle, fstHom_apply, fst_add, fst_one, fst_inr, add_zero,
        IsScalarTower.toAlgHom_apply, CounitAlgebra.algebraMap_apply,
        MonoidAlgebra.counit_single, _root_.Bialgebra.counit_one,
        ← CounitAlgebra.algebraMap_base R A B, map_one]
    · ext
  refine ⟨(derivationToTrivSqZeroExtEquivLift R A C).symm ⟨q, hq⟩, ?_⟩
  apply AddMonoidHom.ext
  intro m
  rw [monomialValues_apply, characterToTangentDual_apply,
    derivationToTrivSqZeroExtEquivLift_symm_apply]
  simp only [hsingle, snd_add, snd_one, snd_inr, zero_add, ofMul_toMul, c,
    AlgEquiv.apply_symm_apply]

/-- At the counit of a monoid algebra, a tangent derivation is the same as an additive
function on the exponents. This applies to commutative monoids with no chosen generators. -/
def tangentAddHomEquiv : Derivation R A C ≃ₗ[B] (Additive X →+ B) :=
  LinearEquiv.ofBijective monomialValues ⟨monomialValues_injective, monomialValues_surjective⟩

/-- The additive function takes each exponent to the derivative of its monomial. -/
@[simp]
theorem tangentAddHomEquiv_apply (d : Derivation R A C) (m : Additive X) :
    tangentAddHomEquiv d m = characterToTangentDual R B m d := by
  unfold tangentAddHomEquiv
  -- The constructor stores the two components of Function.Bijective as a conjunction.
  erw [LinearEquiv.ofBijective_apply]
  exact monomialValues_apply d m

/-- The tangent vector associated to an additive function differentiates each
monomial to the value of that function on its exponent. -/
@[simp↓]
theorem tangentAddHomEquiv_symm_apply_single (f : Additive X →+ B) (x : X) :
    CounitAlgebra.algEquivSelf R A B
      (tangentAddHomEquiv.symm f (MonoidAlgebra.single x 1)) = f (.ofMul x) := by
  simpa only [LinearEquiv.apply_symm_apply, characterToTangentDual_apply, toMul_ofMul] using
    (tangentAddHomEquiv_apply ((tangentAddHomEquiv (R := R)).symm f) (.ofMul x)).symm

end

end

section Tangent

variable (R : Type*) [CommSemiring R] (X : Type*) [AddCommGroup X]
  (B : Type*) [Ring B] [Algebra R B]

/-- **The tangent space at the identity of a diagonalizable group** `D(X)`, with coefficients in an
algebra `B`, is the group of additive maps `X → B`: a tangent vector `d` corresponds to the map
`x ↦ d x` that differentiates the characters. For a free group `X`,
`TauCeti.SplitTorus.tangentLinearEquiv` describes it by the values on a basis. -/
noncomputable def tangentLinearEquiv :
    Derivation R (MonoidAlgebra R (Multiplicative X))
      (CounitAlgebra R (MonoidAlgebra R (Multiplicative X)) B) ≃ₗ[B] (X →ₗ[ℤ] B) :=
  (tangentAddHomEquiv.trans
    ((AddEquiv.additiveMultiplicative X).addMonoidHomCongrLeftLinearEquiv B (B := B))).trans
      (addMonoidHomLequivInt B)

variable {R X B}

/-- The additive map of a tangent vector consists of the derivatives of the characters. -/
@[simp]
theorem tangentLinearEquiv_apply
    (d : Derivation R (MonoidAlgebra R (Multiplicative X))
      (CounitAlgebra R (MonoidAlgebra R (Multiplicative X)) B)) (x : X) :
    tangentLinearEquiv R X B d x =
      CounitAlgebra.algEquivSelf R (MonoidAlgebra R (Multiplicative X)) B
        (d (MonoidAlgebra.single (.ofAdd x) 1)) := by
  rw [tangentLinearEquiv, LinearEquiv.trans_apply]
  -- The second composition uses the additive structure on Additive (Multiplicative X).
  erw [LinearEquiv.trans_apply]
  simp only [addMonoidHomLequivInt_apply, AddMonoidHom.coe_toIntLinearMap]
  -- The same mismatch occurs when evaluating the change of domain. After removing the
  -- type tags, the monomial evaluation in tangentAddHomEquiv is definitional.
  erw [AddEquiv.addMonoidHomCongrLeftLinearEquiv_apply,
    AddEquiv.additiveMultiplicative_symm_apply]

/-- The tangent vector of an additive map `c` differentiates the character `x` to `c x`. -/
-- Apply before the underlying algebra equivalence is unfolded.
@[simp↓]
theorem algEquivSelf_tangentLinearEquiv_symm_single (c : X →ₗ[ℤ] B) (x : X) :
    CounitAlgebra.algEquivSelf R (MonoidAlgebra R (Multiplicative X)) B
      ((tangentLinearEquiv R X B).symm c (MonoidAlgebra.single (.ofAdd x) 1)) = c x := by
  rw [← tangentLinearEquiv_apply, LinearEquiv.apply_symm_apply]

/-- **Naturality in the character group.** The differential of the homomorphism `D(Y) → D(X)` given
by `f : X →+ Y` restricts the additive maps on `Y` along `f`. -/
theorem tangentLinearEquiv_derivationComp_mapDomainBialgHom {Y : Type*} [AddCommGroup Y]
    (f : X →+ Y) (d : Derivation R (MonoidAlgebra R (Multiplicative Y))
      (CounitAlgebra R (MonoidAlgebra R (Multiplicative Y)) B)) :
    tangentLinearEquiv R X B
        (derivationComp (MonoidAlgebra.mapDomainBialgHom R f.toMultiplicative) d) =
      tangentLinearEquiv R Y B d ∘ₗ f.toIntLinearMap := by
  ext x
  -- `simp` alone would unfold `CounitAlgebra.algEquivSelf`.
  simp only [tangentLinearEquiv_apply, algEquivSelf_derivationComp_apply, LinearMap.comp_apply,
    AddMonoidHom.coe_toIntLinearMap, BialgHom.coe_toAlgHom, MonoidAlgebra.mapDomainBialgHom_single,
    AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd]

end Tangent

end TauCeti.DiagonalizableGroup
