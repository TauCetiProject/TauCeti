/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.Lie.UniversalEnveloping.HopfAlgebra
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.AtOne.ClassicalMap
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.AtOne.Hopf
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Classical.Limit
import TauCeti.Algebra.Coalgebra.BaseChange
import TauCeti.Algebra.Lie.Chevalley.Lift

/-!
# The classical comparison maps are Hopf morphisms

The surjections from classical enveloping algebras onto the specialization at `v = 1` with
`K_y = 1` respect the coproduct, counit and antipode. Both comparisons use all the Cartan
directions, including those outside the span of the simple coroots.

* `IntegralFormAtOne.classicalEnvelopingBialgHom` uses the rational realization of a Cartan
  datum relative to a finite basis of the coweight lattice.
* `IntegralFormAtOne.envelopingBaseChangeBialgHom` uses the Chevalley Lie algebra of a finite
  root datum, with scalars extended from the rationals to the coefficient ring.

These are bialgebra homomorphisms between Hopf algebras, so `BialgHomClass.map_antipode`
applies. No injectivity of the comparison maps is asserted.

See G. Lusztig, *Finite dimensional Hopf algebras arising from quantized universal enveloping
algebras*, J. Amer. Math. Soc. 3 (1990), §6.7, for the simply laced, simply connected case.
-/

public section

open LaurentPolynomial RootPairing
open scoped TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra.IntegralFormAtOne

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι X Y κ : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [Finite κ]

-- RingQuot has a separate semiring instance. When applying the enveloping algebra's
-- universal property to the tensor square, select the ring refining that semiring.
private noncomputable local instance tensorSquareRing (D : CartanDatum ι X Y) (R : Type*)
    [CommRing R] [Algebra ℤ[T;T⁻¹] R] :
    Ring (IntegralFormAtOne D R ⊗[R] IntegralFormAtOne D R) :=
  Algebra.TensorProduct.instRing (R := R) (A := IntegralFormAtOne D R) (B := IntegralFormAtOne D R)

section Realization

variable (D : CartanDatum ι X Y) (b : Module.Basis κ ℤ Y)

local notation "U" => _root_.UniversalEnvelopingAlgebra ℚ (KacMoody.PresentedLieAlgebra
  (D.realization b))

/-- The Hopf morphism from the enveloping algebra of the rational realization. -/
noncomputable def classicalEnvelopingBialgHom : U →ₐc[ℚ] IntegralFormAtOne D ℚ := by
  classical
  letI := Fintype.ofFinite κ
  refine .ofAlgHom (classicalEnvelopingHom D b) ?_ ?_ <;>
    apply _root_.UniversalEnvelopingAlgebra.hom_ext <;>
    apply KacMoody.hom_ext <;> intro x <;>
    simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
      Bialgebra.counitAlgHom_apply, Bialgebra.comulAlgHom_apply,
      TauCeti.UniversalEnvelopingAlgebra.counit_ι, TauCeti.UniversalEnvelopingAlgebra.comul_ι,
      map_add, Algebra.TensorProduct.map_tmul, map_one,
      classicalEnvelopingHom_cartanElement_apply, classicalEnvelopingHom_positiveGenerator,
      classicalEnvelopingHom_negativeGenerator]
  · simp
  · simp
  · simp
  · have h : (∑ k, x k • toralH D ℚ (b k)) ∈
        Coalgebra.skewPrimitive ℚ (1 : IntegralFormAtOne D ℚ) 1 :=
      Submodule.sum_mem _ fun k _ => Coalgebra.mem_skewPrimitive.mpr
        ((isPrimitiveElem_toralH D ℚ (b k)).smul (x k))
    exact (add_comm _ _).trans (Coalgebra.mem_skewPrimitive.mp h).comul_eq_tmul_add_tmul.symm
  · exact (add_comm _ _).trans (isPrimitiveElem_dividedE_one D ℚ x).comul_eq_tmul_add_tmul.symm
  · exact (add_comm _ _).trans (isPrimitiveElem_dividedF_one D ℚ x).comul_eq_tmul_add_tmul.symm

@[simp] theorem classicalEnvelopingBialgHom_toAlgHom :
    (classicalEnvelopingBialgHom D b).toAlgHom = classicalEnvelopingHom D b := (rfl)

-- Expose the algebra map before simplification expands the enveloping algebra inclusion.
@[simp↓] theorem classicalEnvelopingBialgHom_apply (x : U) :
    classicalEnvelopingBialgHom D b x = classicalEnvelopingHom D b x := (rfl)

@[simp] theorem comul_classicalEnvelopingHom (x : U) :
    Coalgebra.comul (R := ℚ) (classicalEnvelopingHom D b x) =
      TensorProduct.map (classicalEnvelopingHom D b).toLinearMap
        (classicalEnvelopingHom D b).toLinearMap (Coalgebra.comul x) := by
  simpa only [classicalEnvelopingBialgHom_apply, ← BialgHom.toAlgHom_toLinearMap,
    classicalEnvelopingBialgHom_toAlgHom, AlgHom.toLinearMap_eq_coe] using
    (CoalgHomClass.map_comp_comul_apply (classicalEnvelopingBialgHom D b) x).symm

@[simp] theorem counit_classicalEnvelopingHom (x : U) :
    Coalgebra.counit (R := ℚ) (classicalEnvelopingHom D b x) =
      Coalgebra.counit (R := ℚ) x := by
  simpa only [classicalEnvelopingBialgHom_apply] using
    CoalgHomClass.counit_comp_apply (classicalEnvelopingBialgHom D b) x

@[simp↓] theorem classicalEnvelopingHom_antipode (x : U) :
    classicalEnvelopingHom D b (HopfAlgebra.antipode ℚ x) =
      HopfAlgebra.antipode ℚ (classicalEnvelopingHom D b x) := by
  simpa only [classicalEnvelopingBialgHom_apply] using
    BialgHomClass.map_antipode (classicalEnvelopingBialgHom D b) x

/-- The Hopf morphism from the rational realization is surjective. -/
theorem classicalEnvelopingBialgHom_surjective :
    Function.Surjective (classicalEnvelopingBialgHom D b) := by
  simpa only [Function.Surjective, classicalEnvelopingBialgHom_apply] using
    classicalEnvelopingHom_surjective D b

end Realization

section Chevalley

variable {D : CartanDatum ι X Y} {R : Type*} [CommRing R] [Algebra ℤ[T;T⁻¹] R] [Algebra ℚ R]
  [Module.Finite ℤ Y] {P : RootDatum κ X Y} {b : P.Base} (σ : D.BaseEquiv b)
  (c : P.ChevalleyConstants) (hR : algebraMap ℤ[T;T⁻¹] R (T 1) = 1)

local notation "𝔤" => ℚ ⊗[ℤ] ChevalleyLieAlgebra c
local notation "U" => _root_.UniversalEnvelopingAlgebra ℚ 𝔤

/-- The Hopf morphism from the scalar extension of the enveloping algebra of the rational
Chevalley Lie algebra to the quotient of the specialized integral form. -/
noncomputable def envelopingBaseChangeBialgHom : R ⊗[ℚ] U →ₐc[R] IntegralFormAtOne D R := by
  refine .ofAlgHom (envelopingBaseChangeHom σ c hR) ?_ ?_ <;>
    apply Algebra.TensorProduct.ext_ring <;>
    apply _root_.UniversalEnvelopingAlgebra.hom_ext <;>
    refine b.chevalley_hom_ext c (fun y => ?_) (σ.surjective.forall.mpr fun i => ?_)
      (σ.surjective.forall.mpr fun i => ?_)
  all_goals
    simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
      AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply,
      Bialgebra.counitAlgHom_apply, Bialgebra.comulAlgHom_apply,
      TensorProduct.counit_tmul, TauCeti.Coalgebra.baseChange_comul_tmul,
      TauCeti.UniversalEnvelopingAlgebra.counit_ι, TauCeti.UniversalEnvelopingAlgebra.comul_ι,
      TensorProduct.tmul_add, map_add, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
      Algebra.TensorProduct.map_tmul, envelopingBaseChangeHom_tmul, one_smul,
      envelopingHom_ι, chevalleyHom_cartan]
  · simp
  · simp
  · simp
  · simpa [add_comm] using (isPrimitiveElem_toralH D R y).comul_eq_tmul_add_tmul.symm
  · simpa [add_comm] using (isPrimitiveElem_dividedE_one D R i).comul_eq_tmul_add_tmul.symm
  · simpa [add_comm] using (isPrimitiveElem_dividedF_one D R i).comul_eq_tmul_add_tmul.symm

@[simp] theorem envelopingBaseChangeBialgHom_toAlgHom :
    (envelopingBaseChangeBialgHom σ c hR).toAlgHom = envelopingBaseChangeHom σ c hR := (rfl)

-- Expose the algebra map before simplification expands the enveloping algebra inclusion.
@[simp↓] theorem envelopingBaseChangeBialgHom_apply (x : R ⊗[ℚ] U) :
    envelopingBaseChangeBialgHom σ c hR x = envelopingBaseChangeHom σ c hR x := (rfl)

@[simp] theorem comul_envelopingBaseChangeHom (x : R ⊗[ℚ] U) :
    Coalgebra.comul (R := R) (envelopingBaseChangeHom σ c hR x) =
      TensorProduct.map (envelopingBaseChangeHom σ c hR).toLinearMap
        (envelopingBaseChangeHom σ c hR).toLinearMap (Coalgebra.comul x) := by
  simpa only [envelopingBaseChangeBialgHom_apply, ← BialgHom.toAlgHom_toLinearMap,
    envelopingBaseChangeBialgHom_toAlgHom, AlgHom.toLinearMap_eq_coe] using
    (CoalgHomClass.map_comp_comul_apply (envelopingBaseChangeBialgHom σ c hR) x).symm

@[simp] theorem counit_envelopingBaseChangeHom (x : R ⊗[ℚ] U) :
    Coalgebra.counit (R := R) (envelopingBaseChangeHom σ c hR x) =
      Coalgebra.counit (R := R) x := by
  simpa only [envelopingBaseChangeBialgHom_apply] using
    CoalgHomClass.counit_comp_apply (envelopingBaseChangeBialgHom σ c hR) x

@[simp↓] theorem envelopingBaseChangeHom_antipode (x : R ⊗[ℚ] U) :
    envelopingBaseChangeHom σ c hR (HopfAlgebra.antipode R x) =
      HopfAlgebra.antipode R (envelopingBaseChangeHom σ c hR x) := by
  simpa only [envelopingBaseChangeBialgHom_apply] using
    BialgHomClass.map_antipode (envelopingBaseChangeBialgHom σ c hR) x

/-- The scalar-extended Chevalley comparison is a surjection of Hopf algebras. -/
theorem envelopingBaseChangeBialgHom_surjective :
    Function.Surjective (envelopingBaseChangeBialgHom σ c hR) := by
  simpa only [Function.Surjective, envelopingBaseChangeBialgHom_apply] using
    envelopingBaseChangeHom_surjective σ c hR

end Chevalley

end TauCeti.QuantizedEnvelopingAlgebra.IntegralFormAtOne
