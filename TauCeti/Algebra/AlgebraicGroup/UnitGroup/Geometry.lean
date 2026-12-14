/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Algebra.AlgebraicGroup.UnitGroup.Points
public import TauCeti.RingTheory.KrullDimension.FiniteType
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import TauCeti.RingTheory.NormTrace.BaseChange

/-!
# Geometry of the unit group

Inverting the generic norm in the polynomial algebra preserves standard smoothness and
the relative dimension. Over an irreducible base the open is also irreducible, even
when the base is nonreduced. Over a field its Krull dimension equals the dimension of
the algebra. These descriptions persist under scalar extension because the generic norm
commutes with base change.
-/

public section

open scoped TensorProduct
open MvPolynomial

namespace TauCeti.UnitGroup

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] [Fintype ι]
    (b : Module.Basis ι R A)

/-- The principal open is standard smooth of relative dimension the size of the basis. -/
theorem isStandardSmoothOfRelativeDimension :
    Algebra.IsStandardSmoothOfRelativeDimension (Nat.card ι) R (CoordinateRing b) := by
  let := Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial R ι
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (MvPolynomial ι R) (CoordinateRing b) :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away (normPolynomial b)
  simpa only [zero_add] using Algebra.IsStandardSmoothOfRelativeDimension.trans
    (Nat.card ι) 0 R (MvPolynomial ι R) (CoordinateRing b)

/-- The unit group is smooth over its base. -/
theorem smooth : Algebra.Smooth R (CoordinateRing b) := by
  have := isStandardSmoothOfRelativeDimension b
  have : Algebra.IsStandardSmooth R (CoordinateRing b) :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (Nat.card ι)
  infer_instance

/-- The coordinate ring is a domain exactly when the base is a domain. -/
theorem isDomain_iff : IsDomain (CoordinateRing b) ↔ IsDomain R := by
  constructor
  · intro h
    let f := (basePointsEquiv b).symm 1
    have hl : Function.LeftInverse f (algebraMap R (CoordinateRing b)) := f.commutes
    exact hl.injective.isDomain (algebraMap R (CoordinateRing b))
  · intro h
    exact Localization.Away.isDomain (normPolynomial_ne_zero b)

/-- Irreducibility of the unit group is equivalent to irreducibility of the base.
This also covers nonreduced bases. -/
theorem irreducibleSpace_iff :
    IrreducibleSpace (PrimeSpectrum (CoordinateRing b)) ↔ IrreducibleSpace (PrimeSpectrum R) := by
  let f := (basePointsEquiv b).symm 1
  constructor
  · intro h
    refine Function.Surjective.irreducibleSpace
      (PrimeSpectrum.continuous_comap (algebraMap R (CoordinateRing b))) fun p ↦ ?_
    refine ⟨PrimeSpectrum.comap f.toRingHom p, ?_⟩
    have e : f.toRingHom.comp (algebraMap R (CoordinateRing b)) = RingHom.id R :=
      RingHom.ext f.commutes
    rw [← PrimeSpectrum.comap_comp_apply, e, PrimeSpectrum.comap_id]
  · intro h
    have : (nilradical R).IsPrime := PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.mp h
    -- Reduction of the coefficients realizes the nilradical as a prime kernel.
    have hp : IrreducibleSpace (PrimeSpectrum (MvPolynomial ι R)) := by
      rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical]
      have he : nilradical (MvPolynomial ι R) =
          RingHom.ker (MvPolynomial.map (σ := ι) (Ideal.Quotient.mk (nilradical R))) := by
        ext p
        simp [RingHom.mem_ker, MvPolynomial.ext_iff, MvPolynomial.coeff_map,
          Ideal.Quotient.eq_zero_iff_mem, mem_nilradical, MvPolynomial.isNilpotent_iff]
      rw [he]
      exact RingHom.ker_isPrime _
    have : Nonempty (PrimeSpectrum (CoordinateRing b)) :=
      Nonempty.map (PrimeSpectrum.comap f.toRingHom) inferInstance
    exact (PrimeSpectrum.localization_away_isOpenEmbedding (CoordinateRing b)
      (normPolynomial b)).irreducibleSpace

/-- Over a field the Krull dimension of the unit group is the dimension of the algebra. -/
theorem ringKrullDim_eq {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (e : Module.Basis ι K B) : ringKrullDim (CoordinateRing e) = Module.finrank K B := by
  rw [ringKrullDim_localization_away K (normPolynomial_ne_zero e),
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Module.finrank_eq_nat_card_basis e]

variable (S : Type*) [CommRing S] [Algebra R S]

/-- The principal open of units commutes with arbitrary extension of scalars. -/
noncomputable def baseChangeEquiv :
    S ⊗[R] CoordinateRing b ≃ₐ[S] CoordinateRing (Algebra.TensorProduct.basis S b) := by
  refine (IsLocalization.Away.tensorProductEquivTMulRight R S (normPolynomial b)
    (CoordinateRing b)).trans (IsLocalization.algEquivOfAlgEquiv
      (M := Submonoid.powers ((1 : S) ⊗ₜ[R] normPolynomial b))
      (T := Submonoid.powers (normPolynomial (Algebra.TensorProduct.basis S b)))
      _ _ (MvPolynomial.algebraTensorAlgEquiv R S) ?_)
  rw [Submonoid.map_powers, algebraTensorAlgEquiv_tmul, one_smul]
  exact congrArg Submonoid.powers (Algebra.norm_sum_X_tmul_tensorProductBasis (T := S) b).symm

/-- On polynomial functions the base change is coefficientwise. -/
theorem baseChangeEquiv_one_tmul (p : MvPolynomial ι R) :
    baseChangeEquiv b S (1 ⊗ₜ[R] algebraMap _ (CoordinateRing b) p) =
      algebraMap _ (CoordinateRing (Algebra.TensorProduct.basis S b))
        (MvPolynomial.map (algebraMap R S) p) := by
  rw [baseChangeEquiv, AlgEquiv.trans_apply, IsLocalization.Away.tensorProductEquivTMulRight_tmul,
    IsLocalization.algEquivOfAlgEquiv_eq, algebraTensorAlgEquiv_tmul, one_smul]

/-- After arbitrary base change the unit group remains irreducible exactly when the new
base is irreducible. In particular it is geometrically connected over any field. -/
theorem irreducibleSpace_baseChange_iff :
    IrreducibleSpace (PrimeSpectrum (S ⊗[R] CoordinateRing b)) ↔
      IrreducibleSpace (PrimeSpectrum S) :=
  (PrimeSpectrum.homeomorphOfRingEquiv (baseChangeEquiv b S).toRingEquiv).irreducibleSpace_iff.trans
    (irreducibleSpace_iff (Algebra.TensorProduct.basis S b))

end TauCeti.UnitGroup
