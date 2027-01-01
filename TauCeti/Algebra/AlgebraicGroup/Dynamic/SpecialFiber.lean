/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PrincipalIdealDomain
public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Over
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Dynamic.SemiInvariant.LocalRing
import TauCeti.Algebra.AlgebraicGroup.Dynamic.SemiInvariant.Parabolic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
import TauCeti.Algebra.AlgebraicGroup.Parabolic.FieldExtension

/-!
# Dynamic subgroups that are parabolic on the special fibre

Let `R` be a local principal ideal domain, for example a discrete valuation ring, with residue field
`κ` and fraction field `K`. Let `G` be a smooth affine group over `R` with connected generic fibre,
and let `λ` be a cocharacter of `G`. Then `P(λ)` is a parabolic subgroup of `G` if and only if its
special fibre is a parabolic subgroup of `G_κ`
(`TauCeti.Cocharacter.isParabolicOver_parabolicDefiningHopfIdeal_iff_residueField`). In particular
the generic fibre of `P(λ)` is then a parabolic subgroup of `G_K`. The group is not assumed to be
reductive, and there is no hypothesis on the characteristics.

The application to the Iwasawa decomposition is in
`TauCeti/Algebra/AlgebraicGroup/Dynamic/Iwasawa/SpecialFiber.lean`.

For the proof, there is a function `f` on `G` that is a parabolic semi-invariant for `λ` and is
separating over the algebraically closed extensions of `κ`, since `P(λ)` is parabolic there. Then it
is separating over all algebraically closed fields over `R`
(`Cocharacter.IsParabolicSemiInvariant.isSeparatingParabolicSemiInvariant_of_forall_isLocalHom`),
so the geometric generic fibre of `P(λ)` is parabolic
(`TauCeti.Cocharacter.IsSeparatingParabolicSemiInvariant.isParabolicOverAlgClosed`).

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXVI, for reductive groups.
-/

public section

open scoped TensorProduct
open WithConv TauCeti TauCeti.Cocharacter IsLocalRing

universe u

namespace TauCeti.Cocharacter

variable {R : Type u} [CommRing R] {H : Type u} [CommRing H] [HopfAlgebra R H] [Algebra.Smooth R H]

/-- **The dynamic subgroup `P(λ)` is parabolic if its special fibre is.** Let `R` be a local
principal ideal domain with residue field `κ`, and let `λ` be a cocharacter of a smooth affine group
`G` over `R` with connected generic fibre. Then `P(λ)` is a parabolic subgroup of `G` over `R` if
and only if its special fibre is a parabolic subgroup of `G_κ`. -/
theorem isParabolicOver_parabolicDefiningHopfIdeal_iff_residueField
    [IsPrincipalIdealRing R] [IsLocalRing R] (K : Type u) [Field K] [Algebra R K]
    [IsFractionRing R K] [ConnectedSpace (PrimeSpectrum (K ⊗[R] H))]
    (l : H →ₐc[R] LaurentPolynomial R) :
    HopfIdeal.IsParabolicOver R (.of R H) (parabolicDefiningHopfIdeal l) ↔
      HopfIdeal.IsParabolic (ResidueField R) (.of _ (ResidueField R ⊗[R] H))
        (parabolicDefiningHopfIdeal (l.baseChangeCocharacter (ResidueField R))) := by
  have : IsDomain R := (IsFractionRing.injective R K).isDomain
  refine ⟨fun hl ↦ ?_, fun hl ↦ (HopfIdeal.isParabolicOver_iff _ _ _).mpr
    ⟨l.smooth_quotient_parabolicDefiningHopfIdeal, fun k _ _ _ ↦ ?_⟩⟩
  · rw [← baseChangeHopfIdeal_parabolicDefiningHopfIdeal]
    exact (hl.baseChange (ResidueField R)).isParabolic
  rw [← baseChangeHopfIdeal_parabolicDefiningHopfIdeal] at hl
  have hκ (k : Type u) [Field k] [Algebra R k] [IsAlgClosed k] [IsLocalHom (algebraMap R k)] :=
    HopfIdeal.IsParabolicOver.geometricFiber_of_isLocalHom (H := .of R H) hl.isParabolicOver k
  by_cases hk : Function.Injective (algebraMap R k)
  · -- At a geometric generic point, use a semi-invariant function.
    obtain ⟨f, hf, hsep⟩ := exists_isParabolicSemiInvariant_and_forall_isSeparatingOver l
    have hf' := hf.isSeparatingParabolicSemiInvariant_of_forall_isLocalHom fun k _ _ _ _ ↦
      hsep k (baseChangeHopfIdeal_parabolicDefiningHopfIdeal (S := k) l ▸ hκ k)
    let _ : Algebra K k := (IsFractionRing.lift hk).toAlgebra
    have : IsScalarTower R K k :=
      .of_algebraMap_eq fun r ↦ (IsFractionRing.lift_algebraMap hk r).symm
    have := connectedSpace_primeSpectrum_tensorProduct_of_isScalarTower (R := R) K k H
    rw [baseChangeHopfIdeal_parabolicDefiningHopfIdeal]
    exact hf'.isParabolicOverAlgClosed k
  · -- Otherwise the kernel of `R → k` is the maximal ideal.
    have : (RingHom.ker (algebraMap R k)).IsPrime := RingHom.ker_isPrime _
    have hker : RingHom.ker (algebraMap R k) = maximalIdeal R :=
      eq_maximalIdeal (IsPrime.to_maximal_ideal
        ((RingHom.injective_iff_ker_eq_bot _).not.mp hk))
    have : IsLocalHom (algebraMap R k) :=
      ((local_hom_tfae _).out 5 1).mp <| by
        rw [maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, hker]
    exact hκ k

/-- **The generic fibre of `P(λ)` is parabolic if the special fibre is.** Let `R` be a local
principal ideal domain with fraction field `K` and residue field `κ`, and let `λ` be a cocharacter
of a smooth affine group `G` over `R` with connected generic fibre. If the special fibre of `P(λ)`
is a parabolic subgroup of `G_κ`, then its generic fibre is a parabolic subgroup of `G_K`. -/
theorem isParabolic_parabolicDefiningHopfIdeal_of_residueField
    [IsPrincipalIdealRing R] [IsLocalRing R] (K : Type u) [Field K] [Algebra R K]
    [IsFractionRing R K] [ConnectedSpace (PrimeSpectrum (K ⊗[R] H))]
    {l : H →ₐc[R] LaurentPolynomial R}
    (hl : HopfIdeal.IsParabolic (ResidueField R) (.of _ (ResidueField R ⊗[R] H))
      (parabolicDefiningHopfIdeal (l.baseChangeCocharacter (ResidueField R)))) :
    HopfIdeal.IsParabolic K (.of K (K ⊗[R] H))
      (parabolicDefiningHopfIdeal (l.baseChangeCocharacter K)) := by
  rw [← baseChangeHopfIdeal_parabolicDefiningHopfIdeal]
  exact (((isParabolicOver_parabolicDefiningHopfIdeal_iff_residueField K l).mpr hl).baseChange
    K).isParabolic

end TauCeti.Cocharacter
