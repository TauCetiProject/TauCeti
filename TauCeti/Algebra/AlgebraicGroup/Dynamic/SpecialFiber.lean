/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Iwasawa.Basic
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

For a reductive model of an unramified group over a nonarchimedean local field this reduces the
hypothesis on `P(λ)` in the Iwasawa decomposition to a statement about the special fibre, which is a
group over a finite field
(`TauCeti.Cocharacter.integralPoints_mul_parabolic_eq_univ_of_isParabolic_residueField`).

For the proof, there is a function `f` on `G` that is a parabolic semi-invariant for `λ` and is
separating over the algebraically closed extensions of `κ`, since `P(λ)` is parabolic there. Then it
is separating over all algebraically closed fields over `R`
(`TauCeti.Cocharacter.IsParabolicSemiInvariant.isSeparatingParabolicSemiInvariant_of_isLocalRing`),
so the geometric generic fibre of `P(λ)` is parabolic
(`TauCeti.Cocharacter.IsSeparatingParabolicSemiInvariant.isParabolicOverAlgClosed`).

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXVI, for reductive groups.
* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local I*, Publ. Math. IHÉS 41 (1972), §4.4.
-/

public section

open scoped Pointwise TensorProduct
open WithConv TauCeti TauCeti.Cocharacter IsLocalRing

universe u

namespace TauCeti.Cocharacter

variable {R : Type u} [CommRing R] {H : Type u} [CommRing H] [HopfAlgebra R H]

/-- If the special fibre of `P(λ)` is parabolic, then so is its fibre at every algebraically closed
extension of the residue field. -/
private theorem isParabolicOverAlgClosed_of_isLocalHom [IsLocalRing R] [Algebra.FiniteType R H]
    {l : H →ₐc[R] LaurentPolynomial R}
    (hl : HopfIdeal.IsParabolic (ResidueField R) (.of _ (ResidueField R ⊗[R] H))
      (parabolicDefiningHopfIdeal (l.baseChangeCocharacter (ResidueField R))))
    (k : Type u) [Field k] [Algebra R k] [IsAlgClosed k] [IsLocalHom (algebraMap R k)] :
    HopfIdeal.IsParabolicOverAlgClosed k (.of k (k ⊗[R] H))
      (parabolicDefiningHopfIdeal (l.baseChangeCocharacter k)) := by
  let _ : Algebra (ResidueField R) k := (ResidueField.lift (algebraMap R k)).toAlgebra
  have : IsScalarTower R (ResidueField R) k := .of_algebraMap_eq fun r ↦
    (ResidueField.lift_residue_apply (algebraMap R k) r).symm
  rw [← baseChangeHopfIdeal_parabolicDefiningHopfIdeal] at hl ⊢
  exact HopfIdeal.IsParabolicOver.geometricFiber_of_baseChange (R := R) (S := ResidueField R)
    (H := .of R H) hl.isParabolicOver k

variable [Algebra.Smooth R H]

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
  rw [baseChangeHopfIdeal_parabolicDefiningHopfIdeal]
  by_cases hk : Function.Injective (algebraMap R k)
  · -- At a geometric generic point, use a semi-invariant function.
    obtain ⟨f, hf, hsep⟩ := exists_isParabolicSemiInvariant l
    have hf' := hf.isSeparatingParabolicSemiInvariant_of_isLocalRing fun k _ _ _ _ ↦
      hsep k (isParabolicOverAlgClosed_of_isLocalHom hl k)
    let _ : Algebra K k := (IsFractionRing.lift hk).toAlgebra
    have : IsScalarTower R K k :=
      .of_algebraMap_eq fun r ↦ (IsFractionRing.lift_algebraMap hk r).symm
    have := connectedSpace_primeSpectrum_tensorProduct_of_isScalarTower (R := R) K k H
    exact hf'.isParabolicOverAlgClosed k
  · -- Otherwise the kernel of `R → k` is the maximal ideal.
    have : (RingHom.ker (algebraMap R k)).IsPrime := RingHom.ker_isPrime _
    have hker : RingHom.ker (algebraMap R k) = maximalIdeal R :=
      eq_maximalIdeal (IsPrime.to_maximal_ideal
        ((RingHom.injective_iff_ker_eq_bot _).not.mp hk))
    have : IsLocalHom (algebraMap R k) := ((local_hom_tfae _).out 1 5).mpr <| by
      rw [maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, hker]
    exact isParabolicOverAlgClosed_of_isLocalHom hl k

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

/-- **Iwasawa decomposition**, with a hypothesis on the special fibre only. Let `R` be a henselian
discrete valuation ring with finite residue field `κ` and fraction field `K`, let `G` be a smooth
affine group over `R` with connected fibres, and let `λ` be a cocharacter of `G` such that the
special fibre of `P(λ)` is a parabolic subgroup of `G_κ`. Then `G(K) = G(R) P(λ)(K)`. -/
theorem integralPoints_mul_parabolic_eq_univ_of_isParabolic_residueField
    [IsDomain R] [IsDiscreteValuationRing R] [HenselianLocalRing R] [Finite (ResidueField R)]
    (K : Type u) [Field K] [Algebra R K]
    [IsFractionRing R K] [ConnectedSpace (PrimeSpectrum (K ⊗[R] H))]
    [ConnectedSpace (PrimeSpectrum (ResidueField R ⊗[R] H))] {l : H →ₐc[R] LaurentPolynomial R}
    (hl : HopfIdeal.IsParabolic (ResidueField R) (.of _ (ResidueField R ⊗[R] H))
      (parabolicDefiningHopfIdeal (l.baseChangeCocharacter (ResidueField R)))) :
    (IntegralModel.integralPoints R K H : Set (WithConv (K ⊗[R] H →ₐ[K] K))) *
      (parabolic K (l.baseChangeCocharacter K) : Set (WithConv (K ⊗[R] H →ₐ[K] K))) =
        Set.univ :=
  integralPoints_mul_parabolic_eq_univ K
    ((isParabolicOver_parabolicDefiningHopfIdeal_iff_residueField K l).mpr hl)

end TauCeti.Cocharacter
