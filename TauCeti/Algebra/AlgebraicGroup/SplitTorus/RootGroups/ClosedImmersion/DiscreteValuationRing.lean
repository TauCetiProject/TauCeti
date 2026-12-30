/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Fiberwise
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.ClosedImmersion.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Finite
import TauCeti.Algebra.Coalgebra.MonoidAlgebra.Surjective

/-!
# The closed immersion criterion over a discrete valuation ring

Let `O` be a discrete valuation ring with fraction field `K` and residue field `κ`, and let `G` be
an affine group scheme of finite type over `O` with a split maximal torus `T`, whose special fibre
is smooth and connected and has a system of root groups for `T`. Let `φ : G → G'` be a homomorphism
of affine group schemes over `O` whose generic fibre is a closed immersion. If `κ` does not have
characteristic two, or if no coroot is divisible by two in the cocharacter lattice, then the kernel
of `φ` is trivial. So `φ` is a closed immersion as soon as it is finite.

This is the part of the criterion of Prasad and Yu that concerns the fibres. Their theorem
also says that `φ` is finite, which is not proved here.

The argument has three steps.

* The restriction of `φ` to `T` is a closed immersion. The image of a homomorphism of coalgebras
  into the group algebra of the character lattice has, over a Noetherian domain, coefficient ideals
  that are `0` or the whole ring, so surjectivity over `K` gives surjectivity over `O`.
* By the criterion over a field the special fibre of `φ` is a closed immersion.
* A closed subgroup of finite type over `O` with trivial generic and special fibres is trivial.

## Main results

* `TauCeti.SplitMaximalTorus.surjective_comp_coordinateMap_of_surjective_baseChangeMap`: the first
  step, over a Noetherian domain.
* `TauCeti.SplitMaximalTorus.RootGroups.surjective_baseChangeMap_of_surjective_baseChangeMap`: a
  homomorphism that is a closed immersion on one fibre is a closed immersion on every other fibre
  that satisfies the assumptions of the criterion over a field.
* `TauCeti.SplitMaximalTorus.RootGroups.kernelHopfIdeal_eq_augmentation_of_isFractionRing`: the
  kernel of `φ` is trivial.
* `TauCeti.SplitMaximalTorus.RootGroups.surjective_iff_finite_of_isFractionRing`: `φ` is a closed
  immersion exactly when it is finite.

## References

* G. Prasad, J.-K. Yu, *On quasi-reductive group schemes*, J. Algebraic Geom. 15 (2006), 507--549,
  Theorem 1.2 and Corollary 1.3.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat

universe u v w

namespace TauCeti.SplitMaximalTorus

variable {R : Type u} [CommRing R] [IsDomain R] {H H' : CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] {r : ℕ}

/-- **On a torus, a closed immersion spreads out from one fibre.** Let `R` be a Noetherian domain
and `φ : G → G'` a homomorphism of affine group schemes over `R`. If `φ` becomes a closed immersion
over some nonzero `R`-algebra `K`, for example over the fraction field, then its restriction to a
split maximal torus is a closed immersion over `R`. -/
theorem surjective_comp_coordinateMap_of_surjective_baseChangeMap [IsNoetherianRing R]
    (T : SplitMaximalTorus R H r) (K : Type*) [CommRing K] [Nontrivial K] [Algebra R K]
    {f : H' ⟶ H} (hf : Function.Surjective (baseChangeMap (K := K) f).hom) :
    Function.Surjective (f ≫ T.coordinateMap).hom := by
  refine CoalgHom.surjective_of_surjective_baseChange_monoidAlgebra (K := K)
    (f ≫ T.coordinateMap).hom.toCoalgHom ?_
  have h := (baseChangeMap_surjective (K := K) T.coordinateMap T.surjective).comp hf
  rw [← BialgHom.coe_comp, ← _root_.CommHopfAlgCat.hom_comp, ← baseChangeMap_comp] at h
  -- The base change of a homomorphism of Hopf algebras is by definition that of its linear map.
  exact h

namespace RootGroups

variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}

/-- **Closed immersions pass from one fibre to another.** Let `R` be a Noetherian domain and
`φ : G → G'` a homomorphism of affine group schemes over `R` that becomes a closed immersion over
some nonzero `R`-algebra `K`. Let `k` be a field over `R` such that `G_k` is smooth and connected
with a system of root groups for `T_k`. If `2 ≠ 0` in `k` or no coroot is divisible by two, then
`φ_k` is a closed immersion. -/
theorem surjective_baseChangeMap_of_surjective_baseChangeMap [IsNoetherianRing R]
    (K : Type*) [CommRing K] [Nontrivial K] [Algebra R K] {k : Type u} [Field k] [Algebra R k]
    [Algebra.Smooth k (CommHopfAlgCat.baseChange (K := k) H)]
    [ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.baseChange (K := k) H))]
    (D : (T.baseChange k).RootGroups P)
    (hP : (2 : k) ≠ 0 ∨ ∀ i, ¬ ∃ y, (2 : ℤ) • y = P.coroot i) {f : H' ⟶ H}
    (hf : Function.Surjective (baseChangeMap (K := K) f).hom) :
    Function.Surjective (baseChangeMap (K := k) f).hom := by
  refine D.surjective_of_surjective_comp_coordinateMap ?_ hP
  rw [baseChange_coordinateMap, ← Category.assoc, ← baseChangeMap_comp,
    _root_.CommHopfAlgCat.hom_comp, BialgHom.coe_comp]
  exact (ConcreteCategory.bijective_of_isIso _).2.comp
    (baseChangeMap_surjective _ (T.surjective_comp_coordinateMap_of_surjective_baseChangeMap K hf))

variable [IsDiscreteValuationRing R]
  [Algebra.Smooth (IsLocalRing.ResidueField R)
    (CommHopfAlgCat.baseChange (K := IsLocalRing.ResidueField R) H)]
  [ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.baseChange (K := IsLocalRing.ResidueField R) H))]
  (D : (T.baseChange (IsLocalRing.ResidueField R)).RootGroups P)
  (hP : (2 : IsLocalRing.ResidueField R) ≠ 0 ∨ ∀ i, ¬ ∃ y, (2 : ℤ) • y = P.coroot i)
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] {f : H' ⟶ H}
  (hf : Function.Surjective (baseChangeMap (K := K) f).hom)

include D hP hf

/-- **A homomorphism over a discrete valuation ring that is a closed immersion generically has
trivial kernel.** The special fibre of `G` is smooth and connected with a system of root groups `D`,
and either the residue characteristic is not two or no coroot is divisible by two. The target is an
arbitrary affine group scheme. -/
theorem kernelHopfIdeal_eq_augmentation_of_isFractionRing :
    kernelHopfIdeal f = HopfIdeal.augmentation R H := by
  refine HopfIdeal.eq_augmentation_of_isDiscreteValuationRing K _ ?_ ?_
  · rw [baseChangeHopfIdeal_kernelHopfIdeal]
    exact kernelHopfIdeal_eq_augmentation_of_surjective _ hf
  · rw [baseChangeHopfIdeal_kernelHopfIdeal]
    exact kernelHopfIdeal_eq_augmentation_of_surjective _
      (D.surjective_baseChangeMap_of_surjective_baseChangeMap K hP hf)

/-- Under the assumptions of `kernelHopfIdeal_eq_augmentation_of_isFractionRing`, the homomorphism
`φ` is a closed immersion exactly when it is finite. -/
theorem surjective_iff_finite_of_isFractionRing :
    Function.Surjective f.hom ↔ f.hom.toAlgHom.Finite :=
  ⟨fun h ↦ RingHom.Finite.of_surjective _ h, fun h ↦
    (f.surjective_iff_kernelHopfIdeal_eq_augmentation_of_finite h).mpr
      (D.kernelHopfIdeal_eq_augmentation_of_isFractionRing hP K hf)⟩

end RootGroups

end TauCeti.SplitMaximalTorus
