/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Fiberwise
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.ClosedImmersion.Basic
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Finite
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.ClosedImmersion
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# The closed immersion criterion over a local ring

Let `O` be a Noetherian local ring with residue field `κ`, for example a discrete valuation ring.
Let `G` be an affine group scheme of finite type over `O` with a split maximal torus `T`, whose
special fibre is smooth and connected and has a system of root groups for `T`. Suppose that `κ` does
not have characteristic two, or that no coroot is divisible by two in the cocharacter lattice. Let
`φ : G → G'` be a homomorphism of affine group schemes over `O`.

* If `φ` becomes a closed immersion over some nonzero `O`-algebra, then `φ` is a closed immersion
  exactly when it is finite.
* If `O` is a domain of dimension at most one and the generic fibre of `φ` is a closed immersion,
  then the kernel of `φ` is trivial, whether or not `φ` is finite.

This is the part of the criterion of Prasad and Yu that concerns the fibres. Finiteness of `φ` is
not proved here. It follows from their theorem, which says that `φ` is a closed immersion if `O` is
a discrete valuation ring, `G` is reductive, `G'` is of finite type, the generic fibre of `φ` is a
closed immersion, and either the residue characteristic is not two or the geometric generic fibre of
`G` has no normal subgroup isomorphic to `SO_{2n+1}` with `n ≥ 1`.

The argument has three steps.

* The restriction of `φ` to `T` is a closed immersion, because it is one after some base change
  (`TauCeti.SplitMaximalTorus.surjective_comp_coordinateMap_of_surjective_baseChangeMap`).
* By the criterion over a field the special fibre of `φ` is a closed immersion.
* So the kernel of `φ` has trivial special fibre. If `φ` is finite, then the kernel is finite and
  trivial by Nakayama's lemma. If `O` is a domain of dimension at most one and the generic fibre of
  the kernel is trivial as well, then all fibres are, and a closed subgroup of finite type with
  trivial fibres is trivial.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.surjective_baseChangeMap_of_surjective_baseChangeMap`: a
  homomorphism that is a closed immersion on one fibre is a closed immersion on every other fibre
  that satisfies the assumptions of the criterion over a field. The base is a Noetherian ring with
  connected spectrum.
* `TauCeti.SplitMaximalTorus.RootGroups.surjective_iff_finite_of_surjective_baseChangeMap`: over a
  Noetherian local ring, `φ` is a closed immersion exactly when it is finite.
* `TauCeti.SplitMaximalTorus.RootGroups.kernelHopfIdeal_eq_augmentation_of_isFractionRing`: over a
  Noetherian local domain of dimension at most one, the kernel of `φ` is trivial.

## References

* G. Prasad, J.-K. Yu, *On quasi-reductive group schemes*, J. Algebraic Geom. 15 (2006), 507--549;
  in the numbering of the preprint arXiv:math/0405381, Theorem 1.2 and Corollary 1.3.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {H H' : CommHopfAlgCat.{u} R}
  [Algebra.FiniteType R H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {T : SplitMaximalTorus R H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}

/-- **Closed immersions pass from one fibre to another.** Let `R` be a Noetherian ring with
connected spectrum and `φ : G → G'` a homomorphism of affine group schemes over `R` that becomes a
closed immersion over some nonzero `R`-algebra `K`. Let `k` be a field over `R` such that `G_k` is
smooth and connected with a system of root groups for `T_k`. If `2 ≠ 0` in `k` or no coroot is
divisible by two, then `φ_k` is a closed immersion. -/
theorem surjective_baseChangeMap_of_surjective_baseChangeMap [PreconnectedSpace (PrimeSpectrum R)]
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

variable [IsLocalRing R]
  [Algebra.Smooth (IsLocalRing.ResidueField R)
    (CommHopfAlgCat.baseChange (K := IsLocalRing.ResidueField R) H)]
  [ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.baseChange (K := IsLocalRing.ResidueField R) H))]
  (D : (T.baseChange (IsLocalRing.ResidueField R)).RootGroups P)
  (hP : (2 : IsLocalRing.ResidueField R) ≠ 0 ∨ ∀ i, ¬ ∃ y, (2 : ℤ) • y = P.coroot i)

include D hP

/-- **Over a Noetherian local ring, a homomorphism that is a closed immersion after some base change
is a closed immersion exactly when it is finite.** The special fibre of `G` is smooth and connected
with a system of root groups `D`, and either the residue characteristic is not two or no coroot is
divisible by two. The base change is to an arbitrary nonzero algebra `K`, for example the fraction
field if the base is a domain. The target is an arbitrary affine group scheme. -/
theorem surjective_iff_finite_of_surjective_baseChangeMap (K : Type*) [CommRing K] [Nontrivial K]
    [Algebra R K] {f : H' ⟶ H} (hf : Function.Surjective (baseChangeMap (K := K) f).hom) :
    Function.Surjective f.hom ↔ f.hom.toAlgHom.Finite := by
  refine ⟨fun h ↦ RingHom.Finite.of_surjective _ h, fun h ↦
    (f.surjective_iff_kernelHopfIdeal_eq_augmentation_of_finite h).mpr ?_⟩
  have := moduleFinite_quotient_kernelHopfIdeal h
  refine HopfIdeal.eq_augmentation_of_finite _ ?_
  rw [baseChangeHopfIdeal_kernelHopfIdeal]
  exact kernelHopfIdeal_eq_augmentation_of_surjective _
    (D.surjective_baseChangeMap_of_surjective_baseChangeMap K hP hf)

/-- **A homomorphism over a Noetherian local domain of dimension at most one that is a closed
immersion generically has trivial kernel.** The base may for example be a discrete valuation ring.
The special fibre of `G` is smooth and connected with a system of root groups `D`, and either the
residue characteristic is not two or no coroot is divisible by two. The target is an arbitrary
affine group scheme. -/
theorem kernelHopfIdeal_eq_augmentation_of_isFractionRing [Ring.DimensionLEOne R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] {f : H' ⟶ H}
    (hf : Function.Surjective (baseChangeMap (K := K) f).hom) :
    kernelHopfIdeal f = HopfIdeal.augmentation R H := by
  refine HopfIdeal.eq_augmentation_of_dimensionLEOne K _ ?_ ?_
  · rw [baseChangeHopfIdeal_kernelHopfIdeal]
    exact kernelHopfIdeal_eq_augmentation_of_surjective _ hf
  · rw [baseChangeHopfIdeal_kernelHopfIdeal]
    exact kernelHopfIdeal_eq_augmentation_of_surjective _
      (D.surjective_baseChangeMap_of_surjective_baseChangeMap K hP hf)

end TauCeti.SplitMaximalTorus.RootGroups
