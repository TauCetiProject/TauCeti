/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Canonical
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange.Comparison
import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange.Ordered
import TauCeti.AlgebraicGeometry.Cohomology.Cech.FiniteProjective
import TauCeti.Algebra.Homology.ModuleCat.FlatQuotient

/-!
# Cohomology and base change when the higher cohomology is flat

Let `X` be a quasi-compact scheme with affine diagonal over a ring `R`, for instance a separated
one, and `M` a quasi-coherent module on `X`, flat over `R`. If `H^j(X, M)` is a flat `R`-module for
every `j > q`, then the comparison `R' ⊗_R H^q(X, M) ⟶ H^q(X_{R'}, M_{R'})` is bijective for every
`R`-algebra `R'` (`TauCeti.AlgebraicGeometry.bijective_cohomologyBaseChange_of_flat_cohomology`).
Nothing is assumed about `H^q(X, M)` itself, no cohomology module has to be finite, and `R` need not
be Noetherian or reduced. In particular, if `H^j(X, M) = 0` for every `j ≥ q`, then
`H^q(X_{R'}, M_{R'}) = 0`
(`TauCeti.AlgebraicGeometry.subsingleton_cohomology_pullback_of_forall_subsingleton_cohomology`).

The ordered Čech complex of a finite affine cover is a bounded complex of flat modules, so this
follows from the corresponding statement for complexes,
`CochainComplex.homologyBaseChange_bijective_of_flat_homology_of_isStrictlyLE`.

## References

* [Stacks Project, Tag 0A1D](https://stacks.math.columbia.edu/tag/0A1D), for arbitrary base change
  of `Rf_* M` in the derived category, for `f` quasi-compact and quasi-separated and `M` flat over
  the base. The theorem here is the consequence for single cohomology modules when the later ones
  are flat.
-/

public section

open CategoryTheory Limits AlgebraicGeometry ComplexShape
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] [CompactSpace X]
  [IsAffineHom (pullback.diagonal (terminal.from X))]
  {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
  {g : Y ⟶ X}

/-- **Cohomology commutes with base change when the higher cohomology is flat.** Let `M` be a
quasi-coherent module, flat over `R`, on a quasi-compact scheme `X` over `R` with affine diagonal.
If `H^j(X, M)` is flat over `R` for all `j > q`, then `R' ⊗_R H^q(X, M) ⟶ H^q(X_{R'}, M_{R'})` is
bijective for every `R`-algebra `R'`. -/
theorem bijective_cohomologyBaseChange_of_flat_cohomology
    (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    (M : X.Modules) [M.IsQuasicoherent] (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
    (q : ℕ) (hH : ∀ j, q < j → Module.Flat R (Cohomology M j)) :
    Function.Bijective (cohomologyBaseChange H.toCommSq M q) := by
  obtain ⟨ι, _, _, U, hU, hcover⟩ := X.exists_finite_linearOrder_cover_isAffineOpen_inf
  let K := orderedCechComplex R U M
  have : K.IsStrictlyLE (Nat.card ι - 1) := isStrictlyLE_orderedCechComplex U M
  refine (bijective_cohomologyBaseChange_iff_bijective_homologyBaseChange H U M hU hcover q).2
    ((homologyBaseChange_bijective_iff_cech_of_quasiIsoAt M U K (𝟙 K) q).1
      (K.homologyBaseChange_bijective_of_flat_homology_of_isStrictlyLE (Nat.card ι - 1)
        (CochainComplex.prev ℤ _) (CochainComplex.next ℤ _)
        (fun j _ ↦ flat_orderedCechComplex_X_of_flat_stalk U M hU (fun _ x ↦ hM x) j)
        (fun j hj ↦ ?_) R'))
  obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
  obtain ⟨e⟩ := nonempty_linearEquiv_homology_orderedCechComplex (R := R) U M hU hcover j
  have := hH j (by exact_mod_cast hj)
  exact Module.Flat.of_linearEquiv e

/-- **Vanishing of the higher cohomology is stable under base change.** Let `M` be a quasi-coherent
module, flat over `R`, on a quasi-compact scheme `X` over `R` with affine diagonal. If
`H^j(X, M) = 0` for all `j ≥ q`, then `H^q(X_{R'}, M_{R'}) = 0` for every `R`-algebra `R'`. -/
theorem subsingleton_cohomology_pullback_of_forall_subsingleton_cohomology
    (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    (M : X.Modules) [M.IsQuasicoherent] (hM : ∀ x : X, Module.Flat R (M.presheaf.stalk x))
    (q : ℕ) (hH : ∀ j, q ≤ j → Subsingleton (Cohomology M j)) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback g).obj M) q) := by
  have := hH q le_rfl
  exact (bijective_cohomologyBaseChange_of_flat_cohomology H M hM q fun j hj ↦
    have := hH j hj.le
    inferInstance).surjective.subsingleton

end TauCeti.AlgebraicGeometry
