/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Limits.Affine.Localization
import TauCeti.AlgebraicGeometry.Limits.Descent

/-!
# Spreading out schemes over a localization

Let `K` be a localization of a commutative ring `R` at a submonoid `M`. Each result gives
a Cartesian square over `Spec R` exhibiting a `K`-scheme as the base change of a scheme of
finite presentation over `R[1/f]` for some `f ∈ M`.

* `AlgebraicGeometry.Scheme.Hom.exists_isPullback_over_localizationAway_of_finitePresentation`
  applies to any `K`-scheme of finite presentation.
* `AlgebraicGeometry.Scheme.Hom.exists_isPullback_over_localizationAway_of_finiteType`
  needs only finite type when `K` is Noetherian, including for a Noetherian total quotient ring.
* `AlgebraicGeometry.Scheme.Hom.exists_isPullback_over_localizationAway_of_isFractionRing`
  takes `M = nonZeroDivisors R` for a domain `R`. Every scheme of finite type over its fraction
  field is the generic fibre of a family over a nonempty principal open of `Spec R`.
  The domain need not be Noetherian.

## References

* The Stacks Project, Lemma 32.2.1 ([Tag 01YW](https://stacks.math.columbia.edu/tag/01YW)),
  for the affine limit used in `Submonoid.localizationAwaySpecConeIsLimit`.
* The Stacks Project, Lemma 32.10.1 ([Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM)),
  for finite presentation descent
  (`CategoryTheory.Limits.IsLimit.exists_isPullback_of_finitePresentation`).
-/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- A scheme of finite presentation over a localization `K` of `R` at `M` has a model of
finite presentation over some `R[1/f]` with `f ∈ M`. The map `k` lies over `Spec R`, and the
Cartesian square identifies the given scheme with the base change of `q` along `k`. -/
theorem Scheme.Hom.exists_isPullback_over_localizationAway_of_finitePresentation
    {K : Type u} [CommRing K]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    [LocallyOfFinitePresentation p] [QuasiCompact p] [QuasiSeparated p]
    {R : Type u} [CommRing R] [Algebra R K] (M : Submonoid R) [IsLocalization M K] :
    ∃ (f : M) (Y : Scheme.{u}) (q : Y ⟶ Spec (.of (Localization.Away (f : R))))
      (k : Spec (.of K) ⟶ Spec (.of (Localization.Away (f : R)))) (a : X ⟶ Y),
      k ≫ Spec.algebraMap R (Localization.Away (f : R)) = Spec.algebraMap R K ∧
      LocallyOfFinitePresentation q ∧ QuasiCompact q ∧ QuasiSeparated q ∧
      IsPullback a p q k := by
  have desc :=
    (M.localizationAwaySpecConeIsLimit K).exists_isPullback_of_finitePresentation
      (Opposite.op ∅) (X := X)
  dsimp only [M.localizationAwaySpecCone_pt K, M.localizationAwaySpecDiagram_obj] at desc
  obtain ⟨s, _, Y, q, hfp, hqc, hqs, a, h⟩ := desc p
  refine ⟨⟨∏ x ∈ s.unop, (x : R), M.prod_mem fun x _ ↦ x.property⟩, Y, ?_⟩
  -- Identify the stage as an R-algebra so that both legs and the map to Spec R move together.
  let model (A : CommAlgCat.{u} R) :=
    ∃ (q : Y ⟶ Spec (.of A)) (k : Spec (.of K) ⟶ Spec (.of A)) (a : X ⟶ Y),
      k ≫ Spec.algebraMap R A = Spec.algebraMap R K ∧
      LocallyOfFinitePresentation q ∧ QuasiCompact q ∧ QuasiSeparated q ∧ IsPullback a p q k
  have hs : model (M.localizationAwayDiagram.obj s.unop) :=
    ⟨q, (M.localizationAwaySpecCone K).π.app s, a,
      M.localizationAwaySpecCone_π_app_localizationAwaySpecToSpec K s, hfp, hqc, hqs, h⟩
  rw [M.localizationAwayDiagram_obj] at hs
  -- CommAlgCat.of bundles the localization with its given ring and R-algebra structures.
  simpa only [model, CommAlgCat.coe_of, Subtype.coe_mk] using hs

/-- A scheme of finite type over a Noetherian localization `K` of `R` at `M` has a model of
finite presentation over some `R[1/f]` with `f ∈ M`. -/
theorem Scheme.Hom.exists_isPullback_over_localizationAway_of_finiteType
    {K : Type u} [CommRing K] [IsNoetherianRing K]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p] [QuasiCompact p]
    {R : Type u} [CommRing R] [Algebra R K] (M : Submonoid R) [IsLocalization M K] :
    ∃ (f : M) (Y : Scheme.{u}) (q : Y ⟶ Spec (.of (Localization.Away (f : R))))
      (k : Spec (.of K) ⟶ Spec (.of (Localization.Away (f : R)))) (a : X ⟶ Y),
      k ≫ Spec.algebraMap R (Localization.Away (f : R)) = Spec.algebraMap R K ∧
      LocallyOfFinitePresentation q ∧ QuasiCompact q ∧ QuasiSeparated q ∧
      IsPullback a p q k := by
  -- Local Noetherianity of X gives quasi-separatedness of p.
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  exact p.exists_isPullback_over_localizationAway_of_finitePresentation M

/-- A scheme of finite type over the fraction field `K` of a domain `R` has a model of finite
presentation over some `R[1/f]` with `f ≠ 0`. The Cartesian square identifies the generic fibre
of this model with the original `K`-scheme. -/
theorem Scheme.Hom.exists_isPullback_over_localizationAway_of_isFractionRing
    {K : Type u} [CommRing K]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p] [QuasiCompact p]
    (R : Type u) [CommRing R] [IsDomain R] [Algebra R K] [IsFractionRing R K] :
    ∃ (f : R) (_ : f ≠ 0) (Y : Scheme.{u}) (q : Y ⟶ Spec (.of (Localization.Away f)))
      (k : Spec (.of K) ⟶ Spec (.of (Localization.Away f))) (a : X ⟶ Y),
      k ≫ Spec.algebraMap R (Localization.Away f) = Spec.algebraMap R K ∧
      LocallyOfFinitePresentation q ∧ QuasiCompact q ∧ QuasiSeparated q ∧
      IsPullback a p q k := by
  let : Field K := IsFractionRing.toField R
  obtain ⟨f, h⟩ := p.exists_isPullback_over_localizationAway_of_finiteType (nonZeroDivisors R)
  exact ⟨f, nonZeroDivisors.coe_ne_zero f, h⟩

end AlgebraicGeometry
