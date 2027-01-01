/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.OpenClosed
public import TauCeti.Examples.AlgebraicGeometry.Sites.Etale.ExtensionByZero
import TauCeti.RingTheory.Spectrum.Prime.Polynomial

/-!
# The open-closed sequence for the origin of the affine line

Let `k` be a field, `i : Spec k ⟶ 𝔸¹` the inclusion of the origin and `j : 𝔾_m ⟶ 𝔸¹` the inclusion
of the complement. For a ring `Λ` and the constant sheaf `Λ` on `𝔸¹`, the sequence
`0 ⟶ j_! Λ ⟶ Λ ⟶ i_* Λ ⟶ 0` is exact
(`TauCeti.Examples.ExtensionByZeroAffineLine.shortExact_constantSheaf`). The sheaf `i_* Λ` is
supported on the origin (`isSupportedOn_skyscraper`), and the constant sheaf `Λ` is not if `Λ ≠ 0`
(`not_isSupportedOn_constantSheaf`).
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry Scheme Polynomial

namespace TauCeti.Examples.ExtensionByZeroAffineLine

variable (k : Type u) [Field k] (Λ : Type u) [Ring Λ]

/-- The inclusion `Spec k ⟶ 𝔸¹` of the origin, given by evaluation of polynomials at `0`. -/
noncomputable abbrev i : Spec (.of k) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (evalRingHom 0))

instance : IsClosedImmersion (i k) :=
  .spec_of_surjective _ fun a ↦ ⟨C a, eval_C⟩

/-- The image of `Spec k` in `𝔸¹` is the complement of `𝔾_m`. -/
lemma isCompl_range_i_range_j : IsCompl (Set.range (i k)) (Set.range (j k)) := by
  have hi : Set.range (i k) = (PrimeSpectrum.basicOpen (X : k[X]) : Set (PrimeSpectrum k[X]))ᶜ :=
    (range_comap_evalRingHom_zero k).trans (by ext; simp)
  rw [hi, range_j]
  exact isCompl_compl.symm

/-- The sequence `0 ⟶ j_! j^* Λ ⟶ Λ ⟶ i_* i^* Λ ⟶ 0` for the constant sheaf `Λ` on `𝔸¹`. -/
theorem shortExact_constantSheaf :
    ((j k).openClosedShortComplex (i k) (isCompl_range_i_range_j k).disjoint
      ((constantSheaf (smallEtaleTopology _) (ModuleCat.{u} Λ)).obj (.of Λ Λ))).ShortExact :=
  (j k).shortExact_openClosedShortComplex _ (isCompl_range_i_range_j k) _

/-- The skyscraper sheaf `i_* Λ` is supported on the origin. -/
theorem isSupportedOn_skyscraper :
    (((i k).smallEtalePushforward (ModuleCat.{u} Λ)).obj
      ((constantSheaf (smallEtaleTopology _) (ModuleCat.{u} Λ)).obj (.of Λ Λ))).IsSupportedOn
        (i k) :=
  Sheaf.isSupportedOn_smallEtalePushforward_obj _ _

/-- For `Λ ≠ 0`, the constant sheaf `Λ` on `𝔸¹` is not supported on the origin. -/
theorem not_isSupportedOn_constantSheaf [Nontrivial Λ] :
    ¬ ((constantSheaf (smallEtaleTopology (Spec (.of k[X]))) (ModuleCat.{u} Λ)).obj
      (.of Λ Λ)).IsSupportedOn (i k) :=
  have : Nontrivial (Localization.Away (X : k[X])) :=
    (IsLocalization.injective (M := .powers (X : k[X])) _
      (powers_le_nonZeroDivisors_of_noZeroDivisors X_ne_zero)).nontrivial
  (j k).not_isSupportedOn_constantSheaf (i k) (isCompl_range_i_range_j k).disjoint
    fun h ↦ not_subsingleton Λ (ModuleCat.subsingleton_of_isZero h)

end TauCeti.Examples.ExtensionByZeroAffineLine
