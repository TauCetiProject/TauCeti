/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/

module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.EtaleCoordinates
public import TauCeti.RingTheory.MvPolynomial.SamuelJet.Completion
import TauCeti.AlgebraicGeometry.AffineScheme.ClosedPoint
import TauCeti.RingTheory.LocalRing.ResidueField.Etale

/-!
# Completed stalks of smooth schemes

At a closed point of a smooth scheme over a characteristic-zero field, the
completion is a power series ring over the possibly nontrivial residue field.
-/

public section

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry.Smooth

universe u

variable {k : Type u} [Field k] [hchar : CharZero k] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) [hf : Smooth f]

include hchar hf

/-- At every closed point of a smooth scheme over a characteristic-zero field, the completed
local ring is a multivariate power series ring over its residue field. -/
theorem exists_completedStalkEquivPowerSeries
    (a : X) (ha : IsClosed ({a} : Set X)) :
    ∃ n : ℕ, Nonempty
      (AdicCompletion (maximalIdeal (X.presheaf.stalk a)) (X.presheaf.stalk a) ≃+*
        MvPowerSeries (Fin n) (IsLocalRing.ResidueField (X.presheaf.stalk a))) := by
  obtain ⟨U, n, z, haU, hft, hz⟩ := Smooth.exists_isAffineOpen_etale_aeval f a
  let : Algebra k Γ(X, U) := f.sectionsAlgebra U.val
  let : Algebra.FiniteType k Γ(X, U) := hft
  let B := X.presheaf.stalk a
  let p := (U.property.primeIdealOf ⟨a, haU⟩).asIdeal
  let : p.IsMaximal := U.property.isMaximal_primeIdealOf_of_isClosed_singleton ⟨a, haU⟩ ha
  let : Algebra Γ(X, U) B := X.presheaf.algebra_section_stalk ⟨a, haU⟩
  let : IsLocalization p.primeCompl B := U.property.isLocalization_stalk ⟨a, haU⟩
  let : Algebra k B := Algebra.compHom B (algebraMap k Γ(X, U))
  let : IsScalarTower k Γ(X, U) B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra.FormallyEtale k (Γ(X, U) ⧸ p) := Ideal.formallyEtale_quotient_of_isMaximal p
  let : Algebra.FormallyEtale k (IsLocalRing.ResidueField B) := Algebra.FormallyEtale.of_equiv
    ((IsLocalization.AtPrime.equivQuotMaximalIdeal p B).restrictScalars k)
  exact ⟨n, ⟨MvPolynomial.localizationEtaleTaylorCompletionEquiv p B z hz⟩⟩

end AlgebraicGeometry.Smooth
