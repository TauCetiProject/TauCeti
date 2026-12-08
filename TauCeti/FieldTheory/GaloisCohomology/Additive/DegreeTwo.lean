/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.KrullTopology
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RingTheory.Trace.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.DegreeTwoDescent
import TauCeti.RepresentationTheory.Homological.ContCohomology.TraceHomotopy

/-!
# Additive Galois cohomology in degree two

For a Galois extension `L/K`, the second continuous cohomology of the discrete additive group
of `L` vanishes. Each continuous two-cocycle descends to the Galois group of a finite Galois
subextension. At that level, a trace-one element gives a primitive for the cocycle via
`TauCeti.ContCohomology.exists_d1_eq_of_isCocycle₂_of_sum_smul_eq_one`.

## References

* J.-P. Serre, *Galois Cohomology*, Chapter II, §1.1, for additive Galois cohomology.
-/

public section

namespace TauCeti

open ContCohomology groupCohomology

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]

/-- A two-cocycle on an open normal quotient of `Gal(L/K)` with values in the fixed field is a
coboundary. -/
private theorem exists_d1_eq_of_isCocycle₂_fixedField (U : OpenNormalSubgroup Gal(L/K))
    {c : (Gal(L/K) ⧸ U.toSubgroup) × (Gal(L/K) ⧸ U.toSubgroup) →
      FixedPoints.addSubgroup U.toSubgroup (ForcedDiscrete L)}
    (hc : IsCocycle₂ c) :
    ∃ b : Gal(L/K) ⧸ U.toSubgroup → ForcedDiscrete L,
      ∀ g h : Gal(L/K), g • b h - b (g * h : Gal(L/K)) + b g = (c (g, h) : ForcedDiscrete L) := by
  classical
  let H : ClosedSubgroup Gal(L/K) := ⟨U.toSubgroup, U.toOpenSubgroup.isClosed⟩
  let F := IntermediateField.fixedField U.toSubgroup
  have hfix : F.fixingSubgroup = U.toSubgroup := InfiniteGalois.fixingSubgroup_fixedField H
  have ⟨hfin, hgal⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois F).1 (by
    rw [hfix]
    exact ⟨U.isOpen, inferInstance⟩)
  let e : Gal(L/K) ⧸ U.toSubgroup ≃* Gal(F/K) := InfiniteGalois.normalAutEquivQuotient H
  have he (σ : Gal(L/K)) (x : F) : ((e σ x : F) : L) = σ x := by
    rw [InfiniteGalois.normalAutEquivQuotient_apply]
    exact AlgEquiv.restrictNormal_commutes σ F x
  let ψ := ForcedDiscrete.addEquivSymmHom (G := Gal(L/K)) L
  let f (m : FixedPoints.addSubgroup U.toSubgroup (ForcedDiscrete L)) : F :=
    ⟨ψ m, IntermediateField.mem_fixedField_iff _ _ |>.2 fun σ hσ ↦ by
      have hm := m.property ⟨σ, hσ⟩
      simpa only [Subgroup.smul_def, map_smul, AlgEquiv.smul_def] using congrArg ψ hm⟩
  let z : Gal(F/K) × Gal(F/K) → F := fun gh ↦ f (c (e.symm gh.1, e.symm gh.2))
  have hz : IsCocycle₂ z := by
    intro g h τ
    obtain ⟨g, rfl⟩ := e.surjective g
    obtain ⟨h, rfl⟩ := e.surjective h
    obtain ⟨τ, rfl⟩ := e.surjective τ
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective g
    apply Subtype.ext
    simpa [z, f, ← map_mul, AlgEquiv.smul_def, he, map_smul] using
      congrArg (fun x : FixedPoints.addSubgroup U.toSubgroup (ForcedDiscrete L) ↦ ψ x)
        (hc (QuotientGroup.mk σ) h τ)
  obtain ⟨a, ha⟩ := Algebra.trace_surjective K F 1
  have htrace : ∑ τ : Gal(F/K), τ • a = 1 := by
    simpa only [trace_eq_sum_automorphisms, AlgEquiv.smul_def, map_one] using
      congrArg (algebraMap K F) ha
  let : SMulDistribClass Gal(F/K) F F := ⟨fun σ x y ↦ smul_mul' σ x y⟩
  obtain ⟨b, hb⟩ := exists_d1_eq_of_isCocycle₂_of_sum_smul_eq_one htrace hz
  refine ⟨fun q ↦ ForcedDiscrete.addEquiv L (b (e q) : L), fun g h ↦ ?_⟩
  apply (ForcedDiscrete.addEquiv L).symm.injective
  have hb' := congrArg (fun x : F ↦ (x : L)) (congrFun hb (e g, e h))
  simpa [d1_apply, z, f, ψ, ForcedDiscrete.addEquivSymmHom_apply, ← map_mul,
    ForcedDiscrete.smul_addEquiv, AlgEquiv.smul_def, he] using hb'

/-- The second continuous cohomology of a Galois group with coefficients in the additive group
of its extension field, with the discrete topology, is trivial. -/
theorem subsingleton_H2_forcedDiscrete : Subsingleton (H2 Gal(L/K) (ForcedDiscrete L)) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  induction x using QuotientAddGroup.induction_on with
  | _ z =>
    obtain ⟨U, c, hc⟩ := exists_openNormalSubgroup_descendZ2 z
    obtain ⟨b, hb⟩ := exists_d1_eq_of_isCocycle₂_fixedField U (mem_Z2_iff.1 c.property).2
    have : DiscreteTopology (Gal(L/K) ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
    exact H2pi_eq_zero_iff.2 <| mem_B2_iff'.2
      ⟨fun g ↦ b (QuotientGroup.mk g),
        continuous_of_discreteTopology.comp QuotientGroup.continuous_mk,
        fun g h ↦ (hb g h).trans (hc g h)⟩

end TauCeti
