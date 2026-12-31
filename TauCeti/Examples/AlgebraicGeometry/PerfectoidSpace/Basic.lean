/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PerfectoidSpace.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.NormedField
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Emptiness
public import TauCeti.NumberTheory.Padics.Complex.Basic
public import TauCeti.RingTheory.Huber.ModuleTopology.Pair
public import TauCeti.RingTheory.Huber.NoetherianType.Tate
public import TauCeti.RingTheory.Perfectoid.Padic

/-!
# Checks for affinoid perfectoid spaces and perfectoid spaces

* `Spa(ℂ_p, 𝒪_{ℂ_p})` is affinoid perfectoid, hence a perfectoid space.
* `Spa(ℚ_p, ℤ_p)` is an affinoid adic space but not affinoid perfectoid, since its ring of global
  sections `ℚ_p` is not perfectoid. Its only open neighbourhood of its unique point is the whole
  space, so it is not a perfectoid space either. A definition asking only for surjective Frobenius
  modulo `p` would accept it.
* The spectrum of the zero ring is empty and affinoid perfectoid: the definition does not require
  a nonzero ring or a perfectoid base field. An empty pre-adic space is a perfectoid space exactly
  when it is sheafy.
-/

public section

open CategoryTheory TopologicalSpace TauCeti.Huber TauCeti.Perfectoid TauCeti.PerfectoidSpace
  TauCeti.PreAdicSpace TauCeti.ValuationSpectrum

namespace TauCeti.Examples.PerfectoidSpace

variable (p : ℕ) [Fact p.Prime]

/-! ### `ℂ_p` -/

example : isAffinoidPerfectoid p (AdicSpace.ofNormedField ℂ_[p]).obj :=
  (isAffinoidPerfectoid_ofPair_iff p _ _).mpr inferInstance

example : isPerfectoidSpace p (AdicSpace.ofNormedField ℂ_[p]).obj :=
  isAffinoidPerfectoid_le_isPerfectoidSpace p _
    ((isAffinoidPerfectoid_ofPair_iff p _ _).mpr inferInstance)

/-! ### `ℚ_p` -/

-- `Spa(ℚ_p, ℤ_p)` is an affinoid adic space ...
example : isAdic (AdicSpace.ofNormedField ℚ_[p]).obj ∧
    isAffinoid (AdicSpace.ofNormedField ℚ_[p]).obj :=
  ⟨(AdicSpace.ofNormedField ℚ_[p]).property, AdicSpace.isAffinoid_ofPair _ _⟩

-- ... but it is not affinoid perfectoid.
example : ¬ isAffinoidPerfectoid p (AdicSpace.ofNormedField ℚ_[p]).obj :=
  fun h ↦ not_isPerfectoidTateRing_padic p ((isAffinoidPerfectoid_ofPair_iff p _ _).mp h)

-- Its unique point has only the whole space as an open neighbourhood, so it is not a perfectoid
-- space.
example : ¬ isPerfectoidSpace p (AdicSpace.ofNormedField ℚ_[p]).obj := by
  intro h
  obtain ⟨U, hU, hx⟩ := h.exists_mem_propOpens default
  obtain rfl : U = ⊤ := eq_top_iff.mpr fun y _ ↦ Subsingleton.elim y default ▸ hx
  exact not_isPerfectoidTateRing_padic p
    ((isAffinoidPerfectoid_ofPair_iff p _ _).mp ((top_mem_propOpens_iff _ _).mp hU))

/-! ### The zero ring -/

-- The spectrum of the zero ring is empty and affinoid perfectoid.
example : ∃ X : AdicSpace.{0}, IsEmpty X.obj ∧ isAffinoidPerfectoid p X.obj ∧
    isPerfectoidSpace p X.obj := by
  have _ : IsTateRing PUnit := IsTateRing.of_isModuleTopology (A := ℚ_[p]) (B := PUnit)
  have _ : IsStronglyNoetherian PUnit := IsNoetherianType.isStronglyNoetherian
  have _ : IsPerfectoidTateRing p PUnit := isPerfectoidTateRing_of_subsingleton p PUnit
  have hE := isSheafyForEveryPresentation_of_isStronglyNoetherian
    (Pair.discrete PUnit).isRingOfIntegralElements
  have hX : isAffinoidPerfectoid p (AdicSpace.ofPair (Pair.discrete PUnit) hE).obj :=
    (isAffinoidPerfectoid_ofPair_iff p _ _).mpr inferInstance
  refine ⟨_, ?_, hX, isAffinoidPerfectoid_le_isPerfectoidSpace p _ hX⟩
  exact (AdicSpace.ofPairHomeomorph _ hE).toEquiv.isEmpty_congr.mpr (Set.isEmpty_coe_sort.mpr
    ((spa_eq_empty_iff_subsingleton _ (Pair.discrete PUnit).isRingOfIntegralElements).mpr
      inferInstance))

-- An empty pre-adic space is a perfectoid space exactly when it is sheafy.
example (X : PreAdicSpace.{0}) [IsEmpty X] : isPerfectoidSpace p X ↔ isSheafy X :=
  isPerfectoidSpace_iff_isSheafy_of_isEmpty p X

end TauCeti.Examples.PerfectoidSpace
