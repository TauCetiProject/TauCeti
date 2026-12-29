/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Algebra.Lie.Current.Vacuum.VertexAlgebra
public import TauCeti.Algebra.Lie.Current.Center
public import TauCeti.Algebra.Vertex.Center

/-!
# The affine vertex center and nonnegative-current invariants

The center of the canonical affine vacuum vertex algebra is exactly the vectors invariant
under formal currents of nonnegative order. Following E. Frenkel, Langlands Correspondence
for Loop Groups, §3.3.1, Lemma 3.3.2. The main results are:

* Center membership is equivalent to annihilation by every nonnegative current mode.
* The center is the common kernel of the nonnegative formal-current actions.
* Vacuum values of completed-enveloping central elements are vertex-central.
* The action of the center on the vacuum module commutes with the enveloping algebra.

These results include arbitrary levels and invariant symmetric forms, without a conformal vector.
The vacuum
results assume additive torsion-freeness of the vacuum module, expressed by `HasUniqueDiv`.
-/

public section
noncomputable section

open scoped TensorProduct LaurentSeries VertexOperator
open LieAlgebra VertexOperator TauCeti.UniversalEnvelopingAlgebra
open LieAlgebra.ofTwoCocycle (centralElement)
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
variable (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (a : R)

local notation "c" => twoCocycleOfBilinear R L Φ hΦ hΦs
local notation "J" => currentField (envelopingAction (M := (VacuumModule Φ hΦ hΦs a)) Φ hΦ hΦs a)
  (Iff.mpr (isSmooth_envelopingAction_iff Φ hΦ hΦs a)
    (smoothModules_quotient_orderLeftIdeal Φ hΦ hΦs a 0))

variable [HasUniqueDiv (VacuumModule Φ hΦ hΦs a)]

/-- States whose nonnegative modes annihilate a specified vector. -/
private def modeAnnihilator (v : VacuumModule Φ hΦ hΦs a) :
    Submodule R (VacuumModule Φ hΦ hΦs a) where
  carrier := {b | ∀ n : ℤ, 0 ≤ n → (((vacuumFormalVertexAxioms Φ hΦ hΦs a).field b)[[n]]) v = 0}
  zero_mem' := by simp
  add_mem' := by intro b d hb hd n hn; simp [hb n hn, hd n hn]
  smul_mem' := by intro r b hb n hn; simp [hb n hn]

/-- Membership in the proof-specific annihilator is the vanishing of nonnegative modes. -/
private theorem mem_modeAnnihilator (v b : VacuumModule Φ hΦ hΦs a) :
    b ∈ modeAnnihilator Φ hΦ hΦs a v ↔
      ∀ n : ℤ, 0 ≤ n → (((vacuumFormalVertexAxioms Φ hΦ hΦs a).field b)[[n]]) v = 0 :=
  Iff.rfl

/-- It suffices to test the nonnegative modes of the generating currents. -/
theorem mem_center_vacuumFormalVertexAxioms_iff_forall_ncoeff_currentField_apply_eq_zero
    (v : VacuumModule Φ hΦ hΦs a) :
    v ∈ (vacuumFormalVertexAxioms Φ hΦ hΦs a).center ↔
      ∀ (x : L) (n : ℤ), 0 ≤ n → ((J x)[[n]]) v = 0 := by
  constructor
  · intro hv x n hn
    have h := ((vacuumFormalVertexAxioms Φ hΦ hΦs a).mem_center v).mp hv
      (((J x)[[-1]]) (vacuum Φ hΦ hΦs a)) n hn
    rwa [vacuumFormalVertexAxioms_field_ncoeff_currentField_vacuum] at h
  · intro hv
    have htop : modeAnnihilator Φ hΦ hΦs a v = ⊤ := by
      apply eq_top_of_vacuum_mem_of_forall_ncoeff_currentField_apply_mem
      · rw [mem_modeAnnihilator]
        intro n hn
        rw [← vacuumFormalVertexAxioms_vacuum Φ hΦ hΦs a,
          (vacuumFormalVertexAxioms Φ hΦ hΦs a).ncoeff_field_vacuum_of_ne
            (show n ≠ -1 by omega), LinearMap.zero_apply]
      · intro x m b hb
        rw [mem_modeAnnihilator]
        intro n hn
        rw [mem_modeAnnihilator] at hb
        have h := (vacuumFormalVertexAxioms Φ hΦ hΦs a).ncoeff_field_ncoeff_apply_apply_eq_sum
          (((J x)[[-1]]) (vacuum Φ hΦ hΦs a)) b v m n (K := 0)
          (fun j _ ↦ by
            rw [vacuumFormalVertexAxioms_field_ncoeff_currentField_vacuum]
            exact hv x j (Int.natCast_nonneg j))
          (fun j _ ↦ hb (n + j) (by omega))
        rw [vacuumFormalVertexAxioms_field_ncoeff_currentField_vacuum] at h
        simpa using h
    rw [(vacuumFormalVertexAxioms Φ hΦ hΦs a).mem_center]
    intro b n hn
    have hb : b ∈ modeAnnihilator Φ hΦ hΦs a v := by rw [htop]; trivial
    exact (mem_modeAnnihilator Φ hΦ hΦs a v b).mp hb n hn

/-- Invariance under formal currents of nonnegative order implies center membership. -/
theorem mem_center_vacuumFormalVertexAxioms_of_forall_envelopingι_smul_eq_zero
    (v : VacuumModule Φ hΦ hΦs a)
    (hv : ∀ u ∈ orderSubmodule R L 0,
      LieAlgebra.ofTwoCocycle.envelopingι c a u • v = 0) :
    v ∈ (vacuumFormalVertexAxioms Φ hΦ hΦs a).center := by
  rw [mem_center_vacuumFormalVertexAxioms_iff_forall_ncoeff_currentField_apply_eq_zero]
  intro x n hn
  rw [ncoeff_currentField, envelopingAction_apply]
  exact hv _ (single_tmul_mem_orderSubmodule R L hn 1 x)

/-- The vertex center is exactly the invariant vectors for the zero-central section of
`L[[t]]`. The central generator itself is excluded: its action is the prescribed level `a`. -/
theorem mem_center_vacuumFormalVertexAxioms_iff_forall_envelopingι_smul_eq_zero
    (v : VacuumModule Φ hΦ hΦs a) :
    v ∈ (vacuumFormalVertexAxioms Φ hΦ hΦs a).center ↔ ∀ u ∈ orderSubmodule R L 0,
      LieAlgebra.ofTwoCocycle.envelopingι c a u • v = 0 := by
  constructor
  · intro hv u hu
    have h := apply_eq_zero_of_forall_ncoeff_currentField_apply_eq_zero
      (envelopingAction (M := (VacuumModule Φ hΦ hΦs a)) Φ hΦ hΦs a)
      ((isSmooth_envelopingAction_iff Φ hΦ hΦs a).2
        (smoothModules_quotient_orderLeftIdeal Φ hΦ hΦs a 0)) v
      ((mem_center_vacuumFormalVertexAxioms_iff_forall_ncoeff_currentField_apply_eq_zero
        Φ hΦ hΦs a v).mp hv) hu
    simpa only [envelopingAction_apply] using h
  · exact mem_center_vacuumFormalVertexAxioms_of_forall_envelopingι_smul_eq_zero Φ hΦ hΦs a v

/-- The affine vertex center is the common kernel of the nonnegative formal-current
actions. The central generator is excluded from these actions. -/
theorem center_vacuumFormalVertexAxioms_eq_iInf_ker_envelopingAction :
    (vacuumFormalVertexAxioms Φ hΦ hΦs a).center =
      ⨅ u : orderLieSubalgebra R L 0,
        LinearMap.ker (envelopingAction (M := VacuumModule Φ hΦ hΦs a) Φ hΦ hΦs a u) := by
  ext v
  rw [mem_center_vacuumFormalVertexAxioms_iff_forall_envelopingι_smul_eq_zero]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, envelopingAction_apply]
  constructor
  · intro hv u
    exact hv u ((mem_orderLieSubalgebra R L 0 u).mp u.property)
  · intro hv u hu
    exact hv (⟨u, (mem_orderLieSubalgebra R L 0 u).mpr hu⟩ : orderLieSubalgebra R L 0)

/-- Central elements of the completed enveloping algebra give nonnegative-current invariant
vacuum values, hence vertex-central states. -/
theorem centerToModuleEnd_vacuum_mem_center
    (z : Subalgebra.center R (CompletedEnveloping Φ hΦ hΦs a)) :
    centerToModuleEnd (smoothModules_natCast_vacuumModule Φ hΦ hΦs a) z
      (vacuum Φ hΦ hΦs a) ∈ (vacuumFormalVertexAxioms Φ hΦ hΦs a).center := by
  apply mem_center_vacuumFormalVertexAxioms_of_forall_envelopingι_smul_eq_zero
  intro u hu
  rw [← map_smul, envelopingι_smul_vacuum hu, map_zero]

variable {Φ hΦ hΦs a}

/-- The action of a central state `z` sends the vacuum to `z`. -/
theorem centerToEnd_vacuum (z : (vacuumFormalVertexAxioms Φ hΦ hΦs a).center) :
    (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerToEnd z (vacuum Φ hΦ hΦs a) = z := by
  rw [← vacuumFormalVertexAxioms_vacuum, FormalVertexAxioms.centerToEnd_apply_vacuum]

/-- **The action of the center is linear over the enveloping algebra**: for a central state `z`, the
operator `v ↦ z₍₋₁₎ v` commutes with the action of `U = U(ĝ) / (ι K - a)`. -/
theorem centerToEnd_smul (z : (vacuumFormalVertexAxioms Φ hΦ hΦs a).center)
    (u : CentralQuotient R (centralElement c) a) (v : VacuumModule Φ hΦ hΦs a) :
    (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerToEnd z (u • v) =
      u • (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerToEnd z v := by
  -- the operator agrees with the `U`-linear map sending the vacuum to `z`
  let F := vacuumLift (z : VacuumModule Φ hΦ hΦs a)
    ((mem_center_vacuumFormalVertexAxioms_iff_forall_envelopingι_smul_eq_zero Φ hΦ hΦs a z).1
      z.property)
  suffices h : LinearMap.eqLocus ((vacuumFormalVertexAxioms Φ hΦ hΦs a).centerToEnd z)
      (F.restrictScalars R) = ⊤ by
    rw [LinearMap.eqLocus_eq_top.1 h, LinearMap.restrictScalars_apply,
      LinearMap.restrictScalars_apply, map_smul]
  refine eq_top_of_vacuum_mem_of_forall_ncoeff_currentField_apply_mem ?_ fun x n w hw ↦ ?_
  · rw [LinearMap.mem_eqLocus, centerToEnd_vacuum, LinearMap.restrictScalars_apply,
      vacuumLift_vacuum]
  · have h := LinearMap.congr_fun
      ((vacuumFormalVertexAxioms Φ hΦ hΦs a).commute_ncoeff_field_centerToEnd
        (((J x)[[-1]]) (vacuum Φ hΦ hΦs a)) n z).eq w
    rw [vacuumFormalVertexAxioms_field_ncoeff_currentField_vacuum, mul_apply_eq_comp,
      mul_apply_eq_comp] at h
    rw [LinearMap.mem_eqLocus, LinearMap.restrictScalars_apply] at hw ⊢
    rw [← h, hw, ncoeff_currentField, envelopingAction_apply, envelopingAction_apply, map_smul]

end TauCeti.CurrentAlgebra
