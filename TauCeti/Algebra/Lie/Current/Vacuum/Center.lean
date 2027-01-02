/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Algebra.Lie.Current.Vacuum.VertexAlgebra
public import TauCeti.Algebra.Lie.Current.Center
public import TauCeti.Algebra.Vertex.Center
import TauCeti.Algebra.Group.Semiconj

/-!
# The affine vertex center and nonnegative-current invariants

The center of the canonical affine vacuum vertex algebra is exactly the vectors invariant
under formal currents of nonnegative order. Following E. Frenkel, Langlands Correspondence
for Loop Groups, §3.3.1, Lemma 3.3.2. The main results are:

* Center membership is equivalent to annihilation by every nonnegative current mode.
* The center is the common kernel of the nonnegative formal-current actions.
* Vector fields `h d/dt` regular at the origin preserve the center
  (`TauCeti.CurrentAlgebra.vacuumVectorField_apply_mem_center`).
* The modes of a central state commute with the action of the enveloping algebra, so the action
  of the center on the vacuum module is by endomorphisms of that module.
* The enveloping algebra acts by endomorphisms of the vacuum module over the center
  (`TauCeti.CurrentAlgebra.centerEndAction`). Those that kill the vacuum form a left ideal, stable
  under right multiplication by the currents of nonnegative order, whose preimage is the left ideal
  induced from the character of `L[[t]] ⊕ R K`. The action of a central state `z` differs from an
  endomorphism `φ` by an element of this left ideal exactly when `φ|0⟩ = z`.
* Vacuum values of completed-enveloping central elements are vertex-central.
* Over a field, the state `y₋₁|0⟩` is central exactly when `⁅x, y⁆ = 0` and `a Φ(x, y) = 0` for
  every `x` (`TauCeti.CurrentAlgebra.ncoeff_currentField_vacuum_mem_center_iff`).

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
    rw [(vacuumFormalVertexAxioms Φ hΦ hΦs a).mem_center]
    intro b
    induction b using vacuumModule_induction with
    | vacuum =>
      intro n hn
      rw [← vacuumFormalVertexAxioms_vacuum Φ hΦ hΦs a,
        (vacuumFormalVertexAxioms Φ hΦ hΦs a).ncoeff_field_vacuum_of_ne
          (show n ≠ -1 by omega), LinearMap.zero_apply]
    | ncoeff_apply x m b hb =>
      intro n hn
      have h := (vacuumFormalVertexAxioms Φ hΦ hΦs a).ncoeff_field_ncoeff_apply_apply_eq_sum
        (((J x)[[-1]]) (vacuum Φ hΦ hΦs a)) b v m n (K := 0)
        (fun j _ ↦ by
          rw [vacuumFormalVertexAxioms_field_ncoeff_currentField_vacuum]
          exact hv x j (Int.natCast_nonneg j))
        (fun j _ ↦ hb (n + j) (by omega))
      rw [vacuumFormalVertexAxioms_field_ncoeff_currentField_vacuum] at h
      simpa using h
    | add b d hb hd => intro n hn; simp [hb n hn, hd n hn]
    | smul r b hb => intro n hn; simp [hb n hn]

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

variable {Φ hΦ hΦs a} in
/-- **Vector fields preserve the center.** For a vector field `h d/dt` regular at the origin, that
is `h ∈ R[[t]]`, the action of `h d/dt` on the vacuum module preserves the center of the affine
vertex algebra. -/
theorem vacuumVectorField_apply_mem_center {h : R⸨X⸩} (hh : 0 ≤ h.orderTop)
    {v : VacuumModule Φ hΦ hΦs a} (hv : v ∈ (vacuumFormalVertexAxioms Φ hΦ hΦs a).center) :
    vacuumVectorField Φ hΦ hΦs a h hh v ∈ (vacuumFormalVertexAxioms Φ hΦ hΦs a).center := by
  rw [mem_center_vacuumFormalVertexAxioms_iff_forall_envelopingι_smul_eq_zero] at hv ⊢
  intro u hu
  have h := vacuumVectorField_smul hh (LieAlgebra.ofTwoCocycle.envelopingι c a u) v
  rwa [vectorFieldEnvelopingDerivation_envelopingι, hv u hu, map_zero,
    hv _ (vectorFieldDerivation_mem_orderSubmodule_zero hh hu), zero_add, eq_comm] at h

variable {Φ hΦ hΦs a} in
/-- The degree operator `L₀ = -t d/dt` preserves the center of the affine vertex algebra. -/
theorem vacuumDegreeOperator_apply_mem_center {v : VacuumModule Φ hΦ hΦs a}
    (hv : v ∈ (vacuumFormalVertexAxioms Φ hΦ hΦs a).center) :
    vacuumDegreeOperator Φ hΦ hΦs a v ∈ (vacuumFormalVertexAxioms Φ hΦ hΦs a).center := by
  rw [vacuumDegreeOperator_def (by
    rw [HahnSeries.orderTop_neg]; exact HahnSeries.zero_le_orderTop_single zero_le_one 1)]
  exact vacuumVectorField_apply_mem_center _ hv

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

/-- **Central states act by endomorphisms of the vacuum module.** Every mode `v₍ₙ₎` of a central
state `v` commutes with the action of `U(ĝ) / (ι K - a)`: it is the endomorphism of the vacuum
module sending the vacuum to `v₍ₙ₎|0⟩`. -/
theorem ncoeff_vacuumFormalVertexAxioms_field_apply_smul_of_mem_center
    {v : VacuumModule Φ hΦ hΦs a} (hv : v ∈ (vacuumFormalVertexAxioms Φ hΦ hΦs a).center) (n : ℤ)
    (u : CentralQuotient R (centralElement c) a) (m : VacuumModule Φ hΦ hΦs a) :
    (((vacuumFormalVertexAxioms Φ hΦ hΦs a).field v)[[n]]) (u • m) =
      u • (((vacuumFormalVertexAxioms Φ hΦ hΦs a).field v)[[n]]) m := by
  -- the modes of `v` commute with the modes of the currents
  have hcomm (x : L) (k : ℤ) :
      Commute ((J x)[[k]]) (((vacuumFormalVertexAxioms Φ hΦ hΦs a).field v)[[n]]) := by
    have h := (vacuumFormalVertexAxioms Φ hΦ hΦs a).lie_ncoeff_field_eq_zero_of_mem_center hv
      (((J x)[[-1]]) (vacuum Φ hΦ hΦs a)) k n
    rwa [vacuumFormalVertexAxioms_field_ncoeff_currentField_vacuum, ← commute_iff_lie_eq] at h
  -- so `v₍ₙ₎|0⟩` is invariant, and `v₍ₙ₎` is the `U`-linear map sending the vacuum to it
  have hinv := (mem_center_vacuumFormalVertexAxioms_iff_forall_envelopingι_smul_eq_zero Φ hΦ hΦs a
    ((((vacuumFormalVertexAxioms Φ hΦ hΦs a).field v)[[n]]) (vacuum Φ hΦ hΦs a))).mp
    ((mem_center_vacuumFormalVertexAxioms_iff_forall_ncoeff_currentField_apply_eq_zero
      Φ hΦ hΦs a _).mpr fun x k hk ↦ by
        rw [(hcomm x k).apply_apply, ncoeff_currentField_vacuum_eq_zero x hk, map_zero])
  have htop : LinearMap.eqLocus ((vacuumLift _ hinv).restrictScalars R)
      (((vacuumFormalVertexAxioms Φ hΦ hΦs a).field v)[[n]]) = ⊤ := by
    apply eq_top_of_vacuum_mem_of_forall_ncoeff_currentField_apply_mem
    · rw [LinearMap.mem_eqLocus, LinearMap.restrictScalars_apply, vacuumLift_vacuum]
    · intro x k b hb
      rw [LinearMap.mem_eqLocus, LinearMap.restrictScalars_apply] at hb ⊢
      rw [← (hcomm x k).apply_apply, ← hb, ncoeff_currentField, envelopingAction_apply,
        envelopingAction_apply, map_smul]
  rw [← LinearMap.eqLocus_eq_top.1 htop, LinearMap.restrictScalars_apply,
    LinearMap.restrictScalars_apply, map_smul]

/-- The action of the center of the affine vertex algebra on the vacuum module commutes with the
action of `U(ĝ) / (ι K - a)`. -/
instance : SMulCommClass (CentralQuotient R (centralElement c) a)
    (vacuumFormalVertexAxioms Φ hΦ hΦs a).center (VacuumModule Φ hΦ hΦs a) where
  smul_comm u z m := by
    rw [FormalVertexAxioms.center_smul_def, FormalVertexAxioms.center_smul_def,
      ncoeff_vacuumFormalVertexAxioms_field_apply_smul_of_mem_center Φ hΦ hΦs a z.property]

/-- The action of `U(ĝ)` on the vacuum module, by endomorphisms commuting with the action of the
center of the affine vertex algebra. -/
def centerEndAction : UniversalEnvelopingAlgebra R (LieAlgebra.ofTwoCocycle c) →ₐ[R]
    Module.End (vacuumFormalVertexAxioms Φ hΦ hΦs a).center (VacuumModule Φ hΦ hΦs a) :=
  (Algebra.lsmul R (vacuumFormalVertexAxioms Φ hΦ hΦs a).center (VacuumModule Φ hΦ hΦs a)).comp
    (CentralQuotient.mk (centralElement c) a)

/-- An element `u` of `U(ĝ)` acts on the vacuum module by its class in `U(ĝ) / (ι K - a)`. -/
@[simp]
theorem centerEndAction_apply (u : UniversalEnvelopingAlgebra R (LieAlgebra.ofTwoCocycle c))
    (v : VacuumModule Φ hΦ hΦs a) :
    centerEndAction Φ hΦ hΦs a u v = CentralQuotient.mk (centralElement c) a u • v := by
  rw [centerEndAction, AlgHom.comp_apply, Algebra.lsmul_coe]

/-- The elements of `U(ĝ)` that kill the vacuum form the left ideal induced from the character of
`L[[t]] ⊕ R K`. -/
theorem centerEndAction_mem_torsionOf_vacuum_iff
    {u : UniversalEnvelopingAlgebra R (LieAlgebra.ofTwoCocycle c)} :
    centerEndAction Φ hΦ hΦs a u ∈ Ideal.torsionOf
        (Module.End (vacuumFormalVertexAxioms Φ hΦ hΦs a).center (VacuumModule Φ hΦ hΦs a))
        (VacuumModule Φ hΦ hΦs a) (vacuum Φ hΦ hΦs a) ↔
      u ∈ Submodule.span (UniversalEnvelopingAlgebra R (LieAlgebra.ofTwoCocycle c))
        (Set.range fun x : orderExtensionLieSubalgebra Φ hΦ hΦs 0 ↦
          UniversalEnvelopingAlgebra.ι R (x : LieAlgebra.ofTwoCocycle c) -
            algebraMap R (UniversalEnvelopingAlgebra R (LieAlgebra.ofTwoCocycle c))
              (orderCharacter Φ hΦ hΦs a 0 x)) := by
  rw [Ideal.mem_torsionOf_iff, Module.End.smul_def, centerEndAction_apply, smul_vacuum_eq_zero_iff,
    ← mk_mem_orderLeftIdeal_iff, Nat.cast_zero]

/-- The currents of nonnegative order kill the vacuum, so right multiplication by them sends every
endomorphism to one that kills the vacuum. -/
theorem mul_centerEndAction_mem_torsionOf_vacuum {u : currentAlgebra R L}
    (hu : u ∈ orderSubmodule R L 0)
    (φ : Module.End (vacuumFormalVertexAxioms Φ hΦ hΦs a).center (VacuumModule Φ hΦ hΦs a)) :
    φ * centerEndAction Φ hΦ hΦs a (UniversalEnvelopingAlgebra.ι R (ofProd c (u, 0))) ∈
      Ideal.torsionOf
        (Module.End (vacuumFormalVertexAxioms Φ hΦ hΦs a).center (VacuumModule Φ hΦ hΦs a))
        (VacuumModule Φ hΦ hΦs a) (vacuum Φ hΦ hΦs a) := by
  have h0 := envelopingι_smul_vacuum (Φ := Φ) (hΦ := hΦ) (hΦs := hΦs) (a := a) hu
  rw [LieAlgebra.ofTwoCocycle.envelopingι_apply, CentralQuotient.ι_apply] at h0
  rw [Ideal.mem_torsionOf_iff, Module.End.smul_def, mul_apply_eq_comp, centerEndAction_apply, h0,
    map_zero]

/-- On the vacuum a central state of the affine vertex algebra acts by creating itself. -/
@[simp]
theorem center_vacuumFormalVertexAxioms_smul_vacuum
    (z : (vacuumFormalVertexAxioms Φ hΦ hΦs a).center) :
    z • vacuum Φ hΦ hΦs a = (z : VacuumModule Φ hΦ hΦs a) := by
  rw [← vacuumFormalVertexAxioms_vacuum Φ hΦ hΦs a, FormalVertexAxioms.center_smul_vacuum]

/-- The action of a central state `z` and an endomorphism `φ` of the vacuum module over the center
differ by an endomorphism that kills the vacuum exactly when `φ|0⟩ = z`. -/
theorem centerEndHom_vacuumFormalVertexAxioms_sub_mem_torsionOf_vacuum_iff
    {z : (vacuumFormalVertexAxioms Φ hΦ hΦs a).center}
    {φ : Module.End (vacuumFormalVertexAxioms Φ hΦ hΦs a).center (VacuumModule Φ hΦ hΦs a)} :
    ((vacuumFormalVertexAxioms Φ hΦ hΦs a).centerEndHom z :
        Module.End (vacuumFormalVertexAxioms Φ hΦ hΦs a).center (VacuumModule Φ hΦ hΦs a)) - φ ∈
      Ideal.torsionOf
        (Module.End (vacuumFormalVertexAxioms Φ hΦ hΦs a).center (VacuumModule Φ hΦ hΦs a))
        (VacuumModule Φ hΦ hΦs a) (vacuum Φ hΦ hΦs a) ↔
      φ (vacuum Φ hΦ hΦs a) = z := by
  rw [← vacuumFormalVertexAxioms_vacuum Φ hΦ hΦs a,
    FormalVertexAxioms.centerEndHom_sub_mem_torsionOf_vacuum_iff]

/-- The action of a central state of the affine vertex algebra kills the vacuum exactly when the
state is zero. -/
theorem centerEndHom_vacuumFormalVertexAxioms_mem_torsionOf_vacuum_iff
    {z : (vacuumFormalVertexAxioms Φ hΦ hΦs a).center} :
    ((vacuumFormalVertexAxioms Φ hΦ hΦs a).centerEndHom z :
        Module.End (vacuumFormalVertexAxioms Φ hΦ hΦs a).center (VacuumModule Φ hΦ hΦs a)) ∈
      Ideal.torsionOf
        (Module.End (vacuumFormalVertexAxioms Φ hΦ hΦs a).center (VacuumModule Φ hΦ hΦs a))
        (VacuumModule Φ hΦ hΦs a) (vacuum Φ hΦ hΦs a) ↔
      z = 0 := by
  rw [← vacuumFormalVertexAxioms_vacuum Φ hΦ hΦs a,
    FormalVertexAxioms.centerEndHom_mem_torsionOf_vacuum_iff]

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
@[simp]
theorem centerToEnd_vacuum (z : (vacuumFormalVertexAxioms Φ hΦ hΦs a).center) :
    (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerToEnd z (vacuum Φ hΦ hΦs a) = z := by
  rw [← vacuumFormalVertexAxioms_vacuum, FormalVertexAxioms.centerToEnd_apply_vacuum]

/-- **The action of the center is linear over the enveloping algebra**: for a central state `z`, the
operator `v ↦ z₍₋₁₎ v` commutes with the action of `U = U(ĝ) / (ι K - a)`. -/
@[simp]
theorem centerToEnd_smul (z : (vacuumFormalVertexAxioms Φ hΦ hΦs a).center)
    (u : CentralQuotient R (centralElement c) a) (v : VacuumModule Φ hΦ hΦs a) :
    (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerToEnd z (u • v) =
      u • (vacuumFormalVertexAxioms Φ hΦ hΦs a).centerToEnd z v := by
  rw [FormalVertexAxioms.centerToEnd_apply,
    ncoeff_vacuumFormalVertexAxioms_field_apply_smul_of_mem_center Φ hΦ hΦs a z.property]

/-! ### Central states of weight one -/

/-- **The central generating states.** Over a field, the state `y₋₁|0⟩` of `y` in `L` is central in
the affine vertex algebra exactly when `⁅x, y⁆ = 0` and `a Φ(x, y) = 0` for every `x`. These give
the products `x₀ y₋₁|0⟩` and `x₁ y₋₁|0⟩`, up to sign. -/
theorem ncoeff_currentField_vacuum_mem_center_iff {K L : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}
    [HasUniqueDiv (VacuumModule Φ hΦ hΦs a)] {y : L} :
    ((currentField (envelopingAction (M := VacuumModule Φ hΦ hΦs a) Φ hΦ hΦs a)
      ((isSmooth_envelopingAction_iff Φ hΦ hΦs a).2
        (smoothModules_quotient_orderLeftIdeal Φ hΦ hΦs a 0)) y)[[-1]]) (vacuum Φ hΦ hΦs a) ∈
      (vacuumFormalVertexAxioms Φ hΦ hΦs a).center ↔ ∀ x : L, ⁅x, y⁆ = 0 ∧ a * Φ x y = 0 := by
  rw [mem_center_vacuumFormalVertexAxioms_iff_forall_ncoeff_currentField_apply_eq_zero]
  refine forall_congr' fun x ↦ ⟨fun h ↦ ?_, fun ⟨hxy, hΦxy⟩ n hn ↦ ?_⟩
  · have h₀ := h 0 le_rfl
    have h₁ := h 1 zero_le_one
    rw [ncoeff_zero_currentField_ncoeff_currentField_vacuum, ncoeff_currentField,
      envelopingAction_apply] at h₀
    rw [ncoeff_one_currentField_ncoeff_currentField_vacuum] at h₁
    have hvac : vacuum Φ hΦ hΦs a ≠ 0 := fun h ↦ orderLeftIdeal_ne_top Φ hΦ hΦs a le_rfl <|
      (Ideal.eq_top_iff_one _).2 (smul_vacuum_eq_zero_iff.1 (by rw [h, smul_zero]))
    exact ⟨envelopingι_single_smul_vacuum_injective (neg_one_lt_zero (R := ℤ))
      (h₀.trans (by simp)), neg_eq_zero.1 ((smul_eq_zero.1 h₁).resolve_right hvac)⟩
  · obtain rfl | rfl | hn : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
    · simp [ncoeff_zero_currentField_ncoeff_currentField_vacuum, hxy, -ncoeff_currentField]
    · rw [ncoeff_one_currentField_ncoeff_currentField_vacuum, hΦxy, neg_zero, zero_smul]
    · exact ncoeff_currentField_ncoeff_currentField_vacuum_eq_zero_of_two_le _ _ _ _ _ _ hn

end TauCeti.CurrentAlgebra
