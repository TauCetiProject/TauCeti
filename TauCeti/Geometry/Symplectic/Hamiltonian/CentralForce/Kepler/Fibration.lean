/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.Kepler.Torus
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Regular
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Topology.Connected.Basic

/-!
# The bound Kepler problem is a Lagrangian torus fibration

A particle of mass `m > 0` in a plane `V`, with orthonormal basis `b`, moving in the attractive
Kepler potential `-κ / r`, `κ > 0`, has the energy `H(q, p) = ‖p‖² / (2m) - κ / ‖q‖` and the
angular momentum `L(q, p) = q₁p₂ - q₂p₁`. Off the collision set `q = 0` they form the completely
integrable system `F = (H, L)` (`TauCeti.isIntegrableSystem_centralForceEnergyMomentum`). This file
shows that over its regular bound values `F` is a regular Lagrangian torus fibration
(`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`): a proper submersion with
compact connected Lagrangian fibres.

The **regular bound values** (`TauCeti.keplerBoundRegularValues`) are the pairs `(E, ℓ)` with
`ℓ ≠ 0` and `-m κ² / (2 ℓ²) < E < 0`: negative energy, nonzero angular momentum, and energy above
that of the circular orbit with angular momentum `ℓ`. They form an open subset of the plane with the
two components `ℓ > 0` and `ℓ < 0`.

* **Properness.** By `TauCeti/Geometry/Symplectic/Hamiltonian/CentralForce/Kepler/Torus.lean`, if
  `E ≤ E₀ < 0` and `|ℓ| ≥ ℓ₀ > 0`, the effective potential bound
  `ℓ² / (2 m r²) - κ / r ≤ E` (`TauCeti.effectivePotential_le_centralForceHamiltonian`) gives the
  a priori bounds `ℓ₀² / (2 m κ) ≤ ‖q‖ ≤ κ / (-E₀)` and `‖p‖ ≤ 2 m κ / ℓ₀`
  (`TauCeti.norm_fst_mem_Icc_and_norm_snd_le_kepler`). Hence over every compact set `K` of values
  with negative energy and nonzero angular momentum, the states off the collision set form a
  compact set (`TauCeti.isCompact_setOf_centralForceEnergyMomentum_kepler_mem`), and the
  energy–momentum map is proper over the regular bound values
  (`TauCeti.isProperMap_restrictPreimage_centralForceEnergyMomentum_kepler`).
* **Regularity and connected fibres.** Above the circular energy, `dH` and `dL` are independent
  (`TauCeti.isRegularPoint_centralForceEnergyMomentum_kepler`), so every regular bound value is a
  regular value of `F` (`TauCeti.isRegularValue_centralForceEnergyMomentum_kepler`), and its level
  is a nonempty connected set (`TauCeti.isConnected_preimage_centralForceEnergyMomentum_kepler`,
  from `TauCeti.isConnected_setOf_centralForceHamiltonian_kepler_eq`).

These are the hypotheses of the passage from an integrable system to a Lagrangian torus fibration
(`TauCeti.SmoothTwoForm.IsIntegrableSystem.isLagrangianTorusFibration_restrictPreimage`). Hence,
over every open set `U` of regular bound values, `F` restricted to the states over `U` is a regular
Lagrangian torus fibration onto `U`
(`TauCeti.isLagrangianTorusFibration_centralForceEnergyMomentum_kepler`). It therefore carries the
fibrewise action of `T*U`, its period lattices
(`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.periodLattice`) and its torus
bundle, the setting of action–angle coordinates for the Kepler problem.

## Main declarations

* `TauCeti.keplerBoundRegularValues`: the open set of regular bound values.
* `TauCeti.isProperMap_restrictPreimage_centralForceEnergyMomentum_kepler`: the energy–momentum map
  is proper over them.
* `TauCeti.isLagrangianTorusFibration_centralForceEnergyMomentum_kepler`: over every open set of
  regular bound values, the energy–momentum map is a regular Lagrangian torus fibration.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Sections 8, 49 and 50.
* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706.
-/

public section

noncomputable section

open Function Set TopologicalSpace
open scoped InnerProductSpace Manifold ContDiff Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (b : OrthonormalBasis (Fin 2) ℝ V) {m κ : ℝ}

/-! ### The regular bound values -/

/-- The **regular bound values** of the Kepler problem with mass `m` and coupling `κ`: the pairs
`(E, ℓ)` of an energy and an angular momentum with `ℓ ≠ 0` and `-m κ² / (2 ℓ²) < E < 0`
(`TauCeti.mem_keplerBoundRegularValues`), an open subset of the plane. The inequality is stated
without division as `0 < m κ² + 2 E ℓ²`. -/
def keplerBoundRegularValues (m κ : ℝ) : Opens (Fin 2 → ℝ) where
  carrier := {c | c 1 ≠ 0 ∧ 0 < m * κ ^ 2 + 2 * c 0 * c 1 ^ 2 ∧ c 0 < 0}
  is_open' :=
    (isOpen_ne_fun (continuous_apply 1) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_const.add
        ((continuous_const.mul (continuous_apply 0)).mul ((continuous_apply 1).pow 2)))).inter
        (isOpen_lt (continuous_apply 0) continuous_const))

/-- Membership in the regular bound values of the Kepler problem: a nonzero angular momentum `ℓ`
and an energy `E` with `-m κ² / (2 ℓ²) < E < 0`. -/
@[simp]
theorem mem_keplerBoundRegularValues {c : Fin 2 → ℝ} :
    c ∈ keplerBoundRegularValues m κ ↔
      c 1 ≠ 0 ∧ -(m * κ ^ 2) / (2 * c 1 ^ 2) < c 0 ∧ c 0 < 0 := by
  -- The carrier states the circular-energy bound without division.
  change c 1 ≠ 0 ∧ 0 < m * κ ^ 2 + 2 * c 0 * c 1 ^ 2 ∧ c 0 < 0 ↔ _
  refine and_congr_right fun h₁ ↦ and_congr_left' ?_
  have h : 0 < 2 * c 1 ^ 2 := by positivity
  rw [div_lt_iff₀ h]
  constructor <;> intro <;> linarith

/-! ### Regularity and connected levels -/

/-- **Every regular bound value is a regular value.** For `m ≠ 0`, at every state off the collision
set whose energy and angular momentum form a regular bound value, the differentials of the energy
and of the angular momentum are linearly independent. -/
theorem isRegularValue_centralForceEnergyMomentum_kepler (hm : m ≠ 0) {c : Fin 2 → ℝ}
    (hc : c ∈ keplerBoundRegularValues m κ) :
    IsRegularValue 𝓘(ℝ, V × V) 𝓘(ℝ, Fin 2 → ℝ)
      (centralForceEnergyMomentum b m (fun r ↦ -κ / r) ∘
        (Subtype.val : puncturedPhaseSpace V → V × V)) c := by
  refine isRegularValue_iff.2 ?_
  rintro x rfl
  obtain ⟨hℓ, hE, -⟩ := mem_keplerBoundRegularValues.1 hc
  simp only [comp_apply, centralForceEnergyMomentum_zero, centralForceEnergyMomentum_one] at hℓ hE
  exact (isRegularPoint_centralForceEnergyMomentum_kepler b hm
    (mem_puncturedPhaseSpace.1 x.property) hℓ hE).comp
    (isRegularPoint_subtype_val x)

/-- **The levels over the regular bound values are connected.** For `m, κ > 0`, the states off the
collision set with the energy and angular momentum of a regular bound value form a nonempty
connected subset of the punctured phase space. -/
theorem isConnected_preimage_centralForceEnergyMomentum_kepler (hm : 0 < m) (hκ : 0 < κ)
    {c : Fin 2 → ℝ} (hc : c ∈ keplerBoundRegularValues m κ) :
    IsConnected ((centralForceEnergyMomentum b m (fun r ↦ -κ / r) ∘
      (Subtype.val : puncturedPhaseSpace V → V × V)) ⁻¹' {c}) := by
  obtain ⟨hℓ, hE, hE₀⟩ := mem_keplerBoundRegularValues.1 hc
  rw [← Topology.IsInducing.subtypeVal.isConnected_image]
  convert isConnected_setOf_centralForceHamiltonian_kepler_eq b hm hκ hℓ hE.le hE₀ using 1
  ext x
  simpa [funext_iff, Fin.forall_fin_two] using and_comm

/-! ### Properness -/

variable [FiniteDimensional ℝ V]

/-- **The Kepler energy–momentum map is proper over the regular bound values.** For `m, κ > 0`
and an open set `U` of regular bound values, the energy–momentum map `(H, L)` of the punctured
phase space, restricted to the states over `U`, is a proper map onto `U`. -/
theorem isProperMap_restrictPreimage_centralForceEnergyMomentum_kepler (hm : 0 < m)
    (hκ : 0 < κ) {U : Opens (Fin 2 → ℝ)} (hU : U ≤ keplerBoundRegularValues m κ) :
    IsProperMap ((U : Set (Fin 2 → ℝ)).restrictPreimage
      (centralForceEnergyMomentum b m (fun r ↦ -κ / r) ∘
        (Subtype.val : puncturedPhaseSpace V → V × V))) := by
  have hF : Continuous (centralForceEnergyMomentum b m (fun r ↦ -κ / r) ∘
      (Subtype.val : puncturedPhaseSpace V → V × V)) :=
    (isIntegrableSystem_centralForceEnergyMomentum b hm.ne' (contDiffOn_kepler_potential κ)
      ).contMDiff.continuous
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hF.restrictPreimage, fun K hK ↦ ?_⟩
  have hKb (c : Fin 2 → ℝ) (hc : c ∈ Subtype.val '' K) : c 0 < 0 ∧ c 1 ≠ 0 := by
    obtain ⟨c, -, rfl⟩ := hc
    obtain ⟨h₁, -, h₀⟩ := mem_keplerBoundRegularValues.1 (hU c.property)
    exact ⟨h₀, h₁⟩
  -- Read the preimage of `K` inside the phase space `V × V`.
  rw [Subtype.isCompact_iff, Subtype.isCompact_iff, image_val_preimage_restrictPreimage,
    preimage_comp, image_preimage_eq_inter_range, Subtype.range_coe_subtype, inter_comm]
  simp only [mem_puncturedPhaseSpace]
  exact isCompact_setOf_centralForceEnergyMomentum_kepler_mem b hm hκ
    (hK.image continuous_subtypeVal) hKb

/-! ### The Lagrangian torus fibration -/

/-- **The bound Kepler problem is a Lagrangian torus fibration.** Let `m, κ > 0` and let `U` be an
open set of regular bound values `(E, ℓ)`, `ℓ ≠ 0` and `-m κ² / (2 ℓ²) < E < 0`, for instance the
set `TauCeti.keplerBoundRegularValues m κ` of all of them. Restricted to the open set of states
off the collision set lying over `U`, the energy–momentum map `(H, L)` is a regular Lagrangian
torus fibration onto `U` for the restriction of the standard symplectic form: a proper submersion
with connected Lagrangian fibres. -/
theorem isLagrangianTorusFibration_centralForceEnergyMomentum_kepler (hm : 0 < m) (hκ : 0 < κ)
    {U : Opens (Fin 2 → ℝ)} (hU : U ≤ keplerBoundRegularValues m κ) :
    (((SymplecticForm.isNondegenerate_constSmooth (stdSymplecticForm (V := V))
      ).mpullback_subtype_val (puncturedPhaseSpace V)).mpullback_subtype_val
      (U.comap ⟨_, (isIntegrableSystem_centralForceEnergyMomentum b hm.ne'
        (contDiffOn_kepler_potential κ)).contMDiff.continuous⟩)).IsLagrangianTorusFibration
      𝓘(ℝ, Fin 2 → ℝ) fun x ↦ (⟨centralForceEnergyMomentum b m (fun r ↦ -κ / r) x.val.val,
        x.property⟩ : U) := by
  refine (isIntegrableSystem_centralForceEnergyMomentum b hm.ne' (contDiffOn_kepler_potential κ)
    ).isLagrangianTorusFibration_restrictPreimage
    ((SymplecticForm.isNondegenerate_constSmooth _).mpullback_subtype_val (puncturedPhaseSpace V)) U
    (fun c hc ↦ isRegularValue_centralForceEnergyMomentum_kepler b hm.ne' (hU hc))
    (fun c hc ↦ isConnected_preimage_centralForceEnergyMomentum_kepler b hm hκ (hU hc))
    (isProperMap_restrictPreimage_centralForceEnergyMomentum_kepler b hm hκ hU)

end TauCeti
