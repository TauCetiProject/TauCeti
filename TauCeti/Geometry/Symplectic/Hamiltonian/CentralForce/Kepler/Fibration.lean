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
integrable system `F = (H, L)` (`TauCeti.isIntegrableSystem_centralForceEnergyMomentumMap`). This
file shows that over its regular bound values `F` is a regular Lagrangian torus fibration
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
  compact set (`TauCeti.isCompact_setOf_centralForceEnergyMomentumMap_kepler_mem`), and the
  energy–momentum map is proper over every set of such values, in particular over the regular
  bound values (`TauCeti.isProperMap_restrictPreimage_centralForceEnergyMomentumMap_kepler`).
* **Regularity and connected fibres.** Above the circular energy, `dH` and `dL` are independent
  (`TauCeti.isRegularPoint_centralForceEnergyMomentumMap_kepler`), so every value with nonzero
  angular momentum above the circular energy, in particular every regular bound value, is a
  regular value of `F` (`TauCeti.isRegularValue_centralForceEnergyMomentumMap_kepler`). The level
  of a value with nonzero angular momentum and negative energy at least the circular energy, in
  particular of a regular bound value, is a nonempty connected set
  (`TauCeti.isConnected_preimage_centralForceEnergyMomentumMap_kepler`, from
  `TauCeti.isConnected_setOf_centralForceHamiltonian_kepler_eq`).

These are the hypotheses of the passage from an integrable system to a Lagrangian torus fibration
(`TauCeti.SmoothTwoForm.IsIntegrableSystem.isLagrangianTorusFibration_restrictPreimage`). Hence,
over every open set `U` of regular bound values, `F` restricted to the states over `U` is a regular
Lagrangian torus fibration onto `U`
(`TauCeti.isLagrangianTorusFibration_centralForceEnergyMomentumMap_kepler`). It therefore carries
the fibrewise action of `T*U`, its period lattices
(`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration.periodLattice`) and its torus
bundle, the setting of action–angle coordinates for the Kepler problem.

## Main declarations

* `TauCeti.keplerBoundRegularValues`: the open set of regular bound values.
* `TauCeti.isProperMap_restrictPreimage_centralForceEnergyMomentumMap_kepler`: the energy–momentum
  map is proper over every set of values with negative energy and nonzero angular momentum.
* `TauCeti.isLagrangianTorusFibration_centralForceEnergyMomentumMap_kepler`: over every open set of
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
  -- Membership is membership in the carrier, which states the circular-energy bound without
  -- division.
  refine Opens.mem_mk.trans ?_
  rw [mem_ofPred_eq]
  refine and_congr_right fun h₁ ↦ and_congr_left' ?_
  have h : 0 < 2 * c 1 ^ 2 := by positivity
  rw [div_lt_iff₀ h]
  constructor <;> intro <;> linarith

/-! ### Regularity and connected levels -/

/-- **Values above the circular energy are regular values.** For `m ≠ 0` and a value `c = (E, ℓ)`
with `ℓ ≠ 0` and `E > -m κ² / (2 ℓ²)`, at every state off the collision set with energy `E` and
angular momentum `ℓ` the differentials of the energy and of the angular momentum are
linearly independent. In particular every regular bound value is a regular value. -/
theorem isRegularValue_centralForceEnergyMomentumMap_kepler (hm : m ≠ 0) {c : Fin 2 → ℝ}
    (hℓ : c 1 ≠ 0) (hE : -(m * κ ^ 2) / (2 * c 1 ^ 2) < c 0) :
    IsRegularValue 𝓘(ℝ, V × V) 𝓘(ℝ, Fin 2 → ℝ)
      (centralForceEnergyMomentumMap b m (fun r ↦ -κ / r) ∘
        (Subtype.val : puncturedPhaseSpace V → V × V)) c := by
  refine isRegularValue_iff.2 ?_
  rintro x rfl
  simp only [comp_apply, centralForceEnergyMomentumMap_zero, centralForceEnergyMomentumMap_one]
    at hℓ hE
  exact (isRegularPoint_centralForceEnergyMomentumMap_kepler b hm
    (mem_puncturedPhaseSpace.1 x.property) hℓ hE).comp
    (isRegularPoint_subtype_val x)

/-- **The bound levels are connected.** For `m, κ > 0` and a value `c = (E, ℓ)` with `ℓ ≠ 0` and
`-m κ² / (2 ℓ²) ≤ E < 0`, in particular a regular bound value or a circular-orbit value, the states
off the collision set with energy `E` and angular momentum `ℓ` form a nonempty connected subset of
the punctured phase space. -/
theorem isConnected_preimage_centralForceEnergyMomentumMap_kepler (hm : 0 < m) (hκ : 0 < κ)
    {c : Fin 2 → ℝ} (hℓ : c 1 ≠ 0) (hmin : -(m * κ ^ 2) / (2 * c 1 ^ 2) ≤ c 0) (hE : c 0 < 0) :
    IsConnected ((centralForceEnergyMomentumMap b m (fun r ↦ -κ / r) ∘
      (Subtype.val : puncturedPhaseSpace V → V × V)) ⁻¹' {c}) := by
  rw [← Topology.IsEmbedding.subtypeVal.isInducing.isConnected_image, preimage_comp,
    image_preimage_eq_range_inter, Subtype.range_coe_subtype]
  simpa only [inter_def, mem_ofPred_eq, mem_puncturedPhaseSpace, mem_preimage, mem_singleton_iff,
    centralForceEnergyMomentumMap_def, comp_apply, energyMomentumCoord_eq_iff,
    energyMomentumMap_fst, energyMomentumMap_snd, LinearMap.toSpanSingleton_apply_one] using
    isConnected_setOf_centralForceHamiltonian_kepler_eq b hm hκ hℓ hmin hE

/-! ### Properness -/

variable [FiniteDimensional ℝ V]

/-- **The Kepler energy–momentum map is proper over the bound values.** For `m, κ > 0` and a set
`U` of values `(E, ℓ)` with `E < 0` and `ℓ ≠ 0`, for instance an open set of regular bound values,
the energy–momentum map `(H, L)` of the punctured phase space, restricted to the states over `U`, is
a proper map to `U`. -/
theorem isProperMap_restrictPreimage_centralForceEnergyMomentumMap_kepler (hm : 0 < m)
    (hκ : 0 < κ) {U : Set (Fin 2 → ℝ)} (hU : ∀ c ∈ U, c 0 < 0 ∧ c 1 ≠ 0) :
    IsProperMap (U.restrictPreimage
      (centralForceEnergyMomentumMap b m (fun r ↦ -κ / r) ∘
        (Subtype.val : puncturedPhaseSpace V → V × V))) := by
  have hF : Continuous (centralForceEnergyMomentumMap b m (fun r ↦ -κ / r) ∘
      (Subtype.val : puncturedPhaseSpace V → V × V)) :=
    (isIntegrableSystem_centralForceEnergyMomentumMap b hm.ne' (contDiffOn_kepler_potential κ)
      ).contMDiff.continuous
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hF.restrictPreimage, fun K hK ↦ ?_⟩
  -- Read the preimage of `K` inside the phase space `V × V`.
  rw [Subtype.isCompact_iff, image_val_preimage_restrictPreimage, Subtype.isCompact_iff,
    preimage_comp, image_preimage_eq_range_inter, Subtype.range_coe_subtype]
  simpa only [inter_def, mem_ofPred_eq, mem_puncturedPhaseSpace, mem_preimage] using
    isCompact_setOf_centralForceEnergyMomentumMap_kepler_mem b hm hκ
      (hK.image continuous_subtypeVal) fun _ ⟨c, _, hc⟩ ↦ hc ▸ hU c c.property

/-! ### The Lagrangian torus fibration -/

/-- **The bound Kepler problem is a Lagrangian torus fibration.** Let `m, κ > 0` and let `U` be an
open set of regular bound values `(E, ℓ)`, `ℓ ≠ 0` and `-m κ² / (2 ℓ²) < E < 0`, for instance the
set `TauCeti.keplerBoundRegularValues m κ` of all of them. Restricted to the open set of states
off the collision set lying over `U`, the energy–momentum map `(H, L)` is a regular Lagrangian
torus fibration onto `U` for the restriction of the standard symplectic form: a proper submersion
with connected Lagrangian fibres. -/
theorem isLagrangianTorusFibration_centralForceEnergyMomentumMap_kepler (hm : 0 < m) (hκ : 0 < κ)
    {U : Opens (Fin 2 → ℝ)} (hU : U ≤ keplerBoundRegularValues m κ) :
    (((SymplecticForm.isNondegenerate_constSmooth (stdSymplecticForm (V := V))
      ).mpullback_subtype_val (puncturedPhaseSpace V)).mpullback_subtype_val
      (U.comap ⟨_, (isIntegrableSystem_centralForceEnergyMomentumMap b hm.ne'
        (contDiffOn_kepler_potential κ)).contMDiff.continuous⟩)).IsLagrangianTorusFibration
      𝓘(ℝ, Fin 2 → ℝ) fun x ↦ (⟨centralForceEnergyMomentumMap b m (fun r ↦ -κ / r) x.val.val,
        x.property⟩ : U) := by
  refine (isIntegrableSystem_centralForceEnergyMomentumMap b hm.ne' (contDiffOn_kepler_potential κ)
    ).isLagrangianTorusFibration_restrictPreimage
    ((SymplecticForm.isNondegenerate_constSmooth _).mpullback_subtype_val (puncturedPhaseSpace V)) U
    (fun c hc ↦ have h := mem_keplerBoundRegularValues.1 (hU hc)
      isRegularValue_centralForceEnergyMomentumMap_kepler b hm.ne' h.1 h.2.1)
    (fun c hc ↦ have h := mem_keplerBoundRegularValues.1 (hU hc)
      isConnected_preimage_centralForceEnergyMomentumMap_kepler b hm hκ h.1 h.2.1.le h.2.2)
    (isProperMap_restrictPreimage_centralForceEnergyMomentumMap_kepler b hm hκ fun c hc ↦
      have h := mem_keplerBoundRegularValues.1 (hU hc)
      ⟨h.2.2, h.1⟩)

end TauCeti
