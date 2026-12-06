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

The **regular bound values** (`TauCeti.keplerRegularValues`) are the pairs `(E, ℓ)` with `ℓ ≠ 0`
and `-m κ² / (2 ℓ²) < E < 0`: negative energy, nonzero angular momentum, and energy above that of
the circular orbit with angular momentum `ℓ`. They form an open subset of the plane with the two
components `ℓ > 0` and `ℓ < 0`.

* **Properness.** If `E ≤ E₀ < 0` and `|ℓ| ≥ ℓ₀ > 0`, the effective potential bound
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

* `TauCeti.keplerRegularValues`: the open set of regular bound values.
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
(`TauCeti.mem_keplerRegularValues`), an open subset of the plane. The inequality is stated without
division as `0 < m κ² + 2 E ℓ²`. -/
def keplerRegularValues (m κ : ℝ) : Opens (Fin 2 → ℝ) where
  carrier := {c | c 1 ≠ 0 ∧ 0 < m * κ ^ 2 + 2 * c 0 * c 1 ^ 2 ∧ c 0 < 0}
  is_open' :=
    (isOpen_ne_fun (continuous_apply 1) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_const.add
        ((continuous_const.mul (continuous_apply 0)).mul ((continuous_apply 1).pow 2)))).inter
        (isOpen_lt (continuous_apply 0) continuous_const))

/-- Membership in the regular bound values of the Kepler problem: a nonzero angular momentum `ℓ`
and an energy `E` with `-m κ² / (2 ℓ²) < E < 0`. -/
@[simp]
theorem mem_keplerRegularValues {c : Fin 2 → ℝ} :
    c ∈ keplerRegularValues m κ ↔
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
    (hc : c ∈ keplerRegularValues m κ) :
    IsRegularValue 𝓘(ℝ, V × V) 𝓘(ℝ, Fin 2 → ℝ)
      (centralForceEnergyMomentum b m (fun r ↦ -κ / r) ∘
        (Subtype.val : puncturedPhaseSpace V → V × V)) c := by
  refine isRegularValue_iff.2 ?_
  rintro x rfl
  obtain ⟨hℓ, hE, -⟩ := mem_keplerRegularValues.1 hc
  simp only [comp_apply, centralForceEnergyMomentum_zero, centralForceEnergyMomentum_one] at hℓ hE
  exact (isRegularPoint_centralForceEnergyMomentum_kepler b hm
    (mem_puncturedPhaseSpace.1 x.property) hℓ hE).comp
    (isRegularPoint_subtype_val x)

/-- **The levels over the regular bound values are connected.** For `m, κ > 0`, the states off the
collision set with the energy and angular momentum of a regular bound value form a nonempty
connected subset of the punctured phase space. -/
theorem isConnected_preimage_centralForceEnergyMomentum_kepler (hm : 0 < m) (hκ : 0 < κ)
    {c : Fin 2 → ℝ} (hc : c ∈ keplerRegularValues m κ) :
    IsConnected ((centralForceEnergyMomentum b m (fun r ↦ -κ / r) ∘
      (Subtype.val : puncturedPhaseSpace V → V × V)) ⁻¹' {c}) := by
  obtain ⟨hℓ, hE, hE₀⟩ := mem_keplerRegularValues.1 hc
  rw [← Topology.IsInducing.subtypeVal.isConnected_image]
  convert isConnected_setOf_centralForceHamiltonian_kepler_eq b hm hκ hℓ hE.le hE₀ using 1
  ext x
  simp only [mem_image, mem_preimage, comp_apply, mem_singleton_iff, Subtype.exists,
    mem_ofPred_eq, exists_and_right, exists_prop, SetLike.mem_coe, mem_puncturedPhaseSpace,
    funext_iff, Fin.forall_fin_two, centralForceEnergyMomentum_zero,
    centralForceEnergyMomentum_one, and_assoc]
  exact ⟨fun ⟨_, h₁, h₂, h₃, hx⟩ ↦ hx ▸ ⟨h₁, h₂, h₃⟩, fun h ↦ ⟨x, h.1, h.2.1, h.2.2, rfl⟩⟩

/-! ### Properness -/

/-- **A priori bounds for bound Kepler states.** Let `m, κ > 0`, `E₀ < 0` and `ℓ₀ > 0`. A state
`(q, p)` off the collision set with energy at most `E₀` and angular momentum at least `ℓ₀` in size
satisfies `ℓ₀² / (2 m κ) ≤ ‖q‖ ≤ κ / (-E₀)` and `‖p‖ ≤ 2 m κ / ℓ₀`. -/
theorem norm_fst_mem_Icc_and_norm_snd_le_kepler (hm : 0 < m) (hκ : 0 < κ) {E₀ ℓ₀ : ℝ}
    (hE₀ : E₀ < 0) (hℓ₀ : 0 < ℓ₀) {x : V × V} (hq : x.1 ≠ 0)
    (hE : centralForceHamiltonian m (fun r ↦ -κ / r) x ≤ E₀)
    (hℓ : ℓ₀ ≤ |angularMomentum (b 0) (b 1) x|) :
    ‖x.1‖ ∈ Icc (ℓ₀ ^ 2 / (2 * m * κ)) (κ / -E₀) ∧ ‖x.2‖ ≤ 2 * m * κ / ℓ₀ := by
  set E := centralForceHamiltonian m (fun r ↦ -κ / r) x
  set ℓ := angularMomentum (b 0) (b 1) x
  set r := ‖x.1‖
  have hr : 0 < r := norm_pos_iff.2 hq
  -- The effective potential bound `ℓ² / (2 m r²) - κ / r ≤ E`.
  have hV := effectivePotential_le_centralForceHamiltonian hm.le (U := fun r ↦ -κ / r)
    (sq_angularMomentum b x)
  rw [effectivePotential_apply] at hV
  have hkin : 0 ≤ ℓ ^ 2 / (2 * m * r ^ 2) := by positivity
  have hκr : κ / r = -(-κ / r) := by ring
  -- It gives `ℓ² / (2 m r²) ≤ E + κ / r ≤ κ / r`, so `ℓ² ≤ 2 m κ r`, and `-κ / r ≤ E`.
  have hlow : ℓ ^ 2 ≤ 2 * m * κ * r := by
    have h1 : ℓ ^ 2 / (2 * m * r ^ 2) ≤ κ / r := by
      rw [hκr]
      linarith
    rw [div_le_div_iff₀ (by positivity) hr] at h1
    nlinarith
  have hℓsq : ℓ₀ ^ 2 ≤ ℓ ^ 2 := by
    rw [← sq_abs ℓ]
    exact pow_le_pow_left₀ hℓ₀.le hℓ 2
  have hr₁r : ℓ₀ ^ 2 / (2 * m * κ) ≤ r := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hrE : r ≤ κ / -E₀ := by
    have h1 : -E₀ ≤ κ / r := by
      rw [hκr]
      linarith
    rw [le_div_iff₀ hr] at h1
    rw [le_div_iff₀ (by linarith)]
    linarith
  refine ⟨⟨hr₁r, hrE⟩, ?_⟩
  -- The kinetic energy is `‖p‖² / (2m) = E + κ / r ≤ κ / r ≤ 2 m κ² / ℓ₀²`.
  have hH : ‖x.2‖ ^ 2 / (2 * m) + -κ / r = E :=
    (centralForceHamiltonian_apply m _ x.1 x.2).symm
  have hp : ‖x.2‖ ^ 2 = 2 * m * (E + κ / r) := by
    rw [← hH]
    field_simp
    ring
  have hκr₁ : κ / r ≤ κ / (ℓ₀ ^ 2 / (2 * m * κ)) :=
    div_le_div_of_nonneg_left hκ.le (by positivity) hr₁r
  have hbound : ‖x.2‖ ^ 2 ≤ (2 * m * κ / ℓ₀) ^ 2 :=
    calc ‖x.2‖ ^ 2 ≤ 2 * m * (κ / (ℓ₀ ^ 2 / (2 * m * κ))) := by
          rw [hp]
          gcongr
          linarith
      _ = (2 * m * κ / ℓ₀) ^ 2 := by field_simp
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hbound

variable [FiniteDimensional ℝ V]

/-- **The Kepler energy–momentum map is proper over the bound values.** For `m, κ > 0` and a compact
set `K` of values `(E, ℓ)` with `E < 0` and `ℓ ≠ 0`, the states off the collision set whose energy
and angular momentum lie in `K` form a compact set. -/
theorem isCompact_setOf_centralForceEnergyMomentum_kepler_mem (hm : 0 < m) (hκ : 0 < κ)
    {K : Set (Fin 2 → ℝ)} (hK : IsCompact K) (hKb : ∀ c ∈ K, c 0 < 0 ∧ c 1 ≠ 0) :
    IsCompact {x : V × V | x.1 ≠ 0 ∧ centralForceEnergyMomentum b m (fun r ↦ -κ / r) x ∈ K} := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  -- The energy is at most `E₀ < 0` and the angular momentum at least `ℓ₀ > 0` in size on `K`.
  obtain ⟨c₀, hc₀, hE₀⟩ := hK.exists_isMaxOn hKne (continuous_apply 0).continuousOn
  obtain ⟨c₁, hc₁, hℓ₀⟩ := hK.exists_isMinOn hKne (continuous_apply 1).abs.continuousOn
  have hE₀n : c₀ 0 < 0 := (hKb c₀ hc₀).1
  have hℓ₀p : 0 < |c₁ 1| := abs_pos.2 (hKb c₁ hc₁).2
  have hr₁ : 0 < |c₁ 1| ^ 2 / (2 * m * κ) := by positivity
  -- The states over `K` lie in the compact set `A` given by the a priori bounds, on which the
  -- energy–momentum map is continuous.
  set A := {x : V × V | ‖x.1‖ ∈ Icc (|c₁ 1| ^ 2 / (2 * m * κ)) (κ / -c₀ 0) ∧
    ‖x.2‖ ≤ 2 * m * κ / |c₁ 1|}
  have hAc : IsClosed A :=
    (isClosed_Icc.preimage continuous_fst.norm).inter
      (isClosed_le continuous_snd.norm continuous_const)
  have hA : IsCompact A := by
    refine Metric.isCompact_of_isClosed_isBounded hAc
      ((Metric.isBounded_closedBall (x := 0) (r := max (κ / -c₀ 0) (2 * m * κ / |c₁ 1|))).subset
        fun x hx ↦ ?_)
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le_max hx.1.2 hx.2
  have hq (x : V × V) (hx : x ∈ A) : x.1 ≠ 0 :=
    norm_pos_iff.1 (hr₁.trans_le hx.1.1)
  have hcont : ContinuousOn (centralForceEnergyMomentum b m (fun r ↦ -κ / r)) A := fun x hx ↦
    (contDiffAt_centralForceEnergyMomentum b (n := 0)
      (contDiffAt_const.div contDiffAt_id (norm_ne_zero_iff.2 (hq x hx))) (hq x hx)
      ).continuousAt.continuousWithinAt
  have heq : {x : V × V | x.1 ≠ 0 ∧ centralForceEnergyMomentum b m (fun r ↦ -κ / r) x ∈ K} =
      A ∩ centralForceEnergyMomentum b m (fun r ↦ -κ / r) ⁻¹' K := by
    ext x
    refine ⟨fun ⟨hx, hxK⟩ ↦ ⟨norm_fst_mem_Icc_and_norm_snd_le_kepler b hm hκ hE₀n hℓ₀p hx
      (by simpa using isMaxOn_iff.1 hE₀ _ hxK) (by simpa using isMinOn_iff.1 hℓ₀ _ hxK), hxK⟩,
      fun ⟨hx, hxK⟩ ↦ ⟨hq x hx, hxK⟩⟩
  rw [heq]
  exact hA.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed hAc hK.isClosed)
    inter_subset_left

/-- **The Kepler energy–momentum map is proper over the regular bound values.** For `m, κ > 0`
and an open set `U` of regular bound values, the energy–momentum map `(H, L)` of the punctured
phase space, restricted to the states over `U`, is a proper map onto `U`. -/
theorem isProperMap_restrictPreimage_centralForceEnergyMomentum_kepler (hm : 0 < m)
    (hκ : 0 < κ) {U : Opens (Fin 2 → ℝ)} (hU : U ≤ keplerRegularValues m κ) :
    IsProperMap ((U : Set (Fin 2 → ℝ)).restrictPreimage
      (centralForceEnergyMomentum b m (fun r ↦ -κ / r) ∘
        (Subtype.val : puncturedPhaseSpace V → V × V))) := by
  set F := centralForceEnergyMomentum b m (fun r ↦ -κ / r) ∘
    (Subtype.val : puncturedPhaseSpace V → V × V)
  have hF : Continuous F :=
    (isIntegrableSystem_centralForceEnergyMomentum b hm.ne' (contDiffOn_kepler_potential κ)
      ).contMDiff.continuous
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hF.restrictPreimage, fun K hK ↦ ?_⟩
  -- Read the preimage of `K` inside the phase space `V × V`.
  have hKb (c : Fin 2 → ℝ) (hc : c ∈ Subtype.val '' K) : c 0 < 0 ∧ c 1 ≠ 0 := by
    obtain ⟨c, -, rfl⟩ := hc
    obtain ⟨h₁, -, h₀⟩ := mem_keplerRegularValues.1 (hU c.property)
    exact ⟨h₀, h₁⟩
  have hc := isCompact_setOf_centralForceEnergyMomentum_kepler_mem b hm hκ
    (hK.image continuous_subtypeVal) hKb
  rw [Subtype.isCompact_iff, Subtype.isCompact_iff]
  convert hc using 1
  ext x
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨mem_puncturedPhaseSpace.1 z.val.property, _, hz, rfl⟩
  · rintro ⟨hx, c, hcK, hc⟩
    have hx' : x ∈ puncturedPhaseSpace V := mem_puncturedPhaseSpace.2 hx
    have hU' : F ⟨x, hx'⟩ ∈ (U : Set (Fin 2 → ℝ)) := by
      -- `F` evaluates the energy–momentum map at the underlying state.
      change centralForceEnergyMomentum b m (fun r ↦ -κ / r) x ∈ (U : Set (Fin 2 → ℝ))
      exact hc ▸ c.property
    refine ⟨⟨x, hx'⟩, ⟨⟨⟨x, hx'⟩, hU'⟩, ?_, rfl⟩, rfl⟩
    have hcF : (U : Set (Fin 2 → ℝ)).restrictPreimage F ⟨⟨x, hx'⟩, hU'⟩ = c := Subtype.ext hc.symm
    rwa [mem_preimage, hcF]

/-! ### The Lagrangian torus fibration -/

/-- **The bound Kepler problem is a Lagrangian torus fibration.** Let `m, κ > 0` and let `U` be an
open set of regular bound values `(E, ℓ)`, `ℓ ≠ 0` and `-m κ² / (2 ℓ²) < E < 0`, for instance the
set `TauCeti.keplerRegularValues m κ` of all of them. Restricted to the open set of states off the
collision set lying over `U`, the energy–momentum map `(H, L)` is a regular Lagrangian torus
fibration onto `U` for the restriction of the standard symplectic form: a proper submersion with
connected Lagrangian fibres. -/
theorem isLagrangianTorusFibration_centralForceEnergyMomentum_kepler (hm : 0 < m) (hκ : 0 < κ)
    {U : Opens (Fin 2 → ℝ)} (hU : U ≤ keplerRegularValues m κ) :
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
