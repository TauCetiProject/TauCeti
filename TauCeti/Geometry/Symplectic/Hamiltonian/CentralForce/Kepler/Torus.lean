/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.Integrable
public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.Kepler.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Torus
import TauCeti.Geometry.Symplectic.Hamiltonian.Complete
import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.Level
import TauCeti.Geometry.Symplectic.Manifold.Opens
import TauCeti.Topology.Compactness.Compact

/-!
# The invariant tori of the bound Kepler problem

A particle of mass `m > 0` in the plane `V` moving in the attractive Kepler potential `-κ / r`,
`κ > 0`, has the energy `H(q, p) = ‖p‖² / (2m) - κ / ‖q‖` and the angular momentum
`L(q, p) = q₁p₂ - q₂p₁`, written in an orthonormal basis `b` of `V`. Off the collision set `q = 0`
they form the completely integrable system `F = (H, L)`
(`TauCeti.isIntegrableSystem_centralForceEnergyMomentumMap`). This file shows that its bound motions
with nonzero angular momentum fill out invariant tori.

* **Bounded noncollision motion.** At a state with negative energy `E` and angular momentum
  `ℓ ≠ 0`, the distance `‖q‖` lies between the pericentre and apocentre radii of `(E, ℓ)`
  (`TauCeti.norm_fst_mem_Icc_keplerPeriapsisRadius_keplerApoapsisRadius`), and the energy is at
  least the circular energy `-m κ² / (2 ℓ²)`
  (`TauCeti.centralForceHamiltonian_kepler_min_le`). An energy at most `E₀ < 0` and an angular
  momentum at least `ℓ₀ > 0` in size bound `‖q‖` on both sides and `‖p‖` from above
  (`TauCeti.norm_fst_mem_Icc_and_norm_snd_le_kepler`). Hence the states off the collision set over
  a compact set of values with negative energy and nonzero angular momentum form a compact set
  (`TauCeti.isCompact_setOf_centralForceEnergyMomentumMap_kepler_mem`); in particular the common
  level of `H = E` and `L = ℓ` off the collision set is compact
  (`TauCeti.isCompact_setOf_centralForceHamiltonian_kepler_eq`). For `E` at least the circular
  energy it is also connected
  (`TauCeti.isConnected_setOf_centralForceHamiltonian_kepler_eq`): in polar coordinates it is the
  radial level `p_r² / (2m) + U_ℓ(r) = E` times the circle of angles.
* **Regularity.** Above the circular energy, `dH` and `dL` are independent at every state of the
  level (`TauCeti.isRegularPoint_centralForceEnergyMomentumMap_kepler`). At the circular energy the
  level is a single circular orbit, made of critical points.
* **The bound phase space.** The states off the collision set with `H < 0` and `L ≠ 0` form an
  open union of levels of `F` (`TauCeti.keplerBoundPhaseSpace`). With the restriction of the
  standard symplectic form, the levels of `F` in it are compact
  (`TauCeti.isCompact_keplerBoundPhaseSpace_preimage_singleton`), so the Hamiltonian vector fields
  of `H` and `L` are complete there
  (`TauCeti.isCompleteVectorField_hamiltonianVectorField_keplerBoundPhaseSpace`). On the whole
  punctured phase space the Kepler flow is not complete, since motions with `L = 0` leave it in
  finite time (`TauCeti.not_isCompleteVectorField_hamiltonianVectorField_kepler`).
* **Liouville tori.** By the topological Liouville–Arnold theorem
  (`TauCeti.SmoothTwoForm.IsSymplectic.nonempty_homeomorph_unitAddTorus`) and connectedness, every
  level of `F` in the bound phase space with energy above the circular energy is homeomorphic to
  the torus `(ℝ / ℤ)²` (`TauCeti.nonempty_homeomorph_unitAddTorus_keplerBoundPhaseSpace`).

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Sections 8 and 49.
-/

public section

noncomputable section

open Function Set
open scoped InnerProductSpace Manifold ContDiff Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (b : OrthonormalBasis (Fin 2) ℝ V) {m κ : ℝ}

/-! ### Bounded noncollision motion -/

/-- **The circular energy bounds the Kepler energy from below.** Off the collision set, the energy
of a state with nonzero angular momentum `ℓ` is at least the energy `-m κ² / (2 ℓ²)` of the
circular orbit with angular momentum `ℓ`. -/
theorem centralForceHamiltonian_kepler_min_le (hm : 0 < m) {x : V × V} (hq : x.1 ≠ 0)
    (hℓ : angularMomentum (b 0) (b 1) x ≠ 0) :
    -(m * κ ^ 2) / (2 * angularMomentum (b 0) (b 1) x ^ 2) ≤
      centralForceHamiltonian m (fun r ↦ -κ / r) x :=
  (effectivePotential_kepler_min_le hm hℓ (norm_ne_zero_iff.2 hq)).trans
    (effectivePotential_le_centralForceHamiltonian hm.le (sq_angularMomentum b x))

/-- **Bound Kepler motions avoid collision and escape.** Off the collision set, at a state of
negative energy `E` and nonzero angular momentum `ℓ`, the distance `‖q‖` lies between the
pericentre and apocentre radii of `(E, ℓ)`. These radii are positive
(`TauCeti.kepler_turningRadii_pos_le`). -/
theorem norm_fst_mem_Icc_keplerPeriapsisRadius_keplerApoapsisRadius (hm : 0 < m) (hκ : 0 < κ)
    {x : V × V} (hq : x.1 ≠ 0) (hE : centralForceHamiltonian m (fun r ↦ -κ / r) x < 0)
    (hℓ : angularMomentum (b 0) (b 1) x ≠ 0) :
    ‖x.1‖ ∈ Icc
      (keplerPeriapsisRadius m κ (angularMomentum (b 0) (b 1) x)
        (centralForceHamiltonian m (fun r ↦ -κ / r) x))
      (keplerApoapsisRadius m κ (angularMomentum (b 0) (b 1) x)
        (centralForceHamiltonian m (fun r ↦ -κ / r) x)) :=
  (effectivePotential_kepler_le_iff hm hκ hℓ (centralForceHamiltonian_kepler_min_le b hm hq hℓ) hE
    (norm_pos_iff.2 hq)).1 (effectivePotential_le_centralForceHamiltonian hm.le
      (sq_angularMomentum b x))

/-- The energy and the angular momentum of the Kepler problem are jointly continuous off the
collision set. -/
private theorem continuousAt_kepler_energyMomentum {x : V × V} (hq : x.1 ≠ 0) :
    ContinuousAt (fun x : V × V ↦
      (centralForceHamiltonian m (fun r ↦ -κ / r) x, angularMomentum (b 0) (b 1) x)) x :=
  (continuousAt_centralForceHamiltonian
    (continuousAt_const.div continuousAt_id (norm_ne_zero_iff.2 hq))).prodMk
      (hasFDerivAt_angularMomentum (b 0) (b 1) x).continuousAt

/-- The energy–momentum map of the Kepler problem is smooth off the collision set. -/
theorem contDiffAt_centralForceEnergyMomentumMap_kepler {n : WithTop ℕ∞} {x : V × V}
    (hq : x.1 ≠ 0) : ContDiffAt ℝ n (centralForceEnergyMomentumMap b m (fun r ↦ -κ / r)) x :=
  contDiffAt_centralForceEnergyMomentumMap b
    (contDiffAt_const.div contDiffAt_id (norm_ne_zero_iff.2 hq)) hq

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

/-- **States over a compact set of bound values form a compact set.** For `m, κ > 0` and a compact
set `K` of values `(E, ℓ)` with `E < 0` and `ℓ ≠ 0`, the states off the collision set whose energy
and angular momentum lie in `K` form a compact set. -/
theorem isCompact_setOf_centralForceEnergyMomentumMap_kepler_mem [FiniteDimensional ℝ V]
    (hm : 0 < m) (hκ : 0 < κ) {K : Set (Fin 2 → ℝ)} (hK : IsCompact K)
    (hKb : ∀ c ∈ K, c 0 < 0 ∧ c 1 ≠ 0) :
    IsCompact {x : V × V | x.1 ≠ 0 ∧ centralForceEnergyMomentumMap b m (fun r ↦ -κ / r) x ∈ K} := by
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
  have hcont : ContinuousOn (centralForceEnergyMomentumMap b m (fun r ↦ -κ / r)) A := fun x hx ↦
    (contDiffAt_centralForceEnergyMomentumMap_kepler b (n := 0) (hq x hx)
      ).continuousAt.continuousWithinAt
  have heq : {x : V × V | x.1 ≠ 0 ∧ centralForceEnergyMomentumMap b m (fun r ↦ -κ / r) x ∈ K} =
      A ∩ centralForceEnergyMomentumMap b m (fun r ↦ -κ / r) ⁻¹' K := by
    ext x
    refine ⟨fun ⟨hx, hxK⟩ ↦ ⟨norm_fst_mem_Icc_and_norm_snd_le_kepler b hm hκ hE₀n hℓ₀p hx
      (by simpa using isMaxOn_iff.1 hE₀ _ hxK) (by simpa using isMinOn_iff.1 hℓ₀ _ hxK), hxK⟩,
      fun ⟨hx, hxK⟩ ↦ ⟨hq x hx, hxK⟩⟩
  rw [heq]
  exact hA.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed hAc hK.isClosed)
    inter_subset_left

/-- **Bound Kepler levels are compact.** For `m, κ > 0`, a negative energy `E` and a nonzero
angular momentum `ℓ`, the states off the collision set with energy `E` and angular momentum `ℓ`
form a compact set. It is empty below the circular energy `-m κ² / (2 ℓ²)`. -/
theorem isCompact_setOf_centralForceHamiltonian_kepler_eq [FiniteDimensional ℝ V] (hm : 0 < m)
    (hκ : 0 < κ) {E ℓ : ℝ} (hE : E < 0) (hℓ : ℓ ≠ 0) :
    IsCompact {x : V × V | x.1 ≠ 0 ∧ centralForceHamiltonian m (fun r ↦ -κ / r) x = E ∧
      angularMomentum (b 0) (b 1) x = ℓ} := by
  simpa [centralForceEnergyMomentumMap_def, energyMomentumCoord_comp_eq_iff] using
    isCompact_setOf_centralForceEnergyMomentumMap_kepler_mem b hm hκ
      (isCompact_singleton (x := ![E, ℓ])) (fun c hc ↦ (mem_singleton_iff.1 hc) ▸ ⟨hE, hℓ⟩)

/-- **Bound Kepler levels are connected.** For `m, κ > 0`, a nonzero angular momentum `ℓ` and an
energy `E` with `-m κ² / (2 ℓ²) ≤ E < 0`, the states off the collision set with energy `E` and
angular momentum `ℓ` form a connected set. Its radial projection is the level
`p_r² / (2m) + U_ℓ(r) = E` over the interval between the pericentre and apocentre radii: a closed
curve above the circular energy and a single point at it. -/
theorem isConnected_setOf_centralForceHamiltonian_kepler_eq (hm : 0 < m) (hκ : 0 < κ) {E ℓ : ℝ}
    (hℓ : ℓ ≠ 0) (hmin : -(m * κ ^ 2) / (2 * ℓ ^ 2) ≤ E) (hE : E < 0) :
    IsConnected {x : V × V | x.1 ≠ 0 ∧ centralForceHamiltonian m (fun r ↦ -κ / r) x = E ∧
      angularMomentum (b 0) (b 1) x = ℓ} := by
  obtain ⟨hr₁, -⟩ := kepler_turningRadii_pos_le hm hκ hℓ hmin hE
  -- The effective potential is continuous away from `r = 0`.
  have hcont : ContinuousOn (effectivePotential m ℓ fun r ↦ -κ / r)
      (Icc (keplerPeriapsisRadius m κ ℓ E) (keplerApoapsisRadius m κ ℓ E)) := by
    intro r hr
    have hr0 : r ≠ 0 := (hr₁.trans_le hr.1).ne'
    exact (continuousAt_effectivePotential (by fun_prop (disch := exact hr0))
      hr0).continuousWithinAt
  exact (isConnected_setOf_centralForceHamiltonian_eq_iff b m _ E ℓ).2
    (isConnected_setOf_sq_div_add_eq hm hr₁ hcont
      ((effectivePotential_kepler_eq_iff hm hκ hℓ hmin hE hr₁).2 (Or.inl rfl))
      fun r hr ↦ effectivePotential_kepler_le_iff hm hκ hℓ hmin hE hr)

/-- **Above the circular energy, Kepler states are regular.** At a state off the collision set
with nonzero angular momentum `ℓ` and energy above the circular energy `-m κ² / (2 ℓ²)`, the
differentials of the energy and of the angular momentum are linearly independent. -/
theorem isRegularPoint_centralForceEnergyMomentumMap_kepler (hm : m ≠ 0) {x : V × V} (hq : x.1 ≠ 0)
    (hℓ : angularMomentum (b 0) (b 1) x ≠ 0)
    (hE : -(m * κ ^ 2) / (2 * angularMomentum (b 0) (b 1) x ^ 2) <
      centralForceHamiltonian m (fun r ↦ -κ / r) x) :
    IsRegularPoint 𝓘(ℝ, V × V) 𝓘(ℝ, Fin 2 → ℝ)
      (centralForceEnergyMomentumMap b m (fun r ↦ -κ / r)) x := by
  have hr : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.2 hq
  rw [isRegularPoint_centralForceEnergyMomentumMap_iff b hm (hasDerivAt_kepler_potential κ hr) hq]
  rintro ⟨h0, hU'⟩
  -- A critical point lies on the circular orbit `‖q‖ = ℓ² / (m κ)` and has the circular energy.
  have hcirc : angularMomentum (b 0) (b 1) x ^ 2 - m * κ * ‖x.1‖ = 0 := by
    field_simp at hU'
    linear_combination -hU'
  have hH := (centralForceHamiltonian_eq_effectivePotential_iff (U := fun r ↦ -κ / r) hm hq
    (sq_angularMomentum b x)).2
    (radialMomentum_eq_zero_iff.2 h0)
  have hmin := effectivePotential_kepler_sub_min (κ := κ) hm hℓ hr
  rw [hcirc, ← hH, zero_pow two_ne_zero, zero_div] at hmin
  rw [neg_div] at hE
  linarith

/-! ### The bound phase space -/

/-- The **bound phase space** of the Kepler problem: the open set of states `(q, p)` off the
collision set with negative energy `‖p‖² / (2m) - κ / ‖q‖` and nonzero angular momentum. It is a
union of common levels of the energy and the angular momentum. For `m, κ > 0`, with the restriction
of the standard symplectic form both Hamiltonian flows are complete on it
(`TauCeti.isCompleteVectorField_hamiltonianVectorField_keplerBoundPhaseSpace`). -/
def keplerBoundPhaseSpace (m κ : ℝ) : TopologicalSpace.Opens (V × V) where
  carrier := {x | x.1 ≠ 0 ∧ centralForceHamiltonian m (fun r ↦ -κ / r) x < 0 ∧
    angularMomentum (b 0) (b 1) x ≠ 0}
  is_open' := by
    have hcont : ContinuousOn (fun x : V × V ↦
        (centralForceHamiltonian m (fun r ↦ -κ / r) x, angularMomentum (b 0) (b 1) x))
        {x | x.1 ≠ 0} :=
      fun x hx ↦ (continuousAt_kepler_energyMomentum b hx).continuousWithinAt
    exact hcont.isOpen_inter_preimage (isOpen_ne_fun continuous_fst continuous_const)
      (isOpen_Iio.prod isOpen_ne)

/-- Membership in the bound phase space of the Kepler problem. -/
@[simp]
theorem mem_keplerBoundPhaseSpace {x : V × V} :
    x ∈ keplerBoundPhaseSpace b m κ ↔ x.1 ≠ 0 ∧
      centralForceHamiltonian m (fun r ↦ -κ / r) x < 0 ∧ angularMomentum (b 0) (b 1) x ≠ 0 :=
  Iff.rfl

/-- For `m > 0` the bound phase space is empty unless the potential is attractive, `κ > 0`. -/
theorem pos_of_mem_keplerBoundPhaseSpace (hm : 0 < m) {x : V × V}
    (hx : x ∈ keplerBoundPhaseSpace b m κ) : 0 < κ := by
  obtain ⟨hq, hE, -⟩ := (mem_keplerBoundPhaseSpace b).1 hx
  rw [← Prod.mk.eta (p := x), centralForceHamiltonian_apply] at hE
  have hp : 0 ≤ ‖x.2‖ ^ 2 / (2 * m) := by positivity
  have hr : 0 < ‖x.1‖ := norm_pos_iff.2 hq
  by_contra! hκ
  have : 0 ≤ -κ / ‖x.1‖ := div_nonneg (by linarith) hr.le
  linarith

/-- The energy–momentum map of the Kepler problem is smooth on the bound phase space. -/
theorem contMDiff_centralForceEnergyMomentumMap_keplerBoundPhaseSpace :
    ContMDiff 𝓘(ℝ, V × V) 𝓘(ℝ, Fin 2 → ℝ) ∞
      (centralForceEnergyMomentumMap b m (fun r ↦ -κ / r) ∘
        (Subtype.val : keplerBoundPhaseSpace b m κ → V × V)) :=
  fun x ↦ (contDiffAt_centralForceEnergyMomentumMap_kepler b x.property.1).contMDiffAt.comp x
    (contMDiff_subtypeVal x)

/-- A common level of the energy and the angular momentum in the bound phase space, viewed in the
phase space `V × V`. -/
private theorem image_subtypeVal_keplerBoundPhaseSpace_preimage_singleton
    (x : keplerBoundPhaseSpace b m κ) :
    (Subtype.val : keplerBoundPhaseSpace b m κ → V × V) ''
        ((centralForceEnergyMomentumMap b m (fun r ↦ -κ / r) ∘
          (Subtype.val : keplerBoundPhaseSpace b m κ → V × V)) ⁻¹'
          {centralForceEnergyMomentumMap b m (fun r ↦ -κ / r) x}) =
      {y : V × V | y.1 ≠ 0 ∧
        centralForceHamiltonian m (fun r ↦ -κ / r) y =
          centralForceHamiltonian m (fun r ↦ -κ / r) (x : V × V) ∧
        angularMomentum (b 0) (b 1) y = angularMomentum (b 0) (b 1) (x : V × V)} := by
  obtain ⟨_, hE, hℓ⟩ := x.property
  ext y
  simp only [mem_image, mem_preimage, comp_apply, mem_singleton_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property.1, (centralForceEnergyMomentumMap_eq_iff b).1 hy⟩
  · rintro ⟨hy, hyE, hyℓ⟩
    exact ⟨⟨y, hy, hyE ▸ hE, hyℓ ▸ hℓ⟩, (centralForceEnergyMomentumMap_eq_iff b).2 ⟨hyE, hyℓ⟩, rfl⟩

/-- **The levels of the Kepler problem in its bound phase space are compact.** For `m, κ > 0`,
the states of the bound phase space sharing the energy and the angular momentum of a given one
form a compact set. -/
theorem isCompact_keplerBoundPhaseSpace_preimage_singleton [FiniteDimensional ℝ V] (hm : 0 < m)
    (hκ : 0 < κ) (x : keplerBoundPhaseSpace b m κ) :
    IsCompact ((centralForceEnergyMomentumMap b m (fun r ↦ -κ / r) ∘
      (Subtype.val : keplerBoundPhaseSpace b m κ → V × V)) ⁻¹'
      {centralForceEnergyMomentumMap b m (fun r ↦ -κ / r) x}) := by
  rw [Subtype.isCompact_iff, image_subtypeVal_keplerBoundPhaseSpace_preimage_singleton]
  exact isCompact_setOf_centralForceHamiltonian_kepler_eq b hm hκ x.property.2.1 x.property.2.2

/-- The energy and the angular momentum Poisson-commute on the bound phase space. -/
private theorem poissonBracket_centralForceEnergyMomentumMap_keplerBoundPhaseSpace
    [FiniteDimensional ℝ V] (i j : Fin 2) (x : keplerBoundPhaseSpace b m κ) :
    SmoothTwoForm.poissonBracket
      (SmoothForm.mpullback (Subtype.val : keplerBoundPhaseSpace b m κ → V × V)
        contMDiff_subtypeVal (stdSymplecticForm (V := V)).constSmooth)
      (fun y ↦ (centralForceEnergyMomentumMap b m (fun r ↦ -κ / r) ∘ Subtype.val) y i)
      (fun y ↦ (centralForceEnergyMomentumMap b m (fun r ↦ -κ / r) ∘ Subtype.val) y j) x = 0 :=
  poissonBracket_centralForceEnergyMomentumMap_comp_subtypeVal b i j x

/-- **The Kepler flows are complete on the bound phase space.** For `m, κ > 0`, with the
restriction of the standard symplectic form, the Hamiltonian vector fields of the energy and of the
angular momentum are complete on the bound phase space. -/
theorem isCompleteVectorField_hamiltonianVectorField_keplerBoundPhaseSpace
    [FiniteDimensional ℝ V] (hm : 0 < m) (hκ : 0 < κ) (i : Fin 2) :
    IsCompleteVectorField (SmoothTwoForm.hamiltonianVectorField
      (SmoothForm.mpullback (Subtype.val : keplerBoundPhaseSpace b m κ → V × V)
        contMDiff_subtypeVal (stdSymplecticForm (V := V)).constSmooth)
      fun y ↦ (centralForceEnergyMomentumMap b m (fun r ↦ -κ / r) ∘ Subtype.val) y i) := by
  have hσ := (SymplecticForm.isNondegenerate_constSmooth
    (stdSymplecticForm (V := V))).mpullback_subtype_val (keplerBoundPhaseSpace b m κ)
  have hFi (j : Fin 2) := contMDiff_pi_module_iff.1
    (contMDiff_centralForceEnergyMomentumMap_keplerBoundPhaseSpace b (m := m) (κ := κ)) j
  -- Both integrals are first integrals of each other, so the curves stay in compact levels.
  exact hσ.isCompleteVectorField_hamiltonianVectorField_of_isCompact_preimage_singleton
    ((hFi i).of_le (by simp)) (isCompact_keplerBoundPhaseSpace_preimage_singleton b hm hκ)
    (fun j ↦ SmoothTwoForm.isFirstIntegral_iff.2
      (poissonBracket_centralForceEnergyMomentumMap_keplerBoundPhaseSpace b (m := m) (κ := κ) j i))
    fun j ↦ (hFi j).mdifferentiable (by simp)

/-! ### Liouville tori -/

/-- **Bound Kepler levels are Liouville tori.** Let `m, κ > 0`, and let `x` be a state of the bound
phase space with energy `E` and angular momentum `ℓ`, where `E` is above the circular energy
`-m κ² / (2 ℓ²)`. Then the common level of the energy and the angular momentum through `x` is
homeomorphic to the torus `(ℝ / ℤ)²`. -/
theorem nonempty_homeomorph_unitAddTorus_keplerBoundPhaseSpace [FiniteDimensional ℝ V]
    (hm : 0 < m) (hκ : 0 < κ) (x : keplerBoundPhaseSpace b m κ)
    (hx : -(m * κ ^ 2) / (2 * angularMomentum (b 0) (b 1) (x : V × V) ^ 2) <
      centralForceHamiltonian m (fun r ↦ -κ / r) (x : V × V)) :
    Nonempty (((centralForceEnergyMomentumMap b m (fun r ↦ -κ / r) ∘
        (Subtype.val : keplerBoundPhaseSpace b m κ → V × V)) ⁻¹'
          {centralForceEnergyMomentumMap b m (fun r ↦ -κ / r) x}) ≃ₜ UnitAddTorus (Fin 2)) := by
  set S := (centralForceEnergyMomentumMap b m (fun r ↦ -κ / r) ∘
    (Subtype.val : keplerBoundPhaseSpace b m κ → V × V)) ⁻¹'
      {centralForceEnergyMomentumMap b m (fun r ↦ -κ / r) x}
  -- The connected component of `x` in its level is a torus by Liouville–Arnold.
  have hcomp : Nonempty (connectedComponentIn S x ≃ₜ UnitAddTorus (Fin 2)) := by
    refine ((SymplecticForm.isSymplectic_constSmooth _).mpullback_subtype_val
      (keplerBoundPhaseSpace b m κ)).nonempty_homeomorph_unitAddTorus
      (contMDiff_centralForceEnergyMomentumMap_keplerBoundPhaseSpace b)
      (poissonBracket_centralForceEnergyMomentumMap_keplerBoundPhaseSpace b) (fun y hy ↦ ?_)
      ?_ ((isCompact_keplerBoundPhaseSpace_preimage_singleton b hm hκ
        x).connectedComponentIn x)
    · -- A state of the level has the energy and angular momentum of `x`, so it is regular.
      have hFy := connectedComponentIn_subset _ _ hy
      simp only [mem_preimage, comp_apply, mem_singleton_iff] at hFy
      obtain ⟨hE, hℓ⟩ := (centralForceEnergyMomentumMap_eq_iff b).1 hFy
      exact (isRegularPoint_centralForceEnergyMomentumMap_kepler b hm.ne' y.property.1
          (hℓ ▸ x.property.2.2)
        (by rwa [hE, hℓ])).comp (isRegularPoint_subtype_val y)
    · rw [Module.finrank_prod, Module.finrank_eq_card_basis b.toBasis]
      simp
  -- The level is connected, so it is this component.
  have hS : IsPreconnected S := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,
      image_subtypeVal_keplerBoundPhaseSpace_preimage_singleton]
    exact (isConnected_setOf_centralForceHamiltonian_kepler_eq b hm hκ x.property.2.2 hx.le
      x.property.2.1).isPreconnected
  obtain ⟨h⟩ := hcomp
  exact ⟨(Homeomorph.setCongr (hS.connectedComponentIn rfl)).symm.trans h⟩

end TauCeti
