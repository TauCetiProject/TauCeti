/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Regular
public import TauCeti.Geometry.Symplectic.Hamiltonian.SphericalPendulum.Integrable
public import TauCeti.Geometry.Symplectic.Hamiltonian.SphericalPendulum.TurningPoint
import Mathlib.Topology.LocalAtTarget
import TauCeti.Geometry.Manifold.RegularValue.Factorization
import TauCeti.Topology.Connected.Basic

/-!
# The regular part of the spherical pendulum is a Lagrangian torus fibration

The spherical pendulum is the completely integrable system `F = (H, J)` on `T*S²`, with energy
`H(q, p) = ‖p‖² / 2 + q₃` and vertical angular momentum `J(q, p) = q₁ p₂ - q₂ p₁`
(`TauCeti.isIntegrableSystem_sphericalPendulumEnergyMomentumMapVec`, which reads `F` as the map
`TauCeti.sphericalPendulumEnergyMomentumMapVec`, that is `![H, J]`, into `Fin 2 → ℝ`). Its critical
values are the values `(-1, 0)` and `(1, 0)` of the two equilibria and the curve of relative
equilibria
(`TauCeti.image_setOf_not_isRegularPoint_sphericalPendulumEnergyMomentumMap`).

This file collects the regular values of `F` lying in its image into an open subset `B` of the
plane (`TauCeti.sphericalPendulumRegularValues`): these are the values of `F` other than the
values `(-1, 0)` and `(1, 0)` of the equilibria and the values of the relative equilibria
(`TauCeti.mem_sphericalPendulumRegularValues_iff_mem_image_and_ne`); off the axis `j = 0` they lie
strictly above the curve of relative equilibria
(`TauCeti.mem_sphericalPendulumTurningPointDomain_of_mem_sphericalPendulumRegularValues`), and
conversely every value above that curve, and every `(h, 0)` with `-1 < h ≠ 1`, is regular
(`TauCeti.mem_sphericalPendulumRegularValues_of_mem_sphericalPendulumTurningPointDomain`,
`TauCeti.mem_sphericalPendulumRegularValues_of_apply_one_eq_zero`). Together with `(1, 0)`, which is
not regular (`TauCeti.one_zero_notMem_sphericalPendulumRegularValues`), the set `B` is star-convex
about `(1, 0)` (`TauCeti.starConvex_insert_sphericalPendulumRegularValues`): off the axis, if
`V_j(z) < h` for the effective potential `V_j(z) = j² / (2 (1 - z²)) + z`, then along the segment
`(1 - b + b h, b j)` towards `(1, 0)`, `V_{bj}(z) = b² (V_j(z) - z) + z < 1 - b + b h`, because
`(1 - b + b h) - V_{bj}(z) > (1 - b) (1 - z + b (V_j(z) - z)) ≥ 0`. The circles of radius
`0 < r ≤ 1` about `(1, 0)` consist of regular values
(`TauCeti.mem_sphericalPendulumRegularValues_circle`). The
energy–momentum map is proper and its fibres are connected, so over every open set `U ⊆ B` of
regular values, for instance `B` itself, it is a regular Lagrangian torus fibration on the open set
of states over `U` (`TauCeti.isLagrangianTorusFibration_sphericalPendulumEnergyMomentumMapVec`), an
instance of `TauCeti.SmoothTwoForm.IsIntegrableSystem.isLagrangianTorusFibration_restrictPreimage`.
So its fibres are two-tori (`IsLagrangianTorusFibration.nonempty_homeomorph_unitAddTorus`), and it
carries the fibrewise action of `T*U` and the period lattices
(`IsLagrangianTorusFibration.periodLattice`) of Lagrangian torus fibrations.

The base `B` contains a punctured neighbourhood of `(1, 0)`
(`TauCeti.eventually_mem_sphericalPendulumRegularValues_nhdsNE`), so loops of regular values
around the focus–focus value lie in `B`; transport of the period lattice of this fibration around
such a loop is the Hamiltonian monodromy of the spherical pendulum.

## Main declarations

* `TauCeti.sphericalPendulumRegularValues`: the open set of regular values in the image of `F`.
* `TauCeti.mem_sphericalPendulumRegularValues_iff_mem_image_and_ne`: its explicit description.
* `TauCeti.mem_sphericalPendulumTurningPointDomain_of_mem_sphericalPendulumRegularValues`: a regular
  value off the axis lies strictly above the curve of relative equilibria.
* `TauCeti.mem_sphericalPendulumRegularValues_of_mem_sphericalPendulumTurningPointDomain`,
  `TauCeti.mem_sphericalPendulumRegularValues_of_apply_one_eq_zero`: the converse descriptions, off
  and on the axis.
* `TauCeti.starConvex_insert_sphericalPendulumRegularValues`: together with `(1, 0)`, the regular
  values are star-convex about `(1, 0)`.
* `TauCeti.mem_sphericalPendulumRegularValues_circle`: the circles of radius `0 < r ≤ 1` about
  `(1, 0)` consist of regular values.
* `TauCeti.eventually_mem_sphericalPendulumRegularValues_nhdsNE`: it contains a punctured
  neighbourhood of the focus–focus value `(1, 0)`.
* `TauCeti.isLagrangianTorusFibration_sphericalPendulumEnergyMomentumMapVec`: over every open set of
  regular values, in particular over all of them, `F` is a regular Lagrangian torus fibration.
* `TauCeti.isRegularPoint_sphericalPendulumEnergyMomentumMapVec`: states over a value `(h, j)` with
  `j ≠ 0` strictly above the curve of relative equilibria are regular points of `![H, J]`.

## References

* R. H. Cushman and L. M. Bates, *Global Aspects of Classical Integrable Systems*, 2nd ed.,
  Birkhäuser, 2015, Chapter IV (the spherical pendulum).
* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706.
-/

public section

open Function Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace TauCeti

/-- **The regular values of the spherical pendulum**: the values `c` of its energy–momentum map
`![H, J]` which are regular values, an open subset of the plane. -/
noncomputable def sphericalPendulumRegularValues : Opens (Fin 2 → ℝ) where
  carrier := range sphericalPendulumEnergyMomentumMapVec ∩
    {c | IsRegularValue 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) sphericalPendulumEnergyMomentumMapVec c}
  is_open' := isOpen_range_inter_setOf_isRegularValue
    isIntegrableSystem_sphericalPendulumEnergyMomentumMapVec.contMDiff (by simp)
    isProperMap_sphericalPendulumEnergyMomentumMapVec.isClosedMap

/-- Membership in `sphericalPendulumRegularValues`, in terms of the energy–momentum map `![H, J]`.
-/
@[simp]
theorem mem_sphericalPendulumRegularValues_iff {c : Fin 2 → ℝ} :
    c ∈ sphericalPendulumRegularValues ↔ c ∈ range sphericalPendulumEnergyMomentumMapVec ∧
      IsRegularValue 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) sphericalPendulumEnergyMomentumMapVec c :=
  Iff.rfl

/-- **The regular values of the spherical pendulum, explicitly.** A vector `c = (h, j)` is a
regular value in the image of the energy–momentum map exactly when it lies in the image of `(H, J)`
and is neither `(-1, 0)`, nor `(1, 0)`, nor a point with `j ≠ 0` at which `h` is the minimum
value of the effective potential `V_j` on `(-1, 1)`. -/
theorem mem_sphericalPendulumRegularValues_iff_mem_image_and_ne {c : Fin 2 → ℝ} :
    c ∈ sphericalPendulumRegularValues ↔
      (c 0, c 1) ∈ sphericalPendulumEnergyMomentumMap '' sphericalPendulumPhaseSpace ∧
        (c 0, c 1) ≠ (-1, 0) ∧ (c 0, c 1) ≠ (1, 0) ∧
          ¬ (c 1 ≠ 0 ∧
            IsLeast (sphericalPendulumEffectivePotential (c 1) '' Ioo (-1) 1) (c 0)) := by
  rw [mem_sphericalPendulumRegularValues_iff,
    isRegularValue_sphericalPendulumEnergyMomentumMapVec_iff,
    isRegularValue_sphericalPendulumEnergyMomentumMap_iff]
  refine and_congr_left' ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, x.property, (sphericalPendulumEnergyMomentumMapVec_eq_iff x c).1 hx⟩
  · rintro ⟨y, hy, hyc⟩
    exact ⟨⟨y, hy⟩, (sphericalPendulumEnergyMomentumMapVec_eq_iff ⟨y, hy⟩ c).2 hyc⟩

/-- **Regular values off the axis lie above the relative equilibria.** A regular value `(h, j)` in
the image of the energy–momentum map of the spherical pendulum with `j ≠ 0` lies strictly above
the curve of relative equilibria: `h` exceeds the minimum of the effective potential `V_j`. -/
theorem mem_sphericalPendulumTurningPointDomain_of_mem_sphericalPendulumRegularValues
    {c : Fin 2 → ℝ} (hc : c ∈ sphericalPendulumRegularValues) (hc₁ : c 1 ≠ 0) :
    (c 0, c 1) ∈ sphericalPendulumTurningPointDomain := by
  obtain ⟨himg, -, -, hleast⟩ := mem_sphericalPendulumRegularValues_iff_mem_image_and_ne.1 hc
  obtain ⟨z₀, hz₀, hmin⟩ := (existsUnique_isMinOn_sphericalPendulumEffectivePotential hc₁).exists
  have hle := (mk_mem_image_sphericalPendulumEnergyMomentumMap_iff_of_isMinOn hc₁ hz₀ hmin _).1 himg
  -- If `h` were the minimum value `V_j(z₀)`, it would be the least value of `V_j`.
  refine mem_sphericalPendulumTurningPointDomain_iff.2
    ⟨hc₁, z₀, hz₀, hle.lt_of_ne fun heq ↦ hleast ⟨hc₁, ⟨z₀, hz₀, heq⟩, ?_⟩⟩
  rintro _ ⟨z, hz, rfl⟩
  exact heq ▸ hmin hz

/-- **The regular values surround the focus–focus value.** Every vector of the plane close to
`(1, 0)`, other than `(1, 0)` itself, is a regular value in the image of the energy–momentum map of
the spherical pendulum. -/
theorem eventually_mem_sphericalPendulumRegularValues_nhdsNE :
    ∀ᶠ c in 𝓝[≠] ![(1 : ℝ), 0], c ∈ sphericalPendulumRegularValues := by
  -- Read the vectors of the plane as pairs `(c 0, c 1)`.
  have ht : Tendsto (Homeomorph.finTwoArrow (X := ℝ)) (𝓝[≠] ![(1 : ℝ), 0])
      (𝓝[≠] ((1 : ℝ), (0 : ℝ))) :=
    (Homeomorph.finTwoArrow.map_punctured_nhds_eq _).le
  filter_upwards
    [ht.eventually (eventually_isRegularValue_sphericalPendulumEnergyMomentumMap_nhdsNE),
      ht.eventually (nhdsWithin_le_nhds
        (isOpen_interior.mem_nhds mem_interior_image_sphericalPendulumEnergyMomentumMap))]
    with c hreg hc
  rw [mem_sphericalPendulumRegularValues_iff,
    isRegularValue_sphericalPendulumEnergyMomentumMapVec_iff]
  obtain ⟨y, hy, hyc⟩ := interior_subset hc
  exact ⟨⟨⟨y, hy⟩, (sphericalPendulumEnergyMomentumMapVec_eq_iff ⟨y, hy⟩ c).2 hyc⟩, hreg⟩

/-- A value `(h, j)` with `j ≠ 0` strictly above the curve of relative equilibria is a regular
value of the energy–momentum map of the spherical pendulum. -/
theorem mem_sphericalPendulumRegularValues_of_mem_sphericalPendulumTurningPointDomain
    {c : Fin 2 → ℝ} (hc : (c 0, c 1) ∈ sphericalPendulumTurningPointDomain) :
    c ∈ sphericalPendulumRegularValues := by
  obtain ⟨hc₁, z, hz, hzc⟩ := mem_sphericalPendulumTurningPointDomain_iff.1 hc
  obtain ⟨z₀, hz₀, hmin⟩ := (existsUnique_isMinOn_sphericalPendulumEffectivePotential hc₁).exists
  refine mem_sphericalPendulumRegularValues_iff_mem_image_and_ne.2
    ⟨(mk_mem_image_sphericalPendulumEnergyMomentumMap_iff_of_isMinOn hc₁ hz₀ hmin _).2
      ((hmin hz).trans hzc.le), fun h ↦ hc₁ (congrArg Prod.snd h),
      fun h ↦ hc₁ (congrArg Prod.snd h), fun ⟨_, hleast⟩ ↦ ?_⟩
  exact (hleast.2 ⟨z, hz, rfl⟩).not_gt hzc

/-- A value `(h, 0)` with `-1 < h` and `h ≠ 1` is a regular value of the energy–momentum map of the
spherical pendulum. -/
theorem mem_sphericalPendulumRegularValues_of_apply_one_eq_zero {c : Fin 2 → ℝ} (hc₁ : c 1 = 0)
    (hc₀ : -1 < c 0) (hc₀' : c 0 ≠ 1) : c ∈ sphericalPendulumRegularValues := by
  refine mem_sphericalPendulumRegularValues_iff_mem_image_and_ne.2
    ⟨?_, fun h ↦ hc₀.ne' (congrArg Prod.fst h), fun h ↦ hc₀' (congrArg Prod.fst h),
      fun h ↦ h.1 hc₁⟩
  rw [hc₁, mk_zero_mem_image_sphericalPendulumEnergyMomentumMap_iff]
  exact hc₀.le

/-- The focus–focus value `(1, 0)` is not a regular value. -/
theorem one_zero_notMem_sphericalPendulumRegularValues :
    ![(1 : ℝ), 0] ∉ sphericalPendulumRegularValues := fun h ↦
  (mem_sphericalPendulumRegularValues_iff_mem_image_and_ne.1 h).2.2.1 (by simp)

/-- **The regular values form a punctured star-convex set.** The set of regular values of the
energy–momentum map of the spherical pendulum, together with the focus–focus value `(1, 0)`, is
star-convex about `(1, 0)`. -/
theorem starConvex_insert_sphericalPendulumRegularValues :
    StarConvex ℝ ![1, 0] (insert ![1, 0] (sphericalPendulumRegularValues : Set (Fin 2 → ℝ))) := by
  intro c hc a b ha hb hab
  rcases hc with rfl | hc
  · rw [← add_smul, hab, one_smul]
    exact mem_insert _ _
  rcases hb.eq_or_lt with rfl | hb
  · rw [zero_smul, add_zero, (add_zero a).symm.trans hab, one_smul]
    exact mem_insert _ _
  refine mem_insert_of_mem _ ?_
  obtain rfl : a = 1 - b := by linarith
  -- The point `(1 - b) (1, 0) + b c = (1 - b + b h, b j)`.
  set q := (1 - b) • ![(1 : ℝ), 0] + b • c
  have hq₀ : q 0 = 1 - b + b * c 0 := by simp [q, Matrix.vecHead, Matrix.vecTail]
  have hq₁ : q 1 = b * c 1 := by simp [q, Matrix.vecHead, Matrix.vecTail]
  rcases eq_or_ne (c 1) 0 with hc₁ | hc₁
  · -- On the axis, `h > -1` and `h ≠ 1`, so `1 - b + b h > -1`.
    obtain ⟨himg, hne, -, -⟩ := mem_sphericalPendulumRegularValues_iff_mem_image_and_ne.1 hc
    rw [hc₁, mk_zero_mem_image_sphericalPendulumEnergyMomentumMap_iff] at himg
    have hc₀ : -1 < c 0 := himg.lt_of_ne fun h ↦ hne (by rw [← h, hc₁])
    rcases eq_or_ne (q 0) 1 with hq | hq
    · -- If the point is `(1, 0)` itself, `c` was `(1, 0)`, which is not regular.
      have : c 0 = 1 := by
        have : b * (c 0 - 1) = 0 := by linarith
        linarith [(mul_eq_zero.1 this).resolve_left hb.ne']
      exact absurd (by rw [this, hc₁])
        (mem_sphericalPendulumRegularValues_iff_mem_image_and_ne.1 hc).2.2.1
    · exact mem_sphericalPendulumRegularValues_of_apply_one_eq_zero (by simp [hq₁, hc₁])
        (by rw [hq₀]; nlinarith) hq
  · -- Off the axis, if `V_j(z) < h` then `V_{b j}(z) < 1 - b + b h`.
    obtain ⟨-, z, hz, hzc⟩ := mem_sphericalPendulumTurningPointDomain_iff.1
      (mem_sphericalPendulumTurningPointDomain_of_mem_sphericalPendulumRegularValues hc hc₁)
    refine mem_sphericalPendulumRegularValues_of_mem_sphericalPendulumTurningPointDomain
      (mem_sphericalPendulumTurningPointDomain_iff.2
        ⟨by rw [hq₁]; exact mul_ne_zero hb.ne' hc₁, z, hz, ?_⟩)
    simp only [sphericalPendulumEffectivePotential_def, hq₀, hq₁] at hzc ⊢
    have h1z : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    set A := c 1 ^ 2 / (2 * (1 - z ^ 2))
    have hA : 0 ≤ A := by positivity
    have hA' : (b * c 1) ^ 2 / (2 * (1 - z ^ 2)) = b ^ 2 * A := by
      simp only [A]
      ring
    rw [hA']
    nlinarith [hz.2, mul_nonneg ha hA, mul_nonneg (mul_nonneg ha hb.le) hA]

/-- **Circles of radius at most one about `(1, 0)` consist of regular values.** -/
theorem mem_sphericalPendulumRegularValues_circle {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (t : ℝ) :
    ![1 + r * Real.cos t, r * Real.sin t] ∈ sphericalPendulumRegularValues := by
  rcases eq_or_ne (Real.sin t) 0 with hs | hs
  · -- On the axis the point is `(1 ± r, 0)`.
    have hc : Real.cos t = 1 ∨ Real.cos t = -1 := by
      have := Real.sin_sq_add_cos_sq t
      rw [hs] at this
      exact sq_eq_one_iff.1 (by linarith)
    refine mem_sphericalPendulumRegularValues_of_apply_one_eq_zero (by simp [hs]) ?_ ?_ <;>
      rcases hc with hc | hc <;> simp [hc] <;> linarith
  · exact mem_sphericalPendulumRegularValues_of_mem_sphericalPendulumTurningPointDomain
      (by simpa using mem_sphericalPendulumTurningPointDomain_of_le_one hr hr₁ hs)

/-- **The spherical pendulum is a Lagrangian torus fibration over every open set of regular
values.** Let `U` be an open set of regular values in the image of the energy–momentum map `![H, J]`
of the spherical pendulum, for instance the set `sphericalPendulumRegularValues` of all of them.
Restricted to the open subset of the phase space lying over `U`, the map `![H, J]` is a regular
Lagrangian torus fibration onto `U` for the restriction of the symplectic form: a proper submersion
with connected Lagrangian fibres. -/
theorem isLagrangianTorusFibration_sphericalPendulumEnergyMomentumMapVec
    {U : Opens (Fin 2 → ℝ)} (hU : U ≤ sphericalPendulumRegularValues) :
    (isSymplectic_sphericalPendulumSymplecticForm.isNondegenerate.mpullback_subtype_val
      (U.comap ⟨_, isIntegrableSystem_sphericalPendulumEnergyMomentumMapVec.contMDiff.continuous⟩)
      ).IsLagrangianTorusFibration 𝓘(ℝ, Fin 2 → ℝ)
      fun x ↦ (⟨sphericalPendulumEnergyMomentumMapVec x, x.property⟩ : U) := by
  refine isIntegrableSystem_sphericalPendulumEnergyMomentumMapVec
    |>.isLagrangianTorusFibration_restrictPreimage
      isSymplectic_sphericalPendulumSymplecticForm.isNondegenerate U
      (fun c hc ↦ (hU hc).2) (fun c hc ↦ ?_)
      (IsProperMap.restrictPreimage isProperMap_sphericalPendulumEnergyMomentumMapVec _)
  -- The inclusion of the phase space carries the fibre of `![H, J]` over `c` onto the fibre of
  -- `(H, J)` over `(c 0, c 1)`, which is connected.
  obtain ⟨x, rfl⟩ := (hU hc).1
  have hfib : sphericalPendulumEnergyMomentumMapVec ⁻¹' {sphericalPendulumEnergyMomentumMapVec x} =
      Subtype.val ⁻¹'
        (sphericalPendulumEnergyMomentumMap ⁻¹' {sphericalPendulumEnergyMomentumMap x}) := by
    ext y
    simp [sphericalPendulumEnergyMomentumMapVec_eq_iff, Prod.ext_iff]
  rw [← Topology.IsInducing.subtypeVal.isConnected_image, hfib, Subtype.image_preimage_coe]
  exact isConnected_sphericalPendulumPhaseSpace_inter_preimage_singleton
    (mem_image_of_mem _ x.property)

/-- **States above the curve of relative equilibria are regular.** If the value `(h, j)` of the
energy–momentum map `(H, J)` at a state `y` has `j ≠ 0` and lies strictly above the curve of
relative equilibria, that is `(h, j) ∈ sphericalPendulumTurningPointDomain`, then `y` is a regular
point of `![H, J]`. -/
theorem isRegularPoint_sphericalPendulumEnergyMomentumMapVec {h j : ℝ}
    (hc : (h, j) ∈ sphericalPendulumTurningPointDomain) {y : sphericalPendulumPhaseSpace}
    (hy : sphericalPendulumEnergyMomentumMap y = (h, j)) :
    IsRegularPoint 𝓘(ℝ, Fin 4 → ℝ) 𝓘(ℝ, Fin 2 → ℝ) sphericalPendulumEnergyMomentumMapVec y := by
  have hy' : sphericalPendulumEnergyMomentumMapVec y = ![h, j] :=
    (sphericalPendulumEnergyMomentumMapVec_eq_iff y _).2 (by simpa using hy)
  exact isRegularValue_iff.1 (mem_sphericalPendulumRegularValues_iff.1
    (mem_sphericalPendulumRegularValues_of_mem_sphericalPendulumTurningPointDomain
      (c := ![h, j]) (by simpa using hc))).2 y hy'

end TauCeti
