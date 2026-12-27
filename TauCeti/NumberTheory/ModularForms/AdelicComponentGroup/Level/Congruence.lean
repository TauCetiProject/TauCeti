/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.Level.RiemannSurface
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel
public import TauCeti.RingTheory.Ideal.Span.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.PrincipalLevel
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Adelic
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Determinant

/-!
# The level spaces at the levels `K₀(N)` and `K₁(N)`

Let `K(N) ≤ K₁(N) ≤ K₀(N)` be the congruence levels of `GL₂(𝔸_f)` over `ℚ`. The component groups
of `1` at these levels are the images of `Γ(N) ≤ Γ₁(N) ≤ Γ₀(N)`. For `N ≥ 1` the determinants of
`K₁(N)` and of `K₀(N)` fill `Ô^×`, so the level spaces `X_{K₁(N)}` and `X_{K₀(N)}` are the quotients
`Γ₁(N)\ℍ` and `Γ₀(N)\ℍ`, also as Riemann surfaces. On the component of `1`, the change-of-level maps
`X_{K(N)} → X_{K₁(N)} → X_{K₀(N)}` are the natural maps `Γ(N)\ℍ → Γ₁(N)\ℍ → Γ₀(N)\ℍ`, `[z] ↦ [z]`.

## Main definitions

* `TauCeti.AdelicExamples.GL2.gamma0Homeomorph`: the homeomorphism `Γ₀(N)\ℍ ≃ X_{K₀(N)}`.
* `TauCeti.AdelicExamples.GL2.gamma1Homeomorph`: the homeomorphism `Γ₁(N)\ℍ ≃ X_{K₁(N)}`.
* `TauCeti.AdelicExamples.GL2.gamma0Biholomorph`, `TauCeti.AdelicExamples.GL2.gamma1Biholomorph`:
  the same maps as biholomorphisms, on the quotients by the images of the groups in `PSL₂(ℝ)`.
* `TauCeti.AdelicExamples.GL2.gammaMap`: the map `Γ(N)\ℍ → X_{K(N)}` onto the component of `1`, an
  open embedding for `N ≥ 1`.

## Main results

* `TauCeti.AdelicExamples.GL2.componentGroupReal_level0`,
  `TauCeti.AdelicExamples.GL2.componentGroupReal_level1`: the component groups of `1` at the levels
  `K₀(N)` and `K₁(N)` are the images of `Γ₀(N)` and `Γ₁(N)`.
* `TauCeti.AdelicExamples.GL2.componentGroupPSL_level0`,
  `TauCeti.AdelicExamples.GL2.componentGroupPSL_level1`,
  `TauCeti.AdelicExamples.GL2.componentGroupPSL_principalLevel`: the same for the images of the
  component groups in `PSL₂(ℝ)`.
* `TauCeti.AdelicExamples.GL2.levelMap_gamma1Homeomorph`,
  `TauCeti.AdelicExamples.GL2.levelMap_gammaMap`: the change-of-level maps are the natural maps.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Lemma 5.13,
  p. 57, and the maps `Sh_{K'} → Sh_K`, p. 58.
-/

public noncomputable section

open CongruenceSubgroup IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix MulAction Topology
open scoped ContDiff Manifold MatrixGroups UpperHalfPlane

namespace TauCeti

namespace AdelicExamples.GL2

/-! ### The component groups -/

variable (N : ℕ)

/-- **The component group of `1` at level `K₀(N)`** is the image of `Γ₀(N)` in `GL₂(ℚ)`. -/
theorem componentGroup_level0 : componentGroup (level0 ℚ (Ideal.span {(N : ℤ)})) 1 =
    (Gamma0 N).map (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℚ) :=
  componentGroup_one_of_le_range_integralGL ((level0_mono ℚ le_top).trans (level0_top ℚ).le)
    map_algebraMap_mem_level0_iff_mem_Gamma0

/-- **The component group of `1` at level `K₁(N)`** is the image of `Γ₁(N)` in `GL₂(ℚ)`. -/
theorem componentGroup_level1 : componentGroup (level1 ℚ (Ideal.span {(N : ℤ)})) 1 =
    (Gamma1 N).map (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℚ) :=
  componentGroup_one_of_le_range_integralGL ((level1_mono ℚ le_top).trans (level1_top ℚ).le)
    map_algebraMap_mem_level1_iff_mem_Gamma1

/-- The image in `GL₂(ℝ)` of the component group of `1` at level `K₀(N)` is that of `Γ₀(N)`. -/
theorem componentGroupReal_level0 : componentGroupReal (level0 ℚ (Ideal.span {(N : ℤ)})) 1 =
    (Gamma0 N).map (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ) :=
  componentGroupReal_eq_map_mapGL (componentGroup_level0 N)

/-- The image in `GL₂(ℝ)` of the component group of `1` at level `K₁(N)` is that of `Γ₁(N)`. -/
theorem componentGroupReal_level1 : componentGroupReal (level1 ℚ (Ideal.span {(N : ℤ)})) 1 =
    (Gamma1 N).map (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ) :=
  componentGroupReal_eq_map_mapGL (componentGroup_level1 N)

/-- The map `Γ(N)\ℍ → X_{K(N)}`, `[z] ↦ [(z, 1)]`, onto the component of `1`. -/
def gammaMap :
    orbitRel.Quotient (Gamma N) ℍ → LevelSpace (principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)})) :=
  componentMap _ 1 ∘ quotientComponentHomeomorph (componentGroupReal_principalLevel N (one_mem _))

/-- `gammaMap` sends the orbit of `z` to the class of `(z, 1)`. -/
@[simp]
theorem gammaMap_mk (z : ℍ) : gammaMap N (Quotient.mk _ z) = Quotient.mk _ (z, 1) := by
  rw [gammaMap, Function.comp_apply, quotientComponentHomeomorph_mk, componentMap_mk]

variable [NeZero N]

/-- **`X_{K₀(N)}` is `Γ₀(N)\ℍ`**, through `[z] ↦ [(z, 1)]`. -/
def gamma0Homeomorph :
    orbitRel.Quotient (Gamma0 N) ℍ ≃ₜ LevelSpace (level0 ℚ (Ideal.span {(N : ℤ)})) :=
  (quotientComponentHomeomorph (componentGroupReal_level0 N)).trans <|
    levelSpaceHomeomorph (isOpen_level0 ℚ (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N)))
      (map_det_level0 ..).ge 1

/-- `gamma0Homeomorph` sends the orbit of `z` to the class of `(z, 1)`. -/
@[simp]
theorem gamma0Homeomorph_mk (z : ℍ) :
    gamma0Homeomorph N (Quotient.mk _ z) = Quotient.mk _ (z, 1) := by
  rw [gamma0Homeomorph, Homeomorph.trans_apply, quotientComponentHomeomorph_mk,
    levelSpaceHomeomorph_mk]

/-- **`X_{K₁(N)}` is `Γ₁(N)\ℍ`**, through `[z] ↦ [(z, 1)]`. -/
def gamma1Homeomorph :
    orbitRel.Quotient (Gamma1 N) ℍ ≃ₜ LevelSpace (level1 ℚ (Ideal.span {(N : ℤ)})) :=
  (quotientComponentHomeomorph (componentGroupReal_level1 N)).trans <|
    levelSpaceHomeomorph (isOpen_level1 ℚ (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N)))
      (map_det_level1 ..).ge 1

/-- `gamma1Homeomorph` sends the orbit of `z` to the class of `(z, 1)`. -/
@[simp]
theorem gamma1Homeomorph_mk (z : ℍ) :
    gamma1Homeomorph N (Quotient.mk _ z) = Quotient.mk _ (z, 1) := by
  rw [gamma1Homeomorph, Homeomorph.trans_apply, quotientComponentHomeomorph_mk,
    levelSpaceHomeomorph_mk]

/-- `Γ(N)\ℍ` is an open subspace of `X_{K(N)}`. -/
theorem isOpenEmbedding_gammaMap : IsOpenEmbedding (gammaMap N) :=
  (isOpenEmbedding_componentMap (isOpen_principalLevel ℚ (Fin 2)
    (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N))) 1).comp
    (quotientComponentHomeomorph _).isOpenEmbedding

/-! ### The Riemann surfaces -/

omit [NeZero N] in
/-- The image in `PSL₂(ℝ)` of the component group of `1` at level `K₀(N)` is that of `Γ₀(N)`. -/
theorem componentGroupPSL_level0 : componentGroupPSL (level0 ℚ (Ideal.span {(N : ℤ)})) 1 =
    (Gamma0 N).map sl2zToPSL2R :=
  componentGroupPSL_eq_map_sl2zToPSL2R (componentGroup_level0 N)

omit [NeZero N] in
/-- The image in `PSL₂(ℝ)` of the component group of `1` at level `K₁(N)` is that of `Γ₁(N)`. -/
theorem componentGroupPSL_level1 : componentGroupPSL (level1 ℚ (Ideal.span {(N : ℤ)})) 1 =
    (Gamma1 N).map sl2zToPSL2R :=
  componentGroupPSL_eq_map_sl2zToPSL2R (componentGroup_level1 N)

omit [NeZero N] in
/-- The image in `PSL₂(ℝ)` of the component group of `1` at level `K(N)` is that of `Γ(N)`. So
for `N ≥ 1`, `[z] ↦ [(z, 1)]` is a local biholomorphism from the quotient of `ℍ` by this image to
`X_{K(N)}`, by `isLocalDiffeomorph_componentMapPSL`. -/
theorem componentGroupPSL_principalLevel :
    componentGroupPSL (principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)})) 1 =
      (Gamma N).map sl2zToPSL2R :=
  componentGroupPSL_eq_map_sl2zToPSL2R (componentGroup_principalLevel N (one_mem _))

/-- **`X_{K₀(N)}` is the Riemann surface `Γ₀(N)\ℍ`**, through `[z] ↦ [(z, 1)]`. The quotient of `ℍ`
is by the image of `Γ₀(N)` in `PSL₂(ℝ)`. -/
def gamma0Biholomorph :
    letI := levelSpaceChartedSpace (isCompact_level0 ℚ (Ideal.span {(N : ℤ)}))
      (isOpen_level0 ℚ (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N)))
    orbitRel.Quotient ((Gamma0 N).map sl2zToPSL2R) ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯
      LevelSpace (level0 ℚ (Ideal.span {(N : ℤ)})) :=
  levelSpaceBiholomorphOfEq _ _ (map_det_level0 ..).ge (componentGroupPSL_level0 N)

/-- `gamma0Biholomorph` sends the orbit of `z` to the class of `(z, 1)`. -/
@[simp]
theorem gamma0Biholomorph_mk (z : ℍ) :
    letI := levelSpaceChartedSpace (isCompact_level0 ℚ (Ideal.span {(N : ℤ)}))
      (isOpen_level0 ℚ (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N)))
    gamma0Biholomorph N (Quotient.mk _ z) = Quotient.mk _ (z, 1) :=
  levelSpaceBiholomorphOfEq_mk ..

/-- **`X_{K₁(N)}` is the Riemann surface `Γ₁(N)\ℍ`**, through `[z] ↦ [(z, 1)]`. The quotient of `ℍ`
is by the image of `Γ₁(N)` in `PSL₂(ℝ)`. -/
def gamma1Biholomorph :
    letI := levelSpaceChartedSpace (isCompact_level1 ℚ (Ideal.span {(N : ℤ)}))
      (isOpen_level1 ℚ (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N)))
    orbitRel.Quotient ((Gamma1 N).map sl2zToPSL2R) ℍ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯
      LevelSpace (level1 ℚ (Ideal.span {(N : ℤ)})) :=
  levelSpaceBiholomorphOfEq _ _ (map_det_level1 ..).ge (componentGroupPSL_level1 N)

/-- `gamma1Biholomorph` sends the orbit of `z` to the class of `(z, 1)`. -/
@[simp]
theorem gamma1Biholomorph_mk (z : ℍ) :
    letI := levelSpaceChartedSpace (isCompact_level1 ℚ (Ideal.span {(N : ℤ)}))
      (isOpen_level1 ℚ (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N)))
    gamma1Biholomorph N (Quotient.mk _ z) = Quotient.mk _ (z, 1) :=
  levelSpaceBiholomorphOfEq_mk ..

/-! ### The change-of-level maps -/

/-- **The change-of-level map `X_{K₁(N)} → X_{K₀(N)}` is the natural map `Γ₁(N)\ℍ → Γ₀(N)\ℍ`.** -/
theorem levelMap_gamma1Homeomorph (x : orbitRel.Quotient (Gamma1 N) ℍ) :
    levelMap (level1_le_level0 ℚ _) (gamma1Homeomorph N x) =
      gamma0Homeomorph N (Setoid.map_of_le
        (MulAction.orbitRel_le_of_subgroup_le (X := ℍ) (Gamma1_le_Gamma0 N)) x) := by
  simpa only [gamma1Homeomorph, gamma0Homeomorph, Homeomorph.trans_apply,
    levelSpaceHomeomorph_apply] using levelMap_componentMap_quotientComponentHomeomorph
      (level1_le_level0 ℚ _) (Gamma1_le_Gamma0 N) (componentGroupReal_level1 N)
      (componentGroupReal_level0 N) x

/-- **The change-of-level map `X_{K(N)} → X_{K₁(N)}` is the natural map `Γ(N)\ℍ → Γ₁(N)\ℍ` on the
component of `1`.** -/
theorem levelMap_gammaMap (x : orbitRel.Quotient (Gamma N) ℍ) :
    levelMap (principalLevel_le_level1 ℚ _) (gammaMap N x) =
      gamma1Homeomorph N (Setoid.map_of_le
        (MulAction.orbitRel_le_of_subgroup_le (X := ℍ) (Gamma_le_Gamma1 N)) x) := by
  simpa only [gammaMap, gamma1Homeomorph, Function.comp_apply, Homeomorph.trans_apply,
    levelSpaceHomeomorph_apply] using levelMap_componentMap_quotientComponentHomeomorph
      (principalLevel_le_level1 ℚ _) (Gamma_le_Gamma1 N)
      (componentGroupReal_principalLevel N (one_mem _)) (componentGroupReal_level1 N) x

end AdelicExamples.GL2

end TauCeti
