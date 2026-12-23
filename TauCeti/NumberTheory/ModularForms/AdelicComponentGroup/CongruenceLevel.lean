/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.LevelMap
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.PrincipalLevel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Determinant
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Rat

/-!
# The level spaces at the levels `K₀(N)` and `K₁(N)`

For `N ≥ 1` let `K(N) ≤ K₁(N) ≤ K₀(N)` be the congruence levels of `GL₂(𝔸_f)` over `ℚ`. The
component groups of `1` at these levels are the images of `Γ(N) ≤ Γ₁(N) ≤ Γ₀(N)`. The determinants
of `K₁(N)` and of `K₀(N)` fill `Ô^×`, so the level spaces `X_{K₁(N)}` and `X_{K₀(N)}` are the
quotients `Γ₁(N)\ℍ` and `Γ₀(N)\ℍ`. On the component of `1`, the change-of-level maps
`X_{K(N)} → X_{K₁(N)} → X_{K₀(N)}` are the natural maps `Γ(N)\ℍ → Γ₁(N)\ℍ → Γ₀(N)\ℍ`, `[z] ↦ [z]`.

## Main definitions

* `TauCeti.AdelicExamples.GL2.gamma0Homeomorph`: the homeomorphism `Γ₀(N)\ℍ ≃ X_{K₀(N)}`.
* `TauCeti.AdelicExamples.GL2.gamma1Homeomorph`: the homeomorphism `Γ₁(N)\ℍ ≃ X_{K₁(N)}`.
* `TauCeti.AdelicExamples.GL2.gammaMap`: the open embedding `Γ(N)\ℍ → X_{K(N)}` onto the component
  of `1`.

## Main results

* `TauCeti.AdelicExamples.GL2.componentGroupReal_level0`,
  `TauCeti.AdelicExamples.GL2.componentGroupReal_level1`: the component groups of `1` at the levels
  `K₀(N)` and `K₁(N)` are the images of `Γ₀(N)` and `Γ₁(N)`.
* `TauCeti.AdelicExamples.GL2.levelMap_gamma1Homeomorph`,
  `TauCeti.AdelicExamples.GL2.levelMap_gammaMap`: the change-of-level maps are the natural maps.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, Lemma 5.13,
  p. 57, and the maps `Sh_{K'} → Sh_K`, p. 58.
-/

public noncomputable section

open CongruenceSubgroup IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix MulAction Topology
open scoped MatrixGroups UpperHalfPlane

namespace TauCeti

namespace AdelicExamples.GL2

/-! ### The component groups -/

/-- For `U ≤ GL₂(Ô)`, the component group of `1` consists of the elements of `SL₂(ℤ)` whose
diagonal image lies in `U`. -/
theorem componentGroup_one_of_le_range_integralGL
    {U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))} (hU : U ≤ (integralGL ℚ (Fin 2)).range) :
    componentGroup U 1 =
      (U.comap ((GeneralLinearGroup.map (algebraMap ℤ (FiniteAdeleRing ℤ ℚ))).comp
        SpecialLinearGroup.toGL)).map (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℚ) := by
  have key (δ : SL(2, ℤ)) : SpecialLinearGroup.mapGL ℚ δ ∈ componentGroup U 1 ↔
      GeneralLinearGroup.map (algebraMap ℤ (FiniteAdeleRing ℤ ℚ)) δ.toGL ∈ U := by
    rw [mapGL_mem_componentGroup_iff, map_one, Subgroup.mem_map]
    simp
  refine le_antisymm (fun γ hγ ↦ ?_) ?_
  · have hK : GeneralLinearGroup.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)) γ ∈
        (integralGL ℚ (Fin 2) (R := ℤ)).range := hU (by simpa using (mem_componentGroup_iff.1 hγ).2)
    have hc : IsCompact ((integralGL ℚ (Fin 2) (R := ℤ)).range :
        Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))) := by
      have (v : HeightOneSpectrum ℤ) : Finite (ℤ ⧸ v.asIdeal) :=
        Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
      rw [← level0_top]
      exact isCompact_level0 ℚ ⊤
    obtain ⟨δ, rfl⟩ := mem_range_mapGL_of_det_eq_one (R := ℤ)
      (det_eq_one_of_mem_componentGroup hc (componentGroup_mono hU 1 hγ))
      fun i j ↦ by simpa using (mem_range_integralGL_iff.1 hK).1 i j
    exact ⟨δ, (key δ).1 hγ, rfl⟩
  · rintro _ ⟨δ, hδ, rfl⟩
    exact (key δ).2 hδ

variable (N : ℕ) [NeZero N]

/-- **The component group of `1` at level `K₀(N)`** is the image of `Γ₀(N)` in `GL₂(ℚ)`. -/
theorem componentGroup_level0 : componentGroup (level0 ℚ (Ideal.span {(N : ℤ)})) 1 =
    (Gamma0 N).map (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℚ) := by
  rw [componentGroup_one_of_le_range_integralGL ((level0_mono ℚ le_top).trans (level0_top ℚ).le)]
  congr 1
  ext γ
  exact map_algebraMap_mem_level0_iff_mem_Gamma0 γ

/-- **The component group of `1` at level `K₁(N)`** is the image of `Γ₁(N)` in `GL₂(ℚ)`. -/
theorem componentGroup_level1 : componentGroup (level1 ℚ (Ideal.span {(N : ℤ)})) 1 =
    (Gamma1 N).map (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℚ) := by
  rw [componentGroup_one_of_le_range_integralGL ((level1_mono ℚ le_top).trans (level1_top ℚ).le)]
  congr 1
  ext γ
  exact map_algebraMap_mem_level1_iff_mem_Gamma1 γ

/-- The image in `GL₂(ℝ)` of the component group of `1` at level `K₀(N)` is that of `Γ₀(N)`. -/
theorem componentGroupReal_level0 : componentGroupReal (level0 ℚ (Ideal.span {(N : ℤ)})) 1 =
    (Gamma0 N).map (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ) := by
  rw [componentGroupReal_def, componentGroup_level0, Subgroup.map_map,
    SpecialLinearGroup.map_comp_mapGL_int]

/-- The image in `GL₂(ℝ)` of the component group of `1` at level `K₁(N)` is that of `Γ₁(N)`. -/
theorem componentGroupReal_level1 : componentGroupReal (level1 ℚ (Ideal.span {(N : ℤ)})) 1 =
    (Gamma1 N).map (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ) := by
  rw [componentGroupReal_def, componentGroup_level1, Subgroup.map_map,
    SpecialLinearGroup.map_comp_mapGL_int]

/-! ### Quotients by subgroups of `SL₂(ℤ)` as components -/

section ComponentHomeomorph

variable {U : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))} {g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)}
  {Γ : Subgroup SL(2, ℤ)}

/-- If the component group `Γ_{g,U}` is the image of the subgroup `Γ` of `SL₂(ℤ)`, then `Γ\ℍ` is
the component `Γ_{g,U}\ℍ`. -/
def quotientComponentHomeomorph (h : componentGroupReal U g =
    Γ.map (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ)) :
    orbitRel.Quotient Γ ℍ ≃ₜ orbitRel.Quotient (componentGroupReal U g) ℍ :=
  Homeomorph.Quotient.congr (.refl ℍ) fun z w ↦ by
    simp only [Homeomorph.refl_apply, id, orbitRel_apply, mem_orbit_iff, Subtype.exists,
      Subgroup.mk_smul, h, Subgroup.mem_map, exists_prop, exists_exists_and_eq_and]
    -- `SL₂(ℤ)` acts on `ℍ` through `GL₂(ℝ)`.
    exact Iff.rfl

/-- `quotientComponentHomeomorph` sends the orbit of `z` to the orbit of `z`. -/
@[simp]
theorem quotientComponentHomeomorph_mk (h : componentGroupReal U g =
    Γ.map (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ)) (z : ℍ) :
    quotientComponentHomeomorph h (Quotient.mk _ z) = Quotient.mk _ z :=
  (rfl)

end ComponentHomeomorph

private theorem span_natCast_ne_bot : Ideal.span {(N : ℤ)} ≠ ⊥ := by
  simp [NeZero.ne N]

/-- **`X_{K₀(N)}` is `Γ₀(N)\ℍ`**, through `[z] ↦ [(z, 1)]`. -/
def gamma0Homeomorph :
    orbitRel.Quotient (Gamma0 N) ℍ ≃ₜ LevelSpace (level0 ℚ (Ideal.span {(N : ℤ)})) :=
  (quotientComponentHomeomorph (componentGroupReal_level0 N)).trans <|
    levelSpaceHomeomorph (isOpen_level0 ℚ (span_natCast_ne_bot N)) (map_det_level0 ..).ge 1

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
    levelSpaceHomeomorph (isOpen_level1 ℚ (span_natCast_ne_bot N)) (map_det_level1 ..).ge 1

/-- `gamma1Homeomorph` sends the orbit of `z` to the class of `(z, 1)`. -/
@[simp]
theorem gamma1Homeomorph_mk (z : ℍ) :
    gamma1Homeomorph N (Quotient.mk _ z) = Quotient.mk _ (z, 1) := by
  rw [gamma1Homeomorph, Homeomorph.trans_apply, quotientComponentHomeomorph_mk,
    levelSpaceHomeomorph_mk]

/-- The map `Γ(N)\ℍ → X_{K(N)}`, `[z] ↦ [(z, 1)]`, onto the component of `1`. -/
def gammaMap :
    orbitRel.Quotient (Gamma N) ℍ → LevelSpace (principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)})) :=
  componentMap _ 1 ∘ quotientComponentHomeomorph (componentGroupReal_principalLevel N (one_mem _))

/-- `gammaMap` sends the orbit of `z` to the class of `(z, 1)`. -/
@[simp]
theorem gammaMap_mk (z : ℍ) : gammaMap N (Quotient.mk _ z) = Quotient.mk _ (z, 1) := by
  rw [gammaMap, Function.comp_apply, quotientComponentHomeomorph_mk, componentMap_mk]

/-- `Γ(N)\ℍ` is an open subspace of `X_{K(N)}`. -/
theorem isOpenEmbedding_gammaMap : IsOpenEmbedding (gammaMap N) :=
  (isOpenEmbedding_componentMap (isOpen_principalLevel ℚ (Fin 2) (span_natCast_ne_bot N)) 1).comp
    (quotientComponentHomeomorph _).isOpenEmbedding

/-! ### The change-of-level maps -/

/-- **The change-of-level map `X_{K₁(N)} → X_{K₀(N)}` is the natural map `Γ₁(N)\ℍ → Γ₀(N)\ℍ`.** -/
theorem levelMap_gamma1Homeomorph (x : orbitRel.Quotient (Gamma1 N) ℍ) :
    levelMap (level1_le_level0 ℚ _) (gamma1Homeomorph N x) =
      gamma0Homeomorph N (Setoid.map_of_le
        (MulAction.orbitRel_le_of_subgroup_le (X := ℍ) (Gamma1_le_Gamma0 N)) x) := by
  induction x using Quotient.inductionOn with | _ z
  rw [gamma1Homeomorph_mk, levelMap_mk]
  exact (gamma0Homeomorph_mk N z).symm

/-- **The change-of-level map `X_{K(N)} → X_{K₁(N)}` is the natural map `Γ(N)\ℍ → Γ₁(N)\ℍ` on the
component of `1`.** -/
theorem levelMap_gammaMap (x : orbitRel.Quotient (Gamma N) ℍ) :
    levelMap (principalLevel_le_level1 ℚ _) (gammaMap N x) =
      gamma1Homeomorph N (Setoid.map_of_le
        (MulAction.orbitRel_le_of_subgroup_le (X := ℍ) (Gamma_le_Gamma1 N)) x) := by
  induction x using Quotient.inductionOn with | _ z
  rw [gammaMap_mk, levelMap_mk]
  exact (gamma1Homeomorph_mk N z).symm

end AdelicExamples.GL2

end TauCeti
