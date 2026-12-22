/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.LevelSpace
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.PrincipalLevel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Determinant

/-!
# Checks for the adelic quotients for `GL₂` over `ℚ`

These are checks of the decomposition of the level space `X_U = GL₂(ℚ)^+\(ℍ × GL₂(𝔸_f)/U)`
(`TauCeti.AdelicExamples.GL2.LevelSpace`) into quotients of the upper half-plane.

* For `U = GL₂(Ô)`, `X_U` is `SL₂(ℤ)\ℍ`.
* For `U = K₀(N)` and `U = K₁(N)` with `N ≠ 0`, there is a single component.
* For `U = K(N)`, `X_U` is a disjoint union of copies of `Γ(N)\ℍ`, indexed by the components.
* For `U = K(3)` there are two components.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix MulAction
open TauCeti.AdelicExamples.GL2
open scoped MatrixGroups UpperHalfPlane

namespace TauCeti.Examples.AdelicLevelSpace

/-- The image in `GL₂(ℝ)` of `Γ_{g,K(N)}`, for `g ∈ GL₂(Ô)`, is that of `Γ(N)`. -/
theorem componentGroupReal_principalLevel (N : ℕ) [NeZero N]
    {g : GL (Fin 2) (FiniteAdeleRing ℤ ℚ)} (hg : g ∈ (integralGL ℚ (Fin 2) (R := ℤ)).range) :
    componentGroupReal (principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)})) g =
      (CongruenceSubgroup.Gamma N).map (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ) := by
  rw [componentGroupReal_def, componentGroup_principalLevel N hg, Subgroup.map_map,
    SpecialLinearGroup.map_comp_mapGL_int]

/-- For `U = GL₂(Ô)` the level space is `SL₂(ℤ)\ℍ`, through `[z] ↦ [(z, 1)]`. -/
theorem exists_homeomorph_levelSpace_integralGL :
    ∃ e : orbitRel.Quotient (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range ℍ ≃ₜ
        LevelSpace (integralGL ℚ (Fin 2) (R := ℤ)).range,
      ∀ z : ℍ, e (Quotient.mk _ z) = Quotient.mk (levelSetoid _) (z, 1) := by
  have hU : IsOpen ((integralGL ℚ (Fin 2) (R := ℤ)).range :
      Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))) := by
    rw [← level0_top]
    exact isOpen_level0 ℚ top_ne_bot
  have hdet : integralUnits ℤ ℚ ≤
      (integralGL ℚ (Fin 2) (R := ℤ)).range.map GeneralLinearGroup.det := by
    rw [← level0_top, map_det_level0]
  have hΓ : componentGroupReal (integralGL ℚ (Fin 2) (R := ℤ)).range 1 =
      (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range := by
    have h := componentGroupReal_principalLevel 1 (one_mem _)
    simpa [CongruenceSubgroup.Gamma_one_top, principalLevel_top, ← MonoidHom.range_eq_map] using h
  rw [← hΓ]
  exact ⟨levelSpaceHomeomorph hU hdet 1, levelSpaceHomeomorph_mk hU hdet 1⟩

/-- At level `K₀(N)`, `N ≠ 0`, there is a single component. -/
theorem subsingleton_components_level0 {N : Ideal ℤ} (hN : N ≠ ⊥) :
    Subsingleton (Components (level0 ℚ N)) :=
  subsingleton_components (isOpen_level0 ℚ hN) (map_det_level0 ℚ N).ge

/-- At level `K₁(N)`, `N ≠ 0`, there is a single component. -/
theorem subsingleton_components_level1 {N : Ideal ℤ} (hN : N ≠ ⊥) :
    Subsingleton (Components (level1 ℚ N)) :=
  subsingleton_components (isOpen_level1 ℚ hN) (map_det_level1 ℚ N).ge

/-- For `U = K(N)` the level space is a disjoint union of copies of `Γ(N)\ℍ` indexed by the
components, through `[z] ↦ [(z, rep c)]` for representatives `rep c` in `GL₂(Ô)`. -/
theorem exists_homeomorph_levelSpace_principalLevel (N : ℕ) [NeZero N] :
    ∃ rep : Components (principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)})) →
        GL (Fin 2) (FiniteAdeleRing ℤ ℚ),
      (∀ c, rep c ∈ (integralGL ℚ (Fin 2) (R := ℤ)).range) ∧
      (∀ c, DoubleCoset.mk ratPos _ (rep c) = c) ∧
      ∃ e : (Σ _ : Components (principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)})),
          orbitRel.Quotient ((CongruenceSubgroup.Gamma N).map
            (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ)) ℍ) ≃ₜ
          LevelSpace (principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)})),
        ∀ c (z : ℍ), e ⟨c, Quotient.mk _ z⟩ = Quotient.mk (levelSetoid _) (z, rep c) := by
  choose rep hrep hrep' using exists_mem_range_integralGL_mk_eq N
  exact ⟨rep, hrep, hrep', exists_componentHomeomorph_of_eq
    (isOpen_principalLevel ℚ (Fin 2) (by simp [NeZero.ne N])) rep hrep'
      fun c ↦ componentGroupReal_principalLevel N (hrep c)⟩

/-- At level `K(3)` there are two components. -/
theorem card_components_principalLevel_three :
    Nat.card (Components (principalLevel ℚ (Fin 2) (Ideal.span {((3 : ℕ) : ℤ)}))) = 2 :=
  card_components_principalLevel 3

end TauCeti.Examples.AdelicLevelSpace
