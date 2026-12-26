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
import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.Level.Congruence
import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup.PrincipalLevel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Determinant

/-!
# Checks for the adelic quotients for `GL₂` over `ℚ`

These are checks of the decomposition of the level space `X_U = GL₂(ℚ)^+\(ℍ × GL₂(𝔸_f)/U)`
(`TauCeti.AdelicExamples.GL2.LevelSpace`) into quotients of the upper half-plane.

* For `U = GL₂(Ô)`, `X_U` is `SL₂(ℤ)\ℍ`.
* For `U = K(N)`, `X_U` is a disjoint union of copies of `Γ(N)\ℍ`, indexed by the components.
* For `U = K(3)` there are two components.
* The change-of-level map `X_{K(3)} → X_{K₁(3)}` is not injective, since `X_{K₁(3)}` is connected.
* The change-of-level map `X_{K(3)} → X_{K₁(3)}` is holomorphic.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix MulAction
open TauCeti.AdelicExamples.GL2
open scoped Manifold MatrixGroups UpperHalfPlane

namespace TauCeti.Examples.AdelicLevelSpace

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

/-- For `U = K(N)` the level space is a disjoint union of copies of `Γ(N)\ℍ` indexed by the
components, through `[z] ↦ [(z, rep c)]` for representatives `rep c` in `GL₂(Ô)`. -/
theorem exists_homeomorph_levelSpace_principalLevel (N : ℕ) [NeZero N] :
    ∃ rep : Components (principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)})) →
        GL (Fin 2) (FiniteAdeleRing ℤ ℚ),
      (∀ c, rep c ∈ (integralGL ℚ (Fin 2) (R := ℤ)).range) ∧
      (∀ c, DoubleCoset.mk glPosRat _ (rep c) = c) ∧
      ∃ e : (Σ _ : Components (principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)})),
          orbitRel.Quotient ((CongruenceSubgroup.Gamma N).map
            (SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ)) ℍ) ≃ₜ
          LevelSpace (principalLevel ℚ (Fin 2) (Ideal.span {(N : ℤ)})),
        ∀ c (z : ℍ), e ⟨c, Quotient.mk _ z⟩ = Quotient.mk (levelSetoid _) (z, rep c) := by
  choose rep hrep hrep' using exists_mem_range_integralGL_mk_eq N
  exact ⟨rep, hrep, hrep', exists_componentHomeomorph
    (isOpen_principalLevel ℚ (Fin 2)
      (Ideal.span_singleton_natCast_ne_bot (NeZero.ne N))) rep hrep'
      fun c ↦ componentGroupReal_principalLevel N (hrep c)⟩

/-- At level `K(3)` there are two components. -/
theorem card_components_principalLevel_three :
    Nat.card (Components (principalLevel ℚ (Fin 2) (Ideal.span {((3 : ℕ) : ℤ)}))) = 2 :=
  card_components_principalLevel 3

/-- The change-of-level map `X_{K(3)} → X_{K₁(3)}` is not injective: the source has two components
and the target is connected, being `Γ₁(3)\ℍ`. -/
theorem not_injective_levelMap_principalLevel_three :
    ¬ Function.Injective
      (levelMap (principalLevel_le_level1 ℚ (Ideal.span {((3 : ℕ) : ℤ)}))) := by
  intro hinj
  have hq := isOpenQuotientMap_levelMap (principalLevel_le_level1 ℚ (Ideal.span {((3 : ℕ) : ℤ)}))
  let e := (isHomeomorph_iff_isQuotientMap_injective.2 ⟨hq.isQuotientMap, hinj⟩).homeomorph
  obtain ⟨_, _, _, e', _⟩ := exists_homeomorph_levelSpace_principalLevel 3
  have h := ((e'.trans e).trans (gamma1Homeomorph 3).symm).connectedSpace_iff.2 inferInstance
  obtain ⟨c, d, hcd, -⟩ := Nat.card_eq_two_iff.1 card_components_principalLevel_three
  -- The component of `c` is open and closed, so it is the whole of the connected space.
  obtain ⟨x, hx⟩ := h.isPreconnected_univ.subset_isClopen isClopen_range_sigmaMk
    ⟨⟨c, Quotient.mk _ UpperHalfPlane.I⟩, trivial, _, rfl⟩
    (Set.mem_univ ⟨d, Quotient.mk _ UpperHalfPlane.I⟩)
  exact hcd (congrArg Sigma.fst hx)

/-- The change-of-level map `X_{K(3)} → X_{K₁(3)}` is holomorphic for the complex structures of the
level spaces. -/
theorem mdifferentiable_levelMap_principalLevel_three :
    letI := levelSpaceChartedSpace (isCompact_principalLevel ℚ (Fin 2) (Ideal.span {((3 : ℕ) : ℤ)}))
      (isOpen_principalLevel ℚ (Fin 2) (Ideal.span_singleton_natCast_ne_bot three_ne_zero))
    letI := levelSpaceChartedSpace (isCompact_level1 ℚ (Ideal.span {((3 : ℕ) : ℤ)}))
      (isOpen_level1 ℚ (Ideal.span_singleton_natCast_ne_bot three_ne_zero))
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (levelMap (principalLevel_le_level1 ℚ (Ideal.span {((3 : ℕ) : ℤ)}))) :=
  mdifferentiable_levelMap (isCompact_level1 ℚ _)
    (isOpen_principalLevel ℚ (Fin 2) (Ideal.span_singleton_natCast_ne_bot three_ne_zero)) _

end TauCeti.Examples.AdelicLevelSpace
