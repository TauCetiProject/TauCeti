/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.MappingClassGroup.Annulus

/-!
# Relative homotopy classes of annulus diffeomorphisms

The twist number classifies boundary-fixing diffeomorphisms of the annulus up to homotopy
relative to the boundary. In particular every such diffeomorphism is homotopic to a unique
power of the standard twist. This is the homotopy step in the annulus calculation of Farb and
Margalit, *A Primer on Mapping Class Groups*, Proposition 2.4.

We lift angular displacement on the annulus itself, using the radial coordinate as homotopy
time. The endpoint formula `TauCeti.toAdd_annulusTwistNumber_eq` identifies the boundary
values of this lift. Linear interpolation then keeps both circles fixed, though it need
not give diffeomorphisms at intermediate times.
-/

public section

open Set unitInterval Multiplicative
open scoped Manifold ContDiff TauCeti.DiffeomorphWeakWhitney

namespace TauCeti

variable (f g : RelativeDiff ((𝓡∂ 1).prod 𝓘(ℝ)) Annulus ∞
  (((𝓡∂ 1).prod 𝓘(ℝ)).boundary Annulus))

/-- The angular displacement of a boundary-fixing diffeomorphism has a continuous real lift
on the annulus, zero on the inner circle and equal to its twist number on the outer circle. -/
theorem exists_annulus_displacementLift :
    ∃ ℓ : C(Annulus, ℝ), (∀ p : Annulus, (ℓ p : AddCircle (1 : ℝ)) = (f.val p).2 - p.2) ∧
      (∀ θ, ℓ (0, θ) = 0) ∧ ∀ θ, ℓ (1, θ) = ((annulusTwistNumber f).toAdd : ℝ) := by
  let D : C(Annulus, AddCircle (1 : ℝ)) := ⟨fun p ↦ (f.val p).2 - p.2, by fun_prop⟩
  have hD (θ : AddCircle (1 : ℝ)) : D (0, θ) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    simp [D]
  have hc := AddCircle.isCoveringMap_coe (1 : ℝ)
  let ℓ := hc.liftHomotopy D (.const _ 0) hD
  have hℓ (p : Annulus) : (ℓ p : AddCircle (1 : ℝ)) = (f.val p).2 - p.2 :=
    congr_fun (hc.liftHomotopy_lifts D (.const _ 0) hD) p
  have h0 (θ) : ℓ (0, θ) = 0 := hc.liftHomotopy_zero D (.const _ 0) hD θ
  refine ⟨ℓ, hℓ, h0, fun θ ↦ ?_⟩
  induction θ using QuotientAddGroup.induction_on with
  | H x =>
    rw [toAdd_annulusTwistNumber_eq f (θ := x) (ℓ := fun t ↦ ℓ (t, x) + x)
      (by fun_prop) (fun t ↦ by simp [hℓ]), h0, zero_add, add_sub_cancel_right]

/-- Two boundary-fixing diffeomorphisms of the annulus have equal twist number exactly when
they are homotopic relative to the boundary. -/
theorem annulusTwistNumber_eq_iff_homotopicRel :
    annulusTwistNumber f = annulusTwistNumber g ↔
      (ContinuousMap.ofClass f.val).HomotopicRel (ContinuousMap.ofClass g.val)
        (((𝓡∂ 1).prod 𝓘(ℝ)).boundary Annulus) := by
  refine ⟨fun h ↦ ?_, annulusTwistNumber_eq_of_homotopicRel⟩
  obtain ⟨u, hu, hu₀, hu₁⟩ := exists_annulus_displacementLift f
  obtain ⟨v, hv, hv₀, hv₁⟩ := exists_annulus_displacementLift g
  refine ⟨{
    toFun q := (Icc.convexComb (f.val q.2).1 (g.val q.2).1 q.1,
      (f.val q.2).2 + (((q.1 : ℝ) * (v q.2 - u q.2) : ℝ) : AddCircle (1 : ℝ)))
    continuous_toFun := by
      refine Continuous.prodMk ?_ (by fun_prop)
      exact Icc.continuous_convexComb_prod.comp
        (f := fun q : I × Annulus ↦ ((f.val q.2).1, (g.val q.2).1, q.1)) (by fun_prop)
    map_zero_left p := by simp
    map_one_left p := by
      simp [hu, hv, sub_sub_sub_cancel_right]
    prop' s p hp := by
      have he : v p = u p := by
        obtain ⟨t, θ⟩ := p
        rcases mem_boundary_annulus_iff.mp hp with rfl | rfl <;> simp [hu₀, hv₀, hu₁, hv₁, h]
      simp [he, RelativeDiff.apply_eq _ hp] }⟩

/-- Each boundary-fixing annulus diffeomorphism is homotopic relative to the boundary to
exactly one integer power of the twist by the radial coordinate. -/
theorem existsUnique_homotopicRel_annulusTwist_zpow :
    ∃! n : ℤ, (ContinuousMap.ofClass f.val).HomotopicRel
      (ContinuousMap.ofClass (annulusTwist (fun t : I ↦ (t : ℝ)) contMDiff_subtypeVal_Icc ^ n))
      (((𝓡∂ 1).prod 𝓘(ℝ)).boundary Annulus) := by
  let T : RelativeDiff ((𝓡∂ 1).prod 𝓘(ℝ)) Annulus ∞
      (((𝓡∂ 1).prod 𝓘(ℝ)).boundary Annulus) := ⟨_, annulusTwist_subtypeVal_mem_fixingSubgroup⟩
  have hT : annulusTwistNumber T = ofAdd 1 := by
    rw [← MappingClassGroup.annulusTwistNumber_mk, ← annulusDehnTwist_def]
    exact MappingClassGroup.annulusTwistNumber_annulusDehnTwist
  have hpow (n : ℤ) := (annulusTwistNumber_eq_iff_homotopicRel f (T ^ n)).symm
  simp only [Subgroup.coe_zpow, map_zpow, hT, ← ofAdd_zsmul, T] at hpow
  simp_rw [hpow]
  simpa [eq_comm] using ofAdd.bijective.existsUnique (annulusTwistNumber f)

end TauCeti
