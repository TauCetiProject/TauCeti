/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.EulerNumber.Complex
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass.PointIncidence

/-!
# The point insertion as a signed count of transverse incidence zeros

Let `D` be a complex line bundle over `X × Y`, such as a universal line over a space `X` times a
moduli space `Y` of solutions of an equation on `X`, with a continuous section `α`, and let
`x₀, …, x_r` be points of `X` in the path component of a point `x`. The point class of `Y` is
`μ = c₁(D_x)`, the first Chern class of the restriction of `D` to the slice `{x} × Y`, and the
point insertion of `r + 1` points into a moduli space of real dimension `2r + 2` is the evaluation
`⟨μ^(r + 1), [Y]⟩` of its cup power on the fundamental class. The parameters `y` whose section
`α(·, y)` passes through all the points are the zeros of the incidence section
`y ↦ (α(x₀, y), …, α(x_r, y))` of `D_{x₀} ⊕ ⋯ ⊕ D_{x_r}`, whose Euler class is `μ^(r + 1)`
(`TauCeti.complexEulerClass_pi_pullback_prodMk_const_eq_degreeTwoCupMultilinear`), so on a compact
moduli space the point insertion is the sum of the local indices of the incidence section
(`TauCeti.evalFundamentalClass_degreeTwoCupMultilinear_firstChernClass_eq_sum_sectionIndex`).

This file reads that sum through the linearization of the incidence section, the variation of the
values `α(xⱼ, y)` of the section at the points as the parameter `y` moves. On a smooth oriented
compact moduli space, if the incidence section is transverse to the zero section at each of its
finitely many zeros, its linearization `T_y Y → ⊕ⱼ D_{(xⱼ, y)}` is an isomorphism there, and

* the point insertion is the number of zeros at which the linearization carries the orientation
  of `Y` to the complex orientation of `⊕ⱼ D_{(xⱼ, y)}`, minus the number at which it reverses
  them (`TauCeti.evalFundamentalClass_degreeTwoCupMultilinear_firstChernClass_eq_sum_sign`);
* if `Y` is a complex manifold with its complex orientation and the linearization is complex
  linear at every zero, as for a holomorphic family of sections over a complex moduli space, every
  zero counts `+1` (`TauCeti.evalFundamentalClass_complexEulerClass_eq_card`), and the point
  insertion is the number of parameters whose section passes through all the points
  (`TauCeti.evalFundamentalClass_degreeTwoCupMultilinear_firstChernClass_eq_card`).

Transversality of the incidence section is a hypothesis here: regularity of the moduli space alone
does not make evaluation at fixed points transverse.

## Main results

* `TauCeti.evalFundamentalClass_degreeTwoCupMultilinear_firstChernClass_eq_sum_sign`: the point
  insertion is the signed count of the transverse zeros of the incidence section.
* `TauCeti.evalFundamentalClass_degreeTwoCupMultilinear_firstChernClass_eq_card`: on a complex
  moduli space, with complex-linear transverse linearizations, it is the number of zeros.

## References

* C. H. Taubes, *GR = SW: counting curves and connections*, J. Differential Geom. 52 (1999),
  453–609 (the point constraints and the count of the constrained moduli space).
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §§11, 14 (the Euler class through the zeros of a section, and the canonical
  orientation of a complex vector bundle).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold

namespace TauCeti

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]
  {D : X × Y → Type} [∀ p, AddCommGroup (D p)] [∀ p, Module ℝ (D p)] [∀ p, Module ℂ (D p)]
  [∀ p, IsScalarTower ℝ ℂ (D p)] [∀ p, TopologicalSpace (D p)] [TopologicalSpace (TotalSpace F D)]
  [FiberBundle F D] [VectorBundle ℂ F D]
  {r : ℕ} (xs : Fin (r + 1) → X)

/-- The underlying real vector bundle of the point-incidence bundle. -/
local instance : VectorBundle ℝ (Fin (r + 1) → F)
    (fun y ↦ ∀ j, (⇑((ContinuousMap.const Y (xs j)).prodMk (ContinuousMap.id Y)) *ᵖ D) y) :=
  VectorBundle.restrictScalars ℝ ℂ _ _

section Sign

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [ChartedSpace G Y] [T2Space Y] [IsManifold 𝓘(ℝ, G) 1 Y]

open Classical in
/-- **The point insertion is the signed count of transverse incidence zeros.** Let `Y` be a compact
boundaryless manifold of dimension `2r + 2` oriented by `oY`, `D` a complex line bundle over `X × Y`
with a continuous section `α`, and `x₀, …, x_r` points of `X` in the path component of a point `x`.
Suppose that only finitely many parameters `y` have `α(xⱼ, y) = 0` for every `j`, and that at each
of them the incidence section `y ↦ (α(x₀, y), …, α(x_r, y))` of `D_{x₀} ⊕ ⋯ ⊕ D_{x_r}` is
differentiable with surjective linearization. Then `⟨μ^(r + 1), [Y]⟩`, for the point class
`μ = c₁(D_x)`, is the number of these zeros at which the linearization carries the orientation of
`T_y Y` to the complex orientation of `⊕ⱼ D_{(xⱼ, y)}`, minus the number at which it reverses
them. -/
theorem evalFundamentalClass_degreeTwoCupMultilinear_firstChernClass_eq_sum_sign
    [CompactSpace Y] (oY : Manifold.Orientation 𝓘(ℝ, G) Y (Fin (2 * r + 2)))
    (hG : finrank ℝ G = 2 * r + 2) (hF : finrank ℂ F = 1) {x : X} (hxs : ∀ j, Joined (xs j) x)
    {α : ∀ p, D p} (hα : Continuous fun p ↦ TotalSpace.mk' F p (α p))
    (hsd : ∀ y, (∀ j, α (xs j, y) = 0) →
      MDifferentiableAt 𝓘(ℝ, G) (𝓘(ℝ, G).prod 𝓘(ℝ, Fin (r + 1) → F))
        (fun y ↦ TotalSpace.mk' (Fin (r + 1) → F)
          (E := fun y ↦ ∀ j, (⇑((ContinuousMap.const Y (xs j)).prodMk (ContinuousMap.id Y)) *ᵖ D) y)
          y (fun j ↦ α (xs j, y))) y)
    (hreg : ∀ y, (∀ j, α (xs j, y) = 0) → Function.Surjective
      (sectionLinearization (F := Fin (r + 1) → F) 𝓘(ℝ, G) id
        (E := fun y ↦ ∀ j, (⇑((ContinuousMap.const Y (xs j)).prodMk (ContinuousMap.id Y)) *ᵖ D) y)
        (fun y j ↦ α (xs j, y)) y))
    (hZ : {y | ∀ j, α (xs j, y) = 0}.Finite) :
    ((oY.toHomologicalOrientation hG).evalFundamentalClass hG (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ContinuousMap.id Y) ((TopCat.of Y).degreeTwoCupMultilinear r fun _ ↦
          firstChernClass F (⇑((ContinuousMap.const Y x).prodMk (ContinuousMap.id Y)) *ᵖ D))).down =
      ∑ y ∈ hZ.toFinset, if ∃ Λ : TangentSpace 𝓘(ℝ, G) y ≃L[ℝ]
            (∀ j, (⇑((ContinuousMap.const Y (xs j)).prodMk (ContinuousMap.id Y)) *ᵖ D) y),
          (Λ : TangentSpace 𝓘(ℝ, G) y →L[ℝ]
              (∀ j, (⇑((ContinuousMap.const Y (xs j)).prodMk (ContinuousMap.id Y)) *ᵖ D) y)) =
              sectionLinearization (F := Fin (r + 1) → F) 𝓘(ℝ, G) id
                (E := fun y ↦
                  ∀ j, (⇑((ContinuousMap.const Y (xs j)).prodMk (ContinuousMap.id Y)) *ᵖ D) y)
                (fun y j ↦ α (xs j, y)) y ∧
            (oY.orientationAt y).map _ Λ.toLinearEquiv =
              VectorBundleOrientation.reindex
                (finCongr (by simp [Module.finrank_pi_fintype, hF]; ring))
                (VectorBundleOrientation.complex (Fin (r + 1) → F) (fun y ↦
                  ∀ j, (⇑((ContinuousMap.const Y (xs j)).prodMk (ContinuousMap.id Y)) *ᵖ D) y)) y
        then 1 else -1 := by
  have h : finrank ℂ (Fin (r + 1) → F) = r + 1 := by simp [Module.finrank_pi_fintype, hF]
  rw [← complexEulerClass_pi_pullback_prodMk_const_eq_degreeTwoCupMultilinear hF h hxs,
    complexEulerClass_def,
    VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sign hG _ _ oY
      (continuous_totalSpaceMk_pi_pullback_prodMk_const hα) (fun y hy ↦ hsd y (funext_iff.1 hy))
      (fun y hy ↦ hreg y (funext_iff.1 hy)) (hZ.subset fun _ hy ↦ funext_iff.1 hy)]
  exact Finset.sum_congr (Set.Finite.toFinset_inj.2 (Set.ext fun _ ↦ funext_iff)) fun _ _ ↦ rfl

end Sign

section Complex

open scoped ComplexManifold

attribute [local instance] InnerProductSpace.complexToReal

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [ChartedSpace G Y] [T2Space Y] [IsManifold 𝓘(ℂ, G) 1 Y]

/-- **On a complex moduli space the point insertion counts the incidence zeros.** Let `Y` be a
compact complex manifold of complex dimension `r + 1`, with its complex orientation, `D` a complex
line bundle over `X × Y` with a continuous section `α`, and `x₀, …, x_r` points of `X` in the path
component of a point `x`. Suppose that only finitely many parameters `y` have `α(xⱼ, y) = 0` for
every `j`, and that at each of them the incidence section `y ↦ (α(x₀, y), …, α(x_r, y))` is
differentiable with surjective and complex-linear linearization `T_y Y → ⊕ⱼ D_{(xⱼ, y)}`. Then
`⟨μ^(r + 1), [Y]⟩`, for the point class `μ = c₁(D_x)`, is the number of these zeros: every
parameter whose section passes through all the points counts `+1`. -/
theorem evalFundamentalClass_degreeTwoCupMultilinear_firstChernClass_eq_card [CompactSpace Y]
    (hG : finrank ℂ G = r + 1) (hF : finrank ℂ F = 1) {x : X} (hxs : ∀ j, Joined (xs j) x)
    {α : ∀ p, D p} (hα : Continuous fun p ↦ TotalSpace.mk' F p (α p))
    (hsd : ∀ y, (∀ j, α (xs j, y) = 0) →
      MDifferentiableAt 𝓘(ℝ, G) (𝓘(ℝ, G).prod 𝓘(ℝ, Fin (r + 1) → F))
        (fun y ↦ TotalSpace.mk' (Fin (r + 1) → F)
          (E := fun y ↦ ∀ j, (⇑((ContinuousMap.const Y (xs j)).prodMk (ContinuousMap.id Y)) *ᵖ D) y)
          y (fun j ↦ α (xs j, y))) y)
    (hreg : ∀ y, (∀ j, α (xs j, y) = 0) → Function.Surjective
      (sectionLinearization (F := Fin (r + 1) → F) 𝓘(ℝ, G) id
        (E := fun y ↦ ∀ j, (⇑((ContinuousMap.const Y (xs j)).prodMk (ContinuousMap.id Y)) *ᵖ D) y)
        (fun y j ↦ α (xs j, y)) y))
    (hJ : ∀ y, (∀ j, α (xs j, y) = 0) → ∀ v : G,
      sectionLinearization (F := Fin (r + 1) → F) 𝓘(ℝ, G) id
          (E := fun y ↦ ∀ j, (⇑((ContinuousMap.const Y (xs j)).prodMk (ContinuousMap.id Y)) *ᵖ D) y)
          (fun y j ↦ α (xs j, y)) y (Complex.I • v) =
        Complex.I • sectionLinearization (F := Fin (r + 1) → F) 𝓘(ℝ, G) id
          (E := fun y ↦ ∀ j, (⇑((ContinuousMap.const Y (xs j)).prodMk (ContinuousMap.id Y)) *ᵖ D) y)
          (fun y j ↦ α (xs j, y)) y v)
    (hZ : {y | ∀ j, α (xs j, y) = 0}.Finite) :
    ((((complexManifoldOrientation G Y).reindex
        (finCongr (by rw [hG]; ring))).toHomologicalOrientation
          (by rw [finrank_real_of_complex, hG]; ring)).evalFundamentalClass
        (by rw [finrank_real_of_complex, hG]; ring) (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ContinuousMap.id Y) ((TopCat.of Y).degreeTwoCupMultilinear r fun _ ↦
          firstChernClass F (⇑((ContinuousMap.const Y x).prodMk (ContinuousMap.id Y)) *ᵖ D))).down =
      hZ.toFinset.card := by
  have h : finrank ℂ (Fin (r + 1) → F) = r + 1 := by simp [Module.finrank_pi_fintype, hF]
  rw [← complexEulerClass_pi_pullback_prodMk_const_eq_degreeTwoCupMultilinear hF h hxs,
    evalFundamentalClass_complexEulerClass_eq_card hG h
      (continuous_totalSpaceMk_pi_pullback_prodMk_const hα) (fun y hy ↦ hsd y (funext_iff.1 hy))
      (fun y hy ↦ hreg y (funext_iff.1 hy)) (fun y hy ↦ hJ y (funext_iff.1 hy))
      (hZ.subset fun _ hy ↦ funext_iff.1 hy)]
  exact congrArg (fun s : Finset Y ↦ (s.card : ℤ))
    (Set.Finite.toFinset_inj.2 (Set.ext fun _ ↦ funext_iff))

end Complex

end TauCeti
