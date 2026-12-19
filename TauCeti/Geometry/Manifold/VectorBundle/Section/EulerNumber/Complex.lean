/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Orientation
public import TauCeti.Geometry.Manifold.VectorBundle.Section.EulerNumber
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.LinearAlgebra.Orientation.Basic

/-!
# The Euler number of a complex bundle as a count of complex transverse zeros

Let `Y` be a compact complex manifold of complex dimension `r + 1`, with its canonical orientation
(`TauCeti.complexManifoldOrientation`), and `E → Y` a complex vector bundle of complex rank
`r + 1`, whose underlying real bundle carries the canonical complex orientation. For a section `s`
with finitely many zeros, each transverse, the Euler number `⟨e(E), [Y]⟩` is the signed count of
the zeros (`TauCeti.VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sign`): a zero
counts `+1` when the linearization `T_y Y → E_y` carries the orientation of `Y` to the complex
orientation of `E_y`, and `-1` otherwise.

If the linearization is complex linear, as at a zero of a holomorphic section, it is an
isomorphism of complex vector spaces, and a complex-linear isomorphism carries the canonical
orientation of its source to that of its target (`LinearEquiv.map_complexOrientation`). Since the
orientation of `Y` at `y`, read in the tangent space `T_y Y = G` of the model, is the canonical
orientation of `G` (`TauCeti.orientationAt_complexManifoldOrientation_eq_complexOrientation`),
every such zero counts `+1`, and the Euler number is the number of zeros
(`TauCeti.evalFundamentalClass_complexEulerClass_eq_card`). This is the positivity of complex
zero counts: no cancellation between zeros of opposite signs can occur.

## Main results

* `TauCeti.evalFundamentalClass_complexEulerClass_eq_card`: the Euler number of a complex vector
  bundle over a compact complex manifold is the number of zeros of a section whose zeros are all
  transverse, with complex-linear linearization.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §11 and §14 (the Euler class through the zeros of a section, and the canonical
  orientation of a complex vector bundle).
-/

public section

noncomputable section

open Bundle Module
open scoped Manifold

namespace TauCeti

open scoped ComplexManifold

attribute [local instance] InnerProductSpace.complexToReal

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace G Y] [T2Space Y] [IsManifold 𝓘(ℂ, G) 1 Y]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]
  {E : Y → Type} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] [∀ y, Module ℂ (E y)]
  [∀ y, IsScalarTower ℝ ℂ (E y)] [∀ y, TopologicalSpace (E y)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle ℂ F E]

local instance : VectorBundle ℝ F E := VectorBundle.restrictScalars ℝ ℂ F E

/-- **The Euler number counts the complex transverse zeros of a section.** Let `Y` be a compact
complex manifold of complex dimension `r + 1`, with its canonical orientation, and `E → Y` a complex
vector bundle of complex rank `r + 1`. Let `s` be a continuous section with finitely many zeros, at
each of which `s` is differentiable with surjective and complex-linear linearization
`T_y Y → E_y`. Then the Euler class of `E`, evaluated on the fundamental class of `Y`, is the number
of zeros of `s`: every zero counts `+1`. -/
theorem evalFundamentalClass_complexEulerClass_eq_card [CompactSpace Y] {r : ℕ}
    (hG : finrank ℂ G = r + 1) (hF : finrank ℂ F = r + 1) {s : ∀ y, E y}
    (hs : Continuous fun y ↦ TotalSpace.mk' F y (s y))
    (hsd : ∀ y, s y = 0 →
      MDifferentiableAt 𝓘(ℝ, G) (𝓘(ℝ, G).prod 𝓘(ℝ, F)) (fun y ↦ TotalSpace.mk' F y (s y)) y)
    (hreg : ∀ y, s y = 0 →
      Function.Surjective (sectionLinearization (F := F) 𝓘(ℝ, G) id s y))
    (hJ : ∀ y, s y = 0 → ∀ v : G,
      sectionLinearization (F := F) 𝓘(ℝ, G) id s y (Complex.I • v) =
        Complex.I • sectionLinearization (F := F) 𝓘(ℝ, G) id s y v)
    (hZ : {y | s y = 0}.Finite) :
    ((((complexManifoldOrientation G Y).reindex
        (finCongr (by rw [hG]; ring))).toHomologicalOrientation
          (by rw [finrank_real_of_complex, hG]; ring)).evalFundamentalClass
        (by rw [finrank_real_of_complex, hG]; ring) (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ContinuousMap.id Y) (complexEulerClass F E hF)).down = hZ.toFinset.card := by
  rw [complexEulerClass_def, VectorBundleOrientation.evalFundamentalClass_eulerClass_eq_sum_sign
      (by rw [finrank_real_of_complex, hG]; ring) _ _ _ hs hsd hreg hZ,
    Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
  refine Finset.sum_congr rfl fun y hy ↦ ite_eq_left ?_
  have hy0 : s y = 0 := hZ.mem_toFinset.1 hy
  have : FiniteDimensional ℝ F := Module.Finite.trans ℂ F
  have := VectorBundle.finiteDimensional ℂ F E y
  -- The linearization is a real isomorphism `T_y Y ≃ E_y`.
  obtain ⟨Λ, hΛ⟩ := exists_continuousLinearEquiv_eq_sectionLinearization_of_surjective
    (by rw [finrank_real_of_complex, finrank_real_eq_two_mul_finrank_complex, hG, hF])
    (hreg y hy0)
  -- The tangent space `T_y Y` is the model `G`, on which `Λ` commutes with `I`, so `Λ` is a
  -- complex-linear isomorphism `G ≃ E_y`.
  let u : G →ₗ[ℝ] E y :=
    { toFun := fun v ↦ Λ v
      map_add' := Λ.map_add
      map_smul' := Λ.map_smul }
  have hu (v : G) : u (Complex.I • v) = Complex.I • u v := by
    have h := hJ y hy0 v
    rw [← hΛ] at h
    exact h
  let Λℂ : G ≃ₗ[ℂ] E y := LinearEquiv.ofBijective (u.complexOfMapISmul hu)
    (by rw [LinearMap.coe_complexOfMapISmul]; exact Λ.bijective)
  have hres : Λℂ.restrictScalars ℝ = (Λ.toLinearEquiv : G ≃ₗ[ℝ] E y) :=
    LinearEquiv.ext fun v ↦ congrFun (LinearMap.coe_complexOfMapISmul u hu) v
  refine ⟨Λ, hΛ, ?_⟩
  -- A complex-linear isomorphism carries the complex orientation of `G`, which is that of `Y` at
  -- `y`, to the complex orientation of `E_y`.
  have key : Orientation.map (Fin (2 * r + 2)) (Λ.toLinearEquiv : G ≃ₗ[ℝ] E y)
      (Orientation.reindex ℝ G (finCongr (by rw [hG]; ring)) (complexOrientation G)) =
      Orientation.reindex ℝ (E y) (finCongr (by rw [← Λℂ.finrank_eq, hG]; ring))
        (complexOrientation (E y)) := by
    rw [← hres]
    exact (Orientation.map_reindex _ _ _).trans ((congrArg _ Λℂ.map_complexOrientation).trans
      (Orientation.reindex_finCongr_reindex_finCongr _ _ _))
  rw [Manifold.Orientation.orientationAt_reindex,
    orientationAt_complexManifoldOrientation_eq_complexOrientation,
    VectorBundleOrientation.reindex_apply, VectorBundleOrientation.complex_apply,
    Orientation.reindex_finCongr_reindex_finCongr]
  exact key

end TauCeti
