/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.CauchyRiemann
import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Generalized.Index

/-!
# Example: the linearized index of the identity of the Riemann sphere

The identity of `OnePoint ℂ` is a pseudoholomorphic curve without critical points in a surface, so
its linearized operator has index `3 χ(S²) + 2 Z(du) = 3 · 2 + 0 = 6`. This is the value
`m χ + 2 c₁ = 1 · 2 + 2 · 2` of the closed index formula with `c₁(TS²)[S²] = 2`, and the real
dimension of the space of holomorphic vector fields on the sphere. A formula with `c₁` in place of
`2 c₁` would give `4`.
-/

open Bundle Module MeasureTheory TauCeti TauCeti.SmoothAlmostComplexStructure
open scoped Manifold ContDiff ENNReal TauCeti.ComplexManifold

-- The linearized operator of the identity of the Riemann sphere has index `6`,
-- for every model fibre `G` of the complex line bundle `T(OnePoint ℂ)`, such as `ℂ`.
example (G : Type) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ ℂ = 2 * finrank ℂ G)]
    (A : FiniteBundleAtlas ℂ (OnePoint ℂ) G
      ((ofComplexManifold ℂ (OnePoint ℂ)).pullbackComplexStructure
        (ContMDiffMap.id : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℂ), OnePoint ℂ⟯)).Fiber)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) :
    let hid := isPseudoholomorphic_id (ofComplexManifold ℂ (OnePoint ℂ))
    letI := VectorBundle.restrictScalars ℝ ℂ G
      ((ofComplexManifold ℂ (OnePoint ℂ)).pullbackComplexStructure
        (ContMDiffMap.id : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℂ), OnePoint ℂ⟯)).Fiber
    letI : AddCommGroup (zeroOneSobolevSections A volume p 0) := Submodule.addCommGroup _
    ((isRealCauchyRiemannOperator_linearizedCauchyRiemannOperator
        ContMDiffMap.id _ G hid).sobolevL A
        (contMDiffCovariantDerivativeOn_linearizedCauchyRiemannOperator
          ContMDiffMap.id _ G hid) volume p).index = 6 := by
  intro hid
  have hne : ∃ x₁ x₂ : OnePoint ℂ,
      (ContMDiffMap.id : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℂ), OnePoint ℂ⟯) x₁ ≠
        (ContMDiffMap.id : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℂ), OnePoint ℂ⟯) x₂ :=
    exists_pair_ne (OnePoint ℂ)
  have hZ : totalCriticalPointOrder 𝓘(ℝ, ℂ)
      (ContMDiffMap.id : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℂ), OnePoint ℂ⟯) = 0 :=
    (totalCriticalPointOrder_eq_zero_iff (ContMDiffMap.contMDiff _) hid hne).2 fun x ↦ by
      rw [show ⇑(ContMDiffMap.id : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℂ), OnePoint ℂ⟯) = id from rfl,
        mfderiv_id]
      exact Function.injective_id
  refine (index_sobolevL_linearizedCauchyRiemannOperator_of_finrank_eq_two hid hne G
    Complex.finrank_real_complex A hp hp_top).trans ?_
  rw [hZ, eulerChar_onePoint, Complex.finrank_real_complex]
  norm_num
