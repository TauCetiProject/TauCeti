/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Plumbed.Sphere.Basic

/-!
# Gluing caps along equal maps of a plumbed sphere

Gluing cap classes along the seamed four-holed sphere of a map `u` of a plumbed four-punctured
sphere (`TauCeti.Floer.plumbedSphereHomLeft`, `TauCeti.Floer.plumbedSphereHomRight`) takes the
continuity of `u` and the convergence of its loops along the four ends as arguments, and the
seams through which the cap classes are moved depend on them. This file records that two equal maps
give the same glued cap class, whatever the proofs of these hypotheses, so that a map written in
two ways (for instance `u ∘ Φ` for a flow `Φ` that is the identity) can be compared.

## Main results

* `TauCeti.Floer.SphericalCapClass.glue₃_plumbedSphereHomLeft_congr`,
  `TauCeti.Floer.SphericalCapClass.glue₃_plumbedSphereHomRight_congr`: gluing caps along the
  seamed four-holed spheres of two equal maps of the plumbed sphere gives the same cap class.
-/

public section

noncomputable section

open Filter Set Topology AlgebraicTopology
  TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart)
open scoped unitInterval

namespace TauCeti.Floer

namespace SphericalCapClass

variable {X : Type} [TopologicalSpace X] {L : ℝ} (hL : 4 < L)
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ}
  {y₁ y₂ y₃ y : X} {γ₁ : Path y₁ y₁} {γ₂ : Path y₂ y₂} {γ₃ : Path y₃ y₃} {γ : Path y y}

/-- **Gluing caps along the seamed four-holed spheres of two equal maps of the sphere plumbed at
the input `0` gives the same cap**, whatever the proofs of the hypotheses on the maps. -/
theorem glue₃_plumbedSphereHomLeft_congr {v w : ℝ × ℝ → X} (h : v = w)
    (hv : ContinuousOn v {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1})
    (hvγ₁ : ∀ t : I, Tendsto (v ∘ realChart (zero.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hvγ₂ : ∀ t : I, Tendsto (v ∘ realChart (zero.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hvγ₃ : ∀ t : I, Tendsto (v ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hvγ : ∀ t : I, Tendsto (v ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hw : ContinuousOn w {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ zero.plumbingMap L 1})
    (hwγ₁ : ∀ t : I, Tendsto (w ∘ realChart (zero.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hwγ₂ : ∀ t : I, Tendsto (w ∘ realChart (zero.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hwγ₃ : ∀ t : I, Tendsto (w ∘ endChart one) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hwγ : ∀ t : I, Tendsto (w ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂)
    (q₃ : SphericalCapClass ω c γ₃) :
    glue₃ (plumbedSphereHomLeft hL hv hvγ₁ hvγ₂ hvγ₃ hvγ)
        (transport ((plumbedInsertedSeam hv (by decide) hL (by decide) hvγ₁).trans
          (plumbedNeckSeam hv (by decide) hL hvγ)) q₁)
        (transport ((plumbedInsertedSeam hv (by decide) hL (by decide) hvγ₂).trans
          (plumbedNeckSeam hv (by decide) hL hvγ)) q₂)
        (transport (plumbedReceivingSeam hv (by decide) hL (by decide) (by decide) hvγ₃ hvγ)
          q₃) =
      glue₃ (plumbedSphereHomLeft hL hw hwγ₁ hwγ₂ hwγ₃ hwγ)
        (transport ((plumbedInsertedSeam hw (by decide) hL (by decide) hwγ₁).trans
          (plumbedNeckSeam hw (by decide) hL hwγ)) q₁)
        (transport ((plumbedInsertedSeam hw (by decide) hL (by decide) hwγ₂).trans
          (plumbedNeckSeam hw (by decide) hL hwγ)) q₂)
        (transport (plumbedReceivingSeam hw (by decide) hL (by decide) (by decide) hwγ₃ hwγ)
          q₃) := by
  subst h
  -- the remaining hypotheses are propositions, equal by proof irrelevance
  rfl

/-- **Gluing caps along the seamed four-holed spheres of two equal maps of the sphere plumbed at
the input `1` gives the same cap**, whatever the proofs of the hypotheses on the maps. -/
theorem glue₃_plumbedSphereHomRight_congr {v w : ℝ × ℝ → X} (h : v = w)
    (hv : ContinuousOn v {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ one.plumbingMap L 1})
    (hvγ₁ : ∀ t : I, Tendsto (v ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hvγ₂ : ∀ t : I, Tendsto (v ∘ realChart (one.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hvγ₃ : ∀ t : I, Tendsto (v ∘ realChart (one.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hvγ : ∀ t : I, Tendsto (v ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (hw : ContinuousOn w {z : ℝ × ℝ | (Complex.equivRealProdCLM.symm z ≠ 0 ∧
      Complex.equivRealProdCLM.symm z ≠ 1) ∧
        Complex.equivRealProdCLM.symm z ≠ one.plumbingMap L 1})
    (hwγ₁ : ∀ t : I, Tendsto (w ∘ endChart zero) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hwγ₂ : ∀ t : I, Tendsto (w ∘ realChart (one.plumbingMap L) ∘ endChart zero)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₂ t)))
    (hwγ₃ : ∀ t : I, Tendsto (w ∘ realChart (one.plumbingMap L) ∘ endChart one)
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₃ t)))
    (hwγ : ∀ t : I, Tendsto (w ∘ endChart inf) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ t)))
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂)
    (q₃ : SphericalCapClass ω c γ₃) :
    glue₃ (plumbedSphereHomRight hL hv hvγ₁ hvγ₂ hvγ₃ hvγ)
        (transport (plumbedReceivingSeam hv (by decide) hL (by decide) (by decide) hvγ₁ hvγ)
          q₁)
        (transport ((plumbedInsertedSeam hv (by decide) hL (by decide) hvγ₂).trans
          (plumbedNeckSeam hv (by decide) hL hvγ)) q₂)
        (transport ((plumbedInsertedSeam hv (by decide) hL (by decide) hvγ₃).trans
          (plumbedNeckSeam hv (by decide) hL hvγ)) q₃) =
      glue₃ (plumbedSphereHomRight hL hw hwγ₁ hwγ₂ hwγ₃ hwγ)
        (transport (plumbedReceivingSeam hw (by decide) hL (by decide) (by decide) hwγ₁ hwγ)
          q₁)
        (transport ((plumbedInsertedSeam hw (by decide) hL (by decide) hwγ₂).trans
          (plumbedNeckSeam hw (by decide) hL hwγ)) q₂)
        (transport ((plumbedInsertedSeam hw (by decide) hL (by decide) hwγ₃).trans
          (plumbedNeckSeam hw (by decide) hL hwγ)) q₃) := by
  subst h
  -- the remaining hypotheses are propositions, equal by proof irrelevance
  rfl

end SphericalCapClass

end TauCeti.Floer
