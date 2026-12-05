/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.Action
public import TauCeti.Geometry.Symplectic.Floer.Cap.FourHoledSphere

/-!
# The area of caps glued along a smooth four-holed sphere

Let `M` be a compact boundaryless manifold with a closed `C¹` two-form `φ`, and let `γ₁`, `γ₂`,
`γ₃` and `γ₀` be loops in `M` based at `x`. A four-holed sphere with inputs `γ₁`, `γ₂`, `γ₃` and
output `γ₀`, cut along three seams, is a homotopy of loops `W : γ₀ ⟶ (γ₁ ⬝ γ₂) ⬝ γ₃`, and raw caps
of the inputs glue along it to a raw cap of the output (`TauCeti.Floer.RawCap.glue₃`). This file
computes the area of the glued cap, as `TauCeti.Floer.RawCap.area_pantsGlue` does for a pair of
pants: it is the integral of `φ` over the four-holed sphere plus the areas of the three input caps.
This is the form the area term `∫ u^* ω` of the energy identity of a four-punctured sphere takes in
terms of caps of its four ends, and so it relates the class of the four-holed sphere relative to
caps of its ends to its energy.

* **A smooth four-holed sphere.** As for pairs of pants, the concatenation of loops is not smooth
  where they meet, so a smooth four-holed sphere is a smooth based homotopy `w` from `γ₀` to the
  iterated collared concatenation `(γ₁.collaredTrans γ₂).collaredTrans γ₃`. Its class as a
  four-holed sphere is `w.homotopyClass` followed by the inverses of the two reparametrization
  classes `Path.collaredTransHom`. Gluing raw caps along it adds the integral of `φ` over `w` to the
  sum of their areas (`TauCeti.Floer.RawCap.area_glue₃`), and likewise for cap classes
  (`TauCeti.Floer.SphericalCapClass.area_glue₃`). For the capped action of cap classes this is
  `TauCeti.Floer.SphericalCapClass.action_glue₃`: the action of the glued cap class is the sum of
  the actions of the three input cap classes minus the integral over `w`, up to the change of the
  Hamiltonian terms.
* **Two smooth pairs of pants sewn together.** If the four-holed sphere `W` is a smooth pair of
  pants `w` with a smooth pair of pants `w'` sewn into its first input, then gluing caps along `W`
  adds the integrals over `w` and `w'` to the sum of their areas
  (`TauCeti.Floer.RawCap.area_glue₃_left`), and the same holds when `w'` is sewn into the second
  input (`TauCeti.Floer.RawCap.area_glue₃_right`); likewise for cap classes
  (`TauCeti.Floer.SphericalCapClass.area_glue₃_left`,
  `TauCeti.Floer.SphericalCapClass.area_glue₃_right`). These are the two broken configurations of
  a four-punctured sphere, along which the classes of the two pairs of pants add to the class of
  the four-holed sphere
  (`TauCeti.Floer.SphericalCapClass.vsub_glue₃_eq_productClass_add_productClass_left`,
  `TauCeti.Floer.SphericalCapClass.vsub_glue₃_eq_productClass_add_productClass_right`): the areas
  add in the same way.

The area is measured with the caps oriented from their loop to their centre, as for
`TauCeti.Floer.RawCap.area`.

## Main results

* `TauCeti.Floer.RawCap.area_glue₃`, `TauCeti.Floer.SphericalCapClass.area_glue₃`: gluing caps
  along a smooth four-holed sphere adds its integral to the sum of their areas.
* `TauCeti.Floer.RawCap.area_glue₃_left`, `TauCeti.Floer.RawCap.area_glue₃_right`,
  `TauCeti.Floer.SphericalCapClass.area_glue₃_left`,
  `TauCeti.Floer.SphericalCapClass.area_glue₃_right`: gluing caps along two smooth pairs of pants
  sewn together adds both integrals to the sum of their areas.
* `TauCeti.Floer.SphericalCapClass.action_glue₃`: the capped action of cap classes glued along a
  smooth four-holed sphere.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  classes and energy of pairs of pants relative to caps of their boundary orbits.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through the family of
  four-punctured spheres between its two degenerations.
-/

public section

noncomputable section

open CategoryTheory HomotopyGroup
open scoped Manifold Topology.Homotopy

namespace TauCeti.Floer

section Raw

open scoped ContDiff

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : M}
  [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {φ : RoughForm I M F 2}

-- In the statements below, the reparametrization class inside `HSpace.pathHmul` is written
-- `(inv (Path.collaredTransHom γ₁ γ₂) :)`. Elaborated against the fundamental groupoid of the loop
-- space `Ω M x`, which `HSpace.pathHmul` expects, the `IsIso` instance of this morphism of the
-- fundamental groupoid of `Path x x` is not found, so the inverse is elaborated on its own type
-- first.

/-- **Gluing caps along a smooth four-holed sphere adds its area.** Let `w` be a smooth based
homotopy from `γ₀` to the iterated collared concatenation of `γ₁`, `γ₂` and `γ₃`: a smooth
four-holed sphere with output `γ₀` and inputs `γ₁`, `γ₂`, `γ₃`, whose seam `t = 0` stays at the
base point. Its class as a four-holed sphere `γ₀ ⟶ (γ₁ ⬝ γ₂) ⬝ γ₃` is `w.homotopyClass` followed by
the inverses of the reparametrization classes. If the four loops have smooth based caps, then
gluing raw caps `D₁`, `D₂`, `D₃` of the inputs along this four-holed sphere gives a raw cap of `γ₀`
whose area, for a closed `C¹` two-form, is the integral of the form over `w` plus the areas of
`D₁`, `D₂` and `D₃`. The first cap (`h₀`) exists whenever the other three do. -/
theorem RawCap.area_glue₃ (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    {γ₀ γ₁ γ₂ γ₃ : Ω M x} {w : ℝ × ℝ → M}
    (hw : IsSmoothBasedHomotopy I γ₀ ((γ₁.collaredTrans γ₂).collaredTrans γ₃) w)
    (h₀ : ∃ u, IsSmoothBasedCap I γ₀ u) (h₁ : ∃ u, IsSmoothBasedCap I γ₁ u)
    (h₂ : ∃ u, IsSmoothBasedCap I γ₂ u) (h₃ : ∃ u, IsSmoothBasedCap I γ₃ u) (D₁ : RawCap γ₁)
    (D₂ : RawCap γ₂) (D₃ : RawCap γ₃) :
    RawCap.area φ h₀ (RawCap.glue₃ (hw.homotopyClass ≫
        inv (Path.collaredTransHom (γ₁.collaredTrans γ₂) γ₃) ≫
          HSpace.pathHmul (inv (Path.collaredTransHom γ₁ γ₂) :) (𝟙 _)) D₁ D₂ D₃) =
      rectangleIntegral φ w (0, 0) (1, 1) + RawCap.area φ h₁ D₁ + RawCap.area φ h₂ D₂ +
        RawCap.area φ h₃ D₃ := by
  have h₁₂ : ∃ u, IsSmoothBasedCap I (γ₁.collaredTrans γ₂) u :=
    let ⟨_, hu₁⟩ := h₁
    let ⟨_, hu₂⟩ := h₂
    ⟨_, hu₁.loopwiseTrans hu₂⟩
  -- The four-holed sphere is the pair of pants `w` with the reparametrization class sewn into its
  -- first input. Its two morphisms live in the fundamental groupoids of `Ω M x` and of `Path x x`,
  -- which agree only up to unfolding, so the sewing law is applied by `congrArg` rather than `rw`.
  refine (congrArg (RawCap.area φ h₀) (RawCap.glue₃_eq_pantsGlue_pantsGlue_left _
    (hw.homotopyClass ≫ inv (Path.collaredTransHom (γ₁.collaredTrans γ₂) γ₃))
    (inv (Path.collaredTransHom γ₁ γ₂) :) (Category.assoc _ _ _) D₁ D₂ D₃)).trans ?_
  rw [RawCap.area_pantsGlue hφ hdφ hw h₀ h₁₂ h₃,
    RawCap.area_pantsGlue_inv_collaredTransHom hφ hdφ h₁₂ h₁ h₂]
  abel

/-- **Gluing caps along two smooth pairs of pants sewn at the first input adds both areas.** Let
`w` be a smooth pair of pants with output `γ₀` and inputs `γ`, `γ₃`, and `w'` one with output `γ`
and inputs `γ₁`, `γ₂`, each a smooth based homotopy to the collared concatenation of its inputs. If
the four-holed sphere `W` is `w` with `w'` sewn into its first input, then gluing raw caps `D₁`,
`D₂`, `D₃` along `W` gives a raw cap of `γ₀` whose area, for a closed `C¹` two-form, is the sum of
the integrals of the form over `w` and `w'` and of the areas of `D₁`, `D₂` and `D₃`. -/
theorem RawCap.area_glue₃_left (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    {γ₀ γ₁ γ₂ γ₃ γ : Ω M x} {w w' : ℝ × ℝ → M}
    (hw : IsSmoothBasedHomotopy I γ₀ (γ.collaredTrans γ₃) w)
    (hw' : IsSmoothBasedHomotopy I γ (γ₁.collaredTrans γ₂) w')
    (W : (⟨γ₀⟩ : FundamentalGroupoid (Ω M x)) ⟶ ⟨(γ₁.trans γ₂).trans γ₃⟩)
    (hW : (hw.homotopyClass ≫ inv (Path.collaredTransHom γ γ₃)) ≫
      HSpace.pathHmul (hw'.homotopyClass ≫ inv (Path.collaredTransHom γ₁ γ₂)) (𝟙 _) = W)
    (h₀ : ∃ u, IsSmoothBasedCap I γ₀ u) (h₁ : ∃ u, IsSmoothBasedCap I γ₁ u)
    (h₂ : ∃ u, IsSmoothBasedCap I γ₂ u) (h₃ : ∃ u, IsSmoothBasedCap I γ₃ u) (D₁ : RawCap γ₁)
    (D₂ : RawCap γ₂) (D₃ : RawCap γ₃) :
    RawCap.area φ h₀ (RawCap.glue₃ W D₁ D₂ D₃) =
      rectangleIntegral φ w (0, 0) (1, 1) + rectangleIntegral φ w' (0, 0) (1, 1) +
        RawCap.area φ h₁ D₁ + RawCap.area φ h₂ D₂ + RawCap.area φ h₃ D₃ := by
  have h : ∃ u, IsSmoothBasedCap I γ u :=
    let ⟨_, hu₁⟩ := h₁
    let ⟨_, hu₂⟩ := h₂
    hw'.exists_isSmoothBasedCap ⟨_, hu₁.loopwiseTrans hu₂⟩
  rw [RawCap.glue₃_eq_pantsGlue_pantsGlue_left W _ _ hW, RawCap.area_pantsGlue hφ hdφ hw h₀ h h₃,
    RawCap.area_pantsGlue hφ hdφ hw' h h₁ h₂]
  abel

/-- **Gluing caps along two smooth pairs of pants sewn at the second input adds both areas.** Let
`w` be a smooth pair of pants with output `γ₀` and inputs `γ₁`, `γ`, and `w'` one with output `γ`
and inputs `γ₂`, `γ₃`, each a smooth based homotopy to the collared concatenation of its inputs. If
the four-holed sphere `W` is `w` with `w'` sewn into its second input, followed by the associator
of the loop space, then gluing raw caps `D₁`, `D₂`, `D₃` along `W` gives a raw cap of `γ₀` whose
area, for a closed `C¹` two-form, is the sum of the integrals of the form over `w` and `w'` and of
the areas of `D₁`, `D₂` and `D₃`. -/
theorem RawCap.area_glue₃_right (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0)
    {γ₀ γ₁ γ₂ γ₃ γ : Ω M x} {w w' : ℝ × ℝ → M}
    (hw : IsSmoothBasedHomotopy I γ₀ (γ₁.collaredTrans γ) w)
    (hw' : IsSmoothBasedHomotopy I γ (γ₂.collaredTrans γ₃) w')
    (W : (⟨γ₀⟩ : FundamentalGroupoid (Ω M x)) ⟶ ⟨(γ₁.trans γ₂).trans γ₃⟩)
    (hW : (hw.homotopyClass ≫ inv (Path.collaredTransHom γ₁ γ)) ≫
      HSpace.pathHmul (𝟙 _) (hw'.homotopyClass ≫ inv (Path.collaredTransHom γ₂ γ₃)) ≫
        Path.loopTransAssoc γ₁ γ₂ γ₃ = W)
    (h₀ : ∃ u, IsSmoothBasedCap I γ₀ u) (h₁ : ∃ u, IsSmoothBasedCap I γ₁ u)
    (h₂ : ∃ u, IsSmoothBasedCap I γ₂ u) (h₃ : ∃ u, IsSmoothBasedCap I γ₃ u) (D₁ : RawCap γ₁)
    (D₂ : RawCap γ₂) (D₃ : RawCap γ₃) :
    RawCap.area φ h₀ (RawCap.glue₃ W D₁ D₂ D₃) =
      rectangleIntegral φ w (0, 0) (1, 1) + rectangleIntegral φ w' (0, 0) (1, 1) +
        RawCap.area φ h₁ D₁ + RawCap.area φ h₂ D₂ + RawCap.area φ h₃ D₃ := by
  have h : ∃ u, IsSmoothBasedCap I γ u :=
    let ⟨_, hu₂⟩ := h₂
    let ⟨_, hu₃⟩ := h₃
    hw'.exists_isSmoothBasedCap ⟨_, hu₂.loopwiseTrans hu₃⟩
  rw [RawCap.glue₃_eq_pantsGlue_pantsGlue_right W _ _ hW, RawCap.area_pantsGlue hφ hdφ hw h₀ h₁ h,
    RawCap.area_pantsGlue hφ hdφ hw' h h₂ h₃]
  abel

end Raw

namespace SphericalCapClass

open AlgebraicTopology

-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M] {x : M}
  {γ₀ γ₁ γ₂ γ₃ γ : Ω M x} {σ : RoughForm I M ℝ 2} {hσ : IsSmoothForm I 1 σ}
  {hdσ : mextDeriv σ = 0}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}
  (hω : ∀ a, ω (hurewiczIntHom M x 1 a) = sphereIntegralHom x hσ hdσ a)
  (h₀ : ∃ u, IsSmoothBasedCap I γ₀ u) (h₁ : ∃ u, IsSmoothBasedCap I γ₁ u)
  (h₂ : ∃ u, IsSmoothBasedCap I γ₂ u) (h₃ : ∃ u, IsSmoothBasedCap I γ₃ u)

/-- **Gluing cap classes along a smooth four-holed sphere adds its area.** Let `w` be a smooth
based homotopy from `γ₀` to the iterated collared concatenation of `γ₁`, `γ₂` and `γ₃`, a smooth
four-holed sphere with output `γ₀` and inputs `γ₁`, `γ₂`, `γ₃`. Gluing cap classes `q₁`, `q₂`, `q₃`
of the inputs along it gives a cap class of `γ₀` whose area is the integral of `σ` over `w` plus
the areas of `q₁`, `q₂` and `q₃`. -/
theorem area_glue₃ {w : ℝ × ℝ → M}
    (hw : IsSmoothBasedHomotopy I γ₀ ((γ₁.collaredTrans γ₂).collaredTrans γ₃) w)
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂)
    (q₃ : SphericalCapClass ω c γ₃) :
    area hσ hdσ hω h₀ (glue₃ (hw.homotopyClass ≫
        inv (Path.collaredTransHom (γ₁.collaredTrans γ₂) γ₃) ≫
          HSpace.pathHmul (inv (Path.collaredTransHom γ₁ γ₂) :) (𝟙 _)) q₁ q₂ q₃) =
      rectangleIntegral σ w (0, 0) (1, 1) + area hσ hdσ hω h₁ q₁ + area hσ hdσ hω h₂ q₂ +
        area hσ hdσ hω h₃ q₃ := by
  induction q₁ using induction_on with | h D₁ =>
  induction q₂ using induction_on with | h D₂ =>
  induction q₃ using induction_on with
  | h D₃ => rw [glue₃_mk, area_mk, area_mk, area_mk, area_mk,
      RawCap.area_glue₃ hσ hdσ hw h₀ h₁ h₂ h₃]

/-- **Gluing cap classes along two smooth pairs of pants sewn at the first input adds both
areas.** If the four-holed sphere `W` is the smooth pair of pants `w` with the smooth pair of
pants `w'` sewn into its first input, then gluing cap classes `q₁`, `q₂`, `q₃` along `W` gives a
cap class of `γ₀` whose area is the sum of the integrals of `σ` over `w` and `w'` and of the areas
of `q₁`, `q₂` and `q₃`. -/
theorem area_glue₃_left {w w' : ℝ × ℝ → M}
    (hw : IsSmoothBasedHomotopy I γ₀ (γ.collaredTrans γ₃) w)
    (hw' : IsSmoothBasedHomotopy I γ (γ₁.collaredTrans γ₂) w')
    (W : (⟨γ₀⟩ : FundamentalGroupoid (Ω M x)) ⟶ ⟨(γ₁.trans γ₂).trans γ₃⟩)
    (hW : (hw.homotopyClass ≫ inv (Path.collaredTransHom γ γ₃)) ≫
      HSpace.pathHmul (hw'.homotopyClass ≫ inv (Path.collaredTransHom γ₁ γ₂)) (𝟙 _) = W)
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂)
    (q₃ : SphericalCapClass ω c γ₃) :
    area hσ hdσ hω h₀ (glue₃ W q₁ q₂ q₃) =
      rectangleIntegral σ w (0, 0) (1, 1) + rectangleIntegral σ w' (0, 0) (1, 1) +
        area hσ hdσ hω h₁ q₁ + area hσ hdσ hω h₂ q₂ + area hσ hdσ hω h₃ q₃ := by
  induction q₁ using induction_on with | h D₁ =>
  induction q₂ using induction_on with | h D₂ =>
  induction q₃ using induction_on with
  | h D₃ => rw [glue₃_mk, area_mk, area_mk, area_mk, area_mk,
      RawCap.area_glue₃_left hσ hdσ hw hw' W hW h₀ h₁ h₂ h₃]

/-- **Gluing cap classes along two smooth pairs of pants sewn at the second input adds both
areas.** If the four-holed sphere `W` is the smooth pair of pants `w` with the smooth pair of
pants `w'` sewn into its second input, followed by the associator of the loop space, then gluing
cap classes `q₁`, `q₂`, `q₃` along `W` gives a cap class of `γ₀` whose area is the sum of the
integrals of `σ` over `w` and `w'` and of the areas of `q₁`, `q₂` and `q₃`. -/
theorem area_glue₃_right {w w' : ℝ × ℝ → M}
    (hw : IsSmoothBasedHomotopy I γ₀ (γ₁.collaredTrans γ) w)
    (hw' : IsSmoothBasedHomotopy I γ (γ₂.collaredTrans γ₃) w')
    (W : (⟨γ₀⟩ : FundamentalGroupoid (Ω M x)) ⟶ ⟨(γ₁.trans γ₂).trans γ₃⟩)
    (hW : (hw.homotopyClass ≫ inv (Path.collaredTransHom γ₁ γ)) ≫
      HSpace.pathHmul (𝟙 _) (hw'.homotopyClass ≫ inv (Path.collaredTransHom γ₂ γ₃)) ≫
        Path.loopTransAssoc γ₁ γ₂ γ₃ = W)
    (q₁ : SphericalCapClass ω c γ₁) (q₂ : SphericalCapClass ω c γ₂)
    (q₃ : SphericalCapClass ω c γ₃) :
    area hσ hdσ hω h₀ (glue₃ W q₁ q₂ q₃) =
      rectangleIntegral σ w (0, 0) (1, 1) + rectangleIntegral σ w' (0, 0) (1, 1) +
        area hσ hdσ hω h₁ q₁ + area hσ hdσ hω h₂ q₂ + area hσ hdσ hω h₃ q₃ := by
  induction q₁ using induction_on with | h D₁ =>
  induction q₂ using induction_on with | h D₂ =>
  induction q₃ using induction_on with
  | h D₃ => rw [glue₃_mk, area_mk, area_mk, area_mk, area_mk,
      RawCap.area_glue₃_right hσ hdσ hw hw' W hW h₀ h₁ h₂ h₃]

/-- **The capped action of cap classes glued along a smooth four-holed sphere.** Let `w` be a
smooth based homotopy from `γ₀` to the iterated collared concatenation of `γ₁`, `γ₂` and `γ₃`.
Gluing cap classes `q₁`, `q₂`, `q₃` of the inputs along it gives a cap class of `γ₀` whose action,
for the Hamiltonian `Ham₀` at the output, is the sum of the actions of `q₁`, `q₂` and `q₃`, for the
Hamiltonians `Ham₁`, `Ham₂` and `Ham₃` at the inputs, minus the integral of `σ` over `w`, plus the
change of the Hamiltonian terms. -/
theorem action_glue₃ {w : ℝ × ℝ → M}
    (hw : IsSmoothBasedHomotopy I γ₀ ((γ₁.collaredTrans γ₂).collaredTrans γ₃) w)
    (Ham₀ Ham₁ Ham₂ Ham₃ : ℝ → M → ℝ) (q₁ : SphericalCapClass ω c γ₁)
    (q₂ : SphericalCapClass ω c γ₂) (q₃ : SphericalCapClass ω c γ₃) :
    action hσ hdσ hω Ham₀ h₀ (glue₃ (hw.homotopyClass ≫
        inv (Path.collaredTransHom (γ₁.collaredTrans γ₂) γ₃) ≫
          HSpace.pathHmul (inv (Path.collaredTransHom γ₁ γ₂) :) (𝟙 _)) q₁ q₂ q₃) =
      action hσ hdσ hω Ham₁ h₁ q₁ + action hσ hdσ hω Ham₂ h₂ q₂ + action hσ hdσ hω Ham₃ h₃ q₃ -
          rectangleIntegral σ w (0, 0) (1, 1) +
        ((∫ t in 0..1, Ham₀ t (γ₀.extend t)) - (∫ t in 0..1, Ham₁ t (γ₁.extend t)) -
          (∫ t in 0..1, Ham₂ t (γ₂.extend t)) - ∫ t in 0..1, Ham₃ t (γ₃.extend t)) := by
  rw [action_eq_neg_area_add, action_eq_neg_area_add, action_eq_neg_area_add,
    action_eq_neg_area_add, area_glue₃ hω h₀ h₁ h₂ h₃ hw]
  ring

end SphericalCapClass

end TauCeti.Floer
