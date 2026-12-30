/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Sphere
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Clutching
public import TauCeti.Geometry.Symplectic.Floer.SphericalPeriodGroup
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv

/-!
# The class of a map of the Riemann sphere in the period group

A continuous map `f` of the Riemann sphere `OnePoint ℂ` into a space `X` represents the element
`f_*[S²]` of `π₂(X, f ∞)`, for the class `[S²]` of the standard sphere
`TauCeti.riemannSphereSquare`. This file names its image `SphericalPeriodGroup.ofSphere ω c f` in
the period group `Γ = SphericalPeriodGroup ω c` of the spherical classes, the group in which Floer
theory records the spheres that change the cap of an orbit, the members of the comparison between
the pair-of-pants product and the quantum product, and the spheres that bubble off in limits.

* Its area is the value of `ω`, and its first Chern number that of `c`, on the Hurewicz class of
  `f` (`area_ofSphere`, `chern_ofSphere`). If `ω` is the integral of a closed two-form `σ` over
  spheres, the area is the integral of `σ` over `f_*[S²]` (`area_ofSphere_eq_sphereIntegral`).
* The class depends only on the free homotopy class of `f` (`ofSphere_eq_of_homotopic`), vanishes on
  constant maps (`ofSphere_const`), and is natural in the space (`map_ofSphere`).
* If `X` is spherically monotone, `ω = τ c` on spheres, the area of the class of a sphere is `τ`
  times its first Chern number (`area_ofSphere_eq_mul_chern`,
  `sphereIntegral_eq_mul_chern_ofSphere`).

## References

* H. Hofer and D. A. Salamon, *Floer homology and Novikov rings*, in *The Floer memorial volume*,
  Progr. Math. 133 (1995), 483–524.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Filter HomotopyGroup OnePoint Topology
open scoped Manifold

namespace TauCeti.Floer

namespace SphericalPeriodGroup

variable {X : Type} [TopologicalSpace X]
  (ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℝ)
  (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of X) →+ ℤ)

/-- **The class of a map of the Riemann sphere** in the period group of the spherical classes: the
class of `f_*[S²] ∈ π₂(X, f ∞)`, the image of the standard sphere
`TauCeti.riemannSphereSquare`. -/
def ofSphere (f : C(OnePoint ℂ, X)) : SphericalPeriodGroup ω c :=
  ofHomotopyGroup ω c (f ∞) (Additive.ofMul (HomotopyGroup.map f rfl ⟦riemannSphereSquare⟧))

/-- The defining formula of `TauCeti.Floer.SphericalPeriodGroup.ofSphere`. -/
theorem ofSphere_def (f : C(OnePoint ℂ, X)) :
    ofSphere ω c f = ofHomotopyGroup ω c (f ∞)
      (Additive.ofMul (HomotopyGroup.map f rfl ⟦riemannSphereSquare⟧)) :=
  (rfl)

/-- The area of the class of a sphere is the value of `ω` on its Hurewicz class. -/
@[simp]
theorem area_ofSphere (f : C(OnePoint ℂ, X)) :
    PeriodGroup.area _ _ (ofSphere ω c f) = ω (hurewiczIntHom X (f ∞) 1
      (Additive.ofMul (HomotopyGroup.map f rfl ⟦riemannSphereSquare⟧))) := by
  rw [ofSphere_def, area_ofHomotopyGroup]

/-- The first Chern number of the class of a sphere is the value of `c` on its Hurewicz class. -/
@[simp]
theorem chern_ofSphere (f : C(OnePoint ℂ, X)) :
    PeriodGroup.chern _ _ (ofSphere ω c f) = c (hurewiczIntHom X (f ∞) 1
      (Additive.ofMul (HomotopyGroup.map f rfl ⟦riemannSphereSquare⟧))) := by
  rw [ofSphere_def, chern_ofHomotopyGroup]

/-- **The class of a sphere is a free homotopy invariant.** The base point `f ∞` may move along the
homotopy. -/
theorem ofSphere_eq_of_homotopic {f g : C(OnePoint ℂ, X)} (h : f.Homotopic g) :
    ofSphere ω c f = ofSphere ω c g := by
  obtain ⟨H⟩ := h
  rw [ofSphere_def, ofSphere_def]
  exact (ofHomotopyGroup_homotopyGroupTransport (H.evalAt ∞) _).symm.trans
    (congrArg (fun a ↦ ofHomotopyGroup ω c (g ∞) (Additive.ofMul a))
      (homotopyGroupTransport_map H rfl rfl ⟦riemannSphereSquare⟧))

/-- The class of a constant sphere is zero. -/
@[simp]
theorem ofSphere_const (x : X) : ofSphere ω c (.const _ x) = 0 := by
  rw [ofSphere_def]
  exact (congrArg (fun a ↦ ofHomotopyGroup ω c x (Additive.ofMul a))
    (HomotopyGroup.map_continuousMap_const_apply_eq_one x rfl ⟦riemannSphereSquare⟧)).trans
      (map_zero _)

variable {ω c} in
/-- The induced map of period groups sends the class of a sphere `f` to the class of its image
`g ∘ f`. -/
@[simp]
theorem map_ofSphere {Y : Type} [TopologicalSpace Y]
    {ω' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of Y) →+ ℝ}
    {c' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of Y) →+ ℤ} (g : C(X, Y))
    (hω : (ω'.comp (sphericalClasses Y 1).subtype).comp (sphericalClassesMap g 1) =
      ω.comp (sphericalClasses X 1).subtype)
    (hc : (c'.comp (sphericalClasses Y 1).subtype).comp (sphericalClassesMap g 1) =
      c.comp (sphericalClasses X 1).subtype) (f : C(OnePoint ℂ, X)) :
    map g hω hc (ofSphere ω c f) = ofSphere ω' c' (g.comp f) := by
  rw [ofSphere_def, ofSphere_def, map_ofHomotopyGroup]
  exact congrArg (fun a ↦ ofHomotopyGroup ω' c' (g (f ∞)) (Additive.ofMul a))
    (HomotopyGroup.map_comp_apply g rfl f rfl ⟦riemannSphereSquare⟧)

variable {ω} in
/-- **The area of the class of a sphere is its symplectic area.** If `ω` is the integral of a closed
two-form `σ` on the spherical classes based at `f ∞`, the area of the class of `f` is the integral
of `σ` over `f_*[S²]`. -/
theorem area_ofSphere_eq_sphereIntegral {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [ChartedSpace H X] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) X] [T2Space X] [CompactSpace X]
    {σ : RoughForm I X ℝ 2} {hσ : IsSmoothForm I 1 σ} {hdσ : mextDeriv σ = 0}
    (f : C(OnePoint ℂ, X))
    (hω : ∀ b, ω (hurewiczIntHom X (f ∞) 1 b) = sphereIntegralHom (f ∞) hσ hdσ b) :
    PeriodGroup.area _ _ (ofSphere ω c f) =
      sphereIntegral σ (f ∞) (HomotopyGroup.map f rfl ⟦riemannSphereSquare⟧) := by
  rw [area_ofSphere, hω]
  exact sphereIntegralHom_apply _ _ _

variable {ω c} in
/-- **The area of the class of a sphere in a monotone space.** If `ω = τ c` on the Hurewicz classes
of spheres, the area of the class of a sphere is `τ` times its first Chern number. -/
theorem area_ofSphere_eq_mul_chern {τ : ℝ}
    (hτ : ∀ y b, ω (hurewiczIntHom X y 1 b) = τ * c (hurewiczIntHom X y 1 b))
    (f : C(OnePoint ℂ, X)) :
    PeriodGroup.area _ _ (ofSphere ω c f) = τ * PeriodGroup.chern _ _ (ofSphere ω c f) :=
  PeriodGroup.area_eq_mul_chern (area_eq_mul_chern_of_forall_hurewiczIntHom hτ) _

variable {ω c} in
/-- **The symplectic area of a sphere in a monotone space.** If `ω` is the integral of a closed
two-form `σ` on the spherical classes based at `f ∞`, and `ω = τ c` on the Hurewicz classes of
spheres, the integral of `σ` over `f_*[S²]` is `τ` times the first Chern number of the class of
`f`. -/
theorem sphereIntegral_eq_mul_chern_ofSphere {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [ChartedSpace H X] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) X] [T2Space X]
    [CompactSpace X] {σ : RoughForm I X ℝ 2} {hσ : IsSmoothForm I 1 σ} {hdσ : mextDeriv σ = 0}
    {τ : ℝ} (f : C(OnePoint ℂ, X))
    (hω : ∀ b, ω (hurewiczIntHom X (f ∞) 1 b) = sphereIntegralHom (f ∞) hσ hdσ b)
    (hτ : ∀ y b, ω (hurewiczIntHom X y 1 b) = τ * c (hurewiczIntHom X y 1 b)) :
    sphereIntegral σ (f ∞) (HomotopyGroup.map f rfl ⟦riemannSphereSquare⟧) =
      τ * PeriodGroup.chern _ _ (ofSphere ω c f) := by
  rw [← area_ofSphere_eq_sphereIntegral c f hω, area_ofSphere_eq_mul_chern hτ]

end SphericalPeriodGroup

end TauCeti.Floer
