/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Serre.Harmonic
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Dolbeault
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Cohomology
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Serre.Representatives

/-!
# The conjugate Hodge star on scalar Dolbeault cohomology

Each class on a compact Hermitian manifold has a unique harmonic representative. Transporting
the conjugate star across this identification gives the metric-dependent conjugate-linear
isomorphism in complementary bidegrees. The square is the Hodge sign.
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold RealInnerProductSpace TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure SmoothForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {n p q p' q' l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (2 * n)))

local notation "J" => ofComplexManifold E M

variable (hJ : ∀ (x : M) (u v : TangentSpace 𝓘(ℝ, E) x),
  ⟪ofComplexManifold E M x u, v⟫ = -⟪u, ofComplexManifold E M x v⟫)

/-- In positive antiholomorphic degree the two closedness equations recover the usual
kernel of `∂bar` and its formal adjoint. -/
theorem Dolbeault.harmonicForms_succ (hkl : p + q + 1 + l = 2 * n) :
    harmonicForms (p := p) (q := q + 1) o hkl = (J).delBarHarmonicTypeForms o hkl := by
  ext β
  rw [mem_harmonicForms, mem_delBarHarmonicTypeForms, delBar_barHodgeStar_eq_zero_iff, and_comm]

namespace dolbeaultCohomology

open Dolbeault

/-- The class map on harmonic scalar forms. -/
def harmonicClass (hkl : p + q + l = 2 * n) :
    harmonicForms o hkl →ₗ[ℂ] dolbeaultCohomology E M ℂ p q :=
  (mk p q).comp (Submodule.inclusion (harmonicForms_le_closedForms o hkl))

/-- The class of a harmonic form is its ordinary Dolbeault class. -/
theorem harmonicClass_apply (hkl : p + q + l = 2 * n) (β : harmonicForms o hkl) :
    harmonicClass o hkl β = mk p q ⟨β.val, harmonicForms_le_closedForms o hkl β.property⟩ :=
  (rfl)

variable [T2Space M] [CompactSpace M]

include hJ in
/-- Each Dolbeault class on a compact Hermitian manifold has exactly one harmonic
representative, in all bidegrees. -/
theorem bijective_harmonicClass (hkl : p + q + l = 2 * n) :
    Function.Bijective (harmonicClass o hkl) := by
  cases q with
  | zero =>
    let e := LinearEquiv.ofEq _ _ (harmonicForms_zero o hJ hkl)
    have he (β : harmonicForms o hkl) : harmonicClass o hkl β = mkZeroEquiv p (e β) := by
      rw [harmonicClass_apply, mkZeroEquiv_apply]
      exact congrArg (mk p 0) (Subtype.ext
        (LinearEquiv.coe_ofEq_apply (harmonicForms_zero o hJ hkl) β).symm)
    exact (show (harmonicClass o hkl : _ → _) = (mkZeroEquiv p) ∘ e from funext he).symm ▸
      (mkZeroEquiv p).bijective.comp e.bijective
  | succ q =>
    have : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
    rw [Function.bijective_iff_existsUnique]
    intro c
    obtain ⟨β, rfl⟩ := mk_surjective p (q + 1) c
    obtain ⟨γ, ⟨hd, hs, he⟩, hu⟩ :=
      ((J).delBar_eq_zero_iff_existsUnique_barHodgeStar o hJ nijenhuis_ofComplexManifold hkl
        β.val).mp ((Dolbeault.mem_closedForms _ _ _).mp β.property)
    have hc (δ : harmonicForms o hkl) :
        harmonicClass o hkl δ = mk p (q + 1) β ↔
          β.val - δ.val ∈ LinearMap.range ((J).delBarType p q) := by
      rw [eq_comm, harmonicClass_apply, mk_eq_iff, Dolbeault.mem_exactForms_succ]
      simp only [LinearMap.mem_range, Subtype.ext_iff, coe_delBarType, Submodule.coe_sub]
    refine ⟨⟨γ, (mem_harmonicForms o hkl γ).mpr ⟨hd, hs⟩⟩, (hc _).mpr he, ?_⟩
    intro δ hδ
    obtain ⟨hd', hs'⟩ := (mem_harmonicForms o hkl δ.val).mp δ.property
    exact Subtype.ext (hu δ.val ⟨hd', hs', (hc δ).mp hδ⟩)

/-- **Harmonic representatives for Dolbeault cohomology.** The forward map takes a harmonic
representative to its class, and the inverse selects the unique harmonic representative. -/
def harmonicEquiv (hkl : p + q + l = 2 * n) :
    harmonicForms o hkl ≃ₗ[ℂ] dolbeaultCohomology E M ℂ p q :=
  LinearEquiv.ofBijective _ (bijective_harmonicClass o hJ hkl)

/-- The harmonic identification sends a harmonic form to its class. -/
@[simp]
theorem harmonicEquiv_apply (hkl : p + q + l = 2 * n) (β : harmonicForms o hkl) :
    harmonicEquiv o hJ hkl β = harmonicClass o hkl β :=
  (rfl)

/-- **The conjugate Hodge star on Dolbeault cohomology** of a compact Hermitian manifold.
It acts on the harmonic representative, and depends on the metric. -/
def barHodgeStarEquiv (hp : p + p' = n) (hq : q + q' = n) :
    dolbeaultCohomology E M ℂ p q ≃ₗ⋆[ℂ] dolbeaultCohomology E M ℂ p' q' :=
  (harmonicEquiv (l := p' + q') o hJ (by omega)).symm.trans
    ((harmonicBarHodgeStarEquiv o hJ hp hq).trans (harmonicEquiv o hJ (by omega)))

/-- The image of the class of a harmonic form is the class of its conjugate Hodge star. -/
@[simp]
theorem barHodgeStarEquiv_harmonicClass (hp : p + p' = n) (hq : q + q' = n)
    (β : harmonicForms (p := p) (q := q) (l := p' + q') o (by omega)) :
    barHodgeStarEquiv o hJ hp hq (harmonicClass o (by omega) β) =
      harmonicClass o (by omega) (harmonicBarHodgeStarEquiv o hJ hp hq β) := by
  rw [barHodgeStarEquiv, LinearEquiv.trans_apply, ← harmonicEquiv_apply o hJ,
    LinearEquiv.symm_apply_apply, LinearEquiv.trans_apply, harmonicEquiv_apply]

/-- The inverse on Dolbeault cohomology is the signed conjugate star in the other direction. -/
@[simp]
theorem barHodgeStarEquiv_symm_apply (hp : p + p' = n) (hq : q + q' = n)
    (c : dolbeaultCohomology E M ℂ p' q') :
    (barHodgeStarEquiv o hJ hp hq).symm c =
      (-1 : ℂ) ^ ((p + q) * (p' + q')) • barHodgeStarEquiv o hJ (by omega) (by omega) c := by
  rw [barHodgeStarEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm, harmonicBarHodgeStarEquiv_symm_apply, LinearEquiv.map_smul,
    barHodgeStarEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply]

/-- **The square of the conjugate Hodge star on Dolbeault cohomology.** For complementary
total degrees `k = p + q` and `l = p' + q'`, the square acts by `(-1) ^ (k * l)`. -/
@[simp]
theorem barHodgeStarEquiv_barHodgeStarEquiv (hp : p + p' = n) (hq : q + q' = n)
    (c : dolbeaultCohomology E M ℂ p q) :
    barHodgeStarEquiv o hJ (by omega) (by omega) (barHodgeStarEquiv o hJ hp hq c) =
      (-1 : ℂ) ^ ((p + q) * (p' + q')) • c := by
  obtain ⟨β, rfl⟩ := (bijective_harmonicClass (p := p) (q := q) (l := p' + q') o hJ
    (by omega)).surjective c
  rw [barHodgeStarEquiv_harmonicClass, barHodgeStarEquiv_harmonicClass,
    harmonicBarHodgeStarEquiv_harmonicBarHodgeStarEquiv, map_smul]

end dolbeaultCohomology

end TauCeti
