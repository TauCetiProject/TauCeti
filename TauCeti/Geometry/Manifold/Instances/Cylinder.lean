/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Analysis.Normed.Module.Ball.Radial.Equiv
public import TauCeti.Geometry.Manifold.Cone
public import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
public import TauCeti.Geometry.Manifold.Orientation.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Diffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Instances.Sphere.Stereographic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

/-!
# The cylinder over a sphere is the punctured space

Let `V` be a real inner product space of dimension `n + 1`, with unit sphere `Sⁿ`. Polar coordinates
`(u, t) ↦ exp t • u` identify the cylinder `Sⁿ × ℝ` with the punctured space `V ∖ {0}`; the inverse
sends `v` to `(v / ‖v‖, log ‖v‖)`. Both maps are smooth, so this is a diffeomorphism
(`TauCeti.sphereProdRealDiffeomorph`) from the cylinder, modelled on `ℝⁿ × ℝ`, onto the open subset
`V ∖ {0}` of `V`, modelled on `V`. It is the smooth counterpart of Mathlib's
`homeomorphUnitSphereProd`, with the radius read logarithmically.

The exponential polar coordinates `TauCeti.polar`, `(u, t) ↦ exp (t - 1) • u`, which put time `1` on
the unit sphere, are this diffeomorphism followed by the dilation by `exp (-1)`, so they are a local
diffeomorphism of the cylinder into `V` (`TauCeti.isLocalDiffeomorph_polar`).

Pulling back the orientation of `V` along it shows that the cylinder `Sⁿ × ℝ` is orientable,
in particular the cylinder `S¹ × ℝ` over the unit circle of `ℂ`. Mathlib's atlas of the sphere
consists of stereographic charts which are not coherently oriented, so this is not visible from the
charts of the sphere directly.

## Main definitions

* A group acting linearly on `V` acts on the punctured space
  (`TauCeti.coe_smul_puncturedSpace`), smoothly when its action on `V` is smooth.
* `TauCeti.sphereProdRealDiffeomorph`: polar coordinates, the diffeomorphism
  `Sⁿ × ℝ ≃ V ∖ {0}`, `(u, t) ↦ exp t • u`.
* `TauCeti.sphereProdRealDiffeomorphSphereWithoutPoles`: inverse stereographic projection of
  scaled polar coordinates identifies the cylinder with the next-dimensional sphere minus two poles.
* `TauCeti.radialPolarDiffeomorph`: positive-radius coordinates, the diffeomorphism
  `(0, ∞) × Sⁿ ≃ V ∖ {0}`, `(r, u) ↦ r • u`.
* `TauCeti.radialCylinderEndDiffeomorph`: for `0 ≤ R`, the cylinder end with radius greater
  than `R` is diffeomorphic to the exterior of the closed ball of radius `R`.

## Main results

* `TauCeti.contMDiff_smul_coe_sphere`: the map `(u, t) ↦ f(t) u` is `C^m` for a `C^m` function
  `f`; in particular polar coordinates `(u, t) ↦ exp t • u` are smooth
  (`TauCeti.contMDiff_exp_smul_coe_sphere`).
* `TauCeti.coe_sphereProdRealDiffeomorphSphereWithoutPoles_neg`: negating both cylinder
  coordinates gives the antipode on the punctured sphere.
* `TauCeti.isLocalDiffeomorph_polar`: exponential polar coordinates are a local diffeomorphism of
  the cylinder into `V`.
* `TauCeti.mvfderiv_smul_coe_sphere_apply`: the differential of `(u, t) ↦ f(t) u` sends `(v, a)`
  at `(u, t)` to `f(t) v + a f'(t) u`.
* `TauCeti.inner_mvfderiv_smul_coe_sphere`: the map `(u, t) ↦ f(t) u` pulls the inner product of
  `V` back to `f(t)² g_(Sⁿ) + f'(t)² dt²`.
* `TauCeti.one_add_norm_sinh_smul_coe_sphere_sq`: `1 + ‖sinh t • u‖² = cosh² t` on the unit
  sphere.
* `TauCeti.mvfderiv_exp_smul_coe_sphere_apply`: the differential of polar coordinates sends
  `(v, a)` at `(u, t)` to `e^t (v + a u)`.
* `TauCeti.isInvertible_mfderiv_exp_smul_coe_sphere`: polar coordinates have invertible
  differentials.
* `TauCeti.orientable_sphere_prod_real`, `TauCeti.orientable_circle_prod_real`: the cylinders
  `Sⁿ × ℝ` and `S¹ × ℝ` are orientable.
-/

public section

noncomputable section

open Set TopologicalSpace Manifold Metric Module
open scoped Manifold ContDiff InnerProductSpace

namespace TauCeti

/-! ### Linear group actions on the punctured space -/

section Action

variable {V : Type*} [AddMonoid V] [TopologicalSpace V] [T1Space V] {G : Type*} [Group G]
  [DistribMulAction G V]

/-- A group acting linearly on `V` acts on the punctured space `V ∖ {0}`. -/
instance : MulAction G (puncturedSpace V) where
  smul g q := ⟨g • (q : V),
    mem_puncturedSpace.2 ((smul_ne_zero_iff_ne g).2 (mem_puncturedSpace.1 q.property))⟩
  one_smul q := Subtype.ext (one_smul G (q : V))
  mul_smul g h q := Subtype.ext (mul_smul g h (q : V))

@[simp]
theorem coe_smul_puncturedSpace (g : G) (q : puncturedSpace V) :
    ((g • q : puncturedSpace V) : V) = g • (q : V) :=
  (rfl)

end Action

section SmoothAction

variable {V : Type*} [NormedAddCommGroup V] {G : Type*} [Group G] [DistribMulAction G V]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 V] {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace G] [ChartedSpace H G] {n : ℕ∞ω}

/-- A group acting smoothly and linearly on `V` acts smoothly on the punctured space. -/
instance [ContMDiffSMul I 𝓘(𝕜, V) n G V] :
    ContMDiffSMul I 𝓘(𝕜, V) n G (puncturedSpace V) where
  contMDiff_smul := (ContMDiff.subtypeVal_comp_iff (puncturedSpace V) _).1 <|
    contMDiff_smul.comp (contMDiff_fst.prodMk (contMDiff_subtypeVal.comp contMDiff_snd))

/-- Each element of a group acting smoothly and linearly on `V` acts smoothly on the punctured
space. -/
instance [ContMDiffConstSMul 𝓘(𝕜, V) n G V] :
    ContMDiffConstSMul 𝓘(𝕜, V) n G (puncturedSpace V) :=
  ⟨fun g ↦ (ContMDiff.subtypeVal_comp_iff (puncturedSpace V) _).1 <|
    (ContMDiffConstSMul.contMDiff_const_smul g).comp contMDiff_subtypeVal⟩

end SmoothAction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
  [Fact (finrank ℝ V = n + 1)]

/-- For a `C^m` function `f`, the map `(u, t) ↦ f(t) u` from `Sⁿ × ℝ` to `V` is `C^m`. -/
theorem contMDiff_smul_coe_sphere {m : ℕ∞ω} {f : ℝ → ℝ} (hf : ContDiff ℝ m f) :
    ContMDiff ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ, V) m
      (fun p : sphere (0 : V) 1 × ℝ ↦ f p.2 • (p.1 : V)) :=
  (hf.contMDiff.comp contMDiff_snd).smul (contMDiff_coe_sphere.comp contMDiff_fst)

/-- Polar coordinates `(u, t) ↦ exp t • u`, read in `V`, are smooth. -/
theorem contMDiff_exp_smul_coe_sphere {m : ℕ∞ω} :
    ContMDiff ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ, V) m
      (fun p : sphere (0 : V) 1 × ℝ ↦ Real.exp p.2 • (p.1 : V)) :=
  contMDiff_smul_coe_sphere Real.contDiff_exp

/-- **Polar coordinates** on the punctured space: the diffeomorphism `(u, t) ↦ exp t • u` from the
cylinder `Sⁿ × ℝ` onto `V ∖ {0}`, with inverse `v ↦ (v / ‖v‖, log ‖v‖)`. -/
def sphereProdRealDiffeomorph :
    (sphere (0 : V) 1 × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ), 𝓘(ℝ, V)⟯ puncturedSpace V where
  toFun p := ⟨Real.exp p.2 • (p.1 : V), by
    simp [ne_zero_of_mem_unit_sphere p.1, (Real.exp_pos p.2).ne']⟩
  invFun v := (⟨‖(v : V)‖⁻¹ • (v : V), by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 (mem_puncturedSpace.1 v.property))]⟩,
    Real.log ‖(v : V)‖)
  left_inv p := by
    obtain ⟨u, t⟩ := p
    have hu : ‖(u : V)‖ = 1 := norm_eq_of_mem_sphere u
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp [norm_smul, hu, smul_smul, (Real.exp_pos t).ne']
    · simp [norm_smul, hu]
  right_inv v := by
    have hv : ‖(v : V)‖ ≠ 0 := norm_ne_zero_iff.2 (mem_puncturedSpace.1 v.property)
    refine Subtype.ext ?_
    simp [Real.exp_log (lt_of_le_of_ne (norm_nonneg _) hv.symm), smul_smul, mul_inv_cancel₀ hv]
  contMDiff_toFun :=
    (ContMDiff.subtypeVal_comp_iff (puncturedSpace V) _).1 contMDiff_exp_smul_coe_sphere
  contMDiff_invFun := by
    refine ContMDiff.prodMk ?_ ?_
    · refine ContMDiff.codRestrict_sphere (f := fun v : puncturedSpace V => ‖(v : V)‖⁻¹ • (v : V))
        (fun v => (contMDiffAt_subtype_iff (f := fun x : V => ‖x‖⁻¹ • x)).2 ?_) _
      have hv : (v : V) ≠ 0 := mem_puncturedSpace.mp v.property
      exact (((contDiffAt_norm ℝ hv).inv (norm_ne_zero_iff.2 hv)).smul contDiffAt_id).contMDiffAt
    · refine fun v => (contMDiffAt_subtype_iff (f := fun x : V => Real.log ‖x‖)).2 ?_
      have hv : (v : V) ≠ 0 := mem_puncturedSpace.mp v.property
      exact ((contDiffAt_norm ℝ hv).log (norm_ne_zero_iff.2 hv)).contMDiffAt

@[simp]
theorem coe_sphereProdRealDiffeomorph_apply (p : sphere (0 : V) 1 × ℝ) :
    (sphereProdRealDiffeomorph (n := n) p : V) = Real.exp p.2 • (p.1 : V) :=
  (rfl)

@[simp]
theorem coe_sphereProdRealDiffeomorph_symm_apply_fst (v : puncturedSpace V) :
    ((sphereProdRealDiffeomorph (n := n) |>.symm v).1 : V) = ‖(v : V)‖⁻¹ • (v : V) :=
  (rfl)

@[simp]
theorem sphereProdRealDiffeomorph_symm_apply_snd (v : puncturedSpace V) :
    (sphereProdRealDiffeomorph (n := n) |>.symm v).2 = Real.log ‖(v : V)‖ :=
  (rfl)

section SphereWithoutPoles

open scoped TauCeti

variable (k : ℕ) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [Fact (finrank ℝ F = k + 1 + 1)]

local notation "E" => EuclideanSpace ℝ (Fin (k + 1))
local notation "S" => sphere (0 : E) 1
local notation "S'" => sphere (0 : F) 1

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-- The round cylinder is diffeomorphic to the next-dimensional sphere with its two poles
removed, by inverse stereographic projection of scaled polar coordinates. -/
def sphereProdRealDiffeomorphSphereWithoutPoles (v : S') :
    (S × ℝ) ≃ₘ^∞⟮(𝓡 k).prod 𝓘(ℝ), 𝓡 (k + 1)⟯ sphereWithoutPoles v :=
  (sphereProdRealDiffeomorph.trans
    (Diffeomorph.smul 𝓘(ℝ) 𝓘(ℝ, E) ∞ (Units.mk0 (2 : ℝ) two_ne_zero))).trans
    (stereographicPuncturedDiffeomorph v).symm

/-- The punctured-sphere cylinder chart projects its scaled radial coordinate from the pole. -/
@[simp]
theorem coe_sphereProdRealDiffeomorphSphereWithoutPoles_apply (v : S') (p : S × ℝ) :
    (sphereProdRealDiffeomorphSphereWithoutPoles k v p : S') =
      (stereographic' (k + 1) v).symm ((2 * Real.exp p.2) • (p.1 : E)) := by
  simp [sphereProdRealDiffeomorphSphereWithoutPoles, Diffeomorph.coe_trans, Diffeomorph.smul_apply,
    Units.smul_def, smul_smul]

private theorem stereographic'_eq_scaled_cylinder_symm (v : S') (x : sphereWithoutPoles v) :
    let p := (sphereProdRealDiffeomorphSphereWithoutPoles k v).symm x
    stereographic' (k + 1) v (x : S') = (2 * Real.exp p.2) • (p.1 : E) := by
  let p := (sphereProdRealDiffeomorphSphereWithoutPoles k v).symm x
  have h := coe_sphereProdRealDiffeomorphSphereWithoutPoles_apply k v p
  simp only [p, Diffeomorph.apply_symm_apply] at h
  rw [h, (stereographic' (k + 1) v).right_inv (by simp)]

private theorem norm_two_mul_exp_smul_coe_sphere (u : S) (t : ℝ) :
    ‖(2 * Real.exp t) • (u : E)‖ = 2 * Real.exp t := by
  rw [norm_smul_of_nonneg (by positivity : 0 ≤ 2 * Real.exp t),
    norm_eq_of_mem_sphere u, mul_one]

private theorem norm_stereographic'_eq_two_mul_exp_cylinder_symm (v : S')
    (x : sphereWithoutPoles v) :
    ‖stereographic' (k + 1) v (x : S')‖ =
      2 * Real.exp ((sphereProdRealDiffeomorphSphereWithoutPoles k v).symm x).2 := by
  rw [stereographic'_eq_scaled_cylinder_symm k v x, norm_two_mul_exp_smul_coe_sphere]

/-- The sphere coordinate of the inverse chart is the normalized stereographic coordinate. -/
@[simp]
theorem coe_sphereProdRealDiffeomorphSphereWithoutPoles_symm_apply_fst (v : S')
    (x : sphereWithoutPoles v) :
    (((sphereProdRealDiffeomorphSphereWithoutPoles k v).symm x).1 : E) =
      ‖stereographic' (k + 1) v (x : S')‖⁻¹ • stereographic' (k + 1) v (x : S') := by
  let p := (sphereProdRealDiffeomorphSphereWithoutPoles k v).symm x
  have hpos : 0 < 2 * Real.exp p.2 := by positivity
  rw [norm_stereographic'_eq_two_mul_exp_cylinder_symm k v x,
    stereographic'_eq_scaled_cylinder_symm k v x, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

/-- The real coordinate of the inverse chart is the logarithm of half the stereographic norm. -/
@[simp]
theorem sphereProdRealDiffeomorphSphereWithoutPoles_symm_apply_snd (v : S')
    (x : sphereWithoutPoles v) :
    ((sphereProdRealDiffeomorphSphereWithoutPoles k v).symm x).2 =
      Real.log (‖stereographic' (k + 1) v (x : S')‖ / 2) := by
  rw [norm_stereographic'_eq_two_mul_exp_cylinder_symm k v x,
    mul_div_cancel_left₀ _ two_ne_zero, Real.log_exp]

/-- Negating both cylinder coordinates gives the antipode of the corresponding point of the
punctured sphere. -/
theorem coe_sphereProdRealDiffeomorphSphereWithoutPoles_neg (v : S') (p : S × ℝ) :
    (sphereProdRealDiffeomorphSphereWithoutPoles k v (-p.1, -p.2) : S') =
      -(sphereProdRealDiffeomorphSphereWithoutPoles k v p : S') := by
  have hpos : 0 < 2 * Real.exp p.2 := by positivity
  have hscalar : 2 * Real.exp (-p.2) = 4 / (2 * Real.exp p.2) ^ 2 * (2 * Real.exp p.2) := by
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos p.2).ne']
    ring
  have hcoord : (2 * Real.exp (-p.2)) • ((-p.1 : S) : E) =
      -(4 / ‖(2 * Real.exp p.2) • (p.1 : E)‖ ^ 2) • ((2 * Real.exp p.2) • (p.1 : E)) := by
    simp only [coe_neg_sphere, norm_two_mul_exp_smul_coe_sphere, smul_neg, smul_smul,
      neg_mul, neg_smul, hscalar]
  simp only [coe_sphereProdRealDiffeomorphSphereWithoutPoles_apply, hcoord]
  exact stereographic'_symm_neg_inversion v
    (smul_ne_zero hpos.ne' (ne_zero_of_mem_unit_sphere p.1))

end SphereWithoutPoles

section Exterior

open Manifold.Cone (radiusDomain coe_radiusDomain_pos radiusLogDiffeomorph
  radiusLogDiffeomorph_apply coe_radiusLogDiffeomorph_symm_apply)

variable (V)

/-- The part of the positive-radius cylinder whose axial coordinate is greater than `R`. -/
def radialCylinderEnd (R : ℝ) : Opens (radiusDomain × sphere (0 : V) 1) :=
  ⟨{p | R < (p.1 : ℝ)},
    isOpen_lt continuous_const (continuous_subtypeVal.comp continuous_fst)⟩

omit [InnerProductSpace ℝ V] in
/-- Membership in the cylinder end is the strict lower bound on the axial coordinate. -/
@[simp]
theorem mem_radialCylinderEnd {R : ℝ} (p : radiusDomain × sphere (0 : V) 1) :
    p ∈ radialCylinderEnd V R ↔ R < (p.1 : ℝ) :=
  Iff.rfl

variable {V}

/-- The full radial cylinder, with its positive radius coordinate, parametrizes punctured space. -/
def radialPolarDiffeomorph :
    (radiusDomain × sphere (0 : V) 1) ≃ₘ⟮𝓘(ℝ).prod (𝓡 n), 𝓘(ℝ, V)⟯ puncturedSpace V :=
  ((radiusLogDiffeomorph.prodCongr (Diffeomorph.refl (𝓡 n) (sphere (0 : V) 1) ∞)).trans
    (Diffeomorph.prodComm 𝓘(ℝ) (𝓡 n) ℝ (sphere (0 : V) 1) ∞)).trans sphereProdRealDiffeomorph

/-- The radial polar chart multiplies the radius by the unit direction. -/
@[simp]
theorem coe_radialPolarDiffeomorph_apply (p : radiusDomain × sphere (0 : V) 1) :
    (radialPolarDiffeomorph (n := n) p : V) = (p.1 : ℝ) • (p.2 : V) := by
  simp only [radialPolarDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply,
    Diffeomorph.coe_prodCongr, Diffeomorph.coe_prodComm, Prod.map_apply', Prod.swap,
    Diffeomorph.coe_refl, id_eq, coe_sphereProdRealDiffeomorph_apply,
    radiusLogDiffeomorph_apply, Real.exp_log (coe_radiusDomain_pos p.1)]

/-- The inverse polar chart reads the norm as the radius. -/
@[simp]
theorem coe_radialPolarDiffeomorph_symm_apply_fst (x : puncturedSpace V) :
    (((radialPolarDiffeomorph (n := n)).symm x).1 : ℝ) = ‖(x : V)‖ := by
  have hx := norm_pos_iff.mpr (mem_puncturedSpace.mp x.property)
  simp only [radialPolarDiffeomorph, Diffeomorph.symm_trans', Diffeomorph.coe_trans,
    Function.comp_apply, Diffeomorph.prodCongr_symm, Diffeomorph.prodComm_symm,
    Diffeomorph.coe_prodCongr, Diffeomorph.coe_prodComm, Prod.map_apply', Prod.swap,
    coe_radiusLogDiffeomorph_symm_apply, sphereProdRealDiffeomorph_symm_apply_snd, Real.exp_log hx]

/-- The inverse polar chart reads the normalized direction on the unit sphere. -/
@[simp]
theorem coe_radialPolarDiffeomorph_symm_apply_snd (x : puncturedSpace V) :
    (((radialPolarDiffeomorph (n := n)).symm x).2 : V) = ‖(x : V)‖⁻¹ • (x : V) := by
  simp only [radialPolarDiffeomorph, Diffeomorph.symm_trans', Diffeomorph.coe_trans,
    Function.comp_apply, Diffeomorph.prodCongr_symm, Diffeomorph.prodComm_symm,
    Diffeomorph.coe_prodCongr, Diffeomorph.coe_prodComm, Prod.map_apply', Prod.swap,
    Diffeomorph.symm_refl, Diffeomorph.coe_refl, id_eq,
    coe_sphereProdRealDiffeomorph_symm_apply_fst]

/-- Radius and unit direction identify the cylinder end beyond a nonnegative cutoff with the
exterior of the corresponding closed ball. -/
def radialCylinderEndDiffeomorph {R : ℝ} (hR : 0 ≤ R) :
    radialCylinderEnd V R ≃ₘ⟮𝓘(ℝ).prod (𝓡 n), 𝓘(ℝ, V)⟯ normExterior V R :=
  (radialPolarDiffeomorph.subtype (fun p ↦ by
    rw [mem_radialCylinderEnd, Opens.mem_comap, ContinuousMap.coe_mk]
    rw [mem_normExterior, coe_radialPolarDiffeomorph_apply,
      ← Manifold.Cone.parametrization_def ((↑) : sphere (0 : V) 1 → V) p,
      Manifold.Cone.norm_parametrization_coe_sphere])).trans
    (Diffeomorph.nestedOpen (normExterior_le_puncturedSpace hR))

/-- The exterior coordinate map sends an axial coordinate and unit direction to their product. -/
@[simp]
theorem coe_radialCylinderEndDiffeomorph_apply {R : ℝ} (hR : 0 ≤ R)
    (p : radialCylinderEnd V R) :
    (radialCylinderEndDiffeomorph (n := n) hR p : V) = (p.val.1 : ℝ) • (p.val.2 : V) := by
  simp only [radialCylinderEndDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply,
    Diffeomorph.nestedOpen_apply, Diffeomorph.subtype_apply_coe, coe_radialPolarDiffeomorph_apply]

/-- The inverse exterior chart reads the norm as the axial coordinate. -/
@[simp]
theorem coe_radialCylinderEndDiffeomorph_symm_apply_fst {R : ℝ}
    (hR : 0 ≤ R) (x : normExterior V R) :
    (((radialCylinderEndDiffeomorph (n := n) hR).symm x).val.1 : ℝ) = ‖(x : V)‖ := by
  simp only [radialCylinderEndDiffeomorph, Diffeomorph.symm_trans', Diffeomorph.coe_trans,
    Function.comp_apply, Diffeomorph.subtype_symm_apply_coe, Diffeomorph.nestedOpen_symm_apply,
    coe_radialPolarDiffeomorph_symm_apply_fst]

/-- The inverse exterior chart reads the normalized direction as the sphere coordinate. -/
@[simp]
theorem coe_radialCylinderEndDiffeomorph_symm_apply_snd {R : ℝ}
    (hR : 0 ≤ R) (x : normExterior V R) :
    (((radialCylinderEndDiffeomorph (n := n) hR).symm x).val.2 : V) =
      ‖(x : V)‖⁻¹ • (x : V) := by
  simp only [radialCylinderEndDiffeomorph, Diffeomorph.symm_trans', Diffeomorph.coe_trans,
    Function.comp_apply, Diffeomorph.subtype_symm_apply_coe, Diffeomorph.nestedOpen_symm_apply,
    coe_radialPolarDiffeomorph_symm_apply_snd]

end Exterior

/-- Exponential polar coordinates are polar coordinates followed by the dilation by `exp (-1)`. -/
theorem polar_eq_exp_neg_one_smul_sphereProdRealDiffeomorph (p : sphere (0 : V) 1 × ℝ) :
    polar p = Real.exp (-1) • (sphereProdRealDiffeomorph (n := n) p : V) := by
  rw [polar_apply, coe_sphereProdRealDiffeomorph_apply, smul_smul, ← Real.exp_add, neg_add_eq_sub]

/-- **Exponential polar coordinates are a local diffeomorphism**: `TauCeti.polar`,
`(u, t) ↦ exp (t - 1) • u`, is a smooth local diffeomorphism from the cylinder `Sⁿ × ℝ` into `V`. -/
theorem isLocalDiffeomorph_polar :
    IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ, V) ∞ (polar (V := V)) := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  let L : V ≃L[ℝ] V :=
    (LinearEquiv.smulOfNeZero ℝ V _ (Real.exp_pos (-1)).ne').toContinuousLinearEquiv
  have h : polar (V := V) = L ∘ Subtype.val ∘ sphereProdRealDiffeomorph (n := n) :=
    funext fun p => by
      rw [polar_eq_exp_neg_one_smul_sphereProdRealDiffeomorph (n := n), Function.comp_apply,
        Function.comp_apply, LinearEquiv.coe_toContinuousLinearEquiv',
        LinearEquiv.smulOfNeZero_apply]
  rw [h]
  -- `IsLocalDiffeomorphAt.comp` takes the target model of the outer map as its first explicit
  -- argument, so the two local diffeomorphisms are passed by name.
  exact fun p => IsLocalDiffeomorphAt.comp (hf := IsLocalDiffeomorphAt.comp
    (hf := sphereProdRealDiffeomorph.isLocalDiffeomorph p) (hg := isLocalDiffeomorph_subtype_val _))
    (hg := L.toDiffeomorph.isLocalDiffeomorph _)

/-- The differential of the map `(u, t) ↦ f(t) u` from `Sⁿ × ℝ` to `V`: a tangent vector `(v, a)` at
`(u, t)` is sent to `f(t) v + a f'(t) u`, where `v` is read in `V`. -/
theorem mvfderiv_smul_coe_sphere_apply {f : ℝ → ℝ} (p : sphere (0 : V) 1 × ℝ)
    (hf : DifferentiableAt ℝ f p.2) (v : TangentSpace ((𝓡 n).prod 𝓘(ℝ)) p) :
    mvfderiv ((𝓡 n).prod 𝓘(ℝ)) (fun q : sphere (0 : V) 1 × ℝ ↦ f q.2 • (q.1 : V)) p v =
      f p.2 • mvfderiv (𝓡 n) ((↑) : sphere (0 : V) 1 → V) p.1
          (Manifold.tangentSpaceProdEquiv p v).1 +
        (deriv f p.2 * NormedSpace.fromTangentSpace p.2 (Manifold.tangentSpaceProdEquiv p v).2) •
          (p.1 : V) := by
  have hι := (contMDiff_coe_sphere (E := V) (n := n) (m := 1) p.1).mdifferentiableAt one_ne_zero
  -- The factors are the compositions `(↑) ∘ Prod.fst` and `f ∘ Prod.snd`, and the components of
  -- `Manifold.tangentSpaceProdEquiv p v` are those of `v` by definition.
  have h₁ : mvfderiv ((𝓡 n).prod 𝓘(ℝ)) (fun q : sphere (0 : V) 1 × ℝ ↦ (q.1 : V)) p v =
      mvfderiv (𝓡 n) ((↑) : sphere (0 : V) 1 → V) p.1 (Manifold.tangentSpaceProdEquiv p v).1 := by
    rw [Manifold.tangentSpaceProdEquiv_apply]
    exact mvfderiv_comp_fst_apply _ p v
  have h₂ : mvfderiv ((𝓡 n).prod 𝓘(ℝ)) (fun q : sphere (0 : V) 1 × ℝ ↦ f q.2) p v =
      deriv f p.2 * NormedSpace.fromTangentSpace p.2 (Manifold.tangentSpaceProdEquiv p v).2 := by
    rw [Manifold.tangentSpaceProdEquiv_apply, mul_comm]
    exact mvfderiv_comp_snd_apply_eq_smul_deriv f p v
  have hd₁ : MDifferentiableAt ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ, V)
      (fun q : sphere (0 : V) 1 × ℝ ↦ (q.1 : V)) p := hι.comp p mdifferentiableAt_fst
  have hd₂ : MDifferentiableAt ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ)
      (fun q : sphere (0 : V) 1 × ℝ ↦ f q.2) p :=
    hf.mdifferentiableAt.comp p mdifferentiableAt_snd
  rw [mvfderiv_fun_smul hd₂ hd₁]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, h₁, h₂]

/-- The map `(u, t) ↦ f(t) u` from `Sⁿ × ℝ` to `V` pulls the inner product of `V` back to
`f(t)² g_(Sⁿ) + f'(t)² dt²`: tangent vectors `(v, a)` and `(v', a')` at `(u, t)` are paired to
`f(t)² ⟪v, v'⟫ + f'(t)² a a'`, where `v` and `v'` are read in `V`. -/
theorem inner_mvfderiv_smul_coe_sphere {f : ℝ → ℝ} (p : sphere (0 : V) 1 × ℝ)
    (hf : DifferentiableAt ℝ f p.2) (v v' : TangentSpace ((𝓡 n).prod 𝓘(ℝ)) p) :
    ⟪mvfderiv ((𝓡 n).prod 𝓘(ℝ)) (fun q : sphere (0 : V) 1 × ℝ ↦ f q.2 • (q.1 : V)) p v,
      mvfderiv ((𝓡 n).prod 𝓘(ℝ)) (fun q : sphere (0 : V) 1 × ℝ ↦ f q.2 • (q.1 : V)) p v'⟫_ℝ =
      f p.2 ^ 2 * ⟪mvfderiv (𝓡 n) ((↑) : sphere (0 : V) 1 → V) p.1
          (Manifold.tangentSpaceProdEquiv p v).1,
        mvfderiv (𝓡 n) ((↑) : sphere (0 : V) 1 → V) p.1 (Manifold.tangentSpaceProdEquiv p v').1⟫_ℝ +
        deriv f p.2 ^ 2 * (NormedSpace.fromTangentSpace p.2 (Manifold.tangentSpaceProdEquiv p v).2 *
          NormedSpace.fromTangentSpace p.2 (Manifold.tangentSpaceProdEquiv p v').2) := by
  have hu : ⟪(p.1 : V), (p.1 : V)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p.1, one_pow]
  have h₁ : ⟪mvfderiv (𝓡 n) ((↑) : sphere (0 : V) 1 → V) p.1 (Manifold.tangentSpaceProdEquiv p v).1,
      (p.1 : V)⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_coe_mvfderiv_subtypeVal_sphere p.1 _
  have h₂ := inner_coe_mvfderiv_subtypeVal_sphere p.1 (Manifold.tangentSpaceProdEquiv p v').1
  rw [mvfderiv_smul_coe_sphere_apply p hf, mvfderiv_smul_coe_sphere_apply p hf]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, h₁, h₂,
    hu]
  ring

/-- For `u` in the unit sphere, `1 + ‖sinh t • u‖² = cosh² t`: the identity behind the polar
coordinates `(u, t) ↦ sinh t • u` of hyperbolic space. -/
theorem one_add_norm_sinh_smul_coe_sphere_sq (t : ℝ) (u : sphere (0 : V) 1) :
    1 + ‖Real.sinh t • (u : V)‖ ^ 2 = Real.cosh t ^ 2 := by
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, sq_abs, Real.cosh_sq]
  ring

/-- The differential of polar coordinates `(u, t) ↦ e^t u`, the map underlying
`TauCeti.sphereProdRealDiffeomorph`: a tangent vector `(v, a)` at `(u, t)` is sent to
`e^t (v + a u)`, where `v` is read in `V`. -/
theorem mvfderiv_exp_smul_coe_sphere_apply (p : sphere (0 : V) 1 × ℝ)
    (v : TangentSpace ((𝓡 n).prod 𝓘(ℝ)) p) :
    mvfderiv ((𝓡 n).prod 𝓘(ℝ)) (fun q : sphere (0 : V) 1 × ℝ ↦ Real.exp q.2 • (q.1 : V)) p v =
      Real.exp p.2 • (mvfderiv (𝓡 n) ((↑) : sphere (0 : V) 1 → V) p.1
          (Manifold.tangentSpaceProdEquiv p v).1 +
        NormedSpace.fromTangentSpace p.2 (Manifold.tangentSpaceProdEquiv p v).2 • (p.1 : V)) := by
  rw [mvfderiv_smul_coe_sphere_apply p (Real.differentiable_exp p.2), Real.deriv_exp, smul_add,
    smul_smul]

/-- The differential of polar coordinates `(u, t) ↦ e^t u` is invertible. -/
theorem isInvertible_mfderiv_exp_smul_coe_sphere (p : sphere (0 : V) 1 × ℝ) :
    (mfderiv ((𝓡 n).prod 𝓘(ℝ)) 𝓘(ℝ, V)
      (fun q : sphere (0 : V) 1 × ℝ ↦ Real.exp q.2 • (q.1 : V)) p).IsInvertible := by
  -- Polar coordinates are the diffeomorphism `sphereProdRealDiffeomorph` onto the punctured space,
  -- followed by its inclusion into `V`, whose differential is the identification
  -- `tangentSpaceOpenEquiv`.
  rw [show (fun q : sphere (0 : V) 1 × ℝ ↦ Real.exp q.2 • (q.1 : V)) =
    Subtype.val ∘ sphereProdRealDiffeomorph (n := n) from rfl]
  exact isInvertible_mfderiv_comp (by rw [Manifold.mfderiv_subtype_val]; exact ⟨_, rfl⟩)
    (sphereProdRealDiffeomorph.isInvertible_mfderiv (by simp))

/-- **The cylinder `Sⁿ × ℝ` is orientable**: pull back the orientation of `V` along polar
coordinates `TauCeti.sphereProdRealDiffeomorph`. -/
instance orientable_sphere_prod_real :
    Orientable ((𝓡 n).prod 𝓘(ℝ)) (sphere (0 : V) 1 × ℝ) := by
  have : FiniteDimensional ℝ V := .of_fact_finrank_eq_succ n
  have hk : finrank ℝ V = finrank ℝ (EuclideanSpace ℝ (Fin n) × ℝ) := by
    simp [Fact.out (p := finrank ℝ V = n + 1)]
  have hι : Fintype.card (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n) × ℝ))) = finrank ℝ V :=
    (Fintype.card_fin _).trans hk.symm
  -- The constant orientation of `V`, restricted to the punctured space.
  let o : Manifold.Orientation 𝓘(ℝ, V) (puncturedSpace V) _ :=
    (Manifold.Orientation.model (I := 𝓘(ℝ, V)) (finBasisOfFinrankEq ℝ V hk).orientation hι).pullback
      contMDiff_subtypeVal (fun x => ⟨_, (Manifold.mfderiv_subtype_val x).symm⟩) hι
  exact ⟨⟨o.pullback (sphereProdRealDiffeomorph.contMDiff.of_le (by simp))
    (fun x => sphereProdRealDiffeomorph.isInvertible_mfderiv (x := x) (by simp))
    (Fintype.card_fin _)⟩⟩

attribute [local instance] finrank_real_complex_fact' in
/-- **The cylinder `S¹ × ℝ` is orientable**, the case of the unit circle of `ℂ`. -/
instance orientable_circle_prod_real : Orientable ((𝓡 1).prod 𝓘(ℝ)) (Circle × ℝ) :=
  inferInstanceAs (Orientable ((𝓡 1).prod 𝓘(ℝ)) (sphere (0 : ℂ) 1 × ℝ))

end TauCeti
