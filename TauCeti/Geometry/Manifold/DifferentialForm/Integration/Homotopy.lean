/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.DifferentialForm.Stokes
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.Instances.Icc
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.MeasureTheory.Function.Jacobian.Plane

/-!
# Integrals of two-forms over rectangles and their homotopy invariance

The integral of a two-form `φ` on a manifold `M` over a map `u : ℝ × ℝ → M` on the rectangle with
opposite corners `a` and `b` is

`∫_u φ = ∫_{a.1}^{b.1} ∫_{a.2}^{b.2} φ_{u(s, t)}(∂_s u, ∂_t u) dt ds`,

the iterated integral of the pullback `u^* φ` against the coordinate orientation of the plane
(`TauCeti.rectangleIntegral`). For a symplectic form this is the symplectic area of `u`. When
`u(s, ·)` is a loop for every `s`, so that `u` is a cylinder between the loops `u(a.1, ·)` and
`u(b.1, ·)`, it is the area term `∫ ū^* ω` of the Hamiltonian action functional on the free loop
space, in which `ū` joins a loop to a reference loop; and when one of these loops is constant,
`u` is a cap of the other.

The basic property of these integrals is **Stokes' formula for a homotopy**. Let `φ` be closed and
let `Φ : (ℝ × ℝ) × ℝ → M` be a `C²` family of maps `Φ(·, c)` of the plane. The integral of the
closed form `Φ^* φ` over the boundary of the cube `[a, b] × [0, 1]` vanishes, so the difference of
the integrals over the top face `Φ(·, 1)` and the bottom face `Φ(·, 0)` is a signed sum of the
integrals over the four side faces, swept out by the four edges of the rectangle during the
homotopy (`TauCeti.rectangleIntegral_sub_rectangleIntegral_eq_sides`). A side face contributes
nothing when it is degenerate: when its edge stays fixed during the homotopy, or remains a
constant path. Indeed the integral over any map that only depends on one of the two coordinates
vanishes (`TauCeti.rectangleIntegral_comp_fst`, `TauCeti.rectangleIntegral_comp_snd`). Hence the
integral over a cylinder is invariant under homotopies through cylinders whose boundary loops are
each either fixed or constant (`TauCeti.rectangleIntegral_eq_of_homotopy`). This covers homotopies
of cylinders relative to their boundary loops, homotopies of caps relative to the capped loop, and
homotopies of spheres presented as cylinders between constant loops. More generally, the edge
`t = b.2` may be the image of the edge `t = a.2` under a map `f` with `f^* φ = φ`, so that each
`t ↦ Φ((s, t), c)` is an `f`-seamed path: the two side faces swept out by these edges then have the
same integral (`TauCeti.rectangleIntegral_eq_of_seamedHomotopy`). It is the analytic input for
showing that the Hamiltonian action of a loop, or of a path seamed by a symplectomorphism, does
not depend on the choice of cylinder or cap within a homotopy class.

This is the two-dimensional analogue of the line integral `TauCeti.pathIntegral`: it integrates
along an arbitrary map of the plane, without the integrability conditions of the integral of a top
form over the rectangle manifold. Like the line integral, it is additive over adjacent rectangles
(`TauCeti.rectangleIntegral_add_adjacent_fst`, in `Integration.Cylinder`), invariant under `C¹`
reparametrization (`TauCeti.rectangleIntegral_comp_prodMap`, in the first coordinate, and
`TauCeti.rectangleIntegral_comp_prodMap_of_contDiff` for a `C¹` function) and under translation
of the plane together with the rectangle (`TauCeti.rectangleIntegral_comp_add_right`), and the two
are
related by Stokes' formula: the integral of an exact form `dα` over a map of a rectangle is the
signed sum of the line integrals of `α` along the images of the four edges
(`TauCeti.rectangleIntegral_mextDeriv`).

The proof pulls `φ` back to the flat form `ψ = Φ^* φ` on `(ℝ × ℝ) × ℝ`, which is closed because
pullback commutes with the exterior derivative, and expresses the integral over each face of the
cube as an iterated integral of `ψ` by the chain rule. The flat statement is Stokes' formula on the
boundary of a cube (`TauCeti.integral2_slice_sub_eq_sides`), proved with the cylinder homotopy
operator and Stokes' formula on a rectangle; no Stokes theorem on a manifold with corners is used.

The homotopy operator `h` of the cylinder `M × [0, 1]` (`TauCeti.homotopyOperator`) is related to
these integrals by the rectangle swept out by a curve: for a continuous two-form `β` on the
cylinder and a curve `γ`, the line integral of `h β` along `γ` is minus the integral of `β` over
`(s, t) ↦ (γ s, t)` (`TauCeti.pathIntegral_homotopyOperator`), the sign recording that `h`
contracts with `∂ₜ` first.

## Main definitions

* `TauCeti.rectangleIntegral φ u a b`: the integral of the two-form `φ` over the map `u` on the
  rectangle with opposite corners `a` and `b`.

## Main results

* `TauCeti.IsSmoothForm.setIntegral_eq_rectangleIntegral`: for a continuous form and a `C¹` map,
  the integral is the integral of `φ_{u(z)}(∂_s u, ∂_t u)` over the rectangle (Fubini).
* `TauCeti.rectangleIntegral_mpullback`: naturality under pullback of forms.
* `TauCeti.rectangleIntegral_congr`: the integral only depends on the map on the closed rectangle.
* `TauCeti.rectangleIntegral_comp_fst`, `TauCeti.rectangleIntegral_comp_snd`: the integral over a
  map depending on only one coordinate vanishes.
* `TauCeti.rectangleIntegral_const`: the integral over a constant map vanishes.
* `TauCeti.rectangleIntegral_comp_real`: the integral over a map factoring through a
  differentiable real function vanishes.
* `TauCeti.mpullback_comp_apply_eq_det_smul`: the integrand along `u ∘ v`, for a map `v` of the
  plane, is the integrand along `u` scaled by the Jacobian determinant of `v`.
* `TauCeti.integral_apply_mfderiv_image`: so the integral of `u^* φ` over `v '' s` is that of
  `(u ∘ v)^* φ` over `s`, for `v` injective on `s` with nonnegative Jacobian determinant.
* `TauCeti.rectangleIntegral_comp_eq_zero_of_det_eq_zero`: the integral over `u ∘ v` vanishes
  when the Jacobian determinant of `v` does, and
  `TauCeti.rectangleIntegral_comp_eq_zero_of_sq_add_sq_eq` when `v` factors through a circle of
  the plane.
* `TauCeti.rectangleIntegral_comp_prodMap`: reparametrization invariance in the first coordinate,
  and `TauCeti.rectangleIntegral_comp_prodMap_of_contDiff` for a `C¹` change of parameter;
  `TauCeti.rectangleIntegral_comp_prodMap_of_contMDiffOn` for a map only `C¹` on an open set
  containing a rectangle into whose first factor `σ` maps `[[a.1, b.1]]`.
* `TauCeti.rectangleIntegral_mextDeriv`: Stokes' formula for the integral of an exact form, in
  terms of line integrals along the edges.
* `TauCeti.hasDerivAt_pathIntegral_slice`: the derivative in `s` of the line integral of `α` along
  the loops `u(s, ·)` of a cylinder is the integral of `dα(∂ₛu, ∂ₜu)` along the loop.
* `TauCeti.pathIntegral_eq_of_mextDeriv_eq_zero`: a closed one-form has the same line integral
  along all the loops `u(s, ·)` of a cylinder.
* `TauCeti.rectangleIntegral_sub_rectangleIntegral_eq_sides`: Stokes' formula for a homotopy of
  maps of a rectangle, for a closed form.
* `TauCeti.rectangleIntegral_eq_of_seamedHomotopy`: homotopy invariance of the integral of a
  closed form `φ` over a map whose edge `t = b.2` is the image of its edge `t = a.2` under a map
  preserving `φ`, with boundary paths that stay fixed or constant.
* `TauCeti.rectangleIntegral_eq_of_homotopy`: homotopy invariance of the integral of a closed form
  over a cylinder whose boundary loops stay fixed or constant.
* `TauCeti.pathIntegral_homotopyOperator`: the line integral of the homotopy operator along a
  curve is minus the integral over the rectangle the curve sweeps in the time direction.

## References

* R. Bott and L. W. Tu, *Differential Forms in Algebraic Topology*, GTM 82, Springer, 1982, §4
  (the homotopy operator and homotopy invariance).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS, 2012,
  the chapter on Floer homology (the symplectic action and its dependence on the cylinder).
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1 (the action functional on contractible loops).
-/

public section

noncomputable section

open Set MeasureTheory
open scoped Manifold Interval ContDiff Topology

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The integral of a two-form `φ` over a map `u : ℝ × ℝ → M` on the rectangle with opposite
corners `a` and `b`, oriented by the coordinates `(s, t)` of the plane: the iterated integral
`∫_{a.1}^{b.1} ∫_{a.2}^{b.2} φ_{u(s, t)}(∂_s u, ∂_t u) dt ds` of the pullback `u^* φ` evaluated on
the coordinate vectors. Exchanging the two corners in one coordinate changes its sign. -/
def rectangleIntegral (φ : RoughForm I M F 2) (u : ℝ × ℝ → M) (a b : ℝ × ℝ) : F :=
  ∫ s in a.1..b.1, ∫ t in a.2..b.2, mpullback 𝓘(ℝ, ℝ × ℝ) I u φ (s, t) ![(1, 0), (0, 1)]

/-- The defining formula of `TauCeti.rectangleIntegral`. -/
theorem rectangleIntegral_def (φ : RoughForm I M F 2) (u : ℝ × ℝ → M) (a b : ℝ × ℝ) :
    rectangleIntegral φ u a b =
      ∫ s in a.1..b.1, ∫ t in a.2..b.2, mpullback 𝓘(ℝ, ℝ × ℝ) I u φ (s, t) ![(1, 0), (0, 1)] :=
  (rfl)

/-- The integral over a map `u` is the iterated integral of `φ` on the partial derivatives
of `u`. -/
theorem rectangleIntegral_eq (φ : RoughForm I M F 2) (u : ℝ × ℝ → M) (a b : ℝ × ℝ) :
    rectangleIntegral φ u a b = ∫ s in a.1..b.1, ∫ t in a.2..b.2,
      φ (u (s, t)) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u (s, t) (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) I u (s, t) (0, 1)] := by
  refine intervalIntegral.integral_congr fun s _ ↦ intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [mpullback_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The integrand `φ_{f(z)}(∂_s f, ∂_t f)` of the integral over `f` at `z` only depends on the
germ of `f` at `z`. -/
theorem apply_mfderiv_congr_of_eventuallyEq (φ : RoughForm I M F 2) {f g : ℝ × ℝ → M}
    {z : ℝ × ℝ} (h : f =ᶠ[𝓝 z] g) :
    φ (f z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I f z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I f z (0, 1)] =
      φ (g z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I g z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I g z (0, 1)] :=
  (mpullback_apply_pair (I := 𝓘(ℝ, ℝ × ℝ)) f φ z (1, 0) (0, 1)).symm.trans
    ((congrArg (fun η ↦ η ![(1, 0), (0, 1)]) (h.mpullback_eq (I := 𝓘(ℝ, ℝ × ℝ)) φ)).trans
      (mpullback_apply_pair (I := 𝓘(ℝ, ℝ × ℝ)) g φ z (1, 0) (0, 1)))

/-- The integrand `φ_{f(z)}(∂_s f, ∂_t f)` of the integral over `f` only depends on the germ of
`f`: on a measurable set near each point of which `f` and `g` agree, the integrands of `f` and `g`
have the same integral. -/
theorem setIntegral_apply_mfderiv_congr (φ : RoughForm I M F 2) {f g : ℝ × ℝ → M}
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (h : ∀ z ∈ s, f =ᶠ[𝓝 z] g) :
    ∫ z in s, φ (f z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I f z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I f z (0, 1)] =
      ∫ z in s, φ (g z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I g z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I g z (0, 1)] :=
  setIntegral_congr_fun hs fun z hz ↦ apply_mfderiv_congr_of_eventuallyEq φ (h z hz)

/-- For a continuous form `φ` and a `C¹` map `u`, the integral over `u` on a rectangle is, by
Fubini, the integral of `φ_{u(z)}(∂_s u, ∂_t u)` over the rectangle. -/
theorem IsSmoothForm.setIntegral_eq_rectangleIntegral [IsManifold I 1 M] {φ : RoughForm I M F 2}
    (hφ : IsSmoothForm I 0 φ) {u : ℝ × ℝ → M}
    (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {a b : ℝ × ℝ} (hab : a ≤ b) :
    ∫ z in Icc a b, φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0),
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] = rectangleIntegral φ u a b := by
  have hint := (hφ.continuous_apply_mfderiv hu (1, 0) (0, 1)).continuousOn.integrableOn_compact
    (μ := volume) (isCompact_Icc (a := a) (b := b))
  -- Fubini, on the rectangle written as a product of intervals.
  rw [Icc_prod_eq, Measure.volume_eq_prod] at hint ⊢
  rw [setIntegral_prod _ hint, rectangleIntegral_eq, intervalIntegral.integral_of_le hab.1,
    ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun s _ ↦ ?_
  rw [intervalIntegral.integral_of_le hab.2, ← integral_Icc_eq_integral_Ioc]

/-- The integral is natural under pullback of forms. Differentiability is only needed on the
open rectangle, since its boundary is a null set. -/
theorem rectangleIntegral_mpullback {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] {f : M → M'} (φ : RoughForm I' M' F 2) {u : ℝ × ℝ → M} {a b : ℝ × ℝ}
    (hf : ∀ z ∈ uIoo a.1 b.1 ×ˢ uIoo a.2 b.2, MDifferentiableAt I I' f (u z))
    (hu : ∀ z ∈ uIoo a.1 b.1 ×ˢ uIoo a.2 b.2, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z) :
    rectangleIntegral (mpullback I I' f φ) u a b = rectangleIntegral φ (f ∘ u) a b :=
  intervalIntegral.integral_congr_uIoo fun s hs ↦ intervalIntegral.integral_congr_uIoo fun t ht ↦
    by rw [mpullback_comp_at (hu _ ⟨hs, ht⟩) (hf _ ⟨hs, ht⟩)]

/-- The integral only depends on the map on the closed rectangle. -/
theorem rectangleIntegral_congr {φ : RoughForm I M F 2} {u v : ℝ × ℝ → M} {a b : ℝ × ℝ}
    (h : EqOn u v ([[a.1, b.1]] ×ˢ [[a.2, b.2]])) :
    rectangleIntegral φ u a b = rectangleIntegral φ v a b := by
  -- The maps agree near every interior point, so their pullbacks agree there; the boundary of
  -- the rectangle is a null set.
  have hne (x y : ℝ) : ∀ᵐ r ∂volume, r ≠ max x y := by
    simpa using (countable_singleton (max x y)).ae_notMem volume
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hne a.1 b.1] with s hs₁ hs₂
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hne a.2 b.2] with t ht₁ ht₂
  have hmem : Ioo (min a.1 b.1) (max a.1 b.1) ×ˢ Ioo (min a.2 b.2) (max a.2 b.2) ∈ 𝓝 (s, t) :=
    prod_mem_nhds (Ioo_mem_nhds hs₂.1 (lt_of_le_of_ne hs₂.2 hs₁))
      (Ioo_mem_nhds ht₂.1 (lt_of_le_of_ne ht₂.2 ht₁))
  exact congrFun (congrArg DFunLike.coe ((Filter.eventuallyEq_of_mem hmem
    (h.mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))).mpullback_eq φ)) _

/-- For a continuous form `φ` and a map `u` which agrees on a closed rectangle with a `C¹` map of
the plane, the integral over `u` on the rectangle is the integral of `φ_{u(z)}(∂_s u, ∂_t u)` over
the rectangle. The map `u` itself need only be differentiable in the interior of the rectangle, as
for a map read through a chart that is only defined up to the boundary. -/
theorem IsSmoothForm.setIntegral_eq_rectangleIntegral_of_eqOn [IsManifold I 1 M]
    {φ : RoughForm I M F 2} (hφ : IsSmoothForm I 0 φ) {u v : ℝ × ℝ → M}
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v) {a b : ℝ × ℝ} (hab : a ≤ b) (h : EqOn u v (Icc a b)) :
    ∫ z in Icc a b, φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0),
      mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] = rectangleIntegral φ u a b := by
  -- The maps agree near every point of the open rectangle, which has full measure in the closed
  -- one.
  have hsub : Ioo a.1 b.1 ×ˢ Ioo a.2 b.2 ⊆ Icc a b :=
    fun w hw ↦ ⟨⟨hw.1.1.le, hw.2.1.le⟩, ⟨hw.1.2.le, hw.2.2.le⟩⟩
  have hae : Ioo a.1 b.1 ×ˢ Ioo a.2 b.2 =ᵐ[volume] Icc a b := by
    rw [Icc_prod_eq, Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  calc _ = ∫ z in Ioo a.1 b.1 ×ˢ Ioo a.2 b.2, φ (v z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (1, 0),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I v z (0, 1)] := by
        rw [setIntegral_congr_set hae.symm]
        exact setIntegral_apply_mfderiv_congr φ (measurableSet_Ioo.prod measurableSet_Ioo)
          fun z hz ↦ Filter.eventuallyEq_of_mem ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz)
            (h.mono hsub)
    _ = rectangleIntegral φ v a b := by
        rw [setIntegral_congr_set hae, hφ.setIntegral_eq_rectangleIntegral hv hab]
    _ = rectangleIntegral φ u a b := rectangleIntegral_congr fun z hz ↦ (h (by
        rw [uIcc_of_le hab.1, uIcc_of_le hab.2] at hz
        exact ⟨⟨hz.1.1, hz.2.1⟩, ⟨hz.1.2, hz.2.2⟩⟩)).symm

/-- The integral of the zero form vanishes. -/
@[simp]
theorem rectangleIntegral_zero (u : ℝ × ℝ → M) (a b : ℝ × ℝ) :
    rectangleIntegral (0 : RoughForm I M F 2) u a b = 0 := by
  simp [rectangleIntegral_def]

/-- The integral of the negative of a form is the negative of its integral. -/
@[simp]
theorem rectangleIntegral_neg (φ : RoughForm I M F 2) (u : ℝ × ℝ → M) (a b : ℝ × ℝ) :
    rectangleIntegral (-φ) u a b = -rectangleIntegral φ u a b := by
  simp [rectangleIntegral_eq, intervalIntegral.integral_neg]

/-- The integral is linear in the coefficients for scalar multiplication. -/
@[simp]
theorem rectangleIntegral_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (c : 𝕜) (φ : RoughForm I M F 2) (u : ℝ × ℝ → M) (a b : ℝ × ℝ) :
    rectangleIntegral (c • φ) u a b = c • rectangleIntegral φ u a b := by
  simp [rectangleIntegral_eq, intervalIntegral.integral_smul]

/-- The integral of a sum of forms is the sum of the integrals, as soon as, for both forms, the
inner integrands are interval integrable for every `s` between `a.1` and `b.1` and the inner
integrals are interval integrable in `s`. -/
theorem rectangleIntegral_add {φ ψ : RoughForm I M F 2} {u : ℝ × ℝ → M} {a b : ℝ × ℝ}
    (hφ : ∀ s ∈ [[a.1, b.1]], IntervalIntegrable
      (fun t ↦ mpullback 𝓘(ℝ, ℝ × ℝ) I u φ (s, t) ![(1, 0), (0, 1)]) volume a.2 b.2)
    (hψ : ∀ s ∈ [[a.1, b.1]], IntervalIntegrable
      (fun t ↦ mpullback 𝓘(ℝ, ℝ × ℝ) I u ψ (s, t) ![(1, 0), (0, 1)]) volume a.2 b.2)
    (hφ' : IntervalIntegrable (fun s ↦ ∫ t in a.2..b.2,
      mpullback 𝓘(ℝ, ℝ × ℝ) I u φ (s, t) ![(1, 0), (0, 1)]) volume a.1 b.1)
    (hψ' : IntervalIntegrable (fun s ↦ ∫ t in a.2..b.2,
      mpullback 𝓘(ℝ, ℝ × ℝ) I u ψ (s, t) ![(1, 0), (0, 1)]) volume a.1 b.1) :
    rectangleIntegral (φ + ψ) u a b = rectangleIntegral φ u a b + rectangleIntegral ψ u a b := by
  simp only [rectangleIntegral_def, map_add, Pi.add_apply,
    _root_.add_apply]
  rw [← intervalIntegral.integral_add hφ' hψ']
  exact intervalIntegral.integral_congr fun s hs ↦ intervalIntegral.integral_add (hφ s hs) (hψ s hs)

/-- The integral of a difference of forms is the difference of the integrals, as soon as, for both
forms, the inner integrands are interval integrable for every `s` between `a.1` and `b.1` and the
inner integrals are interval integrable in `s`. -/
theorem rectangleIntegral_sub {φ ψ : RoughForm I M F 2} {u : ℝ × ℝ → M} {a b : ℝ × ℝ}
    (hφ : ∀ s ∈ [[a.1, b.1]], IntervalIntegrable
      (fun t ↦ mpullback 𝓘(ℝ, ℝ × ℝ) I u φ (s, t) ![(1, 0), (0, 1)]) volume a.2 b.2)
    (hψ : ∀ s ∈ [[a.1, b.1]], IntervalIntegrable
      (fun t ↦ mpullback 𝓘(ℝ, ℝ × ℝ) I u ψ (s, t) ![(1, 0), (0, 1)]) volume a.2 b.2)
    (hφ' : IntervalIntegrable (fun s ↦ ∫ t in a.2..b.2,
      mpullback 𝓘(ℝ, ℝ × ℝ) I u φ (s, t) ![(1, 0), (0, 1)]) volume a.1 b.1)
    (hψ' : IntervalIntegrable (fun s ↦ ∫ t in a.2..b.2,
      mpullback 𝓘(ℝ, ℝ × ℝ) I u ψ (s, t) ![(1, 0), (0, 1)]) volume a.1 b.1) :
    rectangleIntegral (φ - ψ) u a b = rectangleIntegral φ u a b - rectangleIntegral ψ u a b := by
  rw [sub_eq_add_neg φ, sub_eq_add_neg, ← rectangleIntegral_neg]
  refine rectangleIntegral_add hφ (fun s hs ↦ ?_) hφ' ?_
  · simpa [Pi.neg_def] using (hψ s hs).neg
  · simpa [Pi.neg_def, intervalIntegral.integral_neg] using hψ'.neg

/-- The integral over a rectangle of zero width vanishes. -/
@[simp]
theorem rectangleIntegral_of_fst_eq (φ : RoughForm I M F 2) (u : ℝ × ℝ → M) {a b : ℝ × ℝ}
    (h : a.1 = b.1) : rectangleIntegral φ u a b = 0 := by
  simp [rectangleIntegral_def, h]

/-- The integral over a rectangle of zero height vanishes. -/
@[simp]
theorem rectangleIntegral_of_snd_eq (φ : RoughForm I M F 2) (u : ℝ × ℝ → M) {a b : ℝ × ℝ}
    (h : a.2 = b.2) : rectangleIntegral φ u a b = 0 := by
  simp [rectangleIntegral_def, h]

/-- Exchanging the corners in the first coordinate changes the sign of the integral. -/
theorem rectangleIntegral_symm_fst (φ : RoughForm I M F 2) (u : ℝ × ℝ → M) (a₁ a₂ b₁ b₂ : ℝ) :
    rectangleIntegral φ u (b₁, a₂) (a₁, b₂) = -rectangleIntegral φ u (a₁, a₂) (b₁, b₂) :=
  intervalIntegral.integral_symm _ _

/-- Exchanging the corners in the second coordinate changes the sign of the integral. -/
theorem rectangleIntegral_symm_snd (φ : RoughForm I M F 2) (u : ℝ × ℝ → M) (a₁ a₂ b₁ b₂ : ℝ) :
    rectangleIntegral φ u (a₁, b₂) (b₁, a₂) = -rectangleIntegral φ u (a₁, a₂) (b₁, b₂) := by
  simp only [rectangleIntegral_def]
  rw [← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_congr fun _ _ ↦ intervalIntegral.integral_symm _ _

/-- The integral of a two-form over a map that only depends on the second coordinate vanishes. -/
@[simp]
theorem rectangleIntegral_comp_snd (φ : RoughForm I M F 2) (γ : ℝ → M) (a b : ℝ × ℝ) :
    rectangleIntegral φ (γ ∘ Prod.snd) a b = 0 := by
  have h (z : ℝ × ℝ) :
      mpullback 𝓘(ℝ, ℝ × ℝ) I (γ ∘ Prod.snd) φ z ![(1, 0), (0, 1)] = 0 :=
    mpullback_comp_clm_apply_eq_zero φ γ (.snd ℝ ℝ ℝ) (i := 0) rfl
  simp [rectangleIntegral_def, h]

/-- The integral of a two-form over a map that only depends on the first coordinate vanishes. -/
@[simp]
theorem rectangleIntegral_comp_fst (φ : RoughForm I M F 2) (γ : ℝ → M) (a b : ℝ × ℝ) :
    rectangleIntegral φ (γ ∘ Prod.fst) a b = 0 := by
  have h (z : ℝ × ℝ) :
      mpullback 𝓘(ℝ, ℝ × ℝ) I (γ ∘ Prod.fst) φ z ![(1, 0), (0, 1)] = 0 :=
    mpullback_comp_clm_apply_eq_zero φ γ (.fst ℝ ℝ ℝ) (i := 1) rfl
  simp [rectangleIntegral_def, h]

/-- The integral of a two-form over a constant map vanishes. -/
@[simp]
theorem rectangleIntegral_const (φ : RoughForm I M F 2) (x : M) (a b : ℝ × ℝ) :
    rectangleIntegral φ (fun _ ↦ x) a b = 0 :=
  rectangleIntegral_comp_fst φ (fun _ ↦ x) a b

/-- The integral of a two-form over a map `γ ∘ Θ` that factors through a differentiable function
`Θ : ℝ × ℝ → ℝ` and a differentiable curve `γ` vanishes: both partial derivatives of `γ ∘ Θ` are
multiples of the velocity of `γ`. For instance a homotopy of loops running inside a circle has
zero area. -/
theorem rectangleIntegral_comp_real (φ : RoughForm I M F 2) {γ : ℝ → M} {Θ : ℝ × ℝ → ℝ}
    (hγ : MDifferentiable 𝓘(ℝ) I γ) (hΘ : Differentiable ℝ Θ) (a b : ℝ × ℝ) :
    rectangleIntegral φ (γ ∘ Θ) a b = 0 := by
  -- The pullback factors through `fderiv ℝ Θ z`, and a two-form on the line `ℝ` vanishes.
  have h (z : ℝ × ℝ) : mpullback 𝓘(ℝ, ℝ × ℝ) I (γ ∘ Θ) φ z ![(1, 0), (0, 1)] = 0 := by
    rw [mpullback_comp_apply_of_hasFDerivAt (hΘ z).hasFDerivAt (hγ _),
      ContinuousAlternatingMap.eq_zero_of_finrank_lt (mpullback 𝓘(ℝ) I γ φ (Θ z)) (by simp)]
    -- The tangent spaces of `ℝ` are `ℝ` itself, so the zero form pulled back is zero.
    rfl
  simp [rectangleIntegral_def, h]

/-- **The Jacobian of a map of the plane.** The integrand of `TauCeti.rectangleIntegral` along
`u ∘ v`, for a map `v` of the plane with derivative `A` at `z`, is the integrand along `u` at
`v z`, scaled by the Jacobian determinant `det A`. -/
theorem mpullback_comp_apply_eq_det_smul (φ : RoughForm I M F 2) {u : ℝ × ℝ → M}
    {v : ℝ × ℝ → ℝ × ℝ} {A : ℝ × ℝ →L[ℝ] ℝ × ℝ} {z : ℝ × ℝ} (hv : HasFDerivAt v A z)
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (v z)) :
    mpullback 𝓘(ℝ, ℝ × ℝ) I (u ∘ v) φ z ![(1, 0), (0, 1)] =
      A.det • mpullback 𝓘(ℝ, ℝ × ℝ) I u φ (v z) ![(1, 0), (0, 1)] := by
  rw [mpullback_comp_apply_of_hasFDerivAt hv hu]
  -- Read the pullback along `u` as a form on the plane: the tangent space of the plane at `v z`
  -- is `ℝ × ℝ` by definition.
  let ψ : (ℝ × ℝ) [⋀^Fin 2]→L[ℝ] F := mpullback 𝓘(ℝ, ℝ × ℝ) I u φ (v z)
  change ψ.compContinuousLinearMap A ![(1, 0), (0, 1)] = A.det • ψ ![(1, 0), (0, 1)]
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousLinearMap.det]
  have h := congr($(ψ.toAlternatingMap.compLinearMap_eq_det_smul (Module.Basis.finTwoProd ℝ)
    (A : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) ![(1, 0), (0, 1)])
  rwa [AlternatingMap.compLinearMap_apply, smul_apply] at h

/-- **Change of variables for the integrand of a two-form.** For a map `v` of the plane which is
injective and differentiable on a measurable set `s`, with nonnegative Jacobian determinant there,
the integral of `u^* φ` over `v '' s` is the integral of `(u ∘ v)^* φ` over `s`. -/
theorem integral_apply_mfderiv_image (φ : RoughForm I M F 2) {u : ℝ × ℝ → M}
    {v : ℝ × ℝ → ℝ × ℝ} {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (hinj : InjOn v s)
    (hv : ∀ w ∈ s, DifferentiableAt ℝ v w) (hdet : ∀ w ∈ s, 0 ≤ (fderiv ℝ v w).det)
    (hu : ∀ w ∈ s, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (v w)) :
    ∫ z in v '' s, φ (u z) ![mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I u z (0, 1)] =
      ∫ w in s, φ ((u ∘ v) w)
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ v) w (1, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ v) w (0, 1)] :=
  (volume.prod volume).integral_image_eq_integral_of_eq_abs_det_smul hs hinj
    (fun w hw ↦ (hv w hw).hasFDerivAt.hasFDerivWithinAt) fun w hw ↦ by
    rw [abs_of_nonneg (hdet w hw)]
    exact ((mpullback_apply_pair (u ∘ v) φ w _ _).symm.trans
      (mpullback_comp_apply_eq_det_smul φ (hv w hw).hasFDerivAt (hu w hw))).trans
        (congrArg _ (mpullback_apply_pair u φ _ _ _))

/-- The integral of a two-form over `u ∘ v` vanishes when the Jacobian determinant of the map `v`
of the plane vanishes everywhere, and `u` is differentiable along it. -/
theorem rectangleIntegral_comp_eq_zero_of_det_eq_zero (φ : RoughForm I M F 2) {u : ℝ × ℝ → M}
    {v : ℝ × ℝ → ℝ × ℝ} (hv : Differentiable ℝ v) (hdet : ∀ z, (fderiv ℝ v z).det = 0)
    (hu : ∀ z, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (v z)) (a b : ℝ × ℝ) :
    rectangleIntegral φ (u ∘ v) a b = 0 := by
  have h (z : ℝ × ℝ) : mpullback 𝓘(ℝ, ℝ × ℝ) I (u ∘ v) φ z ![(1, 0), (0, 1)] = 0 := by
    rw [mpullback_comp_apply_eq_det_smul φ (hv z).hasFDerivAt (hu z), hdet z, zero_smul]
  simp [rectangleIntegral_def, h]

/-- The integral of a two-form over `u ∘ v` vanishes when `v` maps the plane into a circle
`x² + y² = r` about the origin of `ℝ × ℝ`, and `u` is differentiable along it: both partial
derivatives of `v` are then tangent to the circle, hence parallel, so the Jacobian determinant of
`v` vanishes. -/
theorem rectangleIntegral_comp_eq_zero_of_sq_add_sq_eq (φ : RoughForm I M F 2) {u : ℝ × ℝ → M}
    {v : ℝ × ℝ → ℝ × ℝ} {r : ℝ} (hv : Differentiable ℝ v)
    (hr : ∀ z, (v z).1 ^ 2 + (v z).2 ^ 2 = r)
    (hu : ∀ z, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (v z)) (a b : ℝ × ℝ) :
    rectangleIntegral φ (u ∘ v) a b = 0 := by
  refine rectangleIntegral_comp_eq_zero_of_det_eq_zero φ hv (fun z ↦ ?_) hu a b
  have hA := (hv z).hasFDerivAt
  set A := fderiv ℝ v z
  rw [ContinuousLinearMap.det, LinearMap.det_finTwoProd, ContinuousLinearMap.coe_coe]
  -- Every derivative of `v` is tangent to the circle: `⟨v z, A w⟩ = 0`.
  have htan (w : ℝ × ℝ) : (v z).1 * (A w).1 + (v z).2 * (A w).2 = 0 := by
    have h₁ := (hasFDerivAt_fst (p := v z)).comp z hA
    have h₂ := (hasFDerivAt_snd (p := v z)).comp z hA
    have hc : HasFDerivAt (fun y ↦ (v y).1 * (v y).1 + (v y).2 * (v y).2)
        (0 : ℝ × ℝ →L[ℝ] ℝ) z := by
      simpa only [← sq, hr] using hasFDerivAt_const r z
    have := congrArg (· w) (((h₁.mul h₁).add (h₂.mul h₂)).unique hc)
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, zero_apply,
      Function.comp_apply] at this
    linear_combination this / 2
  -- Hence the two partial derivatives are parallel: their determinant vanishes.
  rcases eq_or_ne r 0 with h0 | h0
  · -- On the circle of radius `0`, `v` is constant, so its derivative vanishes.
    have hv0 : v = fun _ ↦ 0 := funext fun y ↦ by
      have h₁ : (v y).1 ^ 2 = 0 := by nlinarith [hr y, sq_nonneg (v y).1, sq_nonneg (v y).2]
      have h₂ : (v y).2 ^ 2 = 0 := by nlinarith [hr y, sq_nonneg (v y).1, sq_nonneg (v y).2]
      exact Prod.ext (pow_eq_zero_iff two_ne_zero |>.1 h₁) (pow_eq_zero_iff two_ne_zero |>.1 h₂)
    have : A = 0 := by simp only [A, hv0, fderiv_const_apply]
    simp [this]
  · refine (mul_eq_zero.1 ?_).resolve_right h0
    rw [← hr z]
    linear_combination ((v z).1 * (A (0, 1)).2 - (v z).2 * (A (0, 1)).1) * htan (1, 0) -
      ((v z).1 * (A (1, 0)).2 - (v z).2 * (A (1, 0)).1) * htan (0, 1)

/-- The integrand of `TauCeti.rectangleIntegral` along `u ∘ Prod.map σ τ` is the integrand along
`u` at the image point, scaled by the product of the derivatives of `σ` and `τ`. -/
theorem mpullback_comp_prodMap_apply (φ : RoughForm I M F 2) {u : ℝ × ℝ → M} {σ τ : ℝ → ℝ}
    {σ' τ' s t : ℝ} (hσ : HasDerivAt σ σ' s) (hτ : HasDerivAt τ τ' t)
    (hu : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u (σ s, τ t)) :
    mpullback 𝓘(ℝ, ℝ × ℝ) I (u ∘ Prod.map σ τ) φ (s, t) ![(1, 0), (0, 1)] =
      (σ' * τ') • mpullback 𝓘(ℝ, ℝ × ℝ) I u φ (σ s, τ t) ![(1, 0), (0, 1)] := by
  -- The derivative of `Prod.map σ τ` scales the coordinate vectors by `σ'` and `τ'`.
  let A : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) σ').prodMap
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) τ')
  have hL : HasFDerivAt (Prod.map σ τ) A (s, t) := hσ.hasFDerivAt.prodMap (s, t) hτ.hasFDerivAt
  rw [mpullback_comp_apply_eq_det_smul φ hL hu, ContinuousLinearMap.det, LinearMap.det_finTwoProd,
    ContinuousLinearMap.coe_coe]
  simp [A]

/-- **Translation invariance.** For a differentiable map `u` of the plane, the integral over the
translate `z ↦ u (z + c)` on the rectangle with corners `a` and `b` is the integral over `u` on the
translated rectangle with corners `a + c` and `b + c`. -/
theorem rectangleIntegral_comp_add_right (φ : RoughForm I M F 2) {u : ℝ × ℝ → M}
    (hu : MDifferentiable 𝓘(ℝ, ℝ × ℝ) I u) (c a b : ℝ × ℝ) :
    rectangleIntegral φ (fun z ↦ u (z + c)) a b = rectangleIntegral φ u (a + c) (b + c) := by
  have h (z : ℝ × ℝ) : mpullback 𝓘(ℝ, ℝ × ℝ) I (fun z ↦ u (z + c)) φ z ![(1, 0), (0, 1)] =
      mpullback 𝓘(ℝ, ℝ × ℝ) I u φ (z + c) ![(1, 0), (0, 1)] :=
    congrArg (fun A ↦ A ![(1, 0), (0, 1)]) (mpullback_comp_add_right (hu (z + c)) φ)
  simp only [rectangleIntegral_def, h, Prod.fst_add, Prod.snd_add]
  rw [← intervalIntegral.integral_comp_add_right _ c.1]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← intervalIntegral.integral_comp_add_right _ c.2]
  -- The points `(s, t) + c` and `(s + c.1, t + c.2)` agree by the definition of addition on
  -- products; the tangent spaces at them are both `ℝ × ℝ`, but they are indexed by the point, so
  -- the two integrands cannot be identified by rewriting.
  rfl

section Continuous

variable [IsManifold I 1 M]

/-- For a continuous form and a `C¹` map of the plane, the inner integral defining
`TauCeti.rectangleIntegral` is a continuous function of the first coordinate. -/
theorem continuous_integral_mpullback {φ : RoughForm I M F 2}
    (hφ : IsSmoothForm I 0 φ) {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) (c d : ℝ) :
    Continuous fun s ↦ ∫ t in c..d, mpullback 𝓘(ℝ, ℝ × ℝ) I u φ (s, t) ![(1, 0), (0, 1)] :=
  -- `congr` only uncurries the integrand `z ↦ … z` to `s ↦ … (s, t)`.
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    ((hφ.continuous_mpullback_apply hu ![(1, 0), (0, 1)]).congr fun _ ↦ rfl) c d

/-- For a continuous form and a map `C¹` on an open set `U` containing the rectangle
`[[c, d]] × [[a, b]]`, the inner integral defining `TauCeti.rectangleIntegral` is continuous in the
first coordinate on `[[c, d]]`. -/
theorem continuousOn_integral_mpullback {φ : RoughForm I M F 2} (hφ : IsSmoothForm I 0 φ)
    {u : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U)
    {a b c d : ℝ} (hcd : [[c, d]] ×ˢ [[a, b]] ⊆ U) :
    ContinuousOn (fun s ↦ ∫ t in a..b, mpullback 𝓘(ℝ, ℝ × ℝ) I u φ (s, t) ![(1, 0), (0, 1)])
      [[c, d]] := by
  have hF : ContinuousOn (fun z ↦ mpullback 𝓘(ℝ, ℝ × ℝ) I u φ z ![(1, 0), (0, 1)]) U :=
    (hφ.continuousOn_apply_mfderiv hU hu (1, 0) (0, 1)).congr fun z _ ↦
      mpullback_apply_pair _ _ _ _ _
  -- Projecting both coordinates onto the rectangle gives a continuous map of the plane which
  -- agrees with the integrand over the rectangle.
  set P : ℝ × ℝ → ℝ × ℝ := fun z ↦
    (projIcc (c ⊓ d) (c ⊔ d) inf_le_sup z.1, projIcc (a ⊓ b) (a ⊔ b) inf_le_sup z.2)
  have hP : Continuous P := by fun_prop
  have hPU (z : ℝ × ℝ) : P z ∈ U :=
    hcd ⟨(projIcc (c ⊓ d) (c ⊔ d) inf_le_sup z.1).property,
      (projIcc (a ⊓ b) (a ⊔ b) inf_le_sup z.2).property⟩
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun s t ↦ mpullback 𝓘(ℝ, ℝ × ℝ) I u φ (P (s, t)) ![(1, 0), (0, 1)])
    (hF.comp_continuous hP hPU) a b).continuousOn.congr fun s hs ↦
      intervalIntegral.integral_congr fun t ht ↦ ?_
  -- `projIcc` fixes the points of the rectangle.
  rw [show P (s, t) = (s, t) from Prod.ext (congrArg Subtype.val (projIcc_of_mem inf_le_sup hs))
    (congrArg Subtype.val (projIcc_of_mem inf_le_sup ht))]

/-- **Reparametrization invariance in the first coordinate, for a map `C¹` near the rectangle.**
For a continuous form `φ`, a `C¹` change of parameter `σ` mapping `[[a.1, b.1]]` into `[[c, d]]`,
and a map `u` which is `C¹` on an open set containing `[[c, d]] × [[a.2, b.2]]`, the integral over
`(s, t) ↦ u (σ s, t)` is the integral over `u` on the rectangle between the image corners. The
change of parameter need not be monotone. -/
theorem rectangleIntegral_comp_prodMap_of_contMDiffOn {φ : RoughForm I M F 2}
    (hφ : IsSmoothForm I 0 φ) {u : ℝ × ℝ → M} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u U) {σ σ' : ℝ → ℝ} {a b : ℝ × ℝ} {c d : ℝ}
    (hσ : ∀ s ∈ [[a.1, b.1]], HasDerivAt σ (σ' s) s) (hσ' : ContinuousOn σ' [[a.1, b.1]])
    (hσcd : MapsTo σ [[a.1, b.1]] [[c, d]]) (hcd : [[c, d]] ×ˢ [[a.2, b.2]] ⊆ U) :
    rectangleIntegral φ (u ∘ Prod.map σ id) a b =
      rectangleIntegral φ u (σ a.1, a.2) (σ b.1, b.2) := by
  rw [rectangleIntegral_def, rectangleIntegral_def,
    ← intervalIntegral.integral_deriv_smul_comp' hσ hσ'
      ((continuousOn_integral_mpullback hφ hU hu hcd).mono (image_subset_iff.2 hσcd))]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Function.comp_apply, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  simpa using mpullback_comp_prodMap_apply φ (hσ s hs) (hasDerivAt_id t)
    ((hu.contMDiffAt (hU.mem_nhds (hcd ⟨hσcd hs, ht⟩))).mdifferentiableAt one_ne_zero)

/-- **Reparametrization invariance in the first coordinate.** For a continuous form `φ`, a `C¹`
map `u` of the plane and a `C¹` change of parameter `σ`, the integral over
`(s, t) ↦ u (σ s, t)` is the integral over `u` on the rectangle between the image corners. The
change of parameter need not be monotone. -/
theorem rectangleIntegral_comp_prodMap {φ : RoughForm I M F 2} (hφ : IsSmoothForm I 0 φ)
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {σ σ' : ℝ → ℝ} {a b : ℝ × ℝ}
    (hσ : ∀ s ∈ [[a.1, b.1]], HasDerivAt σ (σ' s) s) (hσ' : ContinuousOn σ' [[a.1, b.1]]) :
    rectangleIntegral φ (u ∘ Prod.map σ id) a b =
      rectangleIntegral φ u (σ a.1, a.2) (σ b.1, b.2) := by
  -- The image of `[[a.1, b.1]]` under `σ` is compact, so it lies in an interval `[[c, d]]`.
  have hK := isCompact_uIcc.image_of_continuousOn
    fun s hs ↦ (hσ s hs).continuousAt.continuousWithinAt
  obtain ⟨c, hc⟩ := hK.bddBelow
  obtain ⟨d, hd⟩ := hK.bddAbove
  exact rectangleIntegral_comp_prodMap_of_contMDiffOn hφ isOpen_univ hu.contMDiffOn hσ hσ'
    (fun s hs ↦ Icc_subset_uIcc ⟨hc (mem_image_of_mem σ hs), hd (mem_image_of_mem σ hs)⟩)
    (subset_univ _)

/-- **Reparametrization by a `C¹` function in the first coordinate.** For a continuous form, a
`C¹` map `u` and a `C¹` function `σ`, the integral over `(s, t) ↦ u (σ s, t)` is the integral over
`u` on the rectangle between the image corners. -/
theorem rectangleIntegral_comp_prodMap_of_contDiff {φ : RoughForm I M F 2}
    (hφ : IsSmoothForm I 0 φ) {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ 1 σ) {a b : ℝ × ℝ} :
    rectangleIntegral φ (u ∘ Prod.map σ id) a b =
      rectangleIntegral φ u (σ a.1, a.2) (σ b.1, b.2) :=
  rectangleIntegral_comp_prodMap hφ hu (fun s _ ↦ (hσ.differentiable one_ne_zero s).hasDerivAt)
    (hσ.continuous_deriv le_rfl).continuousOn

end Continuous

/-! ### The homotopy operator along a curve -/

section HomotopyOperator

variable [IsManifold I 1 M]

/-- **The homotopy operator integrated along a curve.** For a continuous two-form `β` on the
cylinder `M × [0, 1]` with values in a Banach space, and a curve `γ` differentiable on `[a, b]`,
the line integral of the one-form `h β` (`TauCeti.homotopyOperator`) along `γ` is minus the
integral of `β` over the rectangle `(s, t) ↦ (γ s, t)`, `(s, t) ∈ [a, b] × [0, 1]`, swept out
by `γ` in the time direction. The sign records the order of the coordinates: `h` contracts `β`
with `∂ₜ` first, whereas `TauCeti.rectangleIntegral` evaluates on `(∂_s, ∂_t)`. -/
theorem pathIntegral_homotopyOperator [CompleteSpace F]
    {β : RoughForm (I.prod (𝓡∂ 1)) (M × Icc (0 : ℝ) 1) F 2}
    (hβ : IsSmoothForm (I.prod (𝓡∂ 1)) 0 β) {γ : ℝ → M} {a b : ℝ}
    (hγ : ∀ s ∈ [[a, b]], MDifferentiableAt 𝓘(ℝ) I γ s) :
    pathIntegral (homotopyOperator β) γ a b =
      -rectangleIntegral β (fun p ↦ (γ p.1, projIcc 0 1 zero_le_one p.2)) (a, 0) (b, 1) := by
  rw [pathIntegral_def, rectangleIntegral_eq, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s hs ↦
    (homotopyOperator_apply_apply hβ (γ s) _).trans ?_
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht' ↦ ?_
  rw [(hasMFDerivAt_prodMk_projIcc (hγ s hs) ht').mfderiv]
  -- The rectangle is evaluated on `(γ' s, 0)` and `∂ₜ`, and exchanging these two vectors changes
  -- the sign of the alternating form.
  let v : Fin 2 → E × EuclideanSpace ℝ (Fin 1) :=
    ![(Manifold.curveVelocity I γ s, 0), (0, (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one t)))]
  have hswap := (β (γ s, projIcc 0 1 zero_le_one t)).toAlternatingMap.map_swap (v := v) (i := 0)
    (j := 1) (by decide)
  have hv : v ∘ Equiv.swap (0 : Fin 2) 1 =
      Matrix.vecCons ((0 : E), (1 : TangentSpace (𝓡∂ 1) (projIcc 0 1 zero_le_one t)))
        fun _ ↦ (Manifold.curveVelocity I γ s, 0) := by
    funext i
    fin_cases i <;> rfl
  have hD : ![(((mfderiv 𝓘(ℝ) I γ s).comp (.fst ℝ ℝ ℝ)).prod
        ((mfderiv 𝓘(ℝ) (𝓡∂ 1) (projIcc 0 1 zero_le_one) t).comp (.snd ℝ ℝ ℝ))) (1, 0),
      (((mfderiv 𝓘(ℝ) I γ s).comp (.fst ℝ ℝ ℝ)).prod
        ((mfderiv 𝓘(ℝ) (𝓡∂ 1) (projIcc 0 1 zero_le_one) t).comp (.snd ℝ ℝ ℝ))) (0, 1)] = v := by
    funext i
    fin_cases i
    · simp only [v, Fin.zero_eta, Matrix.cons_val_zero, ContinuousLinearMap.prod_apply,
        Manifold.curveVelocity_apply]
      exact Prod.ext rfl (map_zero (mfderiv 𝓘(ℝ) (𝓡∂ 1) (projIcc (0 : ℝ) 1 zero_le_one) t))
    · simp only [v, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        ContinuousLinearMap.prod_apply]
      exact Prod.ext (map_zero (mfderiv 𝓘(ℝ) I γ s)) (mfderiv_projIcc_one ht')
  exact (congrArg (β _) hv).symm.trans (hswap.trans (congrArg (fun w ↦ -β _ w) hD.symm))

end HomotopyOperator

/-- A side face of a homotopy, over `[y₀, y₁] × [0, 1]`, has zero integral when its edge stays
fixed, or remains a constant path at `y`, during the homotopy. -/
private theorem rectangleIntegral_side_eq_zero (φ : RoughForm I M F 2) {Φ : (ℝ × ℝ) × ℝ → M}
    {x y y₀ y₁ : ℝ}
    (h : (∀ t ∈ [[y₀, y₁]], ∀ c ∈ Icc (0 : ℝ) 1, Φ ((x, t), c) = Φ ((x, t), 0)) ∨
      ∀ t ∈ [[y₀, y₁]], ∀ c ∈ Icc (0 : ℝ) 1, Φ ((x, t), c) = Φ ((x, y), c)) :
    rectangleIntegral φ (fun p ↦ Φ ((x, p.1), p.2)) (y₀, 0) (y₁, 1) = 0 := by
  rcases h with h | h
  · have hface : EqOn (fun p : ℝ × ℝ ↦ Φ ((x, p.1), p.2)) ((fun t ↦ Φ ((x, t), 0)) ∘ Prod.fst)
        ([[y₀, y₁]] ×ˢ [[0, 1]]) :=
      fun p hp ↦ h p.1 hp.1 p.2 ((uIcc_of_le zero_le_one).subset hp.2)
    rw [rectangleIntegral_congr hface]
    exact rectangleIntegral_comp_fst φ _ _ _
  · have hface : EqOn (fun p : ℝ × ℝ ↦ Φ ((x, p.1), p.2)) ((fun c ↦ Φ ((x, y), c)) ∘ Prod.snd)
        ([[y₀, y₁]] ×ˢ [[0, 1]]) :=
      fun p hp ↦ h p.1 hp.1 p.2 ((uIcc_of_le zero_le_one).subset hp.2)
    rw [rectangleIntegral_congr hface]
    exact rectangleIntegral_comp_snd φ _ _ _

variable [CompleteSpace F] [IsManifold I 2 M]

omit [CompleteSpace F] in
/-- **Stokes' formula for a homotopy of maps of a rectangle.** Let `φ` be a closed `C¹` two-form
and `Φ : (ℝ × ℝ) × ℝ → M` a `C²` homotopy from `Φ(·, 0)` to `Φ(·, 1)`. The integral of `Φ^* φ`
over the boundary of the cube `[a, b] × [0, 1]` vanishes: the change of the integral over the
rectangle `[a, b]` from `Φ(·, 0)` to `Φ(·, 1)` is the signed sum of the integrals over the side
faces `(t, c) ↦ Φ((a.1, t), c)`, `(t, c) ↦ Φ((b.1, t), c)`, `(s, c) ↦ Φ((s, a.2), c)` and
`(s, c) ↦ Φ((s, b.2), c)` swept out by the edges of the rectangle. -/
theorem rectangleIntegral_sub_rectangleIntegral_eq_sides {φ : RoughForm I M F 2}
    (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) {Φ : (ℝ × ℝ) × ℝ → M}
    (hΦ : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) I 2 Φ) (a b : ℝ × ℝ) :
    rectangleIntegral φ (fun z ↦ Φ (z, 1)) a b - rectangleIntegral φ (fun z ↦ Φ (z, 0)) a b =
      (rectangleIntegral φ (fun p ↦ Φ ((a.1, p.1), p.2)) (a.2, 0) (b.2, 1) -
        rectangleIntegral φ (fun p ↦ Φ ((b.1, p.1), p.2)) (a.2, 0) (b.2, 1)) -
      (rectangleIntegral φ (fun p ↦ Φ ((p.1, a.2), p.2)) (a.1, 0) (b.1, 1) -
        rectangleIntegral φ (fun p ↦ Φ ((p.1, b.2), p.2)) (a.1, 0) (b.1, 1)) := by
  -- The flat closed form `ψ = Φ^* φ` on `(ℝ × ℝ) × ℝ` and its cylinder homotopy `β = h ψ`.
  let ψ : (ℝ × ℝ) × ℝ → ((ℝ × ℝ) × ℝ) [⋀^Fin 2]→L[ℝ] F := mpullback 𝓘(ℝ, (ℝ × ℝ) × ℝ) I Φ φ
  have hΦd : MDifferentiable 𝓘(ℝ, (ℝ × ℝ) × ℝ) I Φ := hΦ.mdifferentiable two_ne_zero
  have hψ : ContDiff ℝ 1 ψ := by
    have h := hφ.mpullback (f := Φ) (by simpa [one_add_one_eq_two] using hΦ)
    refine contDiff_iff_contDiffAt.2 fun x ↦ ?_
    exact (RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace
      (((isSmoothForm_def _ _).mp h x).contMDiffWithinAt (s := univ))).contDiffAt Filter.univ_mem
  have hdψ : extDeriv ψ = 0 := by
    funext x
    rw [← mextDeriv_eq_extDeriv,
      ← mpullback_mextDeriv hΦ ((isSmoothBundleForm_def _ _).mpr hφ.contMDiff), hdφ,
      map_zero]
    -- Both sides are the zero form at `x`, as a manifold form and as a flat form.
    rfl
  -- Every face is a composite `Φ ∘ L` with `L` affine, and its integral is the iterated integral
  -- of `ψ` on the images under `dL` of the coordinate vectors.
  have hface {L : ℝ × ℝ → (ℝ × ℝ) × ℝ} {A : ℝ × ℝ →L[ℝ] (ℝ × ℝ) × ℝ}
      (hL : ∀ p, HasFDerivAt L A p) (a' b' : ℝ × ℝ) :
      rectangleIntegral φ (Φ ∘ L) a' b' =
        ∫ s in a'.1..b'.1, ∫ t in a'.2..b'.2, ψ (L (s, t)) ![A (1, 0), A (0, 1)] := by
    refine intervalIntegral.integral_congr fun s _ ↦ intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [mpullback_comp_apply_of_hasFDerivAt (hL _) (hΦd _)]
    refine (ContinuousAlternatingMap.compContinuousLinearMap_apply _ _ _).trans (congrArg _ ?_)
    funext i
    fin_cases i <;> rfl
  have hs (x : ℝ) := hface (L := fun p ↦ ((x, p.1), p.2))
    (fun p ↦ ((hasFDerivAt_const x p).prodMk hasFDerivAt_fst).prodMk hasFDerivAt_snd) (a.2, 0)
    (b.2, 1)
  have ht (y : ℝ) := hface (L := fun p ↦ ((p.1, y), p.2))
    (fun p ↦ (hasFDerivAt_fst.prodMk (hasFDerivAt_const y p)).prodMk hasFDerivAt_snd) (a.1, 0)
    (b.1, 1)
  have hc (c : ℝ) := hface (L := fun z ↦ (z, c)) (fun p ↦ hasFDerivAt_prodMk_left p c) a b
  simp only [Function.comp_def, ContinuousLinearMap.prod_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_apply]
    at hs ht hc
  rw [hc, hc, hs, hs, ht, ht]
  exact integral2_slice_sub_eq_sides hψ hdψ a b

omit [CompleteSpace F] in
/-- **Homotopy invariance of the integral over a seamed cylinder.** Let `φ` be a closed `C¹`
two-form, `f : M → M` a differentiable map preserving it, `f^* φ = φ`, and
`Φ : (ℝ × ℝ) × ℝ → M` a `C²` homotopy through maps `Φ(·, c)` of the rectangle `[a, b]` whose edge
`t = b.2` is the image under `f` of its edge `t = a.2`, so that `t ↦ Φ((s, t), c)` is an
`f`-seamed path on `[a.2, b.2]` for every `s`. Suppose that each of the two boundary paths
`s = a.1` and `s = b.1` either stays fixed or remains a constant path during the homotopy. These
conditions are only imposed on the rectangle and for `c ∈ [0, 1]`. Then the integrals of `φ` over
`Φ(·, 0)` and `Φ(·, 1)` agree. For `f = id` the maps are cylinders, and this is
`TauCeti.rectangleIntegral_eq_of_homotopy`. -/
theorem rectangleIntegral_eq_of_seamedHomotopy {φ : RoughForm I M F 2} (hφ : IsSmoothForm I 1 φ)
    (hdφ : mextDeriv φ = 0) {f : M → M} (hf : MDifferentiable I I f)
    (hfφ : mpullback I I f φ = φ) {Φ : (ℝ × ℝ) × ℝ → M}
    (hΦ : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) I 2 Φ) {a b : ℝ × ℝ}
    (ha : (∀ t ∈ [[a.2, b.2]], ∀ c ∈ Icc (0 : ℝ) 1, Φ ((a.1, t), c) = Φ ((a.1, t), 0)) ∨
      ∀ t ∈ [[a.2, b.2]], ∀ c ∈ Icc (0 : ℝ) 1, Φ ((a.1, t), c) = Φ ((a.1, a.2), c))
    (hb : (∀ t ∈ [[a.2, b.2]], ∀ c ∈ Icc (0 : ℝ) 1, Φ ((b.1, t), c) = Φ ((b.1, t), 0)) ∨
      ∀ t ∈ [[a.2, b.2]], ∀ c ∈ Icc (0 : ℝ) 1, Φ ((b.1, t), c) = Φ ((b.1, b.2), c))
    (hseam : ∀ s ∈ [[a.1, b.1]], ∀ c ∈ Icc (0 : ℝ) 1, Φ ((s, b.2), c) = f (Φ ((s, a.2), c))) :
    rectangleIntegral φ (fun z ↦ Φ (z, 1)) a b = rectangleIntegral φ (fun z ↦ Φ (z, 0)) a b := by
  have h := rectangleIntegral_sub_rectangleIntegral_eq_sides hφ hdφ hΦ a b
  -- The edge `t = b.2` sweeps out the image under `f` of the side face swept out by the edge
  -- `t = a.2`, which has the same integral since `f` preserves `φ`.
  have hface : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 fun p : ℝ × ℝ ↦ Φ ((p.1, a.2), p.2) :=
    hΦ.comp (((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd).contMDiff)
  have hseam' : rectangleIntegral φ (fun p ↦ Φ ((p.1, b.2), p.2)) (a.1, 0) (b.1, 1) =
      rectangleIntegral φ (fun p ↦ Φ ((p.1, a.2), p.2)) (a.1, 0) (b.1, 1) := by
    rw [rectangleIntegral_congr (a := (a.1, 0)) (b := (b.1, 1))
        (v := f ∘ fun p ↦ Φ ((p.1, a.2), p.2))
        fun p hp ↦ hseam p.1 hp.1 p.2 ((uIcc_of_le zero_le_one).subset hp.2),
      ← rectangleIntegral_mpullback φ (fun _ _ ↦ hf _)
        (fun z _ ↦ hface.mdifferentiableAt two_ne_zero), hfφ]
  rw [rectangleIntegral_side_eq_zero φ ha, rectangleIntegral_side_eq_zero φ hb, hseam'] at h
  simpa [sub_eq_zero] using h

omit [CompleteSpace F] in
/-- **Homotopy invariance of the integral over a cylinder.** Let `φ` be a closed `C¹` two-form and
`Φ : (ℝ × ℝ) × ℝ → M` a `C²` homotopy through cylinders `Φ(·, c)` on the rectangle `[a, b]`: the
edges `t = a.2` and `t = b.2` of each rectangle are mapped alike, so that `t ↦ Φ((s, t), c)` is a
loop on `[a.2, b.2]` for every `s`. Suppose that each of the two boundary loops `s = a.1` and
`s = b.1` either stays fixed or remains a constant loop during the homotopy. These conditions are
only imposed on the rectangle and for `c ∈ [0, 1]`. Then the integrals of `φ` over `Φ(·, 0)` and
`Φ(·, 1)` agree. -/
theorem rectangleIntegral_eq_of_homotopy {φ : RoughForm I M F 2} (hφ : IsSmoothForm I 1 φ)
    (hdφ : mextDeriv φ = 0) {Φ : (ℝ × ℝ) × ℝ → M} (hΦ : ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) I 2 Φ)
    {a b : ℝ × ℝ}
    (ha : (∀ t ∈ [[a.2, b.2]], ∀ c ∈ Icc (0 : ℝ) 1, Φ ((a.1, t), c) = Φ ((a.1, t), 0)) ∨
      ∀ t ∈ [[a.2, b.2]], ∀ c ∈ Icc (0 : ℝ) 1, Φ ((a.1, t), c) = Φ ((a.1, a.2), c))
    (hb : (∀ t ∈ [[a.2, b.2]], ∀ c ∈ Icc (0 : ℝ) 1, Φ ((b.1, t), c) = Φ ((b.1, t), 0)) ∨
      ∀ t ∈ [[a.2, b.2]], ∀ c ∈ Icc (0 : ℝ) 1, Φ ((b.1, t), c) = Φ ((b.1, b.2), c))
    (hper : ∀ s ∈ [[a.1, b.1]], ∀ c ∈ Icc (0 : ℝ) 1, Φ ((s, b.2), c) = Φ ((s, a.2), c)) :
    rectangleIntegral φ (fun z ↦ Φ (z, 1)) a b = rectangleIntegral φ (fun z ↦ Φ (z, 0)) a b :=
  rectangleIntegral_eq_of_seamedHomotopy hφ hdφ mdifferentiable_id (mpullback_id φ) hΦ ha hb hper

omit [CompleteSpace F] in
/-- **Stokes' formula for the integral over a map of a rectangle.** For a `C¹` one-form `α` and a
`C²` map `u`, the integral of `dα` over `u` on the rectangle with corners `a` and `b` is the
signed sum of the line integrals of `α` along the images of its four edges: the right and bottom
edges count positively, the left and top edges negatively. -/
theorem rectangleIntegral_mextDeriv {α : RoughForm I M F 1} (hα : IsSmoothForm I 1 α)
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) (a b : ℝ × ℝ) :
    rectangleIntegral (mextDeriv α) u a b =
      (pathIntegral α (fun t ↦ u (b.1, t)) a.2 b.2 -
        pathIntegral α (fun t ↦ u (a.1, t)) a.2 b.2) -
      (pathIntegral α (fun s ↦ u (s, b.2)) a.1 b.1 -
        pathIntegral α (fun s ↦ u (s, a.2)) a.1 b.1) := by
  -- The flat one-form `ψ = u^* α` on the plane, whose exterior derivative is `u^* dα`.
  let ψ : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] F := mpullback 𝓘(ℝ, ℝ × ℝ) I u α
  have hψ : ContDiff ℝ 1 ψ :=
    isSmoothForm_modelSpace_iff.mp (hα.mpullback (by simpa [one_add_one_eq_two] using hu))
  have hdψ (z : ℝ × ℝ) : mpullback 𝓘(ℝ, ℝ × ℝ) I u (mextDeriv α) z = extDeriv ψ z := by
    rw [← mextDeriv_eq_extDeriv,
      mpullback_mextDeriv hu ((isSmoothBundleForm_def _ _).mpr hα.contMDiff)]
  -- Each edge is a composite `u ∘ L` with `L` affine, and its line integral is the integral of
  -- `ψ` on the image under `dL` of the unit vector.
  have hedge {L : ℝ → ℝ × ℝ} {A : ℝ →L[ℝ] ℝ × ℝ} (hL : ∀ r, HasFDerivAt L A r) (c d : ℝ) :
      pathIntegral α (u ∘ L) c d = ∫ r in c..d, ψ (L r) fun _ ↦ A 1 := by
    rw [pathIntegral_eq_integral_mpullback]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [mpullback_comp_apply_of_hasFDerivAt (hL r) ((hu _).mdifferentiableAt two_ne_zero)]
    exact ContinuousAlternatingMap.compContinuousLinearMap_apply _ _ _
  have hv (x : ℝ) := hedge (L := fun t ↦ (x, t)) (hasFDerivAt_prodMk_right x)
  have hh (y : ℝ) := hedge (L := fun s ↦ (s, y)) (fun s ↦ hasFDerivAt_prodMk_left s y)
  simp only [Function.comp_def, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply] at hv hh
  rw [hv, hv, hh, hh, rectangleIntegral_def]
  simp only [hdψ]
  exact integral2_extDeriv fun z _ ↦ hψ.contDiffAt

/-- **The derivative of the line integral along the loops of a cylinder.** For a `C¹` one-form `α`
and a `C²` map `u` whose maps `u(s, ·)` are loops on `[t₀, t₁]`, the line integral of `α` along the
loop `u(s, ·)` has derivative `∫ dα(∂ₛu, ∂ₜu) dt` in `s`, by Stokes' formula
(`TauCeti.rectangleIntegral_mextDeriv`). -/
theorem hasDerivAt_pathIntegral_slice {α : RoughForm I M F 1} (hα : IsSmoothForm I 1 α)
    {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) {t₀ t₁ : ℝ}
    (hper : ∀ s, u (s, t₁) = u (s, t₀)) (s : ℝ) :
    HasDerivAt (fun s ↦ pathIntegral α (fun t ↦ u (s, t)) t₀ t₁)
      (∫ t in t₀..t₁, mpullback 𝓘(ℝ, ℝ × ℝ) I u (mextDeriv α) (s, t) ![(1, 0), (0, 1)]) s := by
  have : IsManifold I 1 M := IsManifold.of_le (n := 2) one_le_two
  have hc := continuous_integral_mpullback (isSmoothForm_mextDeriv hα (n := 0) (by simp))
    (hu.of_le one_le_two) t₀ t₁
  refine ((hc.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add
    (pathIntegral α (fun t ↦ u (0, t)) t₀ t₁)).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
  have h := rectangleIntegral_mextDeriv hα hu (0, t₀) (s, t₁)
  simp only [hper, sub_self, sub_zero, rectangleIntegral_def] at h
  exact (add_eq_of_eq_sub' h).symm

omit [CompleteSpace F] in
/-- **Closed one-forms have the same line integral along the loops of a cylinder.** For a `C¹`
one-form `α` with `dα = 0` and a `C²` map `u` whose maps `u(s, ·)` are loops on `[t₀, t₁]`, the
line integral of `α` along the loop `u(s, ·)` does not depend on `s`. By Stokes' formula
(`TauCeti.rectangleIntegral_mextDeriv`), the difference of two of them is the difference of the
line integrals along the edges `t = t₁` and `t = t₀`, which are the same path. -/
theorem pathIntegral_eq_of_mextDeriv_eq_zero {α : RoughForm I M F 1} (hα : IsSmoothForm I 1 α)
    (hdα : mextDeriv α = 0) {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 2 u) {t₀ t₁ : ℝ}
    (hper : ∀ s, u (s, t₁) = u (s, t₀)) (s s' : ℝ) :
    pathIntegral α (fun t ↦ u (s, t)) t₀ t₁ = pathIntegral α (fun t ↦ u (s', t)) t₀ t₁ := by
  have h := rectangleIntegral_mextDeriv hα hu (s, t₀) (s', t₁)
  simp only [hdα, rectangleIntegral_zero, hper, sub_self, sub_zero] at h
  exact (sub_eq_zero.1 h.symm).symm

end TauCeti
