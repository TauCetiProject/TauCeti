/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Cap.FreeHomotopy
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Topology.Homotopy.AsymptoticCylinder
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Cylinder
import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
import TauCeti.Geometry.Symplectic.Hamiltonian.ContractibleAction.NearbyLoops
import TauCeti.Topology.Compactness.Compact

/-!
# The area of a cap lifted along an asymptotic end

Let `w : ℝ × ℝ → M` be a smooth map of the cylinder into a compact manifold, `1`-periodic in its
second coordinate, whose loops `t ↦ w (s, t)` converge in `C¹` to a smooth loop `γ₀` as
`s → -∞`, as the loops of a finite-energy Floer solution converge to an asymptotic orbit along an
end. For a height `a`, the half-cylinder of `w` at the heights `s ≤ a` traces a free homotopy of
loops `F` from `γ₀` to the loop `γ₁ = w (a, ·)`: the asymptotic loop homotopy
(`TauCeti.asymptoticLoopHomotopy`) of `z ↦ w (min z.1 a, z.2)`, which is constant beyond the
height `a`. This is how the cap of an asymptotic orbit is carried along an end to a loop at a
finite height, as for the input ends of a pair of pants
(`TauCeti.Floer.pairOfPantsInputHomotopy`).

This file computes the area of the lifted cap: for a closed `C¹` two-form `φ` and a raw cap `D` of
`γ₀`, the integrals of `φ` over `w` on the rectangles `[b, a] × [0, 1]` converge as `b → -∞`, and
their limit is `area D - area (transportAlong F D)`
(`TauCeti.Floer.RawCap.tendsto_rectangleIntegral_atBot_transportAlong_asymptoticLoopHomotopy`).
So lifting a cap along the end subtracts the integral of `φ` over the whole half-cylinder
(`TauCeti.Floer.RawCap.area_transportAlong_asymptoticLoopHomotopy`, and
`TauCeti.Floer.SphericalCapClass.area_transportAlong_asymptoticLoopHomotopy` for cap classes).
This extends the law for smooth free homotopies over a compact square
(`TauCeti.Floer.RawCap.area_transportAlong_of_forall_apply_eq`) to the tail at infinity, which
need not be smooth in the reparametrized time.

The proof cuts the tail off at a height `b`. Near the image of `γ₀` the manifold is a retract
of an open set `V` of a Euclidean space, by a smooth map `Φ : M → ℝⁿ` and a retraction
`R : V → M` (`IsCompact.exists_euclidean_retraction`). Below a height `b₀` the loops of `w` lie in
this tube, and for `b ≤ b₀` the cylinder is deformed, inside the tube, to one which follows the
straight segments from `Φ (w (b - 1, t))` to `Φ (γ₀ t)` below the height `b - 1`, is the constant
loop `γ₀` below `b - 2`, and is `w` reparametrized in `s` between `b - 1` and `b`. Lifting caps
does not change along the deformation (`TauCeti.continuous_asymptoticLoopHomotopy_family`,
`TauCeti.Floer.RawCap.transportAlong_eq_of_continuous`), and the deformed cylinder is smooth over
the compact window `[b - 2, a]`, where the law for smooth free homotopies applies. The integral
over the straight part tends to `0` as `b → -∞` by the `C¹` convergence of the loops
(`TauCeti.tendsto_rectangleIntegral_comp_lineMap`), and the reparametrized part has the integral of
`w` over `[b - 1, b]`.

## Main results

* `TauCeti.Floer.RawCap.tendsto_rectangleIntegral_atBot_transportAlong_asymptoticLoopHomotopy`:
  the integrals of `φ` over `w` on `[b, a] × [0, 1]` converge, as `b → -∞`, to the loss of area of
  a raw cap lifted along the end.
* `TauCeti.Floer.RawCap.area_transportAlong_asymptoticLoopHomotopy`,
  `TauCeti.Floer.SphericalCapClass.area_transportAlong_asymptoticLoopHomotopy`: lifting a raw cap
  or a cap class along the end subtracts the integral of `φ` over the half-cylinder.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 12.1, on capped orbits and the energy of Floer
  solutions in terms of their capped actions.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), §1.4, on the action of the asymptotic orbits of a Floer cylinder.
-/

public section

noncomputable section

open Filter Function Set Metric Real
open scoped Manifold Topology Topology.Homotopy

namespace TauCeti.Floer

/-! ### Free homotopies of loops from maps and families of cylinders -/

section Topological

open scoped unitInterval

variable {X : Type*} [TopologicalSpace X] {x y : X} {γ₀ : Path x x} {γ₁ : Path y y}

/-- The free homotopy of loops traced on the unit square by a continuous map of the plane which
is `γ₀` at `s = 0`, `γ₁` at `s = 1`, and a loop at every `s`. -/
private def homotopyOfMap (f : ℝ × ℝ → X) (hf : Continuous f) (h₀ : ∀ t : I, f (0, t) = γ₀ t)
    (h₁ : ∀ t : I, f (1, t) = γ₁ t) (hp : ∀ s, f (s, 0) = f (s, 1)) :
    ContinuousMap.HomotopyWith γ₀.toContinuousMap γ₁.toContinuousMap fun g ↦ g 0 = g 1 where
  toFun q := f (q.1, q.2)
  continuous_toFun := hf.comp (by fun_prop)
  map_zero_left t := h₀ t
  map_one_left t := h₁ t
  prop' s := by simpa using hp s

private theorem homotopyOfMap_apply (f : ℝ × ℝ → X) (hf : Continuous f)
    (h₀ : ∀ t : I, f (0, t) = γ₀ t) (h₁ : ∀ t : I, f (1, t) = γ₁ t)
    (hp : ∀ s, f (s, 0) = f (s, 1)) (q : I × I) : homotopyOfMap f hf h₀ h₁ hp q = f (q.1, q.2) :=
  (rfl)

/-- Asymptotic loop homotopies of equal cylinders are equal. -/
private theorem asymptoticLoopHomotopy_congr {w w' : ℝ × ℝ → X} (h : w = w')
    {hw : Continuous w} {hloop : ∀ s, w (s, 0) = w (s, 1)}
    {h₀ : ∀ t : I, Tendsto w (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t))}
    {h₁ : ∀ t : I, Tendsto w (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t))} {hw' : Continuous w'}
    {hloop' : ∀ s, w' (s, 0) = w' (s, 1)}
    {h₀' : ∀ t : I, Tendsto w' (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t))}
    {h₁' : ∀ t : I, Tendsto w' (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t))} :
    asymptoticLoopHomotopy hw hloop h₀ h₁ = asymptoticLoopHomotopy hw' hloop' h₀' h₁' := by
  subst h
  rfl

/-- Lifting a raw cap along the free homotopies traced by a continuous family of cylinders with
fixed asymptotic loops gives the same raw cap for the first and the last member. -/
private theorem transportAlong_asymptoticLoopHomotopy_eq_of_family {w : I → ℝ × ℝ → X}
    (hW : Continuous fun q : I × ℝ × ℝ ↦ w q.1 q.2) (hloop : ∀ μ s, w μ (s, 0) = w μ (s, 1))
    (H₀ : ∀ μ (t : I), Tendsto (fun q : I × ℝ × ℝ ↦ w q.1 q.2) (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ)))
      (𝓝 (γ₀ t)))
    (H₁ : ∀ μ (t : I), Tendsto (fun q : I × ℝ × ℝ ↦ w q.1 q.2) (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ)))
      (𝓝 (γ₁ t)))
    {hw₀ : Continuous (w 0)} {h₀₀ : ∀ t : I, Tendsto (w 0) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t))}
    {h₁₀ : ∀ t : I, Tendsto (w 0) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t))} {hw₁ : Continuous (w 1)}
    {h₀₁ : ∀ t : I, Tendsto (w 1) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t))}
    {h₁₁ : ∀ t : I, Tendsto (w 1) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t))} (D : RawCap γ₀) :
    RawCap.transportAlong (asymptoticLoopHomotopy hw₀ (hloop 0) h₀₀ h₁₀) D =
      RawCap.transportAlong (asymptoticLoopHomotopy hw₁ (hloop 1) h₀₁ h₁₁) D := by
  have hmem (μ : I) (L : Filter (ℝ × ℝ)) :
      Tendsto (fun p : ℝ × ℝ ↦ (μ, p)) L (𝓝 μ ×ˢ L) :=
    tendsto_const_nhds.prodMk tendsto_id
  have hw (μ : I) : Continuous (w μ) := hW.comp (Continuous.prodMk_right μ)
  have h₀ (μ : I) (t : I) : Tendsto (w μ) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)) :=
    (H₀ μ t).comp (hmem μ _)
  have h₁ (μ : I) (t : I) : Tendsto (w μ) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)) :=
    (H₁ μ t).comp (hmem μ _)
  exact RawCap.transportAlong_eq_of_continuous
    (fun μ ↦ asymptoticLoopHomotopy (hw μ) (hloop μ) (h₀ μ) (h₁ μ))
    (continuous_asymptoticLoopHomotopy_family hw hloop h₀ h₁ hW
      (γ₀.continuous.comp continuous_snd) (γ₁.continuous.comp continuous_snd) H₀ H₁) D

end Topological

/-! ### The time reparametrization of a cylinder cut off at two heights -/

section Reparam

open scoped unitInterval

/-- For heights `c < a`, the clamp of the logit coordinate of `r ∈ [0, 1]` to `[c, a]`, rescaled
affinely to `[0, 1]`. A cylinder constant below `c` and above `a`, read in the logit coordinate,
is the same cylinder on `[c, a]` read in this time. -/
private def logitClamp {c a : ℝ} (hca : c < a) (r : I) : I :=
  ⟨(Real.log (projIcc (sigmoid c) (sigmoid a) (sigmoid_strictMono hca).le r /
      (1 - projIcc (sigmoid c) (sigmoid a) (sigmoid_strictMono hca).le r)) - c) / (a - c), by
    have hp := (projIcc (sigmoid c) (sigmoid a) (sigmoid_strictMono hca).le r).property
    have h₀ : 0 < (projIcc (sigmoid c) (sigmoid a) (sigmoid_strictMono hca).le r : ℝ) :=
      (sigmoid_pos c).trans_le hp.1
    have h₁ : (projIcc (sigmoid c) (sigmoid a) (sigmoid_strictMono hca).le r : ℝ) < 1 :=
      hp.2.trans_lt (sigmoid_lt_one a)
    have hc : c ≤ Real.log (projIcc (sigmoid c) (sigmoid a) (sigmoid_strictMono hca).le r /
        (1 - projIcc (sigmoid c) (sigmoid a) (sigmoid_strictMono hca).le r)) := by
      rw [← sigmoid_le_iff, sigmoid_log_div_one_sub h₀ h₁]
      exact hp.1
    have ha := (log_div_one_sub_le_iff h₀ h₁).2 hp.2
    exact ⟨div_nonneg (sub_nonneg.2 hc) (sub_pos.2 hca).le,
      (div_le_one (sub_pos.2 hca)).2 (by linarith)⟩⟩

private theorem continuous_logitClamp {c a : ℝ} (hca : c < a) : Continuous (logitClamp hca) := by
  have hp (r : I) : (projIcc (sigmoid c) (sigmoid a) (sigmoid_strictMono hca).le r : ℝ) ∈
      Ioo (0 : ℝ) 1 :=
    ⟨(sigmoid_pos c).trans_le (projIcc (sigmoid c) (sigmoid a) _ (r : ℝ)).property.1,
      (projIcc (sigmoid c) (sigmoid a) _ (r : ℝ)).property.2.trans_lt (sigmoid_lt_one a)⟩
  refine Continuous.subtype_mk (Continuous.div_const (Continuous.sub ?_ continuous_const) _) _
  exact continuousOn_log_div_one_sub.comp_continuous
    (continuous_subtypeVal.comp (continuous_projIcc.comp continuous_subtypeVal)) hp

/-- At a time `r ∈ (0, 1)`, the affine image of `logitClamp` in `[c, a]` is the clamp of the logit
coordinate of `r` to `[c, a]`. -/
private theorem add_mul_logitClamp {c a : ℝ} (hca : c < a) {r : I} (h₀ : 0 < (r : ℝ))
    (h₁ : (r : ℝ) < 1) :
    c + (a - c) * (logitClamp hca r : ℝ) = max c (min (Real.log (r / (1 - r))) a) := by
  have hac : a - c ≠ 0 := (sub_pos.2 hca).ne'
  simp only [logitClamp]
  rw [mul_div_cancel₀ _ hac, add_sub_cancel]
  rcases le_total (r : ℝ) (sigmoid c) with hr | hr
  · rw [projIcc_of_le_left _ hr, log_sigmoid_div_one_sub,
      max_eq_left (min_le_left _ _ |>.trans ((log_div_one_sub_le_iff h₀ h₁).2 hr))]
  rcases le_total (r : ℝ) (sigmoid a) with hr' | hr'
  · rw [projIcc_of_mem _ ⟨hr, hr'⟩, min_eq_left ((log_div_one_sub_le_iff h₀ h₁).2 hr'),
      max_eq_right]
    rw [← sigmoid_le_iff, sigmoid_log_div_one_sub h₀ h₁]
    exact hr
  · have ha : a ≤ Real.log (r / (1 - r)) := by
      rw [← sigmoid_le_iff, sigmoid_log_div_one_sub h₀ h₁]
      exact hr'
    rw [projIcc_of_right_le _ hr', log_sigmoid_div_one_sub, min_eq_right ha, max_eq_right hca.le]

private theorem logitClamp_zero {c a : ℝ} (hca : c < a) : logitClamp hca 0 = 0 := by
  ext
  simp [logitClamp, projIcc_of_le_left _ (sigmoid_pos c).le]

private theorem logitClamp_one {c a : ℝ} (hca : c < a) : logitClamp hca 1 = 1 := by
  ext
  simp [logitClamp, projIcc_of_right_le _ (sigmoid_lt_one a).le, div_self (sub_pos.2 hca).ne']

end Reparam

/-! ### The cutoff height -/

section Height

open scoped ContDiff

/-- The height `b - 1 + (s - (b - 1)) p(2 (s - (b - 1)))`, with the profile
`p = Real.smoothTransition`: it is `b - 1` below the height `b - 1` and `s` above `b - 1/2`. -/
private def tailHeight (b s : ℝ) : ℝ :=
  b - 1 + (s - (b - 1)) * smoothTransition (2 * (s - (b - 1)))

private theorem tailHeight_of_le {b s : ℝ} (hs : s ≤ b - 1) : tailHeight b s = b - 1 := by
  simp [tailHeight, smoothTransition.zero_of_nonpos (by linarith : 2 * (s - (b - 1)) ≤ 0)]

private theorem tailHeight_of_ge {b s : ℝ} (hs : b - 1 / 2 ≤ s) : tailHeight b s = s := by
  simp [tailHeight, smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * (s - (b - 1)))]

private theorem tailHeight_le_max (b s : ℝ) : tailHeight b s ≤ max s (b - 1) := by
  rcases le_total s (b - 1) with hs | hs
  · rw [tailHeight_of_le hs]
    exact le_max_right _ _
  · refine le_max_of_le_left ?_
    have := mul_le_of_le_one_right (sub_nonneg.2 hs) (smoothTransition.le_one (2 * (s - (b - 1))))
    simp only [tailHeight]
    linarith

private theorem contDiff_tailHeight (b : ℝ) : ContDiff ℝ ∞ (tailHeight b) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))

/-- For `ν ∈ [0, 1]`, the interpolation `s + ν (tailHeight b s - s)` lies below `max s (b - 1)`. -/
private theorem add_mul_tailHeight_sub_le {b s ν : ℝ} (hν : ν ∈ Icc (0 : ℝ) 1) :
    s + ν * (tailHeight b s - s) ≤ max s (b - 1) := by
  have h₁ := tailHeight_le_max b s
  have h₂ := le_max_left s (b - 1)
  nlinarith [hν.1, hν.2]

end Height

/-! ### Deforming the tail inside a tube -/

section Tube

open scoped unitInterval

variable {M : Type*} [TopologicalSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The data of a tube around the asymptotic loop `g` of a cylinder `w`, below the height `b`: a
map `Φ` into a normed space with a continuous retraction `R`, defined on an open set `V`, onto an
open set `U` of the manifold, such that the `δ`-neighbourhoods of the points `Φ (g t)` lie in `V`,
and the loops of `w` below the height `b` lie in `U` and are `δ`-close to `g` after `Φ`. -/
private structure IsTube (Φ : M → E') (R : E' → M) (V : Set E') (U : Set M) (w : ℝ × ℝ → M)
    (g : ℝ → M) (b δ : ℝ) : Prop where
  continuous : Continuous Φ
  isOpen : IsOpen V
  continuousOn : ContinuousOn R V
  apply_apply : ∀ y ∈ U, R (Φ y) = y
  mem : ∀ t, g t ∈ U
  mem_of_dist_lt : ∀ t y, dist y (Φ (g t)) < δ → y ∈ V
  close : ∀ s ≤ b, ∀ t, w (s, t) ∈ U ∧ dist (Φ (w (s, t))) (Φ (g t)) < δ

/-- The members of the deformation of the cylinder `w` inside a tube: below the height `b`, the
point of the segment from `Φ (w (s + ν (tailHeight b s - s), t))` to `Φ (g t)` at the parameter
`μ p(b - 1 - s)`, retracted by `R`; above `b`, the cylinder `w` itself. For `μ = ν = 0` this is
`w`. For `μ = ν = 1` it is the constant loop `g` below `b - 2`, the straight cylinder from the loop
of `w` at the height `b - 1` to `g` between `b - 2` and `b - 1`, and `w` with the height
`tailHeight b s` above `b - 1`. -/
private def tailMap (Φ : M → E') (R : E' → M) (w : ℝ × ℝ → M) (g : ℝ → M) (b μ ν : ℝ)
    (z : ℝ × ℝ) : M :=
  if z.1 ≤ b then
    R (AffineMap.lineMap (Φ (w (z.1 + ν * (tailHeight b z.1 - z.1), z.2))) (Φ (g z.2))
      (μ * smoothTransition (b - 1 - z.1)))
  else w z

variable {Φ : M → E'} {R : E' → M} {V : Set E'} {U : Set M} {w : ℝ × ℝ → M} {g : ℝ → M}
  {b δ : ℝ}

/-- Below the height `b`, the points of the segments defining `tailMap` are `δ`-close to
`Φ (g t)`. -/
private theorem IsTube.dist_lineMap_lt (h : IsTube Φ R V U w g b δ) {s μ ν : ℝ} (hs : s ≤ b)
    (hμ : μ ∈ Icc (0 : ℝ) 1) (hν : ν ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    dist (AffineMap.lineMap (Φ (w (s + ν * (tailHeight b s - s), t))) (Φ (g t))
      (μ * smoothTransition (b - 1 - s))) (Φ (g t)) < δ := by
  have hc₀ : 0 ≤ μ * smoothTransition (b - 1 - s) := mul_nonneg hμ.1 (smoothTransition.nonneg _)
  have hc₁ : μ * smoothTransition (b - 1 - s) ≤ 1 :=
    (mul_le_of_le_one_right hμ.1 (smoothTransition.le_one _)).trans hμ.2
  have hle : s + ν * (tailHeight b s - s) ≤ b :=
    (add_mul_tailHeight_sub_le hν).trans (max_le hs (by linarith))
  rw [dist_lineMap_right, Real.norm_of_nonneg (by linarith)]
  exact (mul_le_of_le_one_left dist_nonneg (by linarith)).trans_lt (h.close _ hle t).2

/-- Above the height `b - 1/2` every member of the deformation is the cylinder `w`. -/
private theorem IsTube.tailMap_of_lt (h : IsTube Φ R V U w g b δ) (μ ν : ℝ) {z : ℝ × ℝ}
    (hz : b - 1 / 2 < z.1) : tailMap Φ R w g b μ ν z = w z := by
  obtain ⟨s, t⟩ := z
  unfold tailMap
  split_ifs with hs
  · dsimp only at hs hz ⊢
    rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero, AffineMap.lineMap_apply_zero,
      tailHeight_of_ge hz.le, sub_self, mul_zero, add_zero, h.apply_apply _ (h.close s hs t).1]
  · rfl

/-- The first member of the deformation is the cylinder `w`. -/
private theorem IsTube.tailMap_zero_zero (h : IsTube Φ R V U w g b δ) :
    tailMap Φ R w g b 0 0 = w := by
  ext ⟨s, t⟩
  unfold tailMap
  split_ifs with hs
  · simp only [zero_mul, AffineMap.lineMap_apply_zero, add_zero]
    exact h.apply_apply _ (h.close s hs t).1
  · rfl

/-- Below the height `b - 2`, the members with `μ = 1` are the loop `g`. -/
private theorem IsTube.tailMap_one (h : IsTube Φ R V U w g b δ) (ν : ℝ) {z : ℝ × ℝ}
    (hz : z.1 ≤ b - 2) : tailMap Φ R w g b 1 ν z = g z.2 := by
  have hb : z.1 ≤ b := by linarith
  simp only [tailMap, hb, ↓reduceIte]
  rw [smoothTransition.one_of_one_le (by linarith), mul_one, AffineMap.lineMap_apply_one,
    h.apply_apply _ (h.mem _)]

omit [TopologicalSpace M] in
/-- Below the height `b - 1`, the last member of the deformation is the straight cylinder from the
loop of `w` at the height `b - 1` to `g`, run backwards from `b - 1`. -/
private theorem tailMap_one_one_of_le {z : ℝ × ℝ} (hz : z.1 ≤ b - 1) :
    tailMap Φ R w g b 1 1 z = R (AffineMap.lineMap (Φ (w (b - 1, z.2))) (Φ (g z.2))
      (smoothTransition (b - 1 - z.1))) := by
  have hb : z.1 ≤ b := by linarith
  simp only [tailMap, hb, ↓reduceIte]
  rw [tailHeight_of_le hz, one_mul, one_mul, add_sub_cancel]

/-- Above the height `b - 1`, the last member of the deformation is `w` with the height
`tailHeight b s`. -/
private theorem IsTube.tailMap_one_one_of_ge (h : IsTube Φ R V U w g b δ) {z : ℝ × ℝ}
    (hz : b - 1 ≤ z.1) : tailMap Φ R w g b 1 1 z = w (tailHeight b z.1, z.2) := by
  obtain ⟨s, t⟩ := z
  dsimp only at hz ⊢
  unfold tailMap
  split_ifs with hs
  · have hle : tailHeight b s ≤ b := (tailHeight_le_max b s).trans (max_le hs (by linarith))
    rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero, AffineMap.lineMap_apply_zero,
      one_mul, add_sub_cancel, h.apply_apply _ (h.close _ hle t).1]
  · rw [tailHeight_of_ge (by linarith)]

/-- The last member of the deformation does not see heights below `b - 2`. -/
private theorem IsTube.tailMap_one_one_max (h : IsTube Φ R V U w g b δ) (m t : ℝ) :
    tailMap Φ R w g b 1 1 (max (b - 2) m, t) = tailMap Φ R w g b 1 1 (m, t) := by
  rcases le_total m (b - 2) with hm | hm
  · rw [max_eq_left hm, h.tailMap_one _ le_rfl, h.tailMap_one _ hm]
  · rw [max_eq_right hm]

/-- The deformation is continuous jointly in its two parameters in `[0, 1]` and the point. -/
private theorem IsTube.continuous_tailMap (h : IsTube Φ R V U w g b δ) (hw : Continuous w)
    (hg : Continuous g) {X : Type*} [TopologicalSpace X] {μ ν : X → ℝ} {z : X → ℝ × ℝ}
    (hμ : Continuous μ) (hν : Continuous ν) (hz : Continuous z) (hμ₁ : ∀ x, μ x ∈ Icc (0 : ℝ) 1)
    (hν₁ : ∀ x, ν x ∈ Icc (0 : ℝ) 1) :
    Continuous fun x ↦ tailMap Φ R w g b (μ x) (ν x) (z x) := by
  refine continuous_if_le (continuous_fst.comp hz) continuous_const ?_ (hw.comp hz).continuousOn ?_
  · refine h.continuousOn.comp (Continuous.continuousOn ?_) fun x hx ↦
      h.mem_of_dist_lt _ _ (h.dist_lineMap_lt hx (hμ₁ x) (hν₁ x) _)
    refine Continuous.lineMap (h.continuous.comp (hw.comp ?_))
      (h.continuous.comp (hg.comp (continuous_snd.comp hz))) ?_
    · exact ((continuous_fst.comp hz).add (hν.mul (((contDiff_tailHeight b).continuous.comp
        (continuous_fst.comp hz)).sub (continuous_fst.comp hz)))).prodMk (continuous_snd.comp hz)
    · exact hμ.mul (smoothTransition.continuous.comp (continuous_const.sub
        (continuous_fst.comp hz)))
  · intro x hx
    rw [show z x = (b, (z x).2) from Prod.ext hx rfl]
    dsimp only
    rw [tailHeight_of_ge (by linarith), sub_self, mul_zero, add_zero,
      smoothTransition.zero_of_nonpos (by linarith), mul_zero, AffineMap.lineMap_apply_zero,
      h.apply_apply _ (h.close _ le_rfl _).1]

omit [TopologicalSpace M] in
/-- The members of the deformation are `1`-periodic in the angular coordinate. -/
private theorem tailMap_add_one (hwp : ∀ z : ℝ × ℝ, w (z.1, z.2 + 1) = w z) (hgp : Periodic g 1)
    (μ ν : ℝ) (z : ℝ × ℝ) : tailMap Φ R w g b μ ν (z.1, z.2 + 1) = tailMap Φ R w g b μ ν z := by
  simp only [tailMap, hgp z.2]
  rw [hwp (z.1 + ν * (tailHeight b z.1 - z.1), z.2), hwp z]

end Tube

/-! ### Smoothness of the deformed cylinder and the tube -/

section Manifold

open scoped ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {Φ : M → E'} {R : E' → M} {V : Set E'} {U : Set M} {w : ℝ × ℝ → M} {g : ℝ → M} {b δ : ℝ}

omit [ChartedSpace H M] in
/-- The points of the segments from `Φ (w (b', t))` to `Φ (g t)`, at a height `b' ≤ b` of a tube,
lie in `V`. -/
private theorem IsTube.lineMap_mem (h : IsTube Φ R V U w g b δ) {b' : ℝ} (hb' : b' ≤ b) (t : ℝ)
    {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    AffineMap.lineMap (Φ (w (b', t))) (Φ (g t)) c ∈ V := by
  refine h.mem_of_dist_lt t _ ?_
  rw [dist_lineMap_right, Real.norm_of_nonneg (by linarith)]
  exact (mul_le_of_le_one_left dist_nonneg (by linarith)).trans_lt (h.close b' hb' t).2

/-- The straight cylinder `(s, t) ↦ R (Φ (w (b', t)) + p(s) (Φ (g t) - Φ (w (b', t))))` of a tube,
at a height `b' ≤ b`, is smooth. -/
private theorem IsTube.contMDiff_comp_lineMap (h : IsTube Φ R V U w g b δ)
    (hΦ : ContMDiff I 𝓘(ℝ, E') ∞ Φ) (hR : ContMDiffOn 𝓘(ℝ, E') I ∞ R V)
    (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ w) (hg : ContMDiff 𝓘(ℝ) I ∞ g) {b' : ℝ} (hb' : b' ≤ b) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun z : ℝ × ℝ ↦
      R (AffineMap.lineMap (Φ (w (b', z.2))) (Φ (g z.2)) (smoothTransition z.1)) :=
  hR.comp_contMDiff (contMDiff_iff_contDiff.2 (ContDiff.lineMap
    (contMDiff_iff_contDiff.1 (hΦ.comp (hw.comp (contDiff_const.prodMk contDiff_snd).contMDiff)))
    (contMDiff_iff_contDiff.1 ((hΦ.comp hg).comp contDiff_snd.contMDiff))
    (smoothTransition.contDiff.comp contDiff_fst))) fun z ↦
    h.lineMap_mem hb' z.2 (smoothTransition.nonneg z.1) (smoothTransition.le_one z.1)

/-- The last member of the deformation is smooth: below the height `b` it is a smooth map
retracted into the manifold, and above `b - 1/2` it is `w`. -/
private theorem IsTube.contMDiff_tailMap (h : IsTube Φ R V U w g b δ)
    (hΦ : ContMDiff I 𝓘(ℝ, E') ∞ Φ) (hR : ContMDiffOn 𝓘(ℝ, E') I ∞ R V)
    (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ w) (hg : ContMDiff 𝓘(ℝ) I ∞ g) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (tailMap Φ R w g b 1 1) := by
  intro z
  by_cases hz : z.1 < b
  · have hin : ContDiff ℝ ∞ fun z : ℝ × ℝ ↦
        AffineMap.lineMap (Φ (w (z.1 + 1 * (tailHeight b z.1 - z.1), z.2))) (Φ (g z.2))
          (1 * smoothTransition (b - 1 - z.1)) :=
      ContDiff.lineMap (contMDiff_iff_contDiff.1 (hΦ.comp (hw.comp
          ((contDiff_fst.add (contDiff_const.mul (((contDiff_tailHeight b).comp contDiff_fst).sub
            contDiff_fst))).prodMk contDiff_snd).contMDiff)))
        (contMDiff_iff_contDiff.1 ((hΦ.comp hg).comp contDiff_snd.contMDiff))
        (contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_fst)))
    refine ((hR.contMDiffAt (h.isOpen.mem_nhds (h.mem_of_dist_lt _ _
      (h.dist_lineMap_lt hz.le ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩ z.2)))).comp z
        hin.contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hz] with z' hz'
    simp only [tailMap, le_of_lt (show z'.1 < b from hz'), ↓reduceIte, Function.comp_apply]
  · refine (hw z).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
      (show b - 1 / 2 < z.1 by linarith [not_lt.1 hz])] with z' hz'
    exact h.tailMap_of_lt 1 1 hz'

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]

/-- **A tube around the asymptotic loop.** If the loops of a cylinder `w` converge to a smooth
loop `g` as `s → -∞`, then for some smooth map `Φ` into a Euclidean space, smooth retraction `R`
and `δ > 0`, the cylinder lies in a tube around `g` below some height `b₀`, and so below every
height `b ≤ b₀`. -/
private theorem exists_isTube (hg : ContMDiff 𝓘(ℝ) I ∞ g) (hgp : Periodic g 1)
    (hwp : ∀ z : ℝ × ℝ, w (z.1, z.2 + 1) = w z)
    (h₀ : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto w (atBot ×ˢ 𝓝 t) (𝓝 (g t))) :
    ∃ (n : ℕ) (Φ : M → EuclideanSpace ℝ (Fin n)) (R : EuclideanSpace ℝ (Fin n) → M)
      (V : Set (EuclideanSpace ℝ (Fin n))) (U : Set M) (δ : ℝ),
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ Φ ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ R V ∧
        ∃ b₀, ∀ b ≤ b₀, IsTube Φ R V U w g b δ := by
  have hKc : IsCompact (g '' Icc 0 1) := isCompact_Icc.image hg.continuous
  have hgK (t : ℝ) : g t ∈ g '' Icc 0 1 := ⟨_, unitInterval.fract_mem t, hgp.apply_fract t⟩
  obtain ⟨U, hUo, hKU, n, Φ, hΦ, V, hVo, hΦV, R, hR, -, hRΦ⟩ :=
    hKc.exists_euclidean_retraction (I := I) ⟨_, hgK 0⟩
  obtain ⟨δ, hδ, hδV⟩ := (hKc.image hΦ.continuous).exists_thickening_subset_open hVo
    ((image_mono hKU).trans hΦV)
  -- Below some height, the loops of `w` lie in `U` and are `δ`-close to `g` after `Φ`.
  have hU := isCompact_Icc.eventually_forall_mem_of_tendsto_prod_nhds (f := fun s t ↦ w (s, t))
    hUo h₀ fun t _ ↦ hKU (hgK t)
  have hclose := isCompact_Icc.eventually_forall_mem_of_tendsto_prod_nhds
    (f := fun s t ↦ (Φ (w (s, t)), Φ (g t))) (g := fun t ↦ (Φ (g t), Φ (g t)))
    (t := {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | dist q.1 q.2 < δ})
    (isOpen_lt continuous_dist continuous_const)
    (fun t ht ↦ ((hΦ.continuous.tendsto _).comp (h₀ t ht)).prodMk_nhds
      (((hΦ.continuous.comp hg.continuous).tendsto t).comp tendsto_snd)) fun t _ ↦ by simpa
  obtain ⟨b₀, hb₀⟩ := eventually_atBot.1 (hU.and hclose)
  refine ⟨n, Φ, R, V, U, δ, hΦ, hR, b₀, fun b hb ↦ ⟨hΦ.continuous, hVo, hR.continuousOn,
    hRΦ, fun t ↦ hKU (hgK t), fun t y hy ↦ hδV (ball_subset_thickening
      (mem_image_of_mem Φ (hgK t)) δ hy), fun s hs t ↦ ?_⟩⟩
  have hper : Periodic (fun t ↦ w (s, t)) 1 := fun t ↦ hwp (s, t)
  obtain ⟨h₁, h₂⟩ := hb₀ s (hs.trans hb)
  rw [← hper.apply_fract t, ← hgp.apply_fract t]
  exact ⟨h₁ _ (unitInterval.fract_mem t), h₂ _ (unitInterval.fract_mem t)⟩

end Manifold

/-! ### Lifting caps along the deformed tail -/

section Deformation

variable {M : Type*} [TopologicalSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {Φ : M → E'} {R : E' → M} {V : Set E'} {U : Set M} {w : ℝ × ℝ → M} {g : ℝ → M} {b δ a : ℝ}

omit [NormedSpace ℝ E'] in
/-- The radius of a tube is positive. -/
private theorem IsTube.pos (h : IsTube Φ R V U w g b δ) : 0 < δ :=
  dist_nonneg.trans_lt (h.close b le_rfl 0).2

/-- Above the height `a > b - 1/2`, every member of the deformation, cut off at `a`, is the loop
of `w` at the height `a`, so its loops converge to that loop as `s → ∞`, uniformly in the member. -/
private theorem IsTube.tendsto_tailMap_atTop (h : IsTube Φ R V U w g b δ) (hw : Continuous w)
    (hba : b < a) (p : unitInterval → ℝ × ℝ) (μ₀ : unitInterval) (t₀ : ℝ) :
    Tendsto (fun q : unitInterval × ℝ × ℝ ↦
        tailMap Φ R w g b (p q.1).1 (p q.1).2 (min q.2.1 a, q.2.2))
      (𝓝 μ₀ ×ˢ (atTop ×ˢ 𝓝 t₀)) (𝓝 (w (a, t₀))) := by
  refine (((hw.comp (continuous_const.prodMk continuous_id)).tendsto t₀).comp
    (tendsto_snd.comp tendsto_snd)).congr' ?_
  filter_upwards [((eventually_ge_atTop a).prod_inl (𝓝 t₀)).prod_inr (𝓝 μ₀)] with q hq
  rw [min_eq_right hq, h.tailMap_of_lt _ _ (by dsimp only; linarith)]
  rfl

/-- Along a path of parameters each of which either starts the segments at the loops of `w`
(`ν = 0`) or runs them all the way to `g` (`μ = 1`), such as the path from `(0, 0)` through
`(1, 0)` to `(1, 1)`, the loops of the members converge to `g` as `s → -∞`, uniformly in the
member. -/
private theorem IsTube.tendsto_tailMap_atBot (h : IsTube Φ R V U w g b δ) (hg : Continuous g)
    (hwlim : ∀ t : unitInterval, Tendsto w (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (g t)))
    {p : unitInterval → ℝ × ℝ} (hp₁ : ∀ μ, (p μ).1 ∈ Icc (0 : ℝ) 1)
    (hp : ∀ μ, (p μ).2 = 0 ∨ (p μ).1 = 1) (μ₀ t₀ : unitInterval) :
    Tendsto (fun q : unitInterval × ℝ × ℝ ↦
        tailMap Φ R w g b (p q.1).1 (p q.1).2 (min q.2.1 a, q.2.2))
      (𝓝 μ₀ ×ˢ (atBot ×ˢ 𝓝 (t₀ : ℝ))) (𝓝 (g t₀)) := by
  have hgt : Φ (g t₀) ∈ V := h.mem_of_dist_lt t₀ _ (by rw [dist_self]; exact h.pos)
  rw [← h.apply_apply _ (h.mem t₀)]
  have hA : Tendsto (fun q : unitInterval × ℝ × ℝ ↦ Φ (w q.2))
      (𝓝 μ₀ ×ˢ (atBot ×ˢ 𝓝 (t₀ : ℝ))) (𝓝 (Φ (g t₀))) :=
    (h.continuous.tendsto _).comp ((hwlim t₀).comp tendsto_snd)
  have hB : Tendsto (fun q : unitInterval × ℝ × ℝ ↦ Φ (g q.2.2))
      (𝓝 μ₀ ×ˢ (atBot ×ˢ 𝓝 (t₀ : ℝ))) (𝓝 (Φ (g t₀))) :=
    ((h.continuous.comp hg).tendsto (t₀ : ℝ)).comp (tendsto_snd.comp tendsto_snd)
  -- Below `b - 2` the points of the segments are no further from `Φ (g t)` than `Φ (w (s, t))`.
  have hy := hB.congr_dist (f₂ := fun q : unitInterval × ℝ × ℝ ↦ AffineMap.lineMap
    (Φ (w (q.2.1 + (p q.1).2 * (tailHeight b q.2.1 - q.2.1), q.2.2))) (Φ (g q.2.2))
    ((p q.1).1 * smoothTransition (b - 1 - q.2.1))) <| by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ (by simpa using hB.dist hA)
    filter_upwards [((eventually_le_atBot (b - 2)).prod_inl (𝓝 (t₀ : ℝ))).prod_inr (𝓝 μ₀)]
      with q hq
    rw [dist_comm, dist_lineMap_right, smoothTransition.one_of_one_le (by linarith), mul_one]
    rcases hp q.1 with h0 | h1
    · rw [h0, zero_mul, add_zero, dist_comm (Φ (g q.2.2)),
        Real.norm_of_nonneg (sub_nonneg.2 (hp₁ q.1).2)]
      exact mul_le_of_le_one_left dist_nonneg (by linarith [(hp₁ q.1).1])
    · rw [h1, sub_self, norm_zero, zero_mul]
      exact dist_nonneg
  refine ((h.continuousOn.continuousAt (h.isOpen.mem_nhds hgt)).tendsto.comp hy).congr' ?_
  filter_upwards [((eventually_le_atBot (min a b)).prod_inl (𝓝 (t₀ : ℝ))).prod_inr (𝓝 μ₀)]
    with q hq
  simp [tailMap, min_eq_left (hq.trans (min_le_left _ _)), hq.trans (min_le_right _ _)]

/-- **Lifting caps along the deformation.** Lifting a raw cap of `g` along the half-cylinder of
`w` below the height `a` gives the same raw cap as lifting it along the half-cylinder of the last
member of the deformation inside the tube. -/
private theorem IsTube.transportAlong_eq (h : IsTube Φ R V U w g b δ) (hw : Continuous w)
    (hwp : ∀ z : ℝ × ℝ, w (z.1, z.2 + 1) = w z) (hg : Continuous g) (hgp : Periodic g 1)
    (hwlim : ∀ t : unitInterval, Tendsto w (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (g t))) (hba : b < a)
    {x y : M} {γ₀ : Path x x} {γ₁ : Path y y} (hγ₀ : ∀ t : unitInterval, γ₀ t = g t)
    (hγ₁ : ∀ t : unitInterval, γ₁ t = w (a, t))
    {hv : Continuous fun z : ℝ × ℝ ↦ w (min z.1 a, z.2)}
    {hloop : ∀ s, w (min s a, 0) = w (min s a, 1)}
    {h₀ : ∀ t : unitInterval,
      Tendsto (fun z : ℝ × ℝ ↦ w (min z.1 a, z.2)) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t))}
    {h₁ : ∀ t : unitInterval,
      Tendsto (fun z : ℝ × ℝ ↦ w (min z.1 a, z.2)) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t))}
    {hv' : Continuous fun z : ℝ × ℝ ↦ tailMap Φ R w g b 1 1 (min z.1 a, z.2)}
    {hloop' : ∀ s, tailMap Φ R w g b 1 1 (min s a, 0) = tailMap Φ R w g b 1 1 (min s a, 1)}
    {h₀' : ∀ t : unitInterval, Tendsto (fun z : ℝ × ℝ ↦ tailMap Φ R w g b 1 1 (min z.1 a, z.2))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t))}
    {h₁' : ∀ t : unitInterval, Tendsto (fun z : ℝ × ℝ ↦ tailMap Φ R w g b 1 1 (min z.1 a, z.2))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t))} (D : RawCap γ₀) :
    RawCap.transportAlong (asymptoticLoopHomotopy hv hloop h₀ h₁) D =
      RawCap.transportAlong (asymptoticLoopHomotopy hv' hloop' h₀' h₁') D := by
  -- The parameters run from `(0, 0)` to `(1, 0)`, moving along the segments, and then to
  -- `(1, 1)`, reparametrizing the height.
  let p : unitInterval → ℝ × ℝ := fun μ ↦ (min (2 * μ) 1, max (2 * μ - 1) 0)
  have hp₁ (μ : unitInterval) : (p μ).1 ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (by linarith [μ.property.1]) zero_le_one, min_le_right _ _⟩
  have hp₂ (μ : unitInterval) : (p μ).2 ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_right _ _, max_le (by linarith [μ.property.2]) zero_le_one⟩
  have hp (μ : unitInterval) : (p μ).2 = 0 ∨ (p μ).1 = 1 := by
    rcases le_total (2 * (μ : ℝ)) 1 with hμ | hμ
    · exact .inl (max_eq_right (by linarith))
    · exact .inr (min_eq_right hμ)
  let P : unitInterval → ℝ × ℝ → M := fun μ z ↦ tailMap Φ R w g b (p μ).1 (p μ).2 (min z.1 a, z.2)
  have hPc : Continuous fun q : unitInterval × ℝ × ℝ ↦ P q.1 q.2 :=
    h.continuous_tailMap hw hg (by fun_prop) (by fun_prop) (by fun_prop) (fun q ↦ hp₁ q.1)
      fun q ↦ hp₂ q.1
  have hloopP (μ : unitInterval) (s : ℝ) : P μ (s, 0) = P μ (s, 1) := by
    simpa using (tailMap_add_one hwp hgp (p μ).1 (p μ).2 (min s a, 0)).symm
  have H₀ (μ t : unitInterval) : Tendsto (fun q : unitInterval × ℝ × ℝ ↦ P q.1 q.2)
      (𝓝 μ ×ˢ (atBot ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₀ t)) := by
    rw [hγ₀]
    exact h.tendsto_tailMap_atBot hg hwlim hp₁ hp μ t
  have H₁ (μ t : unitInterval) : Tendsto (fun q : unitInterval × ℝ × ℝ ↦ P q.1 q.2)
      (𝓝 μ ×ˢ (atTop ×ˢ 𝓝 (t : ℝ))) (𝓝 (γ₁ t)) := by
    rw [hγ₁]
    exact h.tendsto_tailMap_atTop hw hba p μ t
  have hm (μ : unitInterval) (L : Filter (ℝ × ℝ)) :
      Tendsto (fun p : ℝ × ℝ ↦ (μ, p)) L (𝓝 μ ×ˢ L) :=
    tendsto_const_nhds.prodMk tendsto_id
  have hP₀ : (fun z : ℝ × ℝ ↦ w (min z.1 a, z.2)) = P 0 := by
    simp only [P, p, Set.Icc.coe_zero, mul_zero, zero_sub, zero_le_one, min_eq_left,
      max_eq_right (show (-1 : ℝ) ≤ 0 by norm_num), h.tailMap_zero_zero]
  have hP₁ : P 1 = fun z : ℝ × ℝ ↦ tailMap Φ R w g b 1 1 (min z.1 a, z.2) := by
    norm_num [P, p]
  calc RawCap.transportAlong (asymptoticLoopHomotopy hv hloop h₀ h₁) D
      = RawCap.transportAlong (asymptoticLoopHomotopy (hPc.comp (Continuous.prodMk_right 0))
          (hloopP 0) (fun t ↦ (H₀ 0 t).comp (hm 0 _)) (fun t ↦ (H₁ 0 t).comp (hm 0 _))) D :=
        congrArg (fun F ↦ RawCap.transportAlong F D) (asymptoticLoopHomotopy_congr hP₀)
    _ = RawCap.transportAlong (asymptoticLoopHomotopy (hPc.comp (Continuous.prodMk_right 1))
          (hloopP 1) (fun t ↦ (H₀ 1 t).comp (hm 1 _)) (fun t ↦ (H₁ 1 t).comp (hm 1 _))) D :=
        transportAlong_asymptoticLoopHomotopy_eq_of_family hPc hloopP H₀ H₁ D
    _ = RawCap.transportAlong (asymptoticLoopHomotopy hv' hloop' h₀' h₁') D :=
        congrArg (fun F ↦ RawCap.transportAlong F D) (asymptoticLoopHomotopy_congr hP₁)

end Deformation

/-! ### The area of the deformed tail -/

section Area

open scoped ContDiff

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : RoughForm I M F 2}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {Φ : M → E'} {R : E' → M} {V : Set E'} {U : Set M} {w : ℝ × ℝ → M} {g : ℝ → M} {b δ a : ℝ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [T2Space M] in
/-- The integral of `φ` over the last member of the deformation on `[b - 2, a]` is the integral
over `w` on `[b - 1, a]` minus the integral over the straight cylinder from the loop of `w` at the
height `b - 1` to `g`. -/
private theorem IsTube.rectangleIntegral_tailMap (h : IsTube Φ R V U w g b δ)
    (hφ : IsSmoothForm I 1 φ) (hΦ : ContMDiff I 𝓘(ℝ, E') ∞ Φ)
    (hR : ContMDiffOn 𝓘(ℝ, E') I ∞ R V) (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ w)
    (hg : ContMDiff 𝓘(ℝ) I ∞ g) (hba : b < a) :
    rectangleIntegral φ (tailMap Φ R w g b 1 1) (b - 2, 0) (a, 1) =
      rectangleIntegral φ w (b - 1, 0) (a, 1) - rectangleIntegral φ (fun z : ℝ × ℝ ↦
        R (AffineMap.lineMap (Φ (w (b - 1, z.2))) (Φ (g z.2)) (smoothTransition z.1)))
        (0, 0) (1, 1) := by
  have hφ₀ : IsSmoothForm I 0 φ := hφ.of_le (by simp)
  have hseg : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 fun z : ℝ × ℝ ↦
      R (AffineMap.lineMap (Φ (w (b - 1, z.2))) (Φ (g z.2)) (smoothTransition z.1)) :=
    (h.contMDiff_comp_lineMap hΦ hR hw hg (show b - 1 ≤ b by linarith)).of_le (by simp)
  -- Below `b - 1` the member is the straight cylinder run backwards.
  have h₁ : rectangleIntegral φ (tailMap Φ R w g b 1 1) (b - 2, 0) (b - 1, 1) =
      -rectangleIntegral φ (fun z : ℝ × ℝ ↦ R (AffineMap.lineMap (Φ (w (b - 1, z.2)))
        (Φ (g z.2)) (smoothTransition z.1))) (0, 0) (1, 1) := by
    rw [rectangleIntegral_congr (v := (fun z : ℝ × ℝ ↦ R (AffineMap.lineMap (Φ (w (b - 1, z.2)))
        (Φ (g z.2)) (smoothTransition z.1))) ∘ Prod.map (fun s ↦ b - 1 - s) id) fun z hz ↦ ?_,
      rectangleIntegral_comp_prodMap_of_contDiff hφ₀ hseg (σ := fun s ↦ b - 1 - s)
        (contDiff_const.sub contDiff_id)]
    · rw [show b - 1 - (b - 2) = 1 by ring, sub_self]
      exact rectangleIntegral_symm_fst φ _ 0 0 1 1
    · rw [uIcc_of_le (by linarith : b - 2 ≤ b - 1)] at hz
      exact tailMap_one_one_of_le hz.1.2
  -- Above `b - 1` it is `w` with the height `tailHeight b s`.
  have h₂ : rectangleIntegral φ (tailMap Φ R w g b 1 1) (b - 1, 0) (a, 1) =
      rectangleIntegral φ w (b - 1, 0) (a, 1) := by
    rw [rectangleIntegral_congr (v := w ∘ Prod.map (tailHeight b) id) fun z hz ↦ ?_,
      rectangleIntegral_comp_prodMap_of_contDiff hφ₀ (hw.of_le (by simp))
        ((contDiff_tailHeight b).of_le (by simp)), tailHeight_of_le le_rfl,
      tailHeight_of_ge (by linarith : b - 1 / 2 ≤ a)]
    rw [uIcc_of_le (by linarith : b - 1 ≤ a)] at hz
    exact h.tailMap_one_one_of_ge hz.1.1
  rw [← rectangleIntegral_add_adjacent_fst hφ₀
    ((h.contMDiff_tailMap hΦ hR hw hg).of_le (by simp)) (b - 2, 0) (a, 1) (b - 1)]
  dsimp only
  rw [h₁, h₂]
  abel

/-- Lifting a raw cap of `g` along the half-cylinder of the last member of the deformation below
the height `a` subtracts the integral of `φ` over that member on `[b - 2, a]`. -/
private theorem IsTube.area_transportAlong_tailMap (h : IsTube Φ R V U w g b δ)
    (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) (hΦ : ContMDiff I 𝓘(ℝ, E') ∞ Φ)
    (hR : ContMDiffOn 𝓘(ℝ, E') I ∞ R V) (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ w)
    (hwp : ∀ z : ℝ × ℝ, w (z.1, z.2 + 1) = w z) (hg : ContMDiff 𝓘(ℝ) I ∞ g) (hgp : Periodic g 1)
    (hba : b < a) {x y : M} {γ₀ : Path x x} {γ₁ : Path y y}
    (hγ₀ : ∀ t : unitInterval, γ₀ t = g t) (hγ₁ : ∀ t : unitInterval, γ₁ t = w (a, t))
    (hv : Continuous fun z : ℝ × ℝ ↦ tailMap Φ R w g b 1 1 (min z.1 a, z.2))
    (hloop : ∀ s, tailMap Φ R w g b 1 1 (min s a, 0) = tailMap Φ R w g b 1 1 (min s a, 1))
    (h₀ : ∀ t : unitInterval, Tendsto (fun z : ℝ × ℝ ↦ tailMap Φ R w g b 1 1 (min z.1 a, z.2))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (h₁ : ∀ t : unitInterval, Tendsto (fun z : ℝ × ℝ ↦ tailMap Φ R w g b 1 1 (min z.1 a, z.2))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hc₀ : ∃ u, IsSmoothBasedCap I γ₀ u) (hc₁ : ∃ u, IsSmoothBasedCap I γ₁ u) (D : RawCap γ₀) :
    RawCap.area φ hc₁ (RawCap.transportAlong (asymptoticLoopHomotopy hv hloop h₀ h₁) D) =
      RawCap.area φ hc₀ D - rectangleIntegral φ (tailMap Φ R w g b 1 1) (b - 2, 0) (a, 1) := by
  have hca : b - 2 < a := by linarith
  have hW := h.contMDiff_tailMap hΦ hR hw hg
  have hWp : ∀ z : ℝ × ℝ, tailMap Φ R w g b 1 1 (z.1, z.2 + 1) = tailMap Φ R w g b 1 1 z :=
    tailMap_add_one hwp hgp 1 1
  -- The member on `[b - 2, a]`, read on the unit square.
  set f := tailMap Φ R w g b 1 1 ∘ Prod.map (fun s : ℝ ↦ b - 2 + (a - (b - 2)) * s) id with hf_def
  have hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f := hW.comp (contMDiff_prodMap_affine _ _)
  have hfp (z : ℝ × ℝ) : f (z.1, z.2 + 1) = f z := by
    obtain ⟨s, t⟩ := z
    simp only [hf_def, Function.comp_apply, Prod.map_apply, id]
    exact hWp (b - 2 + (a - (b - 2)) * s, t)
  have hf₀ (t : unitInterval) : f (0, t) = γ₀ t := by
    rw [hγ₀, hf_def, Function.comp_apply, Prod.map_apply, mul_zero, add_zero,
      h.tailMap_one _ le_rfl]
    rfl
  have hf₁ (t : unitInterval) : f (1, t) = γ₁ t := by
    rw [hγ₁, hf_def, Function.comp_apply, Prod.map_apply, mul_one, add_sub_cancel,
      h.tailMap_of_lt _ _ (by dsimp only; linarith)]
    rfl
  have hfl (s : ℝ) : f (s, 0) = f (s, 1) := by simpa using (hfp (s, 0)).symm
  -- The half-cylinder below `a` is the member on `[b - 2, a]` with its time reparametrized.
  have hG : asymptoticLoopHomotopy hv hloop h₀ h₁ =
      (homotopyOfMap f hf.continuous hf₀ hf₁ hfl).reparamTime (logitClamp hca)
        (continuous_logitClamp hca) (logitClamp_zero hca) (logitClamp_one hca) := by
    ext ⟨r, t⟩
    rw [ContinuousMap.HomotopyWith.reparamTime_apply]
    by_cases hr₀ : (r : ℝ) = 0
    · obtain rfl : r = 0 := Subtype.ext hr₀
      rw [ContinuousMap.HomotopyWith.apply_zero, logitClamp_zero]
      exact (hf₀ t).symm
    by_cases hr₁ : (r : ℝ) = 1
    · obtain rfl : r = 1 := Subtype.ext hr₁
      rw [ContinuousMap.HomotopyWith.apply_one, logitClamp_one]
      exact (hf₁ t).symm
    have hr : (r : ℝ) ∈ Ioo 0 1 := ⟨lt_of_le_of_ne r.property.1 (Ne.symm hr₀),
      lt_of_le_of_ne r.property.2 hr₁⟩
    rw [asymptoticLoopHomotopy_apply_of_mem_Ioo _ _ _ _ hr, homotopyOfMap_apply, hf_def,
      Function.comp_apply, Prod.map_apply, add_mul_logitClamp hca hr.1 hr.2,
      h.tailMap_one_one_max]
    rfl
  rw [hG, RawCap.transportAlong_reparamTime,
    RawCap.area_transportAlong_of_forall_apply_eq hφ hdφ _ hf hfp (fun _ _ ↦ rfl) hc₀ hc₁ D,
    hf_def, rectangleIntegral_comp_prodMap_affine (hφ.of_le (by simp)) (hW.of_le (by simp))]

/-- **The integral over a window of the end.** Below the height of a tube, the integral of `φ`
over `w` on `[b - 1, a]` is the area lost by a raw cap lifted along the half-cylinder below `a`,
plus the integral over the straight cylinder from the loop of `w` at the height `b - 1` to `g`. -/
private theorem IsTube.rectangleIntegral_eq (h : IsTube Φ R V U w g b δ)
    (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) (hΦ : ContMDiff I 𝓘(ℝ, E') ∞ Φ)
    (hR : ContMDiffOn 𝓘(ℝ, E') I ∞ R V) (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ w)
    (hwp : ∀ z : ℝ × ℝ, w (z.1, z.2 + 1) = w z) (hg : ContMDiff 𝓘(ℝ) I ∞ g) (hgp : Periodic g 1)
    (hwlim : ∀ t : unitInterval, Tendsto w (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (g t))) (hba : b < a)
    {x y : M} {γ₀ : Path x x} {γ₁ : Path y y} (hγ₀ : ∀ t : unitInterval, γ₀ t = g t)
    (hγ₁ : ∀ t : unitInterval, γ₁ t = w (a, t))
    (hv : Continuous fun z : ℝ × ℝ ↦ w (min z.1 a, z.2))
    (hloop : ∀ s, w (min s a, 0) = w (min s a, 1))
    (h₀ : ∀ t : unitInterval,
      Tendsto (fun z : ℝ × ℝ ↦ w (min z.1 a, z.2)) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (h₁ : ∀ t : unitInterval,
      Tendsto (fun z : ℝ × ℝ ↦ w (min z.1 a, z.2)) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hc₀ : ∃ u, IsSmoothBasedCap I γ₀ u) (hc₁ : ∃ u, IsSmoothBasedCap I γ₁ u) (D : RawCap γ₀) :
    rectangleIntegral φ w (b - 1, 0) (a, 1) =
      (RawCap.area φ hc₀ D -
        RawCap.area φ hc₁ (RawCap.transportAlong (asymptoticLoopHomotopy hv hloop h₀ h₁) D)) +
        rectangleIntegral φ (fun z : ℝ × ℝ ↦ R (AffineMap.lineMap (Φ (w (b - 1, z.2)))
          (Φ (g z.2)) (smoothTransition z.1))) (0, 0) (1, 1) := by
  have hv' : Continuous fun z : ℝ × ℝ ↦ tailMap Φ R w g b 1 1 (min z.1 a, z.2) :=
    (h.contMDiff_tailMap hΦ hR hw hg).continuous.comp (by fun_prop)
  have hloop' (s : ℝ) : tailMap Φ R w g b 1 1 (min s a, 0) =
      tailMap Φ R w g b 1 1 (min s a, 1) := by
    simpa using (tailMap_add_one hwp hgp 1 1 (min s a, 0)).symm
  have hm (L : Filter (ℝ × ℝ)) :
      Tendsto (fun p : ℝ × ℝ ↦ ((1 : unitInterval), p)) L (𝓝 1 ×ˢ L) :=
    tendsto_const_nhds.prodMk tendsto_id
  have h₀' (t : unitInterval) : Tendsto (fun z : ℝ × ℝ ↦ tailMap Φ R w g b 1 1 (min z.1 a, z.2))
      (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)) := by
    rw [hγ₀]
    exact (h.tendsto_tailMap_atBot hg.continuous hwlim (p := fun _ ↦ (1, 1))
      (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (fun _ ↦ .inr rfl) 1 t).comp (hm _)
  have h₁' (t : unitInterval) : Tendsto (fun z : ℝ × ℝ ↦ tailMap Φ R w g b 1 1 (min z.1 a, z.2))
      (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)) := by
    rw [hγ₁]
    exact (h.tendsto_tailMap_atTop hw.continuous hba (fun _ ↦ (1, 1)) 1 t).comp (hm _)
  rw [h.transportAlong_eq hw.continuous hwp hg.continuous hgp hwlim hba hγ₀ hγ₁ (hv' := hv')
      (hloop' := hloop') (h₀' := h₀') (h₁' := h₁') D,
    h.area_transportAlong_tailMap hφ hdφ hΦ hR hw hwp hg hgp hba hγ₀ hγ₁ hv' hloop' h₀' h₁'
      hc₀ hc₁ D, h.rectangleIntegral_tailMap hφ hΦ hR hw hg hba]
  abel

end Area

/-! ### Lifting caps along an asymptotic end -/

section Main

open scoped ContDiff

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : RoughForm I M F 2}

/-- **The area of a raw cap lifted along an asymptotic end.** Let `w` be a smooth map of the
cylinder into a compact manifold, `1`-periodic in its second coordinate, whose loops converge in
`C¹` to the smooth loop `g` as `s → -∞`, and let `F` be the free homotopy of loops traced by its
half-cylinder below the height `a`, from the loop `γ₀` of `g` to the loop `γ₁` of `w` at the height
`a` (the asymptotic loop homotopy of `z ↦ w (min z.1 a, z.2)`). If both loops have smooth based
caps, then for a closed `C¹` two-form `φ` and a raw cap `D` of `γ₀`, the integrals of `φ` over `w`
on `[b, a] × [0, 1]` converge as `b → -∞`, to the area of `D` minus the area of `D` lifted along
`F`. -/
theorem RawCap.tendsto_rectangleIntegral_atBot_transportAlong_asymptoticLoopHomotopy
    (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) {w : ℝ × ℝ → M}
    (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ w) (hwp : ∀ z : ℝ × ℝ, w (z.1, z.2 + 1) = w z)
    {g : ℝ → M} (hg : ContMDiff 𝓘(ℝ) I ∞ g) (hgp : Periodic g 1)
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun p : ℝ × ℝ ↦
      (⟨w p, Manifold.curveVelocity I (fun t ↦ w (p.1, t)) p.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨g t, Manifold.curveVelocity I g t⟩))
    {x y : M} {γ₀ : Ω M x} {γ₁ : Ω M y} (hγ₀ : ∀ t : unitInterval, γ₀ t = g t) {a : ℝ}
    (hγ₁ : ∀ t : unitInterval, γ₁ t = w (a, t))
    (hv : Continuous fun z : ℝ × ℝ ↦ w (min z.1 a, z.2))
    (hloop : ∀ s, w (min s a, 0) = w (min s a, 1))
    (h₀ : ∀ t : unitInterval,
      Tendsto (fun z : ℝ × ℝ ↦ w (min z.1 a, z.2)) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (h₁ : ∀ t : unitInterval,
      Tendsto (fun z : ℝ × ℝ ↦ w (min z.1 a, z.2)) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hc₀ : ∃ u, IsSmoothBasedCap I γ₀ u) (hc₁ : ∃ u, IsSmoothBasedCap I γ₁ u) (D : RawCap γ₀) :
    Tendsto (fun b ↦ rectangleIntegral φ w (b, 0) (a, 1)) atBot
      (𝓝 (RawCap.area φ hc₀ D -
        RawCap.area φ hc₁ (RawCap.transportAlong (asymptoticLoopHomotopy hv hloop h₀ h₁) D))) := by
  have hwlim (t : unitInterval) : Tendsto w (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (g t)) := by
    rw [← hγ₀]
    refine (h₀ t).congr' ?_
    filter_upwards [(eventually_le_atBot a).prod_inl (𝓝 (t : ℝ))] with z hz
    rw [min_eq_left hz]
  obtain ⟨n, Φ, R, V, U, δ, hΦ, hR, b₀, hb₀⟩ := exists_isTube hg hgp hwp fun t ht ↦ hwlim ⟨t, ht⟩
  have hT := hb₀ b₀ le_rfl
  -- Low enough, the integral over `[b - 1, a]` is the loss of area plus the integral over the
  -- straight cylinder from the loop of `w` at the height `b - 1` to `g`.
  have key : ∀ᶠ b in atBot, rectangleIntegral φ w (b - 1, 0) (a, 1) =
      (RawCap.area φ hc₀ D -
        RawCap.area φ hc₁ (RawCap.transportAlong (asymptoticLoopHomotopy hv hloop h₀ h₁) D)) +
        rectangleIntegral φ (fun z : ℝ × ℝ ↦ R (AffineMap.lineMap (Φ (w (b - 1, z.2)))
          (Φ (g z.2)) (smoothTransition z.1))) (0, 0) (1, 1) := by
    filter_upwards [eventually_le_atBot (min b₀ (a - 1))] with b hb
    exact (hb₀ b (hb.trans (min_le_left _ _))).rectangleIntegral_eq hφ hdφ hΦ hR hw hwp hg hgp
      hwlim (by linarith [hb.trans (min_le_right _ _)]) hγ₀ hγ₁ hv hloop h₀ h₁ hc₀ hc₁ D
  -- The straight cylinders have vanishing area as `b → -∞`.
  have hsub : Tendsto (fun b : ℝ ↦ b - 1) atBot atBot := by
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_right atBot (-1 : ℝ) tendsto_id
  have hseg : Tendsto (fun b ↦ rectangleIntegral φ (fun z : ℝ × ℝ ↦ R (AffineMap.lineMap
      (Φ (w (b - 1, z.2))) (Φ (g z.2)) (smoothTransition z.1))) (0, 0) (1, 1)) atBot (𝓝 0) := by
    refine tendsto_rectangleIntegral_comp_lineMap (hφ.of_le (by simp)) (hΦ.of_le (by simp))
      (hR.of_le (by simp)) hT.isOpen (γ := fun b t ↦ w (b - 1, t)) (hg.of_le (by simp))
      (fun t ↦ hT.mem_of_dist_lt t _ (by rw [dist_self]; exact hT.pos)) ?_
      fun t ht ↦ (hlim t ht).comp (hsub.prodMap tendsto_id)
    filter_upwards [eventually_le_atBot (b₀ + 1)] with b hb
    exact ⟨(hw.comp (contDiff_const.prodMk contDiff_id).contMDiff).of_le (by simp), fun z ↦
      hT.lineMap_mem (by linarith) z.2 (smoothTransition.nonneg z.1) (smoothTransition.le_one z.1)⟩
  have hA := (tendsto_const_nhds (x := RawCap.area φ hc₀ D -
    RawCap.area φ hc₁ (RawCap.transportAlong (asymptoticLoopHomotopy hv hloop h₀ h₁) D))).add hseg
  rw [add_zero] at hA
  simpa only [Function.comp_def, add_sub_cancel_right, id] using
    (hA.congr' (key.mono fun b hb ↦ hb.symm)).comp
      (tendsto_atBot_add_const_right atBot (1 : ℝ) tendsto_id)

/-- **Lifting a raw cap along an asymptotic end subtracts the area of the end.** Under the
hypotheses of
`TauCeti.Floer.RawCap.tendsto_rectangleIntegral_atBot_transportAlong_asymptoticLoopHomotopy`, if
the integrals of `φ` over `w` on `[b, a] × [0, 1]` converge to `A` as `b → -∞`, then lifting a raw
cap of `γ₀` along the half-cylinder of `w` below the height `a` subtracts `A` from its area. -/
theorem RawCap.area_transportAlong_asymptoticLoopHomotopy
    (hφ : IsSmoothForm I 1 φ) (hdφ : mextDeriv φ = 0) {w : ℝ × ℝ → M}
    (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ w) (hwp : ∀ z : ℝ × ℝ, w (z.1, z.2 + 1) = w z)
    {g : ℝ → M} (hg : ContMDiff 𝓘(ℝ) I ∞ g) (hgp : Periodic g 1)
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun p : ℝ × ℝ ↦
      (⟨w p, Manifold.curveVelocity I (fun t ↦ w (p.1, t)) p.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨g t, Manifold.curveVelocity I g t⟩))
    {x y : M} {γ₀ : Ω M x} {γ₁ : Ω M y} (hγ₀ : ∀ t : unitInterval, γ₀ t = g t) {a : ℝ}
    (hγ₁ : ∀ t : unitInterval, γ₁ t = w (a, t))
    (hv : Continuous fun z : ℝ × ℝ ↦ w (min z.1 a, z.2))
    (hloop : ∀ s, w (min s a, 0) = w (min s a, 1))
    (h₀ : ∀ t : unitInterval,
      Tendsto (fun z : ℝ × ℝ ↦ w (min z.1 a, z.2)) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (h₁ : ∀ t : unitInterval,
      Tendsto (fun z : ℝ × ℝ ↦ w (min z.1 a, z.2)) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hc₀ : ∃ u, IsSmoothBasedCap I γ₀ u) (hc₁ : ∃ u, IsSmoothBasedCap I γ₁ u) {A : F}
    (hA : Tendsto (fun b ↦ rectangleIntegral φ w (b, 0) (a, 1)) atBot (𝓝 A)) (D : RawCap γ₀) :
    RawCap.area φ hc₁ (RawCap.transportAlong (asymptoticLoopHomotopy hv hloop h₀ h₁) D) =
      RawCap.area φ hc₀ D - A := by
  rw [tendsto_nhds_unique hA
    (RawCap.tendsto_rectangleIntegral_atBot_transportAlong_asymptoticLoopHomotopy hφ hdφ hw hwp hg
      hgp hlim hγ₀ hγ₁ hv hloop h₀ h₁ hc₀ hc₁ D), sub_sub_cancel]

end Main

namespace SphericalCapClass

open AlgebraicTopology HomotopyGroup

-- `ω` names the area homomorphism here, so the `ContDiff` scope, whose notation includes `ω`, is
-- not opened, and smoothness `∞` is written out.
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [FiniteDimensional ℝ E] [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [CompactSpace M] [T2Space M]
  {σ : RoughForm I M ℝ 2} {hσ : IsSmoothForm I 1 σ} {hdσ : mextDeriv σ = 0}
  {ω : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℝ}
  {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of M) →+ ℤ}

/-- **Lifting a cap class along an asymptotic end subtracts the area of the end.** Under the
hypotheses of `TauCeti.Floer.RawCap.area_transportAlong_asymptoticLoopHomotopy`, lifting a cap
class of `γ₀` along the half-cylinder of `w` below the height `a` subtracts the limit `A` of the
integrals of `σ` over `w` on `[b, a] × [0, 1]` from its area. -/
theorem area_transportAlong_asymptoticLoopHomotopy {w : ℝ × ℝ → M}
    (hw : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) w)
    (hwp : ∀ z : ℝ × ℝ, w (z.1, z.2 + 1) = w z) {g : ℝ → M}
    (hg : ContMDiff 𝓘(ℝ) I ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hgp : Periodic g 1)
    (hlim : ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun p : ℝ × ℝ ↦
      (⟨w p, Manifold.curveVelocity I (fun t ↦ w (p.1, t)) p.2⟩ : TangentBundle I M))
      (atBot ×ˢ 𝓝[Icc 0 1] t) (𝓝 ⟨g t, Manifold.curveVelocity I g t⟩))
    {x y : M} {γ₀ : Ω M x} {γ₁ : Ω M y} (hγ₀ : ∀ t : unitInterval, γ₀ t = g t) {a : ℝ}
    (hγ₁ : ∀ t : unitInterval, γ₁ t = w (a, t))
    (hv : Continuous fun z : ℝ × ℝ ↦ w (min z.1 a, z.2))
    (hloop : ∀ s, w (min s a, 0) = w (min s a, 1))
    (h₀ : ∀ t : unitInterval,
      Tendsto (fun z : ℝ × ℝ ↦ w (min z.1 a, z.2)) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₀ t)))
    (h₁ : ∀ t : unitInterval,
      Tendsto (fun z : ℝ × ℝ ↦ w (min z.1 a, z.2)) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (γ₁ t)))
    (hω₀ : ∀ a, ω (hurewiczIntHom M x 1 a) = sphereIntegralHom x hσ hdσ a)
    (hω₁ : ∀ a, ω (hurewiczIntHom M y 1 a) = sphereIntegralHom y hσ hdσ a)
    (hc₀ : ∃ u, IsSmoothBasedCap I γ₀ u) (hc₁ : ∃ u, IsSmoothBasedCap I γ₁ u) {A : ℝ}
    (hA : Tendsto (fun b ↦ rectangleIntegral σ w (b, 0) (a, 1)) atBot (𝓝 A))
    (q : SphericalCapClass ω c γ₀) :
    area hσ hdσ hω₁ hc₁ (transportAlong (asymptoticLoopHomotopy hv hloop h₀ h₁) q) =
      area hσ hdσ hω₀ hc₀ q - A := by
  induction q using induction_on with
  | h D => rw [transportAlong_mk, area_mk, area_mk,
      RawCap.area_transportAlong_asymptoticLoopHomotopy hσ hdσ hw hwp hg hgp hlim hγ₀ hγ₁ hv hloop
        h₀ h₁ hc₀ hc₁ hA D]

end SphericalCapClass

end TauCeti.Floer
