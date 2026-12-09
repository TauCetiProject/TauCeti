/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Nonsqueezing.MarkedModuli
public import TauCeti.Geometry.Symplectic.Nonsqueezing.StandardBall
public import TauCeti.Geometry.Symplectic.Nonsqueezing.StandardStructure

/-!
# A squeezing embedding misses the evaluation map of the class-`A` spheres

Gromov's proof of the nonsqueezing theorem runs as follows. Let `f` be a smooth symplectic
embedding of the ball `B(r) ⊆ ℂᵐ⁺¹` into the cylinder `{z | |z₀| < R}`. For `π R² ≤ a`, the
inner closed ball of radius `r' < r` is carried by `f` and the chart
`TauCeti.symplecticEmbeddingSphereTorusChart` symplectically into `S²(a) × T`, the product of the
sphere of area `a` with a torus `T` of large periods. Extending the pushed-forward standard
structure gives a compatible almost complex structure `J` on `S²(a) × T`, for which every
nonconstant `J`-sphere through the image `q` of the centre has area at least `π r'²`
(`PartialDiffeomorph.exists_compatible_forall_pi_mul_sq_le_integralTopForm_mpullback`). On the
other hand every sphere of the class `A = [S² × pt]`, whose sphere component has degree one, has
area exactly `a`
(`TauCeti.integralTopForm_mpullback_smul_fubiniStudyForm_prod_torusSymplecticForm_eq_degree_mul`).
So if `a < π r²`, no class-`A` `J`-sphere passes through `q`.

This file proves that statement
(`TauCeti.exists_compatible_notMem_image_eval_degreeOneMarkedSphereModuli`): if `0 < r` and
`π R² ≤ a < π r²`, then for all large periods there is a compatible `J` on `S²(a) × T` for which
the evaluation map `[u, z] ↦ u z` of the one-marked moduli space
`TauCeti.degreeOneMarkedSphereModuli J` of class-`A` spheres is not onto. Gromov's theorem that
this evaluation map is onto for every compatible `J`, which comes from its degree `+1` along a
generic path from the product structure, where the evaluation map is a homeomorphism
(`TauCeti.degreeOneMarkedSphereModuliProdHomeomorph`), and from compactness, is a separate
input. Together with it, the statement says that no symplectic embedding of `B(r)` into the
cylinder of radius `R < r` exists: take `a = π R²`.

The step from a point of the image of the evaluation map to a sphere is
`TauCeti.exists_of_mem_image_eval_degreeOneMarkedSphereModuli`: through such a point passes a smooth
`J`-holomorphic sphere whose sphere component has degree one, and such a sphere is not constant and
has area `a`.

## Main results

* `TauCeti.exists_of_mem_image_eval_degreeOneMarkedSphereModuli`: through every point of the
  image of the evaluation map passes a nonconstant smooth `J`-sphere of area `a`.
* `TauCeti.exists_compatible_notMem_image_eval_degreeOneMarkedSphereModuli`: a symplectic
  embedding of `B(r)` into the cylinder of radius `R`, with `π R² ≤ a < π r²`, gives a compatible
  `J` on `S²(a) × T` whose class-`A` evaluation map is not onto.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. **82** (1985),
  307–347, §0.3.A (the nonsqueezing theorem, proved through `S² × T²ⁿ⁻²`).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 9.3 (the proof of the nonsqueezing theorem).
-/

public section

noncomputable section

open Set Metric Module
open scoped Manifold ContDiff InnerProductSpace Real TauCeti.ComplexManifold

namespace TauCeti

attribute [local instance] Complex.finrank_real_complex_fact

variable {m : ℕ} {a : ℝ}

/-- **The class-`A` spheres through a point have area `a`.** Let `J` be an almost complex
structure on `S²(a) × T`. If `q` is the value `u z` of a one-marked sphere `[u, z]` of the moduli
space `TauCeti.degreeOneMarkedSphereModuli J`, then a smooth `J`-holomorphic sphere passes
through `q`, is not constant, and has symplectic area `a`. -/
theorem exists_of_mem_image_eval_degreeOneMarkedSphereModuli {ι : Type*} [Fintype ι]
    {p : ι ⊕ ι → ℝ} [∀ i, Fact (0 < p i)]
    {J : SmoothAlmostComplexStructure (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ)))
      (OnePoint ℂ × ∀ i, AddCircle (p i))}
    {q : OnePoint ℂ × ∀ i, AddCircle (p i)}
    (hq : q ∈ MarkedUnparametrizedMap.eval '' degreeOneMarkedSphereModuli J) :
    ∃ (u : OnePoint ℂ → OnePoint ℂ × ∀ i, AddCircle (p i))
      (hu : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : ι ⊕ ι ↦ 𝓘(ℝ))) ∞ u),
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J u ∧
      (∃ z, u z = q) ∧ (∃ y, u y ≠ q) ∧
      integralTopForm ((complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
          (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
        (SmoothForm.mpullback u hu
          ((a • OnePoint.fubiniStudyForm).prod (torusSymplecticForm p))).val = a := by
  obtain ⟨x, hx, rfl⟩ := hq
  induction x using Quotient.inductionOn with | h x =>
  obtain ⟨u, z⟩ := x
  obtain ⟨hu, hhol, hdeg⟩ := mk_mem_degreeOneMarkedSphereModuli_iff.1 hx
  rw [MarkedUnparametrizedMap.eval_mk]
  refine ⟨u, hu, hhol, ⟨z, rfl⟩, ?_, ?_⟩
  · -- A sphere all of whose values coincide has sphere component of degree zero.
    by_contra! hc
    have h0 := degree_eq_zero_of_forall_eq
      (o := (complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (o' := (complexManifoldOrientation ℂ (OnePoint ℂ)).reindex
        (finCongr ((finrank_real_of_complex ℂ).symm.trans Complex.finrank_real_complex)))
      (f := Prod.fst ∘ u) (by simp) fun y y' ↦ by simp [Function.comp, hc y, hc y']
    rw [hdeg] at h0
    exact one_ne_zero h0
  · rw [integralTopForm_mpullback_smul_fubiniStudyForm_prod_torusSymplecticForm_eq_degree_mul,
      hdeg, Int.cast_one, one_mul]

variable {f : EuclideanSpace ℂ (Fin (m + 1)) → EuclideanSpace ℂ (Fin (m + 1))}
  {x₀ : EuclideanSpace ℂ (Fin (m + 1))} {r R : ℝ}

/-- **A squeezing embedding misses the class-`A` evaluation map.** Let `f` be smooth and injective
on a ball `B(x₀, r) ⊆ ℂᵐ⁺¹` of radius `r > 0`, with derivative preserving `Im ⟪·, ·⟫` there, and
mapping `B(x₀, r)` into the cylinder `{z | ‖z 0‖ < R}`. If `π R² ≤ a < π r²`, then for all periods
`p` of the torus `T` beyond some bound there is an almost complex structure `J` on `S²(a) × T`,
compatible with the product form `pr₁^*(a • ω_FS) + pr₂^*ω_T`, and a point `q` of `S²(a) × T`
through which no one-marked `J`-sphere of the class `A = [S² × pt]` passes: `q` is not in the
image of the evaluation map of `TauCeti.degreeOneMarkedSphereModuli J`. -/
theorem exists_compatible_notMem_image_eval_degreeOneMarkedSphereModuli
    (hf : ContDiffOn ℝ ∞ f (ball x₀ r)) (hinj : InjOn f (ball x₀ r))
    (hω : ∀ x ∈ ball x₀ r, ∀ v w, (⟪fderiv ℝ f x v, fderiv ℝ f x w⟫_ℂ).im = (⟪v, w⟫_ℂ).im)
    (hfR : ∀ x ∈ ball x₀ r, ‖f x 0‖ < R) (hr : 0 < r) (hRa : π * R ^ 2 ≤ a)
    (har : a < π * r ^ 2) :
    ∃ ρ : ℝ, ∀ (p : Fin m ⊕ Fin m → ℝ) [∀ i, Fact (0 < p i)], (∀ i, 2 * ρ ≤ p i) →
      ∃ J : SmoothAlmostComplexStructure
          (𝓘(ℝ, ℂ).prod (ModelWithCorners.pi fun _ : Fin m ⊕ Fin m ↦ 𝓘(ℝ)))
          (OnePoint ℂ × ∀ i, AddCircle (p i)),
        ((a • OnePoint.fubiniStudyForm).prod (torusSymplecticForm p)).Compatible J ∧
        ∃ q, q ∉ MarkedUnparametrizedMap.eval '' degreeOneMarkedSphereModuli J := by
  -- The centre lies in the cylinder, so `R` and hence `a` are positive.
  have ha : 0 < a := by
    have hR : 0 < R := (norm_nonneg _).trans_lt (hfR x₀ (mem_ball_self hr))
    exact hRa.trans_lt' (by positivity)
  -- Radii `r₁ < r₂ < r` with `a < π r₁²`.
  have hsqrt : √(a / π) < r := by
    rw [Real.sqrt_lt' hr, div_lt_iff₀ Real.pi_pos]
    linarith
  obtain ⟨r₂, hr₂, hr₂r⟩ := exists_between hsqrt
  obtain ⟨r₁, hr₁, hr₁₂⟩ := exists_between hr₂
  have hr₁0 : 0 < r₁ := (Real.sqrt_nonneg _).trans_lt hr₁
  have har₁ : a < π * r₁ ^ 2 := by
    have h := (Real.sqrt_lt' hr₁0).1 hr₁
    rwa [div_lt_iff₀' Real.pi_pos] at h
  -- The closed ball of radius `r₂` lies in the source of the chart for large periods.
  have hK : closedBall x₀ r₂ ⊆ ball x₀ r := closedBall_subset_ball hr₂r
  obtain ⟨ρ, hρ⟩ := exists_forall_subset_symplecticEmbeddingSphereTorusChart_source hf isOpen_ball
    hinj hω (isCompact_closedBall x₀ r₂) hK hRa fun x hx ↦ hfR x (hK hx)
  refine ⟨ρ, fun p _ hp ↦ ?_⟩
  set φ := symplecticEmbeddingSphereTorusChart a p hf isOpen_ball hinj hω 0 hp
  have hball : ball x₀ r₂ ⊆ φ.source := ball_subset_closedBall.trans (hρ p hp)
  -- A compatible structure for which nonconstant spheres through `φ x₀` have area `≥ π r₁²`.
  obtain ⟨J, hJ, harea⟩ := φ.exists_compatible_forall_pi_mul_sq_le_integralTopForm_mpullback
    (isSymplectic_smul_fubiniStudyForm_prod_torusSymplecticForm a p ha.ne').isNondegenerate hball
    (fun x hx v w ↦ eval₂_mfderiv_symplecticEmbeddingSphereTorusChart hf isOpen_ball hinj hω 0 hp
      ha (hball hx) v w) hr₁0.le hr₁₂
  refine ⟨J, hJ, φ x₀, fun hq ↦ ?_⟩
  -- A class-`A` sphere through `φ x₀` would have area `a < π r₁²`.
  obtain ⟨u, hu, hhol, hz, hnc, hua⟩ := exists_of_mem_image_eval_degreeOneMarkedSphereModuli hq
  have h := harea u hu hhol hz hnc
  rw [hua] at h
  linarith

end TauCeti
