/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Line.Embedding
public import TauCeti.Geometry.Manifold.Instances.OnePoint.LineBundle.ChernNumber
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.NormalBundle
import TauCeti.Geometry.Manifold.Projectivization.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Equiv

/-!
# The normal bundle of a line of `CP²`

Let `A : ℂ² → ℂ³` be an injective linear map and `[x] ↦ [A x]` its line, a pseudoholomorphic
embedding of the Riemann sphere into `CP²` (`TauCeti.ComplexProjectiveSpace.lineEmbedding`). This
file shows that its complex normal bundle `N`, the quotient of the tangent bundle of `CP²` along the
line by the tangent bundle of the line with the complex structure induced by that of `CP²`, has
first Chern number `1`
(`TauCeti.ComplexProjectiveSpace.`
`evalFundamentalClass_firstChernClass_normalComplexStructure_lineEmbedding`).
By the adjunction formula this is `c₁(TCP²)[line] - χ(S²) = 3 - 2`, and it is the degree with
which the normal operator of the line enters the Riemann–Roch formula and the count of lines
through two points.

## The argument

The normal bundle is identified with `𝒪(1)` (`OnePoint.twistCore 1`), whose first Chern number is
`1` (`OnePoint.evalFundamentalClass_firstChernClass_twistCore`). Choose a nonzero linear form `φ`
on `ℂ³` vanishing on the plane `range A`, and linear forms `α`, `β` with `α (A x) = x₀` and
`β (A x) = x₁`. At a point of the line the ratio `φ / γ` of `φ` and a form `γ` not vanishing there
is a holomorphic function on `CP²` near that point which vanishes on the line, so its derivative
kills the tangent plane of the line. Read in homogeneous coordinates, its derivative at `[u]` sends
the derivative of the projection `w ↦ [w]` along `w` to `φ w / γ u`
(`Projectivization.mfderiv_mfderivMk_of_eventually_eq`), so it is onto `ℂ`. By a dimension count its
kernel is exactly the tangent plane of the line, and it identifies the normal space with `ℂ`.
At finite points `t` of the sphere, read in the affine frame of `𝒪(1)`, take `γ = β`; at `∞`, in
the inverted frame, take `γ = α`. Along the line `φ / α = (β / α) (φ / β)` with `β / α = t⁻¹`,
which is the transition of `𝒪(1)`, so these identifications form a continuous bundle map. It is
complex linear since the ratios are holomorphic, so the first Chern classes of `N` and `𝒪(1)`
agree (`TauCeti.firstChernClass_eq_of_fiberwise`).

## Main results

* `TauCeti.ComplexProjectiveSpace.`
  `evalFundamentalClass_firstChernClass_normalComplexStructure_lineEmbedding`:
  the complex normal bundle of a line of `CP²` has first Chern number `1`.

## References

* P. Griffiths and J. Harris, *Principles of Algebraic Geometry*, Wiley, 1978, Chapter 1, §1
  (the normal bundle of a hypersurface).
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52, 2012, Section 3.1 (the normal bundle of an embedded curve) and
  Example 1.3.4 (the lines of projective space).
-/

public section

noncomputable section

open Function Set Filter Bundle Module
open TauCeti.SmoothAlmostComplexStructure
open scoped Manifold Topology ContDiff LinearAlgebra.Projectivization TauCeti.ComplexManifold

namespace TauCeti.ComplexProjectiveSpace

/-! ### Ratios of linear forms -/

/-- The ratio `[v] ↦ φ v / γ v` of two linear forms, as a function on `CP²`, read through the
identification of `CP²` with `ℙ ℂ (Fin 3 → ℂ)`; it is `0` where `γ` vanishes. -/
private def formRatio (φ γ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) (y : ComplexProjectiveSpace 2) : ℂ :=
  φ (homeomorphProjectivization 2 y).rep / γ (homeomorphProjectivization 2 y).rep

/-- The ratio of two linear forms at a point `[v]` of `ℙ ℂ (Fin 3 → ℂ)`, computed on the chosen
representative, is `φ v / γ v`: it does not depend on the representative. -/
private theorem rep_div_rep_mk (φ γ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) {v : Fin 3 → ℂ} (hv : v ≠ 0) :
    φ (Projectivization.mk ℂ v hv).rep / γ (Projectivization.mk ℂ v hv).rep = φ v / γ v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  rw [← ha, Units.smul_def, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ a.ne_zero]

/-- The ratio of two linear forms at the point of `CP²` corresponding to `[v]`. -/
private theorem formRatio_of_eq_mk (φ γ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) {y : ComplexProjectiveSpace 2}
    {v : Fin 3 → ℂ} (hv : v ≠ 0)
    (hy : homeomorphProjectivization 2 y = Projectivization.mk ℂ v hv) :
    formRatio φ γ y = φ v / γ v := by
  rw [formRatio, hy, rep_div_rep_mk]

/-- At a vector `u` with `φ u = 0` and `γ u ≠ 0`, the function `v ↦ φ v / γ v` is differentiable
with derivative `w ↦ φ w / γ u`. -/
private theorem differentiableAt_div_and_fderiv_div_apply {φ γ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ}
    {u : Fin 3 → ℂ} (hφu : φ u = 0) (hγu : γ u ≠ 0) (w : Fin 3 → ℂ) :
    DifferentiableAt ℂ (fun v ↦ φ v / γ v) u ∧ fderiv ℂ (fun v ↦ φ v / γ v) u w = φ w / γ u := by
  have hφ : DifferentiableAt ℂ (fun v ↦ φ v) u := by
    simpa using φ.toContinuousLinearMap.differentiableAt (x := u)
  have hγ : DifferentiableAt ℂ (fun v ↦ (γ v)⁻¹) u :=
    DifferentiableAt.inv (by simpa using γ.toContinuousLinearMap.differentiableAt (x := u)) hγu
  have e : (fun v ↦ φ v / γ v) = fun v ↦ φ v * (γ v)⁻¹ := funext fun v ↦ div_eq_mul_inv _ _
  rw [e]
  refine ⟨hφ.mul hγ, ?_⟩
  rw [fderiv_fun_mul hφ hγ]
  have : fderiv ℂ (fun v ↦ φ v) u = φ.toContinuousLinearMap := by
    simpa using φ.toContinuousLinearMap.fderiv (x := u)
  simp [hφu, this, div_eq_mul_inv, mul_comm]

/-- The ratio `[v] ↦ φ v / γ v` on `ℙ ℂ (Fin 3 → ℂ)` is holomorphic where `γ` does not vanish. -/
private theorem contMDiffOn_rep_div_rep (φ γ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) (r : ℕ∞ω) :
    ContMDiffOn 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ) r (fun x : ℙ ℂ (Fin 3 → ℂ) ↦ φ x.rep / γ x.rep)
      (Projectivization.linearProjectionDomain γ) := by
  have hγ : Continuous γ := LinearMap.continuous_of_finiteDimensional γ
  refine Projectivization.contMDiffOn_of_contDiffOn_mk
    (Projectivization.isOpen_linearProjectionDomain hγ)
    (φ.toContinuousLinearMap.contDiff.contDiffOn.div
      γ.toContinuousLinearMap.contDiff.contDiffOn fun v hv ↦ ?_) fun v hv _ ↦ rep_div_rep_mk φ γ hv
  obtain ⟨hv0, hmem⟩ := hv
  simpa using (Projectivization.mk_mem_linearProjectionDomain_iff γ hv0).1 hmem

/-- The ratio of two linear forms is holomorphic where the denominator does not vanish. -/
private theorem contMDiffOn_formRatio (φ γ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) (r : ℕ∞ω) :
    ContMDiffOn 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ) r (formRatio φ γ)
      (homeomorphProjectivization 2 ⁻¹' Projectivization.linearProjectionDomain γ) :=
  (contMDiffOn_rep_div_rep φ γ r).comp (contMDiff_homeomorphProjectivization r).contMDiffOn
    fun _ hy ↦ hy

/-- **The derivative of a ratio of linear forms along the line.** At a point `y = [u]` of `CP²`
where `φ u = 0` and `γ u ≠ 0`, the derivative of `[v] ↦ φ v / γ v` sends a tangent vector whose
image in `ℙ ℂ (Fin 3 → ℂ)` is the derivative of the projection at `u` along `w` to `φ w / γ u`. -/
private theorem mfderiv_formRatio_apply {φ γ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ} {y : ComplexProjectiveSpace 2}
    {u : Fin 3 → ℂ} (hu : u ≠ 0) (hy : homeomorphProjectivization 2 y = Projectivization.mk ℂ u hu)
    (hφu : φ u = 0) (hγu : γ u ≠ 0) (v : TangentSpace 𝓘(ℂ, Fin 2 → ℂ) y) (w : Fin 3 → ℂ)
    (hw : mfderiv 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) (homeomorphProjectivization 2) y v =
      Projectivization.mfderivMk u w) :
    mfderiv 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ) (formRatio φ γ) y v = φ w / γ u := by
  have hγ : Continuous γ := LinearMap.continuous_of_finiteDimensional γ
  have hdom : homeomorphProjectivization 2 y ∈ Projectivization.linearProjectionDomain γ := by
    rw [hy]
    exact (Projectivization.mk_mem_linearProjectionDomain_iff γ hu).2 hγu
  have hgd : MDifferentiableAt 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ)
      (fun x : ℙ ℂ (Fin 3 → ℂ) ↦ φ x.rep / γ x.rep) (homeomorphProjectivization 2 y) :=
    ((contMDiffOn_rep_div_rep φ γ 1).contMDiffAt
      ((Projectivization.isOpen_linearProjectionDomain hγ).mem_nhds hdom)).mdifferentiableAt
        one_ne_zero
  have hPd : MDifferentiableAt 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) (homeomorphProjectivization 2) y :=
    ((contMDiff_homeomorphProjectivization 1).mdifferentiableAt one_ne_zero)
  obtain ⟨hFd, hF⟩ := differentiableAt_div_and_fderiv_div_apply hφu hγu w
  have h := Projectivization.mfderiv_mfderivMk_of_eventually_eq hu (hy ▸ hgd) hFd
    (Eventually.of_forall fun v hv ↦ rep_div_rep_mk φ γ hv) w
  rw [← hy] at h
  -- `formRatio φ γ` is the ratio on `ℙ ℂ (Fin 3 → ℂ)` after the identification of the models.
  change mfderiv 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ) ((fun x : ℙ ℂ (Fin 3 → ℂ) ↦ φ x.rep / γ x.rep) ∘
    homeomorphProjectivization 2) y v = _
  rw [mfderiv_comp y hgd hPd, ContinuousLinearMap.comp_apply, hw, h, hF]

/-! ### The line -/

/-- Homogeneous coordinates of the points of the Riemann sphere, `t ↦ (t, 1)` and `∞ ↦ (1, 0)`, as
in `OnePoint.equivProjectivization`. -/
private def sphereVec (z : OnePoint ℂ) : Fin 2 → ℂ :=
  z.elim ![1, 0] fun t ↦ ![t, 1]

/-- The homogeneous coordinates of a point of the Riemann sphere do not vanish. -/
private theorem sphereVec_ne_zero (z : OnePoint ℂ) : sphereVec z ≠ 0 := by
  induction z using OnePoint.rec with
  | infty => exact fun h ↦ one_ne_zero (congrFun h 0)
  | coe t => exact fun h ↦ one_ne_zero (congrFun h 1)

variable {A : (Fin 2 → ℂ) →ₗ[ℂ] Fin 3 → ℂ}

/-- The smoothness order `∞` of the line embedding is not zero. -/
private theorem infty_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

/-- The line of `A`, as a smooth embedding of the real surface underlying the Riemann sphere. -/
private abbrev lineEmb (hA : Injective A) :
    SmoothEmbedding 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 2 → ℂ) ∞ (OnePoint ℂ) (ComplexProjectiveSpace 2) :=
  lineEmbedding A hA ∞ infty_ne_zero

/-- The point of the line of `A` at `z` is `[A u]`, for the homogeneous coordinates `u` of `z`. -/
private theorem homeomorphProjectivization_line_eq_mk (hA : Injective A) (z : OnePoint ℂ) :
    homeomorphProjectivization 2 (lineEmb hA z) =
      Projectivization.mk ℂ (A (sphereVec z)) ((map_ne_zero_iff A hA).2 (sphereVec_ne_zero z)) := by
  rw [coe_lineEmbedding, homeomorphProjectivization_line]
  induction z using OnePoint.rec with
  | infty => exact Projectivization.map_mk _ _ _ _
  | coe t => exact Projectivization.map_mk _ _ _ _

/-- The linear form giving the frame of `𝒪(1)` at a point of the Riemann sphere: `α` at `∞`, where
the frame is inverted, and `β` at the finite points. -/
private def frameForm (α β : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) (z : OnePoint ℂ) : (Fin 3 → ℂ) →ₗ[ℂ] ℂ :=
  z.elim α fun _ ↦ β

variable {φ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ}

/-- The ratio `φ / γ` is holomorphic near every point `[u]` with `γ u ≠ 0`. -/
private theorem mdifferentiableAt_formRatio {γ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ} {y : ComplexProjectiveSpace 2}
    {u : Fin 3 → ℂ} (hu : u ≠ 0) (hy : homeomorphProjectivization 2 y = Projectivization.mk ℂ u hu)
    (hγu : γ u ≠ 0) :
    MDifferentiableAt 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ) (formRatio φ γ) y := by
  have hγ : Continuous γ := LinearMap.continuous_of_finiteDimensional γ
  have hopen :
      IsOpen (homeomorphProjectivization 2 ⁻¹' Projectivization.linearProjectionDomain γ) :=
    (Projectivization.isOpen_linearProjectionDomain hγ).preimage
      (homeomorphProjectivization 2).continuous
  have hy' : y ∈ homeomorphProjectivization 2 ⁻¹' Projectivization.linearProjectionDomain γ := by
    rw [mem_preimage, hy]
    exact (Projectivization.mk_mem_linearProjectionDomain_iff γ hu).2 hγu
  exact ((contMDiffOn_formRatio φ γ 1).contMDiffAt (hopen.mem_nhds hy')).mdifferentiableAt
    one_ne_zero

/-- **The real derivative of a ratio of linear forms along the line.** At the point `[A u]` of the
line of `A`, `u` the homogeneous coordinates of `z`, if `φ` vanishes on the range of `A` and
`γ (A u) ≠ 0`, the real derivative of `φ / γ` sends a tangent vector whose image in
`ℙ ℂ (Fin 3 → ℂ)` is the derivative of the projection at `A u` along `w` to `φ w / γ (A u)`. -/
private theorem mfderiv_formRatio_line_apply (hA : Injective A) (hφA : ∀ x, φ (A x) = 0)
    {γ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ} {z : OnePoint ℂ} (hγ : γ (A (sphereVec z)) ≠ 0)
    (v : TangentSpace 𝓘(ℝ, Fin 2 → ℂ) (lineEmb hA z)) (w : Fin 3 → ℂ)
    (hw : mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) (homeomorphProjectivization 2) (lineEmb hA z) v =
      Projectivization.mfderivMk (A (sphereVec z)) w) :
    mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, ℂ) (formRatio φ γ) (lineEmb hA z) v =
      φ w / γ (A (sphereVec z)) := by
  have hy := homeomorphProjectivization_line_eq_mk hA z
  have hPd : MDifferentiableAt 𝓘(ℂ, Fin 2 → ℂ) 𝓘(ℂ, Fin 2 → ℂ) (homeomorphProjectivization 2)
      (lineEmb hA z) :=
    (contMDiff_homeomorphProjectivization 1).mdifferentiableAt one_ne_zero
  exact ((mdifferentiableAt_formRatio _ hy hγ).mfderiv_modelWithCornersSelf_restrictScalars_apply
    ℝ v).trans (mfderiv_formRatio_apply _ hy (hφA _) hγ v w
      ((hPd.mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ v).symm.trans hw))

/-- The ratio `φ / γ` vanishes along the line of `A` when `φ` vanishes on the range of `A`. -/
private theorem formRatio_line (hA : Injective A) (hφA : ∀ x, φ (A x) = 0)
    (γ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) (z : OnePoint ℂ) : formRatio φ γ (lineEmb hA z) = 0 := by
  rw [formRatio_of_eq_mk φ γ _ (homeomorphProjectivization_line_eq_mk hA z), hφA, zero_div]

/-- **The tangent planes of the line are killed by the derivative of `φ / γ`.** -/
private theorem mfderiv_formRatio_mfderiv_line (hA : Injective A) (hφA : ∀ x, φ (A x) = 0)
    {γ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ} {z : OnePoint ℂ} (hγ : γ (A (sphereVec z)) ≠ 0)
    (a : TangentSpace 𝓘(ℝ, ℂ) z) :
    mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, ℂ) (formRatio φ γ) (lineEmb hA z)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 2 → ℂ) (lineEmb hA) z a) = 0 := by
  have hy := homeomorphProjectivization_line_eq_mk hA z
  have hd : MDifferentiableAt 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, ℂ) (formRatio φ γ) (lineEmb hA z) := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      (mdifferentiableAt_formRatio (φ := φ) _ hy hγ).restrictScalars ℝ
  have hl : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin 2 → ℂ) (lineEmb hA) z :=
    ((lineEmb hA).contMDiff z).mdifferentiableAt (by simp)
  have h := mfderiv_comp z hd hl
  have hconst : formRatio φ γ ∘ (lineEmb hA) = fun _ ↦ 0 := funext (formRatio_line hA hφA γ)
  rw [hconst, mfderiv_const] at h
  exact (DFunLike.congr_fun h a).symm

/-! ### The normal map -/

variable {α β : (Fin 3 → ℂ) →ₗ[ℂ] ℂ}

/-- The frame form at `z` takes the value `1` at the point of the line over `z`. -/
private theorem frameForm_apply_sphereVec (hα : ∀ x, α (A x) = x 0) (hβ : ∀ x, β (A x) = x 1)
    (z : OnePoint ℂ) : frameForm α β z (A (sphereVec z)) = 1 := by
  induction z using OnePoint.rec with
  | infty => simp [frameForm, sphereVec, hα]
  | coe t => simp [frameForm, sphereVec, hβ]

variable (φ α β) in
/-- **The normal map of the line.** At the point `z` of the Riemann sphere, the real derivative of
`φ / γ` at the point of the line, for the frame form `γ` at `z`, as a map from the tangent space of
`CP²` to the fibre of `𝒪(1)` at `z`. -/
private def normalMap (hA : Injective A) (z : OnePoint ℂ) :
    TangentSpace 𝓘(ℝ, Fin 2 → ℂ) (lineEmb hA z) →L[ℝ] (OnePoint.twistCore (𝕜 := ℂ) 1).Fiber z :=
  mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, ℂ) (formRatio φ (frameForm α β z)) (lineEmb hA z)

/-- The normal map sends a tangent vector whose image in `ℙ ℂ (Fin 3 → ℂ)` is the derivative of the
projection along `w` to `φ w`. -/
private theorem normalMap_apply (hA : Injective A) (hφA : ∀ x, φ (A x) = 0)
    (hα : ∀ x, α (A x) = x 0) (hβ : ∀ x, β (A x) = x 1) {z : OnePoint ℂ}
    (v : TangentSpace 𝓘(ℝ, Fin 2 → ℂ) (lineEmb hA z)) (w : Fin 3 → ℂ)
    (hw : mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) (homeomorphProjectivization 2) (lineEmb hA z) v =
      Projectivization.mfderivMk (A (sphereVec z)) w) :
    normalMap φ α β hA z v = φ w := by
  have h1 := frameForm_apply_sphereVec hα hβ z
  exact (mfderiv_formRatio_line_apply hA hφA (h1 ▸ one_ne_zero) v w hw).trans (by rw [h1, div_one])

/-- Every tangent vector of `CP²` at a point of the line is, in `ℙ ℂ (Fin 3 → ℂ)`, the derivative of
the projection along some vector. -/
private theorem exists_mfderiv_homeomorphProjectivization_eq (hA : Injective A) (z : OnePoint ℂ)
    (v : TangentSpace 𝓘(ℝ, Fin 2 → ℂ) (lineEmb hA z)) :
    ∃ w, mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ) (homeomorphProjectivization 2) (lineEmb hA z) v =
      Projectivization.mfderivMk (A (sphereVec z)) w :=
  Projectivization.surjective_mfderivMk ((map_ne_zero_iff A hA).2 (sphereVec_ne_zero z)) _ |>.imp
    fun _ h ↦ h.symm

/-- The normal map is complex linear. -/
private theorem normalMap_smul (hA : Injective A) (hα : ∀ x, α (A x) = x 0)
    (hβ : ∀ x, β (A x) = x 1) (z : OnePoint ℂ) (c : ℂ) (v : Fin 2 → ℂ) :
    normalMap φ α β hA z (c • v) = c • (normalMap φ α β hA z v : ℂ) :=
  (mdifferentiableAt_formRatio _ (homeomorphProjectivization_line_eq_mk hA z)
    ((frameForm_apply_sphereVec hα hβ z).symm ▸ one_ne_zero)).mfderiv_modelWithCornersSelf_smul
      ℝ c v

/-- The normal map is onto when `φ` is not zero. -/
private theorem normalMap_surjective (hA : Injective A) (hφA : ∀ x, φ (A x) = 0) (hφ : φ ≠ 0)
    (hα : ∀ x, α (A x) = x 0) (hβ : ∀ x, β (A x) = x 1) (z : OnePoint ℂ) :
    Surjective (normalMap φ α β hA z) := by
  obtain ⟨w, hw⟩ : ∃ w, φ w ≠ 0 := by
    by_contra! h
    exact hφ (LinearMap.ext h)
  -- A tangent vector of `CP²` lying over the derivative of the projection along `w`.
  have hloc := isLocalDiffeomorph_homeomorphProjectivization 2 ∞ (lineEmb hA z)
  set v := (hloc.mfderivToContinuousLinearEquiv (by simp)).symm
    (Projectivization.mfderivMk (A (sphereVec z)) w)
  have hv : normalMap φ α β hA z v = φ w := normalMap_apply hA hφA hα hβ v w
    (IsLocalDiffeomorphAt.mfderiv_mfderivToContinuousLinearEquiv_symm_apply hloc _ _)
  intro c
  -- The fibres of `𝒪(1)` are `ℂ`, and the tangent spaces of `CP²` its model space, by definition;
  -- the preimage of `c` is a complex multiple of `v`.
  refine ⟨((show ℂ from c) / φ w) • (show Fin 2 → ℂ from v), ?_⟩
  rw [normalMap_smul hA hα hβ, hv]
  exact div_mul_cancel₀ (show ℂ from c) hw

/-- **The kernel of the normal map is the tangent plane of the line.** -/
private theorem normalMap_eq_zero_iff (hA : Injective A) (hφA : ∀ x, φ (A x) = 0) (hφ : φ ≠ 0)
    (hα : ∀ x, α (A x) = x 0) (hβ : ∀ x, β (A x) = x 1) (z : OnePoint ℂ)
    (v : TangentSpace 𝓘(ℝ, Fin 2 → ℂ) (lineEmb hA z)) :
    normalMap φ α β hA z v = 0 ↔
      v ∈ (lineEmb hA).isImmersion.tangentRange z (by simp) := by
  suffices h : (lineEmb hA).isImmersion.tangentRange z (by simp) =
      (normalMap φ α β hA z).toLinearMap.ker by
    rw [h, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  have hle : (lineEmb hA).isImmersion.tangentRange z (by simp) ≤
      (normalMap φ α β hA z).toLinearMap.ker := by
    rintro _ ⟨a, rfl⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact mfderiv_formRatio_mfderiv_line hA hφA
      ((frameForm_apply_sphereVec hα hβ z).symm ▸ one_ne_zero) a
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  -- Both have real dimension two: the tangent plane of a real surface, and the kernel of a map
  -- from the real four-dimensional tangent space of `CP²` onto `ℂ`.
  have h1 :=
    ((lineEmb hA).isImmersion.tangentSpaceEquivTangentRange z (by simp)).toLinearEquiv.finrank_eq
  have h2 := (normalMap φ α β hA z).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (normalMap_surjective hA hφA hφ hα hβ z), finrank_top] at h2
  have h3 : finrank ℝ (TangentSpace 𝓘(ℝ, Fin 2 → ℂ) (lineEmb hA z)) = 4 := by
    -- The tangent spaces of `CP²` are its model space by definition.
    change finrank ℝ (Fin 2 → ℂ) = 4
    rw [Module.finrank_pi_fintype]
    simp
  have h4 : finrank ℝ ((OnePoint.twistCore (𝕜 := ℂ) 1).Fiber z) = 2 := Complex.finrank_real_complex
  have h5 : finrank ℝ (TangentSpace 𝓘(ℝ, ℂ) z) = 2 := Complex.finrank_real_complex
  omega

/-! ### Continuity of the normal map -/

/-- Near a point of the line where `γ` does not vanish, the real derivative of `φ / γ`, applied
to tangent vectors of `CP²` along the line, is continuous on the pulled-back tangent bundle. -/
private theorem continuousAt_mfderiv_formRatio (hA : Injective A) {γ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ}
    (p₀ : TotalSpace (Fin 2 → ℂ)
      ((lineEmb hA : OnePoint ℂ → ComplexProjectiveSpace 2) *ᵖ (TangentSpace 𝓘(ℝ, Fin 2 → ℂ))))
    (hγ : γ (A (sphereVec p₀.proj)) ≠ 0) :
    ContinuousAt (fun p : TotalSpace (Fin 2 → ℂ)
        ((lineEmb hA : OnePoint ℂ → ComplexProjectiveSpace 2) *ᵖ (TangentSpace 𝓘(ℝ, Fin 2 → ℂ))) ↦
      (mfderiv 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, ℂ) (formRatio φ γ) (lineEmb hA p.proj) p.snd : ℂ)) p₀ := by
  have hγ' : Continuous γ := LinearMap.continuous_of_finiteDimensional γ
  have hopen :
      IsOpen (homeomorphProjectivization 2 ⁻¹' Projectivization.linearProjectionDomain γ) :=
    (Projectivization.isOpen_linearProjectionDomain hγ').preimage
      (homeomorphProjectivization 2).continuous
  have hmem : lineEmb hA p₀.proj ∈
      homeomorphProjectivization 2 ⁻¹' Projectivization.linearProjectionDomain γ := by
    rw [mem_preimage, homeomorphProjectivization_line_eq_mk hA]
    exact (Projectivization.mk_mem_linearProjectionDomain_iff γ _).2 hγ
  have hG : ContMDiffAt 𝓘(ℝ, Fin 2 → ℂ) 𝓘(ℝ, ℂ) 1 (formRatio φ γ) (lineEmb hA p₀.proj) := by
    simpa only [modelWithCornersSelf_restrictScalars] using
      (((contMDiffOn_formRatio φ γ 1).contMDiffAt (hopen.mem_nhds hmem)).restrictScalars ℝ)
  -- The derivative is the second component of the tangent map of `φ / γ`, after the projection of
  -- the pulled-back tangent bundle to the tangent bundle of `CP²`.
  have ht := (hG.continuousAt_tangentMap (x₀ := Pullback.lift _ p₀) le_rfl).comp
    (Pullback.continuous_lift (F := Fin 2 → ℂ) (E := TangentSpace 𝓘(ℝ, Fin 2 → ℂ))
      (lineEmb hA : OnePoint ℂ → ComplexProjectiveSpace 2)).continuousAt
  exact (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).continuous).continuousAt
    |>.comp ht

/-- **The normal map is continuous on the pulled-back tangent bundle.** In the frame of `𝒪(1)` at a
finite point, where the frame form is `β`, it is the derivative of `φ / β`. In the inverted frame at
`∞` it is the derivative of `φ / α`, at `∞` and at the finite points `t ≠ 0`. At such a point the
frame changes by `t⁻¹`, and `φ / α = (β / α) (φ / β)` with `β / α = t⁻¹` along the line. -/
private theorem continuous_normalMap (hA : Injective A) (hφA : ∀ x, φ (A x) = 0)
    (hα : ∀ x, α (A x) = x 0) (hβ : ∀ x, β (A x) = x 1) :
    Continuous fun p : TotalSpace (Fin 2 → ℂ)
        ((lineEmb hA : OnePoint ℂ → ComplexProjectiveSpace 2) *ᵖ (TangentSpace 𝓘(ℝ, Fin 2 → ℂ))) ↦
      TotalSpace.mk' ℂ (E := (OnePoint.twistCore (𝕜 := ℂ) 1).Fiber) p.proj
        (normalMap φ α β hA p.proj p.snd) := by
  have hproj := Pullback.continuous_proj (F := Fin 2 → ℂ) (E := TangentSpace 𝓘(ℝ, Fin 2 → ℂ))
    (lineEmb hA : OnePoint ℂ → ComplexProjectiveSpace 2)
  refine continuous_iff_continuousAt.2 fun p₀ ↦ (FiberBundle.continuousAt_totalSpace ℂ _).2
    ⟨hproj.continuousAt, ?_⟩
  -- The coordinate of the normal map in the frame of `𝒪(1)` at `p₀.proj`.
  -- It is the transition from the frame at `p.proj` to the frame at `p₀.proj`, applied to the
  -- value of the normal map.
  suffices ContinuousAt (fun p : TotalSpace (Fin 2 → ℂ)
      ((lineEmb hA : OnePoint ℂ → ComplexProjectiveSpace 2) *ᵖ (TangentSpace 𝓘(ℝ, Fin 2 → ℂ))) ↦
      OnePoint.twistTransition (1 : ℤ) p.proj p₀.proj p.proj *
        id (α := ℂ) (normalMap φ α β hA p.proj p.snd)) p₀ from
    this.congr_of_eventuallyEq (Eventually.of_forall fun p ↦
      OnePoint.trivializationAt_twistCore_apply 1 p₀.proj p.proj _)
  induction h : p₀.proj using OnePoint.rec with
  | coe t₀ =>
    -- Near a finite point the frame is the affine one, where the frame form is `β`.
    have hβ₀ : β (A (sphereVec p₀.proj)) ≠ 0 := by simp [h, sphereVec, hβ]
    refine (continuousAt_mfderiv_formRatio (φ := φ) hA p₀ hβ₀).congr_of_eventuallyEq ?_
    filter_upwards [hproj.continuousAt.preimage_mem_nhds
      ((isOpen_compl_singleton (x := (OnePoint.infty : OnePoint ℂ))).mem_nhds (by simp [h]))]
      with p hp
    induction hq : p.proj using OnePoint.rec with
    | infty => exact absurd hq hp
    | coe t => rw [OnePoint.twistTransition_coe_coe, one_mul]; rfl
  | infty =>
    -- Near `∞` the frame is the inverted one, where the coordinate is the derivative of `φ / α`.
    have hα₀ : α (A (sphereVec p₀.proj)) ≠ 0 := by simp [h, sphereVec, hα]
    refine (continuousAt_mfderiv_formRatio (φ := φ) hA p₀ hα₀).congr_of_eventuallyEq ?_
    filter_upwards [hproj.continuousAt.preimage_mem_nhds
      ((isOpen_compl_singleton (x := ((0 : ℂ) : OnePoint ℂ))).mem_nhds (by simp [h]))] with p hp
    induction hq : p.proj using OnePoint.rec with
    | infty => rw [OnePoint.twistTransition_self, one_mul]; rfl
    | coe t =>
      have ht : t ≠ 0 := by simpa [hq] using hp
      obtain ⟨w, hw⟩ := exists_mfderiv_homeomorphProjectivization_eq hA p.proj p.snd
      have h1 := normalMap_apply hA hφA hα hβ p.snd w hw
      have h2 := mfderiv_formRatio_line_apply hA hφA (γ := α) (z := p.proj)
        (by simp [hq, sphereVec, hα, ht]) p.snd w hw
      rw [hq] at h1 h2
      simp only [OnePoint.twistTransition_coe_infty, OnePoint.affineChart_coe, h1, h2]
      simp [sphereVec, hα, div_eq_inv_mul]

/-! ### The normal bundle of the line is `𝒪(1)` -/

/-- The normal spaces of the line have real dimension two, that of the fibres of `𝒪(1)`. -/
private theorem finrank_normalSpace_lineEmb (hA : Injective A) (z : OnePoint ℂ) :
    finrank ℝ ((lineEmb hA).isImmersion.NormalSpace z (by simp)) =
      finrank ℝ ((OnePoint.twistCore (𝕜 := ℂ) 1).Fiber z) := by
  rw [(lineEmb hA).isImmersion.finrank_normalSpace z (by simp)]
  -- The tangent spaces are the model spaces, and the fibres of `𝒪(1)` are `ℂ`, by definition.
  change finrank ℝ (Fin 2 → ℂ) - finrank ℝ ℂ = finrank ℝ ℂ
  rw [Module.finrank_pi_fintype]
  simp

/-- The fibres of `𝒪(1)` are copies of `ℂ`, of real dimension two. -/
private instance (z : OnePoint ℂ) :
    FiniteDimensional ℝ ((OnePoint.twistCore (𝕜 := ℂ) 1).Fiber z) :=
  inferInstanceAs (FiniteDimensional ℝ ℂ)

private instance (z : OnePoint ℂ) : T2Space ((OnePoint.twistCore (𝕜 := ℂ) 1).Fiber z) :=
  inferInstanceAs (T2Space ℂ)

/-- The identification of the normal spaces of the line with the fibres of `𝒪(1)` by the normal
map. -/
private def normalEquiv (hA : Injective A) (hφA : ∀ x, φ (A x) = 0) (hφ : φ ≠ 0)
    (hα : ∀ x, α (A x) = x 0) (hβ : ∀ x, β (A x) = x 1) (z : OnePoint ℂ) :
    (lineEmb hA).isImmersion.NormalSpace z (by simp) ≃L[ℝ]
      (OnePoint.twistCore (𝕜 := ℂ) 1).Fiber z :=
  (lineEmb hA).isImmersion.normalSpaceEquivOfKer z (by simp) (normalMap φ α β hA z)
    (normalMap_eq_zero_iff hA hφA hφ hα hβ z) (finrank_normalSpace_lineEmb hA z)

/-- The identification of the normal spaces with `𝒪(1)` sends the complex structure of the normal
bundle to multiplication by `i`. -/
private theorem normalEquiv_normalComplexStructureAt (hA : Injective A) (hφA : ∀ x, φ (A x) = 0)
    (hφ : φ ≠ 0) (hα : ∀ x, α (A x) = x 0) (hβ : ∀ x, β (A x) = x 1) (z : OnePoint ℂ)
    (u : (lineEmb hA).isImmersion.NormalSpace z (by simp)) :
    normalEquiv hA hφA hφ hα hβ z ((lineEmb hA).normalComplexStructureAt (by simp)
        (ofComplexManifold (Fin 2 → ℂ) (ComplexProjectiveSpace 2)) z
        (mapsTo_tangentRange_lineEmbedding hA ∞ (by simp) z) u) =
      Complex.I • id (α := ℂ) (normalEquiv hA hφA hφ hα hβ z u) := by
  obtain ⟨v, rfl⟩ := (lineEmb hA).isImmersion.normalClass_surjective z (by simp) u
  rw [SmoothEmbedding.normalComplexStructureAt_normalClass]
  simp only [normalEquiv, Manifold.IsImmersion.normalSpaceEquivOfKer_normalClass]
  exact (congrArg (normalMap φ α β hA z) (ofComplexManifold_apply (E := Fin 2 → ℂ)
    (M := ComplexProjectiveSpace 2) (lineEmb hA z) v)).trans (normalMap_smul hA hα hβ z Complex.I v)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)]

/-- **The normal bundle of the line is `𝒪(1)`**, fibrewise: the complex linear identification of
the fibres of the complex normal bundle of the line with those of `𝒪(1)` by the normal map. -/
private def normalComplexEquiv (hA : Injective A) (hφA : ∀ x, φ (A x) = 0) (hφ : φ ≠ 0)
    (hα : ∀ x, α (A x) = x 0) (hβ : ∀ x, β (A x) = x 1)
    (hdim : finrank ℝ P = finrank ℝ (Fin 2 → ℂ) - finrank ℝ ℂ) (z : OnePoint ℂ) :
    letI := (lineEmb hA).normalSpaceFiberBundle infty_ne_zero hdim
    letI := (lineEmb hA).normalSpaceVectorBundle infty_ne_zero hdim
    ((lineEmb hA).normalComplexStructure infty_ne_zero
        (ofComplexManifold (Fin 2 → ℂ) (ComplexProjectiveSpace 2)) hdim
        (mapsTo_tangentRange_lineEmbedding hA ∞ infty_ne_zero)).Fiber z ≃L[ℂ]
      (OnePoint.twistCore (𝕜 := ℂ) 1).Fiber z :=
  letI := (lineEmb hA).normalSpaceFiberBundle infty_ne_zero hdim
  letI := (lineEmb hA).normalSpaceVectorBundle infty_ne_zero hdim
  let JN := (lineEmb hA).normalComplexStructure infty_ne_zero
    (ofComplexManifold (Fin 2 → ℂ) (ComplexProjectiveSpace 2)) hdim
    (mapsTo_tangentRange_lineEmbedding hA ∞ infty_ne_zero)
  let e := normalEquiv hA hφA hφ hα hβ z
  { toFun v := e (JN.fiberEquiv z v)
    invFun w := (JN.fiberEquiv z).symm (e.symm w)
    map_add' v w := by simp
    map_smul' c v := by
      rw [Bundle.ContinuousComplexStructure.fiberEquiv_smul, map_add, map_smul, map_smul,
        SmoothEmbedding.normalComplexStructure_apply,
        normalEquiv_normalComplexStructureAt hA hφA hφ hα hβ z, RingHom.id_apply]
      -- On the fibre `ℂ` of `𝒪(1)`, real scalar multiplication is multiplication by the real
      -- number, by definition.
      change (c.re : ℂ) * id (α := ℂ) (e (JN.fiberEquiv z v)) +
        (c.im : ℂ) * (Complex.I * id (α := ℂ) (e (JN.fiberEquiv z v))) =
          c * id (α := ℂ) (e (JN.fiberEquiv z v))
      rw [← mul_assoc, ← add_mul, Complex.re_add_im]
    left_inv v := by simp
    right_inv w := by simp
    continuous_toFun := e.continuous.comp (JN.fiberEquiv z).continuous
    continuous_invFun := (JN.fiberEquiv z).symm.continuous.comp e.symm.continuous }

omit [FiniteDimensional ℝ P] [Fact (finrank ℝ P = 2 * finrank ℂ ℂ)] in
/-- The linear forms used to read the normal bundle of the line: a nonzero form `φ` vanishing on the
plane `range A`, and forms `α`, `β` reading the two coordinates of `ℂ²` on it. -/
private theorem exists_linearForms (hA : Injective A) :
    ∃ φ α β : (Fin 3 → ℂ) →ₗ[ℂ] ℂ, (∀ x, φ (A x) = 0) ∧ φ ≠ 0 ∧ (∀ x, α (A x) = x 0) ∧
      ∀ x, β (A x) = x 1 := by
  obtain ⟨B, hB⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hA)
  have hBA (x : Fin 2 → ℂ) : B (A x) = x := by rw [← LinearMap.comp_apply, hB, LinearMap.id_apply]
  -- The plane `range A` is a proper subspace of `ℂ³`.
  have hlt : LinearMap.range A < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h ↦ ?_
    have h2 := LinearMap.finrank_range_of_inj hA
    rw [h, finrank_top] at h2
    simp at h2
  obtain ⟨φ, hφ, hle⟩ := (LinearMap.range A).exists_le_ker_of_lt_top hlt
  exact ⟨φ, LinearMap.proj 0 ∘ₗ B, LinearMap.proj 1 ∘ₗ B, fun x ↦ hle ⟨x, rfl⟩, hφ,
    fun x ↦ by simp [hBA], fun x ↦ by simp [hBA]⟩

/-- **The normal bundle of a line of `CP²` has first Chern number `1`.** Let `A : ℂ² → ℂ³` be an
injective linear map, and `[x] ↦ [A x]` the line of `A`, an embedding of the Riemann sphere into
`CP²` whose tangent planes are complex lines. Its complex normal bundle `N` has
`c₁(N)[S²] = 1`: it is isomorphic to `𝒪(1)`. -/
theorem evalFundamentalClass_firstChernClass_normalComplexStructure_lineEmbedding
    (hA : Injective A) (hdim : finrank ℝ P = finrank ℝ (Fin 2 → ℂ) - finrank ℝ ℂ) :
    letI := (lineEmbedding A hA ∞ (by simp)).normalSpaceFiberBundle (by simp) hdim
    letI := (lineEmbedding A hA ∞ (by simp)).normalSpaceVectorBundle (by simp) hdim
    ((complexHomologicalOrientation (OnePoint ℂ)).evalFundamentalClass Complex.finrank_real_complex
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id _)
      (firstChernClass ℂ ((lineEmbedding A hA ∞ (by simp)).normalComplexStructure (by simp)
        (ofComplexManifold (Fin 2 → ℂ) (ComplexProjectiveSpace 2)) hdim
        (mapsTo_tangentRange_lineEmbedding hA ∞ (by simp))).Fiber)).down = 1 := by
  obtain ⟨φ, α, β, hφA, hφ, hα, hβ⟩ := exists_linearForms hA
  let := (lineEmb hA).normalSpaceFiberBundle infty_ne_zero hdim
  let := (lineEmb hA).normalSpaceVectorBundle infty_ne_zero hdim
  have : IsManifold 𝓘(ℝ, ℂ) (0 + 1) (OnePoint ℂ) := by rw [zero_add]; infer_instance
  have : IsManifold 𝓘(ℝ, Fin 2 → ℂ) (0 + 1) (ComplexProjectiveSpace 2) := by
    rw [zero_add]; infer_instance
  -- The identification of the normal bundle with `𝒪(1)` is continuous on total spaces.
  have hc := (lineEmb hA).contMDiff_normalSpaceEquivOfKer (m := 0) infty_ne_zero (by simp) hdim
    (normalMap φ α β hA) (normalMap_eq_zero_iff hA hφA hφ hα hβ) (finrank_normalSpace_lineEmb hA)
    (contMDiff_zero_iff.2 (continuous_normalMap hA hφA hα hβ))
  let JN := (lineEmb hA).normalComplexStructure infty_ne_zero
    (ofComplexManifold (Fin 2 → ℂ) (ComplexProjectiveSpace 2)) hdim
    (mapsTo_tangentRange_lineEmbedding hA ∞ infty_ne_zero)
  rw [TauCeti.firstChernClass_eq_of_fiberwise (φ := normalComplexEquiv hA hφA hφ hα hβ hdim)
    ((hc.continuous.comp (JN.totalSpaceHomeomorph ℂ).continuous).congr fun v ↦ ?_)]
  · exact_mod_cast OnePoint.evalFundamentalClass_firstChernClass_twistCore 1
  · rw [Function.comp_apply, Bundle.ContinuousComplexStructure.totalSpaceHomeomorph_apply]
    rfl

end TauCeti.ComplexProjectiveSpace
