/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.FormCore
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm

/-!
# The closed form of a symmetric operator bounded below

Let `S` be a symmetric partial operator on a Hilbert space `E` with lower bound `γ`
(`LinearPMap.IsSymmetricBoundedBelow S γ`). Its form `⟪S x, y⟫_𝕜` is closable: the form completion
`LinearPMap.FriedrichsSpace S γ hS` injects into `E` (`LinearPMap.friedrichsInclusion_injective`),
and the completed form `LinearPMap.friedrichsForm` is transported to its range. This file packages
the result as a closed semibounded form on `E`, `LinearPMap.friedrichsClosedForm hS`, the closure of
the form of `S`.

The closure extends the form of `S`, keeps the lower bound `γ`, is closed, and has dense domain when
`S` is densely defined. Every form core of `S` is dense in its form domain for the form norm of
every admissible shift (`LinearPMap.IsFormCore.dense_toFormSpace`). The form domain consists of the
limits in `E` of sequences `xₙ` of the domain of `S` that are Cauchy for the form,
`re ⟪S (xₙ - xₘ), xₙ - xₘ⟫_𝕜 - γ * ‖xₙ - xₘ‖ ^ 2 → 0`, and along such sequences the closed form is
the limit of `⟪S xₙ, yₙ⟫_𝕜` (Kato, Chapter VI, §1.4, Theorem 1.17).

The approximation can be kept inside a subspace `U` whose orthogonal complement lies in the kernel
of the Friedrichs extension `T`, such as `U = (ker T)ᗮ`: projecting onto `U` changes neither `T x`
nor `⟪T x, x⟫_𝕜`. So the vectors of `U` in the domain of `T` approximate those in the form domain
together with the form (`LinearPMap.exists_seq_mem_tendsto_inner_friedrichsExtension`), and a lower
bound of the form on `U` passes from the domain of `T` to the form domain. This is how a spectral
gap above the kernel, stated on the operator domain, extends to every vector of finite energy.

## Main declarations

* `LinearPMap.friedrichsClosedForm`: the closure of the form of `S`, a closed semibounded form.
* `LinearPMap.friedrichsClosedFormDomainEquiv`: the form completion `LinearPMap.FriedrichsSpace`
  identified with the domain of the closed form, under which the closed form is
  `LinearPMap.friedrichsForm`.
* `LinearPMap.friedrichsClosedForm_form_coe`: it extends `⟪S x, y⟫_𝕜`.
* `LinearPMap.isLowerBound_friedrichsClosedForm`, `LinearPMap.isClosed_friedrichsClosedForm` and
  `LinearPMap.dense_domain_friedrichsClosedForm`.
* `LinearPMap.operator_friedrichsClosedForm`: the closed form represents the Friedrichs extension.
* `LinearPMap.domain_friedrichsExtension_le_domain_friedrichsClosedForm`,
  `LinearPMap.friedrichsClosedForm_form_eq_inner`: on the domain of the Friedrichs extension `T`,
  the closed form is `q(x, v) = ⟪T x, v⟫_𝕜`.
* `LinearPMap.IsFormCore.dense_toFormSpace`: a form core is dense in every form space.
* `LinearPMap.mem_domain_friedrichsClosedForm_iff`: the form domain consists of the limits of
  sequences that are Cauchy for the form.
* `LinearPMap.tendsto_inner_friedrichsClosedForm_form`: the closed form is the limit of the form of
  `S` along such sequences.
* `LinearPMap.exists_seq_mem_tendsto_inner_friedrichsExtension`,
  `LinearPMap.mul_norm_sq_le_re_friedrichsClosedForm_form_of_mem`: inside a subspace `U` with
  `Uᗮ ≤ ker T`, such as `(ker T)ᗮ`, the vectors of `U` in the domain of the Friedrichs extension
  `T` approximate those in the form domain together with the form, so lower bounds of the form
  on `U` pass from the operator domain to the form domain.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Chapter VI, §1.3 and §1.4.
-/

public section

noncomputable section

open Filter TauCeti
open scoped InnerProductSpace Topology

namespace LinearPMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {S : E →ₗ.[𝕜] E} {γ : ℝ} (hS : S.IsSymmetricBoundedBelow γ)

/-- The **closure of the form** `⟪S x, y⟫_𝕜` of a symmetric operator `S` with lower bound `γ`: the
completed form `LinearPMap.friedrichsForm` transported to the range of the inclusion of the form
completion into `E`. It is a closed semibounded form (`LinearPMap.isClosed_friedrichsClosedForm`)
extending `⟪S x, y⟫_𝕜` (`LinearPMap.friedrichsClosedForm_form_coe`). -/
def friedrichsClosedForm : SemiboundedForm 𝕜 E :=
  SemiboundedForm.ofModel (friedrichsInclusion hS) (friedrichsInclusion_injective hS)
    (friedrichsForm hS) (friedrichsForm_eq_star hS) ⟨γ, mul_norm_sq_le_re_friedrichsForm hS⟩

/-- The form completion `LinearPMap.FriedrichsSpace S γ hS` identified with the domain of the
closed form, `u ↦ LinearPMap.friedrichsInclusion hS u`. -/
def friedrichsClosedFormDomainEquiv :
    FriedrichsSpace S γ hS ≃ₗ[𝕜] (friedrichsClosedForm hS).domain :=
  SemiboundedForm.toOfModel _ _ _ _ _

/-- `LinearPMap.friedrichsClosedFormDomainEquiv` sends `u` to
`LinearPMap.friedrichsInclusion hS u`. -/
@[simp]
theorem coe_friedrichsClosedFormDomainEquiv (u : FriedrichsSpace S γ hS) :
    (friedrichsClosedFormDomainEquiv hS u : E) = friedrichsInclusion hS u :=
  SemiboundedForm.coe_toOfModel _ _ _ _ _ u

/-- Under `LinearPMap.friedrichsClosedFormDomainEquiv`, the closed form is the completed form
`LinearPMap.friedrichsForm`. -/
@[simp]
theorem friedrichsClosedForm_form_friedrichsClosedFormDomainEquiv (u v : FriedrichsSpace S γ hS) :
    (friedrichsClosedForm hS).form (friedrichsClosedFormDomainEquiv hS u)
        (friedrichsClosedFormDomainEquiv hS v) =
      friedrichsForm hS u v :=
  SemiboundedForm.ofModel_form_toOfModel _ _ _ _ _ u v

/-- The domain of the closed form is the range of the inclusion of the form completion. -/
theorem domain_friedrichsClosedForm :
    (friedrichsClosedForm hS).domain =
      LinearMap.range (friedrichsInclusion hS : FriedrichsSpace S γ hS →ₗ[𝕜] E) :=
  SemiboundedForm.ofModel_domain _ _ _ _ _

/-- The domain of `S` lies in the domain of the closed form. -/
theorem coe_mem_domain_friedrichsClosedForm (x : S.domain) :
    (x : E) ∈ (friedrichsClosedForm hS).domain := by
  rw [domain_friedrichsClosedForm]
  exact ⟨toFriedrichsSpace hS x, friedrichsInclusion_toFriedrichsSpace hS x⟩

/-- `LinearPMap.friedrichsClosedFormDomainEquiv` sends the image of a vector `x` of the domain of
`S` in the form completion to `x`. -/
@[simp]
theorem friedrichsClosedFormDomainEquiv_toFriedrichsSpace (x : S.domain) :
    friedrichsClosedFormDomainEquiv hS (toFriedrichsSpace hS x) =
      ⟨x, coe_mem_domain_friedrichsClosedForm hS x⟩ :=
  Subtype.ext
    ((coe_friedrichsClosedFormDomainEquiv hS _).trans (friedrichsInclusion_toFriedrichsSpace hS x))

/-- The closed form extends the form of `S`. -/
@[simp]
theorem friedrichsClosedForm_form_coe (x y : S.domain) :
    (friedrichsClosedForm hS).form ⟨x, coe_mem_domain_friedrichsClosedForm hS x⟩
      ⟨y, coe_mem_domain_friedrichsClosedForm hS y⟩ = ⟪S x, (y : E)⟫_𝕜 := by
  rw [← friedrichsClosedFormDomainEquiv_toFriedrichsSpace,
    ← friedrichsClosedFormDomainEquiv_toFriedrichsSpace,
    friedrichsClosedForm_form_friedrichsClosedFormDomainEquiv,
    friedrichsForm_toFriedrichsSpace_left, friedrichsInclusion_toFriedrichsSpace]

/-- The closed form keeps the lower bound `γ` of `S`. -/
theorem isLowerBound_friedrichsClosedForm : (friedrichsClosedForm hS).IsLowerBound γ :=
  SemiboundedForm.isLowerBound_ofModel _ _ _ _ _ (mul_norm_sq_le_re_friedrichsForm hS)

/-- Every shift `α > -γ` is admissible for the closed form. -/
theorem isAdmissibleShift_friedrichsClosedForm {α : ℝ} (hα : -γ < α) :
    (friedrichsClosedForm hS).IsAdmissibleShift α :=
  (friedrichsClosedForm hS).isAdmissibleShift_iff.2 ⟨γ, isLowerBound_friedrichsClosedForm hS, hα⟩

/-- **The closure of the form of `S` is closed.** -/
theorem isClosed_friedrichsClosedForm : (friedrichsClosedForm hS).IsClosed :=
  SemiboundedForm.isClosed_ofModel _ _ _ _ _ one_pos (one_mul_norm_sq_le_re_friedrichsForm_add hS)

/-- The domain of the closed form with the form norm of an admissible shift is a Hilbert space. -/
instance {α : ℝ} (hα : (friedrichsClosedForm hS).IsAdmissibleShift α) :
    CompleteSpace ((friedrichsClosedForm hS).FormSpace α hα) :=
  ((friedrichsClosedForm hS).isClosed_iff_completeSpace hα).1 (isClosed_friedrichsClosedForm hS)

/-- The domain of the closed form is dense when `S` is densely defined. -/
theorem dense_domain_friedrichsClosedForm (hdense : Dense (S.domain : Set E)) :
    Dense ((friedrichsClosedForm hS).domain : Set E) :=
  SemiboundedForm.dense_ofModel_domain _ _ _ _ _ (denseRange_friedrichsInclusion hS hdense)

/-- The closed form of a symmetric operator `S` with a lower bound represents its Friedrichs
extension. -/
theorem operator_friedrichsClosedForm (hdense : Dense (S.domain : Set E)) :
    (friedrichsClosedForm hS).operator (dense_domain_friedrichsClosedForm hS hdense) =
      friedrichsExtension hS hdense :=
  (SemiboundedForm.operator_ofModel _ _ _ _ _ (denseRange_friedrichsInclusion hS hdense)).trans
    (friedrichsExtension_eq_closedFormOperator hS hdense).symm

/-- The domain of the Friedrichs extension lies in the domain of the closed form. -/
theorem domain_friedrichsExtension_le_domain_friedrichsClosedForm
    (hdense : Dense (S.domain : Set E)) :
    (friedrichsExtension hS hdense).domain ≤ (friedrichsClosedForm hS).domain := by
  rw [← operator_friedrichsClosedForm hS hdense]
  exact SemiboundedForm.domain_operator_le _ _

/-- On the domain of the Friedrichs extension `T`, the closed form is the pairing with `T`:
`q(x, v) = ⟪T x, v⟫_𝕜`. -/
@[simp]
theorem friedrichsClosedForm_form_eq_inner (hdense : Dense (S.domain : Set E))
    (x : (friedrichsExtension hS hdense).domain) (v : (friedrichsClosedForm hS).domain) :
    (friedrichsClosedForm hS).form
        ⟨x, domain_friedrichsExtension_le_domain_friedrichsClosedForm hS hdense x.property⟩ v =
      ⟪friedrichsExtension hS hdense x, (v : E)⟫_𝕜 := by
  obtain ⟨u, hu, -⟩ := (mem_domain_friedrichsExtension_iff hS hdense).1 x.property
  obtain ⟨w, rfl⟩ := (friedrichsClosedFormDomainEquiv hS).surjective v
  have hxu : (⟨x, domain_friedrichsExtension_le_domain_friedrichsClosedForm hS hdense x.property⟩ :
      (friedrichsClosedForm hS).domain) = friedrichsClosedFormDomainEquiv hS u :=
    Subtype.ext ((coe_friedrichsClosedFormDomainEquiv hS u).trans hu).symm
  rw [hxu, friedrichsClosedForm_form_friedrichsClosedFormDomainEquiv,
    coe_friedrichsClosedFormDomainEquiv, inner_friedrichsExtension hS hdense hu]

/-! ### Form cores -/

/-- The form completion is isometric to the form space of the shift `1 - γ`. -/
private theorem norm_toFormSpace_friedrichsClosedFormDomainEquiv (u : FriedrichsSpace S γ hS) :
    ‖(friedrichsClosedForm hS).toFormSpace
        (isAdmissibleShift_friedrichsClosedForm hS (by linarith : -γ < 1 - γ))
        (friedrichsClosedFormDomainEquiv hS u)‖ = ‖u‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), SemiboundedForm.norm_toFormSpace_sq,
    friedrichsClosedForm_form_friedrichsClosedFormDomainEquiv, coe_friedrichsClosedFormDomainEquiv,
    re_friedrichsForm_self]
  ring

variable {hS} in
/-- **A form core is dense in the form domain.** The vectors of a form core `D` of `S` are dense in
the domain of the closed form for the form norm of every admissible shift. -/
theorem IsFormCore.dense_toFormSpace {D : Submodule 𝕜 E} (hD : IsFormCore hS D) {α : ℝ}
    (hα : (friedrichsClosedForm hS).IsAdmissibleShift α) :
    Dense ((fun x : S.domain ↦ (friedrichsClosedForm hS).toFormSpace hα
      ⟨x, coe_mem_domain_friedrichsClosedForm hS x⟩) '' {x : S.domain | (x : E) ∈ D}) := by
  have h₁ := isAdmissibleShift_friedrichsClosedForm hS (by linarith : -γ < 1 - γ)
  let q := friedrichsClosedForm hS
  let Φ : FriedrichsSpace S γ hS →ₗ[𝕜] q.FormSpace α hα :=
    (q.formSpaceEquiv h₁ hα).toLinearEquiv.toLinearMap ∘ₗ
      (q.toFormSpace h₁).toLinearMap ∘ₗ (friedrichsClosedFormDomainEquiv hS).toLinearMap
  have hΦ : Continuous Φ :=
    (q.formSpaceEquiv h₁ hα).continuous.comp <|
      AddMonoidHomClass.continuous_of_bound
        ((q.toFormSpace h₁).toLinearMap ∘ₗ (friedrichsClosedFormDomainEquiv hS).toLinearMap) 1
        fun u ↦ by simp [q, norm_toFormSpace_friedrichsClosedFormDomainEquiv]
  have hsurj : Function.Surjective Φ :=
    (q.formSpaceEquiv h₁ hα).surjective.comp
      ((q.toFormSpace h₁).surjective.comp (friedrichsClosedFormDomainEquiv hS).surjective)
  convert hsurj.denseRange.dense_image hΦ hD.dense using 1
  rw [Set.image_image]
  refine Set.image_congr fun x _ ↦ ?_
  simp only [Φ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    friedrichsClosedFormDomainEquiv_toFriedrichsSpace]
  exact (q.formSpaceEquiv_toFormSpace h₁ hα _).symm

/-! ### Sequences that are Cauchy for the form -/

omit [CompleteSpace E] in
/-- The squared form distance of two vectors of the domain of `S` splits into its form part and its
part in `E`. -/
private theorem dist_toFriedrichsSpace_sq (x y : S.domain) :
    dist (toFriedrichsSpace hS x) (toFriedrichsSpace hS y) ^ 2 =
      (RCLike.re ⟪S (x - y), ((x - y : S.domain) : E)⟫_𝕜 - γ * ‖((x - y : S.domain) : E)‖ ^ 2) +
        dist (x : E) y ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, ← _root_.map_sub, norm_toFriedrichsSpace_sq, Submodule.coe_sub]
  ring

/-- A sequence of the domain of `S` converging to `x` in `E` and Cauchy for the form converges in
the form completion to a vector over `x`. -/
private theorem exists_tendsto_toFriedrichsSpace {s : ℕ → S.domain} {x : E}
    (hsx : Tendsto (fun n ↦ (s n : E)) atTop (𝓝 x))
    (hs : Tendsto (fun p : ℕ × ℕ ↦
      RCLike.re ⟪S (s p.1 - s p.2), ((s p.1 - s p.2 : S.domain) : E)⟫_𝕜 -
        γ * ‖((s p.1 - s p.2 : S.domain) : E)‖ ^ 2) atTop (𝓝 0)) :
    ∃ u : FriedrichsSpace S γ hS, friedrichsInclusion hS u = x ∧
      Tendsto (fun n ↦ toFriedrichsSpace hS (s n)) atTop (𝓝 u) := by
  have hd := (hs.add ((cauchySeq_iff_tendsto_dist_atTop_0.1 hsx.cauchySeq).pow 2)).sqrt
  simp only [← dist_toFriedrichsSpace_sq hS, Real.sqrt_sq dist_nonneg, zero_pow two_ne_zero,
    add_zero, Real.sqrt_zero] at hd
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete
    ((cauchySeq_iff_tendsto_dist_atTop_0 (u := fun n ↦ toFriedrichsSpace hS (s n))).2 hd)
  refine ⟨u, tendsto_nhds_unique (((friedrichsInclusion hS).continuous.tendsto u).comp hu) ?_, hu⟩
  simpa only [Function.comp_def, friedrichsInclusion_toFriedrichsSpace] using hsx

/-- **The domain of the closed form** (Kato, Chapter VI, §1.4, Theorem 1.17). A vector `x` of
`E` lies in it exactly when it is the limit in `E` of a sequence `xₙ` of the domain of `S` that is
Cauchy for the form: `re ⟪S (xₙ - xₘ), xₙ - xₘ⟫_𝕜 - γ * ‖xₙ - xₘ‖ ^ 2 → 0` as `n, m → ∞`. -/
theorem mem_domain_friedrichsClosedForm_iff {x : E} :
    x ∈ (friedrichsClosedForm hS).domain ↔
      ∃ s : ℕ → S.domain, Tendsto (fun n ↦ (s n : E)) atTop (𝓝 x) ∧
        Tendsto (fun p : ℕ × ℕ ↦
          RCLike.re ⟪S (s p.1 - s p.2), ((s p.1 - s p.2 : S.domain) : E)⟫_𝕜 -
            γ * ‖((s p.1 - s p.2 : S.domain) : E)‖ ^ 2) atTop (𝓝 0) := by
  rw [domain_friedrichsClosedForm, LinearMap.mem_range]
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨y, hy, hyu⟩ := mem_closure_iff_seq_limit.1 (denseRange_toFriedrichsSpace hS u)
    choose s hs using hy
    have hsu : Tendsto (fun n ↦ toFriedrichsSpace hS (s n)) atTop (𝓝 u) := by
      simpa only [hs] using hyu
    refine ⟨s, ?_, ?_⟩
    · simpa only [Function.comp_def, friedrichsInclusion_toFriedrichsSpace,
        ContinuousLinearMap.coe_coe] using ((friedrichsInclusion hS).continuous.tendsto u).comp hsu
    · have hd := (cauchySeq_iff_tendsto_dist_atTop_0.1 hsu.cauchySeq).pow 2
      rw [zero_pow two_ne_zero] at hd
      refine squeeze_zero (fun p ↦ sub_nonneg.2 (hS.mul_norm_sq_le_re_inner _)) (fun p ↦ ?_) hd
      rw [dist_toFriedrichsSpace_sq]
      exact le_add_of_nonneg_right (sq_nonneg _)
  · rintro ⟨s, hsx, hs⟩
    obtain ⟨u, hu, -⟩ := exists_tendsto_toFriedrichsSpace hS hsx hs
    exact ⟨u, hu⟩

/-- **The values of the closed form** (Kato, Chapter VI, §1.4, Theorem 1.17). If sequences `xₙ`
and `yₙ` of the domain of `S` converge in `E` to `x` and `y` and are Cauchy for the form, then
`⟪S xₙ, yₙ⟫_𝕜` converges to the closed form at `(x, y)`. -/
theorem tendsto_inner_friedrichsClosedForm_form {s t : ℕ → S.domain}
    {x y : (friedrichsClosedForm hS).domain}
    (hsx : Tendsto (fun n ↦ (s n : E)) atTop (𝓝 x))
    (hs : Tendsto (fun p : ℕ × ℕ ↦
      RCLike.re ⟪S (s p.1 - s p.2), ((s p.1 - s p.2 : S.domain) : E)⟫_𝕜 -
        γ * ‖((s p.1 - s p.2 : S.domain) : E)‖ ^ 2) atTop (𝓝 0))
    (hty : Tendsto (fun n ↦ (t n : E)) atTop (𝓝 y))
    (ht : Tendsto (fun p : ℕ × ℕ ↦
      RCLike.re ⟪S (t p.1 - t p.2), ((t p.1 - t p.2 : S.domain) : E)⟫_𝕜 -
        γ * ‖((t p.1 - t p.2 : S.domain) : E)‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ⟪S (s n), (t n : E)⟫_𝕜) atTop
      (𝓝 ((friedrichsClosedForm hS).form x y)) := by
  obtain ⟨u, hu, hsu⟩ := exists_tendsto_toFriedrichsSpace hS hsx hs
  obtain ⟨v, hv, htv⟩ := exists_tendsto_toFriedrichsSpace hS hty ht
  obtain rfl : friedrichsClosedFormDomainEquiv hS u = x :=
    Subtype.ext ((coe_friedrichsClosedFormDomainEquiv hS u).trans hu)
  obtain rfl : friedrichsClosedFormDomainEquiv hS v = y :=
    Subtype.ext ((coe_friedrichsClosedFormDomainEquiv hS v).trans hv)
  have hB : Continuous fun p : FriedrichsSpace S γ hS × FriedrichsSpace S γ hS ↦
      friedrichsForm hS p.1 p.2 :=
    ((friedrichsForm hS).continuous.comp continuous_fst).clm_apply continuous_snd
  rw [friedrichsClosedForm_form_friedrichsClosedFormDomainEquiv]
  refine ((hB.tendsto (u, v)).comp (hsu.prodMk_nhds htv)).congr fun n ↦ ?_
  rw [Function.comp_apply, friedrichsForm_toFriedrichsSpace_left,
    friedrichsInclusion_toFriedrichsSpace]

/-! ### Approximation inside a subspace -/

/-- **Approximation inside a subspace.** Let `U` be a subspace whose orthogonal complement lies in
the kernel of the Friedrichs extension `T` of `S`, for instance `U = (ker T)ᗮ`. Every vector `x` of
`U` in the domain of the closed form is the limit in `E` of vectors `xₙ` of `U` in the domain of
`T` whose quadratic forms `⟪T xₙ, xₙ⟫_𝕜` converge to the closed form at `x`. -/
theorem exists_seq_mem_tendsto_inner_friedrichsExtension (hdense : Dense (S.domain : Set E))
    {U : Submodule 𝕜 E} [U.HasOrthogonalProjection]
    (hU : Uᗮ ≤ (friedrichsExtension hS hdense).ker) (x : (friedrichsClosedForm hS).domain)
    (hx : (x : E) ∈ U) :
    ∃ y : ℕ → (friedrichsExtension hS hdense).domain, (∀ n, (y n : E) ∈ U) ∧
      Tendsto (fun n ↦ (y n : E)) atTop (𝓝 x) ∧
      Tendsto (fun n ↦ ⟪friedrichsExtension hS hdense (y n), (y n : E)⟫_𝕜) atTop
        (𝓝 ((friedrichsClosedForm hS).form x x)) := by
  set T := friedrichsExtension hS hdense
  obtain ⟨u, rfl⟩ := (friedrichsClosedFormDomainEquiv hS).surjective x
  obtain ⟨w, hw, hwu⟩ := mem_closure_iff_seq_limit.1 (denseRange_toFriedrichsSpace hS u)
  choose s hs using hw
  have hsu : Tendsto (fun n ↦ toFriedrichsSpace hS (s n)) atTop (𝓝 u) := by
    simpa only [hs] using hwu
  have hle := le_friedrichsExtension hS hdense
  -- The vectors `s n` lie in the domain of `T`, and so do their components in `Uᗮ ≤ ker T`.
  let t (n : ℕ) : T.domain := ⟨s n, hle.1 (s n).property⟩
  have hk (n : ℕ) : (s n : E) - U.starProjection (s n) ∈ T.ker :=
    hU (U.sub_starProjection_mem_orthogonal _)
  let k (n : ℕ) : T.domain := ⟨_, ker_le_domain (hk n)⟩
  have hTt (n : ℕ) : T (t n) = S (s n) := (hle.2 rfl).symm
  have hTk (n : ℕ) : T (k n) = 0 := coe_mem_ker_iff.1 (hk n)
  refine ⟨fun n ↦ t n - k n, fun n ↦ ?_, ?_, ?_⟩
  · simp [t, k]
  · -- The projections onto `U` of `s n` converge to the projection of `x`, which is `x`.
    have hsx : Tendsto (fun n ↦ (s n : E)) atTop (𝓝 (friedrichsInclusion hS u)) := by
      simpa only [Function.comp_def, friedrichsInclusion_toFriedrichsSpace] using
        ((friedrichsInclusion hS).continuous.tendsto u).comp hsu
    have hP := (U.starProjection.continuous.tendsto _).comp hsx
    rw [coe_friedrichsClosedFormDomainEquiv] at hx ⊢
    rw [Submodule.starProjection_eq_self_iff.2 hx] at hP
    simpa [t, k, Function.comp_def] using hP
  · -- Removing the kernel component changes neither `T (s n)` nor its pairing with `s n`.
    have horth (n : ℕ) : ⟪T (t n), (k n : E)⟫_𝕜 = 0 :=
      Submodule.inner_left_of_mem_orthogonal (hk n)
        ((isSelfAdjoint_friedrichsExtension hS hdense).isFormalAdjoint.apply_mem_orthogonal_ker _)
    have hform : Continuous fun v ↦ friedrichsForm hS v v := by fun_prop
    rw [friedrichsClosedForm_form_friedrichsClosedFormDomainEquiv]
    refine ((hform.tendsto u).comp hsu).congr fun n ↦ ?_
    rw [map_sub, hTk, sub_zero, Submodule.coe_sub, inner_sub_right, horth, sub_zero, hTt,
      Function.comp_apply, friedrichsForm_toFriedrichsSpace_left,
      friedrichsInclusion_toFriedrichsSpace]

/-- **Form bounds extend from the domain inside a subspace.** Let `U` be a subspace whose
orthogonal complement lies in the kernel of the Friedrichs extension `T` of `S`. If
`c ‖y‖ ^ 2 ≤ re ⟪T y, y⟫_𝕜` for every `y` of `U` in the domain of `T`, then
`c ‖x‖ ^ 2 ≤ re q(x, x)` for every `x` of `U` in the domain of the closed form `q`. -/
theorem mul_norm_sq_le_re_friedrichsClosedForm_form_of_mem (hdense : Dense (S.domain : Set E))
    {U : Submodule 𝕜 E} [U.HasOrthogonalProjection]
    (hU : Uᗮ ≤ (friedrichsExtension hS hdense).ker) {c : ℝ}
    (h : ∀ y : (friedrichsExtension hS hdense).domain, (y : E) ∈ U →
      c * ‖(y : E)‖ ^ 2 ≤ RCLike.re ⟪friedrichsExtension hS hdense y, (y : E)⟫_𝕜)
    (x : (friedrichsClosedForm hS).domain) (hx : (x : E) ∈ U) :
    c * ‖(x : E)‖ ^ 2 ≤ RCLike.re ((friedrichsClosedForm hS).form x x) := by
  obtain ⟨y, hyU, hy, hTy⟩ := exists_seq_mem_tendsto_inner_friedrichsExtension hS hdense hU x hx
  exact le_of_tendsto_of_tendsto' ((hy.norm.pow 2).const_mul c)
    ((RCLike.continuous_re.tendsto _).comp hTy) fun n ↦ h (y n) (hyU n)

end LinearPMap
