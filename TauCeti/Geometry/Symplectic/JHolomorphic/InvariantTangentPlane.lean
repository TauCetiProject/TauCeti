/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Beltrami.Isothermal
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Fredholm.LevelSet.Smooth
import TauCeti.Analysis.Fredholm.LevelSet.Tangent
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Analysis.Normed.Operator.Splitting.RangeComplement
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.Topology.Maps.DomRestrict

/-!
# Surfaces with `J`-invariant tangent planes are images of `J`-holomorphic curves

Let `J` be a field of endomorphisms of a real normed space `E` with `J² = -1`, for instance an
almost complex structure read in a chart, and let `φ : ℂ → E` be an immersion near `c` whose
tangent planes are `J`-invariant: `J (φ z)` maps the range of `dφ_z` into itself. This file shows
that, near `c`, the surface `φ` is the image of a `J`-holomorphic curve: there is a chart `e` of
`ℂ` at `c` such that `u = φ ∘ e⁻¹` is an immersion solving the Cauchy–Riemann equation

`du_w (i v) = J (u w) (du_w v)`

(`TauCeti.exists_openPartialHomeomorph_fderiv_comp_symm_I_mul`). For a natural number `k`, it
needs `φ` of class `C^(k+2)` at `c` and `J` of class `C^(k+1)` at `φ c`, and then `e`, `e⁻¹` and
`u` are `C^(k+1)`. If `φ` and `J` are smooth near `c` and `φ c`, then `e`, `e⁻¹` and `u` are smooth
(`TauCeti.exists_openPartialHomeomorph_fderiv_comp_symm_I_mul_of_contDiffAt_infty`).

This is the step of the local regularity of pseudoholomorphic curves that turns a surface with
`J`-complex tangent planes into a `J`-holomorphic parametrization, as in the reconstruction of a
pseudoholomorphic curve from its tangent data in Taubes's analysis of the large-parameter limits of
the Seiberg–Witten equations.

**The induced structure.** Since the tangent planes are `J`-invariant and `dφ_z` is injective,
there is a unique endomorphism `j z` of the parameter space with `dφ_z ∘ j z = J (φ z) ∘ dφ_z`, and
`j z ∘ j z = -1`. With a continuous left inverse `P` of `dφ_c`, it is
`j z = (P ∘ dφ_z)⁻¹ ∘ P ∘ J (φ z) ∘ dφ_z` near `c`, built from the left inverse
`ContinuousLinearMap.leftInverseAlong` of `dφ_z` along `ker P`. So it is as regular as `dφ` and
`J ∘ φ` (`TauCeti.exists_contDiffAt_fderiv_apply_eq_apply_fderiv`).

**The isothermal chart.** The planar field `j` has an isothermal chart `e` at `c`, in which it is
multiplication by `i`, of class `C^(k+1)` with `C^(k+1)` inverse when `j` is
(`TauCeti.Beltrami.exists_isothermal_chart_finite_order`), and smooth with smooth inverse when `j`
is smooth (`TauCeti.Beltrami.contDiffOn_infty_and_symm_of_contDiffOn_field`). Writing
`v = de_z v'`, the chain rule `dφ_z = du_(e z) ∘ de_z` gives
`du (i v) = du (de_z (j z v')) = dφ_z (j z v') = J (φ z) (dφ_z v') = J (u (e z)) (du v)`.

**Level sets.** In a four-dimensional `E`, a surface can also be given as the zero set of a
submersion `g : E → ℂ`, whose tangent plane at `x` is `ker dg_x`. The inverse of the level-set
chart `TauCeti.levelSetChart` parametrizes it by the plane `ker dg_p`, hence by `ℂ`, so if the
kernels are `J`-invariant along the zero set, the zero set is near each of its points an embedded
`J`-holomorphic disc (`TauCeti.exists_isEmbedding_image_ball_eq_inter_preimage_zero`).

## Main results

* `TauCeti.exists_contDiffAt_fderiv_apply_eq_apply_fderiv`: the structure induced on the parameter
  space of an immersion with `J`-invariant tangent planes.
* `TauCeti.exists_openPartialHomeomorph_fderiv_comp_symm_I_mul`: a `C^(k+2)` immersion with
  `J`-invariant tangent planes, for `J` of class `C^(k+1)`, is, near each point, a `C^(k+1)`
  reparametrization of a `C^(k+1)` `J`-holomorphic immersion.
* `TauCeti.exists_openPartialHomeomorph_fderiv_comp_symm_I_mul_of_contDiffAt_infty`: the same with
  smooth reparametrization and smooth `J`-holomorphic immersion, when `φ` and `J` are smooth.
* `TauCeti.exists_isEmbedding_image_ball_eq_inter_preimage_zero`: a regular zero set of `g : E → ℂ`
  with `J`-invariant tangent planes is locally an embedded `J`-holomorphic disc.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52, 2012, Appendix E.
* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 6.
-/

public section

open Complex Filter Set Topology
open scoped ContDiff

namespace TauCeti

variable {U E : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {J : E → E →L[ℝ] E}

/-- **The structure induced on a surface with `J`-invariant tangent planes.** Let `φ` be of class
`C^n` near `c` with injective derivative at `c`, and let `J` be of class `C^m` along `φ`, with
`m + 1 ≤ n` and `J (φ z)² = -1` near `c`. If `J (φ z)` maps the range of `dφ_z` into itself for
`z` near `c`, then there is a field `j` of endomorphisms of the parameter space with
`dφ_z ∘ j z = J (φ z) ∘ dφ_z` and `j z ∘ j z = -1`, of class `C^m` near `c`; near `c` the
derivative of `φ` stays injective. -/
theorem exists_contDiffAt_fderiv_apply_eq_apply_fderiv {φ : U → E} {c : U} {m n : WithTop ℕ∞}
    (hφ : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ n φ z) (hJ : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ m J (φ z))
    (hmn : m + 1 ≤ n) (hinj : Function.Injective (fderiv ℝ φ c))
    (hJJ : ∀ᶠ z in 𝓝 c, ∀ v, J (φ z) (J (φ z) v) = -v)
    (hinv : ∀ᶠ z in 𝓝 c, ∀ v,
      J (φ z) (fderiv ℝ φ z v) ∈ LinearMap.range (fderiv ℝ φ z : U →ₗ[ℝ] E)) :
    ∃ j : U → U →L[ℝ] U, ∀ᶠ z in 𝓝 c, ContDiffAt ℝ m j z ∧
      Function.Injective (fderiv ℝ φ z) ∧
      (∀ v, fderiv ℝ φ z (j z v) = J (φ z) (fderiv ℝ φ z v)) ∧ ∀ v, j z (j z v) = -v := by
  obtain ⟨P, hP⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional_domain hinj
  have hdφ : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ m (fderiv ℝ φ) z :=
    hφ.mono fun z hz ↦ hz.fderiv_right hmn
  -- `P ∘ dφ_z` is the identity at `c`, hence invertible near `c`.
  have hPc : (P ∘L fderiv ℝ φ c).IsInvertible := by
    rw [show P ∘L fderiv ℝ φ c = .id ℝ U from ContinuousLinearMap.ext hP]
    exact ⟨ContinuousLinearEquiv.refl ℝ U, rfl⟩
  have hunit : ∀ᶠ z in 𝓝 c, (P ∘L fderiv ℝ φ z).IsInvertible :=
    (continuousAt_const.clm_comp hdφ.self_of_nhds.continuousAt).eventually hPc.eventually_nhds
  refine ⟨fun z ↦ (fderiv ℝ φ z).leftInverseAlong P ∘L J (φ z) ∘L fderiv ℝ φ z, ?_⟩
  filter_upwards [hφ, hJ, hJJ, hinv, hunit, hdφ] with z hφz hJz hJJz hinvz hu hdφz
  -- `(P ∘ dφ_z)⁻¹ ∘ P` is a left inverse of `dφ_z`.
  have hleft : Function.LeftInverse ((fderiv ℝ φ z).leftInverseAlong P) (fderiv ℝ φ z) :=
    ContinuousLinearMap.leftInverseAlong_apply_self hu
  have hj (v : U) :
      fderiv ℝ φ z ((fderiv ℝ φ z).leftInverseAlong P (J (φ z) (fderiv ℝ φ z v))) =
        J (φ z) (fderiv ℝ φ z v) := by
    obtain ⟨w, hw⟩ := hinvz v
    rw [ContinuousLinearMap.coe_coe] at hw
    rw [← hw, hleft w]
  refine ⟨?_, hleft.injective, fun v ↦ hj v, fun v ↦ hleft.injective ?_⟩
  · exact (hdφz.leftInverseAlong contDiffAt_const hu).clm_comp
      ((hJz.comp z (hφz.of_le (le_self_add.trans hmn))).clm_comp hdφz)
  · simp only [ContinuousLinearMap.comp_apply, map_neg]
    rw [hj, hj, hJJz]

/-- If `e` is an isothermal chart at `e⁻¹ w` for a structure `j` that `dφ` carries to `J`, then
`φ ∘ e⁻¹` solves the Cauchy–Riemann equation at `w`, and it is an immersion there when `φ` is one
at `e⁻¹ w`. -/
private theorem fderiv_comp_symm_I_mul_of_fderiv_apply_eq {e : OpenPartialHomeomorph ℂ ℂ}
    {φ : ℂ → E} {j : ℂ → ℂ →L[ℝ] ℂ} {w : ℂ} (hw : w ∈ e.target)
    (hφ : DifferentiableAt ℝ φ (e.symm w)) (he : DifferentiableAt ℝ e (e.symm w))
    (hes : DifferentiableAt ℝ e.symm w) (hinj : Function.Injective (fderiv ℝ φ (e.symm w)))
    (hφj : ∀ v, fderiv ℝ φ (e.symm w) (j (e.symm w) v) =
      J (φ (e.symm w)) (fderiv ℝ φ (e.symm w) v))
    (hej : ∀ v, fderiv ℝ e (e.symm w) (j (e.symm w) v) = I * fderiv ℝ e (e.symm w) v) :
    Function.Injective (fderiv ℝ (φ ∘ e.symm) w) ∧
      ∀ v, fderiv ℝ (φ ∘ e.symm) w (I * v) = J (φ (e.symm w)) (fderiv ℝ (φ ∘ e.symm) w v) := by
  have hz : e.symm w ∈ e.source := e.map_target hw
  have hew : e (e.symm w) = w := e.right_inv hw
  have hu : DifferentiableAt ℝ (φ ∘ e.symm) (e (e.symm w)) := by rw [hew]; exact hφ.comp w hes
  -- The chain rule for `φ = (φ ∘ e⁻¹) ∘ e` near `e⁻¹ w`.
  have hchain (v : ℂ) : fderiv ℝ φ (e.symm w) v =
      fderiv ℝ (φ ∘ e.symm) w (fderiv ℝ e (e.symm w) v) := by
    have hloc : φ =ᶠ[𝓝 (e.symm w)] (φ ∘ e.symm) ∘ e := by
      filter_upwards [e.open_source.mem_nhds hz] with y hy
      simp [e.left_inv hy]
    rw [hloc.fderiv_eq, fderiv_comp _ hu he, hew, ContinuousLinearMap.comp_apply]
  -- `de` is onto, with right inverse `de⁻¹`.
  have hsurj := e.fderiv_apply_fderiv_symm_apply hw he hes
  refine ⟨fun v v' h ↦ ?_, fun v ↦ ?_⟩
  · rw [← hsurj v, ← hsurj v', ← hchain, ← hchain] at h
    rw [← hsurj v, ← hsurj v', hinj h]
  · rw [← hsurj v, ← hej, ← hchain, hφj, hchain]

/-- The assembly of the two main results: a `C^(k+1)` isothermal chart of the induced structure,
cut down into `s` and to where the induced structure is defined, reparametrizes `φ` as an immersion
solving the Cauchy–Riemann equation. -/
private theorem exists_openPartialHomeomorph_of_fderiv_apply_eq (k : ℕ) {φ : ℂ → E} {c : ℂ}
    {j : ℂ → ℂ →L[ℝ] ℂ} (hjc : ContDiffAt ℝ (k + 1 : ℕ) j c)
    (hj : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ (k + 1 : ℕ) φ z ∧ Function.Injective (fderiv ℝ φ z) ∧
      (∀ v, fderiv ℝ φ z (j z v) = J (φ z) (fderiv ℝ φ z v)) ∧ ∀ v, j z (j z v) = -v)
    {s : Set ℂ} (hs : s ∈ 𝓝 c) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, c ∈ e.source ∧ e.source ⊆ s ∧
      ContDiffOn ℝ (k + 1 : ℕ) e e.source ∧ ContDiffOn ℝ (k + 1 : ℕ) e.symm e.target ∧
      (∀ z ∈ e.source, ∀ v, fderiv ℝ e z (j z v) = I * fderiv ℝ e z v) ∧
      ContDiffOn ℝ (k + 1 : ℕ) (φ ∘ e.symm) e.target ∧ ∀ w ∈ e.target,
        Function.Injective (fderiv ℝ (φ ∘ e.symm) w) ∧
        ∀ v, fderiv ℝ (φ ∘ e.symm) w (I * v) = J (φ (e.symm w)) (fderiv ℝ (φ ∘ e.symm) w v) := by
  obtain ⟨e₀, hc, -, he₀, hinv₀, hlin₀⟩ :=
    Beltrami.exists_isothermal_chart_finite_order k hjc (hj.mono fun z hz ↦ hz.2.2.2)
  obtain ⟨t, hts, ht, hct⟩ := mem_nhds_iff.1 (inter_mem hs hj)
  -- The restriction of `e₀` to `t`: the same map, on the smaller source.
  obtain ⟨e, hsrc, hcoe⟩ : ∃ e : OpenPartialHomeomorph ℂ ℂ, e.source = e₀.source ∩ t ∧ ⇑e = e₀ :=
    ⟨e₀.restrOpen t ht, e₀.restrOpen_source t ht, e₀.coe_restrOpen ht⟩
  have he : ContDiffOn ℝ (k + 1 : ℕ) e e.source := by
    rw [hcoe, hsrc]
    exact he₀.mono inter_subset_left
  have hinv (z : ℂ) (hz : z ∈ e.source) : (fderiv ℝ e z).IsInvertible := by
    rw [hsrc] at hz
    rw [hcoe]
    exact hinv₀ z hz.1
  have hlin (z : ℂ) (hz : z ∈ e.source) (v : ℂ) : fderiv ℝ e z (j z v) = I * fderiv ℝ e z v := by
    rw [hsrc] at hz
    rw [hcoe]
    exact hlin₀ z hz.1 v
  have hes : ContDiffOn ℝ (k + 1 : ℕ) e.symm e.target :=
    e.contDiffOn_symm_of_isInvertible_fderiv he hinv
  -- Points of the source of `e` lie in `t`, inside `s` and where `φ` is good.
  have ht' (z : ℂ) (hz : z ∈ e.source) : z ∈ t := by
    rw [hsrc] at hz
    exact hz.2
  have hcs : c ∈ e.source := by
    rw [hsrc]
    exact ⟨hc, hct⟩
  refine ⟨e, hcs, fun z hz ↦ (hts (ht' z hz)).1, he, hes, hlin, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨-, hφ, -⟩ := hts (ht' _ (e.map_target hw))
    exact (hφ.comp w (hes.contDiffAt (e.open_target.mem_nhds hw))).contDiffWithinAt
  · obtain ⟨-, hφ, hinj, hφj, -⟩ := hts (ht' _ (e.map_target hw))
    exact fderiv_comp_symm_I_mul_of_fderiv_apply_eq hw (hφ.differentiableAt (by simp))
      ((he.contDiffAt (e.open_source.mem_nhds (e.map_target hw))).differentiableAt (by simp))
      ((hes.contDiffAt (e.open_target.mem_nhds hw)).differentiableAt (by simp)) hinj hφj
      (hlin _ (e.map_target hw))

/-- **A surface with `J`-invariant tangent planes is the image of a `J`-holomorphic curve.** Let
`k` be a natural number, let `φ : ℂ → E` be of class `C^(k+2)` at `c` with injective derivative
there, and let `J` be a field of endomorphisms of `E`, of class `C^(k+1)` at `φ c`, with
`J (φ z)² = -1` near `c`. If, for `z` near `c`, `J (φ z)` maps the tangent plane `range dφ_z` into
itself, then for every neighbourhood `s` of `c` there is a `C^(k+1)` chart `e` of `ℂ` with
`C^(k+1)` inverse, defined at `c` and on a subset of `s`, such that `u = φ ∘ e⁻¹` is a `C^(k+1)`
immersion solving the Cauchy–Riemann equation `du_w (i v) = J (u w) (du_w v)` on the target of
`e`. -/
theorem exists_openPartialHomeomorph_fderiv_comp_symm_I_mul (k : ℕ) {φ : ℂ → E} {c : ℂ}
    (hφ : ContDiffAt ℝ (k + 2 : ℕ) φ c) (hinj : Function.Injective (fderiv ℝ φ c))
    (hJ : ContDiffAt ℝ (k + 1 : ℕ) J (φ c)) (hJJ : ∀ᶠ z in 𝓝 c, ∀ v, J (φ z) (J (φ z) v) = -v)
    (hinv : ∀ᶠ z in 𝓝 c, ∀ v,
      J (φ z) (fderiv ℝ φ z v) ∈ LinearMap.range (fderiv ℝ φ z : ℂ →ₗ[ℝ] E))
    {s : Set ℂ} (hs : s ∈ 𝓝 c) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, c ∈ e.source ∧ e.source ⊆ s ∧
      ContDiffOn ℝ (k + 1 : ℕ) e e.source ∧ ContDiffOn ℝ (k + 1 : ℕ) e.symm e.target ∧
      ContDiffOn ℝ (k + 1 : ℕ) (φ ∘ e.symm) e.target ∧ ∀ w ∈ e.target,
        Function.Injective (fderiv ℝ (φ ∘ e.symm) w) ∧
        ∀ v, fderiv ℝ (φ ∘ e.symm) w (I * v) = J (φ (e.symm w)) (fderiv ℝ (φ ∘ e.symm) w v) := by
  have hφ' : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ (k + 2 : ℕ) φ z :=
    hφ.eventually (WithTop.coe_injective.ne (ENat.natCast_ne_top _))
  obtain ⟨j, hj⟩ := exists_contDiffAt_fderiv_apply_eq_apply_fderiv hφ'
    (hφ.continuousAt.tendsto.eventually (hJ.eventually (by simp)))
    (by exact_mod_cast (show k + 1 + 1 ≤ k + 2 by omega)) hinj hJJ hinv
  obtain ⟨e, hc, hs, he, hes, -, hu, hCR⟩ := exists_openPartialHomeomorph_of_fderiv_apply_eq k
    hj.self_of_nhds.1
    ((hφ'.and hj).mono fun z hz ↦ ⟨hz.1.of_le (by exact_mod_cast Nat.le_succ _), hz.2.2⟩) hs
  exact ⟨e, hc, hs, he, hes, hu, hCR⟩

/-- **A smooth surface with `J`-invariant tangent planes is the image of a smooth `J`-holomorphic
curve.** Let `φ : ℂ → E` be smooth near `c` with injective derivative at `c`, and let `J` be a
field of endomorphisms of `E`, smooth along `φ` near `c`, with `J (φ z)² = -1` near `c`. If, for `z`
near `c`, `J (φ z)` maps the tangent plane `range dφ_z` into itself, then for every neighbourhood
`s` of `c` there is a smooth chart `e` of `ℂ` with smooth inverse, defined at `c` and on a subset of
`s`, such that `u = φ ∘ e⁻¹` is a smooth immersion solving the Cauchy–Riemann equation
`du_w (i v) = J (u w) (du_w v)` on the target of `e`. -/
theorem exists_openPartialHomeomorph_fderiv_comp_symm_I_mul_of_contDiffAt_infty {φ : ℂ → E}
    {c : ℂ} (hφ : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ ∞ φ z) (hinj : Function.Injective (fderiv ℝ φ c))
    (hJ : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ ∞ J (φ z)) (hJJ : ∀ᶠ z in 𝓝 c, ∀ v, J (φ z) (J (φ z) v) = -v)
    (hinv : ∀ᶠ z in 𝓝 c, ∀ v,
      J (φ z) (fderiv ℝ φ z v) ∈ LinearMap.range (fderiv ℝ φ z : ℂ →ₗ[ℝ] E))
    {s : Set ℂ} (hs : s ∈ 𝓝 c) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, c ∈ e.source ∧ e.source ⊆ s ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ContDiffOn ℝ ∞ (φ ∘ e.symm) e.target ∧ ∀ w ∈ e.target,
        Function.Injective (fderiv ℝ (φ ∘ e.symm) w) ∧
        ∀ v, fderiv ℝ (φ ∘ e.symm) w (I * v) = J (φ (e.symm w)) (fderiv ℝ (φ ∘ e.symm) w v) := by
  obtain ⟨j, hj⟩ := exists_contDiffAt_fderiv_apply_eq_apply_fderiv hφ hJ (by simp) hinj hJJ hinv
  -- Cut the chart down to where `φ` and `j` are smooth, so that the chart is smooth as well.
  obtain ⟨e, hc, hsrc, he, hes, hlin, -, hCR⟩ := exists_openPartialHomeomorph_of_fderiv_apply_eq 0
    (hj.self_of_nhds.1.of_le (by simp)) ((hφ.and hj).mono fun z hz ↦ ⟨hz.1.of_le (by simp), hz.2.2⟩)
    (inter_mem hs (hφ.and hj))
  have hjs : ContDiffOn ℝ ∞ j e.source := fun z hz ↦ by
    obtain ⟨-, -, hjz, -⟩ := hsrc hz
    exact hjz.contDiffWithinAt
  have hsq (z : ℂ) (hz : z ∈ e.source) (v : ℂ) : j z (j z v) = -v := by
    obtain ⟨-, -, -, -, -, hsqz⟩ := hsrc hz
    exact hsqz v
  obtain ⟨he', hes'⟩ := Beltrami.contDiffOn_infty_and_symm_of_contDiffOn_field hjs hsq
    (he.of_le (by simp)) (hes.of_le (by simp)) hlin
  refine ⟨e, hc, fun z hz ↦ (hsrc hz).1, he', hes', fun w hw ↦ ?_, hCR⟩
  obtain ⟨-, hφw, -⟩ := hsrc (e.map_target hw)
  exact (hφw.comp w (hes'.contDiffAt (e.open_target.mem_nhds hw))).contDiffWithinAt

/-! ### Level sets -/

section LevelSet

open Function Metric Module

/-- The chart of `TauCeti.exists_openPartialHomeomorph_fderiv_comp_symm_I_mul` at `0`, normalized by
an affine change of parameter so that its target is the unit disc and it fixes `0`. -/
private theorem exists_openPartialHomeomorph_target_eq_ball (k : ℕ) {φ : ℂ → E}
    (hφ : ContDiffAt ℝ (k + 2 : ℕ) φ 0) (hinj : Injective (fderiv ℝ φ 0))
    (hJ : ContDiffAt ℝ (k + 1 : ℕ) J (φ 0)) (hJJ : ∀ᶠ z in 𝓝 0, ∀ v, J (φ z) (J (φ z) v) = -v)
    (hinv : ∀ᶠ z in 𝓝 0, ∀ v,
      J (φ z) (fderiv ℝ φ z v) ∈ LinearMap.range (fderiv ℝ φ z : ℂ →ₗ[ℝ] E))
    {s : Set ℂ} (hs : s ∈ 𝓝 0) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, e.symm 0 = 0 ∧ e.source ⊆ s ∧ e.target = ball 0 1 ∧
      ContDiffOn ℝ (k + 1 : ℕ) (φ ∘ e.symm) (ball 0 1) ∧ ∀ w ∈ ball (0 : ℂ) 1,
        Injective (fderiv ℝ (φ ∘ e.symm) w) ∧
        ∀ v, fderiv ℝ (φ ∘ e.symm) w (I * v) = J (φ (e.symm w)) (fderiv ℝ (φ ∘ e.symm) w v) := by
  obtain ⟨e, he0, hes, -, -, hu, hCR⟩ :=
    exists_openPartialHomeomorph_fderiv_comp_symm_I_mul k hφ hinj hJ hJJ hinv hs
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source he0)
  -- Compose with the affine map `a z = e 0 + ρ z` from the unit disc onto a disc about `e 0`.
  set a : ℂ ≃ₜ ℂ := (Homeomorph.smulOfNeZero ρ hρ.ne').trans (Homeomorph.addLeft (e 0))
  have ha' : ⇑a = fun z ↦ e 0 + ρ • z := funext fun z ↦ by simp [a]
  have ha (z : ℂ) : a z = e 0 + ρ • z := congrFun ha' z
  have hab (z : ℂ) : a z ∈ ball (e 0) ρ ↔ z ∈ ball (0 : ℂ) 1 := by
    rw [ha, mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le,
      mem_ball_zero_iff, mul_lt_iff_lt_one_right hρ]
  have hae (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) := hball ((hab z).2 hz)
  have hdu (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : fderiv ℝ ((φ ∘ e.symm) ∘ a) z =
      ρ • fderiv ℝ (φ ∘ e.symm) (a z) := by
    have hda : HasFDerivAt a (ρ • ContinuousLinearMap.id ℝ ℂ) z := by
      rw [ha']
      exact ((hasFDerivAt_id z).const_smul ρ).const_add _
    have h := ((hu.differentiableOn (by simp)).differentiableAt
      (e.open_target.mem_nhds (hae z hz))).hasFDerivAt.comp z hda
    rw [h.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
  set e' := (a.toOpenPartialHomeomorph.trans (e.symm.restrOpen (ball (e 0) ρ) isOpen_ball)).symm
  have he' : ⇑e'.symm = e.symm ∘ a := by simp [e']
  -- The source of `e'` lies in that of `e`, and its target is the unit disc.
  have hsrc : e'.source ⊆ e.source := by
    simp only [e', OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_target,
      OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target,
      OpenPartialHomeomorph.symm_target]
    exact inter_subset_left.trans inter_subset_left
  have htgt : e'.target = ball 0 1 := by
    simp only [e', OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.symm_source,
      Homeomorph.toOpenPartialHomeomorph_source, Homeomorph.toOpenPartialHomeomorph_apply,
      univ_inter]
    ext z
    exact ⟨fun hz ↦ (hab z).1 hz.2, fun hz ↦ ⟨hae z hz, (hab z).2 hz⟩⟩
  refine ⟨e', ?_, hsrc.trans hes, htgt, ?_, fun z hz ↦ ⟨?_, fun v ↦ ?_⟩⟩
  · rw [he', comp_apply, ha, smul_zero, add_zero, e.left_inv he0]
  · rw [he', ← comp_assoc, ha']
    exact hu.comp ((contDiff_const.add (contDiff_id.const_smul ρ)).contDiffOn)
      fun z hz ↦ ha z ▸ hae z hz
  · rw [he', ← comp_assoc, hdu z hz]
    exact (smul_right_injective E hρ.ne').comp (hCR _ (hae z hz)).1
  · rw [he', ← comp_assoc, comp_apply]
    simp only [hdu z hz, FunLike.coe_smul, Pi.smul_apply, map_smul, (hCR _ (hae z hz)).2]

/-- The tangent planes `range dφ = ker dg` of a parametrized zero set are `J`-invariant when the
kernels of `dg` are. -/
private theorem eventually_apply_fderiv_mem_range {g : E → ℂ} {p : E}
    (hinv : ∀ᶠ x in 𝓝 p, g x = 0 → ∀ v, fderiv ℝ g x v = 0 → fderiv ℝ g x (J x v) = 0)
    {φ : ℂ → E} (hφt : Tendsto φ (𝓝 0) (𝓝 p))
    (hφg : ∀ᶠ z in 𝓝 0, g (φ z) = 0 ∧ LinearMap.range (fderiv ℝ φ z : ℂ →ₗ[ℝ] E) =
      LinearMap.ker (fderiv ℝ g (φ z) : E →ₗ[ℝ] ℂ)) :
    ∀ᶠ z in 𝓝 0, ∀ v, J (φ z) (fderiv ℝ φ z v) ∈ LinearMap.range (fderiv ℝ φ z : ℂ →ₗ[ℝ] E) := by
  filter_upwards [hφg, hφt.eventually hinv] with z ⟨hz, heq⟩ hzinv v
  have hv : fderiv ℝ φ z v ∈ LinearMap.ker (fderiv ℝ g (φ z) : E →ₗ[ℝ] ℂ) :=
    heq ▸ LinearMap.mem_range_self _ v
  rw [heq]
  exact hzinv hz _ hv

/-- The kernel of a real-linear map from a four-dimensional space onto `ℂ` is a plane. -/
private theorem finrank_ker_eq_finrank_complex (hE : finrank ℝ E = 4) {L : E →ₗ[ℝ] ℂ}
    (hL : Surjective L) : finrank ℝ (LinearMap.ker L) = finrank ℝ ℂ := by
  have := Module.finite_of_finrank_eq_succ hE
  rw [LinearMap.finrank_ker_eq_sub_of_surjective L hL, hE, finrank_real_complex]

/-- A regular level set of codimension two in a four-dimensional space is parametrized by `ℂ`: this
is the inverse of the chart `TauCeti.levelSetChart`, with the kernel of `dg_p` identified with
`ℂ`. -/
private theorem exists_parametrization_preimage_zero (hE : finrank ℝ E = 4) {n : ℕ∞ω} (hn : n ≠ 0)
    {g : E → ℂ} {p : E} (hg : ContDiffAt ℝ n g p) (hgp : g p = 0)
    (hsurj : Surjective (fderiv ℝ g p)) :
    ∃ (φ : ℂ → E) (ψ : E → ℂ) (V : Set E), IsOpen V ∧ φ 0 = p ∧ ContDiffAt ℝ n φ 0 ∧
      Injective (fderiv ℝ φ 0) ∧ ContinuousOn ψ V ∧ (∀ x ∈ V, g x = 0 → φ (ψ x) = x) ∧
      ∀ᶠ z in 𝓝 0, φ z ∈ V ∧ g (φ z) = 0 ∧ ψ (φ z) = z ∧
        LinearMap.range (fderiv ℝ φ z : ℂ →ₗ[ℝ] E) =
          LinearMap.ker (fderiv ℝ g (φ z) : E →ₗ[ℝ] ℂ) := by
  have := Module.finite_of_finrank_eq_succ hE
  have hd := hg.hasStrictFDerivAt_fderiv hn
  have hr := LinearMap.range_eq_top.2 hsurj
  have hK := Submodule.ClosedComplemented.of_finiteDimensional (fderiv ℝ g p).ker
  -- The chart `Φ` of the zero set, `x ↦ P (x - p)` for a projection `P` onto the kernel of `dg_p`.
  set Φ := levelSetChart hd hr hK hgp
  set P := Classical.choose hK
  set V := (hd.implicitToOpenPartialHomeomorphOfComplemented g _ hr hK).source
  have hΦ (x : {x | g x = 0}) : Φ x = P (x - p) := levelSetChart_apply hd hr hK hgp x
  have hsrc (x : {x | g x = 0}) : x ∈ Φ.source ↔ (x : E) ∈ V := by
    rw [levelSetChart_source, mem_preimage]
  set φ : (fderiv ℝ g p).ker → E := fun k ↦ Φ.symm k
  have hφ : ContDiffAt ℝ n φ 0 := contDiffAt_coe_levelSetChart_symm hd hg hr hK hgp
  have hinj : Injective (fderiv ℝ φ 0) := by
    rw [(hasStrictFDerivAt_coe_levelSetChart_symm hd hr hK hgp).hasFDerivAt.fderiv]
    exact Subtype.val_injective
  have hφψ (x : E) (hx : x ∈ V) (hgx : g x = 0) : φ (P (x - p)) = x := by
    have h := Φ.left_inv ((hsrc ⟨x, hgx⟩).2 hx)
    rw [hΦ] at h
    exact congrArg Subtype.val h
  -- Near the chart origin the tangent plane `range dφ` is `ker dg`, by `TauCeti.levelSetChart`.
  have hφt : Tendsto φ (𝓝 0) (𝓝 p) := by
    simpa [φ, Φ] using hφ.continuousAt.tendsto
  have hev : ∀ᶠ k in 𝓝 0, φ k ∈ V ∧ g (φ k) = 0 ∧ P (φ k - p) = k ∧
      LinearMap.range (fderiv ℝ φ k : (fderiv ℝ g p).ker →ₗ[ℝ] E) =
        LinearMap.ker (fderiv ℝ g (φ k) : E →ₗ[ℝ] ℂ) := by
    filter_upwards [Φ.open_target.mem_nhds (mem_levelSetChart_target hd hr hK hgp),
      hφt.eventually ((hd.isOpen_implicitCoordSource hr hK).mem_nhds
        (hd.mem_implicitCoordSource hr hK)),
      hφt.eventually ((hg.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)).eventually (by simp))]
      with k hk hkV hkg
    exact ⟨(hsrc _).1 (Φ.map_target hk), (Φ.symm k).property, by rw [← hΦ, Φ.right_inv hk],
      range_fderiv_coe_levelSetChart_symm_of_mem hd hr hK hgp hk hkV
        (hkg.differentiableAt one_ne_zero).hasFDerivAt⟩
  set ι : ℂ ≃L[ℝ] (fderiv ℝ g p).ker := .ofFinrankEq (finrank_ker_eq_finrank_complex hE hsurj).symm
  have hι : Tendsto ι (𝓝 0) (𝓝 0) := ι.continuous.tendsto' 0 0 (map_zero ι)
  refine ⟨φ ∘ ι, fun x ↦ ι.symm (P (x - p)), V, OpenPartialHomeomorph.open_source _,
    by simp [φ, Φ], ContDiffAt.comp (0 : ℂ) (by rwa [map_zero]) ι.contDiff.contDiffAt, ?_,
    Continuous.continuousOn (by fun_prop), fun x hx hgx ↦ by
      simp only [comp_apply, ι.apply_symm_apply, hφψ x hx hgx],
    (hι.eventually hev).mono fun z hz ↦ ⟨hz.1, hz.2.1, by simp [hz.2.2.1], by
      rw [comp_apply, ← hz.2.2.2, ι.comp_right_fderiv]
      exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 ι.surjective)⟩⟩
  rw [ι.comp_right_fderiv, map_zero]
  exact hinj.comp ι.injective

/-- **A level set with `J`-complex tangent planes is a `J`-holomorphic curve.** Let `E` be a real
normed space of dimension `4`, let `J` be a field of endomorphisms of class `C^(k+1)` near `p` with
`J² = -1`, and let `g : E → ℂ` be of class `C^(k+2)` near its zero `p`, with surjective derivative
at `p`. Suppose that at the zeros `x` of `g` near `p` the tangent plane `ker dg_x` is mapped to
itself by `J x`. Then in every neighbourhood `s` of `p` there is an open set `V` such that
`V ∩ g⁻¹(0)` is the image of the unit disc under a `C^(k+1)` embedding `u` with `u 0 = p`, immersive
and solving the Cauchy–Riemann equation `du_z (i v) = J (u z) (du_z v)`. -/
theorem exists_isEmbedding_image_ball_eq_inter_preimage_zero
    (hE : finrank ℝ E = 4) (k : ℕ) {g : E → ℂ} {p : E} (hg : ContDiffAt ℝ (k + 2 : ℕ) g p)
    (hgp : g p = 0) (hsurj : Surjective (fderiv ℝ g p)) (hJ : ContDiffAt ℝ (k + 1 : ℕ) J p)
    (hJJ : ∀ᶠ x in 𝓝 p, ∀ v, J x (J x v) = -v)
    (hinv : ∀ᶠ x in 𝓝 p, g x = 0 → ∀ v, fderiv ℝ g x v = 0 → fderiv ℝ g x (J x v) = 0)
    {s : Set E} (hs : s ∈ 𝓝 p) :
    ∃ (u : ℂ → E) (V : Set E), IsOpen V ∧ V ⊆ s ∧ u 0 = p ∧
      ContDiffOn ℝ (k + 1 : ℕ) u (ball 0 1) ∧ IsEmbedding (fun z : ball (0 : ℂ) 1 ↦ u z) ∧
      u '' ball 0 1 = V ∩ g ⁻¹' {0} ∧ ∀ z ∈ ball (0 : ℂ) 1, Injective (fderiv ℝ u z) ∧
        ∀ v, fderiv ℝ u z (I * v) = J (u z) (fderiv ℝ u z v) := by
  have hn : ((k + 2 : ℕ) : ℕ∞ω) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero (k + 1))
  obtain ⟨φ, ψ, V₀, hV₀, hφ0, hφ, hinj, hψ, hφψ, hev⟩ :=
    exists_parametrization_preimage_zero hE hn hg hgp hsurj
  have hφt : Tendsto φ (𝓝 0) (𝓝 p) := hφ0 ▸ hφ.continuousAt
  obtain ⟨e, he0, hes, het, hu, hCR⟩ := exists_openPartialHomeomorph_target_eq_ball k hφ
    hinj (hφ0.symm ▸ hJ) (hφt.eventually hJJ)
    (eventually_apply_fderiv_mem_range hinv hφt (hev.mono fun z hz ↦ ⟨hz.2.1, hz.2.2.2⟩))
    (inter_mem hev (hφt.eventually (interior_mem_nhds.2 hs)))
  -- The piece of the zero set covered by the disc is cut out by the coordinate `ψ`.
  set V := (V₀ ∩ interior s) ∩ ψ ⁻¹' e.source
  have hVo : IsOpen V := (hψ.mono inter_subset_left).isOpen_inter_preimage
    (hV₀.inter isOpen_interior) e.open_source
  have hmem (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      φ (e.symm z) ∈ V ∧ g (φ (e.symm z)) = 0 ∧ e (ψ (φ (e.symm z))) = z := by
    rw [← het] at hz
    have hsrc := e.map_target hz
    obtain ⟨⟨h1, h2, h3, -⟩, h4⟩ := hes hsrc
    exact ⟨⟨⟨h1, h4⟩, by rwa [mem_preimage, h3]⟩, h2, by rw [h3, e.right_inv hz]⟩
  refine ⟨φ ∘ e.symm, V, hVo, fun x hx ↦ interior_subset hx.1.2, by simp [he0, hφ0], hu, ?_, ?_,
    hCR⟩
  · -- The continuous map `e ∘ ψ` on `V` is a left inverse.
    have hψV : ContinuousOn (fun x ↦ e (ψ x)) V :=
      e.continuousOn.comp (hψ.mono fun x hx ↦ hx.1.1) fun x hx ↦ hx.2
    refine isEmbedding_domRestrict_of_comp hu.continuousOn (fun z hz ↦ (hmem z hz).1) hψV ?_
    have hval : (ball (0 : ℂ) 1).domRestrict ((fun x ↦ e (ψ x)) ∘ φ ∘ e.symm) = Subtype.val :=
      funext fun z ↦ (hmem z z.property).2.2
    exact hval ▸ .subtypeVal
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨(hmem z hz).1, (hmem z hz).2.1⟩
    · rintro ⟨⟨⟨hx0, -⟩, hxs⟩, hgx⟩
      exact ⟨e (ψ x), het ▸ e.map_source hxs, by simp [e.left_inv hxs, hφψ x hx0 hgx]⟩

end LevelSet

end TauCeti
