/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Beltrami.Isothermal
import TauCeti.Analysis.Normed.Module.ContinuousInverse

/-!
# Surfaces with `J`-invariant tangent planes are images of `J`-holomorphic curves

Let `J` be a field of endomorphisms of a real normed space `E` with `J² = -1`, for instance an
almost complex structure read in a chart, and let `φ : ℂ → E` be an immersion near `c` whose
tangent planes are `J`-invariant: `J (φ z)` maps the range of `dφ_z` into itself. This file shows
that, near `c`, the surface `φ` is the image of a `J`-holomorphic curve: there is a chart `e` of
`ℂ` at `c` such that `u = φ ∘ e⁻¹` is an immersion solving the Cauchy–Riemann equation

`du_w (i v) = J (u w) (du_w v)`

(`TauCeti.exists_openPartialHomeomorph_fderiv_comp_symm_I_mul`). It needs `φ` of class `C²` at `c`
and `J` of class `C¹` at `φ c`, and then `e`, `e⁻¹` and `u` are `C¹`. If `φ` and `J` are smooth
near `c` and `φ c`, then `e`, `e⁻¹` and `u` are smooth
(`TauCeti.exists_openPartialHomeomorph_fderiv_comp_symm_I_mul_of_contDiffAt_infty`).

This is the step of the local regularity of pseudoholomorphic curves that turns a surface with
`J`-complex tangent planes into a `J`-holomorphic parametrization, as in the reconstruction of a
pseudoholomorphic curve from its tangent data in Taubes's analysis of the large-parameter limits of
the Seiberg–Witten equations.

**The induced structure.** Since the tangent planes are `J`-invariant and `dφ_z` is injective,
there is a unique endomorphism `j z` of the parameter space with `dφ_z ∘ j z = J (φ z) ∘ dφ_z`, and
`j z ∘ j z = -1`. With a continuous left inverse `P` of `dφ_c`, it is
`j z = (P ∘ dφ_z)⁻¹ ∘ P ∘ J (φ z) ∘ dφ_z` near `c`, so it is as regular as `dφ` and `J ∘ φ`
(`TauCeti.exists_contDiffAt_fderiv_apply_eq_apply_fderiv`).

**The isothermal chart.** The planar field `j` has an isothermal chart `e` at `c`, in which it is
multiplication by `i` (`TauCeti.Beltrami.exists_isothermal_chart_of_contDiffAt_of_sq_eq_neg_one`),
smooth with smooth inverse when `j` is smooth
(`TauCeti.Beltrami.contDiffOn_infty_and_symm_of_contDiffOn_field`). Writing `v = de_z v'`, the
chain rule `dφ_z = du_(e z) ∘ de_z` gives
`du (i v) = du (de_z (j z v')) = dφ_z (j z v') = J (φ z) (dφ_z v') = J (u (e z)) (du v)`.

## Main results

* `TauCeti.exists_contDiffAt_fderiv_apply_eq_apply_fderiv`: the structure induced on the parameter
  space of an immersion with `J`-invariant tangent planes.
* `TauCeti.exists_openPartialHomeomorph_fderiv_comp_symm_I_mul`: a `C²` immersion with
  `J`-invariant tangent planes is, near each point, a `C¹` reparametrization of a `C¹`
  `J`-holomorphic immersion.
* `TauCeti.exists_openPartialHomeomorph_fderiv_comp_symm_I_mul_of_contDiffAt_infty`: the same with
  smooth reparametrization and smooth `J`-holomorphic immersion, when `φ` and `J` are smooth.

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
  -- `A z = P ∘ dφ_z` is the identity at `c`, hence invertible near `c`.
  let A : U → U →L[ℝ] U := fun z ↦ P ∘L fderiv ℝ φ z
  have hAc : A c = 1 := ContinuousLinearMap.ext fun v ↦ hP v
  have hdφ : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ m (fderiv ℝ φ) z :=
    hφ.mono fun z hz ↦ hz.fderiv_right hmn
  have hunit : ∀ᶠ z in 𝓝 c, IsUnit (A z) :=
    (continuousAt_const.clm_comp hdφ.self_of_nhds.continuousAt).eventually
      (Units.isOpen.mem_nhds (show IsUnit (A c) by rw [hAc]; exact isUnit_one))
  refine ⟨fun z ↦ Ring.inverse (A z) * (P ∘L (J (φ z) ∘L fderiv ℝ φ z)), ?_⟩
  filter_upwards [hφ, hJ, hJJ, hinv, hunit, hdφ] with z hφz hJz hJJz hinvz hu hdφz
  -- `(P ∘ dφ_z)⁻¹ ∘ P` is a left inverse of `dφ_z`.
  have hleft : Function.LeftInverse (fun x ↦ Ring.inverse (A z) (P x)) (fderiv ℝ φ z) := fun v ↦ by
    simpa [A] using congrArg (fun T : U →L[ℝ] U ↦ T v) (Ring.inverse_mul_cancel _ hu)
  have hj (v : U) : fderiv ℝ φ z (Ring.inverse (A z) (P (J (φ z) (fderiv ℝ φ z v)))) =
      J (φ z) (fderiv ℝ φ z v) := by
    obtain ⟨w, hw⟩ := hinvz v
    rw [ContinuousLinearMap.coe_coe] at hw
    rw [← hw]
    exact congrArg _ (hleft w)
  refine ⟨?_, hleft.injective, fun v ↦ by simpa using hj v, fun v ↦ hleft.injective ?_⟩
  · have hinvA : ContDiffAt ℝ m (fun z ↦ Ring.inverse (A z)) z := by
      have h := contDiffAt_ringInverse ℝ (n := m) hu.unit
      rw [hu.unit_spec] at h
      exact h.comp z (contDiffAt_const.clm_comp hdφz)
    exact hinvA.mul (contDiffAt_const.clm_comp
      ((hJz.comp z (hφz.of_le (le_self_add.trans hmn))).clm_comp hdφz))
  · simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, map_neg]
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
  have hsurj (v : ℂ) : fderiv ℝ e (e.symm w) (fderiv ℝ e.symm w v) = v := by
    have hloc : e ∘ e.symm =ᶠ[𝓝 w] id := by
      filter_upwards [e.open_target.mem_nhds hw] with y hy
      simp [e.right_inv hy]
    have h : fderiv ℝ (e ∘ e.symm) w = fderiv ℝ id w := hloc.fderiv_eq
    rw [fderiv_comp _ he hes, fderiv_id] at h
    simpa using congrArg (fun T : ℂ →L[ℝ] ℂ ↦ T v) h
  refine ⟨fun v v' h ↦ ?_, fun v ↦ ?_⟩
  · rw [← hsurj v, ← hsurj v', ← hchain, ← hchain] at h
    rw [← hsurj v, ← hsurj v', hinj h]
  · rw [← hsurj v, ← hej, ← hchain, hφj, hchain]

/-- The assembly of the two main results: an isothermal chart of the induced structure, cut down
into `s` and to where the induced structure is defined, reparametrizes `φ` as an immersion solving
the Cauchy–Riemann equation. -/
private theorem exists_openPartialHomeomorph_of_fderiv_apply_eq {φ : ℂ → E} {c : ℂ}
    {j : ℂ → ℂ →L[ℝ] ℂ} (hjc : ContDiffAt ℝ 1 j c)
    (hj : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ 1 φ z ∧ Function.Injective (fderiv ℝ φ z) ∧
      (∀ v, fderiv ℝ φ z (j z v) = J (φ z) (fderiv ℝ φ z v)) ∧ ∀ v, j z (j z v) = -v)
    {s : Set ℂ} (hs : s ∈ 𝓝 c) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, c ∈ e.source ∧ e.source ⊆ s ∧
      ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target ∧
      (∀ z ∈ e.source, ∀ v, fderiv ℝ e z (j z v) = I * fderiv ℝ e z v) ∧
      ContDiffOn ℝ 1 (φ ∘ e.symm) e.target ∧ ∀ w ∈ e.target,
        Function.Injective (fderiv ℝ (φ ∘ e.symm) w) ∧
        ∀ v, fderiv ℝ (φ ∘ e.symm) w (I * v) = J (φ (e.symm w)) (fderiv ℝ (φ ∘ e.symm) w v) := by
  obtain ⟨e₀, hc, he, hes, hlin⟩ :=
    Beltrami.exists_isothermal_chart_of_contDiffAt_of_sq_eq_neg_one hjc
      (hj.mono fun z hz ↦ hz.2.2.2)
  obtain ⟨t, hts, ht, hct⟩ := mem_nhds_iff.1 (inter_mem hs hj)
  let e := e₀.restrOpen t ht
  have hsrc (z : ℂ) (hz : z ∈ e.source) : z ∈ e₀.source ∧ z ∈ t := hz
  -- Points of the target of `e` lie in the target of `e₀`, where `e₀⁻¹ = e⁻¹` is `C¹`.
  have htgt (w : ℂ) (hw : w ∈ e.target) : ContDiffAt ℝ 1 e.symm w := by
    have hz := hsrc _ (e.map_target hw)
    have hw₀ : w ∈ e₀.target := by
      have h := e₀.map_source hz.1
      rwa [show e₀ (e.symm w) = w from e.right_inv hw] at h
    exact hes w hw₀
  have hgood (w : ℂ) (hw : w ∈ e.target) := (hts (hsrc _ (e.map_target hw)).2).2
  refine ⟨e, ⟨hc, hct⟩, fun z hz ↦ (hts (hsrc z hz).2).1,
    fun z hz ↦ (he z (hsrc z hz).1).contDiffWithinAt, fun w hw ↦ (htgt w hw).contDiffWithinAt,
    fun z hz ↦ hlin z (hsrc z hz).1, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · exact ((hgood w hw).1.comp w (htgt w hw)).contDiffWithinAt
  · obtain ⟨hφ, hinj, hφj, -⟩ := hgood w hw
    exact fderiv_comp_symm_I_mul_of_fderiv_apply_eq hw (hφ.differentiableAt one_ne_zero)
      ((he _ (hsrc _ (e.map_target hw)).1).differentiableAt one_ne_zero)
      ((htgt w hw).differentiableAt one_ne_zero) hinj hφj
      (hlin _ (hsrc _ (e.map_target hw)).1)

/-- **A surface with `J`-invariant tangent planes is the image of a `J`-holomorphic curve.** Let
`φ : ℂ → E` be of class `C²` at `c` with injective derivative there, and let `J` be a field of
endomorphisms of `E`, of class `C¹` at `φ c`, with `J (φ z)² = -1` near `c`. If, for `z` near `c`,
`J (φ z)` maps the tangent plane `range dφ_z` into itself, then for every neighbourhood `s` of `c`
there is a `C¹` chart `e` of `ℂ` with `C¹` inverse, defined at `c` and on a subset of `s`, such that
`u = φ ∘ e⁻¹` is a `C¹` immersion solving the Cauchy–Riemann equation
`du_w (i v) = J (u w) (du_w v)` on the target of `e`. -/
theorem exists_openPartialHomeomorph_fderiv_comp_symm_I_mul {φ : ℂ → E} {c : ℂ}
    (hφ : ContDiffAt ℝ 2 φ c) (hinj : Function.Injective (fderiv ℝ φ c))
    (hJ : ContDiffAt ℝ 1 J (φ c)) (hJJ : ∀ᶠ z in 𝓝 c, ∀ v, J (φ z) (J (φ z) v) = -v)
    (hinv : ∀ᶠ z in 𝓝 c, ∀ v,
      J (φ z) (fderiv ℝ φ z v) ∈ LinearMap.range (fderiv ℝ φ z : ℂ →ₗ[ℝ] E))
    {s : Set ℂ} (hs : s ∈ 𝓝 c) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, c ∈ e.source ∧ e.source ⊆ s ∧
      ContDiffOn ℝ 1 e e.source ∧ ContDiffOn ℝ 1 e.symm e.target ∧
      ContDiffOn ℝ 1 (φ ∘ e.symm) e.target ∧ ∀ w ∈ e.target,
        Function.Injective (fderiv ℝ (φ ∘ e.symm) w) ∧
        ∀ v, fderiv ℝ (φ ∘ e.symm) w (I * v) = J (φ (e.symm w)) (fderiv ℝ (φ ∘ e.symm) w v) := by
  have hφ' : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ 2 φ z := hφ.eventually (by simp)
  obtain ⟨j, hj⟩ := exists_contDiffAt_fderiv_apply_eq_apply_fderiv hφ'
    (hφ.continuousAt.tendsto.eventually (hJ.eventually (by simp))) (by norm_num) hinj hJJ hinv
  obtain ⟨e, hc, hs, he, hes, -, hu, hCR⟩ := exists_openPartialHomeomorph_of_fderiv_apply_eq
    hj.self_of_nhds.1 ((hφ'.and hj).mono fun z hz ↦ ⟨hz.1.of_le one_le_two, hz.2.2⟩) hs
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
  obtain ⟨e, hc, hes, he, hes', hlin, -, hCR⟩ := exists_openPartialHomeomorph_of_fderiv_apply_eq
    (hj.self_of_nhds.1.of_le (by simp)) ((hφ.and hj).mono fun z hz ↦ ⟨hz.1.of_le (by simp), hz.2.2⟩)
    (inter_mem hs (hφ.and hj))
  obtain ⟨he', hes''⟩ := Beltrami.contDiffOn_infty_and_symm_of_contDiffOn_field
    (fun z hz ↦ ((hes hz).2.2.1).contDiffWithinAt) (fun z hz ↦ (hes hz).2.2.2.2.2) he hes' hlin
  refine ⟨e, hc, fun z hz ↦ (hes hz).1, he', hes'', fun w hw ↦ ?_, hCR⟩
  exact (((hes (e.map_target hw)).2.1).comp w
    (hes''.contDiffAt (e.open_target.mem_nhds hw))).contDiffWithinAt

end TauCeti
