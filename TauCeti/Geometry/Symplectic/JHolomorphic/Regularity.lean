/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Rigidity
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap
import TauCeti.Geometry.Symplectic.Complex.Line
import TauCeti.Geometry.Symplectic.AlmostComplex.Topology

/-!
# Regularity of `C¹` pseudoholomorphic maps from the plane into a vector space

Let `V` be a finite-dimensional real normed space and `J : V → AlmostComplexStructure V` an almost
complex structure on `V` that is of class `C^ℓ` as a map into `V →L[ℝ] V` on an open set `W`. A
map `u : ℝ × ℝ → V` of class `C¹` on an open set `U`, with values in `W`, that solves the
Cauchy–Riemann equation `∂ₜu = J(u) ∂ₛu` on `U`, is of class `C^ℓ` on `U`
(`TauCeti.contDiffOn_of_isComplexLinearMap_fderiv`). In the complex coordinate
`Complex.equivRealProdCLM` the equation is `∂ₜu = J(u) ∂ₛu` for a map `u : ℂ → V`, which only
needs `J(u)² = -1` along the image (`TauCeti.contDiffOn_of_fderiv_apply_I_eq`). Then it is
`∂ₛu + J(u) ∂ₜu = 0`, so the classical solution is a weak one
(`TauCeti.isWeakCauchyRiemannOn_of_contDiffOn`), and interior elliptic bootstrapping
(`TauCeti.contDiffOn_of_isWeakCauchyRiemannOn`) gives the regularity. For a structure depending only
on the target, the bootstrapping applies to any weak solution along whose image `J² = -1`
(`TauCeti.contDiffOn_of_isWeakCauchyRiemannOn_of_sq_eq_neg_one`). These two statements about maps
`ℂ → V` live with the bootstrapping in `TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap`. The
version for germs of maps `ℂ → V` at a point is
`TauCeti.contDiffAt_of_eventually_fderiv_one_add_apply_fderiv_I_eq_zero`.
The joint regularity in the parameter and the point of families of such maps
(`TauCeti.contDiffOn_uncurry_of_fderiv_apply_I_eq`) is in
`TauCeti.Analysis.Complex.CauchyRiemann.ParameterRegularity`.

Limits of rescaled solutions of the Floer equation, the bubbles of Gromov–Floer compactness, are
`C¹` solutions of this equation for the structure frozen at the bubbling point, and their area is
finite. The finite-energy rigidity theorem for planes in a symplectic vector space,
`TauCeti.SymplecticForm.exists_eq_const_of_isComplexLinearMap_of_integrable_norm_fderiv_sq`, needs
`C²` maps, since it rests on Stokes' formula. With a `C²` structure, regularity removes this
assumption: a `C¹` pseudoholomorphic plane of finite energy, for a structure which is `C²` near its
image and tamed by `ω` along it, is constant
(`TauCeti.SymplecticForm.exists_eq_const_of_isComplexLinearMap_of_contDiff_one`). For a plane with
values in a compact set along which the structure is tamed, finite area is enough
(`TauCeti.SymplecticForm.exists_eq_const_of_isComplexLinearMap_of_lintegral_ne_top`).

This file also provides the corresponding `TauCeti.IsJHolomorphicOn.contDiffOn` and
`TauCeti.IsJHolomorphic.contDiff` corollaries for maps `u : ℂ → V` holomorphic with respect to the
standard complex structure `AlmostComplexStructure.ofComplexModule ℂ`. The manifold-level
smoothness corollaries for `TauCeti.IsPseudoholomorphicOn` and `TauCeti.IsPseudoholomorphic` live
in `TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.Regularity`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Appendix B.4
  (Theorem B.4.1 and Remark B.4.3, elliptic bootstrapping) and Section 4.5 (finite-energy planes).
-/

public section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped Topology

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Regularity of `C¹` pseudoholomorphic maps at a point.** Let `J` be a field of endomorphisms of
`V` which is `C^ℓ` at `u z₀`, with `J(x)² = -1` for `x` near `u z₀`. If `u : ℂ → V` is `C¹` at `z₀`
and solves `∂ₛu + J(u) ∂ₜu = 0` near `z₀`, then `u` is `C^ℓ` at `z₀`. -/
theorem contDiffAt_of_eventually_fderiv_one_add_apply_fderiv_I_eq_zero {J : V → V →L[ℝ] V}
    {u : ℂ → V} {z₀ : ℂ} {ℓ : ℕ∞} (hJ : ContDiffAt ℝ ℓ J (u z₀))
    (hJJ : ∀ᶠ x in 𝓝 (u z₀), ∀ v, J x (J x v) = -v) (hu : ContDiffAt ℝ 1 u z₀)
    (hCR : ∀ᶠ z in 𝓝 z₀, fderiv ℝ u z 1 + J (u z) (fderiv ℝ u z I) = 0) :
    ContDiffAt ℝ ℓ u z₀ := by
  refine contDiffWithinAt_univ.1 (contDiffWithinAt_iff_forall_nat_le.2 fun m hm ↦
    contDiffWithinAt_univ.2 ?_)
  have hJm : ContDiffAt ℝ m J (u z₀) := hJ.of_le (mod_cast hm)
  obtain ⟨W, hW, hWo, h0W⟩ := _root_.eventually_nhds_iff.1 ((hJm.eventually (by simp)).and hJJ)
  obtain ⟨Ω, hΩ, hΩo, h0Ω⟩ := _root_.eventually_nhds_iff.1 ((hu.eventually (by simp)).and
    (hCR.and (hu.continuousAt.eventually_mem (hWo.mem_nhds h0W))))
  refine (contDiffOn_of_fderiv_apply_I_eq (ℓ := m) hΩo hWo
    (fun x hx ↦ (hW x hx).1.contDiffWithinAt) (fun z hz ↦ (hΩ z hz).1.contDiffWithinAt)
    (fun z hz ↦ (hΩ z hz).2.2) (fun z hz ↦ (hW _ (hΩ z hz).2.2).2)
    fun z hz ↦ ?_).contDiffAt (hΩo.mem_nhds h0Ω)
  rw [eq_neg_of_add_eq_zero_left (hΩ z hz).2.1, map_neg, (hW _ (hΩ z hz).2.2).2, neg_neg]

/-- **Regularity of `C¹` pseudoholomorphic maps of the plane.** Let `J` be an almost complex
structure on `V` which is `C^ℓ` on an open set `W`, as a map into `V →L[ℝ] V`. A map `u` of class
`C¹` on an open set `U ⊆ ℝ × ℝ`, with values in `W`, solving the Cauchy–Riemann equation
`∂ₜu = J(u) ∂ₛu` on `U` is of class `C^ℓ` on `U`. -/
theorem contDiffOn_of_isComplexLinearMap_fderiv {J : V → AlmostComplexStructure V}
    {U : Set (ℝ × ℝ)} {W : Set V} {u : ℝ × ℝ → V} {ℓ : ℕ∞} (hU : IsOpen U) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ ℓ (fun x ↦ (J x).toLinearMap.toContinuousLinearMap) W)
    (hu : ContDiffOn ℝ 1 u U) (huW : MapsTo u U W)
    (hCR : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (u z))
      (fderiv ℝ u z : ℝ × ℝ →ₗ[ℝ] V)) :
    ContDiffOn ℝ ℓ u U := by
  set Ω : Set ℂ := equivRealProdCLM ⁻¹' U
  have heΩ : MapsTo equivRealProdCLM Ω U := fun y hy ↦ hy
  -- In the complex coordinate the equation reads `∂ₜu = J(u) ∂ₛu`.
  have hc : ContDiffOn ℝ ℓ (u ∘ equivRealProdCLM) Ω := by
    refine contDiffOn_of_fderiv_apply_I_eq (hU.preimage equivRealProdCLM.continuous) hW hJ
      (hu.comp equivRealProdCLM.contDiff.contDiffOn heΩ) (huW.comp heΩ)
      (fun y _ v ↦ by simp) fun y hy ↦ ?_
    have h := (hCR _ (heΩ hy)).apply_stdComplexLineImag
    simp only [ContinuousLinearMap.coe_coe] at h
    rw [fderiv_comp_equivRealProdCLM_one, fderiv_comp_equivRealProdCLM_I, h]
    simp
  have hsymm : MapsTo equivRealProdCLM.symm U Ω := fun z hz ↦ by simpa [Ω] using hz
  simpa [Function.comp_def] using hc.comp equivRealProdCLM.symm.contDiff.contDiffOn hsymm

/-- **Local `C^n` regularity of `C¹` `J`-holomorphic maps on planar open sets.** Let `V` be a
finite-dimensional real normed space, let `W ⊆ V` be an open set on which
`x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap` is `C^n`, and let `u : ℂ → V` be a `C¹` map
on an open set `s ⊆ ℂ` mapping `s` into `W` and satisfying
`IsJHolomorphicOn (fun _ => AlmostComplexStructure.ofComplexModule ℂ) J u s`. Then `u` is `C^n` on
`s` (McDuff–Salamon, Theorem B.4.1 and Remark B.4.3). -/
theorem IsJHolomorphicOn.contDiffOn {n : ℕ∞} {s : Set ℂ} {W : Set V}
    {J : V → AlmostComplexStructure V} {u : ℂ → V}
    (h : IsJHolomorphicOn (fun _ => AlmostComplexStructure.ofComplexModule ℂ) J u s)
    (hs : IsOpen s) (hW : IsOpen W)
    (hJ : ContDiffOn ℝ n (fun x => LinearMap.toContinuousLinearMap (J x).toLinearMap) W)
    (hu : ContDiffOn ℝ 1 u s) (huW : MapsTo u s W) :
    ContDiffOn ℝ n u s := by
  let U : Set (ℝ × ℝ) := equivRealProdCLM.symm ⁻¹' s
  have hU : IsOpen U := hs.preimage equivRealProdCLM.symm.continuous
  have hCR : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J ((u ∘ equivRealProdCLM.symm) z))
      (fderiv ℝ (u ∘ equivRealProdCLM.symm) z : ℝ × ℝ →ₗ[ℝ] V) := by
    intro z hz
    have hz_hol := (h.isJHolomorphicWithinAt hz).isJHolomorphicAt_of_mem_nhds (hs.mem_nhds hz)
    have hf : HasFDerivAt (u ∘ equivRealProdCLM.symm)
        ((fderiv ℝ u (equivRealProdCLM.symm z)).comp equivRealProdCLM.symm.toContinuousLinearMap)
        z :=
      hz_hol.differentiableAt.hasFDerivAt.comp z equivRealProdCLM.symm.hasFDerivAt
    rw [hf.fderiv]
    exact hz_hol.fderiv_isComplexLinear.comp isComplexLinearMap_equivRealProdCLM_symm
  have hc : ContDiffOn ℝ n (u ∘ equivRealProdCLM.symm) U :=
    contDiffOn_of_isComplexLinearMap_fderiv hU hW hJ
      (hu.comp equivRealProdCLM.symm.contDiff.contDiffOn (mapsTo_preimage _ s))
      (huW.comp (mapsTo_preimage _ s)) hCR
  exact (hc.comp equivRealProdCLM.contDiff.contDiffOn
    (fun z hz => by dsimp [U]; rwa [mem_preimage, equivRealProdCLM.symm_apply_apply])).congr
    fun z _ => by dsimp [Function.comp_def]; rw [equivRealProdCLM.symm_apply_apply]

/-- **Global `C^n` regularity of `C¹` `J`-holomorphic maps from `ℂ`.** If `V` is a
finite-dimensional real normed space, `x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap` is
`C^n`, and `u : ℂ → V` is `C¹` and holomorphic from the standard complex structure
`AlmostComplexStructure.ofComplexModule ℂ` on `ℂ` to `J`, then `u` is `C^n`. -/
theorem IsJHolomorphic.contDiff {n : ℕ∞}
    {J : V → AlmostComplexStructure V} {u : ℂ → V}
    (h : IsJHolomorphic (fun _ => AlmostComplexStructure.ofComplexModule ℂ) J u)
    (hJ : ContDiff ℝ n (fun x => LinearMap.toContinuousLinearMap (J x).toLinearMap))
    (hu : ContDiff ℝ 1 u) :
    ContDiff ℝ n u :=
  contDiffOn_univ.1 <| (h.isJHolomorphicOn univ).contDiffOn isOpen_univ isOpen_univ
    hJ.contDiffOn hu.contDiffOn (mapsTo_univ u univ)

namespace SymplecticForm

/-- **Finite-energy `C¹` pseudoholomorphic planes in a symplectic vector space are constant.** Let
`J` be an almost complex structure on `V` which is `C²` on an open set `W`, as a map into
`V →L[ℝ] V`, and let `u : ℝ × ℝ → V` be a `C¹` solution of the Cauchy–Riemann equation
`∂ₜu = J(u) ∂ₛu` with values in `W` and with `J(u z)` tamed by `ω` at every point. If `‖du‖²` is
integrable over the plane, then `u` is constant. -/
theorem exists_eq_const_of_isComplexLinearMap_of_contDiff_one (ω : SymplecticForm V)
    {J : V → AlmostComplexStructure V} {W : Set V} {u : ℝ × ℝ → V} (hW : IsOpen W)
    (hJ : ContDiffOn ℝ 2 (fun x ↦ (J x).toLinearMap.toContinuousLinearMap) W)
    (hu : ContDiff ℝ 1 u) (huW : ∀ z, u z ∈ W) (htame : ∀ z, ω.Tames (J (u z)))
    (hCR : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (u z))
      (fderiv ℝ u z : ℝ × ℝ →ₗ[ℝ] V))
    (henergy : Integrable fun z ↦ ‖fderiv ℝ u z‖ ^ 2) :
    ∃ c, u = fun _ ↦ c := by
  have hu2 : ContDiff ℝ 2 u := contDiffOn_univ.1 <|
    contDiffOn_of_isComplexLinearMap_fderiv (ℓ := 2) isOpen_univ hW hJ hu.contDiffOn
      (fun z _ ↦ huW z) fun z _ ↦ hCR z
  exact ω.exists_eq_const_of_isComplexLinearMap_of_integrable_norm_fderiv_sq hu2 htame hCR
    henergy

/-- **Finite-area pseudoholomorphic planes in a compact set of a symplectic vector space are
constant.** Let `J₀` be a `C²` almost complex structure on `V` tamed by `ω` on the compact set `K`,
and let `v` be a `C¹` solution of the Cauchy–Riemann equation `∂ₜv = J₀(v) ∂ₛv` on the plane with
values in `K`. If its area `∫ ω(∂ₛv, ∂ₜv)` is finite, then `v` is constant. -/
theorem exists_eq_const_of_isComplexLinearMap_of_lintegral_ne_top (ω : SymplecticForm V)
    {K : Set V} (hK : IsCompact K) {J₀ : V → AlmostComplexStructure V}
    (hJ₀ : ContDiff ℝ 2 fun x ↦ (J₀ x).toLinearMap.toContinuousLinearMap)
    (htame : ∀ x ∈ K, ω.Tames (J₀ x)) {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v) (hvK : ∀ w, v w ∈ K)
    (hCR : ∀ w, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀ (v w))
      (fderiv ℝ v w : ℝ × ℝ →ₗ[ℝ] V))
    (hA : ∫⁻ w, ENNReal.ofReal
      (ω (fderiv ℝ v w stdComplexLineReal) (fderiv ℝ v w stdComplexLineImag)) ≠ ⊤) :
    ∃ a, v = fun _ ↦ a := by
  -- Tameness on `K` bounds `‖dv‖²` by a multiple of the area density, so `‖dv‖²` is integrable.
  obtain ⟨c, hc, _, -, hJc⟩ := ω.exists_pos_forall_mul_norm_sq_le_associatedBilinForm hK
    hJ₀.continuous.continuousOn htame
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hJ₀.continuous.continuousOn
  have hpt (w : ℝ × ℝ) : ENNReal.ofReal (‖fderiv ℝ v w‖ ^ 2) ≤ ENNReal.ofReal ((1 + M) ^ 2 / c) *
      ENNReal.ofReal (ω (fderiv ℝ v w stdComplexLineReal) (fderiv ℝ v w stdComplexLineImag)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
    exact ω.mul_opNorm_sq_le_of_isComplexLinearMap hc
      (fun a ↦ by simpa using (hJc _ (hvK w) a).1)
      (fun a ↦ ContinuousLinearMap.le_of_opNorm_le _ (hM _ (hvK w)) a) (hCR w)
  have hint : Integrable fun w ↦ ‖fderiv ℝ v w‖ ^ 2 := by
    refine ⟨((hv.continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall fun w ↦ by positivity)).2 ?_⟩
    refine (lintegral_mono hpt).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA.lt_top
  exact ω.exists_eq_const_of_isComplexLinearMap_of_contDiff_one isOpen_univ
    hJ₀.contDiffOn hv (fun _ ↦ mem_univ _) (fun w ↦ htame _ (hvK w)) hCR hint

end SymplecticForm

end TauCeti
