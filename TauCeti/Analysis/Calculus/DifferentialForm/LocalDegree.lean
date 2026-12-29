/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.LinearAlgebra.Orientation.LinearMapSign
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Normed.Module.Orientation.LinearMapSign
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# The local degree formula for pullbacks of top forms

Let `G : V → W` be a map between real vector spaces of dimension `n`, and `z` a point of `W` with
finitely many preimages in a set `A`, at each of which `G` is `C¹` with invertible derivative. For
an `n`-form `ω` on `W` supported near `z`,

`∫_A G^* ω = (∑_{c ∈ A, G c = z} sign (dG_c)) ∫_W ω`,

where the signs compare the orientations used on `V` and `W`. The map need not be proper: it is
enough that the points of `A` with values near `z` are near the preimages of `z`. This is what
distinguishes the statement from the degree formula for proper maps of manifolds in
`TauCeti.Geometry.Manifold.Degree.Integral`. It is used to compute integrals over unstable
manifolds, which are not closed, by counting trajectories.

## Main results

* `TauCeti.exists_mem_nhds_setIntegral_compContinuousLinearMap_fderiv_eq`: the local degree
  formula.
-/

public section

open Function MeasureTheory Module Set Topology

namespace TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W] {n : ℕ}

omit [MeasurableSpace V] [BorelSpace V] in
/-- The sign of an automorphism of an oriented space times the absolute value of its determinant is
its determinant. -/
private theorem linearMapSign_orientation_mul_abs_det (b : Basis (Fin n) ℝ V) (L : V →ₗ[ℝ] V)
    (hL : Bijective L) :
    ((b.orientation.linearMapSign b.orientation L : ℤ) : ℝ) * |L.det| = L.det := by
  have : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  have hdet : L.det ≠ 0 := (LinearEquiv.ofBijective L hL).isUnit_det'.ne_zero
  have hcard : Fintype.card (Fin n) = finrank ℝ V := (finrank_eq_card_basis b).symm
  rw [Orientation.linearMapSign_of_bijective hL]
  have h := Orientation.map_eq_iff_det_pos b.orientation (LinearEquiv.ofBijective L hL) hcard
  have hL' : LinearMap.det ((LinearEquiv.ofBijective L hL : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) = L.det := by
    congr 1
  rw [hL'] at h
  split_ifs with h'
  · rw [abs_of_pos (h.1 h')]; simp
  · have : L.det < 0 := lt_of_le_of_ne (not_lt.1 fun h0 ↦ h' (h.2 h0)) hdet
    rw [abs_of_neg this]; simp

omit [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W] in
/-- The value of the pullback of a top form under an isomorphism `L : V → W`, in terms of the sign
of `L` and the determinant of `L` read in `V` through the isomorphism `C` matching the bases. -/
private theorem compContinuousLinearMap_apply_eq_linearMapSign_mul (b : Basis (Fin n) ℝ V)
    {b' : Basis (Fin n) ℝ W} (C : V ≃L[ℝ] W) (hCb : b.map C.toLinearEquiv = b') {L : V →L[ℝ] W}
    (hL : Bijective L) (α : W [⋀^Fin n]→L[ℝ] ℝ) :
    α.compContinuousLinearMap L b =
      (b.orientation.linearMapSign b'.orientation L.toLinearMap : ℝ) *
        (|((C.symm : W →L[ℝ] V) ∘L L).det| * α b') := by
  have hcard : Fintype.card (Fin n) = finrank ℝ W := (finrank_eq_card_basis b').symm
  have hb : Bijective ((C.symm : W →L[ℝ] V) ∘L L).toLinearMap := C.symm.bijective.comp hL
  have hs : b.orientation.linearMapSign b.orientation ((C.symm : W →L[ℝ] V) ∘L L).toLinearMap =
      b.orientation.linearMapSign b'.orientation L.toLinearMap := by
    have hC : b'.orientation.linearMapSign b.orientation (C.symm : W →L[ℝ] V).toLinearMap = 1 := by
      rw [Orientation.linearMapSign_eq_signBasis_mul_signBasis _ _ b' b fun i ↦ by simp [← hCb]]
      simp
    have h := Orientation.linearMapSign_comp (o := b.orientation) (o' := b'.orientation)
      (o'' := b.orientation) (L := L.toLinearMap) hcard
      (L' := (C.symm : W →L[ℝ] V).toLinearMap) C.symm.bijective
    rw [hC, mul_one] at h
    exact h
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply_basis_map _ b _ C, hCb,
    ← linearMapSign_orientation_mul_abs_det b _ hb, hs]
  simp only [mul_assoc]

/-- An isomorphism matching two bases preserves integrals. -/
private theorem integrable_comp_and_integral_comp_eq (b : Basis (Fin n) ℝ V)
    {b' : Basis (Fin n) ℝ W} (C : V ≃L[ℝ] W) (hCb : b.map C.toLinearEquiv = b') {h : W → ℝ}
    (hh : Integrable h b'.addHaar) :
    Integrable (h ∘ C) b.addHaar ∧ ∫ v, h (C v) ∂b.addHaar = ∫ w, h w ∂b'.addHaar := by
  have : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  have : FiniteDimensional ℝ W := b'.finiteDimensional_of_finite
  have hmap : b'.addHaar = b.addHaar.map C := by rw [← hCb]; exact (b.map_addHaar C).symm
  rw [hmap] at hh ⊢
  exact ⟨C.toHomeomorph.measurableEmbedding.integrable_map_iff.1 hh,
    (C.toHomeomorph.measurableEmbedding.integral_map h).symm⟩

omit [MeasurableSpace V] [BorelSpace V] [MeasurableSpace W] [BorelSpace W] in
/-- A `C¹` map with bijective derivative at `c` is injective, with image a neighbourhood of `G c`,
on some open neighbourhood of `c` inside any prescribed neighbourhood. -/
private theorem exists_isOpen_injOn_and_image_mem_nhds [CompleteSpace V] {G : V → W} {c : V}
    (hG : ContDiffAt ℝ 1 G c) {A : V ≃L[ℝ] W} (hA : HasFDerivAt G (A : V →L[ℝ] W) c) {O : Set V}
    (hO : O ∈ 𝓝 c) : ∃ P : Set V, IsOpen P ∧ c ∈ P ∧ P ⊆ O ∧ InjOn G P ∧ G '' P ∈ 𝓝 (G c) := by
  let e := hG.toOpenPartialHomeomorph G hA one_ne_zero
  have hec : c ∈ e.source := hG.mem_toOpenPartialHomeomorph_source hA one_ne_zero
  have heG : (e : V → W) = G := hG.toOpenPartialHomeomorph_coe hA one_ne_zero
  obtain ⟨P, hPsub, hP, hcP⟩ := mem_nhds_iff.1
    (Filter.inter_mem hO (e.open_source.mem_nhds hec))
  refine ⟨P, hP, hcP, fun v hv ↦ (hPsub hv).1, heG ▸ e.injOn.mono fun v hv ↦ (hPsub hv).2, ?_⟩
  have h := e.isOpen_image_of_subset_source hP fun v hv ↦ (hPsub hv).2
  rw [heG] at h
  exact h.mem_nhds (mem_image_of_mem _ hcP)

/-- **One sheet of the local degree formula.** Where the derivative of `G` is invertible, `G` is a
diffeomorphism of small neighbourhoods, and the change of variables formula computes the integral of
the pullback of a form supported in the image. -/
private theorem exists_isOpen_integrableOn_and_setIntegral_eq (b : Basis (Fin n) ℝ V)
    (b' : Basis (Fin n) ℝ W) {G : V → W} {c : V} (hG : ContDiffAt ℝ 1 G c)
    (hbij : Bijective (fderiv ℝ G c)) {O : Set V} (hO : O ∈ 𝓝 c) :
    ∃ P : Set V, IsOpen P ∧ c ∈ P ∧ P ⊆ O ∧ G '' P ∈ 𝓝 (G c) ∧
      ∀ ω : W → W [⋀^Fin n]→L[ℝ] ℝ, Integrable (fun w ↦ ω w b') b'.addHaar →
        support ω ⊆ G '' P →
        IntegrableOn (fun v ↦ (ω (G v)).compContinuousLinearMap (fderiv ℝ G v) b) P b.addHaar ∧
        ∫ v in P, (ω (G v)).compContinuousLinearMap (fderiv ℝ G v) b ∂b.addHaar =
          (b.orientation.linearMapSign b'.orientation (fderiv ℝ G c).toLinearMap : ℝ) *
            ∫ w, ω w b' ∂b'.addHaar := by
  have : FiniteDimensional ℝ V := b.finiteDimensional_of_finite
  have : FiniteDimensional ℝ W := b'.finiteDimensional_of_finite
  -- Read the target in `V` through the isomorphism `C` matching the bases.
  let C : V ≃L[ℝ] W := (b.equiv b' (.refl _)).toContinuousLinearEquiv
  have hCb : b.map C.toLinearEquiv = b' := Basis.eq_of_apply_eq fun i ↦ by simp [C]
  have hcard : Fintype.card (Fin n) = finrank ℝ V := (finrank_eq_card_basis b).symm
  let A : V ≃L[ℝ] W :=
    (LinearEquiv.ofBijective (fderiv ℝ G c).toLinearMap hbij).toContinuousLinearEquiv
  have hA : HasFDerivAt G (A : V →L[ℝ] W) c := by
    have h : (A : V →L[ℝ] W) = fderiv ℝ G c := ContinuousLinearMap.ext fun v ↦ rfl
    rw [h]
    exact (hG.differentiableAt one_ne_zero).hasFDerivAt
  -- Near `c` the derivative is bijective, with the same sign.
  have hsign := (hG.continuousAt_fderiv one_ne_zero).eventually
    (Orientation.eventually_bijective_and_linearMapSign_eq hcard b.orientation b'.orientation hbij)
  have hdiff : ∀ᶠ v in 𝓝 c, DifferentiableAt ℝ G v :=
    (hG.eventually (by simp)).mono fun v hv ↦ hv.differentiableAt one_ne_zero
  obtain ⟨P, hP, hcP, hPsub, hinj, himage⟩ := exists_isOpen_injOn_and_image_mem_nhds hG hA
    (Filter.inter_mem hO (Filter.inter_mem hsign hdiff))
  refine ⟨P, hP, hcP, fun v hv ↦ (hPsub hv).1, himage, fun ω hω hsupp ↦ ?_⟩
  -- The change of variables, for the map `C⁻¹ ∘ G` of `V`.
  set g : V → V := C.symm ∘ G
  have hgd (v : V) (hv : v ∈ P) :
      HasFDerivWithinAt g ((C.symm : W →L[ℝ] V) ∘L fderiv ℝ G v) P v :=
    (C.symm.hasFDerivAt.comp v (hPsub hv).2.2.hasFDerivAt).hasFDerivWithinAt
  have hginj : InjOn g P := fun v hv v' hv' h ↦ hinj hv hv' (C.symm.injective h)
  set s : ℤ := b.orientation.linearMapSign b'.orientation (fderiv ℝ G c).toLinearMap
  set F : V → ℝ := fun v ↦ ω (C v) b'
  have hval (v : V) (hv : v ∈ P) : (ω (G v)).compContinuousLinearMap (fderiv ℝ G v) b =
      (s : ℝ) * (|((C.symm : W →L[ℝ] V) ∘L fderiv ℝ G v).det| • F (g v)) := by
    rw [compContinuousLinearMap_apply_eq_linearMapSign_mul b C hCb (hPsub hv).2.1.1,
      (hPsub hv).2.1.2]
    simp only [F, g, comp_apply, C.apply_symm_apply, smul_eq_mul]
  obtain ⟨hF, hFC⟩ := integrable_comp_and_integral_comp_eq b C hCb hω
  have hFint : ∫ v in g '' P, F v ∂b.addHaar = ∫ w, ω w b' ∂b'.addHaar := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ ?_).trans hFC
    have : ω (C v) = 0 := notMem_support.1 fun h ↦ hv (by
      rw [image_comp]; exact ⟨C v, hsupp h, C.symm_apply_apply v⟩)
    simp [F, this]
  constructor
  · refine IntegrableOn.congr_fun (f := fun v ↦ (s : ℝ) * _) (Integrable.const_mul ?_ (s : ℝ))
      (fun v hv ↦ (hval v hv).symm) hP.measurableSet
    exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul _ hP.measurableSet hgd hginj
      F).1 hF.integrableOn
  · rw [setIntegral_congr_fun hP.measurableSet hval, integral_const_mul,
      ← integral_image_eq_integral_abs_det_fderiv_smul _ hP.measurableSet hgd hginj F, hFint]

/-- **The local degree formula for pullbacks of top forms.** Let `G : V → W` map the finitely many
points of `s`, interior to the measurable set `A`, to `z`, with invertible derivatives, and suppose
that the points of `A` whose values are close to `z` are close to `s`. Then for every integrable
top form `ω` supported in a small enough neighbourhood of `z`, the integral of `G^* ω` over `A` is
the integral of `ω` times the sum of the signs of the derivatives of `G` at the points of `s`. -/
theorem exists_mem_nhds_setIntegral_compContinuousLinearMap_fderiv_eq (b : Basis (Fin n) ℝ V)
    (b' : Basis (Fin n) ℝ W) {G : V → W} {A : Set V} (hA : MeasurableSet A) {z : W} {s : Finset V}
    (hsA : ∀ c ∈ s, A ∈ 𝓝 c) (hsz : ∀ c ∈ s, G c = z) (hG : ∀ c ∈ s, ContDiffAt ℝ 1 G c)
    (hbij : ∀ c ∈ s, Bijective (fderiv ℝ G c))
    (hprop : ∀ O : Set V, IsOpen O → ↑s ⊆ O → ∃ N ∈ 𝓝 z, A ∩ G ⁻¹' N ⊆ O) :
    ∃ N ∈ 𝓝 z, ∀ ω : W → W [⋀^Fin n]→L[ℝ] ℝ, Integrable (fun w ↦ ω w b') b'.addHaar →
      support ω ⊆ N →
        ∫ v in A, (ω (G v)).compContinuousLinearMap (fderiv ℝ G v) b ∂b.addHaar =
          (∑ c ∈ s, (b.orientation.linearMapSign b'.orientation (fderiv ℝ G c).toLinearMap : ℝ)) *
            ∫ w, ω w b' ∂b'.addHaar := by
  classical
  obtain ⟨U, hU, hUd⟩ := s.finite_toSet.t2_separation
  choose! P hP hcP hPsub himg hint using fun c (hc : c ∈ s) ↦
    exists_isOpen_integrableOn_and_setIntegral_eq b b' (hG c hc) (hbij c hc)
      (Filter.inter_mem (hsA c hc) ((hU c).2.mem_nhds (hU c).1))
  obtain ⟨N₀, hN₀, hN₀O⟩ := hprop (⋃ c ∈ s, P c) (isOpen_biUnion hP)
    fun c hc ↦ mem_biUnion hc (hcP c hc)
  refine ⟨N₀ ∩ ⋂ c ∈ s, G '' P c, Filter.inter_mem hN₀ ((Filter.biInter_finset_mem s).2
    fun c hc ↦ hsz c hc ▸ himg c hc), fun ω hω hsupp ↦ ?_⟩
  have hsuppc (c) (hc : c ∈ s) : support ω ⊆ G '' P c :=
    fun w hw ↦ mem_iInter₂.1 (hsupp hw).2 c hc
  have hsub : ⋃ c ∈ s, P c ⊆ A := iUnion₂_subset fun c hc v hv ↦ (hPsub c hc hv).1
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hA hsub fun v hv ↦ ?_,
    integral_biUnion_finset s (fun c hc ↦ (hP c hc).measurableSet)
      (fun c hc c' hc' h ↦ (hUd hc hc' h).mono (fun v hv ↦ (hPsub c hc hv).2)
        fun v hv ↦ (hPsub c' hc' hv).2) fun c hc ↦ (hint c hc ω hω (hsuppc c hc)).1,
    Finset.sum_mul]
  · exact Finset.sum_congr rfl fun c hc ↦ (hint c hc ω hω (hsuppc c hc)).2
  · have : ω (G v) = 0 := notMem_support.1 fun h ↦ hv.2 (hN₀O ⟨hv.1, (hsupp h).1⟩)
    simp [this]

end TauCeti
