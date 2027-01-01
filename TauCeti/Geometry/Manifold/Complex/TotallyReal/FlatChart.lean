/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Analysis.Calculus.AdaptedChart
public import TauCeti.Analysis.Calculus.FDeriv.PullbackEnd
public import TauCeti.Geometry.Symplectic.Standard.L2
import TauCeti.Geometry.Manifold.SmoothEmbedding.Parametrization

/-!
# Flat charts along a totally real submanifold

Let `J` be a field of endomorphisms of a real normed space `W`, squaring to `-1`, and `L` a subset
of `W`. A chart `e` from an open subset of the Euclidean product `V × V` onto an open subset of `W`
is a *flat chart* for `(J, L)` (`TauCeti.IsTotallyRealFlatChart`) if it carries the zero section
`{y = 0}` onto `L`, and if the pulled-back structure `e^* J` is the standard structure
`(x, y) ↦ (-y, x)` at every point of the zero section. Boundary value problems for
`J`-holomorphic curves with boundary on `L` become problems with boundary on a linear subspace in
such a chart, and the standard symplectic form of `V × V` tames `e^* J` near the zero section.

A subset with flat charts is a maximal totally real submanifold. Conversely, a parametrized maximal
totally real submanifold has a flat chart at each point
(`TauCeti.exists_isTotallyRealFlatChart_image`), and so does the image of a smooth embedding of a
manifold without boundary whose tangent spaces are maximal totally real
(`TauCeti.exists_isTotallyRealFlatChart_range`). The chart is the adapted extension
`(x, y) ↦ γ x + J (γ x) (Dγ x y)` of a local parametrization `γ`; it costs one derivative.

## Main declarations

* `TauCeti.IsTotallyRealFlatChart`: the definition.
* `TauCeti.IsTotallyRealFlatChart.restrTarget`: restriction to an open set, along which `L` may be
  replaced by a set with the same points there.
* `TauCeti.IsTotallyRealFlatChart.of_le`: lowering the regularity class.
* `TauCeti.IsTotallyRealFlatChart.contDiffOn_pullbackEnd`,
  `TauCeti.IsTotallyRealFlatChart.pullbackEnd_apply_pullbackEnd_apply`,
  `TauCeti.IsTotallyRealFlatChart.pullbackEnd_mem_orthogonal_zeroSectionL2`,
  `TauCeti.IsTotallyRealFlatChart.pullbackEnd_mem_zeroSectionL2`: the pulled-back structure is
  `C^ℓ`, squares to `-1`, and exchanges the zero section and its orthogonal complement along the
  zero section.
* `TauCeti.IsTotallyRealFlatChart.contDiffOn_symm_comp`,
  `TauCeti.IsTotallyRealFlatChart.fderivWithin_symm_comp_apply_eq_pullbackEnd`,
  `TauCeti.IsTotallyRealFlatChart.norm_fderivWithin_symm_comp_apply_le`: a curve read in a flat
  chart, its Cauchy–Riemann equation and the size of its derivative.
* `TauCeti.exists_isTotallyRealFlatChart_image`: flat charts for a parametrized submanifold.
* `TauCeti.exists_isTotallyRealFlatChart_range`: flat charts for an embedded submanifold.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed.,
  Exercise B.4.10 (charts adapted to a totally real submanifold).
-/

public section

open Function Manifold Module Set Topology
open scoped ContDiff

namespace TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {J : W → W →L[ℝ] W} {ℓ : ℕ∞}

/-- **Flat charts along a totally real submanifold.** A chart `e` from an open subset of the
Euclidean product `V × V` onto an open subset of `W` is a flat chart of class `C^(ℓ+1)` for a field
of endomorphisms `J` and a subset `L` of `W` if `e` and its inverse are `C^(ℓ+1)`, `L` is the
image of the zero section `{y = 0}` in the target of `e`, and the pulled-back structure `e^* J` is
the standard structure `(x, y) ↦ (-y, x)` along the zero section. -/
structure IsTotallyRealFlatChart (ℓ : ℕ∞) (J : W → W →L[ℝ] W) (L : Set W)
    (e : OpenPartialHomeomorph (WithLp 2 (V × V)) W) : Prop where
  /-- The chart is `C^(ℓ+1)`. -/
  contDiffOn : ContDiffOn ℝ (ℓ + 1) e e.source
  /-- The inverse of the chart is `C^(ℓ+1)`. -/
  contDiffOn_symm : ContDiffOn ℝ (ℓ + 1) e.symm e.target
  /-- The chart carries the zero section, and no other point, into `L`. -/
  apply_mem_iff : ∀ p ∈ e.source, e p ∈ L ↔ p.snd = 0
  /-- The pulled-back structure is standard along the zero section. -/
  pullbackEnd_apply_of_snd_eq_zero : ∀ p ∈ e.source, p.snd = 0 → ∀ a,
    e.pullbackEnd J p a = AlmostComplexStructure.productL2 V a

namespace IsTotallyRealFlatChart

variable {L L' O : Set W} {e : OpenPartialHomeomorph (WithLp 2 (V × V)) W}

/-- A point of the target of a flat chart lies in `L` exactly when its second coordinate
vanishes. -/
theorem mem_iff (h : IsTotallyRealFlatChart ℓ J L e) {y : W} (hy : y ∈ e.target) :
    y ∈ L ↔ (e.symm y).snd = 0 := by
  rw [← h.apply_mem_iff _ (e.map_target hy), e.right_inv hy]

/-- A flat chart is differentiable at each point of its source. -/
theorem differentiableAt (h : IsTotallyRealFlatChart ℓ J L e) {p : WithLp 2 (V × V)}
    (hp : p ∈ e.source) : DifferentiableAt ℝ e p :=
  (e.differentiableAt_and_differentiableAt_symm_of_contDiffOn h.contDiffOn h.contDiffOn_symm
    (by simp) hp).1

/-- The inverse of a flat chart is differentiable at each point of the target. -/
theorem differentiableAt_symm (h : IsTotallyRealFlatChart ℓ J L e) {y : W} (hy : y ∈ e.target) :
    DifferentiableAt ℝ e.symm y :=
  (h.contDiffOn_symm.differentiableOn (by simp)).differentiableAt (e.open_target.mem_nhds hy)

/-- A flat chart of class `C^(ℓ+1)` is a flat chart of every lower class. -/
theorem of_le {m : ℕ∞} (h : IsTotallyRealFlatChart ℓ J L e) (hm : m ≤ ℓ) :
    IsTotallyRealFlatChart m J L e where
  contDiffOn := h.contDiffOn.of_le (by gcongr)
  contDiffOn_symm := h.contDiffOn_symm.of_le (by gcongr)
  apply_mem_iff := h.apply_mem_iff
  pullbackEnd_apply_of_snd_eq_zero := h.pullbackEnd_apply_of_snd_eq_zero

/-- The structure pulled back by a flat chart of class `C^(ℓ+1)` is `C^m`, `m ≤ ℓ`, if `J` is. -/
theorem contDiffOn_pullbackEnd {m : WithTop ℕ∞} (h : IsTotallyRealFlatChart ℓ J L e)
    (hJ : ContDiffOn ℝ m J e.target) (hm : m ≤ ℓ) : ContDiffOn ℝ m (e.pullbackEnd J) e.source :=
  e.contDiffOn_pullbackEnd h.contDiffOn h.contDiffOn_symm hJ (by gcongr)

/-- The structure pulled back by a flat chart squares to `-1` where `J` does. -/
theorem pullbackEnd_apply_pullbackEnd_apply (h : IsTotallyRealFlatChart ℓ J L e)
    {p : WithLp 2 (V × V)} (hp : p ∈ e.source) (hsq : ∀ w, J (e p) (J (e p) w) = -w)
    (a : WithLp 2 (V × V)) : e.pullbackEnd J p (e.pullbackEnd J p a) = -a :=
  e.pullbackEnd_apply_pullbackEnd_apply hp (h.differentiableAt hp)
    (h.differentiableAt_symm (e.map_source hp)) hsq a

/-- Along the zero section, the pulled-back structure maps the zero section into its orthogonal
complement. -/
theorem pullbackEnd_mem_orthogonal_zeroSectionL2 (h : IsTotallyRealFlatChart ℓ J L e)
    {p a : WithLp 2 (V × V)} (hp : p ∈ e.source) (hp0 : p ∈ zeroSectionL2 V)
    (ha : a ∈ zeroSectionL2 V) : e.pullbackEnd J p a ∈ (zeroSectionL2 V)ᗮ :=
  h.pullbackEnd_apply_of_snd_eq_zero p hp (mem_zeroSectionL2.1 hp0) a ▸
    AlmostComplexStructure.productL2_mem_orthogonal_zeroSectionL2 ha

/-- Along the zero section, the pulled-back structure maps the orthogonal complement of the zero
section into the zero section. -/
theorem pullbackEnd_mem_zeroSectionL2 (h : IsTotallyRealFlatChart ℓ J L e)
    {p a : WithLp 2 (V × V)} (hp : p ∈ e.source) (hp0 : p ∈ zeroSectionL2 V)
    (ha : a ∈ (zeroSectionL2 V)ᗮ) : e.pullbackEnd J p a ∈ zeroSectionL2 V :=
  h.pullbackEnd_apply_of_snd_eq_zero p hp (mem_zeroSectionL2.1 hp0) a ▸
    AlmostComplexStructure.productL2_mem_zeroSectionL2 ha

/-- At the points of `L`, the derivative of the inverse of a flat chart intertwines `J` with the
standard structure. -/
theorem fderiv_symm_apply_apply (h : IsTotallyRealFlatChart ℓ J L e) {y : W} (hy : y ∈ e.target)
    (hyL : y ∈ L) (v : W) :
    fderiv ℝ e.symm y (J y v) = AlmostComplexStructure.productL2 V (fderiv ℝ e.symm y v) := by
  rw [← h.pullbackEnd_apply_of_snd_eq_zero _ (e.map_target hy) ((h.mem_iff hy).1 hyL),
    OpenPartialHomeomorph.pullbackEnd_apply, e.right_inv hy,
    e.fderiv_apply_fderiv_symm_apply hy (h.differentiableAt (e.map_target hy))
      (h.differentiableAt_symm hy)]

/-- The derivative of the inverse of a flat chart is bounded on the image of a compact set. -/
theorem exists_forall_norm_fderiv_symm_le (h : IsTotallyRealFlatChart ℓ J L e)
    {K : Set (WithLp 2 (V × V))} (hK : IsCompact K) (hKs : K ⊆ e.source) :
    ∃ C, ∀ y ∈ e '' K, ‖fderiv ℝ e.symm y‖ ≤ C :=
  (hK.image_of_continuousOn (e.continuousOn.mono hKs)).exists_bound_of_continuousOn
    ((h.contDiffOn_symm.continuousOn_fderiv_of_isOpen e.open_target le_add_self).mono
      (image_subset_iff.2 fun _ hq ↦ e.map_source (hKs hq)))

section Curve

/-! ### Curves read in a flat chart

Derivatives are taken within a set `s`, such as the closed upper half-plane for a curve on a
half-disc, punctured or not. -/

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s D : Set X} {u : X → W} {x a b : X}
  {n : WithTop ℕ∞}

/-- A `C^n` curve, `n ≤ ℓ + 1`, with values in the target of a flat chart is `C^n` in the chart. -/
theorem contDiffOn_symm_comp (h : IsTotallyRealFlatChart ℓ J L e) (hn : n ≤ ℓ + 1)
    (hu : ContDiffOn ℝ n u D) (hut : MapsTo u D e.target) :
    ContDiffOn ℝ n (fun y ↦ e.symm (u y)) D :=
  (h.contDiffOn_symm.of_le hn).comp hu hut

/-- The derivative of a curve read in a flat chart. -/
theorem fderivWithin_symm_comp (h : IsTotallyRealFlatChart ℓ J L e) (hs : UniqueDiffWithinAt ℝ s x)
    (hu : DifferentiableWithinAt ℝ u s x) (hx : u x ∈ e.target) :
    fderivWithin ℝ (fun y ↦ e.symm (u y)) s x =
      (fderiv ℝ e.symm (u x)).comp (fderivWithin ℝ u s x) :=
  fderiv_comp_fderivWithin x (h.differentiableAt_symm hx) hu hs

/-- If a curve satisfies `Du a = J(u) (Du b)`, such as the Cauchy–Riemann equation, then read in a
flat chart it satisfies the same equation for the pulled-back structure. -/
theorem fderivWithin_symm_comp_apply_eq_pullbackEnd (h : IsTotallyRealFlatChart ℓ J L e)
    (hs : UniqueDiffWithinAt ℝ s x) (hu : DifferentiableWithinAt ℝ u s x) (hx : u x ∈ e.target)
    (hCR : fderivWithin ℝ u s x a = J (u x) (fderivWithin ℝ u s x b)) :
    fderivWithin ℝ (fun y ↦ e.symm (u y)) s x a =
      e.pullbackEnd J (e.symm (u x)) (fderivWithin ℝ (fun y ↦ e.symm (u y)) s x b) :=
  e.fderivWithin_symm_comp_apply_eq_pullbackEnd hx hu hs (h.differentiableAt (e.map_target hx))
    (h.differentiableAt_symm hx) hCR

/-- A bound for the derivative of the inverse chart bounds the derivative of a curve read in a flat
chart by that of the curve. -/
theorem norm_fderivWithin_symm_comp_apply_le (h : IsTotallyRealFlatChart ℓ J L e)
    (hs : UniqueDiffWithinAt ℝ s x) (hu : DifferentiableWithinAt ℝ u s x) (hx : u x ∈ e.target)
    {C : ℝ} (hC : ‖fderiv ℝ e.symm (u x)‖ ≤ C) :
    ‖fderivWithin ℝ (fun y ↦ e.symm (u y)) s x b‖ ≤ C * ‖fderivWithin ℝ u s x b‖ := by
  rw [h.fderivWithin_symm_comp hs hu hx]
  exact (fderiv ℝ e.symm (u x)).le_of_opNorm_le hC _

/-- A bound for the derivative of a flat chart bounds the derivative of a curve by that of the curve
read in the chart. -/
theorem norm_fderivWithin_apply_le (h : IsTotallyRealFlatChart ℓ J L e)
    (hs : UniqueDiffWithinAt ℝ s x) (hu : DifferentiableWithinAt ℝ u s x) (hx : u x ∈ e.target)
    {C : ℝ} (hC : ‖fderiv ℝ e (e.symm (u x))‖ ≤ C) :
    ‖fderivWithin ℝ u s x b‖ ≤ C * ‖fderivWithin ℝ (fun y ↦ e.symm (u y)) s x b‖ := by
  rw [h.fderivWithin_symm_comp hs hu hx]
  simpa only [ContinuousLinearMap.comp_apply, e.fderiv_apply_fderiv_symm_apply hx
    (h.differentiableAt (e.map_target hx)) (h.differentiableAt_symm hx)] using
    (fderiv ℝ e (e.symm (u x))).le_of_opNorm_le hC (fderiv ℝ e.symm (u x) (fderivWithin ℝ u s x b))

end Curve

/-- **Restricting a flat chart.** A flat chart for `L` restricts to a flat chart onto the part of
its target in an open set `O`, for every set with the same points as `L` in `O`. -/
theorem restrTarget (h : IsTotallyRealFlatChart ℓ J L e) (hO : IsOpen O) (hL : L ∩ O = L' ∩ O) :
    IsTotallyRealFlatChart ℓ J L' (e.symm.restrOpen O hO).symm := by
  have hmem {p : WithLp 2 (V × V)} (hp : p ∈ (e.symm.restrOpen O hO).symm.source) :
      p ∈ e.source ∧ e p ∈ O := by simpa using hp
  refine ⟨h.contDiffOn.mono fun p hp ↦ (hmem hp).1, h.contDiffOn_symm.mono fun y hy ↦ ?_,
    fun p hp ↦ ?_, fun p hp hp0 a ↦ ?_⟩
  · exact (show y ∈ e.target ∧ y ∈ O by simpa using hy).1
  · have hL' : e p ∈ L ↔ e p ∈ L' := by
      simpa [(hmem hp).2] using congr(e p ∈ $hL)
    simpa [hL'] using h.apply_mem_iff p (hmem hp).1
  · simpa using h.pullbackEnd_apply_of_snd_eq_zero p (hmem hp).1 hp0 a

end IsTotallyRealFlatChart

section Existence

variable [FiniteDimensional ℝ V] {γ : V → W} {U : Set V} {Ω : Set W} {x₁ : V}

/-- **Flat charts of a parametrized totally real submanifold.** Let `γ` be a `C^(ℓ+2)` map from an
open subset `U` of a finite-dimensional real inner product space `V` into a real normed space `W`,
inducing the topology of `U`, and `J` a `C^(ℓ+1)` field of endomorphisms with `J² = -1` on an open
set `Ω` containing `γ (U)`. If at `x₁ ∈ U` the tangent map `Dγ x₁` is injective, with image maximal
totally real for `J (γ x₁)`, then `γ (U)` has a flat chart of class `C^(ℓ+1)` with target a
neighbourhood of `γ x₁` in `Ω`. The last hypothesis makes `W` finite-dimensional. -/
theorem exists_isTotallyRealFlatChart_image (hU : IsOpen U) (hΩ : IsOpen Ω) (hx₁ : x₁ ∈ U)
    (hγ : ContDiffOn ℝ (ℓ + 2) γ U) (hJ : ContDiffOn ℝ (ℓ + 1) J Ω) (hγΩ : MapsTo γ U Ω)
    (hsq : ∀ y ∈ Ω, ∀ w, J y (J y w) = -w) (hinj : Function.Injective (fderiv ℝ γ x₁))
    (htr : IsMaximalTotallyReal (J (γ x₁)).toLinearMap (fderiv ℝ γ x₁).range)
    (hind : Topology.IsInducing fun x : U ↦ γ x) :
    ∃ e : OpenPartialHomeomorph (WithLp 2 (V × V)) W,
      γ x₁ ∈ e.target ∧ e.target ⊆ Ω ∧ IsTotallyRealFlatChart ℓ J (γ '' U) e := by
  -- `W` is the sum of the image of `Dγ x₁` and its image under `J`, so it is finite-dimensional.
  have : FiniteDimensional ℝ W := ⟨htr.sup_eq_top ▸
    (Module.Finite.iff_fg.1 inferInstance).sup (Module.Finite.iff_fg.1 inferInstance)⟩
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have hγ' : ContDiffOn ℝ ((ℓ : WithTop ℕ∞) + 1 + 1) γ U := by
    rwa [add_assoc, one_add_one_eq_two]
  obtain ⟨e, hecoe, hx₁e, hesrc, hetgt, hecd, hescd, heimg⟩ :=
    exists_adaptedChart_of_isInducing hU hΩ hx₁ le_add_self hγ' hJ hγΩ (hsq _ (hγΩ hx₁)) hinj
      htr hind
  set T := WithLp.prodContinuousLinearEquiv 2 ℝ V V
  set e' := T.toHomeomorph.transOpenPartialHomeomorph e
  have he' : ⇑e' = ⇑e ∘ ⇑T := by
    rw [Homeomorph.transOpenPartialHomeomorph_apply, ContinuousLinearEquiv.coe_toHomeomorph]
  have hes' : ⇑e'.symm = ⇑T.symm ∘ ⇑e.symm := by
    rw [Homeomorph.transOpenPartialHomeomorph_symm_apply,
      ContinuousLinearEquiv.coe_symm_toHomeomorph]
  have hsrc : e'.source = T ⁻¹' e.source := by
    rw [Homeomorph.transOpenPartialHomeomorph_source, ContinuousLinearEquiv.coe_toHomeomorph]
  have htgt : e'.target = e.target := Homeomorph.transOpenPartialHomeomorph_target _ _
  have hTsnd (p : WithLp 2 (V × V)) : (T p).2 = p.snd := by
    rw [WithLp.prodContinuousLinearEquiv_apply, WithLp.ofLp_snd]
  have hx₁e' : WithLp.toLp 2 (x₁, 0) ∈ e'.source := by
    rwa [hsrc, mem_preimage, WithLp.prodContinuousLinearEquiv_apply, WithLp.ofLp_toLp]
  have hγe : e' (WithLp.toLp 2 (x₁, 0)) = γ x₁ := by
    rw [he', Function.comp_apply, WithLp.prodContinuousLinearEquiv_apply, WithLp.ofLp_toLp, hecoe,
      adaptedNormalExtension_zero]
  refine ⟨e', hγe ▸ e'.map_source hx₁e', htgt ▸ hetgt, he' ▸ hsrc ▸ hecd.comp T.contDiff.contDiffOn
    (mapsTo_preimage _ _), hes' ▸ htgt ▸ T.symm.contDiff.comp_contDiffOn hescd,
    fun p hp ↦ ?_, fun p hp hp0 a ↦ ?_⟩
  · rw [hsrc, mem_preimage] at hp
    rw [he', Function.comp_apply, heimg.apply_mem_iff hp, mem_ofPred_eq, hTsnd]
  · -- At a point `(x, 0)` of the zero section the pulled-back structure is standard.
    have hp' : T p ∈ e.source := by rwa [hsrc, mem_preimage] at hp
    have hxU : (T p).1 ∈ U := (hesrc hp').1
    have hTp : T p = ((T p).1, 0) := Prod.ext rfl ((hTsnd p).trans hp0)
    have hγt : γ (T p).1 ∈ e.target := by
      rw [← adaptedNormalExtension_zero γ J, ← hecoe, ← hTp]
      exact e.map_source hp'
    have hstd := e.pullbackEnd_of_coe_eq_adaptedNormalExtension hecoe (hTp ▸ hp')
      ((hγ.contDiffAt (hU.mem_nhds hxU)).of_le (le_add_left (by norm_num)))
      (hJ.continuousOn.continuousAt (hΩ.mem_nhds (hγΩ hxU))) (hsq _ (hγΩ hxU))
      ((hescd.differentiableOn (by simp)).differentiableAt (e.open_target.mem_nhds hγt))
    rw [OpenPartialHomeomorph.pullbackEnd_transOpenPartialHomeomorph, hTp, hstd]
    simp [T]

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {f : N → W}

/-- **Flat charts of an embedded totally real submanifold.** Let `f` be a smooth embedding of a
manifold without boundary into a real normed space `W`, and `J` a `C^(ℓ+1)`
field of endomorphisms with `J² = -1` on an open neighbourhood `Ω` of `f x`. If the tangent space
of the submanifold at `f x` is maximal totally real for `J (f x)`, then the image of `f` has a flat
chart of class `C^(ℓ+1)` with target a neighbourhood of `f x` in `Ω`. -/
theorem exists_isTotallyRealFlatChart_range {x : N} (hf : IsSmoothEmbedding I 𝓘(ℝ, W) ∞ f)
    (hΩ : IsOpen Ω) (hxΩ : f x ∈ Ω) (hJ : ContDiffOn ℝ (ℓ + 1) J Ω)
    (hsq : ∀ y ∈ Ω, ∀ w, J y (J y w) = -w)
    (htr : IsMaximalTotallyReal (J (f x)).toLinearMap (mfderiv I 𝓘(ℝ, W) f x).range) :
    ∃ e : OpenPartialHomeomorph
        (WithLp 2 (EuclideanSpace ℝ (Fin (finrank ℝ E)) × EuclideanSpace ℝ (Fin (finrank ℝ E)))) W,
      f x ∈ e.target ∧ e.target ⊆ Ω ∧ IsTotallyRealFlatChart ℓ J (range f) e := by
  obtain ⟨γ, x₁, hγx, hγ, hemb, hinj, hrange, O, hO, hxO, hγO⟩ :=
    hf.exists_contDiff_euclideanSpace x
  obtain ⟨e, hxe, heΩ, he⟩ := exists_isTotallyRealFlatChart_image (U := γ ⁻¹' Ω) (ℓ := ℓ)
    (hΩ.preimage hγ.continuous) hΩ (hγx ▸ hxΩ : γ x₁ ∈ Ω)
    (hγ.of_le (WithTop.coe_le_coe.2 (le_top : ℓ + 2 ≤ ⊤))).contDiffOn hJ
    (mapsTo_preimage _ _) hsq hinj (by rwa [hrange, hγx]) (hemb.isInducing.comp .subtypeVal)
  refine ⟨(e.symm.restrOpen (O ∩ Ω) (hO.inter hΩ)).symm, ?_,
    fun y hy ↦ heΩ (show y ∈ e.target ∧ y ∈ O ∧ y ∈ Ω by simpa using hy).1,
    he.restrTarget (hO.inter hΩ) ?_⟩
  · simpa [← hγx] using ⟨hxe, hγx ▸ hxO, hγx ▸ hxΩ⟩
  · rw [image_preimage_eq_range_inter, ← inter_assoc, ← inter_assoc, ← hγO]
    grind

end Existence

end TauCeti
