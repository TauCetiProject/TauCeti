/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral
public import TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral.EveryDegree
public import TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral.TopDegree
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Parametrization
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ZeroDim
import TauCeti.Geometry.Manifold.Morse.Boundary.Augmentation
import TauCeti.Geometry.Manifold.Morse.Stable.Disc

/-!
# The Witten integration map in degrees zero, one and `dim M`

The Witten integration map `I_t(ω)(p) = ∫_{W^u(p)} e^{t f} ω` is constructed in every degree in
`TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral.EveryDegree`, by integrating over a
parametrization of the oriented manifold `W^u(p)`. In three degrees it also has a direct
construction, which needs no integration theory on `W^u(p)`:

* in degree zero, the value at `p`, with the augmentation sign of `p`
  (`TauCeti.MorseOrientation.wittenIntegralZero`);
* in degree one, the sum of the integrals along the two trajectories leaving `p`, with their signs
  (`TauCeti.IsAdaptedPseudoGradient.wittenIntegralOne`);
* in degree `dim M`, on a manifold with an orientation, the integral over `M` of the restriction to
  the open set `W^u(p)`, with the fundamental sign of `p`
  (`TauCeti.IsAdaptedPseudoGradient.wittenIntegralTop`).

This file proves that these are the general map. The signs match: the augmentation signs, the
trajectory signs and the fundamental signs are those of the orientation of `W^u(p)`. So the
statements proved for the direct constructions, the cochain identity between degrees zero and one
and the comparison theorems in degrees zero, one and `dim M`, are statements about the general map.
Conversely, the general map being onto the Morse cochains, so is the one in degree one.

**Degree one.** By `TauCeti.IsAdaptedPseudoGradient.unstableIntegral_of_morseIndex_eq_one`, for a
positively oriented basis vector `b` of the line of parameters, the integral over `W^u(p)` is the
orbit integral of the point of parameter `b` minus that of `-b`. The function `f` decreases along
`b` on the first trajectory and increases on the second, which gives their signs.

**Degree `dim M`.** The unstable manifolds of the critical points of index `dim M` are open and
disjoint, and cover `M` up to a null set. Choosing for each of them a parametrization by the model
space `E` that preserves the orientation of `M`, the integral over `M` of a form is the sum of the
integrals in the parameters (`TauCeti.integralTopForm_eq_oriented_parametrizations`). For the
restriction of a form to `W^u(p)`, only one term remains
(`TauCeti.IsAdaptedPseudoGradient.integralTopForm_indicator_unstableSet`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `integralTopForm_indicator_unstableSet`: the integral over an oriented manifold `M` of the
  restriction of a top form to `W^u(x)` is its integral over `W^u(x)` with the same orientation.
* `IsMorseSmale.wittenIntegral_eq_wittenIntegralZero`,
  `IsMorseSmale.wittenIntegral_eq_wittenIntegralOne`,
  `IsMorseSmale.wittenIntegral_eq_wittenIntegralTop`: the general integration map in degrees zero,
  one and `dim M`.
* `wittenIntegralOne_surjective`: every real Morse cochain of degree one is the Witten integral of a
  `1`-form.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du
  complexe de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340 (the
  comparison of the Witten complex with the Morse complex by integration over the unstable
  manifolds).
-/

public section

open Function Manifold MeasureTheory Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

section Integral

variable {f : M → ℝ} {hX : IsAdaptedPseudoGradient f X} {x : M} {φ : MorseChart E f x} {n : ℕ}

/-- **An oriented parametrization of an open unstable manifold.** On a manifold of positive
dimension `n`, let `x` have index `n`, and suppose that the unstable frame at `x` carries the
orientation `o` to that of `M`. Then `W^u(x)` is the image of an injective map `Q` from the model
space `E`, whose derivatives `e` preserve the orientations for a given basis `B` of `E`, and
integrating a form in these parameters gives its integral over `W^u(x)`. -/
private theorem exists_oriented_parametrization [MeasurableSpace E] [BorelSpace E]
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    (hf : IsMorse 𝓘(ℝ, E) f) (hE : finrank ℝ E = n) (hn : n ≠ 0)
    (B : Basis (Fin n) ℝ E) (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin n))
    (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = n)
    (o : Orientation ℝ ({i // φ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)))
    (hb : Bijective (hX.unstableFrame φ x))
    (ho : Orientation.map _ (LinearEquiv.ofBijective (hX.unstableFrame φ x).toLinearMap hb)
      (o.reindex ℝ _ (finCongr hx)) = oM.orientationAt x) :
    ∃ (Q : E → M) (e : ∀ z, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) (Q z)), Injective Q ∧
      range Q = hX.flow.unstableSet x ∧
      (∀ z, HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) Q z ((e z).toContinuousLinearMap.comp
        (NormedSpace.fromTangentSpace z).toContinuousLinearMap)) ∧
      (∀ z, Orientation.map (Fin n) (e z).toLinearEquiv B.orientation = oM.orientationAt (Q z)) ∧
      ∀ θ : RoughForm 𝓘(ℝ, E) M ℝ n,
        ∫ z, θ (Q z) (fun j ↦ e z (B j)) ∂B.addHaar = hX.unstableIntegral o hx θ := by
  subst hE
  have : NeZero (finrank ℝ E) := ⟨hn⟩
  obtain ⟨b, hbo⟩ := Orientation.exists_basis_orientation_eq (o.reindex ℝ _ (finCongr hx))
    ⟨finBasisOfFinrankEq ℝ _ (φ.finrank_negativeWeight_fun.trans hx)⟩
  let A : E ≃L[ℝ] ({i // φ.weight i < 0} → ℝ) := (B.equiv b (.refl _)).toContinuousLinearEquiv
  have hA (j) : A (B j) = b j := by simp [A]
  have hmem (z : E) := hX.unstableParam_mem_unstableSet hφ hf (A z)
  have hbij (z : E) : Bijective (hX.unstableFrame φ (hX.unstableParam φ (A z))) :=
    (hX.eventually_mem_linearBackwardTimes hφ hf (hmem z)).exists.elim fun _ hT ↦
      bijective_unstableFrame hφ hx hT
  let F (z : E) := LinearEquiv.ofBijective
    (hX.unstableFrame φ (hX.unstableParam φ (A z))).toLinearMap (hbij z)
  refine ⟨hX.unstableParam φ ∘ A, fun z ↦ A.trans (F z).toContinuousLinearEquiv,
    (hX.isSmoothEmbedding_unstableParam hφ hf).isEmbedding.injective.comp A.injective,
    by rw [A.surjective.range_comp, hX.range_unstableParam hφ hf], fun z ↦ ?_, fun z ↦ ?_,
    fun θ ↦ ?_⟩
  · have h := ((hX.isSmoothEmbedding_unstableParam hφ hf).isImmersion.contMDiff.mdifferentiable
      (by simp) (A z)).hasMFDerivAt.comp z A.toContinuousLinearMap.hasMFDerivAt
    rw [hX.mfderiv_unstableParam hφ] at h
    exact h
  · have h := (map_unstableFrame_eq_orientationAt_iff hf hφ φ.mfderiv_self oM
      (o.reindex ℝ _ (finCongr hx)) (hmem z) (hbij z) hb).2 ho
    rw [← hbo] at h
    refine Eq.trans ?_ h
    rw [← Basis.orientation_map, ← Basis.orientation_map]
    congr 1
    refine Basis.eq_of_apply_eq fun j ↦ ?_
    simp [F, hA]
  · rw [unstableIntegral_eq_integral_unstableFrame hφ θ b hbo]
    have hmap : b.addHaar = B.addHaar.map A := by
      rw [Basis.map_addHaar]
      congr 1
      exact Basis.eq_of_apply_eq fun j ↦ by simp [hA]
    rw [hmap]
    refine Eq.trans ?_ (A.toHomeomorph.measurableEmbedding.integral_map _).symm
    simp only [F, hA, comp_apply, ContinuousLinearEquiv.trans_apply,
      LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.ofBijective_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearEquiv.coe_toHomeomorph]
    -- The two integrands are now printed identically. They still differ in implicit type
    -- arguments that `simp` cannot rewrite: the tangent spaces are taken at
    -- `unstableParam (A.toHomeomorph z)` on the right, the fibres of the form are those of
    -- `Bundle.Trivial M ℝ`, and the module instances are reached by different paths. These
    -- agree by unfolding the coercions and instances, which `rfl` does.
    rfl

/-- The integral over a manifold of dimension zero of the restriction of a function to the unstable
manifold of `x`, which is the point `x`. This is `integralTopForm_indicator_unstableSet` in
dimension zero, where an orientation need not be that of a basis. -/
private theorem integralTopForm_indicator_unstableSet_of_finrank_eq_zero
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    (hf : IsMorse 𝓘(ℝ, E) f) (hE : finrank ℝ E = 0)
    (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin 0)) (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = 0)
    (o : Orientation ℝ ({i // φ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)))
    (hb : Bijective (hX.unstableFrame φ x))
    (ho : Orientation.map _ (LinearEquiv.ofBijective (hX.unstableFrame φ x).toLinearMap hb)
      (o.reindex ℝ _ (finCongr hx)) = oM.orientationAt x) (θ : RoughForm 𝓘(ℝ, E) M ℝ 0) :
    integralTopForm oM (RoughForm.indicator (hX.flow.unstableSet x) θ) =
      hX.unstableIntegral o hx θ := by
  have := finrank_zero_iff.1 hE
  have hW := hX.unstableSet_eq_singleton_of_manifoldMorseIndex_eq_zero hf φ.mfderiv_self hx
  let b := finBasisOfFinrankEq ℝ _ (φ.finrank_negativeWeight_fun.trans hx)
  have hθ : RoughForm.indicator (hX.flow.unstableSet x) θ = RoughForm.ofFunction 𝓘(ℝ, E)
      (fun y ↦ RoughForm.indicator (hX.flow.unstableSet x) θ y 0) := by
    funext y
    ext v
    simp [Subsingleton.elim v 0]
  rw [hθ, integralTopForm_ofFunction_zeroDim oM (b.map (LinearEquiv.ofBijective
    (hX.unstableFrame φ x).toLinearMap hb)) _ x ?_, ← ho,
    unstableIntegral_of_morseIndex_eq_zero hφ θ b]
  · rw [RoughForm.indicator_apply_of_mem _ (by simp [hW])]
    exact congrArg (fun s : ℤˣ ↦ (s : ℝ) * θ x 0) (Orientation.signBasis_map _ b _)
  · refine closure_minimal (fun y hy ↦ ?_) isClosed_singleton
    by_contra hyx
    refine hy ?_
    ext v
    rw [RoughForm.ofFunction_apply, RoughForm.indicator_apply_of_notMem _ (by rwa [hW])]
    exact (zero_apply (F := TangentSpace 𝓘(ℝ, E) y [⋀^Fin 0]→L[ℝ] ℝ) v).symm

/-- **The integral over an open unstable manifold.** Let `M` be oriented by `oM`, of dimension `n`,
and let `x` be a critical point of index `n`, so that `W^u(x)` is open. If the unstable frame at `x`
carries the orientation `o` of `W^u(x)` to that of `M`, then the integral over `M` of the
restriction to `W^u(x)` of an `n`-form `θ` is the integral of `θ` over `W^u(x)`, oriented by `o`. -/
theorem integralTopForm_indicator_unstableSet
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    (hf : IsMorse 𝓘(ℝ, E) f) (hE : finrank ℝ E = n)
    (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin n)) (hx : manifoldMorseIndex 𝓘(ℝ, E) f x = n)
    (o : Orientation ℝ ({i // φ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)))
    (hb : Bijective (hX.unstableFrame φ x))
    (ho : Orientation.map _ (LinearEquiv.ofBijective (hX.unstableFrame φ x).toLinearMap hb)
      (o.reindex ℝ _ (finCongr hx)) = oM.orientationAt x)
    {θ : RoughForm 𝓘(ℝ, E) M ℝ n}
    (hθ : IntegrableTopForm (RoughForm.indicator (hX.flow.unstableSet x) θ)) :
    integralTopForm oM (RoughForm.indicator (hX.flow.unstableSet x) θ) =
      hX.unstableIntegral o hx θ := by
  borelize E
  obtain rfl | hn := eq_or_ne n 0
  · exact integralTopForm_indicator_unstableSet_of_finrank_eq_zero hφ hf hE oM hx o hb ho θ
  subst hE
  have := hf.finite_criticalPoints.to_subtype
  let P := {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = finrank ℝ E}
  have : Fintype P := Fintype.ofFinite _
  let B := finBasisOfFinrankEq ℝ E rfl
  let p₀ : P := ⟨⟨x, mem_criticalPoints_iff_mfderiv_eq_zero.2 φ.mfderiv_self⟩, hx⟩
  -- Parametrize all the unstable manifolds of top index, compatibly with the orientation of `M`.
  have hQ (p : P) : ∃ (Q : E → M) (e : ∀ z, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) (Q z)), Injective Q ∧
      range Q = hX.flow.unstableSet p.val.val ∧
      (∀ z, HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) Q z ((e z).toContinuousLinearMap.comp
        (NormedSpace.fromTangentSpace z).toContinuousLinearMap)) ∧
      (∀ z, Orientation.map _ (e z).toLinearEquiv B.orientation = oM.orientationAt (Q z)) ∧
      (p = p₀ → ∫ z, θ (Q z) (fun j ↦ e z (B j)) ∂B.addHaar = hX.unstableIntegral o hx θ) := by
    obtain rfl | hp := eq_or_ne p p₀
    · obtain ⟨Q, e, h₁, h₂, h₃, h₄, h₅⟩ :=
        exists_oriented_parametrization hφ hf rfl hn B oM hx o hb ho
      exact ⟨Q, e, h₁, h₂, h₃, h₄, fun _ ↦ h₅ θ⟩
    obtain ⟨φ', hφ'⟩ := hX.exists_morseChart p.val.val
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 p.val.property)
    have hb' := bijective_unstableFrame hφ' p.property
      (mem_linearBackwardTimes_self (hX := hX) φ'.mfderiv_self 0)
    let F := LinearEquiv.ofBijective (hX.unstableFrame φ' p.val.val).toLinearMap hb'
    obtain ⟨Q, e, h₁, h₂, h₃, h₄, -⟩ := exists_oriented_parametrization hφ' hf rfl hn B oM
      p.property (((Orientation.map _ F).symm (oM.orientationAt p.val.val)).reindex ℝ _
        (finCongr p.property).symm) hb' (by simp [F])
    exact ⟨Q, e, h₁, h₂, h₃, h₄, fun h ↦ absurd h hp⟩
  choose Q e hinj hrange hd ho' hint using hQ
  obtain ⟨l, rfl⟩ := oM.exists_lift
  have h := (integralTopForm_eq_oriented_parametrizations l B _ hθ (Q := Q) MeasurableSet.univ
    (hX.isNullSet_compl_iUnion_unstableSet hf)
    (by simp only [P, image_univ, hrange, compl_compl]) (fun p q hpq ↦ by
      simpa only [image_univ, hrange] using Flow.disjoint_unstableSet
        fun h ↦ hpq (Subtype.ext (Subtype.ext h)))
    (fun p ↦ (hinj p).injOn) e (fun p z _ ↦ hd p z)
    fun p z _ ↦ (ho' p z).trans (Manifold.Orientation.orientationAt_mk l _)).2
  -- Only the parametrization of `W^u(x)` contributes.
  rw [h, Finset.sum_eq_single_of_mem p₀ (Finset.mem_univ _) fun p _ hp ↦ ?_, setIntegral_univ,
    ← hint p₀ rfl]
  · exact integral_congr_ae (.of_forall fun z ↦ by
      beta_reduce
      rw [RoughForm.indicator_apply_of_mem _ (hrange p₀ ▸ mem_range_self z)])
  · refine integral_eq_zero_of_ae (.of_forall fun z ↦ ?_)
    beta_reduce
    rw [RoughForm.indicator_apply_of_notMem _ fun hz ↦ ?_]
    · simp
    · exact (Flow.disjoint_unstableSet fun h ↦ hp (Subtype.ext (Subtype.ext h))).ne_of_mem
        (hrange p ▸ mem_range_self z) hz rfl

/-- **The two sides of an unstable line.** A regular point `y` of the unstable manifold of a
critical point `x` of index `1` lies on the trajectory of the parameter `b 0`, and then `f`
decreases along the frame of `b 0` at `y`, or on that of `-b 0`, and then `f` increases along it.
-/
private theorem exists_eq_flow_unstableParam_of_morseIndex_eq_one
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    (hf : IsMorse 𝓘(ℝ, E) f) (b : Basis (Fin 1) ℝ ({i // φ.weight i < 0} → ℝ)) {y : M}
    (hy : y ∈ hX.flow.unstableSet x) (hy0 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ≠ 0) :
    (∃ s, y = hX.flow s (hX.unstableParam φ (b 0)) ∧
        mvfderiv 𝓘(ℝ, E) f y (hX.unstableFrame φ y (b 0)) < 0) ∨
      ∃ s, y = hX.flow s (hX.unstableParam φ (-b 0)) ∧
        0 < mvfderiv 𝓘(ℝ, E) f y (hX.unstableFrame φ y (b 0)) := by
  rw [← hX.range_unstableParam hφ hf] at hy
  obtain ⟨c, rfl⟩ := hy
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, r • b 0 = c := ⟨b.repr c 0, by simpa using b.sum_repr c⟩
  have hd := hX.mvfderiv_apply_lt_zero _ hy0
  rw [← hX.unstableFrame_unstableParam_self hφ hf, map_smul, map_smul, smul_eq_mul] at hd
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · refine .inr ⟨Real.log (-r), ?_, by nlinarith⟩
    rw [hX.flow_unstableParam hφ, Real.exp_log (neg_pos.2 hr), smul_neg, neg_smul, neg_neg]
  · simp at hd
  · refine .inl ⟨Real.log r, ?_, by nlinarith⟩
    rw [hX.flow_unstableParam hφ, Real.exp_log hr]

end Integral

section Witten

variable {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {hX : IsAdaptedPseudoGradient (⇑f) X}
  {𝔬 : MorseOrientation (⇑f) X} {hf : IsMorse 𝓘(ℝ, E) f}

/-- **The Witten integration map in degree zero** is the evaluation at the critical points of index
`0`, with their augmentation signs. -/
theorem IsMorseSmale.wittenIntegral_eq_wittenIntegralZero (h : hX.IsMorseSmale) (t : ℝ) :
    h.wittenIntegral 𝔬 hf t = 𝔬.wittenIntegralZero t := by
  refine LinearMap.ext fun θ ↦ Finsupp.lhom_ext fun p n ↦ ?_
  have hp : manifoldMorseIndex 𝓘(ℝ, E) f p.val = 0 := p.property
  rw [wittenIntegral_single, MorseOrientation.wittenIntegralZero_single,
    unstableIntegral_of_morseIndex_eq_zero (𝔬.coord_mfderiv_chart p.val) _
      ((finBasisOfFinrankEq ℝ _ (𝔬.chart p.val).finrank_negativeWeight_fun).reindex (finCongr hp)),
    Orientation.signBasis_reindex, MorseOrientation.augmentationSign_of_morseIndex_eq_zero _ hp]
  simp

/-- **The integral over an unstable line as a sum over trajectories.** Let `W^u(p)`, for a critical
point `p` of index `1`, contain two points `w 0` and `w 1` other than `p`, on different orbits,
flowing to critical points `q 0` and `q 1` of index `0`. The integral of a `1`-form over `W^u(p)` is
minus the sum of the orbit integrals through the `w i`, weighted by the signs of the trajectories.
-/
private theorem unstableIntegral_eq_neg_sum_indexOneTrajectorySign (hf : IsMorse 𝓘(ℝ, E) f)
    (𝔬 : MorseOrientation (⇑f) X)
    (p : {p : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f p = 1}) {w : Fin 2 → M}
    (q : Fin 2 → {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0})
    (hw : ∀ i, w i ∈ hX.flow.unstableSet p.val.val) (hcrit : ∀ i, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (w i) ≠ 0)
    (hw1 : w 1 ∉ hX.flow.orbit (w 0)) (θ : SmoothForm 𝓘(ℝ, E) M ℝ 1) :
    hX.unstableIntegral (𝔬.orientation p) p.property θ.val =
      -∑ i, (hX.indexOneTrajectorySign 𝔬 p (q i) (w i) : ℝ) * hX.orbitIntegral θ (w i) := by
  have hp : manifoldMorseIndex 𝓘(ℝ, E) f p.val = 1 := p.property
  have hφ := 𝔬.coord_mfderiv_chart p.val
  let C := finBasisOfFinrankEq ℝ _ (𝔬.chart p.val).finrank_negativeWeight_fun
  let b := C.reindex (finCongr hp)
  have hsign (i : Fin 2) : hX.indexOneTrajectorySign 𝔬 p (q i) (w i) =
      ((𝔬.orientation p.val).signBasis C : ℤ) * (SignType.sign (mvfderiv 𝓘(ℝ, E) f (w i)
        (hX.unstableFrame (𝔬.chart p.val) (w i) (b 0))) : ℤ) := by
    rw [indexOneTrajectorySign_def]
    refine (trajectorySign_eq_signBasis_mul_sign hφ hf (q i).property _ _ C
      ((finCongr hp).symm 0) (hw i) fun he ↦ hcrit i ?_).trans (by simp [b])
    rw [he]
    exact mem_criticalPoints_iff_mfderiv_eq_zero.1 p.val.property
  rw [unstableIntegral_of_morseIndex_eq_one hφ hf θ b, Orientation.signBasis_reindex,
    Fin.sum_univ_two, hsign, hsign]
  have key (i : Fin 2) :=
    exists_eq_flow_unstableParam_of_morseIndex_eq_one hφ hf b (hw i) (hcrit i)
  have horbit {y z : M} {s₀ s₁ : ℝ} (hy : y = hX.flow s₀ z) : hX.flow s₁ z ∈ hX.flow.orbit y :=
    hX.flow.mem_orbit_iff.2 ⟨s₁ - s₀, by rw [hy, ← Flow.map_add, sub_add_cancel]⟩
  -- The two trajectories run on opposite sides of `p`.
  rcases key 0 with ⟨s₀, h₀, hd₀⟩ | ⟨s₀, h₀, hd₀⟩ <;>
    rcases key 1 with ⟨s₁, h₁, hd₁⟩ | ⟨s₁, h₁, hd₁⟩
  · exact absurd (h₁ ▸ horbit h₀) hw1
  · rw [sign_eq_neg_one_iff.2 hd₀, sign_eq_one_iff.2 hd₁, h₀, h₁, orbitIntegral_flow,
      orbitIntegral_flow, SignType.coe_neg_one, SignType.coe_one]
    push_cast
    ring
  · rw [sign_eq_one_iff.2 hd₀, sign_eq_neg_one_iff.2 hd₁, h₀, h₁, orbitIntegral_flow,
      orbitIntegral_flow, SignType.coe_neg_one, SignType.coe_one]
    push_cast
    ring
  · exact absurd (h₁ ▸ horbit h₀) hw1

/-- **The Witten integration map in degree one** is the sum of the integrals along the trajectories
leaving the critical points of index `1`, with their signs. -/
theorem IsMorseSmale.wittenIntegral_eq_wittenIntegralOne (h : hX.IsMorseSmale) (t : ℝ) :
    h.wittenIntegral 𝔬 hf t = hX.wittenIntegralOne 𝔬 hf t := by
  refine LinearMap.ext fun θ ↦ Finsupp.lhom_ext fun p n ↦ ?_
  -- The two trajectories leaving `p` cross the middle levels at `w i` and end at `q i`.
  obtain ⟨w, q', hq', hw, hw1, hwinj, hslice⟩ :=
    h.exists_morseTrajectorySlice_eq_image_of_morseIndex_eq_one hf
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 p.val.property) p.property
  let q (i : Fin 2) : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0} :=
    ⟨⟨q' i, mem_criticalPoints_iff_mfderiv_eq_zero.2 (hq' i).1⟩, (hq' i).2⟩
  have hne (r : {q : criticalPoints 𝓘(ℝ, E) f // manifoldMorseIndex 𝓘(ℝ, E) f q = 0}) :
      p.val.val ≠ r.val.val :=
    ne_of_manifoldMorseIndex_eq_add_one (by rw [p.property, r.property])
  rw [wittenIntegral_single, wittenIntegralOne_single h,
    finsum_finsum_mem_morseTrajectorySlice hf (b := q) hwinj fun r ↦ by
      rw [hslice _ (hne r)]
      simp [q, Subtype.ext_iff],
    unstableIntegral_eq_neg_sum_indexOneTrajectorySign hf 𝔬 p q (fun i ↦ (hw i).1)
      (fun i ↦ hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet (hne (q i)) (hw i)) hw1]

/-- **The Witten integration map in degree one is onto.** On a compact manifold of any dimension,
for every Morse function, every Morse–Smale adapted pseudo-gradient, all orientation data and every
`t`, every integral Morse cochain of degree one with real values is the Witten integral `I_t α` of
some `1`-form `α`. -/
theorem wittenIntegralOne_surjective (h : hX.IsMorseSmale) (t : ℝ) :
    Surjective (hX.wittenIntegralOne 𝔬 hf t) :=
  h.wittenIntegral_eq_wittenIntegralOne t ▸ h.wittenIntegral_surjective t

/-- **The Witten integration map in top degree.** On a manifold oriented by `oM`, the Witten
integration map in degree `dim M` is the integral over `M` of the restrictions to the open unstable
manifolds, with the fundamental signs. -/
theorem IsMorseSmale.wittenIntegral_eq_wittenIntegralTop (h : hX.IsMorseSmale)
    (oM : Manifold.Orientation 𝓘(ℝ, E) M (Fin (finrank ℝ E))) (t : ℝ) :
    h.wittenIntegral 𝔬 hf t = hX.wittenIntegralTop 𝔬 oM hf t := by
  refine LinearMap.ext fun θ ↦ Finsupp.lhom_ext fun p n ↦ ?_
  rw [wittenIntegral_single, wittenIntegralTop_single]
  congr 1
  borelize E
  have hi := (expSMulEquiv _ f t θ).integrableTopForm_indicator
    (hX.isOpen_unstableSet_of_manifoldMorseIndex_eq_finrank hf
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 p.val.property) p.property).isChartMeasurable
  have hp : manifoldMorseIndex 𝓘(ℝ, E) f p.val = finrank ℝ E := p.property
  have hφ := 𝔬.coord_mfderiv_chart p.val
  have hb := bijective_unstableFrame_self (hX := hX) 𝔬 hp
  rw [fundamentalSign_of_morseIndex_eq hp]
  split_ifs with ho
  · rw [Int.cast_one, one_mul]
    exact (integralTopForm_indicator_unstableSet hφ hf rfl oM hp _ hb
      ((hX.unstableOrientation_def 𝔬 hp).symm.trans ho) hi).symm
  · have ho' : hX.unstableOrientation 𝔬 hp = (-oM).orientationAt p.val := by
      rw [Manifold.Orientation.orientationAt_neg]
      exact ((Orientation.eq_or_eq_neg _ _ (Nat.card_fin _)).resolve_left ho)
    rw [Int.cast_neg, Int.cast_one, neg_one_mul, ← integralTopForm_neg]
    exact (integralTopForm_indicator_unstableSet hφ hf rfl (-oM) hp _ hb
      ((hX.unstableOrientation_def 𝔬 hp).symm.trans ho') hi).symm

end Witten

end IsAdaptedPseudoGradient

end TauCeti
