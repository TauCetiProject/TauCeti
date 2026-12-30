/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Geometry.Lie.Interior
public import TauCeti.Geometry.Lie.TestFunction.Basic
public import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Basic
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Pseudodifferential.Manifold.Elliptic.MeanValue
import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Lie.Haar.SmoothDensity
import TauCeti.Geometry.Lie.TransContinuousLinearEquiv
import TauCeti.Geometry.Manifold.ContMDiff.ParametricIntegral.Basic
import TauCeti.Geometry.Manifold.ModelTransport.Interior
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.RepresentationTheory.Compact.Haar

/-!
# Mean value property for left-invariant elliptic operators on a Lie group

Let `G` be a σ-compact real Lie group with left Haar measure `μ`, let `K` be a compact subgroup and
let `D` be a left-invariant differential operator on `G` whose principal symbol vanishes at no
nonzero covector. This file constructs a test function `α` on `G`, invariant under conjugation by
`K`, such that

`∫ α(y) u(g y) dμ(y) = u(g)` for all `g : G`

for every smooth function `u` on `G` all of whose right translates by elements of `K` are killed by
`D` (`TauCeti.LieTestFunction.exists_conj_invariant_forall_integral_mul_eq_of_elliptic`). The left
side is the action of `α` on `u` by right translation.

At `g = 1` and without `K`, this is the mean value property of elliptic equations
(`TauCeti.IsClassicalElliptic.exists_forall_integral_mul_eq`), and left invariance of `D` gives it
at every `g`. Then `α` is averaged over the conjugates by `K`; this preserves the property because
Haar measure on `G` is invariant under conjugation by `K`.

## Main results

* `TauCeti.LieTestFunction.exists_forall_integral_mul_eq_apply_one`: for an elliptic operator `D`,
  not necessarily left-invariant, there is a test function `α` with `∫ α u dμ = u 1` whenever
  `D u = 0`.
* `TauCeti.LieTestFunction.exists_conj_invariant_forall_integral_mul_eq`: averaging of a test
  function over the conjugates by a compact subgroup.
* `TauCeti.LieTestFunction.exists_conj_invariant_forall_integral_mul_eq_of_elliptic`: the statement
  above.

## References

* A. Borel, *Automorphic Forms on SL₂(ℝ)*, Cambridge Tracts in Mathematics 130, 1997, §§2.13–2.14.
* Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966), §8.
-/

public section

open Function MeasureTheory Set

open scoped ContDiff LieGroup Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- The mean value property for a differential operator on a manifold `M` over an arbitrary model,
read through a diffeomorphism `φ` onto a manifold modelled on `ℝⁿ`. -/
private theorem exists_forall_integral_mul_eq_of_diffeomorph {n : ℕ}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
    [TopologicalSpace N] [ChartedSpace (CoordinateSpace n) N]
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N] [T2Space N] [SigmaCompactSpace N]
    [MeasurableSpace N] [BorelSpace N] (φ : M ≃ₘ⟮I, 𝓘(ℝ, CoordinateSpace n)⟯ N)
    {μ : Measure M} [IsFiniteMeasureOnCompacts (μ.map φ)]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) (μ.map φ)) {m : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ m)
    (hD : ∀ (y : M) (ξ : TangentSpace I y →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol I BoundarylessManifold.isInteriorPoint D ξ ≠ 0) (x : M) :
    ∃ α : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport α ∧ ∀ u : C^∞⟮I, M; 𝓘(ℝ, ℂ), ℂ⟯,
      ContMDiffMap.complexifyLinearMap D.val u = 0 → ∫ y, α y * u y ∂μ = u x := by
  let D' := (φ.symm.compRightAlgEquiv ℝ ℝ).conjDifferentialOperators m D
  have hD' : IsClassicalElliptic m (ContMDiffMap.complexifyLinearMap D'.val) :=
    (isClassicalElliptic_complexifyLinearMap_iff D'.property).2 fun y _ hξ ↦
      smoothPrincipalSymbol_conjDifferentialOperators_ne_zero φ.symm
        BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint D (hD _) hξ
  obtain ⟨α, hα, h⟩ := hD'.exists_forall_integral_mul_eq hμ
    (mem_classicalPseudodifferentialOperators_iff.1
      (complexifyLinearMap_mem_classicalPseudodifferentialOperators D'.property)).1 (φ x)
  refine ⟨α.comp φ.toContMDiffMap, hα.comp_homeomorph φ.toHomeomorph, fun u hu ↦ ?_⟩
  have h1 := h (u.comp φ.symm.toContMDiffMap) (by
    ext y
    have hc (v : C^∞⟮I, M; ℝ⟯) : (φ.symm.compRightAlgEquiv ℝ ℝ).symm
        (v.comp φ.symm.toContMDiffMap) = v := by ext x; simp
    have := congr($hu (φ.symm y))
    simpa [D', hc] using this)
  have hm : MeasurableEmbedding φ := φ.toHomeomorph.measurableEmbedding
  rw [hm.integral_map] at h1
  simpa using h1

variable {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [MeasurableSpace G] [BorelSpace G]

attribute [local instance] ContMDiffMul.boundarylessManifold BoundarylessModel.interiorChartedSpace

/-- **Mean value property for an elliptic operator on a Lie group.** If the principal symbol of the
differential operator `D` vanishes at no nonzero covector, there is a test function `α` with
`∫ α u dμ = u 1` for every smooth complex-valued solution `u` of `D u = 0`. -/
theorem LieTestFunction.exists_forall_integral_mul_eq_apply_one [T2Space G] [SigmaCompactSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] {m : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, G; ℝ⟯ C^∞⟮I, G; ℝ⟯ C^∞⟮I, G; ℝ⟯ m)
    (hD : ∀ (y : G) (ξ : TangentSpace I y →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol I BoundarylessManifold.isInteriorPoint D ξ ≠ 0) :
    ∃ α : LieTestFunction I G, ∀ u : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯,
      ContMDiffMap.complexifyLinearMap D.val u = 0 → ∫ y, α y * u y ∂μ = u 1 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  -- Transport `G` to a Lie group `N` modelled on `ℝⁿ`.
  let e : E ≃L[ℝ] CoordinateSpace (Module.finrank ℝ E) := toEuclidean
  let N := BoundarylessModel (I.transContinuousLinearEquiv e) G
  let φ : G ≃ₘ⟮I, 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E))⟯ N :=
    BoundarylessModel.interiorDiffeomorphOfContinuousLinearEquiv I e ∞
  let ψ : G ≃* N := { φ.toEquiv with
    map_mul' x y := by
      have hφ : ⇑φ = BoundarylessModel.homeomorph (I.transContinuousLinearEquiv e) G :=
        BoundarylessModel.coe_interiorDiffeomorphOfContinuousLinearEquiv I e ∞
      simp only [Equiv.toFun_as_coe, Diffeomorph.coe_toEquiv, hφ,
        BoundarylessModel.homeomorph_mul] }
  let _ : MeasurableSpace N := borel N
  have : BorelSpace N := ⟨rfl⟩
  have : T2Space N := φ.toHomeomorph.t2Space
  have : SigmaCompactSpace N := φ.toHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  have : IsTopologicalGroup N :=
    topologicalGroup_of_lieGroup 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) ∞
  have : (μ.map φ).IsHaarMeasure := ψ.isHaarMeasure_map μ φ.continuous φ.symm.continuous
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace (Module.finrank ℝ E)) N
  obtain ⟨α, hα, h⟩ := exists_forall_integral_mul_eq_of_diffeomorph φ
    (hasSmoothPositiveDensity_of_isHaarMeasure (μ.map φ)) D hD 1
  exact ⟨.ofContMDiffMap α hα, by simpa only [LieTestFunction.coe_ofContMDiffMap] using h⟩

/-- **Averaging a test function over the conjugates by a compact subgroup** `K`. The average `b` of
`a` is invariant under conjugation by `K`. If a continuous function `f` has the same integral `c`
against all the `K`-conjugates of `a`, then `c` is also its integral against `b`. -/
theorem LieTestFunction.exists_conj_invariant_forall_integral_mul_eq
    {μ : Measure G} [μ.IsHaarMeasure] {K : Subgroup G} (hK : IsCompact (K : Set G))
    (a : LieTestFunction I G) :
    ∃ b : LieTestFunction I G, (∀ k ∈ K, ∀ x, b (k * x * k⁻¹) = b x) ∧
      ∀ (f : G → ℂ) (c : ℂ), Continuous f →
        (∀ k ∈ K, ∫ x, a x * f (k⁻¹ * x * k) ∂μ = c) → ∫ x, b x * f x ∂μ = c := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space G := I.t2Space_of_lieGroup ∞
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hsm : ContMDiff (I.prod I) 𝓘(ℝ, ℂ) ∞ fun p : G × G ↦ a (p.2 * p.1 * p.2⁻¹) :=
    a.contMDiff.comp ((contMDiff_snd.mul contMDiff_fst).mul contMDiff_snd.inv)
  have hc : Continuous fun p : G × K ↦ a (p.2 * p.1 * (p.2 : G)⁻¹) :=
    hsm.continuous.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  -- The conjugates of the support by `K` lie in one compact set `C`.
  have hC : IsCompact ((fun p : K × G ↦ (p.1 : G)⁻¹ * p.2 * p.1) '' (univ ×ˢ tsupport a)) :=
    (isCompact_univ.prod a.hasCompactSupport.isCompact).image (by fun_prop)
  have hC0 (x : G) (hx : x ∉ (fun p : K × G ↦ (p.1 : G)⁻¹ * p.2 * p.1) '' (univ ×ˢ tsupport a))
      (k : K) : a (k * x * (k : G)⁻¹) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
    hx ⟨(k, _), ⟨mem_univ _, h⟩, by simp [mul_assoc]⟩
  refine ⟨⟨fun x ↦ ∫ k : K, a (k * x * (k : G)⁻¹) ∂haarProb K, fun x₀ ↦ ?_,
    .intro hC fun x hx ↦ by simp [hC0 x hx]⟩, fun k hk x ↦ ?_, fun f c hf hfc ↦ ?_⟩
  · have h := hK.contMDiffAt_parametric_setIntegral (μ := (haarProb K).map (Subtype.val : K → G))
      (n := ⊤) (x₀ := x₀) (measure_ne_top _ _) (f := fun x k ↦ a (k * x * k⁻¹)) fun k _ ↦ hsm _
    refine h.congr_of_eventuallyEq (.of_forall fun x ↦ ?_)
    have hm := (MeasurableEmbedding.subtypeVal hK.measurableSet).setIntegral_map
      (μ := haarProb K) (fun k ↦ a (k * x * k⁻¹)) K
    rw [Subtype.coe_preimage_self, setIntegral_univ] at hm
    exact hm.symm
  · have h := integral_mul_right_eq_self (μ := haarProb K)
      (fun l : K ↦ a (l * x * (l : G)⁻¹)) ⟨k, hk⟩
    simpa [mul_assoc] using h
  · calc ∫ x, (∫ k : K, a (k * x * (k : G)⁻¹) ∂haarProb K) * f x ∂μ
        = ∫ x, ∫ k : K, a (k * x * (k : G)⁻¹) * f x ∂haarProb K ∂μ := by
          simp only [integral_mul_const]
      _ = ∫ k : K, ∫ x, a (k * x * (k : G)⁻¹) * f x ∂μ ∂haarProb K :=
          integral_integral_swap_of_hasCompactSupport (f := fun x (k : K) ↦ _)
            (hc.mul (hf.comp continuous_fst))
            (.intro (hC.prod isCompact_univ) fun p hp ↦ by
              rw [uncurry, hC0 p.1 (fun h ↦ hp ⟨h, mem_univ _⟩), zero_mul])
      _ = ∫ _k : K, c ∂haarProb K := by
          congr 1 with k
          rw [← hfc k k.property, ← integral_mul_mul_inv_eq_self_of_isCompact hK k.property
            (f := fun x ↦ a x * f ((k : G)⁻¹ * x * k)) (by fun_prop) a.hasCompactSupport.mul_right]
          simp [mul_assoc]
      _ = c := by simp

/-- **Mean value property for a left-invariant elliptic operator.** Let `D` be a left-invariant
differential operator whose principal symbol vanishes at no nonzero covector, and let `K` be a
compact subgroup. There is a test function `α`, invariant under conjugation by `K`, such that
`∫ α(y) u(g y) dμ(y) = u(g)` for all `g`, for every smooth function `u` all of whose right
translates by elements of `K` are solutions of `D u = 0`. -/
theorem LieTestFunction.exists_conj_invariant_forall_integral_mul_eq_of_elliptic [T2Space G]
    [SigmaCompactSpace G] (μ : Measure G) [μ.IsHaarMeasure] {K : Subgroup G}
    (hK : IsCompact (K : Set G)) {m : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, G; ℝ⟯ C^∞⟮I, G; ℝ⟯ C^∞⟮I, G; ℝ⟯ m)
    (hD : ∀ (y : G) (ξ : TangentSpace I y →L[ℝ] ℝ), ξ ≠ 0 →
      smoothPrincipalSymbol I BoundarylessManifold.isInteriorPoint D ξ ≠ 0)
    (hDL : ∀ (g : G) (u : C^∞⟮I, G; ℝ⟯), D.val (u.comp (𝑳 I g)) = (D.val u).comp (𝑳 I g)) :
    ∃ α : LieTestFunction I G, (∀ k ∈ K, ∀ x, α (k * x * k⁻¹) = α x) ∧
      ∀ u : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯,
        (∀ k ∈ K, ContMDiffMap.complexifyLinearMap D.val (u.comp (𝑹 I k)) = 0) →
          ∀ g, ∫ y, α y * u (g * y) ∂μ = u g := by
  obtain ⟨a, ha⟩ := LieTestFunction.exists_forall_integral_mul_eq_apply_one μ D hD
  obtain ⟨α, hα, h⟩ := a.exists_conj_invariant_forall_integral_mul_eq (μ := μ) hK
  refine ⟨α, hα, fun u hu g ↦ h (fun y ↦ u (g * y)) (u g) ?_ fun k hk ↦ ?_⟩
  · have := topologicalGroup_of_lieGroup I ∞ (G := G)
    exact u.contMDiff.continuous.comp (continuous_const_mul g)
  · -- The translate `y ↦ u (g k⁻¹ y k)` is again a solution, with value `u g` at `1`.
    have h0 : ContMDiffMap.complexifyLinearMap D.val
        ((u.comp (𝑹 I k)).comp (𝑳 I (g * k⁻¹))) = 0 := by
      have h1 := congr(($(hu k hk)).comp (𝑳 I (g * k⁻¹)))
      simp only [ContMDiffMap.complexifyLinearMap_apply] at h1 ⊢
      simp only [ContMDiffMap.comp_re, ContMDiffMap.comp_im, hDL]
      ext y
      simpa using congr($h1 y)
    simpa [mul_assoc] using ha _ h0

end TauCeti
