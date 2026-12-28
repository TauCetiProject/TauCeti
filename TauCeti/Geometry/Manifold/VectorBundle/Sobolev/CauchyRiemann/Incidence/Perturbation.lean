/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Incidence
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothCokernel
import TauCeti.Analysis.Fredholm.ConstrainedNullity
import TauCeti.Analysis.SpecificLimits.RegularizedInverse
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension.FinitePoints
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.MultiplierLimit
import TauCeti.Topology.VectorBundle.FiniteDimensional

/-!
# Lowering the nullity of an incidence operator by a zeroth-order term

Let `D` be a smooth real Cauchy–Riemann operator on a complex vector bundle `V` over a compact
Riemann surface `M`, and let `x i` be finitely many distinct points of `M`. The incidence operator
`T = (D_p, ev)` (`TauCeti.IsRealCauchyRiemannOperator.sobolevLIncidence`) is defined at exponents
`p` for which the elements of `W^{1,p}(M, V)` have continuous representatives, and it is Fredholm
when `1 < p < ∞`. This file shows how a zeroth-order term lowers its nullity when `T` is neither
injective nor onto.

* If `T` is not injective, some smooth solution `s ≠ 0` of `D s = 0` vanishes at the points
  (`TauCeti.IsRealCauchyRiemannOperator.`
  `exists_contMDiffSection_of_not_injective_sobolevLIncidence`).
* If `T` is not onto, `1 < p < ∞`, and `h` is a smooth function whose zeros form a null set, then
  `(h α, 0)` is outside the range of `T` for some smooth `(0,1)`-form `α`
  (`TauCeti.IsRealCauchyRiemannOperator.exists_smul_notMem_range_sobolevLIncidence`).
* If `D₁` is a second smooth real Cauchy–Riemann operator and `(D₁ s, 0)` is outside the range of
  `T` for such an `s`, then the nullity of the incidence operator of `D + t (D₁ - D)` is smaller
  than that of `T` for all small `t ≠ 0`, if `1 < p < ∞`
  (`TauCeti.IsRealCauchyRiemannOperator.eventually_finrank_ker_sobolevLIncidence_lt`).

So any operator `D₁` with `D₁ s = h α` lowers the nullity. The function `h` leaves room for
geometric constraints on the zeroth-order terms: for the normal operator of a pseudoholomorphic
curve, a variation of the almost complex structure realizes `h = |s|²`, which vanishes at the zeros
of `s`.

**Proof.** The multipliers `h² / (h² + 1 / (n + 1))` are bounded by `1` and tend to `1` off the
zeros of `h`, so if all `(h α, 0)` were in the range of `T`, which is closed, all `(α, 0)` would be;
since smooth sections take arbitrary values at the points, `T` would be onto. The last statement is
the perturbation theory of Fredholm operators: the kernel of `T + t P` has the dimension of that of
`T` for a sequence of nonzero `t → 0` only if `P` maps the kernel of `T` into its range.

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.exists_smul_notMem_range_sobolevLIncidence`: multiples of a
  function whose zeros form a null set detect the cokernel, for `1 < p < ∞`.
* `TauCeti.IsRealCauchyRiemannOperator.eventually_finrank_ker_sobolevLIncidence_lt`: the nullity
  drops along a zeroth-order term that moves a kernel element off the range, for `1 < p < ∞`.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Section 3.2.
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set Function Filter
open scoped Manifold ENNReal ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealIncidencePerturbation : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M F V)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

namespace IsRealCauchyRiemannOperator

variable {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)

/-- **Multiples of a function with a null set of zeros detect the cokernel.** Let `1 < p < ∞`, let
the incidence operator of `D` at finitely many distinct points not be onto, and let `h` be a smooth
real function on `M` whose zeros form a null set. Then for some smooth `(0,1)`-form `α` the pair
`(h α, 0)` is not in its range: multiples of `h` are dense in the `(0,1)`-forms of class `Lᵖ`, the
range is closed, and the values of sections at the points are arbitrary. -/
theorem exists_smul_notMem_range_sobolevLIncidence [∀ x, ContinuousSMul ℂ (V x)] (hp : 1 < p)
    (hp_top : p ≠ ⊤) (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*}
    [Finite ι] {x : ι → M} (hx : Injective x)
    (hsurj : ¬Surjective (sobolevLIncidence A hD hDs hc x)) {h : M → ℝ}
    (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h) (hZ : IsNullSet 𝓘(ℝ, ℂ) {y | h y = 0}) :
    ∃ α β : smoothZeroOneSections F V, (∀ y, β.val y = h y • α.val y) ∧
      (smoothZeroOneSectionsToSobolev A p β, (0 : Π i, V (x i))) ∉
        (sobolevLIncidence A hD hDs hc x).range := by
  have := A.compactSpace
  have hcl := (isFredholm_sobolevLIncidence A hD hDs hp hp_top hc x).isClosed_range
  by_contra! hall
  -- First, `(α, 0)` is in the range for every smooth `α`, as a limit of the `(h g_n α, 0)`.
  have h₁ (α : smoothZeroOneSections F V) :
      (smoothZeroOneSectionsToSobolev A p α, (0 : Π i, V (x i))) ∈
        (sobolevLIncidence A hD hDs hc x).range := by
    have hε := tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
      .of_forall fun n ↦ mem_Ioi.2 (by positivity)⟩
    let g (n : ℕ) (y : M) : ℝ := h y / (h y ^ 2 + 1 / ((n : ℝ) + 1))
    have hg (n : ℕ) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (g n) :=
      hh.div₀ ((hh.pow 2).add contMDiff_const) fun y ↦ by positivity
    have hsmul {r : M → ℝ} (hr : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ r) :
        ∃ β : smoothZeroOneSections F V, ∀ y, β.val y = r y • α.val y :=
      ⟨⟨⟨fun y ↦ r y • α.val y, hr.smul_section α.val.contMDiff⟩,
        mem_smoothZeroOneSections_iff.2 fun y ↦ (mem_zeroOneFormSubmodule_iff _ y _).1
          (Submodule.smul_mem (((ofComplexManifold ℂ M).zeroOneFormSubmodule (V := V) y
            ).restrictScalars ℝ) (r y) ((mem_zeroOneFormSubmodule_iff _ y _).2
              (mem_smoothZeroOneSections_iff.1 α.property y)))⟩, fun y ↦ rfl⟩
    choose a ha using fun n ↦ hsmul (hg n)
    choose b hb using fun n ↦ hsmul (hh.mul (hg n))
    have hlim : Tendsto (fun n ↦ smoothZeroOneSectionsToSobolev A p (b n)) atTop
        (𝓝 (smoothZeroOneSectionsToSobolev A p α)) := by
      rw [tendsto_subtype_rng]
      simp only [coe_smoothZeroOneSectionsToSobolev]
      exact SobolevSection.tendsto_ofContMDiffSection_zero_of_eq_smul A.tangentHom volume hp_top
        (φ := fun n y ↦ h y * g n y) (fun n ↦ (hh.mul (hg n)).continuous)
        (fun n y ↦ Real.abs_mul_div_sq_add_le_one (h y) (by positivity)) hZ
        (fun y hy ↦ (Real.tendsto_mul_div_sq_add_nhdsGT_zero hy).comp hε) fun n y ↦ hb n y
    refine hcl.mem_of_tendsto (hlim.prodMk_nhds tendsto_const_nhds)
      (.of_forall fun n ↦ hall (a n) (b n) fun y ↦ ?_)
    rw [hb, ha, smul_smul]
    rfl
  -- By density `(g, 0)` is in the range for every `g`.
  have h₂ (g : zeroOneSobolevSections A volume p 0) :
      (g, (0 : Π i, V (x i))) ∈ (sobolevLIncidence A hD hDs hc x).range :=
    (denseRange_smoothZeroOneSectionsToSobolev A hp_top).induction_on (p := fun g ↦
      (g, (0 : Π i, V (x i))) ∈ (sobolevLIncidence A hD hDs hc x).range) g
      (hcl.preimage (.prodMk_left _)) h₁
  -- Correct the values at the points by a smooth section.
  refine hsurj fun ⟨g, v⟩ ↦ ?_
  obtain ⟨s, hs⟩ := ContMDiffSection.exists_forall_apply_eq (I := 𝓘(ℝ, ℂ)) (F := F) (n := ∞) hx v
  set w := SobolevSection.ofContMDiffSection A volume p 1 ⟨s, s.contMDiff.of_le (by simp)⟩
  obtain ⟨w', hw'⟩ := h₂ (g - hD.sobolevL A hDs volume p w)
  refine ⟨w' + w, ?_⟩
  rw [map_add]
  refine (congrArg₂ (· + ·) hw' (sobolevLIncidence_apply A hD hDs hc x w)).trans ?_
  refine Prod.ext (sub_add_cancel _ _) (funext fun i ↦ ?_)
  simp [w, SobolevSection.toSection_ofContMDiffSection, hs]

/-- **A zeroth-order term moving a kernel element off the range lowers the nullity.** Let
`1 < p < ∞`, let `s` be a smooth solution of `D s = 0` vanishing at finitely many points, and let
`D₁` be a second smooth real Cauchy–Riemann operator such that `(D₁ s, 0)` is not in the range of
the incidence operator of `D` at the points. Then for all `t ≠ 0` close to `0`, if `D + t (D₁ - D)`
is a smooth real Cauchy–Riemann operator, the kernel of its incidence operator at the points has
smaller dimension than that of `D`. -/
theorem eventually_finrank_ker_sobolevLIncidence_lt [∀ x, ContinuousSMul ℂ (V x)] (hp : 1 < p)
    (hp_top : p ≠ ⊤) (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*}
    [Finite ι] {x : ι → M} {D₁ : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hD₁ : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D₁)
    (hD₁s : ContMDiffCovariantDerivativeOn F ∞ D₁ univ) {s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯}
    (hs : D s = 0) (hsx : ∀ i, s (x i) = 0)
    (hmem : (smoothZeroOneSectionsToSobolev A p (hD₁.smoothL hD₁s s), (0 : Π i, V (x i))) ∉
      (sobolevLIncidence A hD hDs hc x).range) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ {D' : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
      (hD' : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D')
      (hD's : ContMDiffCovariantDerivativeOn F ∞ D' univ),
      (∀ σ, D' σ = D σ + t • (D₁ σ - D σ)) →
        finrank ℝ (sobolevLIncidence A hD' hD's hc x).ker <
          finrank ℝ (sobolevLIncidence A hD hDs hc x).ker := by
  have := VectorBundle.finiteDimensional_pi ℝ F V x
  have (i : ι) : T2Space (V (x i)) := FiberBundle.t2Space F V (x i)
  set w := SobolevSection.ofContMDiffSection A volume p 1 ⟨s, s.contMDiff.of_le (by simp)⟩
  have hw : hD.sobolevL A hDs volume p w = 0 :=
    sobolevL_ofContMDiffSection_eq_zero A hD hDs (congrFun hs)
  have hwx : ContinuousLinearMap.pi (fun i ↦ SobolevSection.evalL hc (x i)) w = 0 :=
    funext fun i ↦ by simp [w, SobolevSection.toSection_ofContMDiffSection, hsx]
  rw [← sobolevL_ofContMDiffSection A hD₁ hD₁s s, sobolevLIncidence_def] at hmem
  have hF := isFredholm_sobolevL A hD hDs (p := p) hp hp_top
  have hdrop := hF.eventually_finrank_ker_prod_add_smul_lt
    (P := hD₁.sobolevL A hD₁s volume p - hD.sobolevL A hDs volume p) hw hwx
    (by simpa [hw] using hmem)
  filter_upwards [hdrop] with t ht D' hD' hD's hD't
  rwa [sobolevLIncidence_def, sobolevLIncidence_def,
    sobolevL_eq_add_smul_sub A hD hDs volume p hD₁ hD₁s hD' hD's t hD't]

end IsRealCauchyRiemannOperator

end TauCeti
