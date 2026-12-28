/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Incidence
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.SmoothCokernel
import TauCeti.Analysis.Fredholm.ConstantNullity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.MultiplierLimit
import TauCeti.Topology.VectorBundle.FiniteDimensional

/-!
# Lowering the nullity of an incidence operator by a zeroth-order term

Let `D` be a smooth real Cauchy–Riemann operator on a complex vector bundle `V` over a compact
Riemann surface `M`, and let `x i` be finitely many distinct points of `M`. The incidence operator
`T = (D_p, ev)` (`TauCeti.IsRealCauchyRiemannOperator.sobolevLIncidence`) is Fredholm. This file
shows how a zeroth-order term lowers its nullity when `T` is neither injective nor onto.

* If `T` is not injective, some smooth solution `s ≠ 0` of `D s = 0` vanishes at the points
  (`TauCeti.IsRealCauchyRiemannOperator.`
  `exists_contMDiffSection_of_not_injective_sobolevLIncidence`).
* If `T` is not onto and `h` is a smooth function with countably many zeros, then `(h α, 0)` is
  outside the range of `T` for some smooth `(0,1)`-form `α`
  (`TauCeti.IsRealCauchyRiemannOperator.exists_smul_notMem_range_sobolevLIncidence`).
* If `D₁` is a second smooth real Cauchy–Riemann operator and `(D₁ s, 0)` is outside the range of
  `T` for such an `s`, then the nullity of the incidence operator of `D + t (D₁ - D)` is smaller
  than that of `T` for all small `t ≠ 0`
  (`TauCeti.IsRealCauchyRiemannOperator.eventually_finrank_ker_sobolevLIncidence_lt`).

So any operator `D₁` with `D₁ s = h α` lowers the nullity. The function `h` leaves room for
geometric constraints on the zeroth-order terms: for the normal operator of a pseudoholomorphic
curve, a variation of the almost complex structure realizes `h = |s|²`, which vanishes at the zeros
of `s`.

**Proof.** The multipliers `h² / (h² + 1 / (n + 1))` are bounded by `1` and tend to `1` off the
zeros of `h`, so if all `(h α, 0)` were in the range of `T`, which is closed, all `(α, 0)` would be;
since smooth sections take arbitrary values at the points, `T` would be onto. The last statement is
the perturbation theory of Fredholm operators: the kernel of `T + t P` has the dimension of that of
`T` for a sequence `t → 0` only if `P` maps the kernel of `T` into its range.

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.finrank_ker_sobolevLIncidence_eq`: the nullity of the
  incidence operator does not depend on the exponent and the atlas.
* `TauCeti.IsRealCauchyRiemannOperator.exists_smul_notMem_range_sobolevLIncidence`: multiples of a
  function with countably many zeros detect the cokernel.
* `TauCeti.IsRealCauchyRiemannOperator.eventually_finrank_ker_sobolevLIncidence_lt`: the nullity
  drops along a zeroth-order term that moves a kernel element off the range.
* `TauCeti.IsRealCauchyRiemannOperator.sobolevLIncidence_bijective_of_index_eq`: at index zero, an
  incidence operator of maximal rank is bijective.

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

/-- The functions `r ↦ r (r / (r² + 1 / (n + 1)))` tend to `1` off zero. -/
private theorem tendsto_mul_div_sq_add_one_div {r : ℝ} (hr : r ≠ 0) :
    Tendsto (fun n : ℕ ↦ r * (r / (r ^ 2 + 1 / ((n : ℝ) + 1)))) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ ↦ r * (r / (r ^ 2 + 1 / ((n : ℝ) + 1)))) atTop
      (𝓝 (r * (r / (r ^ 2 + 0)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.div
      (tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat) (by simpa using hr))
  rwa [add_zero, ← mul_div_assoc, ← sq, div_self (pow_ne_zero 2 hr)] at h

/-- The function `r ↦ r (r / (r² + ε))`, for `ε > 0`, is bounded by `1`. -/
private theorem norm_mul_div_sq_add_le_one (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ‖r * (r / (r ^ 2 + ε))‖ ≤ 1 := by
  rw [← mul_div_assoc, ← sq, Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
  linarith

/-- **The nullity of a constrained operator drops off the range.** Let `D` be Fredholm, `L` a
continuous linear map to a finite-dimensional space, and `ξ` a vector with `D ξ = 0` and `L ξ = 0`.
If `(D₁ ξ, 0)` is not in the range of `(D, L)`, then for `t ≠ 0` close to `0` the kernel of
`(D + t (D₁ - D), L)` has smaller dimension than that of `(D, L)`. -/
private theorem eventually_finrank_ker_prod_lt {E Y Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    [ContinuousSMul ℝ Z] [T2Space Z] [FiniteDimensional ℝ Z] {D D₁ : E →L[ℝ] Y} {L : E →L[ℝ] Z}
    (hD : D.IsFredholm) {ξ : E} (hξ : D ξ = 0) (hL : L ξ = 0)
    (h : (D₁ ξ, (0 : Z)) ∉ (D.prod L).range) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      finrank ℝ ((D + t • (D₁ - D)).prod L).ker < finrank ℝ (D.prod L).ker := by
  -- Read the constraint in coordinates, so that the target is a Banach space.
  let e : Z ≃L[ℝ] (Fin (finrank ℝ Z) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let L' : E →L[ℝ] (Fin (finrank ℝ Z) → ℝ) := (e : Z →L[ℝ] (Fin (finrank ℝ Z) → ℝ)).comp L
  have hker (S : E →L[ℝ] Y) : (S.prod L').ker = (S.prod L).ker := by
    ext u
    simp [L']
  have hF : (D.prod L').IsFredholm :=
    ContinuousLinearMap.isFredholm_prod_iff.2 hD
  have hdrop := hF.eventually_finrank_ker_add_smul_lt (ξ := ξ) (P := (D₁ - D).prod 0)
    (by simp [L', hξ, hL]) (by
      rintro ⟨u, hu⟩
      refine h ⟨u, ?_⟩
      simpa [L', Prod.ext_iff, hξ] using hu)
  filter_upwards [hdrop] with t ht
  rw [← hker, ← hker]
  have hadd : (D + t • (D₁ - D)).prod L' = D.prod L' + t • (D₁ - D).prod 0 := by
    ext u : 1
    simp
  rwa [hadd]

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

/-- **The nullity of an incidence operator does not depend on its realization.** The kernel of the
incidence operator of `D` at points `x i` consists of the smooth solutions of `D s = 0` vanishing at
the points, so its dimension is the same for all exponents above `1` and all finite bundle
atlases. -/
theorem finrank_ker_sobolevLIncidence_eq (hp : 1 < p)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1)
    (A' : FiniteBundleAtlas ℂ M F V) {p' : ℝ≥0∞} [Fact (1 ≤ p')] (hp' : 1 < p')
    (hc' : SobolevSection.HasContinuousRepresentatives A' volume p' 1) {ι : Type*} (x : ι → M) :
    finrank ℝ (sobolevLIncidence A hD hDs hc x).ker =
      finrank ℝ (sobolevLIncidence A' hD hDs hc' x).ker := by
  -- Pull the kernel back to the space of `C¹` sections.
  have key {B : FiniteBundleAtlas ℂ M F V} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q)
      (hB : SobolevSection.HasContinuousRepresentatives B volume q 1) :
      finrank ℝ ((sobolevLIncidence B hD hDs hB x).ker.comap
          (SobolevSection.ofContMDiffSection B volume q 1)) =
        finrank ℝ (sobolevLIncidence B hD hDs hB x).ker := by
    have hmap : ((sobolevLIncidence B hD hDs hB x).ker.comap
        (SobolevSection.ofContMDiffSection B volume q 1)).map
          (SobolevSection.ofContMDiffSection B volume q 1) =
        (sobolevLIncidence B hD hDs hB x).ker := by
      refine le_antisymm (Submodule.map_comap_le _ _) fun w hw ↦ ?_
      obtain ⟨s, hs, rfl, -⟩ := exists_contMDiff_of_sobolevL_eq_zero B hD hDs hq
        ((mem_ker_sobolevLIncidence_iff B hD hDs hB x).1 hw).1
      exact ⟨_, hw, rfl⟩
    exact ((Submodule.equivMapOfInjective _
      (SobolevSection.ofContMDiffSection_injective B volume q 1) _).trans
        (LinearEquiv.ofEq _ _ hmap)).finrank_eq
  have hmem {B : FiniteBundleAtlas ℂ M F V} {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q)
      (hB : SobolevSection.HasContinuousRepresentatives B volume q 1)
      (s : Cₛ^((1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); F, V⟯) :
      s ∈ (sobolevLIncidence B hD hDs hB x).ker.comap
          (SobolevSection.ofContMDiffSection B volume q 1) ↔
        (∀ y, D s y = 0) ∧ ∀ i, s (x i) = 0 := by
    rw [Submodule.mem_comap, mem_ker_sobolevLIncidence_iff,
      ← ofContMDiffSection_mem_ker_sobolevL_iff B hD hDs hq,
      SobolevSection.toSection_ofContMDiffSection]
    rfl
  rw [← key hp hc, ← key hp' hc', show (sobolevLIncidence A hD hDs hc x).ker.comap
      (SobolevSection.ofContMDiffSection A volume p 1) =
        (sobolevLIncidence A' hD hDs hc' x).ker.comap
          (SobolevSection.ofContMDiffSection A' volume p' 1) from
    Submodule.ext fun s ↦ (hmem hp hc s).trans (hmem hp' hc' s).symm]

variable (F V) in
omit [IsManifold 𝓘(ℂ) ∞ M] [FiniteDimensional ℝ F] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] in
/-- Smooth sections take arbitrary values at finitely many distinct points. -/
private theorem exists_contMDiffSection_forall_apply_eq [SigmaCompactSpace M]
    [IsManifold 𝓘(ℝ, ℂ) ∞ M] {ι : Type*} [Finite ι] {x : ι → M}
    (hx : Injective x) (v : Π i, V (x i)) : ∃ s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯, ∀ i, s (x i) = v i := by
  obtain ⟨s, hs, -⟩ := IsClosed.exists_contMDiffSection_extension (J := 𝓘(ℝ, ℂ)) (F := F)
    (n := ⊤) (f := x) (K := univ) (U := univ) (V := V) (toFinite _).isClosed isOpen_univ
    (subset_univ _) v fun i _ ↦ by
      obtain ⟨s, hs, hsi⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, ℂ) F ∞ (v i)
      refine ⟨(x '' {i}ᶜ)ᶜ, (toFinite _).isClosed.isOpen_compl.mem_nhds ?_, s, hs.contMDiffOn, ?_⟩
      · rintro ⟨j, hj, hji⟩
        exact hj (hx hji)
      · intro j _ hj
        obtain rfl : j = i := not_not.1 fun hne ↦ hj ⟨j, hne, rfl⟩
        exact hsi
  exact ⟨s, fun i ↦ hs i (mem_univ i)⟩

/-- **Multiples of a function with countably many zeros detect the cokernel.** Let the incidence
operator of `D` at finitely many distinct points not be onto, and let `h` be a smooth real function
on `M` with countably many zeros. Then for some smooth `(0,1)`-form `α` the pair `(h α, 0)` is not
in its range: multiples of `h` are dense in the `(0,1)`-forms of class `Lᵖ`, the range is closed,
and the values of sections at the points are arbitrary. -/
theorem exists_smul_notMem_range_sobolevLIncidence [∀ x, ContinuousSMul ℂ (V x)] (hp : 1 < p)
    (hp_top : p ≠ ⊤) (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*}
    [Finite ι] {x : ι → M} (hx : Injective x)
    (hsurj : ¬Surjective (sobolevLIncidence A hD hDs hc x)) {h : M → ℝ}
    (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h) (hZ : {y | h y = 0}.Countable) :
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
        (fun n y ↦ norm_mul_div_sq_add_le_one (h y) (by positivity)) hZ
        (fun y hy ↦ tendsto_mul_div_sq_add_one_div hy) fun n y ↦ hb n y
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
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_apply_eq F V hx v
  set w := SobolevSection.ofContMDiffSection A volume p 1 ⟨s, s.contMDiff.of_le (by simp)⟩
  obtain ⟨w', hw'⟩ := h₂ (g - hD.sobolevL A hDs volume p w)
  refine ⟨w' + w, ?_⟩
  rw [map_add]
  refine (congrArg₂ (· + ·) hw' (sobolevLIncidence_apply A hD hDs hc x w)).trans ?_
  refine Prod.ext (sub_add_cancel _ _) (funext fun i ↦ ?_)
  simp [w, SobolevSection.toSection_ofContMDiffSection, hs]

/-- **Maximal rank and index zero give bijectivity.** If the index of `D_p` is the real dimension
`2 n · #ι` of the space of values at the points, where `n` is the complex rank of `V`, an incidence
operator that is injective or onto is bijective. -/
theorem sobolevLIncidence_bijective_of_index_eq (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*} [Finite ι]
    {x : ι → M} (hind : (hD.sobolevL A hDs volume p).index = 2 * finrank ℂ F * Nat.card ι)
    (h : Injective (sobolevLIncidence A hD hDs hc x) ∨
      Surjective (sobolevLIncidence A hD hDs hc x)) :
    Bijective (sobolevLIncidence A hD hDs hc x) := by
  have hF := isFredholm_sobolevLIncidence A hD hDs hp hp_top hc x
  have h0 : (sobolevLIncidence A hD hDs hc x).index = 0 := by
    rw [index_sobolevLIncidence A hD hDs hp hp_top hc x, hind, sub_self]
  have := hF.finite_coker
  exact h.elim (ContinuousLinearMap.bijective_of_injective_of_index_eq_zero _ · h0)
    (ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero _ hF.finite_ker · h0)

/-- **Smooth solutions behind a non-injective incidence operator.** If the incidence operator of `D`
at points `x i` is not injective, there is a smooth solution of `D s = 0`, not identically zero,
vanishing at all the points. -/
theorem exists_contMDiffSection_of_not_injective_sobolevLIncidence
    (hp : 1 < p) (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι : Type*}
    {x : ι → M} (hinj : ¬Injective (sobolevLIncidence A hD hDs hc x)) :
    ∃ s : Cₛ^∞⟮𝓘(ℝ, ℂ); F, V⟯, D s = 0 ∧ (∀ i, s (x i) = 0) ∧ ∃ y, s y ≠ 0 := by
  obtain ⟨w, hw, hw0⟩ : ∃ w, sobolevLIncidence A hD hDs hc x w = 0 ∧ w ≠ 0 := by
    by_contra! h
    exact hinj ((injective_iff_map_eq_zero _).2 h)
  obtain ⟨hDw, hwx⟩ := (mem_ker_sobolevLIncidence_iff A hD hDs hc x).1 hw
  obtain ⟨s, hs, rfl, hDs0⟩ := exists_contMDiff_of_sobolevL_eq_zero A hD hDs hp hDw
  refine ⟨⟨s, hs⟩, funext hDs0, fun i ↦ ?_, ?_⟩
  · simpa [SobolevSection.toSection_ofContMDiffSection] using hwx i
  · by_contra! h
    refine hw0 ((congrArg _ ?_).trans (map_zero _))
    exact ContMDiffSection.ext h

/-- **A zeroth-order term moving a kernel element off the range lowers the nullity.** Let `s` be a
smooth solution of `D s = 0` vanishing at finitely many points, and let `D₁` be a second smooth real
Cauchy–Riemann operator such that `(D₁ s, 0)` is not in the range of the incidence operator of `D`
at the points. Then for all `t ≠ 0` close to `0`, if `D + t (D₁ - D)` is a smooth real
Cauchy–Riemann operator, the kernel of its incidence operator at the points has smaller dimension
than that of `D`. -/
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
  have hdrop := eventually_finrank_ker_prod_lt hF hw hwx hmem
  filter_upwards [hdrop] with t ht D' hD' hD's hD't
  rwa [sobolevLIncidence_def, sobolevLIncidence_def,
    sobolevL_eq_add_smul_sub A hD hDs volume p hD₁ hD₁s hD' hD's t hD't]

end IsRealCauchyRiemannOperator

end TauCeti
