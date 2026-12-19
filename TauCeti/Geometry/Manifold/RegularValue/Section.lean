/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue

import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Slice
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Local sections through regular points

Let `f : M → N` be a `C^n` map, `1 ≤ n`, from a boundaryless manifold to a manifold modelled on a
finite-dimensional real space, and let `x` be a regular point of `f`. Then `f` has a `C^n` local
section through `x`: a map `s`, `C^n` on an open neighbourhood `t` of `f x`, with `s (f x) = x` and
`f (s y) = y` for `y ∈ t` (`TauCeti.IsRegularPoint.exists_contMDiffOn_section`). Conversely, for
general manifolds over any nontrivially normed field, any point in the image of a `C^n` local
section (`n ≠ 0`) where `f` is `C^n` is a regular point
(`TauCeti.isRegularPoint_of_contMDiffOn_section`).

For a map `f : M → V` into a finite-dimensional real space, `C^n` near `x`, and a linear map
`L : V × K → T_x M` with `df_x (L (a, b)) = a`, the sections can moreover be chosen as a family
`s (a, b)` with `f (s (a, b)) = a`, parametrised by the extra slice coordinates `b ∈ K`, whose
differential at `(f x, 0)` is `L` up to a linear isomorphism of `V × K`
(`TauCeti.exists_contMDiffOn_section_prod_mfderiv_eq_comp`).

Such sections show that near a regular point the level sets of `f` are transverse to a smooth
family of points meeting each level once. For instance, a group action preserving `f` whose orbits
fill out the tangent spaces of the levels sweeps out a neighbourhood from the section.

## Main results

* `TauCeti.IsRegularPoint.exists_contMDiffOn_section`: a `C^n` map has a `C^n` local section
  through each of its regular points.
* `TauCeti.exists_contMDiffOn_section_prod_mfderiv_eq_comp`: a family of `C^n` local sections of a
  map into a vector space along a chart slice with prescribed differential.
* `TauCeti.isRegularPoint_of_contMDiffOn_section`: a `C^n` map admitting a `C^n` local section
  (`n ≠ 0`) is regular at points of the section.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 4.26 (local section theorem).
-/

public section

open Function Set
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : WithTop ℕ∞} [IsManifold I n M] {u : Set M} {x : M}

/-- The local section theorem for maps into a finite-dimensional real space. -/
private theorem IsRegularPoint.exists_contMDiffOn_section_normedSpace
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {f : M → V}
    (hreg : IsRegularPoint I 𝓘(ℝ, V) f x)
    (hf : ContMDiffOn I 𝓘(ℝ, V) n f u) (hu : IsOpen u) (hx : x ∈ u) (hn : 1 ≤ n) :
    ∃ t : Set V, IsOpen t ∧ f x ∈ t ∧ ∃ s : V → M, s (f x) = x ∧
      ContMDiffOn 𝓘(ℝ, V) I n s t ∧ ∀ y ∈ t, f (s y) = y := by
  set e := extChartAt I x with he
  -- A linear right inverse `A` of the surjective derivative `D = df_x`, read on the model spaces.
  set D : E →L[ℝ] V := mfderiv I 𝓘(ℝ, V) f x
  obtain ⟨A₀, hA₀⟩ := (D : E →ₗ[ℝ] V).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (isRegularPoint_iff.1 hreg))
  set A : V →L[ℝ] E := LinearMap.toContinuousLinearMap A₀
  have hfA (w : V) : D (A w) = w := LinearMap.congr_fun hA₀ w
  -- The transversal `γ w = e⁻¹ (e x + A w)` through `x`, read in the chart at `x`.
  set γ : V → M := fun w ↦ e.symm (e x + A w) with hγ
  have hγ0 : γ 0 = x := by simp [hγ, he]
  set s₀ : Set V := (fun w ↦ e x + A w) ⁻¹' (e.target ∩ e.symm ⁻¹' u) with hs₀
  have hs₀open : IsOpen s₀ :=
    ((continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
      hu).preimage (continuous_const.add A.continuous)
  have hs₀0 : (0 : V) ∈ s₀ := by
    simp only [hs₀, mem_preimage, map_zero, add_zero, mem_inter_iff]
    exact ⟨mem_extChartAt_target x, by simpa [he] using hx⟩
  have hγs : ContMDiffOn 𝓘(ℝ, V) I n γ s₀ :=
    (contMDiffOn_extChartAt_symm_add x A).mono fun _ hw ↦ hw.1
  -- Since `df_x ∘ A = id`, the slice theorem makes `f ∘ γ` a local diffeomorphism at `0`.
  have hL : IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V) n (f ∘ γ) 0 :=
    isLocalDiffeomorphAt_comp_extChartAt_symm_add hn hu hf hx (L := A)
      (fun a b h ↦ (hfA a).symm.trans (h.trans (hfA b)))
  set h := hL.localInverse with hh
  have hfγ0 : (f ∘ γ) 0 = f x := by simp [hγ0]
  have hh0 : h (f x) = 0 := by
    rw [← hfγ0, hh, hL.localInverse_left_inv hL.localInverse_mem_target]
  refine ⟨h.source ∩ h ⁻¹' s₀,
    hL.contMDiffOn_localInverse.continuousOn.isOpen_inter_preimage h.open_source hs₀open,
    ⟨hfγ0 ▸ hL.localInverse_mem_source, by rw [mem_preimage, hh0]; exact hs₀0⟩,
    γ ∘ h, by rw [comp_apply, hh0, hγ0], ?_, fun y hy ↦ ?_⟩
  · exact hγs.comp (hL.contMDiffOn_localInverse.mono inter_subset_left) fun y hy ↦ hy.2
  · exact hL.localInverse_right_inv hy.1

/-- **Local sections through regular points.** Let `f` be a map from a boundaryless manifold to a
manifold modelled on a finite-dimensional real space which is `C^n`, `1 ≤ n`, on an open set `u`,
and let `x ∈ u` be a regular point of `f`. Then there are an open neighbourhood `t` of `f x` and a
map `s`, `C^n` on `t`, such that `s (f x) = x` and `f (s y) = y` for every `y ∈ t`. -/
theorem IsRegularPoint.exists_contMDiffOn_section [IsManifold J n N] {f : M → N}
    (hreg : IsRegularPoint I J f x) (hf : ContMDiffOn I J n f u) (hu : IsOpen u) (hx : x ∈ u)
    (hn : 1 ≤ n) :
    ∃ t : Set N, IsOpen t ∧ f x ∈ t ∧ ∃ s : N → M, s (f x) = x ∧
      ContMDiffOn J I n s t ∧ ∀ y ∈ t, f (s y) = y := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  have : IsManifold J 1 N := IsManifold.of_le hn
  set φ := extChartAt J (f x) with hφ
  -- Read `f` in the chart at `f x`, on the open set `u'` of points of `u` mapped into the chart.
  set u' := u ∩ f ⁻¹' φ.source
  have hu'o : IsOpen u' := hf.continuousOn.isOpen_inter_preimage hu (isOpen_extChartAt_source _)
  have hxu' : x ∈ u' := ⟨hx, mem_extChartAt_source _⟩
  have hφs : ContMDiffOn J 𝓘(ℝ, F) n φ φ.source := by
    rw [extChartAt_source]; exact contMDiffOn_extChartAt
  have hg : ContMDiffOn I 𝓘(ℝ, F) n (φ ∘ f) u' :=
    hφs.comp (hf.mono inter_subset_left) fun _ hy ↦ hy.2
  -- The chart has the identity derivative at `f x`, so `x` is a regular point of `φ ∘ f`.
  have hgreg : IsRegularPoint I 𝓘(ℝ, F) (φ ∘ f) x := by
    have hfd : MDifferentiableAt I J f x :=
      (hf.contMDiffAt (hu.mem_nhds hx)).mdifferentiableAt hn0
    rw [isRegularPoint_iff, mfderiv_comp x
      (mdifferentiableAt_extChartAt (mem_chart_source G (f x))) hfd, hφ, mfderiv_extChartAt_self]
    exact isRegularPoint_iff.1 hreg
  obtain ⟨t₀, ht₀, hxt₀, s₀, hs₀x, hs₀, hgs₀⟩ :=
    hgreg.exists_contMDiffOn_section_normedSpace hg hu'o hxu' hn
  simp only [Function.comp_apply] at hxt₀ hs₀x hgs₀
  -- Shrink `t₀` so that `s₀` lands in `u'`, then pull it back to `N` by the chart.
  set t₁ := t₀ ∩ s₀ ⁻¹' u'
  have ht₁o : IsOpen t₁ := hs₀.continuousOn.isOpen_inter_preimage ht₀ hu'o
  have hxt₁ : φ (f x) ∈ t₁ := ⟨hxt₀, by rw [mem_preimage, hs₀x]; exact hxu'⟩
  refine ⟨φ.source ∩ φ ⁻¹' t₁,
    (continuousOn_extChartAt _).isOpen_inter_preimage (isOpen_extChartAt_source _) ht₁o,
    ⟨mem_extChartAt_source _, hxt₁⟩, s₀ ∘ φ, hs₀x, ?_, fun y hy ↦ ?_⟩
  · exact (hs₀.mono inter_subset_left).comp (hφs.mono inter_subset_left) fun _ hy ↦ hy.2
  · rw [Function.comp_apply]
    exact φ.injOn (mem_preimage.1 hy.2.2.2) hy.1 (hgs₀ (φ y) hy.2.1)

/-- If `s : B → P` is a `C^n` local section (`n ≠ 0`) of `p : P → B` on an open neighbourhood `U`
of `b` and `p` is `C^n` at `s b`, then `s b` is a regular point of `p`. -/
theorem isRegularPoint_of_contMDiffOn_section {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {EP : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
    {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
    {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
    {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
    {n : ℕ∞ω} (hn : n ≠ 0) {p : P → B}
    {U : Set B} (hU : IsOpen U) {s : B → P} (hs_smooth : ContMDiffOn IB IP n s U)
    (hs : ∀ b' ∈ U, p (s b') = b') {b : B} (hb : b ∈ U)
    (hp : ContMDiffAt IP IB n p (s b)) :
    IsRegularPoint IP IB p (s b) :=
  isRegularPoint_iff.2 ((hp.mdifferentiableAt hn).surjective_mfderiv_of_eventuallyEq_id
    ((hs_smooth.contMDiffAt (hU.mem_nhds hb)).mdifferentiableAt hn)
    (Filter.eventually_of_mem (hU.mem_nhds hb) hs))

/-- **Sections of a smooth map along a chart slice.** Let `f : M → V` be `C^n`, `1 ≤ n`, on an
open neighbourhood `u` of `x`, and `L : V × K → T_x M` linear with `df_x (L (a, b)) = a`. Then
over an open neighbourhood of `(f x, 0)` there is a `C^n` map `s` through `s (f x, 0) = x` with
`f (s (a, b)) = a`, whose differential at `(f x, 0)` is `L` precomposed with a linear isomorphism.
It is the chart slice
`ψ v = φ⁻¹(φ x + L v)` reparametrised by the local inverse of `v ↦ (f (ψ v), v.2)`, whose
differential at `0` is the identity. -/
theorem exists_contMDiffOn_section_prod_mfderiv_eq_comp
    {V K : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] {f : M → V}
    (hf : ContMDiffOn I 𝓘(ℝ, V) n f u) (hu : IsOpen u) (hx : x ∈ u) (hn : 1 ≤ n)
    {L : V × K →L[ℝ] E}
    (hL : ∀ p, mfderiv I 𝓘(ℝ, V) f x (L p) = p.1) :
    ∃ W : Set (V × K), IsOpen W ∧ (f x, 0) ∈ W ∧ ∃ s : V × K → M, s (f x, 0) = x ∧
      ContMDiffOn 𝓘(ℝ, V × K) I n s W ∧ (∀ p ∈ W, f (s p) = p.1) ∧
      ∃ T : (V × K) ≃L[ℝ] (V × K),
        mfderiv 𝓘(ℝ, V × K) I s (f x, 0) = L.comp (T : V × K →L[ℝ] V × K) := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  -- The chart slice `ψ v = φ⁻¹(φ x + L v)`, on the parameters `D` it sends into the chart target
  -- and into `u`, and the map `F v = (f (ψ v), v.2)`.
  let ψ : V × K → M := fun v ↦ (extChartAt I x).symm (extChartAt I x x + L v)
  let D : Set (V × K) := {v | extChartAt I x x + L v ∈ (extChartAt I x).target} ∩ ψ ⁻¹' u
  have hψS : ContMDiffOn 𝓘(ℝ, V × K) I n ψ _ := contMDiffOn_extChartAt_symm_add x L
  have hDψ : IsOpen D := hψS.continuousOn.isOpen_inter_preimage
    (isOpen_setOf_extChartAt_add_mem_target (I := I) x L) hu
  have hψ0 : ψ 0 = x := by simp [ψ]
  have h0 : (0 : V × K) ∈ D :=
    ⟨zero_mem_setOf_extChartAt_add_mem_target (I := I) x L, by rw [mem_preimage, hψ0]; exact hx⟩
  have hψ : ContMDiffOn 𝓘(ℝ, V × K) I n ψ D := hψS.mono inter_subset_left
  have hψ' := hasMFDerivAt_extChartAt_symm_add (I := I) x L
  let F : V × K → V × K := fun v ↦ (f (ψ v), v.2)
  have hF : ContMDiffOn 𝓘(ℝ, V × K) 𝓘(ℝ, V × K) n F D :=
    ((contMDiffOn_iff_contDiffOn.1 (hf.comp hψ fun _ hv ↦ hv.2)).prodMk
      contDiffOn_snd).contMDiffOn
  -- `F` has differential the identity at `0`, so it is a local diffeomorphism there.
  have hF' : HasFDerivAt F (ContinuousLinearMap.id ℝ (V × K)) 0 := by
    have hfx : HasMFDerivAt I 𝓘(ℝ, V) f (ψ 0) (mfderiv I 𝓘(ℝ, V) f x) := by
      rw [hψ0]
      exact ((hf.contMDiffAt (hu.mem_nhds hx)).mdifferentiableAt hn0).hasMFDerivAt
    have hcomp := hfx.comp 0 hψ'
    rw [hasMFDerivAt_iff_hasFDerivAt] at hcomp
    exact (hcomp.prodMk hasFDerivAt_snd).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ Prod.ext (hL v) rfl)
  obtain ⟨Φ, h0Φ, hΦD, hFΦ⟩ := (isLocalDiffeomorphAt_of_injective_mfderiv hF hDψ h0
    BoundarylessManifold.isInteriorPoint hn
    (by rw [hF'.hasMFDerivAt.mfderiv]; exact injective_id) rfl).exists_partialDiffeomorph_eqOn
    (hDψ.mem_nhds h0)
  have hF0 : F 0 = (f x, 0) := by simp [F, hψ0]
  have hp₀ : (f x, (0 : K)) ∈ Φ.target := by
    have := Φ.map_source h0Φ
    rwa [← hFΦ h0Φ, hF0] at this
  have hΦ0 : Φ.symm (f x, 0) = 0 := by
    rw [← hF0, hFΦ h0Φ]
    exact Φ.left_inv h0Φ
  -- The section `ψ ∘ Φ⁻¹`, whose differential at `(f x, 0)` is `L ∘ dΦ⁻¹`.
  have hΦd := Φ.symm.isLocalDiffeomorphAt _ _ _ hp₀
  have hψd : mfderiv 𝓘(ℝ, V × K) I ψ (Φ.symm (f x, 0)) = L := by
    rw [hΦ0]
    exact hψ'.mfderiv
  have hd := mfderiv_comp_of_eq hψ'.mdifferentiableAt (hΦd.mdifferentiableAt hn0) hΦ0
  rw [hψd] at hd
  refine ⟨Φ.target, Φ.open_target, hp₀, ψ ∘ Φ.symm, (congrArg ψ hΦ0).trans hψ0,
    hψ.comp Φ.symm.contMDiffOn fun p hp ↦ hΦD (Φ.map_target hp),
    fun p hp ↦ congrArg Prod.fst ((hFΦ (Φ.map_target hp)).trans (Φ.right_inv hp)),
    hΦd.mfderivToContinuousLinearEquiv hn0, ?_⟩
  rw [hd]
  exact congrArg L.comp (hΦd.mfderivToContinuousLinearEquiv_coe hn0).symm

end TauCeti
