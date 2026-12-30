/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Isotropic
public import TauCeti.Geometry.Symplectic.Lagrangian.Manifold
public import TauCeti.Geometry.Symplectic.Liouville.IdealBoundary.Contact.Basic
public import TauCeti.Geometry.Symplectic.Liouville.IdealBoundary.Cylindrical
import TauCeti.Geometry.Manifold.MFDeriv.OfCompLeft
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# The boundary at infinity of a cylindrical Lagrangian is Legendrian

Let `M` be a Liouville manifold with Liouville form `α` and Liouville field `Z`, and let `L ⊆ M` be
an embedded Lagrangian, or more generally isotropic, submanifold which is cylindrical at infinity.

* The Liouville form vanishes on `L` near infinity, because `Z` is tangent to `L` there:
  `TauCeti.SmoothTwoForm.IsNondegenerate.IsIsotropicMap.apply_mfderiv_eq_zero_of_flowOf_mem_range`.
* A `C¹` map which parametrizes the boundary at infinity `∂∞L` is tangent to the contact structure
  of the ideal contact boundary
  (`TauCeti.IsLiouvilleSection.isHorizontalMap_of_range_eq_liouvilleBoundaryAtInfinity`).
* A smooth embedding which parametrizes `∂∞L`, with source of the dimension of a Legendrian
  submanifold, is a Legendrian embedding
  (`TauCeti.IsLiouvilleSection.isLegendrianEmbedding_of_range_eq_liouvilleBoundaryAtInfinity`).

The smooth structure and the contact form of `∂∞M` are those of a section of the Liouville flow.

## References

* S. Ganatra, J. Pardon, V. Shende, *Covariantly functorial wrapped Floer theory on Liouville
  sectors*, Publ. Math. IHÉS 131 (2020), Section 2.2.
-/

public section

open Filter Module Set
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {σ : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}
  {Z : (x : M) → TangentSpace I x}
  {E₁ H₁ N : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {K : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace N] [ChartedSpace H₁ N] {f : N → M}

/-- **The Liouville form vanishes on a cylindrical Lagrangian near infinity**: for an isotropic
embedding `f`, it vanishes on the tangent space of the image at each point whose forward Liouville
trajectory starts out in the image. There the Liouville field `Z` is tangent to the image, so
`α(v) = σ(Z, v) = 0` for tangent vectors `v`.

`TauCeti.IsLiouvilleDomain.apply_eq_zero_of_eventually_flowOf_mem` is a version for the tangent
cones of a subset, which needs the trajectory to lie in the subset for small negative times too. -/
theorem SmoothTwoForm.IsNondegenerate.IsIsotropicMap.apply_mfderiv_eq_zero_of_flowOf_mem_range
    {hσ : σ.IsNondegenerate} (hL : hσ.IsIsotropicMap K f) (hf : Manifold.IsSmoothEmbedding K I ∞ f)
    (hZs : ContMDiff I I.tangent 1 (T% Z)) (hc : IsCompleteVectorField Z)
    (hZ : RoughForm.interior Z σ.val = α.val) {x : N}
    (hx : ∀ᶠ s in 𝓝[≥] (0 : ℝ), flowOf Z s (f x) ∈ range f) (v : TangentSpace K x) :
    α.val (f x) ![mfderiv K I f x v] = 0 := by
  have : Nonempty N := ⟨x⟩
  -- The trajectory lifts to a curve `γ` in `N`, which has a one-sided derivative at `0`.
  let γ : ℝ → N := Function.invFun f ∘ fun s ↦ flowOf Z s (f x)
  have hγ : f ∘ γ =ᶠ[𝓝[≥] 0] fun s ↦ flowOf Z s (f x) :=
    hx.mono fun _ hs ↦ Function.invFun_eq hs
  have hγ₀ := hγ.self_of_nhdsWithin self_mem_Ici
  have hγx : γ 0 = x := hf.isEmbedding.injective (hγ₀.trans (flowOf_zero Z _))
  have hd := (hc.isMIntegralCurve_flowOf hZs (f x) 0).hasMFDerivWithinAt.congr_of_eventuallyEq
    hγ hγ₀
  obtain ⟨L, hL'⟩ := isDiffImmersionAt_iff.1 (hf.isImmersion.isDiffImmersionAt (by simp) (γ 0))
  have hfd := (hf.contMDiff.mdifferentiableAt (by simp) (x := γ 0)).hasMFDerivAt
  have hγd := HasMFDerivWithinAt.of_comp_of_leftInverse hfd.hasMFDerivWithinAt
    (hf.isEmbedding.isInducing.continuousWithinAt_iff.2 hd.continuousWithinAt) hd hL'
  -- So `Z = df(γ')` is tangent to the image.
  have hu := congrArg (fun A ↦ A (1 : ℝ)) ((uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
    (uniqueDiffOn_Ici 0 0 self_mem_Ici)).eq (hfd.comp_hasMFDerivWithinAt 0 hγd) hd)
  have hcast {p q : M} (h : p = q) : tangentSpaceCast I p q (Z p) = Z q := by subst h; simp
  have hZt : ∃ w : TangentSpace K (γ 0), mfderiv K I f (γ 0) w = Z (f (γ 0)) :=
    ⟨_, hu.trans ((congrArg _ (one_smul ℝ _)).trans (hcast hγ₀.symm))⟩
  rw [hγx] at hZt
  obtain ⟨w, hw⟩ := hZt
  rw [← hZ, RoughForm.interior_apply, ← hw]
  simpa using SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.1 hL x w v

namespace IsLiouvilleSection

variable {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] {ι : S → M}
  [IsManifold J ∞ S] [BoundarylessManifold J S] (hι : IsLiouvilleSection J Z ι)
  [I.Boundaryless] (h : IsLiouvilleCompletion σ α W) (hZ : RoughForm.interior Z σ.val = α.val)
  {E₂ H₂ Λ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {K' : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace Λ] [ChartedSpace H₂ Λ]

/-- **The boundary at infinity of a cylindrical Lagrangian is isotropic**: a `C¹` map `g` which
parametrizes the boundary at infinity of a cylindrical isotropic submanifold is tangent to the
contact structure. -/
theorem isHorizontalMap_of_range_eq_liouvilleBoundaryAtInfinity
    (hf : Manifold.IsSmoothEmbedding K I ∞ f) (hL : h.isNondegenerate.IsIsotropicMap K f)
    (hcyl : IsCylindricalAtInfinity Z (range f)) :
    letI := hι.chartedSpace (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ)
    haveI := hι.isManifold_chartedSpace (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ)
    ∀ {g : Λ → IdealContactBoundary Z}, ContMDiff K' J 1 g →
      range g = liouvilleBoundaryAtInfinity Z (range f) →
      IsHorizontalMap K' (hι.idealContactForm (h.contMDiff_of_interior_eq hZ)
        (h.isCompleteVectorField hZ) α).kerDistribution g := by
  have hZs := h.contMDiff_of_interior_eq hZ
  have hc := h.isCompleteVectorField hZ
  have hZ1 : ContMDiff I I.tangent 1 (T% Z) := hZs.of_le (by simp)
  let := hι.chartedSpace hZs hc
  have := hι.isManifold_chartedSpace hZs hc
  have := hι.finiteDimensional
  have := FiniteDimensional.completeSpace ℝ E
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  intro g hg hgf
  refine isHorizontalMap_iff.2 fun y v ↦ SmoothForm.mem_kerDistribution.2 ?_
  -- Lift `g` to the section, and flow it out of a compact set off which the image is cylindrical.
  let s : Λ → M := fun y ↦ ι ((hι.idealBoundaryDiffeomorph hZs hc).symm (g y))
  have hs (y : Λ) : s y ∉ liouvilleSkeleton Z := hι.notMem_liouvilleSkeleton _
  have hsg (y : Λ) : IdealContactBoundary.mk ⟨s y, hs y⟩ = g y := by
    rw [← hι.idealBoundaryDiffeomorph_apply hZs hc]
    exact (hι.idealBoundaryDiffeomorph hZs hc).apply_symm_apply _
  have hsm : ContMDiff K' I 1 s := (hι.contMDiff.of_le (by simp)).comp
    (((hι.idealBoundaryDiffeomorph hZs hc).symm.contMDiff.of_le (by simp)).comp hg)
  obtain ⟨C, hC, hCf⟩ := isCylindricalAtInfinity_iff_exists_isCompact.1 hcyl
  obtain ⟨a, ha⟩ := (((h.notMem_liouvilleSkeleton_iff hZ).1 (hs y)).eventually
    hC.compl_mem_cocompact).exists
  let q : Λ → M := fun y ↦ flowOf Z a (s y)
  have hqm : ContMDiff K' I 1 q := fun y ↦
    contMDiffAt_flowOf_comp (n := 1) le_rfl hZ1 contMDiffAt_const (hsm y) (hc.mem_flowDomain _ _)
  have hqs (y : Λ) : q y ∉ liouvilleSkeleton Z :=
    (flowOf_mem_liouvilleSkeleton_iff hZ1 a).not.2 (hs y)
  have hqg (y : Λ) : g y = IdealContactBoundary.mk ⟨q y, hqs y⟩ :=
    (hsg y).symm.trans (IdealContactBoundary.mk_eq_mk_of_flowOf_eq (t := a) rfl)
  have hqL : ∀ᶠ y' in 𝓝 y, q y' ∈ range f := by
    filter_upwards [hqm.continuous.continuousAt.eventually
      (hC.isClosed.isOpen_compl.eventually_mem ha)] with y' hy'
    rw [← mk_mem_liouvilleBoundaryAtInfinity_iff_of_invariant hZ1 hc ⟨q y', hqs y'⟩ (hCf _ hy'),
      ← hqg, ← hgf]
    exact mem_range_self y'
  -- The flowed lift factors through `f`, on whose tangent spaces the Liouville form vanishes.
  have : Nonempty N := ⟨hqL.self_of_nhds.choose⟩
  let γ : Λ → N := Function.invFun f ∘ q
  have hγd : MDifferentiableAt K' K γ y :=
    ((hf.of_le (by simp)).contMDiffAt_invFun_comp hqm.contMDiffAt hqL).mdifferentiableAt one_ne_zero
  have hγ : f ∘ γ =ᶠ[𝓝 y] q := hqL.mono fun _ hs ↦ Function.invFun_eq hs
  have hfγ : f (γ y) = q y := hγ.self_of_nhds
  have hfd : MDifferentiableAt K I f (γ y) := hf.contMDiff.mdifferentiableAt (by simp)
  have hv : α.val (f (γ y)) ![mfderiv K' I (f ∘ γ) y v] = 0 := by
    rw [mfderiv_comp y hfd hγd]
    exact hL.apply_mfderiv_eq_zero_of_flowOf_mem_range hf hZ1 hc hZ
      (eventually_mem_nhdsWithin.mono fun s hs ↦ hfγ ▸ (hCf _ ha s hs).2 hqL.self_of_nhds) _
  refine (hι.idealContactForm_apply_mfderiv hZs hc h.mextDeriv_eq hZ (hfd.comp y hγd)
    (hγ.self_of_nhds ▸ hqs y) (hγ.mono fun y' hy' hn ↦ ?_) v).trans (mul_eq_zero_of_right _ hv)
  rw [hqg]
  exact congrArg _ (Subtype.ext hy'.symm)

/-- **The boundary at infinity of a cylindrical Lagrangian is Legendrian**: a smooth embedding `g`
which parametrizes the boundary at infinity of a cylindrical isotropic submanifold is a Legendrian
embedding, when its source has the dimension `n - 1` of a Legendrian submanifold of `∂∞M`, for
`dim M = 2 n`. The dimension has to be assumed because the source may be empty. -/
theorem isLegendrianEmbedding_of_range_eq_liouvilleBoundaryAtInfinity [FiniteDimensional ℝ E']
    (hf : Manifold.IsSmoothEmbedding K I ∞ f) (hL : h.isNondegenerate.IsIsotropicMap K f)
    (hcyl : IsCylindricalAtInfinity Z (range f)) (hdim : 2 * finrank ℝ E₂ + 1 = finrank ℝ E') :
    letI := hι.chartedSpace (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ)
    haveI := hι.isManifold_chartedSpace (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ)
    haveI : IsManifold J 2 (IdealContactBoundary Z) := .of_le (n := ∞) (by simp)
    ∀ {g : Λ → IdealContactBoundary Z}, Manifold.IsSmoothEmbedding K' J ∞ g →
      range g = liouvilleBoundaryAtInfinity Z (range f) →
      IsLegendrianEmbedding K' (hι.idealContactForm (h.contMDiff_of_interior_eq hZ)
        (h.isCompleteVectorField hZ) α).kerDistribution g := by
  have hZs := h.contMDiff_of_interior_eq hZ
  have hc := h.isCompleteVectorField hZ
  let := hι.chartedSpace hZs hc
  have := hι.isManifold_chartedSpace hZs hc
  have : IsManifold J 2 (IdealContactBoundary Z) := .of_le (n := ∞) (by simp)
  intro g hg hgf
  refine (isLegendrianEmbedding_iff_of_isSmoothEmbedding hg).2 ⟨?_, hg.isImmersion,
    hι.isHorizontalMap_of_range_eq_liouvilleBoundaryAtInfinity h hZ hf hL hcyl
      (hg.contMDiff.of_le (by simp)) hgf, hdim⟩
  exact SmoothForm.isContactForm_iff_isContactDistribution_kerDistribution.1
    (hι.isContactForm_idealContactForm hZs hc h.isNondegenerate h.mextDeriv_eq hZ)

end IsLiouvilleSection

end TauCeti
