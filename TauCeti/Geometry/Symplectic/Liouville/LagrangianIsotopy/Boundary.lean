/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.IdealBoundary.Contact
public import TauCeti.Geometry.Symplectic.Liouville.LagrangianIsotopy.Basic
import TauCeti.Geometry.Symplectic.Liouville.IdealBoundary.Lagrangian
import TauCeti.Topology.Maps.Proper.Basic

/-!
# The boundary at infinity of an isotopy of cylindrical Lagrangians

Let `M` be a Liouville manifold with Liouville form `α`, and let `F` be an isotopy of cylindrical
Lagrangians `L_t ⊆ M`. Suppose that the boundaries at infinity `∂∞L_t` are parametrized by a smooth
isotopy `G` in the ideal contact boundary `∂∞M`. The source of `G` is then compact
(`TauCeti.IsLiouvilleCompletion.isCompact_liouvilleBoundaryAtInfinity`). If it has half the
dimension of a contact hyperplane of `∂∞M`, then

* `G` is an isotopy of Legendrian submanifolds
  (`TauCeti.IsLiouvilleSection.isLegendrian_of_range_eq_liouvilleBoundaryAtInfinity`), and
* `F` is positive at infinity exactly when `G` is a positive Legendrian isotopy
  (`TauCeti.IsLiouvilleSection.isPositiveAtInfinity_iff_isPositiveLegendrian`), and similarly for
  nonnegative, negative and nonpositive isotopies.

So the sign at infinity of an isotopy of Lagrangians, defined in
`TauCeti.SmoothIsotopy.IsPositiveAtInfinity` by its Liouville velocity `α(∂ₜF)`, is the sign of the
Legendrian isotopy `∂∞L_t`, as in the usual definition. The reason is that the projection
`M \ 𝔠 → ∂∞M` carries `∂ₜF` to a vector on which the contact form is `e^{-c} α(∂ₜF)`, for the
crossing time `c` of the section which defines the contact form. This vector agrees with `∂ₜG` up to
a vector tangent to `∂∞L_t`, on which the contact form vanishes.

That `∂∞L_t` is Legendrian concerns each time separately, and is proved for a single cylindrical
Lagrangian in `TauCeti.Geometry.Symplectic.Liouville.IdealBoundary.Lagrangian`.

The smooth structure and the contact form of `∂∞M` are those of a section of the Liouville flow,
such as the boundary of a Liouville domain with completion `M`. The cooriented contact structure
does not depend on the section.

## References

* S. Ganatra, J. Pardon, V. Shende, *Covariantly functorial wrapped Floer theory on Liouville
  sectors*, Publ. Math. IHÉS 131 (2020), Section 2.2 and Definition 3.22.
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
  {K : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace N] [ChartedSpace H₁ N]
  {f g : C^∞⟮K, N; I, M⟯} {F : SmoothIsotopy f g}

namespace SmoothIsotopy.IsCylindricalLagrangian

variable {hσ : σ.IsNondegenerate}

/-- Every point outside a compact set has a neighbourhood on which the forward Liouville flow
preserves and reflects membership in all slices. -/
theorem eventually_nhds_flowOf_mem_iff (hF : F.IsCylindricalLagrangian hσ Z) :
    ∀ᶠ x in cocompact M, ∀ᶠ y in 𝓝 x, ∀ t : unitInterval, ∀ s : ℝ, 0 ≤ s →
      (flowOf Z s y ∈ range (fun z ↦ F (t, z)) ↔ y ∈ range (fun z ↦ F (t, z))) := by
  obtain ⟨C, hC, h⟩ := hasBasis_cocompact.eventually_iff.1 hF.eventually_flowOf_mem_iff
  exact hasBasis_cocompact.eventually_iff.2 ⟨C, hC, fun x hx ↦
    (hC.isClosed.isOpen_compl.eventually_mem hx).mono fun _ hy ↦ h hy⟩

end SmoothIsotopy.IsCylindricalLagrangian

namespace IsLiouvilleSection

variable {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] {ι : S → M}
  [IsManifold J ∞ S] [BoundarylessManifold J S] (hι : IsLiouvilleSection J Z ι)
  [I.Boundaryless] (h : IsLiouvilleCompletion σ α W) (hZ : RoughForm.interior Z σ.val = α.val)
  {E₂ H₂ Λ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {K' : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace Λ] [ChartedSpace H₂ Λ]

/-- **The contact velocity of the boundary at infinity**: at a point `(t, x)` near which the
Liouville flow preserves the slices of `F`, the contact velocity of `∂∞L_t` at the class of
`F (t, x)` is `e^{-c} α(∂ₜF)`, for the crossing time `c` of `F (t, x)`. -/
theorem contactVelocity_eq_exp_mul
    (hF : F.IsCylindricalLagrangian h.isNondegenerate Z) {t : unitInterval} {x : N}
    (hx : ∀ᶠ y in 𝓝 (F (t, x)), ∀ t : unitInterval, ∀ s : ℝ, 0 ≤ s →
      (flowOf Z s y ∈ range (fun z ↦ F (t, z)) ↔ y ∈ range (fun z ↦ F (t, z))))
    (hxZ : F (t, x) ∉ liouvilleSkeleton Z) :
    letI := hι.chartedSpace (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ)
    haveI := hι.isManifold_chartedSpace (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ)
    haveI : IsManifold J 1 (IdealContactBoundary Z) := .of_le (n := ∞) (by simp)
    ∀ {g₀ g₁ : C^∞⟮K', Λ; J, IdealContactBoundary Z⟯} (G : SmoothIsotopy g₀ g₁),
      (∀ t : unitInterval, range (fun y ↦ G (t, y)) =
        liouvilleBoundaryAtInfinity Z (range fun x ↦ F (t, x))) →
      ∀ y : Λ, G (t, y) = .mk ⟨F (t, x), hxZ⟩ →
        G.contactVelocity (hι.idealContactForm (h.contMDiff_of_interior_eq hZ)
          (h.isCompleteVectorField hZ) α) t y =
            Real.exp (-hι.crossingTime ⟨F (t, x), hxZ⟩) * F.contactVelocity α t x := by
  classical
  have hZs := h.contMDiff_of_interior_eq hZ
  have hc := h.isCompleteVectorField hZ
  let := hι.chartedSpace hZs hc
  have := hι.isManifold_chartedSpace hZs hc
  have : IsManifold J 1 (IdealContactBoundary Z) := .of_le (n := ∞) (by simp)
  have := h.t2Space_idealContactBoundary hZ
  intro g₀ g₁ G hG y hy
  have hGt : IsCompact (range fun y ↦ G (t, y)) := by
    rw [hG]
    exact h.isCompact_liouvilleBoundaryAtInfinity hZ (hF.isCylindricalAtInfinity t)
      (hF.isClosedEmbedding t).isClosed_range
  have : CompactSpace Λ := isCompact_univ_iff.1 <|
    (G.isSmoothEmbedding t).isEmbedding.isCompact_iff.2 (by rwa [image_univ])
  -- The class of `F (s, x)` is a curve which follows `∂∞L_s` for `s` near `t`.
  let γ : unitInterval → IdealContactBoundary Z := fun s ↦
    if hs : F (s, x) ∉ liouvilleSkeleton Z then .mk ⟨F (s, x), hs⟩ else G (t, y)
  have hγ (s : unitInterval) (hs : F (s, x) ∉ liouvilleSkeleton Z) :
      γ s = .mk ⟨F (s, x), hs⟩ := dite_eq_left hs
  have hFx : ContMDiff (𝓡∂ 1) I ∞ fun s : unitInterval ↦ F (s, x) :=
    F.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
  have hγG : ∀ᶠ s in 𝓝 t, γ s ∈ range fun y ↦ G (s, y) := by
    filter_upwards [hFx.continuous.continuousAt.eventually hx,
      hFx.continuous.continuousAt.eventually
        ((hι.isOpen_compl_liouvilleSkeleton hZs hc).eventually_mem hxZ)] with s hs hsZ
    rw [hG, hγ s hsZ, mk_mem_liouvilleBoundaryAtInfinity_iff_of_invariant (hZs.of_le (by simp)) hc
      ⟨F (s, x), hsZ⟩ (hs s)]
    exact mem_range_self x
  have hhor := hι.isHorizontalMap_of_range_eq_liouvilleBoundaryAtInfinity h hZ
    (F.isSmoothEmbedding t) (hF.isLagrangianMap t).isIsotropicMap (hF.isCylindricalAtInfinity t)
    ((G.isSmoothEmbedding t).contMDiff.of_le (by simp)) (hG t)
  rw [← G.apply_mfderiv_eq_contactVelocity _ (by simp) G.isClosedEmbedding_track.isEmbedding
    ((hι.contMDiffAt_of_eventually_eq_idealContactBoundaryMk hZs hc hFx.contMDiffAt hxZ
      (.of_forall hγ)).mdifferentiableAt (by simp)) (hy.trans (hγ t hxZ).symm) hγG
    fun v ↦ SmoothForm.mem_kerDistribution.1 (hhor.mfderiv_mem y v), F.contactVelocity_def]
  exact hι.idealContactForm_apply_mfderiv hZs hc h.mextDeriv_eq hZ
    (hFx.mdifferentiable (by simp) t) hxZ (.of_forall hγ) 1

/-- The Liouville velocity of `F` satisfies a scale-invariant condition at infinity exactly when the
contact velocity of its boundary at infinity satisfies it everywhere. -/
private theorem eventually_contactVelocity_iff
    (hF : F.IsCylindricalLagrangian h.isNondegenerate Z) {P : ℝ → Prop}
    (hP : ∀ a r : ℝ, 0 < a → (P (a * r) ↔ P r)) :
    letI := hι.chartedSpace (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ)
    haveI := hι.isManifold_chartedSpace (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ)
    haveI : IsManifold J 1 (IdealContactBoundary Z) := .of_le (n := ∞) (by simp)
    ∀ {g₀ g₁ : C^∞⟮K', Λ; J, IdealContactBoundary Z⟯} (G : SmoothIsotopy g₀ g₁),
      (∀ t : unitInterval, range (fun y ↦ G (t, y)) =
        liouvilleBoundaryAtInfinity Z (range fun x ↦ F (t, x))) →
      ((∀ᶠ p in cocompact (unitInterval × N), P (F.contactVelocity α p.1 p.2)) ↔
        ∀ t y, P (G.contactVelocity (hι.idealContactForm (h.contMDiff_of_interior_eq hZ)
          (h.isCompleteVectorField hZ) α) t y)) := by
  have hZs := h.contMDiff_of_interior_eq hZ
  have hc := h.isCompleteVectorField hZ
  have hZ1 : ContMDiff I I.tangent 1 (T% Z) := hZs.of_le (by simp)
  let := hι.chartedSpace hZs hc
  have := hι.isManifold_chartedSpace hZs hc
  have : IsManifold J 1 (IdealContactBoundary Z) := .of_le (n := ∞) (by simp)
  intro g₀ g₁ G hG
  have hcyl := hF.eventually_nhds_flowOf_mem_iff
  refine ⟨fun hFP t y ↦ ?_, fun hGP ↦ ?_⟩
  · -- Represent `G (t, y)` by a point `F (t, x)` far out on `L_t`.
    obtain ⟨z, hz⟩ := IdealContactBoundary.mk_surjective (G (t, y))
    have hzL : ∀ᶠ a in atTop, flowOf Z a z ∈ range fun x ↦ F (t, x) := by
      rw [← mk_mem_liouvilleBoundaryAtInfinity_iff hZ1 hc, hz, ← hG]
      exact mem_range_self y
    obtain ⟨C, hC, hCP⟩ := hasBasis_cocompact.eventually_iff.1 hFP
    have hesc := (h.notMem_liouvilleSkeleton_iff hZ).1 z.property
    obtain ⟨a, ⟨x, hx⟩, hxC, hxF⟩ := (hzL.and ((hesc.eventually hcyl).and (hesc.eventually
      (hC.image F.contMDiff.continuous).compl_mem_cocompact))).exists
    replace hx : F (t, x) = flowOf Z a z := hx
    have hxZ : F (t, x) ∉ liouvilleSkeleton Z :=
      hx ▸ (flowOf_mem_liouvilleSkeleton_iff hZ1 a).not.2 z.property
    rw [hι.contactVelocity_eq_exp_mul h hZ hF (hx ▸ hxC) hxZ G hG y
      (hz.symm.trans (IdealContactBoundary.mk_eq_mk_of_flowOf_eq hx.symm)),
      hP _ _ (Real.exp_pos _)]
    exact hCP (x := (t, x)) fun hmem ↦ hxF (hx ▸ mem_image_of_mem F hmem)
  · filter_upwards [hF.isProperMap.tendsto_cocompact.eventually hcyl,
      hF.isProperMap.tendsto_cocompact.eventually
        (h.isCompact_liouvilleSkeleton hZ).compl_mem_cocompact] with ⟨t, x⟩ hx hxZ
    obtain ⟨y, hy⟩ : IdealContactBoundary.mk ⟨F (t, x), hxZ⟩ ∈ range fun y ↦ G (t, y) := by
      rw [hG, mk_mem_liouvilleBoundaryAtInfinity_iff_of_invariant hZ1 hc ⟨F (t, x), hxZ⟩
        (hx.self_of_nhds t)]
      exact mem_range_self x
    rw [← hP _ _ (Real.exp_pos (-hι.crossingTime ⟨F (t, x), hxZ⟩)),
      ← hι.contactVelocity_eq_exp_mul h hZ hF hx hxZ G hG y hy]
    exact hGP t y

variable [FiniteDimensional ℝ E']

/-- **The boundary at infinity of an isotopy of cylindrical Lagrangians is Legendrian**: a smooth
isotopy `G` which parametrizes the boundaries at infinity of an isotopy of cylindrical Lagrangians
is a Legendrian isotopy, when its source has the dimension `n - 1` of a Legendrian submanifold of
`∂∞M`, for `dim M = 2 n`. The dimension has to be assumed because the source may be empty. -/
theorem isLegendrian_of_range_eq_liouvilleBoundaryAtInfinity
    (hF : F.IsCylindricalLagrangian h.isNondegenerate Z)
    (hdim : 2 * finrank ℝ E₂ + 1 = finrank ℝ E') :
    letI := hι.chartedSpace (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ)
    haveI := hι.isManifold_chartedSpace (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ)
    haveI : IsManifold J 2 (IdealContactBoundary Z) := .of_le (n := ∞) (by simp)
    ∀ {g₀ g₁ : C^∞⟮K', Λ; J, IdealContactBoundary Z⟯} (G : SmoothIsotopy g₀ g₁),
      (∀ t : unitInterval, range (fun y ↦ G (t, y)) =
        liouvilleBoundaryAtInfinity Z (range fun x ↦ F (t, x))) →
      G.IsLegendrian (hι.idealContactForm (h.contMDiff_of_interior_eq hZ)
        (h.isCompleteVectorField hZ) α).kerDistribution := by
  have hZs := h.contMDiff_of_interior_eq hZ
  have hc := h.isCompleteVectorField hZ
  let := hι.chartedSpace hZs hc
  have := hι.isManifold_chartedSpace hZs hc
  have : IsManifold J 2 (IdealContactBoundary Z) := .of_le (n := ∞) (by simp)
  intro g₀ g₁ G hG
  exact (G.isLegendrian_iff _).2 fun t ↦
    hι.isLegendrianEmbedding_of_range_eq_liouvilleBoundaryAtInfinity h hZ (F.isSmoothEmbedding t)
      (hF.isLagrangianMap t).isIsotropicMap (hF.isCylindricalAtInfinity t) hdim
      (G.isSmoothEmbedding t) (hG t)

/-- **Positivity at infinity is positivity of the boundary at infinity.** An isotopy of cylindrical
Lagrangians is positive at infinity exactly when a smooth isotopy `G` which parametrizes its
boundaries at infinity is a positive Legendrian isotopy. The source of `G` is
assumed to have the dimension of a Legendrian submanifold of `∂∞M`. -/
theorem isPositiveAtInfinity_iff_isPositiveLegendrian
    (hF : F.IsCylindricalLagrangian h.isNondegenerate Z)
    (hdim : 2 * finrank ℝ E₂ + 1 = finrank ℝ E') :
    letI := hι.chartedSpace (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ)
    haveI := hι.isManifold_chartedSpace (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ)
    haveI : IsManifold J 2 (IdealContactBoundary Z) := .of_le (n := ∞) (by simp)
    ∀ {g₀ g₁ : C^∞⟮K', Λ; J, IdealContactBoundary Z⟯} (G : SmoothIsotopy g₀ g₁),
      (∀ t : unitInterval, range (fun y ↦ G (t, y)) =
        liouvilleBoundaryAtInfinity Z (range fun x ↦ F (t, x))) →
      (F.IsPositiveAtInfinity α ↔ G.IsPositiveLegendrian (hι.idealContactForm
        (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ) α)) := by
  let := hι.chartedSpace (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ)
  have := hι.isManifold_chartedSpace (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ)
  have : IsManifold J 2 (IdealContactBoundary Z) := .of_le (n := ∞) (by simp)
  intro g₀ g₁ G hG
  rw [G.isPositiveLegendrian_iff, F.isPositiveAtInfinity_iff,
    and_iff_right (hι.isLegendrian_of_range_eq_liouvilleBoundaryAtInfinity h hZ hF hdim G hG)]
  exact hι.eventually_contactVelocity_iff h hZ hF (P := (0 < ·))
    (fun _ _ ↦ mul_pos_iff_of_pos_left) G hG

/-- **Nonnegativity at infinity is nonnegativity of the boundary at infinity.** An isotopy of
cylindrical Lagrangians is nonnegative at infinity exactly when a smooth isotopy `G` which
parametrizes its boundaries at infinity is a nonnegative Legendrian isotopy. The source of `G` is
assumed to have the dimension of a Legendrian submanifold of `∂∞M`. -/
theorem isNonnegativeAtInfinity_iff_isNonnegativeLegendrian
    (hF : F.IsCylindricalLagrangian h.isNondegenerate Z)
    (hdim : 2 * finrank ℝ E₂ + 1 = finrank ℝ E') :
    letI := hι.chartedSpace (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ)
    haveI := hι.isManifold_chartedSpace (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ)
    haveI : IsManifold J 2 (IdealContactBoundary Z) := .of_le (n := ∞) (by simp)
    ∀ {g₀ g₁ : C^∞⟮K', Λ; J, IdealContactBoundary Z⟯} (G : SmoothIsotopy g₀ g₁),
      (∀ t : unitInterval, range (fun y ↦ G (t, y)) =
        liouvilleBoundaryAtInfinity Z (range fun x ↦ F (t, x))) →
      (F.IsNonnegativeAtInfinity α ↔ G.IsNonnegativeLegendrian (hι.idealContactForm
        (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ) α)) := by
  let := hι.chartedSpace (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ)
  have := hι.isManifold_chartedSpace (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ)
  have : IsManifold J 2 (IdealContactBoundary Z) := .of_le (n := ∞) (by simp)
  intro g₀ g₁ G hG
  rw [G.isNonnegativeLegendrian_iff, F.isNonnegativeAtInfinity_iff,
    and_iff_right (hι.isLegendrian_of_range_eq_liouvilleBoundaryAtInfinity h hZ hF hdim G hG)]
  exact hι.eventually_contactVelocity_iff h hZ hF (P := (0 ≤ ·))
    (fun _ _ ↦ mul_nonneg_iff_of_pos_left) G hG

/-- **Negativity at infinity is negativity of the boundary at infinity.** An isotopy of cylindrical
Lagrangians is negative at infinity exactly when a smooth isotopy `G` which parametrizes its
boundaries at infinity is a negative Legendrian isotopy. The source of `G` is
assumed to have the dimension of a Legendrian submanifold of `∂∞M`. -/
theorem isNegativeAtInfinity_iff_isNegativeLegendrian
    (hF : F.IsCylindricalLagrangian h.isNondegenerate Z)
    (hdim : 2 * finrank ℝ E₂ + 1 = finrank ℝ E') :
    letI := hι.chartedSpace (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ)
    haveI := hι.isManifold_chartedSpace (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ)
    haveI : IsManifold J 2 (IdealContactBoundary Z) := .of_le (n := ∞) (by simp)
    ∀ {g₀ g₁ : C^∞⟮K', Λ; J, IdealContactBoundary Z⟯} (G : SmoothIsotopy g₀ g₁),
      (∀ t : unitInterval, range (fun y ↦ G (t, y)) =
        liouvilleBoundaryAtInfinity Z (range fun x ↦ F (t, x))) →
      (F.IsNegativeAtInfinity α ↔ G.IsNegativeLegendrian (hι.idealContactForm
        (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ) α)) := by
  let := hι.chartedSpace (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ)
  have := hι.isManifold_chartedSpace (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ)
  have : IsManifold J 2 (IdealContactBoundary Z) := .of_le (n := ∞) (by simp)
  intro g₀ g₁ G hG
  rw [G.isNegativeLegendrian_iff, F.isNegativeAtInfinity_iff,
    and_iff_right (hι.isLegendrian_of_range_eq_liouvilleBoundaryAtInfinity h hZ hF hdim G hG)]
  exact hι.eventually_contactVelocity_iff h hZ hF (P := (· < 0)) (fun _ _ ha ↦ by
    simpa only [not_le] using (mul_nonneg_iff_of_pos_left ha).not) G hG

/-- **Nonpositivity at infinity is nonpositivity of the boundary at infinity.** An isotopy of
cylindrical Lagrangians is nonpositive at infinity exactly when a smooth isotopy `G` which
parametrizes its boundaries at infinity is a nonpositive Legendrian isotopy. The source of `G` is
assumed to have the dimension of a Legendrian submanifold of `∂∞M`. -/
theorem isNonpositiveAtInfinity_iff_isNonpositiveLegendrian
    (hF : F.IsCylindricalLagrangian h.isNondegenerate Z)
    (hdim : 2 * finrank ℝ E₂ + 1 = finrank ℝ E') :
    letI := hι.chartedSpace (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ)
    haveI := hι.isManifold_chartedSpace (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ)
    haveI : IsManifold J 2 (IdealContactBoundary Z) := .of_le (n := ∞) (by simp)
    ∀ {g₀ g₁ : C^∞⟮K', Λ; J, IdealContactBoundary Z⟯} (G : SmoothIsotopy g₀ g₁),
      (∀ t : unitInterval, range (fun y ↦ G (t, y)) =
        liouvilleBoundaryAtInfinity Z (range fun x ↦ F (t, x))) →
      (F.IsNonpositiveAtInfinity α ↔ G.IsNonpositiveLegendrian (hι.idealContactForm
        (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ) α)) := by
  let := hι.chartedSpace (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ)
  have := hι.isManifold_chartedSpace (h.contMDiff_of_interior_eq hZ) (h.isCompleteVectorField hZ)
  have : IsManifold J 2 (IdealContactBoundary Z) := .of_le (n := ∞) (by simp)
  intro g₀ g₁ G hG
  rw [G.isNonpositiveLegendrian_iff, F.isNonpositiveAtInfinity_iff,
    and_iff_right (hι.isLegendrian_of_range_eq_liouvilleBoundaryAtInfinity h hZ hF hdim G hG)]
  exact hι.eventually_contactVelocity_iff h hZ hF (P := (· ≤ 0)) (fun _ _ ha ↦ by
    simpa only [not_lt] using (mul_pos_iff_of_pos_left ha).not) G hG

end IsLiouvilleSection

end TauCeti
