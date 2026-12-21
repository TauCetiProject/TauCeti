/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.ConformalSymplecticNormal.Bundle
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Riemannian
public import TauCeti.Topology.VectorBundle.Pullback

/-!
# Normal representatives of conformal symplectic normal classes

Let `D` be a smooth contact structure on a manifold `M` and `f : Q → M` a smooth isotropic
immersion. Its conformal symplectic normal bundle `CSN(f)` has fibres `(T_q Q)^⊥ ⧸ T_q Q`, where
`(T_q Q)^⊥` is the Levi orthogonal of the tangent image (`TauCeti.ConformalSymplecticNormal`,
`TauCeti.conformalSymplecticNormalPrebundle`). This file lifts its classes back to tangent vectors.

* **Smooth maps into `CSN(f)`.** A map into `CSN(f)` is smooth exactly when, locally, it is the
  class of a map into the Levi orthogonals over a smooth map to `Q` which is smooth as a map into
  `TM` (`TauCeti.contMDiffAt_totalSpace_conformalSymplecticNormal_iff`).
* **Normal representatives.** For a smooth embedding `j : Q → N` into a contact manifold
  `(N, D')` and a smooth metric `gN` on `N`, the `gN`-normal part `u - dj_q (P u)` of a
  representative `u` of a class of `CSN(j)` does not depend on the representative
  (`TauCeti.SmoothEmbedding.conformalSymplecticNormalLift`). It lies in the Levi orthogonal and
  represents the class (`TauCeti.SmoothEmbedding.mk_conformalSymplecticNormalLift`), it is
  `gN`-orthogonal to the tangent image, and it depends smoothly on the class
  (`TauCeti.SmoothEmbedding.contMDiffAt_conformalSymplecticNormalLift`).

## Main results

* `TauCeti.contMDiffAt_totalSpace_conformalSymplecticNormal_iff`: smooth maps into the conformal
  symplectic normal bundle are local classes of smooth maps into the Levi orthogonals.
* `TauCeti.SmoothEmbedding.conformalSymplecticNormalLift`: the normal representatives of
  conformal symplectic normal classes.
* `TauCeti.SmoothEmbedding.mk_conformalSymplecticNormalLift`,
  `TauCeti.SmoothEmbedding.conformalSymplecticNormalLift_mem_leviOrthogonal`: they lie in the Levi
  orthogonal and represent their classes.
* `TauCeti.SmoothEmbedding.exists_mk_eq_of_sub_conformalSymplecticNormalLift_mem_range`: a vector
  differing from a normal representative by a tangent vector represents the same class.
* `TauCeti.SmoothEmbedding.contMDiffAt_conformalSymplecticNormalLift`: the normal
  representatives depend smoothly on the class.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109
  (2008), Section 2.5 (the conformal symplectic normal bundle).
-/

public section

noncomputable section

open Bundle Set Function Module Filter
open scoped Manifold ContDiff Topology

namespace TauCeti

variable {E E' F H H' G M N Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold K ∞ N]
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]
  {D : Π x : M, Submodule ℝ (TangentSpace I x)} {D' : Π y : N, Submodule ℝ (TangentSpace K y)}

/-! ### Smooth maps into the conformal symplectic normal bundle -/

section Smooth

/-- `C^(∞ + 1)` charts on `M`, needed by the smooth vector bundle structure of a smooth
distribution at smoothness `∞`. -/
local instance instIsManifoldLiftSource : IsManifold I ((∞ : WithTop ℕ∞) + 1) M :=
  IsManifold.of_le (n := ∞) (by simp)

variable [T2Space M] [Nonempty Q] {L : Type*} [FunLike L Q M] [ContinuousMapClass L Q M]

/-- **Smooth maps into the conformal symplectic normal bundle.** For a smooth isotropic immersion
`f : Q → M` into a smooth contact manifold `(M, D)`, a map `g` into the conformal symplectic normal
bundle of `f` is smooth at `x₀` exactly when its base map is smooth at `x₀` and, near `x₀`, its
values are the classes of vectors `σ x` of the Levi orthogonals which, read in `TM`, form a map
smooth at `x₀`. -/
theorem contMDiffAt_totalSpace_conformalSymplecticNormal_iff {EX HX X : Type*}
    [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
    {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X] [ChartedSpace HX X]
    (hD : IsContactDistribution I ∞ D) {f : L} (hf : ContMDiff J I ∞ f)
    (hfD : IsHorizontalMap J D f) (hinj : ∀ q, Injective (mfderiv J I f q))
    {g : X → TotalSpace (Fin (finrank ℝ E - 2 * finrank ℝ E' - 1) → ℝ)
      (fun q ↦ ConformalSymplecticNormal J D f q)} {x₀ : X} :
    (letI := (conformalSymplecticNormalPrebundle hD hf hfD hinj).totalSpaceTopology;
      letI := (conformalSymplecticNormalPrebundle hD hf hfD hinj).toFiberBundle;
      ContMDiffAt IX (J.prod 𝓘(ℝ, Fin (finrank ℝ E - 2 * finrank ℝ E' - 1) → ℝ)) ∞ g x₀) ↔
      ContMDiffAt IX J ∞ (fun x ↦ (g x).proj) x₀ ∧
        ∃ σ : Π x, ((LinearMap.range (mfderiv J I f (g x).proj).toLinearMap).comap
            (D (f (g x).proj)).subtype).orthogonalBilin (distributionLeviForm D (f (g x).proj)),
          ContMDiffAt IX (I.prod 𝓘(ℝ, E)) ∞
            (fun x ↦ (⟨f (g x).proj, ((σ x : D (f (g x).proj)) : TangentSpace I (f (g x).proj))⟩ :
              TangentBundle I M)) x₀ ∧
          ∀ᶠ x in 𝓝 x₀, Submodule.Quotient.mk (σ x) = (g x).snd := by
  let := hD.isContMDiffDistribution.fiberBundle
  let := hD.isContMDiffDistribution.vectorBundle
  have := hD.isContMDiffDistribution.contMDiffVectorBundle
  have := Bundle.Pullback.contMDiffVectorBundle (n := ∞) (F := Fin (finrank ℝ E - 1) → ℝ)
    (E := fun x ↦ D x) (IB := I) (IB' := J) hf
  let := subbundleTopology (Fin (finrank ℝ E - 1) → ℝ) (E := (f : Q → M) *ᵖ fun x ↦ D x)
    (F' := Fin (finrank ℝ E - (finrank ℝ E' + 1)) → ℝ) (leviOrthogonalPullback J D f)
  let := (hasLocalContMDiffSubbundleFrames_orthogonalBilin hD hf hfD hinj).fiberBundle
  let := (hasLocalContMDiffSubbundleFrames_orthogonalBilin hD hf hfD hinj).vectorBundle
  have := contMDiffVectorBundle_leviOrthogonalPullback hD hf hfD hinj
  rw [conformalSymplecticNormalPrebundle_eq hD hf hfD hinj]
  have hT := hasLocalContMDiffSubbundleFrames_comap_range hD hf hfD hinj
  have hκ := hfD.card_add_card_eq_finrank hD hf hinj
  have hO := hasLocalContMDiffSubbundleFrames_orthogonalBilin hD hf hfD hinj
  refine ⟨fun hg ↦ ?_, fun ⟨hproj, σ, hσ, hσg⟩ ↦ ?_⟩
  · obtain ⟨σ, hσ, hσg⟩ := (hT.contMDiffAt_totalSpace_iff_exists_mk_eq hκ).1 hg
    -- The representatives, read in `f^* D` and then in `TM`.
    refine ⟨(contMDiffAt_totalSpace_iff.1 hσ).1, σ, ?_, hσg⟩
    exact hD.isContMDiffDistribution.contMDiff_totalSpace_inclusion.contMDiffAt.comp x₀
      ((Bundle.Pullback.contMDiffAt_iff f hf.contMDiffAt).1
        (hO.contMDiff_totalSpace_inclusion.contMDiffAt.comp x₀ hσ)).2
  · -- The representatives, read in `D`, then in `f^* D` and then in the Levi orthogonals.
    have h₁ := hD.isContMDiffDistribution.contMDiffAt_totalSpace_mk hσ
      fun x ↦ (σ x : D (f (g x).proj)).property
    have h₂ : ContMDiffAt IX (J.prod 𝓘(ℝ, Fin (finrank ℝ E - 1) → ℝ)) ∞
        (fun x ↦ TotalSpace.mk' (Fin (finrank ℝ E - 1) → ℝ) (E := (f : Q → M) *ᵖ fun x ↦ D x)
          (g x).proj (σ x : D (f (g x).proj))) x₀ :=
      (Bundle.Pullback.contMDiffAt_iff f hf.contMDiffAt).2 ⟨hproj, h₁⟩
    exact (hT.contMDiffAt_totalSpace_iff_exists_mk_eq hκ).2
      ⟨σ, hO.contMDiffAt_totalSpace_mk le_rfl h₂ fun x ↦ (σ x).property, hσg⟩

end Smooth

namespace SmoothEmbedding

/-! ### Normal representatives of conformal symplectic normal classes -/

section Lift

variable (j : SmoothEmbedding J K ∞ Q N)
  (gN : ContMDiffRiemannianMetric K ∞ F (fun y : N ↦ TangentSpace K y))

variable (D') in
/-- The **normal representative** of a conformal symplectic normal class of `j` at `q`: the
`gN`-normal part `u - dj_q (P u)` of any representative `u` in the Levi orthogonal of the tangent
image (`TauCeti.SmoothEmbedding.normalPart`). It does not depend on the representative, since the
normal part vanishes on the tangent image. -/
def conformalSymplecticNormalLift (q : Q) :
    ConformalSymplecticNormal J D' j q →ₗ[ℝ] TangentSpace K (j q) :=
  Submodule.liftQ _ ((j.normalPart gN q).toLinearMap ∘ₗ (D' (j q)).subtype ∘ₗ Submodule.subtype _)
    fun u hu ↦ by
      obtain ⟨t, ht⟩ := hu
      have h : ((u : D' (j q)) : TangentSpace K (j q)) = mfderiv J K j q t := ht.symm
      simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
        Submodule.coe_subtype, ContinuousLinearMap.coe_coe, h]
      exact j.normalPart_mfderiv gN q t

/-- The normal representative of the class of `u` is the normal part of `u`. -/
@[simp]
theorem conformalSymplecticNormalLift_mk (q : Q)
    (u : ((LinearMap.range (mfderiv J K j q).toLinearMap).comap (D' (j q)).subtype).orthogonalBilin
      (distributionLeviForm D' (j q))) :
    conformalSymplecticNormalLift D' j gN q (Submodule.Quotient.mk u) =
      j.normalPart gN q ((u : D' (j q)) : TangentSpace K (j q)) :=
  (rfl)

/-- The normal representatives have vanishing tangential part. -/
@[simp]
theorem tangentialPart_conformalSymplecticNormalLift {q : Q}
    (x : ConformalSymplecticNormal J D' j q) :
    j.tangentialPart gN q (conformalSymplecticNormalLift D' j gN q x) = 0 := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [conformalSymplecticNormalLift_mk, tangentialPart_normalPart]

/-- The normal representatives are `gN`-orthogonal to the tangent image. -/
theorem inner_conformalSymplecticNormalLift_mfderiv {q : Q}
    (x : ConformalSymplecticNormal J D' j q) (t : TangentSpace J q) :
    gN.inner (j q) (conformalSymplecticNormalLift D' j gN q x) (mfderiv J K j q t) = 0 := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [conformalSymplecticNormalLift_mk, inner_normalPart_mfderiv]

/-- `C^(∞ + 1)` charts on `N`, needed to apply the isotropy of horizontal maps at smoothness `∞`. -/
local instance instIsManifoldNormalBundleTarget : IsManifold K ((∞ : WithTop ℕ∞) + 1) N :=
  IsManifold.of_le (n := ∞) (by simp)

/-- A tangent vector which differs from the normal representative of a class `x` by a vector of
the tangent image of `j` is the image of a representative of `x`. -/
theorem exists_mk_eq_of_sub_conformalSymplecticNormalLift_mem_range
    (hD' : IsContactDistribution K ∞ D') (hj : IsHorizontalMap J D' j) {q : Q}
    (x : ConformalSymplecticNormal J D' j q) {w : TangentSpace K (j q)}
    (hw : w - conformalSymplecticNormalLift D' j gN q x ∈
      LinearMap.range (mfderiv J K j q).toLinearMap) :
    ∃ a : ((LinearMap.range (mfderiv J K j q).toLinearMap).comap (D' (j q)).subtype).orthogonalBilin
        (distributionLeviForm D' (j q)),
      ((a : D' (j q)) : TangentSpace K (j q)) = w ∧ Submodule.Quotient.mk a = x := by
  obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨t, ht⟩ := hw
  -- The tangent vector `dj (t - P r)` is isotropic, hence in the Levi orthogonal.
  set s := t - j.tangentialPart gN q ((r : D' (j q)) : TangentSpace K (j q))
  refine ⟨r + ⟨⟨mfderiv J K j q s, hj.mfderiv_mem q s⟩, hj.mfderiv_mem_orthogonalBilin hD'
    (by simp) (j.contMDiff.contMDiffAt.of_le (by simp)) s⟩, ?_, ?_⟩
  · simp only [conformalSymplecticNormalLift_mk, normalPart_apply] at ht
    simp only [s, Submodule.coe_add, map_sub]
    rw [ContinuousLinearMap.coe_coe] at ht
    rw [ht]
    abel
  · rw [Submodule.Quotient.mk_add]
    convert add_zero (Submodule.Quotient.mk (p := _) r)
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨s, rfl⟩

/-- The normal representatives of conformal symplectic normal classes lie in the Levi orthogonal
of the tangent image. -/
theorem conformalSymplecticNormalLift_mem_leviOrthogonal (hD' : IsContactDistribution K ∞ D')
    (hj : IsHorizontalMap J D' j) {q : Q} (x : ConformalSymplecticNormal J D' j q) :
    conformalSymplecticNormalLift D' j gN q x ∈ leviOrthogonal J D' j q := by
  obtain ⟨a, ha, -⟩ := exists_mk_eq_of_sub_conformalSymplecticNormalLift_mem_range j gN hD' hj x
    (w := conformalSymplecticNormalLift D' j gN q x) (by rw [sub_self]; exact zero_mem _)
  rw [← map_subtype_orthogonalBilin_eq_leviOrthogonal]
  exact ⟨a, a.property, ha⟩

/-- The normal representatives of conformal symplectic normal classes lie in the contact
hyperplanes. -/
theorem conformalSymplecticNormalLift_mem (hD' : IsContactDistribution K ∞ D')
    (hj : IsHorizontalMap J D' j) {q : Q} (x : ConformalSymplecticNormal J D' j q) :
    conformalSymplecticNormalLift D' j gN q x ∈ D' (j q) :=
  leviOrthogonal_le (conformalSymplecticNormalLift_mem_leviOrthogonal j gN hD' hj x)

/-- The normal representative of a conformal symplectic normal class represents that class. -/
theorem mk_conformalSymplecticNormalLift (hD' : IsContactDistribution K ∞ D')
    (hj : IsHorizontalMap J D' j) {q : Q} (x : ConformalSymplecticNormal J D' j q)
    (h₁ : conformalSymplecticNormalLift D' j gN q x ∈ D' (j q))
    (h₂ : ⟨conformalSymplecticNormalLift D' j gN q x, h₁⟩ ∈
      ((LinearMap.range (mfderiv J K j q).toLinearMap).comap (D' (j q)).subtype).orthogonalBilin
        (distributionLeviForm D' (j q))) :
    Submodule.Quotient.mk ⟨⟨conformalSymplecticNormalLift D' j gN q x, h₁⟩, h₂⟩ = x := by
  obtain ⟨a, ha, hax⟩ := exists_mk_eq_of_sub_conformalSymplecticNormalLift_mem_range j gN hD' hj
    x (w := conformalSymplecticNormalLift D' j gN q x) (by rw [sub_self]; exact zero_mem _)
  obtain rfl : a = ⟨⟨conformalSymplecticNormalLift D' j gN q x, h₁⟩, h₂⟩ :=
    Subtype.ext (Subtype.ext ha)
  exact hax

end Lift

variable [T2Space N] [Nonempty Q]

/-- The normal representatives of the classes of the conformal symplectic normal bundle of `j`
depend smoothly on the class: along a map `g` into that bundle which is smooth at `x₀`, the
normal representatives of the values of `g` form a map into `TN` smooth at `x₀`. -/
theorem contMDiffAt_conformalSymplecticNormalLift {EX HX X : Type*} [NormedAddCommGroup EX]
    [NormedSpace ℝ EX] [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X]
    [ChartedSpace HX X] (hD' : IsContactDistribution K ∞ D') {j : SmoothEmbedding J K ∞ Q N}
    (hj : IsHorizontalMap J D' j)
    (gN : ContMDiffRiemannianMetric K ∞ F (fun y : N ↦ TangentSpace K y))
    {g : X → TotalSpace (Fin (finrank ℝ F - 2 * finrank ℝ E' - 1) → ℝ)
      (fun q ↦ ConformalSymplecticNormal J D' j q)} {x₀ : X}
    (hg : letI := (conformalSymplecticNormalPrebundle hD' j.contMDiff hj
        fun q ↦ j.isImmersion.mfderiv_injective (by simp) q).totalSpaceTopology
      letI := (conformalSymplecticNormalPrebundle hD' j.contMDiff hj
        fun q ↦ j.isImmersion.mfderiv_injective (by simp) q).toFiberBundle
      ContMDiffAt IX (J.prod 𝓘(ℝ, Fin (finrank ℝ F - 2 * finrank ℝ E' - 1) → ℝ)) ∞ g x₀) :
    ContMDiffAt IX (K.prod 𝓘(ℝ, F)) ∞
      (fun x ↦ (⟨j (g x).proj, conformalSymplecticNormalLift D' j gN (g x).proj (g x).snd⟩ :
        TangentBundle K N)) x₀ := by
  -- Near `x₀`, the values of `g` are the classes of a smooth map into the Levi orthogonals.
  obtain ⟨hproj, σ, hσ, hσg⟩ :=
    (contMDiffAt_totalSpace_conformalSymplecticNormal_iff hD' j.contMDiff hj
      fun q ↦ j.isImmersion.mfderiv_injective (by simp) q).1 hg
  -- The representatives, read in `j^* TN`, and their normal parts.
  have h₂ : ContMDiffAt IX (J.prod 𝓘(ℝ, F)) ∞
      (fun x ↦ TotalSpace.mk' F (E := (j : Q → N) *ᵖ (TangentSpace K)) (g x).proj
        ((σ x : D' (j (g x).proj)) : TangentSpace K (j (g x).proj))) x₀ :=
    (Bundle.Pullback.contMDiffAt_iff j j.contMDiff.contMDiffAt).2 ⟨hproj, hσ⟩
  have h₃ := (Bundle.Pullback.contMDiffAt_iff j j.contMDiff.contMDiffAt).1
    ((j.contMDiff_normalPart gN).contMDiffAt.comp x₀ h₂)
  refine h₃.2.congr_of_eventuallyEq ?_
  filter_upwards [hσg] with x hx
  rw [← hx, conformalSymplecticNormalLift_mk, comp_apply, Bundle.Pullback.lift_mk]

end SmoothEmbedding

end TauCeti
