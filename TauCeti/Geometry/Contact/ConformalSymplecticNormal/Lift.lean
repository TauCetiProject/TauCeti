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

For a smooth embedding `j : Q → N` into a contact manifold `(N, D')` and a smooth metric `gN` on
`N`, the `gN`-normal part `u - dj_q (P u)` of a representative `u` of a class of `CSN(j)` does not
depend on the representative (`TauCeti.SmoothEmbedding.conformalSymplecticNormalLift`). It lies in
the Levi orthogonal and represents the class
(`TauCeti.SmoothEmbedding.mk_conformalSymplecticNormalLift`), it is `gN`-orthogonal to the tangent
image, and it depends smoothly on the class
(`TauCeti.SmoothEmbedding.contMDiffAt_conformalSymplecticNormalLift`), by the smoothness criterion
`TauCeti.contMDiffAt_totalSpace_conformalSymplecticNormal_iff` for maps into `CSN(j)`.

## Main results

* `TauCeti.SmoothEmbedding.conformalSymplecticNormalLift`: the normal representatives of
  conformal symplectic normal classes.
* `TauCeti.SmoothEmbedding.coe_eq_conformalSymplecticNormalLift_iff`: they are the
  representatives with vanishing tangential part.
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

/-- A representative `a` of a class `x` is the normal representative of `x` exactly when its
tangential part vanishes. -/
theorem coe_eq_conformalSymplecticNormalLift_iff {q : Q}
    {a : ((LinearMap.range (mfderiv J K j q).toLinearMap).comap (D' (j q)).subtype).orthogonalBilin
      (distributionLeviForm D' (j q))} {x : ConformalSymplecticNormal J D' j q}
    (ha : Submodule.Quotient.mk a = x) :
    ((a : D' (j q)) : TangentSpace K (j q)) = conformalSymplecticNormalLift D' j gN q x ↔
      j.tangentialPart gN q ((a : D' (j q)) : TangentSpace K (j q)) = 0 := by
  subst ha
  refine ⟨fun h ↦ by rw [h, tangentialPart_conformalSymplecticNormalLift], fun h ↦ ?_⟩
  rw [conformalSymplecticNormalLift_mk, normalPart_apply, h, map_zero, sub_zero]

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

/-- The normal representative of a class `x` is the image of a representative of `x`. -/
private theorem exists_coe_eq_conformalSymplecticNormalLift_and_mk_eq
    (hD' : IsContactDistribution K ∞ D') (hj : IsHorizontalMap J D' j) {q : Q}
    (x : ConformalSymplecticNormal J D' j q) :
    ∃ a : ((LinearMap.range (mfderiv J K j q).toLinearMap).comap (D' (j q)).subtype).orthogonalBilin
        (distributionLeviForm D' (j q)),
      ((a : D' (j q)) : TangentSpace K (j q)) = conformalSymplecticNormalLift D' j gN q x ∧
        Submodule.Quotient.mk a = x :=
  exists_mk_eq_of_sub_conformalSymplecticNormalLift_mem_range j gN hD' hj x
    (by rw [sub_self]; exact zero_mem _)

/-- The normal representatives of conformal symplectic normal classes lie in the Levi orthogonal
of the tangent image. -/
theorem conformalSymplecticNormalLift_mem_leviOrthogonal (hD' : IsContactDistribution K ∞ D')
    (hj : IsHorizontalMap J D' j) {q : Q} (x : ConformalSymplecticNormal J D' j q) :
    conformalSymplecticNormalLift D' j gN q x ∈ leviOrthogonal J D' j q := by
  obtain ⟨a, ha, -⟩ := exists_coe_eq_conformalSymplecticNormalLift_and_mk_eq j gN hD' hj x
  exact ha ▸ coe_mem_leviOrthogonal a

/-- The normal representatives of conformal symplectic normal classes lie in the contact
hyperplanes. -/
theorem conformalSymplecticNormalLift_mem (hD' : IsContactDistribution K ∞ D')
    (hj : IsHorizontalMap J D' j) {q : Q} (x : ConformalSymplecticNormal J D' j q) :
    conformalSymplecticNormalLift D' j gN q x ∈ D' (j q) :=
  leviOrthogonal_le (conformalSymplecticNormalLift_mem_leviOrthogonal j gN hD' hj x)

/-- The normal representatives of conformal symplectic normal classes, read in the contact
hyperplanes, lie in the orthogonal of the tangent image for the Levi form. -/
theorem conformalSymplecticNormalLift_mem_orthogonalBilin (hD' : IsContactDistribution K ∞ D')
    (hj : IsHorizontalMap J D' j) {q : Q} (x : ConformalSymplecticNormal J D' j q) :
    (⟨conformalSymplecticNormalLift D' j gN q x, conformalSymplecticNormalLift_mem j gN hD' hj x⟩ :
        D' (j q)) ∈
      ((LinearMap.range (mfderiv J K j q).toLinearMap).comap (D' (j q)).subtype).orthogonalBilin
        (distributionLeviForm D' (j q)) :=
  (mk_mem_orthogonalBilin_iff _).2 (conformalSymplecticNormalLift_mem_leviOrthogonal j gN hD' hj x)

/-- The normal representative of a conformal symplectic normal class represents that class. -/
theorem mk_conformalSymplecticNormalLift (hD' : IsContactDistribution K ∞ D')
    (hj : IsHorizontalMap J D' j) {q : Q} (x : ConformalSymplecticNormal J D' j q)
    (h₁ : conformalSymplecticNormalLift D' j gN q x ∈ D' (j q))
    (h₂ : ⟨conformalSymplecticNormalLift D' j gN q x, h₁⟩ ∈
      ((LinearMap.range (mfderiv J K j q).toLinearMap).comap (D' (j q)).subtype).orthogonalBilin
        (distributionLeviForm D' (j q))) :
    Submodule.Quotient.mk ⟨⟨conformalSymplecticNormalLift D' j gN q x, h₁⟩, h₂⟩ = x := by
  obtain ⟨a, ha, hax⟩ := exists_coe_eq_conformalSymplecticNormalLift_and_mk_eq j gN hD' hj x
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
