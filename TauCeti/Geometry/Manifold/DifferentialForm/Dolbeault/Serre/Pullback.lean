/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Complex
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.HodgeStar
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Diffeomorph

/-!
# Pulling back the equations for harmonic representatives

Pullback by an oriented local Riemannian isometry commutes with the conjugate Hodge star.
We use this to transport the two closedness equations for harmonic forms, together with the
condition of representing a prescribed class, under a pseudoholomorphic isometry.
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti

open SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

namespace SmoothAlmostComplexStructure

variable {J : SmoothAlmostComplexStructure I M} {J' : SmoothAlmostComplexStructure I' N}

/-- Pullback by a pseudoholomorphic diffeomorphism is bijective on smooth forms of fixed type. -/
theorem bijective_mpullbackType {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Φ : M ≃ₘ⟮I, I'⟯ N) (hΦ : IsPseudoholomorphic J J' Φ) (p q : ℕ) :
    Function.Bijective (mpullbackType (F := V) Φ.contMDiff hΦ p q) := by
  constructor
  · intro α β h
    apply Subtype.ext
    apply (mpullbackEquiv (k := p + q) (F := V) ℂ Φ).injective
    simpa only [mpullbackEquiv_apply, coe_mpullbackType] using congrArg Subtype.val h
  · intro β
    obtain ⟨α, hα⟩ := (mpullbackEquiv (k := p + q) (F := V) ℂ Φ).surjective β.val
    refine ⟨⟨J'.typeProjection p q α, (J'.mem_typeForms p q _).2
      (J'.isOfType_typeProjection rfl _)⟩, Subtype.ext ?_⟩
    rw [mpullbackEquiv_apply] at hα
    simp only [coe_mpullbackType, mpullback_typeProjection _ hΦ, hα]
    exact ((J.mem_typeForms p q _).1 β.property).typeProjection_self

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {p q k : ℕ}

/-- Pullback by a pseudoholomorphic diffeomorphism reflects as well as preserves exactness. -/
theorem mpullbackType_mem_range_delBarType_iff (Φ : M ≃ₘ⟮I, I'⟯ N)
    (hΦ : IsPseudoholomorphic J J' Φ) (β : J'.typeForms (F := V) p (q + 1)) :
    mpullbackType Φ.contMDiff hΦ p (q + 1) β ∈ LinearMap.range (J.delBarType p q) ↔
      β ∈ LinearMap.range (J'.delBarType p q) := by
  constructor
  · rintro ⟨α, hα⟩
    obtain ⟨γ, rfl⟩ := (bijective_mpullbackType (V := V) Φ hΦ p q).surjective α
    rw [delBarType_mpullbackType] at hα
    exact ⟨γ, (bijective_mpullbackType (V := V) Φ hΦ p (q + 1)).injective hα⟩
  · rintro ⟨α, rfl⟩
    exact ⟨_, delBarType_mpullbackType _ Φ.contMDiff hΦ p q α⟩

/-- Closedness is invariant under pullback by a pseudoholomorphic diffeomorphism. -/
theorem delBar_mpullback_eq_zero_iff (Φ : M ≃ₘ⟮I, I'⟯ N)
    (hΦ : IsPseudoholomorphic J J' Φ) (α : SmoothForm I' N V k) :
    J.delBar (SmoothForm.mpullback Φ Φ.contMDiff α) = 0 ↔ J'.delBar α = 0 := by
  rw [← mpullback_delBar _ Φ.contMDiff hΦ]
  rw [← mpullbackEquiv_apply ℂ Φ, LinearEquiv.map_eq_zero_iff]

end SmoothAlmostComplexStructure

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I' ∞ F (fun y : N ↦ TangentSpace I' y)]
  {m k l : ℕ} {o : Manifold.Orientation I M (Fin m)} {o' : Manifold.Orientation I' N (Fin m)}

/-- Pullback by an orientation-preserving local isometry commutes with the conjugate Hodge
star on complex-valued forms. -/
theorem IsLocalRiemannianIsometry.barHodgeStar_mpullback {φ : M → N}
    (hφ : IsLocalRiemannianIsometry I I' φ) (ho : ∀ x, o.IsOrientationPreservingAt o' φ x)
    (hkl : k + l = m) (α : SmoothForm I' N ℂ k) :
    barHodgeStar o hkl (SmoothForm.mpullback φ hφ.contMDiff α) =
      SmoothForm.mpullback φ hφ.contMDiff (barHodgeStar o' hkl α) := by
  apply ext_mapCoeff_reCLM_imCLM <;>
    simp only [← SmoothForm.mpullback_mapCoeff, mapCoeff_reCLM_barHodgeStar,
      mapCoeff_imCLM_barHodgeStar, hφ.hodgeStar_mpullback ho, map_neg]

end TauCeti
