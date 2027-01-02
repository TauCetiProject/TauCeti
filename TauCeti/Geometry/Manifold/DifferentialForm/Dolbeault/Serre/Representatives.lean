/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Serre.Pullback
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Dolbeault
public import TauCeti.Geometry.Symplectic.Manifold.Nijenhuis
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Dolbeault.Hodge
import TauCeti.Geometry.Manifold.ModelTransport.Interior
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Symplectic.Manifold.Nijenhuis.Pullback

/-!
# Harmonic representatives for integrable almost complex structures

For positive antiholomorphic degree a scalar form is harmonic precisely when both it and its
conjugate Hodge star are closed under `∂bar`. We use this description to transport the Dolbeault
Hodge theorem from real coordinate space to an arbitrary finite-dimensional model. The metric,
orientation and almost complex structure are transported along the same diffeomorphism.
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti.SmoothAlmostComplexStructure

open SmoothForm

variable {p q l d : ℕ}

/-- A form of positive degree is killed by `∂bar*` exactly when its conjugate Hodge star is
`∂bar`-closed. No integrability, compactness or compatibility assumption is needed here. -/
theorem delBar_barHodgeStar_eq_zero_iff
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (J : SmoothAlmostComplexStructure I M) {m k : ℕ} (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (β : SmoothForm I M ℂ (k + 1)) :
    J.delBar (barHodgeStar o hkl β) = 0 ↔ J.delBarCodifferential o hkl β = 0 := by
  refine ⟨fun h ↦ ?_, J.delBar_barHodgeStar_eq_zero o hkl⟩
  have he := J.delBarCodifferential_barHodgeStar_eq_zero o (by omega) hkl h
  rw [barHodgeStar_barHodgeStar, neg_one_pow_smul_eq_neg_one_pow_smul ℂ (S := ℝ),
    map_smul] at he
  exact (smul_eq_zero.mp he).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

private theorem delBar_eq_zero_iff_existsUnique_barHodgeStar_coordinate
    {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
    [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
    (J : SmoothAlmostComplexStructure 𝓘(ℝ, CoordinateSpace n) M)
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin (2 * d)))
    (hJ : ∀ x (u v : TangentSpace 𝓘(ℝ, CoordinateSpace n) x), ⟪J x u, v⟫ = -⟪u, J x v⟫)
    (hN : J.nijenhuis = 0) (hkl : p + q + 1 + l = 2 * d)
    (β : J.typeForms (F := ℂ) p (q + 1)) :
    J.delBar β.val = 0 ↔ ∃! γ : J.typeForms (F := ℂ) p (q + 1),
      J.delBar γ.val = 0 ∧ J.delBar (barHodgeStar o hkl γ.val) = 0 ∧
        β - γ ∈ LinearMap.range (J.delBarType p q) := by
  have hk : J.delBar β.val = 0 ↔ β ∈ LinearMap.ker (J.delBarType (F := ℂ) p (q + 1)) := by
    rw [LinearMap.mem_ker, ← Submodule.coe_eq_zero (x := J.delBarType p (q + 1) β),
      coe_delBarType]
  rw [hk, J.ker_delBarType_eq_range_sup_delBarHarmonicTypeForms o hJ hN hkl]
  refine ⟨fun hb ↦ ?_, ?_⟩
  · obtain ⟨η, hη, γ, hγ, he⟩ := Submodule.mem_sup.mp hb
    obtain ⟨hc, hd⟩ := (J.mem_delBarHarmonicTypeForms o hkl γ).mp hγ
    have hex : β - γ ∈ LinearMap.range (J.delBarType p q) := by
      rwa [← he, add_sub_cancel_right]
    refine ⟨γ, ⟨hd, J.delBar_barHodgeStar_eq_zero o hkl hc, hex⟩, ?_⟩
    rintro δ ⟨-, hδ, heδ⟩
    have hz := (J.delBar_barHodgeStar_eq_zero_iff o hkl δ.val).mp hδ
    apply sub_eq_zero.mp
    apply Submodule.disjoint_def.mp
      (J.disjoint_range_delBarType_ker_delBarCodifferential_comp_subtype o hJ hkl)
    · simpa only [sub_sub_sub_cancel_left] using
        (LinearMap.range (J.delBarType (F := ℂ) p q)).sub_mem hex heδ
    · rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.coe_sub,
        map_sub, hz, hc, sub_zero]
  · rintro ⟨γ, ⟨hd, hs, he⟩, -⟩
    exact Submodule.mem_sup.mpr ⟨_, he, γ, (J.mem_delBarHarmonicTypeForms o hkl γ).mpr
      ⟨(J.delBar_barHodgeStar_eq_zero_iff o hkl γ.val).mp hs, hd⟩, sub_add_cancel _ _⟩

/-- **Unique harmonic representative in positive antiholomorphic degree.** For an integrable
orthogonal almost complex structure on a compact boundaryless Riemannian manifold, a `(p,q+1)`-form
is closed iff it differs by an exact form from a unique closed form with closed conjugate star. -/
theorem delBar_eq_zero_iff_existsUnique_barHodgeStar
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (J : SmoothAlmostComplexStructure I M) (o : Manifold.Orientation I M (Fin (2 * d)))
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫)
    (hN : J.nijenhuis = 0) (hkl : p + q + 1 + l = 2 * d)
    (β : J.typeForms (F := ℂ) p (q + 1)) :
    J.delBar β.val = 0 ↔ ∃! γ : J.typeForms (F := ℂ) p (q + 1),
      J.delBar γ.val = 0 ∧ J.delBar (barHodgeStar o hkl γ.val) = 0 ∧
        β - γ ∈ LinearMap.range (J.delBarType p q) := by
  obtain ⟨N, _, _, _, ⟨Φ⟩⟩ := exists_diffeomorph_modelWithCornersSelf_of_finrank_eq I M
    (F' := CoordinateSpace (finrank ℝ E)) (by simp)
  have : T2Space N := Φ.toHomeomorph.symm.t2Space
  have : CompactSpace N := Φ.toHomeomorph.symm.compactSpace
  let I' := 𝓘(ℝ, CoordinateSpace (finrank ℝ E))
  have hdΦ (y) : (mfderiv I' I Φ y).IsInvertible := Φ.isInvertible_mfderiv (by simp)
  let g := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  let g' := g.pullback Φ Φ.contMDiff fun y ↦ (hdΦ y).injective
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace I' y) := ⟨g'.toRiemannianMetric⟩
  have := Bundle.instIsContMDiffRiemannianBundle g'
  have hi : IsLocalRiemannianIsometry I' I Φ := by
    have h := g.isLocalRiemannianIsometry_pullback_of_isInvertible Φ.contMDiff hdΦ
    rwa [ContMDiffRiemannianMetric.toRiemannianMetric_ofIsContMDiffRiemannianBundle] at h
  have hΦ := isPseudoholomorphic_pullback Φ J
  let o' := o.pullback (Φ.contMDiff.of_le (by simp)) hdΦ (by simpa using o.card_eq)
  have ho : ∀ y, o'.IsOrientationPreservingAt o Φ y :=
    Manifold.Orientation.isOrientationPreservingAt_pullback o _ hdΦ _
  have hJ' (y : N) (u v : TangentSpace I' y) :
      ⟪pullback Φ J y u, v⟫ = -⟪u, pullback Φ J y v⟫ := by
    have h := (isPseudoholomorphic_iff.1 hΦ y).mfderiv_apply_commute
    rw [← hi.inner_mfderiv y, ← hi.inner_mfderiv y u, h, h, hJ]
  have he := delBar_eq_zero_iff_existsUnique_barHodgeStar_coordinate (pullback Φ J) o' hJ'
    ((nijenhuis_pullback_eq_zero_iff Φ J).2 hN) hkl (mpullbackType Φ.contMDiff hΦ p (q + 1) β)
  rw [(bijective_mpullbackType (V := ℂ) Φ hΦ p (q + 1)).existsUnique_iff] at he
  simpa only [coe_mpullbackType, hi.barHodgeStar_mpullback ho, delBar_mpullback_eq_zero_iff Φ hΦ,
    ← map_sub, mpullbackType_mem_range_delBarType_iff Φ hΦ] using he

end TauCeti.SmoothAlmostComplexStructure
