/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.ClosedDisc.Double
public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.ClosedDisc.HalfTwist.Section
public import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Complex
import TauCeti.Analysis.Complex.Conformal.LocalIndex
import TauCeti.Geometry.Manifold.PullbackGroupoid

/-!
# Interior section indices of the half twists

The doubled half-twist section has index `sign(k) * (|k| / 2)` at the centre of each
sheet, with zero index when the profile is nonzero there. On the Riemann sphere the base
coordinates at the two centres are the affine and reciprocal coordinates, respectively.
The conjugation in the reciprocal coordinate matches the conjugation of the doubled section.
-/

public section

noncomputable section

open Bundle CategoryTheory Complex ComplexConjugate Filter Module OnePoint Set
open TauCeti TauCeti.FiniteRankBundleCore TauCeti.VectorBundleOrientation
open scoped Complex.UnitDisc Manifold Topology

namespace Complex.UnitClosedDisc

local notation "A" => (borderedInterior 𝕔𝔻 : Set 𝕔𝔻)ᶜ
local notation "D" => SchottkyDouble 𝕔𝔻
local notation "B" k => doubleAlong (halfTwistCore k) (isRealAlong_halfTwistCore k)
local notation "σ" k => doubleAlongSection (isRealAlong_halfTwistCore k)
  (halfTwistSection k) (halfTwistSection_real k)
local notation "V" => (Fin 1 → ℂ)
local notation "G" k => (Fin (FiniteRankBundleCore.rank (B k)) → ℂ)

/-- The doubled half-twist section evaluated at the constant unit vector of the trivial line. -/
@[expose] def halfTwistDoubledSection (k : ℤ) (y : D) : (B k).core.Fiber y :=
  (σ k).fiberMap y (fun _ ↦ 1)

/-- The doubled half-twist section is continuous. -/
theorem continuous_halfTwistDoubledSection (k : ℤ) :
    Continuous fun y ↦ TotalSpace.mk' (G k) y (halfTwistDoubledSection k y) := by
  let u (y : D) : (trivial ℂ D 1).core.TotalSpace := ⟨y, fun _ ↦ 1⟩
  have hu : Continuous u := continuous_trivial_iff.2 ⟨continuous_id, continuous_const⟩
  simpa only [Function.comp_def, u, VectorBundleCore.CoordinateHom.totalSpaceMap_def,
    TotalSpace.proj, TotalSpace.snd, halfTwistDoubledSection] using
    (σ k).continuous_totalSpaceMap.comp hu

/-- The zeros of the doubled section are the zeros of the original profile on either sheet. -/
theorem halfTwistDoubledSection_eq_zero_iff (k : ℤ) (y : D) :
    halfTwistDoubledSection k y = 0 ↔ halfTwistProfile k (DoubleAlong.fold A y) = 0 := by
  rw [← halfTwistSection_eq_zero_iff, ← doubleAlongSection_eq_zero_iff
    (isRealAlong_halfTwistCore k) (halfTwistSection k) (halfTwistSection_real k) y]
  constructor
  · intro hy
    have hzero (f : V →L[ℂ] V) (hf : f (fun _ ↦ 1) = 0) : f = 0 := by
      ext v i
      have h : v = v 0 • (fun _ : Fin 1 ↦ (1 : ℂ)) := by
        ext j
        simp [Subsingleton.elim j (0 : Fin 1)]
      rw [h, _root_.map_smul, hf]
      simp
    exact hzero _ hy
  · intro hy
    exact DFunLike.congr_fun hy _

/-- The doubled half-twist section, regarded as a section of the reconstructed bundle, has
finitely many zeros. -/
theorem finite_setOf_halfTwistDoubledSection_eq_zero (k : ℤ) :
    {y | halfTwistDoubledSection k y = 0}.Finite := by
  refine (finite_setOf_doubleAlongSection_halfTwistSection_eq_zero k).subset fun y hy ↦ ?_
  exact (doubleAlongSection_eq_zero_iff _ _ _ y).2
    ((halfTwistSection_eq_zero_iff _ _).2 ((halfTwistDoubledSection_eq_zero_iff k y).1 hy))

private theorem halfTwistModel_dim (k : ℤ) : 2 * finrank ℂ (G k) = 2 := by
  simp

local instance (k : ℤ) : VectorBundle ℝ (G k) (B k).core.Fiber :=
  VectorBundle.restrictScalars ℝ ℂ (G k) (B k).core.Fiber

/-- The local index of the doubled half-twist section in the complex orientations. -/
@[expose] def halfTwistSectionIndex (k : ℤ) (y : D) : ℤ :=
  (reindex (finCongr (show 2 * finrank ℂ (G k) = 2 by simp))
    (complex (G k) (B k).core.Fiber)).sectionIndex
    (by rw [finrank_real_eq_two_mul_finrank_complex]; simp)
    (complexHomologicalOrientation D) (continuous_halfTwistDoubledSection k) y

/-- The section index is zero at any point where the doubled half-twist section is nonzero. -/
theorem halfTwistSectionIndex_of_ne_zero (k : ℤ) {y : D}
    (hy : halfTwistDoubledSection k y ≠ 0) : halfTwistSectionIndex k y = 0 :=
  sectionIndex_of_ne_zero _ _ _ _ hy

private def firstSheetChart : OpenPartialHomeomorph D ℂ :=
  schottkyDoubleDiffeomorph.toHomeomorph.transOpenPartialHomeomorph affineChart

private def secondSheetChart : OpenPartialHomeomorph D ℂ :=
  schottkyDoubleDiffeomorph.toHomeomorph.transOpenPartialHomeomorph invChart

private theorem firstSheetChart_inl (x : 𝕔𝔻) :
    firstSheetChart (DoubleAlong.inl A x) = (x : ℂ) := by
  change affineChart (schottkyDoubleDiffeomorph (DoubleAlong.inl A x)) = _
  rw [schottkyDoubleDiffeomorph_inl, affineChart_coe]

private theorem secondSheetChart_inr (x : 𝕔𝔻) :
    secondSheetChart (DoubleAlong.inr A x) = conj (x : ℂ) := by
  change invChart (schottkyDoubleDiffeomorph (DoubleAlong.inr A x)) = _
  rw [schottkyDoubleDiffeomorph_inr]
  by_cases hx : (x : ℂ) = 0
  · rw [hx, unitCircleInversion_zero, invChart_infty, map_zero]
  · rw [unitCircleInversion_coe hx, invChart_coe, inv_inv]

private theorem zero_mem_discInterior : (0 : 𝕔𝔻) ∈ borderedInterior 𝕔𝔻 :=
  mem_borderedInterior_iff.2 (by simp)

private theorem coordChange_halfTwistCore_of_interior (k : ℤ) {i j x : 𝕔𝔻}
    (hi : i ∈ borderedInterior 𝕔𝔻) (hj : j ∈ borderedInterior 𝕔𝔻)
    (hx : x ∈ borderedInterior 𝕔𝔻) (v : V) :
    (halfTwistCore k).core.coordChange i j x v = v := by
  have hi' := mem_borderedInterior_iff.1 hi
  have hj' := mem_borderedInterior_iff.1 hj
  change (halfTwistFrames k).core.core.coordChange i j x v = v
  rw [LocalFrames.coordChange_core_apply]
  have hix : x ∈ (halfTwistFrames k).domain i := by
    rw [halfTwistFrames_domain, mem_halfTwistDomain_of_norm_lt_one hi']
    exact mem_borderedInterior_iff.1 hx
  have hjx : x ∈ (halfTwistFrames k).domain j := by
    rw [halfTwistFrames_domain, mem_halfTwistDomain_of_norm_lt_one hj']
    exact mem_borderedInterior_iff.1 hx
  rw [LocalFrames.frameAt_of_mem _ hix, LocalFrames.frameAt_of_mem _ hjx]
  simp [hi', hj']
  rfl

private theorem halfTwistDoubledSection_inl (k : ℤ) {x : 𝕔𝔻}
    (hx : x ∈ borderedInterior 𝕔𝔻) (j : Fin 1) :
    halfTwistDoubledSection k (DoubleAlong.inl A x) j = halfTwistProfile k x := by
  unfold halfTwistDoubledSection
  rw [fiberMap_doubleAlongSection_inl, fiberMap_halfTwistSection]
  change (((exp (halfTwistExponent k x x))⁻¹ * halfTwistProfile k x) •
    ContinuousLinearMap.id ℂ V) (fun _ ↦ 1) j = _
  simp [halfTwistExponent_of_norm_lt_one, mem_borderedInterior_iff.1 hx]

private theorem halfTwistDoubledSection_inr (k : ℤ) {x : 𝕔𝔻}
    (hx : x ∈ borderedInterior 𝕔𝔻) (j : Fin 1) :
    halfTwistDoubledSection k (DoubleAlong.inr A x) j = halfTwistProfile k (conj (x : ℂ)) := by
  have hstar : star (fun _ : Fin 1 ↦ (1 : ℂ)) = (fun _ : Fin 1 ↦ (1 : ℂ)) := by ext; simp
  unfold halfTwistDoubledSection
  rw [fiberMap_doubleAlongSection_inr]
  let f : V →L[ℂ] V := (halfTwistSection k).fiberMap x
  change (star (WithConv.toConv f)).ofConv (fun _ ↦ 1) j = _
  rw [ContinuousLinearMap.intrinsicStar_apply, hstar, Pi.star_apply]
  have hf : f (fun _ ↦ 1) j = halfTwistDoubledSection k (DoubleAlong.inl A x) j := by
    rw [halfTwistDoubledSection, fiberMap_doubleAlongSection_inl]
    rfl
  rw [hf]
  rw [halfTwistDoubledSection_inl k hx]
  rcases le_or_gt 0 k with hk | hk
  · simp [halfTwistProfile_of_nonneg hk]
  · simp [halfTwistProfile_of_neg hk]

private theorem halfTwistDoubledSection_read (k : ℤ) {p y : D}
    (hp : DoubleAlong.fold A p ∈ borderedInterior 𝕔𝔻)
    (hy : DoubleAlong.fold A y ∈ borderedInterior 𝕔𝔻) :
    ((B k).core.localTriv p (TotalSpace.mk' (G k) y (halfTwistDoubledSection k y))).2 =
      halfTwistDoubledSection k y := by
  rw [VectorBundleCore.localTriv_apply]
  change doubleAlongCoordChange (halfTwistCore k) A y p y (halfTwistDoubledSection k y) = _
  induction y using DoubleAlong.induction_on with
  | hl x =>
    rw [doubleAlongCoordChange_inl]
    exact coordChange_halfTwistCore_of_interior k (i := DoubleAlong.fold A (DoubleAlong.inl A x))
      (x := x) hy hp (by rwa [DoubleAlong.fold_inl] at hy) _
  | hr x =>
    have hx : x ∈ borderedInterior 𝕔𝔻 := by rwa [DoubleAlong.fold_inr] at hy
    have hxa : x ∉ A := fun h ↦ h hx
    let v : Fin (halfTwistCore k).rank → ℂ := halfTwistDoubledSection k (DoubleAlong.inr A x)
    change doubleAlongCoordChange (halfTwistCore k) A (DoubleAlong.inr A x) p
      (DoubleAlong.inr A x) v = v
    rw [doubleAlongCoordChange_inr_of_notMem _ _ _ hxa, DoubleAlong.fold_inr]
    let f : V →L[ℂ] V := (halfTwistCore k).core.coordChange x (DoubleAlong.fold A p) x
    have hstar (w : V) : (star (WithConv.toConv f)).ofConv w = w := by
      rw [ContinuousLinearMap.intrinsicStar_apply, show ∀ w, f w = w from
        coordChange_halfTwistCore_of_interior k hx hp hx, star_star]
    exact hstar v

private theorem localIndex_halfTwistProfile (k : ℤ) (hm : k.natAbs / 2 ≠ 0) :
    (complexHomologicalOrientation ℂ).localIndex (complexHomologicalOrientation ℂ)
        ⟨halfTwistProfile k, continuous_halfTwistProfile k⟩ 0 =
      if 0 ≤ k then ((k.natAbs / 2 : ℕ) : ℤ) else -((k.natAbs / 2 : ℕ) : ℤ) := by
  let g : C(ℂ, ℂ) := ⟨fun z ↦ z ^ (k.natAbs / 2) * (1 + z) ^ (k.natAbs % 2), by fun_prop⟩
  let O := complexHomologicalOrientation ℂ
  have hg : O.localIndex O g 0 = ((k.natAbs / 2 : ℕ) : ℤ) :=
    O.localIndex_eq_of_eventually_eq_mul_pow hm
      (by fun_prop : ContinuousAt (fun z : ℂ ↦ (1 + z) ^ (k.natAbs % 2)) 0)
      (by simp) (.of_forall fun z ↦ by simp [g, mul_comm])
  rcases le_or_gt 0 k with hk | hk
  · have h : (⟨halfTwistProfile k, continuous_halfTwistProfile k⟩ : C(ℂ, ℂ)) = g :=
      ContinuousMap.ext (halfTwistProfile_of_nonneg hk)
    simp only [hk, ↓reduceIte, h]
    exact hg
  · have h : (⟨halfTwistProfile k, continuous_halfTwistProfile k⟩ : C(ℂ, ℂ)) =
        (⟨starRingEnd ℂ, continuous_conj⟩ : C(ℂ, ℂ)).comp g :=
      ContinuousMap.ext (halfTwistProfile_of_neg hk)
    simp only [hk.not_ge, ↓reduceIte, h]
    rw [O.localIndex_conj_comp, hg]

private theorem halfTwistSectionIndex_of_profile (k : ℤ) {p : D}
    (hp : DoubleAlong.fold A p = 0) {φ : OpenPartialHomeomorph D ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 D) (hsrc : p ∈ φ.source) (hzero : φ p = 0)
    (hread : ∀ᶠ y in 𝓝 p, ∀ j : Fin 1,
      halfTwistDoubledSection k y j = halfTwistProfile k (φ y)) :
    halfTwistSectionIndex k p =
      if 0 ≤ k then ((k.natAbs / 2 : ℕ) : ℤ) else -((k.natAbs / 2 : ℕ) : ℤ) := by
  have hpi : DoubleAlong.fold A p ∈ borderedInterior 𝕔𝔻 := hp ▸ zero_mem_discInterior
  have hne : halfTwistDoubledSection k p = 0 ↔ 2 ≤ k.natAbs := by
    rw [halfTwistDoubledSection_eq_zero_iff, hp, halfTwistProfile_eq_zero_iff]
    simp
  by_cases hm : k.natAbs / 2 = 0
  · unfold halfTwistSectionIndex
    rw [sectionIndex_of_ne_zero _ _ _ _ (fun h ↦ by have := hne.1 h; omega), hm, Nat.cast_zero,
      neg_zero, ite_self]
  have h : halfTwistDoubledSection k p = 0 := hne.2 (by omega)
  have htriv := (B k).trivializationAt_core p
  let e := trivializationAt (G k) (B k).core.Fiber p
  have hze : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  let g : C(ℂ, ℂ) := ⟨halfTwistProfile k, continuous_halfTwistProfile k⟩
  unfold halfTwistSectionIndex
  rw [sectionIndex_complex_eq_localIndex (continuous_halfTwistDoubledSection k) h hze hφ hsrc
    (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ) (halfTwistModel_dim k) g, hzero,
    localIndex_halfTwistProfile k hm]
  filter_upwards [hread, ((DoubleAlong.fold A).continuous.tendsto p).eventually
      ((borderedInterior 𝕔𝔻).isOpen.mem_nhds hpi)] with y hy hiy
  change g (φ y) = (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ)
    (e (TotalSpace.mk' (G k) y (halfTwistDoubledSection k y))).2
  rw [show e = (B k).core.localTriv p from htriv, halfTwistDoubledSection_read k hpi hiy]
  exact (hy _).symm

/-- The index at the centre of the first sheet is the signed whole half of the absolute
twist. It is zero for `k = 0` and `k = ±1`, when the centre is not a zero. -/
theorem halfTwistSectionIndex_inl_zero (k : ℤ) :
    halfTwistSectionIndex k (DoubleAlong.inl A 0) =
      if 0 ≤ k then ((k.natAbs / 2 : ℕ) : ℤ) else -((k.natAbs / 2 : ℕ) : ℤ) := by
  refine halfTwistSectionIndex_of_profile k (DoubleAlong.fold_inl A 0)
    (φ := firstSheetChart)
    (schottkyDoubleDiffeomorph.transOpenPartialHomeomorph_mem_maximalAtlas
      (by simp) affineChart_mem_maximalAtlas) ?_ (by simp [firstSheetChart_inl]) ?_
  · change schottkyDoubleDiffeomorph (DoubleAlong.inl A 0) ∈ affineChart.source
    simp [affineChart_source]
  · have h := (SchottkyDouble.isOpenEmbedding_interiorInl (M := 𝕔𝔻)).isOpen_range.mem_nhds
      (show DoubleAlong.inl A 0 ∈ range (SchottkyDouble.interiorInl 𝕔𝔻) from
        ⟨⟨0, zero_mem_discInterior⟩, SchottkyDouble.interiorInl_apply _⟩)
    filter_upwards [h] with _ hy
    obtain ⟨⟨y, hy⟩, rfl⟩ := hy
    rw [SchottkyDouble.interiorInl_apply, firstSheetChart_inl]
    exact halfTwistDoubledSection_inl k hy

/-- The centre of the second sheet contributes the same signed index as the first sheet.
In the holomorphic reciprocal chart the doubled section is read as the same profile. -/
theorem halfTwistSectionIndex_inr_zero (k : ℤ) :
    halfTwistSectionIndex k (DoubleAlong.inr A 0) =
      if 0 ≤ k then ((k.natAbs / 2 : ℕ) : ℤ) else -((k.natAbs / 2 : ℕ) : ℤ) := by
  refine halfTwistSectionIndex_of_profile k (DoubleAlong.fold_inr A 0)
    (φ := secondSheetChart)
    (schottkyDoubleDiffeomorph.transOpenPartialHomeomorph_mem_maximalAtlas
      (by simp) invChart_mem_maximalAtlas) ?_ (by simp [secondSheetChart_inr]) ?_
  · change schottkyDoubleDiffeomorph (DoubleAlong.inr A 0) ∈ invChart.source
    simp [invChart_source]
  · have h := (SchottkyDouble.isOpenEmbedding_interiorInr (M := 𝕔𝔻)).isOpen_range.mem_nhds
      (show DoubleAlong.inr A 0 ∈ range (SchottkyDouble.interiorInr 𝕔𝔻) from
        ⟨⟨0, zero_mem_discInterior⟩, SchottkyDouble.interiorInr_apply _⟩)
    filter_upwards [h] with _ hy
    obtain ⟨⟨y, hy⟩, rfl⟩ := hy
    rw [SchottkyDouble.interiorInr_apply, secondSheetChart_inr]
    exact halfTwistDoubledSection_inr k hy

end Complex.UnitClosedDisc
