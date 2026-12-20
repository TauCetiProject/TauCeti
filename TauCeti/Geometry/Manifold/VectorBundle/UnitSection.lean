/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.UnitSection
public import TauCeti.Geometry.Manifold.VectorBundle.Scalar
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.Diffeomorph
public import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# A smooth unit section trivializes a real line bundle smoothly

Let `E → B` be a `C^n` real vector bundle of rank one with a `C^n` fibrewise inner product, and
`u` a `C^n` section of unit vectors. The homeomorphism
`TauCeti.VectorBundle.unitSectionHomeomorph : B × ℝ ≃ₜ TotalSpace F E`, `(b, t) ↦ t • u b`, with
inverse `v ↦ (b, ⟪v, u b⟫)`, is then a `C^n` diffeomorphism,
`TauCeti.VectorBundle.unitSectionDiffeomorph`. Smoothness of the map is that of fibrewise scalar
multiplication along a varying base point (`ContMDiff.smul_totalSpace`), and smoothness of the
inverse is that of the inner product of two smooth maps into the bundle
(`ContMDiff.inner_bundle`).

The file also rescales sections to unit length. For a smooth section `α` and `a > 0` there is a
smooth function `g` with `g = ‖α‖⁻¹` wherever `‖α‖² ≥ a`
(`TauCeti.VectorBundle.exists_contMDiff_eq_inv_norm`), so `g • α` is a smooth section of unit
length there. In particular the normalization `‖α‖⁻¹ • α` agrees with a smooth section near every
compact set on which `α` has no zero
(`TauCeti.VectorBundle.exists_contMDiff_eqOn_inv_norm_smul_of_isCompact`). Near any point a
smooth Riemannian bundle of positive rank has a smooth section of unit length
(`TauCeti.VectorBundle.exists_contMDiff_section_norm_eq_one`).
-/

public section

open Bundle Module Set
open scoped Manifold ContDiff

namespace TauCeti.VectorBundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ∞ω}
  [IsContMDiffRiemannianBundle IB n F E] {u : ∀ b, E b}

variable (IB F E) in
/-- **A smooth unit section trivializes a real line bundle smoothly.** For a `C^n` section `u` of
unit vectors of a real vector bundle of rank one with a `C^n` fibrewise inner product, the map
`(b, t) ↦ t • u b` is a `C^n` diffeomorphism `B × ℝ ≃ TotalSpace F E`, with inverse
`v ↦ (b, ⟪v, u b⟫)`. -/
noncomputable def unitSectionDiffeomorph (hF : finrank ℝ F = 1)
    (hu : ContMDiff IB (IB.prod 𝓘(ℝ, F)) n fun b ↦ TotalSpace.mk' F b (u b))
    (hu1 : ∀ b, ‖u b‖ = 1) :
    Diffeomorph (IB.prod 𝓘(ℝ, ℝ)) (IB.prod 𝓘(ℝ, F)) (B × ℝ) (TotalSpace F E) n where
  toEquiv :=
    letI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := IB) (n := n)
      (F := F) (V := E)
    (unitSectionHomeomorph F E hF hu.continuous hu1).toEquiv
  contMDiff_toFun := by
    let := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := IB) (n := n)
      (F := F) (V := E)
    rw [Homeomorph.coe_toEquiv, funext (unitSectionHomeomorph_apply hF hu.continuous hu1)]
    exact ContMDiff.smul_totalSpace (g := fun p : B × ℝ ↦ TotalSpace.mk' F p.1 (u p.1))
      contMDiff_snd (hu.comp contMDiff_fst)
  contMDiff_invFun := by
    let := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := IB) (n := n)
      (F := F) (V := E)
    rw [Homeomorph.coe_symm_toEquiv,
      funext (unitSectionHomeomorph_symm_apply hF hu.continuous hu1)]
    refine (Bundle.contMDiff_proj E).prodMk ?_
    exact ContMDiff.inner_bundle (v := fun p : TotalSpace F E ↦ p.snd)
      (w := fun p : TotalSpace F E ↦ u p.proj) contMDiff_id (hu.comp (Bundle.contMDiff_proj E))

variable (hF : finrank ℝ F = 1)
  (hu : ContMDiff IB (IB.prod 𝓘(ℝ, F)) n fun b ↦ TotalSpace.mk' F b (u b)) (hu1 : ∀ b, ‖u b‖ = 1)

@[simp]
theorem unitSectionDiffeomorph_apply (p : B × ℝ) :
    unitSectionDiffeomorph IB F E hF hu hu1 p = TotalSpace.mk' F p.1 (p.2 • u p.1) :=
  letI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := IB) (n := n)
    (F := F) (V := E)
  unitSectionHomeomorph_apply hF hu.continuous hu1 p

@[simp]
theorem unitSectionDiffeomorph_symm_apply (p : TotalSpace F E) :
    (unitSectionDiffeomorph IB F E hF hu hu1).symm p = (p.proj, inner ℝ p.snd (u p.proj)) :=
  letI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := IB) (n := n)
    (F := F) (V := E)
  unitSectionHomeomorph_symm_apply hF hu.continuous hu1 p

/-- The diffeomorphism `unitSectionDiffeomorph` is the homeomorphism `unitSectionHomeomorph`. -/
theorem toHomeomorph_unitSectionDiffeomorph :
    letI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := IB) (n := n)
      (F := F) (V := E)
    (unitSectionDiffeomorph IB F E hF hu hu1).toHomeomorph =
      unitSectionHomeomorph F E hF hu.continuous hu1 :=
  (rfl)

end TauCeti.VectorBundle

/-! ### Local unit sections -/

namespace TauCeti.VectorBundle

/-- A smooth function equal to `1 / √t` for `t ≥ 2 a` and to `0` for `t ≤ a`. -/
private noncomputable def unitScale (a t : ℝ) : ℝ :=
  Real.smoothTransition (t / a - 1) * (√t)⁻¹

private theorem contDiff_unitScale {a : ℝ} (ha : 0 < a) : ContDiff ℝ ∞ (unitScale a) := by
  refine contDiff_iff_contDiffAt.2 fun t ↦ ?_
  rcases lt_or_ge t a with ht | ht
  · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    rw [unitScale, Real.smoothTransition.zero_of_nonpos, zero_mul]
    rw [sub_nonpos, div_le_one ha]
    exact hs.le
  · have ht0 : t ≠ 0 := (ha.trans_le ht).ne'
    exact (Real.smoothTransition.contDiff.contDiffAt.comp t
      ((contDiffAt_id.div_const a).sub contDiffAt_const)).mul
      ((Real.contDiffAt_sqrt ht0).inv (Real.sqrt_ne_zero'.2 (ha.trans_le ht)))

private theorem unitScale_of_le {a t : ℝ} (ha : 0 < a) (ht : 2 * a ≤ t) :
    unitScale a t = (√t)⁻¹ := by
  rw [unitScale, Real.smoothTransition.one_of_one_le, one_mul]
  rw [le_sub_iff_add_le, le_div_iff₀ ha]
  linarith

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] [IsContMDiffRiemannianBundle IB ∞ F E]

/-- **Inverting the norm of a section away from its small values.** For a smooth section `α` of a
smooth Riemannian bundle and `a > 0`, some smooth function `g` equals `‖α‖⁻¹` wherever
`‖α‖² ≥ a`, so `g • α` is a smooth section of unit length there. -/
theorem exists_contMDiff_eq_inv_norm {α : Π b, E b} (hα : CMDiff ∞ (T% α)) {a : ℝ}
    (ha : 0 < a) : ∃ g : B → ℝ, CMDiff ∞ g ∧ ∀ b, a ≤ ‖α b‖ ^ 2 → g b = ‖α b‖⁻¹ := by
  refine ⟨fun b ↦ unitScale (a / 2) (‖α b‖ ^ 2), (contDiff_unitScale (half_pos ha)).comp_contMDiff
    ((contMDiff_norm_sq_bundle IB ∞ F E).comp hα), fun b hb ↦ ?_⟩
  dsimp only
  rw [unitScale_of_le (half_pos ha) (by linarith), Real.sqrt_sq (norm_nonneg _)]

/-- **The normalization of a section is smooth near a compact set where it does not vanish.** For
a smooth section `σ` of a smooth Riemannian bundle with no zero on a compact set `K`, some smooth
section `u` equals `‖σ‖⁻¹ • σ` on an open set containing `K`, on which `σ` has no zero. -/
theorem exists_contMDiff_eqOn_inv_norm_smul_of_isCompact {σ : Π b, E b} (hσ : CMDiff ∞ (T% σ))
    {K : Set B} (hK : IsCompact K) (hK0 : ∀ x ∈ K, σ x ≠ 0) :
    ∃ u : Π b, E b, CMDiff ∞ (T% u) ∧ ∃ W : Set B, IsOpen W ∧
      K ⊆ W ∧ ∀ y ∈ W, σ y ≠ 0 ∧ u y = ‖σ y‖⁻¹ • σ y := by
  have hn : Continuous fun y ↦ ‖σ y‖ ^ 2 :=
    ((contMDiff_norm_sq_bundle IB ∞ F E).comp hσ).continuous
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨σ, hσ, ∅, isOpen_empty, subset_rfl, fun _ h ↦ h.elim⟩
  -- `‖σ‖²` has a positive minimum `m` on `K`; normalize `σ` where `‖σ‖² > m / 2`.
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne hn.continuousOn
  have hm : 0 < ‖σ x₀‖ ^ 2 := by
    have := hK0 x₀ hx₀
    positivity
  obtain ⟨g, hg, hgσ⟩ := exists_contMDiff_eq_inv_norm hσ (half_pos hm)
  refine ⟨g • σ, hg.smul_section hσ, {y | ‖σ x₀‖ ^ 2 / 2 < ‖σ y‖ ^ 2},
    isOpen_lt continuous_const hn, fun y hy ↦ ?_, fun y hy ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · have := hmin hy
    simp only [Set.mem_ofPred_eq] at this ⊢
    linarith
  · simp only [Set.mem_ofPred_eq, h, norm_zero] at hy
    linarith
  · rw [Pi.smul_apply', hgσ y (le_of_lt hy)]

/-- **The normalization of a section is smooth near a point where it does not vanish.** For a
smooth section `σ` of a smooth Riemannian bundle with `σ x ≠ 0`, some smooth section `u` equals
`‖σ‖⁻¹ • σ` on an open neighbourhood of `x`, on which `σ` has no zero. -/
theorem exists_contMDiff_eqOn_inv_norm_smul {σ : Π b, E b} (hσ : CMDiff ∞ (T% σ)) {x : B}
    (hx : σ x ≠ 0) : ∃ u : Π b, E b, CMDiff ∞ (T% u) ∧ ∃ N : Set B, IsOpen N ∧
      x ∈ N ∧ ∀ y ∈ N, σ y ≠ 0 ∧ u y = ‖σ y‖⁻¹ • σ y := by
  obtain ⟨u, hu, N, hN, hxN, hNu⟩ :=
    exists_contMDiff_eqOn_inv_norm_smul_of_isCompact hσ isCompact_singleton fun y hy ↦ by
      rwa [Set.mem_singleton_iff.1 hy]
  exact ⟨u, hu, N, hN, hxN rfl, hNu⟩

/-- The normalization `‖σ‖⁻¹ • σ` of a smooth section of a smooth Riemannian bundle is smooth at
every point where `σ` does not vanish. -/
theorem contMDiffAt_inv_norm_smul {σ : Π b, E b} (hσ : CMDiff ∞ (T% σ)) {x : B} (hx : σ x ≠ 0) :
    ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) ∞ (T% fun y ↦ ‖σ y‖⁻¹ • σ y) x := by
  obtain ⟨u, hu, N, hN, hxN, hNu⟩ := exists_contMDiff_eqOn_inv_norm_smul hσ hx
  exact (hu x).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hN.mem_nhds hxN) fun y hy ↦ by simp only [(hNu y hy).2])

variable [IsManifold IB ∞ B] [FiniteDimensional ℝ EB] [T2Space B] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle ∞ F E IB]

variable (IB F E) in
/-- **Local unit sections.** Near every point, a smooth Riemannian bundle of positive rank has a
smooth section of unit length. -/
theorem exists_contMDiff_section_norm_eq_one (hF : 0 < finrank ℝ F) (x : B) :
    ∃ u : Π b, E b, CMDiff ∞ (T% u) ∧ ∃ U : Set B, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ‖u y‖ = 1 := by
  -- Take one of the local orthonormal sections.
  obtain ⟨N, hxN, hN, e, he⟩ :=
    exists_nhds_orthonormal_sections (I := IB) (n := ∞) (F := F) (V := E) x
  exact ⟨e ⟨0, hF⟩, (e ⟨0, hF⟩).contMDiff, N, hN, mem_of_mem_nhds hxN,
    fun y hy ↦ (he y hy).1.1 _⟩

omit [FiniteDimensional ℝ F] in
variable (IB F) in
/-- **Local unit sections through a unit vector.** Every unit vector `v` of a fibre `E x` of a
smooth Riemannian bundle is the value at `x` of a smooth section which has unit length on an open
neighbourhood of `x`. -/
theorem exists_contMDiff_section_eq_and_norm_eq_one {x : B} {v : E x} (hv : ‖v‖ = 1) :
    ∃ u : Π b, E b, CMDiff ∞ (T% u) ∧ u x = v ∧
      ∃ U : Set B, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ‖u y‖ = 1 := by
  obtain ⟨s, hs, hsx⟩ := FiberBundle.exists_contMDiff_section_eq IB F ∞ v
  have hs0 : s x ≠ 0 := by
    rw [hsx, ← norm_ne_zero_iff, hv]
    exact one_ne_zero
  -- Normalize `s` near `x`, where it does not vanish.
  obtain ⟨u, hu, N, hN, hxN, hNu⟩ := exists_contMDiff_eqOn_inv_norm_smul hs hs0
  refine ⟨u, hu, by rw [(hNu x hxN).2, hsx, hv, inv_one, one_smul], N, hN, hxN, fun y hy ↦ ?_⟩
  rw [(hNu y hy).2]
  exact norm_smul_inv_norm (𝕜 := ℝ) (hNu y hy).1

end TauCeti.VectorBundle
