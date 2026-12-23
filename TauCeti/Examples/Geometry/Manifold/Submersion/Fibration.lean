/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Fibration
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.RegularValue.Section
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# Examples: the hypotheses of Ehresmann's fibration theorem

These examples test Ehresmann's fibration theorem
`Manifold.IsSubmersion.exists_contMDiffFiberBundle_of_isProperMap` on explicit maps.

* **Properness cannot be dropped.** The first coordinate `ℝ² ∖ {0} → ℝ` is a surjective
  submersion (`TauCeti.FibrationExamples.isSubmersion_puncturedFst`,
  `TauCeti.FibrationExamples.surjective_puncturedFst`). Its fibre over `0` is a line without a
  point, which is disconnected, and its other fibres are lines. So it has no trivialization around
  `0`, with any model fibre (`TauCeti.FibrationExamples.zero_notMem_baseSet_puncturedFst`), and by
  the theorem it is not proper (`TauCeti.FibrationExamples.not_isProperMap_puncturedFst`).
* **A connected base is needed for one model fibre.** The map `ℝ ⊔ (ℝ ⊔ ℝ) → ℝ ⊔ ℝ` which is the
  identity over the first line and folds two lines onto the second is a proper surjective submersion
  (`TauCeti.FibrationExamples.isSubmersion_foldRight`,
  `TauCeti.FibrationExamples.isProperMap_foldRight`). It has one point over each point of the first
  line and two over each point of the second, so two of its fibres are not in bijection
  (`TauCeti.FibrationExamples.isEmpty_equiv_mapFiber_foldRight`).
* **One-point base.** The constant map from a compact manifold `P` to a point is a proper
  submersion, and the inclusion of its only fibre is a diffeomorphism onto `P`
  (`TauCeti.FibrationExamples.exists_diffeomorph_regularFiber_const`).
-/

public section

open Function Manifold Module Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti.FibrationExamples

section Punctured

/-- The punctured plane `ℝ² ∖ {0}`, as an open submanifold of `ℝ²`. -/
abbrev PuncturedPlane : Opens (ℝ × ℝ) := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The first coordinate on the punctured plane. -/
def puncturedFst (p : PuncturedPlane) : ℝ := p.val.1

@[simp]
theorem puncturedFst_apply (p : PuncturedPlane) : puncturedFst p = p.val.1 := (rfl)

/-- The first coordinate on the punctured plane is a submersion. -/
theorem isSubmersion_puncturedFst : IsSubmersion 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ puncturedFst :=
  (ContinuousLinearMap.isSubmersion_of_surjective (L := ContinuousLinearMap.fst ℝ ℝ ℝ)
    Prod.fst_surjective (by simp)).comp
    ((isLocalDiffeomorph_subtype_val (U := PuncturedPlane)).isSubmersion (by simp)) (by simp)

/-- The first coordinate on the punctured plane is surjective. -/
theorem surjective_puncturedFst : Surjective puncturedFst := fun x ↦
  ⟨⟨(x, 1), fun h ↦ one_ne_zero (congrArg Prod.snd h)⟩, rfl⟩

/-- The fibre of the first coordinate on the punctured plane over `0` is not connected: it is a
line without a point. -/
theorem not_isPreconnected_puncturedFst_zero :
    ¬ IsPreconnected (puncturedFst ⁻¹' {0}) := by
  intro h
  have hc := (h.image (fun p ↦ p.val.2)
    (continuous_snd.comp continuous_subtypeVal).continuousOn).ordConnected
  -- The second coordinate takes the values `-1` and `1` on the fibre, but not `0`.
  obtain ⟨p, hp, hp0⟩ := hc.out (x := -1) (y := 1)
    ⟨⟨(0, -1), fun h ↦ by simpa using congrArg Prod.snd h⟩, rfl, rfl⟩
    ⟨⟨(0, 1), fun h ↦ by simpa using congrArg Prod.snd h⟩, rfl, rfl⟩
    (show (0 : ℝ) ∈ Icc (-1) 1 by constructor <;> norm_num)
  exact p.property (Prod.ext hp hp0)

/-- The fibre of the first coordinate on the punctured plane over `x ≠ 0` is a line, hence
connected. -/
theorem isPreconnected_puncturedFst {x : ℝ} (hx : x ≠ 0) :
    IsPreconnected (puncturedFst ⁻¹' {x}) := by
  let γ : ℝ → PuncturedPlane := fun t ↦ ⟨(x, t), fun h ↦ hx (congrArg Prod.fst h)⟩
  have hγ : Continuous γ := by fun_prop
  convert isPreconnected_range hγ
  ext p
  exact ⟨fun hp ↦ ⟨p.val.2, Subtype.ext (Prod.ext (mem_singleton_iff.1 hp).symm rfl)⟩,
    fun ⟨_, ht⟩ ↦ ht ▸ rfl⟩

/-- **Properness cannot be dropped from Ehresmann's fibration theorem.** No trivialization of the
first coordinate on the punctured plane, with any model fibre, is defined around `0`. -/
theorem zero_notMem_baseSet_puncturedFst {F : Type*} [TopologicalSpace F]
    (t : Bundle.Trivialization F puncturedFst) : (0 : ℝ) ∉ t.baseSet := by
  intro h0
  -- The base set contains some `x ≠ 0`, and the fibres over `0` and `x` are homeomorphic.
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ t.baseSet, x ≠ (0 : ℝ) := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 t.open_baseSet 0 h0
    exact ⟨ε / 2, hball (by simp [abs_of_pos hε, hε]), (half_pos hε).ne'⟩
  have := isPreconnected_iff_preconnectedSpace.1 (isPreconnected_puncturedFst hx0)
  let e := (t.preimageSingletonHomeomorph hx).trans (t.preimageSingletonHomeomorph h0).symm
  exact not_isPreconnected_puncturedFst_zero
    (isPreconnected_iff_preconnectedSpace.2
      ⟨e.surjective.range_eq ▸ isPreconnected_range e.continuous⟩)

/-- The first coordinate on the punctured plane is not proper: a proper surjective submersion is
locally trivial. -/
theorem not_isProperMap_puncturedFst : ¬ IsProperMap puncturedFst := by
  intro h
  have : LocallyCompactSpace PuncturedPlane := PuncturedPlane.isOpen.locallyCompactSpace
  obtain ⟨t, ht, -⟩ := isSubmersion_puncturedFst.exists_trivialization_regularFiber h
    (surjective_puncturedFst 0)
  exact zero_notMem_baseSet_puncturedFst t ht

end Punctured

section Disconnected

/-- The map `ℝ ⊔ (ℝ ⊔ ℝ) → ℝ ⊔ ℝ` which is the identity over the first line and folds two lines
onto the second. -/
def foldRight : ℝ ⊕ (ℝ ⊕ ℝ) → ℝ ⊕ ℝ := Sum.map id (Sum.elim id id)

@[simp]
theorem foldRight_inl (x : ℝ) : foldRight (.inl x) = .inl x := (rfl)

@[simp]
theorem foldRight_inr_inl (x : ℝ) : foldRight (.inr (.inl x)) = .inr x := (rfl)

@[simp]
theorem foldRight_inr_inr (x : ℝ) : foldRight (.inr (.inr x)) = .inr x := (rfl)

/-- The map `foldRight` is smooth. -/
theorem contMDiff_foldRight : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ foldRight :=
  contMDiff_id.sumMap (contMDiff_id.sumElim contMDiff_id)

/-- The map `foldRight` is a submersion: through every point of its source passes one of its two
smooth sections. -/
theorem isSubmersion_foldRight : IsSubmersion 𝓘(ℝ) 𝓘(ℝ) ∞ foldRight := by
  have h (s : ℝ → ℝ ⊕ ℝ) (hs : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ s) (hsec : ∀ x, Sum.elim id id (s x) = x)
      (b : ℝ ⊕ ℝ) : Surjective (mfderiv 𝓘(ℝ) 𝓘(ℝ) foldRight (Sum.map id s b)) :=
    isRegularPoint_iff.1 (isRegularPoint_of_contMDiffOn_section (n := ∞) (by simp) isOpen_univ
      (contMDiff_id.sumMap hs).contMDiffOn
      (by rintro (x | x) - <;> simp [foldRight, hsec]) (mem_univ b) (contMDiff_foldRight _))
  refine (contMDiff_foldRight.isSubmersionOfComplement_of_surjective_mfderiv (by simp)
    ?_).isSubmersion
  rintro (x | x | x)
  · exact h .inl ContMDiff.inl (fun _ ↦ rfl) (.inl x)
  · exact h .inl ContMDiff.inl (fun _ ↦ rfl) (.inr x)
  · exact h .inr ContMDiff.inr (fun _ ↦ rfl) (.inr x)

/-- The map `foldRight` is surjective. -/
theorem surjective_foldRight : Surjective foldRight := by
  rintro (x | x)
  · exact ⟨.inl x, rfl⟩
  · exact ⟨.inr (.inl x), rfl⟩

/-- The map `foldRight` is proper: it is closed and has finite fibres. -/
theorem isProperMap_foldRight : IsProperMap foldRight := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨contMDiff_foldRight.continuous, IsClosedMap.id.sumMap (IsClosedMap.id.sumElim .id), ?_⟩
  rintro (x | x)
  · refine ((finite_singleton (Sum.inl x)).subset ?_).isCompact
    rintro (y | y | y) <;> simp
  · refine (((finite_singleton (Sum.inr (Sum.inr x))).insert (Sum.inr (Sum.inl x))).subset
      ?_).isCompact
    rintro (y | y | y) <;> simp

/-- **A connected base is needed in Ehresmann's fibration theorem for one model fibre.** The
proper surjective submersion `foldRight` has one point over a point of the first line and two over
a point of the second, so these fibres are not even in bijection. -/
theorem isEmpty_equiv_mapFiber_foldRight (x y : ℝ) :
    IsEmpty (MapFiber foldRight (.inl x) ≃ MapFiber foldRight (.inr y)) := by
  refine ⟨fun e ↦ ?_⟩
  have : Subsingleton (MapFiber foldRight (.inl x)) := ⟨by
    rintro ⟨a | a | a, ha⟩ ⟨b | b | b, hb⟩ <;>
      simp only [foldRight_inl, foldRight_inr_inl, foldRight_inr_inr, Sum.inl.injEq,
        reduceCtorEq] at ha hb
    exact Subtype.ext (congrArg Sum.inl (ha.trans hb.symm))⟩
  have h := e.symm.injective (Subsingleton.elim
    (e.symm ⟨.inr (.inl y), foldRight_inr_inl y⟩) (e.symm ⟨.inr (.inr y), foldRight_inr_inr y⟩))
  simp at h

end Disconnected

section Point

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]

variable (I P) in
/-- The constant map from a manifold to a point is a submersion. -/
theorem isSubmersion_const_punit :
    IsSubmersion I 𝓘(ℝ, PUnit.{1}) ∞ (fun _ : P ↦ PUnit.unit.{1}) :=
  (contMDiff_const.isSubmersionOfComplement_of_surjective_mfderiv (by simp) fun _ v ↦
    ⟨0, Subsingleton.elim (α := PUnit.{1}) _ v⟩).isSubmersion

variable (I P) in
/-- **One-point base.** The inclusion of the fibre of the constant map from `P` to a point, with
its regular-fibre manifold structure, is a diffeomorphism onto `P`. For compact `P` the constant map
is proper, and this fibre is the model fibre of Ehresmann's fibration theorem. -/
theorem exists_diffeomorph_regularFiber_const :
    letI := regularFiberChartedSpace (by simp) (isSubmersion_const_punit I P).contMDiff
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, PUnit.{1})) (x := PUnit.unit))
      ((isSubmersion_const_punit I P).isRegularValue (by simp) PUnit.unit)
    ∃ e : MapFiber (fun _ : P ↦ PUnit.unit.{1}) PUnit.unit
      ≃ₘ⟮𝓘(ℝ, Fin (finrank ℝ E - finrank ℝ PUnit.{1}) → ℝ), I⟯ P, ∀ p, e p = p.val := by
  let := regularFiberChartedSpace (by simp) (isSubmersion_const_punit I P).contMDiff
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, PUnit.{1})) (x := PUnit.unit))
    ((isSubmersion_const_punit I P).isRegularValue (by simp) PUnit.unit)
  exact (isSmoothEmbedding_coe_regularFiber (by simp) (isSubmersion_const_punit I P).contMDiff _
    _).exists_diffeomorph_of_range_eq .id
      (by simp [Subtype.range_coe_subtype])

end Point

end TauCeti.FibrationExamples
