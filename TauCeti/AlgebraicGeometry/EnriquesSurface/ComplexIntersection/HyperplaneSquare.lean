/-
Copyright (c) 2026 JC Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: JC Guu
-/
module

public import TauCeti.Topology.Algebra.Projectivization.ZeroLocus
public import TauCeti.Geometry.Manifold.Projectivization.ZeroLocus
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Topology.Grassmannian.Infinite.Projectivization
public import TauCeti.Topology.Grassmannian.Tautological
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.HyperplaneClass
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Linearization
public import TauCeti.LinearAlgebra.Projectivization.EnriquesCover

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization.Pi
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization.RestrictScalars
public import TauCeti.Geometry.Manifold.VectorBundle.RestrictScalars
import TauCeti.Topology.Algebra.Module.ComplexSmulI

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# The hyperplane square of the three-quadric cover

The underlying space is the actual native projective zero locus, with its analytic
submanifold atlas. The two coordinate sections are the restrictions of the sections of
the hyperplane line defined by coordinates four and five.

## References

* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Princeton, 1974,
  Theorem 9.1, Properties 9.2 and 9.6, and Lemmas 14.1 and 14.2.
* I. Dolgachev, *A Brief Introduction to Enriques Surfaces*, arXiv:1412.7744v2,
  Section 4, page 12.
-/

public noncomputable section

open Bundle Module MvPolynomial Set Complex
open scoped Manifold ContDiff LinearAlgebra.Projectivization TauCeti.ComplexManifold

namespace TauCeti.EnriquesHyperplaneSquare

/-- The actual compact projective cover cut out by the three specified quadrics. -/
abbrev Cover := ↥enriquesZeroSet

/-- The exact two-dimensional model used by the landed zero-locus atlas. -/
abbrev Model := Fin (5 - Fintype.card (Fin 3)) → ℂ

/-- The cover uses the native analytic zero-locus atlas. -/
@[instance_reducible]
instance : ChartedSpace Model Cover :=
  complexProjectiveZeroLocusChartedSpace (n := 5)
    isHomogeneous_enriquesQuadric isOpen_univ
    (s := enriquesZeroSet) (by simp [enriquesZeroSet_eq])
    (fun _ h ↦ mulVec_surjective_jacobiMatrixAt_rep_of_mem_enriquesZeroSet h)

/-- The native zero-locus atlas makes the cover a complex analytic surface. -/
instance : IsManifold 𝓘(ℂ, Model) ω Cover :=
  isManifold_complexProjectiveZeroLocus (n := 5)
    isHomogeneous_enriquesQuadric isOpen_univ
    (s := enriquesZeroSet) (by simp [enriquesZeroSet_eq])
    (fun _ h ↦ mulVec_surjective_jacobiMatrixAt_rep_of_mem_enriquesZeroSet h) ω

/-- The landed model has complex dimension two. -/
theorem finrank_model : finrank ℂ Model = 2 := by simp [Model]

/-- Closedness of the projective equations gives compactness of the actual cover. -/
instance : CompactSpace Cover := by
  apply isCompact_iff_compactSpace.1
  rw [enriquesZeroSet_eq]
  exact (isClosed_complexProjectiveZeroLocus enriquesQuadric).isCompact

/-- The actual inclusion into native projective five-space. -/
@[expose]
def inclusion : C(Cover, ℙ ℂ (Fin 6 → ℂ)) := ⟨Subtype.val, continuous_subtypeVal⟩

/-- The restriction of the native hyperplane line bundle. -/
abbrev Line := (⇑inclusion) *ᵖ (Projectivization.twistCore (𝕜 := ℂ) (n := 5) 1).Fiber

/-- The first Chern class of the restricted hyperplane line, with integral coefficients. -/
@[expose]
def hyperplaneClass : (TopCat.of Cover).singularCohomology
    (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
  firstChernClass ℂ Line

/-- The actual restricted line identifies its Chern class with the ambient hyperplane class. -/
theorem hyperplaneClass_eq_pullback :
    hyperplaneClass = TopCat.singularCohomologyMap (TopCat.ofHom inclusion) 2
      (Projectivization.hyperplaneClass 5) := by
  rw [hyperplaneClass, Projectivization.hyperplaneClass_def]
  exact firstChernClass_pullback (F := ℂ)
    (E := (Projectivization.twistCore (𝕜 := ℂ) (n := 5) 1).Fiber) inclusion

/-- The two marked coordinate-linear sections, with zero-based indices four and five. -/
def coordinateSection (i : Fin 2) (x : Cover) : Line x :=
  Projectivization.homogeneousSection (𝕜 := ℂ) (n := 5) 1
    (X (if i = 0 then 4 else 5)) x.val

/-- The common zero set of the two actual restricted coordinate sections. -/
def commonZeros : Set Cover := {x | ∀ i, coordinateSection i x = 0}


/-- The normalized squares forced by the three specified equations. -/
theorem normalized_squares {v : Fin 6 → ℂ}
    (h₀ : ∑ i : Fin 6, v i ^ 2 = 0)
    (h₁ : ∑ i : Fin 6, (i.val + 1 : ℂ) * v i ^ 2 = 0)
    (h₂ : ∑ i : Fin 6, (i.val + 1 : ℂ) ^ 2 * v i ^ 2 = 0)
    (h₃ : v 3 = 1) (h₄ : v 4 = 0) (h₅ : v 5 = 0) :
    v 0 ^ 2 = -1 ∧ v 1 ^ 2 = 3 ∧ v 2 ^ 2 = -3 := by
  norm_num [Fin.sum_univ_succ, h₃, h₄, h₅] at h₀ h₁ h₂
  constructor
  · linear_combination 3 * h₀ - (5 / 2 : ℂ) * h₁ + (1 / 2 : ℂ) * h₂
  constructor
  · linear_combination -3 * h₀ + 4 * h₁ - h₂
  · linear_combination h₀ - (3 / 2 : ℂ) * h₁ + (1 / 2 : ℂ) * h₂

/-- The three independent square-root signs after fixing the fourth coordinate to one. -/
@[expose]
def normalizedVector (s : Fin 3 → Bool) : Fin 6 → ℂ :=
  ![if s 0 then -I else I,
    if s 1 then -(Real.sqrt 3 : ℂ) else Real.sqrt 3,
    if s 2 then -(I * (Real.sqrt 3 : ℂ)) else I * (Real.sqrt 3 : ℂ), 1, 0, 0]

/-- Normalization removes the homogeneous scalar ambiguity. -/
@[simp]
theorem normalizedVector_three (s : Fin 3 → Bool) : normalizedVector s 3 = 1 := rfl

/-- All three sign choices give the specified squares. -/
theorem normalizedVector_squares (s : Fin 3 → Bool) :
    (normalizedVector s 0) ^ 2 = -1 ∧
      (normalizedVector s 1) ^ 2 = 3 ∧ (normalizedVector s 2) ^ 2 = -3 := by
  have hr : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  simp only [normalizedVector, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  split_ifs <;> simp [mul_pow, I_sq, hr]

/-- The normalized vectors solve all three moment equations. -/
theorem normalizedVector_equations (s : Fin 3 → Bool) :
    ∀ j : Fin 3, ∑ i : Fin 6, (i.val + 1 : ℂ) ^ j.val * normalizedVector s i ^ 2 = 0 := by
  obtain ⟨h₀, h₁, h₂⟩ := normalizedVector_squares s
  have h₃ : normalizedVector s 3 = 1 := rfl
  have h₄ : normalizedVector s 4 = 0 := rfl
  have h₅ : normalizedVector s 5 = 0 := rfl
  intro j
  fin_cases j <;> norm_num [Fin.sum_univ_succ, h₀, h₁, h₂, h₃, h₄, h₅]

/-- Different independent sign choices give different normalized representatives. -/
theorem normalizedVector_injective : Function.Injective normalizedVector := by
  have hb {a : ℂ} (ha : a ≠ 0) : Function.Injective (fun b : Bool ↦ if b then -a else a) := by
    intro b c h
    cases b <;> cases c
    · rfl
    · exfalso
      apply ha
      change a = -a at h
      linear_combination (1 / 2 : ℂ) * h
    · exfalso
      apply ha
      change -a = a at h
      linear_combination -(1 / 2 : ℂ) * h
    · rfl
  have hr : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3))
  intro s t h
  funext i
  fin_cases i
  · exact hb I_ne_zero (congrFun h 0)
  · exact hb hr (congrFun h 1)
  · exact hb (mul_ne_zero I_ne_zero hr) (congrFun h 2)

/-- Every normalized solution is one of the three independent sign choices. -/
theorem exists_normalizedVector {v : Fin 6 → ℂ}
    (h₀ : ∑ i : Fin 6, v i ^ 2 = 0)
    (h₁ : ∑ i : Fin 6, (i.val + 1 : ℂ) * v i ^ 2 = 0)
    (h₂ : ∑ i : Fin 6, (i.val + 1 : ℂ) ^ 2 * v i ^ 2 = 0)
    (h₃ : v 3 = 1) (h₄ : v 4 = 0) (h₅ : v 5 = 0) :
    ∃ s : Fin 3 → Bool, v = normalizedVector s := by
  obtain ⟨ha, hb, hc⟩ := normalized_squares h₀ h₁ h₂ h₃ h₄ h₅
  have hr : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsign {a b : ℂ} (h : a ^ 2 = b ^ 2) : ∃ s : Bool, a = if s then -b else b := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨a, ha⟩ := hsign (ha.trans I_sq.symm)
  obtain ⟨b, hb⟩ := hsign (hb.trans hr.symm)
  obtain ⟨c, hc⟩ := hsign (show v 2 ^ 2 = (I * (Real.sqrt 3 : ℂ)) ^ 2 by
    rw [mul_pow, I_sq, hr, hc]; norm_num)
  refine ⟨![a, b, c], ?_⟩
  funext i
  fin_cases i <;> simpa [normalizedVector] using (by assumption : _)

/-- The actual projective lines represented by the eight normalized sign choices. -/
def normalizedPoint (s : Fin 3 → Bool) : ℙ ℂ (Fin 6 → ℂ) :=
  Projectivization.mk ℂ (normalizedVector s) (by
    intro h
    have h₃ := congrFun h 3
    norm_num [normalizedVector] at h₃)

/-- Rescaling identifies none of the normalized projective lines. -/
theorem normalizedPoint_injective : Function.Injective normalizedPoint := by
  intro s t h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp h
  have ha₁ : (a : ℂ) = 1 := by
    simpa [Units.smul_def] using congrFun ha 3
  apply normalizedVector_injective
  refine ha.symm.trans ?_
  ext i
  simp [Units.smul_def, ha₁]

/-- There are eight distinct actual projective lines among the normalized representatives. -/
theorem normalizedPoint_range_ncard : (Set.range normalizedPoint).ncard = 8 := by
  rw [Set.ncard_range_of_injective normalizedPoint_injective]
  norm_num

/-- Each of the eight actual projective lines lies on the specified three quadrics. -/
theorem normalizedPoint_mem (s : Fin 3 → Bool) : normalizedPoint s ∈ enriquesZeroSet := by
  apply (mk_mem_enriquesZeroSet_iff _ _).2
  intro j
  simpa only [eval_enriquesQuadric] using normalizedVector_equations s j

/-- Every common coordinate zero on the actual cover is in the fourth affine chart. -/
theorem mem_chart_three_of_rep_four_five_eq_zero {L : ℙ ℂ (Fin 6 → ℂ)}
    (hL : L ∈ enriquesZeroSet) (h₄ : L.rep 4 = 0) (h₅ : L.rep 5 = 0) :
    L ∈ Projectivization.affineOpen 3 := by
  apply (Projectivization.mem_affineOpen_iff 3 L).2
  intro h₃
  apply L.rep_ne_zero
  apply eq_zero_of_forall_eval_enriquesQuadric_eq_zero_of_card_le_three
    ((mem_enriquesZeroSet_iff_eval_rep L).1 hL) (s := {0, 1, 2}) (by decide)
  intro i hi
  fin_cases i <;> simp_all

/-- The three-coordinate Vandermonde solution exhausts the actual common coordinate zeros. -/
theorem exists_normalizedPoint {L : ℙ ℂ (Fin 6 → ℂ)}
    (hL : L ∈ enriquesZeroSet) (h₄ : L.rep 4 = 0) (h₅ : L.rep 5 = 0) :
    ∃ s : Fin 3 → Bool, L = normalizedPoint s := by
  have h₃ := (Projectivization.mem_affineOpen_iff 3 L).1
    (mem_chart_three_of_rep_four_five_eq_zero hL h₄ h₅)
  let v : Fin 6 → ℂ := (L.rep 3)⁻¹ • L.rep
  have hv₃ : v 3 = 1 := by simp [v, h₃]
  have hv₄ : v 4 = 0 := by simp [v, h₄]
  have hv₅ : v 5 = 0 := by simp [v, h₅]
  have hv : ∀ j, MvPolynomial.eval v (enriquesQuadric j) = 0 := by
    intro j
    change MvPolynomial.eval ((L.rep 3)⁻¹ • L.rep) (enriquesQuadric j) = 0
    rw [eval_smul_enriquesQuadric, (mem_enriquesZeroSet_iff_eval_rep L).1 hL j, mul_zero]
  obtain ⟨s, hs⟩ := exists_normalizedVector
    (by simpa [eval_enriquesQuadric] using hv (0 : Fin 3))
    (by simpa [eval_enriquesQuadric] using hv (1 : Fin 3))
    (by simpa [eval_enriquesQuadric] using hv (2 : Fin 3)) hv₃ hv₄ hv₅
  refine ⟨s, ?_⟩
  have hvne : v ≠ 0 := by intro h; have := congrFun h 3; simp_all
  calc
    L = Projectivization.mk ℂ L.rep L.rep_ne_zero := (Projectivization.mk_rep L).symm
    _ = Projectivization.mk ℂ v hvne := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
      ⟨L.rep 3, by ext i; simp [v, h₃]⟩
    _ = normalizedPoint s := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
      ⟨1, by simpa using hs.symm⟩

/-- The last two homogeneous coordinates vanish on every normalized projective line. -/
theorem normalizedPoint_rep_tail (s : Fin 3 → Bool) :
    (normalizedPoint s).rep 4 = 0 ∧ (normalizedPoint s).rep 5 = 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (normalizedVector s) (by
    intro h; have h₃ := congrFun h 3; norm_num [normalizedVector] at h₃)
  change a • normalizedVector s = (normalizedPoint s).rep at ha
  rw [← ha]
  simp [normalizedVector]

/-- The actual coordinate-zero lines on the projective cover. -/
def coordinateZeros : Set (ℙ ℂ (Fin 6 → ℂ)) :=
  {L | L ∈ enriquesZeroSet ∧ L.rep 4 = 0 ∧ L.rep 5 = 0}

/-- The actual coordinate-zero set consists precisely of the eight normalized projective lines. -/
theorem coordinateZeros_eq_range : coordinateZeros = Set.range normalizedPoint := by
  ext L
  constructor
  · rintro ⟨hL, h₄, h₅⟩
    obtain ⟨s, hs⟩ := exists_normalizedPoint hL h₄ h₅
    exact ⟨s, hs.symm⟩
  · rintro ⟨s, rfl⟩
    exact ⟨normalizedPoint_mem s, normalizedPoint_rep_tail s⟩

/-- Three independent signs parametrize the actual projective common coordinate zeros. -/
def coordinateZerosEquiv : (Fin 3 → Bool) ≃ ↥coordinateZeros :=
  Equiv.ofBijective (fun s ↦ ⟨normalizedPoint s, by
    rw [coordinateZeros_eq_range]; exact Set.mem_range_self s⟩)
    ⟨fun _ _ h ↦ normalizedPoint_injective (congrArg Subtype.val h), fun x ↦ by
      have hx : x.val ∈ Set.range normalizedPoint := by
        rw [← coordinateZeros_eq_range]
        exact x.property
      obtain ⟨s, hs⟩ := hx
      exact ⟨s, Subtype.ext hs⟩⟩

/-- The actual projective coordinate-zero set is finite. -/
theorem coordinateZeros_finite : coordinateZeros.Finite := by
  rw [coordinateZeros_eq_range]
  exact Set.finite_range _

/-- The actual projective coordinate-zero set has cardinality eight. -/
theorem coordinateZeros_ncard : coordinateZeros.ncard = 8 := by
  rw [coordinateZeros_eq_range]
  exact normalizedPoint_range_ncard

/-- The actual equation Jacobian in the first three coordinate directions at a marked zero. -/
@[expose]
def coordinatePivot (s : Fin 3 → Bool) : Matrix (Fin 3) (Fin 3) ℂ :=
  (jacobiMatrixAt enriquesQuadric (normalizedVector s)).submatrix id (Fin.castAdd 3)

/-- The three coordinate directions form an invertible Jacobian pivot at every marked zero. -/
theorem coordinatePivot_det_ne_zero (s : Fin 3 → Bool) : (coordinatePivot s).det ≠ 0 := by
  obtain ⟨h₀, h₁, h₂⟩ := normalizedVector_squares s
  have ha : normalizedVector s 0 ≠ 0 := by intro h; rw [h] at h₀; norm_num at h₀
  have hb : normalizedVector s 1 ≠ 0 := by intro h; rw [h] at h₁; norm_num at h₁
  have hc : normalizedVector s 2 ≠ 0 := by intro h; rw [h] at h₂; norm_num at h₂
  have hd : (coordinatePivot s).det =
      16 * normalizedVector s 0 * normalizedVector s 1 * normalizedVector s 2 := by
    norm_num [coordinatePivot, Matrix.det_fin_three, Matrix.submatrix_apply, jacobiMatrixAt_apply,
      eval_pderiv_enriquesQuadric]
    ring
  rw [hd]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) hb) hc

/-- A restricted coordinate section vanishes exactly when that homogeneous coordinate does. -/
theorem coordinateSection_eq_zero_iff (i : Fin 2) (x : Cover) :
    coordinateSection i x = 0 ↔ x.val.rep (if i = 0 then 4 else 5) = 0 := by
  rw [coordinateSection, Projectivization.homogeneousSection_def]
  simp only [MvPolynomial.eval_X, pow_one]
  constructor
  · intro h
    exact (div_eq_zero_iff.mp h).resolve_right
      (Projectivization.rep_indexAt_twistCore_ne_zero (1 : ℤ) x.val)
  · intro h
    exact div_eq_zero_iff.mpr (Or.inl h)

/-- The simultaneous zeros of the actual line-bundle sections are the two coordinate zeros. -/
theorem mem_commonZeros_iff (x : Cover) :
    x ∈ commonZeros ↔ x.val.rep 4 = 0 ∧ x.val.rep 5 = 0 := by
  constructor
  · intro h
    exact ⟨by simpa using (coordinateSection_eq_zero_iff 0 x).1 (h 0),
      by simpa using (coordinateSection_eq_zero_iff 1 x).1 (h 1)⟩
  · rintro ⟨h₄, h₅⟩ i
    apply (coordinateSection_eq_zero_iff i x).2
    fin_cases i <;> simpa

/-- The actual section zero set and actual projective coordinate-zero set are the same points. -/
def commonZerosEquivCoordinateZeros : ↥commonZeros ≃ ↥coordinateZeros where
  toFun x := ⟨x.val.val, x.val.property, (mem_commonZeros_iff x.val).1 x.property⟩
  invFun x := ⟨⟨x.val, x.property.1⟩, (mem_commonZeros_iff _).2 x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Three independent signs parametrize the actual two-section zero set on the compact cover. -/
def commonZerosEquiv : (Fin 3 → Bool) ≃ ↥commonZeros :=
  coordinateZerosEquiv.trans commonZerosEquivCoordinateZeros.symm

/-- The actual common zero set of the two line-bundle sections is finite. -/
theorem commonZeros_finite : commonZeros.Finite := by
  let : Finite ↥commonZeros := Finite.of_equiv (Fin 3 → Bool) commonZerosEquiv
  exact Set.toFinite _

/-- The actual common zero set of the two line-bundle sections has cardinality eight. -/
theorem commonZeros_ncard : commonZeros.ncard = 8 := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr commonZerosEquiv]
  norm_num

/-- The actual inclusion of the cover is complex differentiable. -/
theorem contMDiff_inclusion : ContMDiff 𝓘(ℂ, Model) 𝓘(ℂ, Fin 5 → ℂ) 1 inclusion := by
  have hi : Manifold.IsSmoothEmbedding 𝓘(ℂ, Model) 𝓘(ℂ, Fin 5 → ℂ) 1 inclusion :=
    isSmoothEmbedding_subtypeVal_complexProjectiveZeroLocus (n := 5)
    isHomogeneous_enriquesQuadric isOpen_univ
    (s := enriquesZeroSet) (by simp [enriquesZeroSet_eq])
    (fun _ h ↦ mulVec_surjective_jacobiMatrixAt_rep_of_mem_enriquesZeroSet h) 1
  exact hi.contMDiff


/-- The actual restricted coordinate sections are complex continuously differentiable. -/
theorem contMDiff_coordinateSection (i : Fin 2) :
    ContMDiff 𝓘(ℂ, Model) (𝓘(ℂ, Model).prod 𝓘(ℂ)) 1
      (fun x ↦ TotalSpace.mk' ℂ x (coordinateSection i x)) := by
  apply (Bundle.Pullback.contMDiff_mk_iff inclusion contMDiff_inclusion).2
  exact (Projectivization.contMDiff_homogeneousSection
    (isHomogeneous_X ℂ (if i = 0 then 4 else 5)) 1).comp contMDiff_inclusion

/-- In the native projective frame at index three, the two section coordinates
are exactly the normalized homogeneous coordinates four and five. -/
theorem coordinateSection_chart_three (i : Fin 2) (x : Cover) :
    (((Projectivization.twistCore (𝕜 := ℂ) (n := 5) 1).localTriv 3)
      ⟨x.val, coordinateSection i x⟩).2 =
        x.val.rep (if i = 0 then 4 else 5) / x.val.rep 3 := by
  change (((Projectivization.twistCore (𝕜 := ℂ) (n := 5) 1).localTriv 3)
    ⟨x.val, Projectivization.homogeneousSection (𝕜 := ℂ) (n := 5) 1 (X (if i = 0 then 4 else 5)) x.val⟩).2 = _
  rw [Projectivization.twistCore_localTriv_apply]
  change Projectivization.twistTransition (1 : ℤ)
    ((Projectivization.twistCore (𝕜 := ℂ) (n := 5) 1).indexAt x.val) 3 x.val *
    Projectivization.homogeneousSection 1 (X (if i = 0 then 4 else 5)) x.val = _
  simpa only [Nat.cast_one, eval_X, pow_one] using
    (Projectivization.twistTransition_mul_homogeneousSection (𝕜 := ℂ) (n := 5)
      1 (X (if i = 0 then 4 else 5)) 3 x.val)


/-- Restricting a homogeneous section to the actual cover precomposes its
intrinsic linearization with the differential of the actual inclusion. -/
theorem sectionLinearization_restricted_homogeneousSection
    {d : ℕ} {P : MvPolynomial (Fin 6) ℂ} (hP : P.IsHomogeneous d) (x : Cover) :
    sectionLinearization (F := ℂ)
      (E := (⇑inclusion) *ᵖ (Projectivization.twistCore (𝕜 := ℂ) (n := 5) (d : ℤ)).Fiber)
      𝓘(ℂ, Model) id (fun y ↦ Projectivization.homogeneousSection (𝕜 := ℂ) (n := 5) d P y.val) x =
    (sectionLinearization (F := ℂ)
      (E := (Projectivization.twistCore (𝕜 := ℂ) (n := 5) (d : ℤ)).Fiber)
      𝓘(ℂ, Fin 5 → ℂ) id (Projectivization.homogeneousSection (𝕜 := ℂ) (n := 5) d P) x.val).comp
        (mfderiv 𝓘(ℂ, Model) 𝓘(ℂ, Fin 5 → ℂ) inclusion x) := by
  let g : C^1⟮𝓘(ℂ, Model), Cover; 𝓘(ℂ, Fin 5 → ℂ), ℙ ℂ (Fin 6 → ℂ)⟯ :=
    ⟨inclusion, contMDiff_inclusion⟩
  let s : Cₛ^1⟮𝓘(ℂ, Fin 5 → ℂ); ℂ,
      (Projectivization.twistCore (𝕜 := ℂ) (n := 5) (d : ℤ)).Fiber⟯ :=
    ⟨Projectivization.homogeneousSection (𝕜 := ℂ) (n := 5) d P,
      Projectivization.contMDiff_homogeneousSection hP 1⟩
  have hpull := sectionLinearization_pullback s g x
  have hsfun : (⇑(s.pullback g)) =
      (fun y ↦ Projectivization.homogeneousSection (𝕜 := ℂ) (n := 5) d P y.val) := by
    funext y
    exact s.pullback_apply g y
  rw [hsfun] at hpull
  have hcoord := ((mdifferentiableAt_totalSpace_iff _ _).1
    (((Projectivization.contMDiff_homogeneousSection hP 1) x.val).mdifferentiableAt
      one_ne_zero)).2
  have hchain := sectionLinearization_comp (F := ℂ)
    (E := (Projectivization.twistCore (𝕜 := ℂ) (n := 5) (d : ℤ)).Fiber)
    (b := id) (s := Projectivization.homogeneousSection (𝕜 := ℂ) d P)
    (g := (⇑inclusion)) (contMDiff_inclusion.mdifferentiable one_ne_zero x) hcoord
  exact hpull.trans hchain


/-- The defining quadrics, read as sections of the actual restricted square
of the hyperplane line, are identically zero on the actual cover. -/
theorem restricted_quadric_section_eq_zero (j : Fin 3) :
    (fun y : Cover ↦ Projectivization.homogeneousSection (𝕜 := ℂ) (n := 5)
      2 (enriquesQuadric j) y.val) = fun _ ↦ 0 := by
  funext y
  rw [Projectivization.homogeneousSection_def]
  simp only [(mem_enriquesZeroSet_iff_eval_rep y.val).1 y.property j, zero_div]

/-- Every tangent to the actual cover is killed by the ambient linearizations
of the three defining quadric sections. -/
theorem ambient_quadric_linearization_inclusion_eq_zero (j : Fin 3) (x : Cover)
    (v : TangentSpace 𝓘(ℂ, Model) x) :
    sectionLinearization (F := ℂ)
      (E := (Projectivization.twistCore (𝕜 := ℂ) (n := 5) 2).Fiber)
      𝓘(ℂ, Fin 5 → ℂ) id
      (Projectivization.homogeneousSection (𝕜 := ℂ) (n := 5) 2 (enriquesQuadric j)) x.val
      (mfderiv 𝓘(ℂ, Model) 𝓘(ℂ, Fin 5 → ℂ) inclusion x v) = 0 := by
  have h := sectionLinearization_restricted_homogeneousSection
    (isHomogeneous_enriquesQuadric j) x
  have hz : sectionLinearization (F := ℂ)
      (E := (⇑inclusion) *ᵖ (Projectivization.twistCore (𝕜 := ℂ) (n := 5) (2 : ℤ)).Fiber)
      𝓘(ℂ, Model) id
      (fun y ↦ Projectivization.homogeneousSection (𝕜 := ℂ) (n := 5) 2 (enriquesQuadric j) y.val)
      x = 0 := by
    have hf : (fun y : Cover ↦ Projectivization.homogeneousSection (𝕜 := ℂ) (n := 5)
        2 (enriquesQuadric j) y.val) =
        (fun y ↦ (0 : ((⇑inclusion) *ᵖ
          (Projectivization.twistCore (𝕜 := ℂ) (n := 5) (2 : ℤ)).Fiber) y)) :=
      restricted_quadric_section_eq_zero j
    exact (congrArg (fun σ ↦ sectionLinearization (F := ℂ)
      (E := (⇑inclusion) *ᵖ (Projectivization.twistCore (𝕜 := ℂ) (n := 5) (2 : ℤ)).Fiber)
      𝓘(ℂ, Model) id σ x) hf).trans (sectionLinearization_zero continuousAt_id)
  have hv := congrArg (fun A ↦ A v) (h.symm.trans hz)
  change _ = 0 at hv
  exact hv


/-- At a marked zero, the kernel of the three cone equations with vanishing
fourth and fifth tangent coordinates consists exactly of the radial direction. -/
theorem eq_radial_of_jacobian_kernel (s : Fin 3 → Bool) (w : Fin 6 → ℂ)
    (hJ : (jacobiMatrixAt enriquesQuadric (normalizedVector s)).mulVec w = 0)
    (h₄ : w 4 = 0) (h₅ : w 5 = 0) : w = w 3 • normalizedVector s := by
  obtain ⟨hv₀, hv₁, hv₂⟩ := normalizedVector_squares s
  have hn₀ : normalizedVector s 0 ≠ 0 := by intro h; rw [h] at hv₀; norm_num at hv₀
  have hn₁ : normalizedVector s 1 ≠ 0 := by intro h; rw [h] at hv₁; norm_num at hv₁
  have hn₂ : normalizedVector s 2 ≠ 0 := by intro h; rw [h] at hv₂; norm_num at hv₂
  have e₀ := congrFun hJ 0
  have e₁ := congrFun hJ 1
  have e₂ := congrFun hJ 2
  have hv₃ : normalizedVector s 3 = 1 := rfl
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, jacobiMatrixAt_apply,
    eval_pderiv_enriquesQuadric, h₄, h₅, hv₃] at e₀ e₁ e₂
  have h₀ : w 0 = w 3 * normalizedVector s 0 := by
    apply mul_left_cancel₀ hn₀
    linear_combination (3 / 2 : ℂ) * e₀ - (5 / 4 : ℂ) * e₁ +
      (1 / 4 : ℂ) * e₂ - w 3 * hv₀
  have h₁ : w 1 = w 3 * normalizedVector s 1 := by
    apply mul_left_cancel₀ hn₁
    linear_combination -(3 / 2 : ℂ) * e₀ + 2 * e₁ -
      (1 / 2 : ℂ) * e₂ - w 3 * hv₁
  have h₂ : w 2 = w 3 * normalizedVector s 2 := by
    apply mul_left_cancel₀ hn₂
    linear_combination (1 / 2 : ℂ) * e₀ - (3 / 4 : ℂ) * e₁ +
      (1 / 4 : ℂ) * e₂ - w 3 * hv₂
  ext i
  fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, h₀, h₁, h₂, h₄, h₅, normalizedVector]


/-- The coordinate pair has no kernel on the tangent to the three quadrics
at any marked projective zero. The cone kernel is radial and hence projects to zero. -/
theorem ambient_tangent_eq_zero (s : Fin 3 → Bool)
    (ξ : TangentSpace 𝓘(ℂ, Fin 5 → ℂ) (normalizedPoint s))
    (hQ : ∀ j : Fin 3, sectionLinearization (F := ℂ)
      (E := (Projectivization.twistCore (𝕜 := ℂ) (n := 5) 2).Fiber)
      𝓘(ℂ, Fin 5 → ℂ) id
      (Projectivization.homogeneousSection (𝕜 := ℂ) (n := 5) 2 (enriquesQuadric j))
      (normalizedPoint s) ξ = 0)
    (hX : ∀ i : Fin 2, sectionLinearization (F := ℂ)
      (E := (Projectivization.twistCore (𝕜 := ℂ) (n := 5) 1).Fiber)
      𝓘(ℂ, Fin 5 → ℂ) id
      (Projectivization.homogeneousSection (𝕜 := ℂ) (n := 5) 1 (X (if i = 0 then 4 else 5)))
      (normalizedPoint s) ξ = 0) : ξ = 0 := by
  have hn : normalizedVector s ≠ 0 := by
    intro h
    have := congrFun h 3
    norm_num [normalizedVector] at this
  have hp : normalizedPoint s = Projectivization.mk ℂ (normalizedVector s) hn := rfl
  rw [hp] at hQ hX
  obtain ⟨w, hw⟩ := Projectivization.surjective_mfderivMk hn ξ
  have hJ : (jacobiMatrixAt enriquesQuadric (normalizedVector s)).mulVec w = 0 := by
    ext j
    have hq : eval (normalizedVector s) (enriquesQuadric j) = 0 := by
      rw [eval_enriquesQuadric]
      exact normalizedVector_equations s j
    have h := (Projectivization.sectionLinearization_homogeneousSection_mfderivMk_eq_zero_iff
      (isHomogeneous_enriquesQuadric j) hn hq w).1 (by rw [hw]; exact hQ j)
    rw [(enriquesQuadric j).hasFDerivAt_eval (normalizedVector s) |>.fderiv] at h
    simpa [Matrix.mulVec, dotProduct, jacobiMatrixAt_apply] using h
  have htail (i : Fin 2) : w (if i = 0 then 4 else 5) = 0 := by
    have hz : eval (normalizedVector s) (X (if i = 0 then 4 else 5)) = 0 := by
      fin_cases i <;> simp [normalizedVector]
    have h := (Projectivization.sectionLinearization_homogeneousSection_mfderivMk_eq_zero_iff
      (isHomogeneous_X ℂ (if i = 0 then 4 else 5)) hn hz w).1
        (by rw [hw]; exact hX i)
    simpa [eval_X, fderiv_apply] using h
  have hr := eq_radial_of_jacobian_kernel s w hJ
    (by simpa using htail 0) (by simpa using htail 1)
  rw [← hw, hr, map_smul, Projectivization.mfderivMk_self, smul_zero]
  rfl


/-- The actual cover inclusion is a smooth embedding for the native atlas. -/
theorem isSmoothEmbedding_inclusion :
    Manifold.IsSmoothEmbedding 𝓘(ℂ, Model) 𝓘(ℂ, Fin 5 → ℂ) 1 inclusion :=
  isSmoothEmbedding_subtypeVal_complexProjectiveZeroLocus (n := 5)
    isHomogeneous_enriquesQuadric isOpen_univ
    (s := enriquesZeroSet) (by simp [enriquesZeroSet_eq])
    (fun _ h ↦ mulVec_surjective_jacobiMatrixAt_rep_of_mem_enriquesZeroSet h) 1

/-- The two actual line sections meet transversely at every common zero:
no nonzero tangent to the actual cover is killed by both linearizations. -/
theorem eq_zero_of_forall_coordinateSection_linearization (x : Cover)
    (hx : ∀ i, coordinateSection i x = 0) (v : TangentSpace 𝓘(ℂ, Model) x)
    (hv : ∀ i, sectionLinearization (F := ℂ) (E := Line)
      𝓘(ℂ, Model) id (coordinateSection i) x v = 0) : v = 0 := by
  have hz : x ∈ commonZeros := hx
  obtain ⟨h₄, h₅⟩ := (mem_commonZeros_iff x).1 hz
  obtain ⟨s, hp⟩ := exists_normalizedPoint x.property h₄ h₅
  let ξ := mfderiv 𝓘(ℂ, Model) 𝓘(ℂ, Fin 5 → ℂ) inclusion x v
  have hQ (j : Fin 3) : sectionLinearization (F := ℂ)
      (E := (Projectivization.twistCore (𝕜 := ℂ) (n := 5) 2).Fiber)
      𝓘(ℂ, Fin 5 → ℂ) id
      (Projectivization.homogeneousSection (𝕜 := ℂ) (n := 5) 2 (enriquesQuadric j))
      x.val ξ = 0 := ambient_quadric_linearization_inclusion_eq_zero j x v
  have hX (i : Fin 2) : sectionLinearization (F := ℂ)
      (E := (Projectivization.twistCore (𝕜 := ℂ) (n := 5) 1).Fiber)
      𝓘(ℂ, Fin 5 → ℂ) id
      (Projectivization.homogeneousSection (𝕜 := ℂ) (n := 5) 1 (X (if i = 0 then 4 else 5)))
      x.val ξ = 0 := by
    have h := sectionLinearization_restricted_homogeneousSection
      (isHomogeneous_X ℂ (if i = 0 then 4 else 5)) x
    have hlin := congrArg (fun A ↦ A v) h.symm
    change _ = sectionLinearization (F := ℂ) (E := Line)
      𝓘(ℂ, Model) id (coordinateSection i) x v at hlin
    exact hlin.trans (hv i)
  rw [hp] at hQ hX
  have hξ : ξ = 0 := ambient_tangent_eq_zero s ξ hQ hX
  apply isSmoothEmbedding_inclusion.isImmersion.mfderiv_injective one_ne_zero x
  exact hξ.trans (map_zero _).symm


/-- The integral square of the actual restricted hyperplane Chern class evaluates
to eight on the fundamental class of the actual cover with its complex orientation. -/
theorem evalFundamentalClass_hyperplaneSquare :
    ((((complexManifoldOrientation Model Cover).reindex
      (finCongr (by rw [finrank_model]))).toHomologicalOrientation
        (by rw [finrank_real_of_complex, finrank_model])).evalFundamentalClass
        (by rw [finrank_real_of_complex, finrank_model])
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.id Cover)
        ((TopCat.of Cover).degreeTwoCupMultilinear 1 fun _ ↦ hyperplaneClass)).down = 8 := by
  have h := evalFundamentalClass_degreeTwoCupMultilinear_firstChernClass_eq_ncard
    (G := Model) (Y := Cover) (r := 1) (F := fun _ ↦ ℂ) (L := fun _ ↦ Line)
    finrank_model (fun _ ↦ by simp) (σ := coordinateSection)
    (fun i ↦ (contMDiff_coordinateSection i).continuous)
    (fun x _ i ↦ (contMDiff_coordinateSection i x).mdifferentiableAt one_ne_zero)
    eq_zero_of_forall_coordinateSection_linearization commonZeros_finite
  change _ = (commonZeros.ncard : ℤ) at h
  exact h.trans (by exact_mod_cast commonZeros_ncard)


/-- The actual domain of the marked affine chart on the native cover. -/
def sliceDomain : Set Cover := inclusion ⁻¹' Projectivization.affineOpen 3

/-- The two last coordinates of the actual native affine chart at index three. -/
@[expose]
def sliceCoordinates (x : Cover) : Fin 2 → ℂ :=
  fun i ↦ Projectivization.affineChart 3 x.val (if i = 0 then 3 else 4)

/-- The marked slice coordinate map is holomorphic on its actual native domain. -/
theorem contMDiffOn_sliceCoordinates :
    ContMDiffOn 𝓘(ℂ, Model) 𝓘(ℂ, Fin 2 → ℂ) 1 sliceCoordinates sliceDomain := by
  apply contMDiffOn_pi_module_iff.2
  intro i
  exact ((contDiff_apply ℂ (fun _ : Fin 5 ↦ ℂ)
    (if i = 0 then 3 else 4)).contMDiff).comp_contMDiffOn
      ((Projectivization.contMDiffOn_affineChart 3 1).comp
        contMDiff_inclusion.contMDiffOn (fun _ hx ↦ hx))

/-- All the actual simultaneous zeros lie in the actual slice domain. -/
theorem mem_sliceDomain_of_mem_commonZeros (x : Cover) (hx : x ∈ commonZeros) :
    x ∈ sliceDomain := by
  obtain ⟨h₄, h₅⟩ := (mem_commonZeros_iff x).1 hx
  exact mem_chart_three_of_rep_four_five_eq_zero x.property h₄ h₅


/-- The actual marked affine coordinates are the coordinates of the two line
sections in the actual projective frame at index three. -/
theorem coordinateSection_chart_three_eq_sliceCoordinates (i : Fin 2) (x : Cover) :
    (((Projectivization.twistCore (𝕜 := ℂ) (n := 5) 1).localTriv 3)
      ⟨x.val, coordinateSection i x⟩).2 = sliceCoordinates x i := by
  rw [coordinateSection_chart_three]
  unfold sliceCoordinates
  conv_rhs => rw [← Projectivization.mk_rep x.val, Projectivization.affineChart_mk]
  fin_cases i <;> rfl

/-- The actual marked affine domain is open in the actual cover. -/
theorem isOpen_sliceDomain : IsOpen sliceDomain :=
  (Projectivization.isOpen_affineOpen 3).preimage inclusion.continuous

/-- The differential of the marked native coordinate map is injective at every
actual common zero of the two coordinate sections. -/
theorem injective_mfderiv_sliceCoordinates (x : Cover) (hx : x ∈ commonZeros) :
    Function.Injective (mfderiv 𝓘(ℂ, Model) 𝓘(ℂ, Fin 2 → ℂ) sliceCoordinates x) := by
  have hxd := mem_sliceDomain_of_mem_commonZeros x hx
  have hd := (contMDiffOn_sliceCoordinates.contMDiffAt
    (isOpen_sliceDomain.mem_nhds hxd)).mdifferentiableAt one_ne_zero
  apply (injective_iff_map_eq_zero _).2
  intro v hv
  apply eq_zero_of_forall_coordinateSection_linearization x hx v
  intro i
  let e₀ := (Projectivization.twistCore (𝕜 := ℂ) (n := 5) 1).localTriv 3
  let e := e₀.pullback inclusion
  have : MemTrivializationAtlas e₀ := ⟨⟨3, rfl⟩⟩
  have : MemTrivializationAtlas e := ⟨e₀, inferInstance, rfl⟩
  have he : x ∈ e.baseSet := by
    change x.val ∈ e₀.baseSet
    rw [Projectivization.twistCore_localTriv_baseSet]
    exact hxd
  have hf : (fun y : Cover ↦ (e ⟨y, coordinateSection i y⟩).2) =
      (fun y ↦ sliceCoordinates y i) := by
    funext y
    change (e₀ ⟨y.val, coordinateSection i y⟩).2 = _
    exact coordinateSection_chart_three_eq_sliceCoordinates i y
  have hs : MDifferentiableAt 𝓘(ℂ, Model) 𝓘(ℂ)
      (fun y : Cover ↦ (e ⟨y, coordinateSection i y⟩).2) x := by
    rw [hf]
    exact ((contDiff_apply ℂ (fun _ : Fin 2 ↦ ℂ) i).contMDiff.mdifferentiable
      one_ne_zero (sliceCoordinates x)).comp x hd
  have hk := ker_sectionLinearization (F := ℂ) (E := Line)
    (b := id) (s := coordinateSection i) (e := e) continuousAt_id he hs (hx i)
  have hscalar : mfderiv 𝓘(ℂ, Model) 𝓘(ℂ) (fun y ↦ sliceCoordinates y i) x v = 0 := by
    change (mfderiv 𝓘(ℂ, Model) 𝓘(ℂ) ((fun z : Fin 2 → ℂ ↦ z i) ∘ sliceCoordinates) x) v = 0
    rw [mfderiv_comp x ((contDiff_apply ℂ (fun _ : Fin 2 ↦ ℂ) i).contMDiff.mdifferentiable
      one_ne_zero (sliceCoordinates x)) hd, ContinuousLinearMap.comp_apply, hv, map_zero]
  simp only [id_eq] at hk
  rw [hf] at hk
  change v ∈ (sectionLinearization (F := ℂ) (E := Line)
    𝓘(ℂ, Model) id (coordinateSection i) x).ker
  rw [hk]
  exact hscalar


/-- The two marked affine coordinates are actual native holomorphic local
coordinates at every simultaneous zero of the two coordinate sections. -/
theorem isLocalDiffeomorphAt_sliceCoordinates (x : Cover) (hx : x ∈ commonZeros) :
    IsLocalDiffeomorphAt 𝓘(ℂ, Model) 𝓘(ℂ, Fin 2 → ℂ) 1 sliceCoordinates x := by
  apply isLocalDiffeomorphAt_of_injective_mfderiv contMDiffOn_sliceCoordinates
    isOpen_sliceDomain (mem_sliceDomain_of_mem_commonZeros x hx)
    BoundarylessManifold.isInteriorPoint (by rfl)
    (injective_mfderiv_sliceCoordinates x hx)
  rw [finrank_model]
  simp


/-- The actual tautological fibre: the projective line itself as a subspace
of the ambient coordinate vector space. -/
abbrev TautologicalFiber (x : Cover) := x.val.submodule

/-- The actual nonzero vector of the tautological line normalized in the
preferred projective frame used by the native hyperplane line bundle. -/
@[expose]
def tautologicalFrame (x : Cover) : TautologicalFiber x :=
  ⟨(x.val.rep ((Projectivization.twistCore (𝕜 := ℂ) (n := 5) 1).indexAt x.val))⁻¹ • x.val.rep,
    x.val.submodule.smul_mem _ (by
      rw [Projectivization.submodule_eq]
      exact Submodule.mem_span_singleton_self _)⟩

/-- The marked tautological frame is a nonzero vector on the actual line. -/
theorem tautologicalFrame_ne_zero (x : Cover) : tautologicalFrame x ≠ 0 := by
  intro h
  have h' := congrArg (fun v : TautologicalFiber x ↦
    (v : Fin 6 → ℂ) ((Projectivization.twistCore (𝕜 := ℂ) (n := 5) 1).indexAt x.val)) h
  have hn := Projectivization.rep_indexAt_twistCore_ne_zero (𝕜 := ℂ) (n := 5) 1 x.val
  simp [tautologicalFrame, Pi.smul_apply, smul_eq_mul, hn] at h'

/-- The preferred tautological frame gives a linear isomorphism onto the
actual one-dimensional projective line. -/
@[expose]
def tautologicalFrameEquiv (x : Cover) : ℂ ≃L[ℂ] TautologicalFiber x :=
  LinearEquiv.toContinuousLinearEquivOfIsModuleTopology <|
    (LinearMap.toSpanSingleton ℂ (TautologicalFiber x) (tautologicalFrame x)).linearEquivOfInjective
      (smul_left_injective ℂ (tautologicalFrame_ne_zero x))
      ((finrank_self ℂ).trans x.val.finrank_submodule.symm)

/-- The tautological frame is the image of one under the preferred frame map. -/
theorem tautologicalFrameEquiv_one (x : Cover) :
    tautologicalFrameEquiv x 1 = tautologicalFrame x := by
  rw [tautologicalFrameEquiv, LinearEquiv.coe_toContinuousLinearEquivOfIsModuleTopology]
  erw [LinearMap.linearEquivOfInjective_apply]
  simp

/-- The native restricted hyperplane fibre is the dual of the actual
projective line, via evaluation on its preferred tautological frame. -/
@[expose]
def dualTautologicalEquiv (x : Cover) :
    StrongDual ℂ (TautologicalFiber x) ≃L[ℂ] Line x :=
  ((tautologicalFrameEquiv x).symm.arrowCongr (ContinuousLinearEquiv.refl ℂ ℂ)).trans
    (ContinuousLinearMap.toSpanSingletonLIE ℂ ℂ).symm.toContinuousLinearEquiv

/-- The actual dual-line identification evaluates a covector on the normalized
vector of the actual projective line. -/
theorem dualTautologicalEquiv_apply (x : Cover) (φ : StrongDual ℂ (TautologicalFiber x)) :
    dualTautologicalEquiv x φ = φ (tautologicalFrame x) := by
  change (ContinuousLinearMap.toSpanSingletonLIE ℂ ℂ).symm
    (((tautologicalFrameEquiv x).symm.arrowCongr (ContinuousLinearEquiv.refl ℂ ℂ)) φ) = _
  rw [ContinuousLinearMap.toSpanSingletonLIE_symm_apply, ContinuousLinearEquiv.arrowCongr_apply]
  simp only [ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.refl_apply,
    tautologicalFrameEquiv_one]

/-- The coordinate linear forms restricted to the actual tautological lines. -/
@[expose]
def coordinateLinearForm (i : Fin 2) (x : Cover) : StrongDual ℂ (TautologicalFiber x) :=
  (ContinuousLinearMap.proj (if i = 0 then 4 else 5) : (Fin 6 → ℂ) →L[ℂ] ℂ).comp
    x.val.submodule.subtypeL

/-- The two native hyperplane sections are exactly the two coordinate covectors
on the actual tautological line under the actual dual-line identification. -/
theorem dualTautologicalEquiv_coordinateLinearForm (i : Fin 2) (x : Cover) :
    dualTautologicalEquiv x (coordinateLinearForm i x) = coordinateSection i x := by
  rw [dualTautologicalEquiv_apply]
  change (x.val.rep ((Projectivization.twistCore (𝕜 := ℂ) (n := 5) 1).indexAt x.val))⁻¹ *
    x.val.rep (if i = 0 then 4 else 5) = _
  rw [coordinateSection, Projectivization.homogeneousSection_def]
  simp [mul_comm, div_eq_mul_inv]


/-- The normalized vector of the actual tautological line in an arbitrary
marked native projective chart. -/
@[expose]
def tautologicalChartFrame (j : Fin 6) (x : Cover) : TautologicalFiber x :=
  ⟨(x.val.rep j)⁻¹ • x.val.rep, x.val.submodule.smul_mem _ (by
    rw [Projectivization.submodule_eq]
    exact Submodule.mem_span_singleton_self _)⟩

/-- The actual dual-line identification agrees with the genuine dual
of the tautological frame in every native projective chart. -/
theorem dualTautologicalEquiv_chart (j : Fin 6) (x : Cover)
    (hj : x.val ∈ Projectivization.affineOpen j) (φ : StrongDual ℂ (TautologicalFiber x)) :
    (((Projectivization.twistCore (𝕜 := ℂ) (n := 5) 1).localTriv j)
      ⟨x.val, dualTautologicalEquiv x φ⟩).2 = φ (tautologicalChartFrame j x) := by
  have hn := Projectivization.rep_indexAt_twistCore_ne_zero (𝕜 := ℂ) (n := 5) 1 x.val
  have hnj := (Projectivization.mem_affineOpen_iff j x.val).1 hj
  let r : TautologicalFiber x := ⟨x.val.rep, by
    change x.val.rep ∈ x.val.submodule
    rw [Projectivization.submodule_eq]
    exact Submodule.mem_span_singleton_self _⟩
  erw [dualTautologicalEquiv_apply]
  refine (Projectivization.twistCore_localTriv_apply (𝕜 := ℂ) (n := 5) 1 j
    (fun _ ↦ φ (tautologicalFrame x)) x.val).trans ?_
  rw [Projectivization.twistTransition_def, zpow_one]
  change (x.val.rep ((Projectivization.twistCore (𝕜 := ℂ) (n := 5) 1).indexAt x.val) /
    x.val.rep j) * φ ((x.val.rep ((Projectivization.twistCore (𝕜 := ℂ) (n := 5) 1).indexAt x.val))⁻¹ • r) =
      φ ((x.val.rep j)⁻¹ • r)
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  field_simp


/-- The actual classifying map sends each point of the cover to its actual
projective line in the native finite Grassmannian. -/
@[expose]
def tautologicalBase : C(Cover, finiteGrassmannian ℂ 1 6) :=
  (finiteGrassmannian.projectivizationHomeomorph ℂ 6).toContinuousMap.comp inclusion

/-- The actual native tautological bundle restricted to the actual cover. -/
abbrev Tautological := (⇑tautologicalBase) *ᵖ (finiteGrassmannian.Tautological ℂ 1 6)

/-- The actual native tautological fibre is the actual projective coordinate
line, with the native subspace topology. -/
@[expose]
def tautologicalFiberEquiv (x : Cover) : Tautological x ≃L[ℂ] TautologicalFiber x := by
  let e : Tautological x ≃ₗ[ℂ] TautologicalFiber x :=
    (finiteGrassmannian.tautologicalEquiv ℂ 1 6 (tautologicalBase x)).trans
      (LinearEquiv.ofEq _ _ (finiteGrassmannian.coe_projectivizationHomeomorph (𝕜 := ℂ) (N := 6) x.val))
  have : FiniteDimensional ℂ (Tautological x) := Module.Finite.of_injective e.toLinearMap e.injective
  exact e.toContinuousLinearEquiv

/-- The dual of the actual native restricted tautological fibre is the
actual native hyperplane fibre. -/
@[expose]
def nativeDualTautologicalEquiv (x : Cover) : StrongDual ℂ (Tautological x) ≃L[ℂ] Line x :=
  ((tautologicalFiberEquiv x).arrowCongr (ContinuousLinearEquiv.refl ℂ ℂ)).trans
    (dualTautologicalEquiv x)


/-- An actual vector of the projective line is its marked coordinate times
the actual normalized tautological chart frame. -/
theorem tautologicalChartFrame_generates (j : Fin 6) (x : Cover)
    (hj : x.val ∈ Projectivization.affineOpen j) (u : TautologicalFiber x) :
    u = (u : Fin 6 → ℂ) j • tautologicalChartFrame j x := by
  have hn := (Projectivization.mem_affineOpen_iff j x.val).1 hj
  have hu : (u : Fin 6 → ℂ) ∈ ℂ ∙ x.val.rep := by
    rw [← Projectivization.submodule_eq]
    exact u.property
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hu
  apply Subtype.ext
  change (u : Fin 6 → ℂ) = (u : Fin 6 → ℂ) j • ((x.val.rep j)⁻¹ • x.val.rep)
  rw [← ha]
  ext k
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

/-- A covector represented by a native hyperplane vector evaluates on the
actual tautological line using the corresponding true dual frame in every chart. -/
theorem dualTautologicalEquiv_symm_apply_chart (j : Fin 6) (x : Cover)
    (hj : x.val ∈ Projectivization.affineOpen j) (c : Line x) (u : TautologicalFiber x) :
    (dualTautologicalEquiv x).symm c u =
      (((Projectivization.twistCore (𝕜 := ℂ) (n := 5) 1).localTriv j) ⟨x.val, c⟩).2 *
        (u : Fin 6 → ℂ) j := by
  have hc := dualTautologicalEquiv_chart j x hj ((dualTautologicalEquiv x).symm c)
  rw [ContinuousLinearEquiv.apply_symm_apply] at hc
  conv_lhs => rw [tautologicalChartFrame_generates j x hj u]
  rw [map_smul, smul_eq_mul, ← hc, mul_comm]


/-- The actual vector underlying a native tautological fibre element. -/
@[expose]
def nativeTautologicalVector (x : Cover) (u : Tautological x) : EuclideanSpace ℂ (Fin 6) :=
  (show (tautologicalBase x).toEuclidean.starProjection.range from u).val

/-- The native tautological-fibre identification retains the actual ambient
coordinate vector. -/
theorem tautologicalFiberEquiv_apply (x : Cover) (u : Tautological x) :
    (tautologicalFiberEquiv x u : Fin 6 → ℂ) =
      WithLp.ofLp (nativeTautologicalVector x u) := by
  simp only [tautologicalFiberEquiv]
  exact finiteGrassmannian.tautologicalEquiv_apply ℂ 1 6 (tautologicalBase x) u

/-- The native dual identification is the true dual of the native
restricted tautological-fibre identification. -/
theorem nativeDualTautologicalEquiv_symm_apply (x : Cover) (c : Line x) (u : Tautological x) :
    (nativeDualTautologicalEquiv x).symm c u =
      (dualTautologicalEquiv x).symm c (tautologicalFiberEquiv x u) := by
  rfl

/-- In every actual projective chart, the native dual line evaluates as the
native hyperplane coordinate times the true tautological vector coordinate. -/
theorem nativeDualTautologicalEquiv_symm_apply_chart (j : Fin 6) (x : Cover)
    (hj : x.val ∈ Projectivization.affineOpen j) (c : Line x) (u : Tautological x) :
    (nativeDualTautologicalEquiv x).symm c u =
      (((Projectivization.twistCore (𝕜 := ℂ) (n := 5) 1).localTriv j) ⟨x.val, c⟩).2 *
        WithLp.ofLp (nativeTautologicalVector x u) j := by
  rw [nativeDualTautologicalEquiv_symm_apply,
    dualTautologicalEquiv_symm_apply_chart j x hj, tautologicalFiberEquiv_apply]

/-- Coordinates of the actual native tautological vectors vary continuously
on the actual native total space. -/
theorem continuous_tautological_coordinate (j : Fin 6) :
    Continuous (fun q : TotalSpace (Fin 1 → ℂ) Tautological ↦
      WithLp.ofLp (nativeTautologicalVector q.proj q.snd) j) := by
  have h := (isEmbedding_totalSpace_range (Fin 1 → ℂ)
    (fun W : finiteGrassmannian ℂ 1 6 ↦ W.toEuclidean.starProjection)).continuous.comp
      (Pullback.continuous_lift (Fin 1 → ℂ)
        (finiteGrassmannian.Tautological ℂ 1 6) tautologicalBase)
  exact (continuous_apply j).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 6 ↦ ℂ)).comp h.snd)


/-- The actual native dual tautological line bundle. -/
abbrev DualTautological (x : Cover) := StrongDual ℂ (Tautological x)

/-- The actual dual-line identification is continuous on total spaces. -/
theorem continuous_nativeDualTautologicalEquiv_symm :
    Continuous (fun p : TotalSpace ℂ Line ↦
      TotalSpace.mk' ((Fin 1 → ℂ) →L[ℂ] ℂ) (E := DualTautological) p.proj
        ((nativeDualTautologicalEquiv p.proj).symm p.snd)) := by
  rw [continuous_iff_continuousAt]
  intro p
  change ContinuousAt (fun q : TotalSpace ℂ Line ↦
    TotalSpace.mk' ((Fin 1 → ℂ) →L[ℂ] ℂ)
      (E := fun x ↦ Tautological x →L[ℂ] Bundle.Trivial Cover ℂ x) q.proj
      ((nativeDualTautologicalEquiv q.proj).symm q.snd)) p
  rw [continuousAt_hom_bundle]
  refine ⟨(FiberBundle.continuous_proj ℂ Line).continuousAt, ?_⟩
  rw [continuousAt_clm_apply]
  intro v
  let e := trivializationAt (Fin 1 → ℂ) Tautological p.proj
  let j := (Projectivization.twistCore (𝕜 := ℂ) (n := 5) 1).indexAt p.proj.val
  let eL := ((Projectivization.twistCore (𝕜 := ℂ) (n := 5) 1).localTriv j).pullback inclusion
  have hp : p.proj ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hj : p.proj.val ∈ Projectivization.affineOpen j := by
    simpa only [Projectivization.twistCore_baseSet] using
      (Projectivization.twistCore (𝕜 := ℂ) (n := 5) 1).mem_baseSet_at p.proj.val
  have hpL : p.proj ∈ eL.baseSet := by
    change p.proj.val ∈ ((Projectivization.twistCore (𝕜 := ℂ) (n := 5) 1).localTriv j).baseSet
    rw [Projectivization.twistCore_localTriv_baseSet]
    exact hj
  have hevent : ∀ᶠ q : TotalSpace ℂ Line in nhds p, q.proj ∈ e.baseSet :=
    (FiberBundle.continuous_proj ℂ Line).continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hp)
  have hjevent : ∀ᶠ q : TotalSpace ℂ Line in nhds p, q.proj.val ∈ Projectivization.affineOpen j :=
    (inclusion.continuous.comp (FiberBundle.continuous_proj ℂ Line)).continuousAt.preimage_mem_nhds
      ((Projectivization.isOpen_affineOpen j).mem_nhds hj)
  have hec : ContinuousAt (fun q : TotalSpace ℂ Line ↦
      TotalSpace.mk' (Fin 1 → ℂ) (E := Tautological) q.proj (e.symm q.proj v)) p := by
    apply ((e.continuousAt_symm_prodMk_left (v := v) hp).comp
      (FiberBundle.continuous_proj ℂ Line).continuousAt).congr
    filter_upwards [hevent] with q hq
    exact (e.mk_symm hq v).symm
  have hc := ((continuous_tautological_coordinate j).continuousAt.comp hec)
  have hL := (eL.continuousAt (eL.mem_source.2 hpL)).snd
  apply (hL.mul hc).congr
  filter_upwards [hevent, hjevent] with q hq hqj
  rw [ContinuousLinearMap.inCoordinates_eq hq (by simp)]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.continuousLinearEquivAt_trivialization,
    ContinuousLinearEquiv.refl_apply]
  change _ = (nativeDualTautologicalEquiv q.proj).symm q.snd
    ((e.continuousLinearEquivAt ℂ q.proj hq).symm v)
  rw [e.symm_continuousLinearEquivAt_eq hq, e.symmL_apply hq]
  change _ = (nativeDualTautologicalEquiv q.proj).symm q.snd (e.symm q.proj v)
  exact (nativeDualTautologicalEquiv_symm_apply_chart j q.proj hqj q.snd (e.symm q.proj v)).symm


/-- The class used in the integral evaluation is the native first Chern class
of the dual of the actual native restricted tautological bundle. -/
theorem hyperplaneClass_eq_firstChernClass_dualTautological :
    hyperplaneClass = firstChernClass ((Fin 1 → ℂ) →L[ℂ] ℂ) DualTautological := by
  change firstChernClass ℂ Line = _
  exact firstChernClass_eq_of_fiberwise
    (F := (Fin 1 → ℂ) →L[ℂ] ℂ) (E := DualTautological) (F' := ℂ) (E' := Line)
    (φ := fun x ↦ (nativeDualTautologicalEquiv x).symm)
    continuous_nativeDualTautologicalEquiv_symm


/-- The actual direct sum of the two restricted hyperplane lines. -/
abbrev PairLine (x : Cover) := Fin 2 → Line x

/-- The actual ordered pair of coordinate sections. -/
@[expose] def pairSection (x : Cover) : PairLine x := fun i ↦ coordinateSection i x

instance : TopologicalSpace (TotalSpace (Fin 2 → ℂ) PairLine) :=
  inferInstanceAs (TopologicalSpace (TotalSpace (∀ i : Fin 2, (fun _ : Fin 2 ↦ ℂ) i)
    (fun x ↦ ∀ i : Fin 2, (fun _ : Fin 2 ↦ Line) i x)))

instance : FiberBundle (Fin 2 → ℂ) PairLine :=
  inferInstanceAs (FiberBundle (∀ i : Fin 2, (fun _ : Fin 2 ↦ ℂ) i)
    (fun x ↦ ∀ i : Fin 2, (fun _ : Fin 2 ↦ Line) i x))

instance : VectorBundle ℂ (Fin 2 → ℂ) PairLine :=
  inferInstanceAs (VectorBundle ℂ (∀ i : Fin 2, (fun _ : Fin 2 ↦ ℂ) i)
    (fun x ↦ ∀ i : Fin 2, (fun _ : Fin 2 ↦ Line) i x))

instance : VectorBundle ℝ (Fin 2 → ℂ) PairLine :=
  VectorBundle.restrictScalars ℝ ℂ _ _

/-- Continuity of the actual section pair on the actual native direct-sum bundle. -/
theorem continuous_pairSection :
    Continuous (fun x ↦ TotalSpace.mk' (Fin 2 → ℂ) x (pairSection x)) := by
  exact FiberBundle.Pi.continuous_iff.2 ⟨continuous_id,
    fun i ↦ (contMDiff_coordinateSection i).continuous⟩

/-- The section pair is complex differentiable on the native cover. -/
theorem mdifferentiableAt_pairSection (x : Cover) :
    MDifferentiableAt 𝓘(ℂ, Model) (𝓘(ℂ, Model).prod 𝓘(ℂ, Fin 2 → ℂ))
      (fun y ↦ TotalSpace.mk' (Fin 2 → ℂ) y (pairSection y)) x := by
  exact mdifferentiableAt_section_pi (fun i ↦ (contMDiff_coordinateSection i).mdifferentiableAt (by norm_num))

/-- The actual section pair has a surjective complex linearization at each zero. -/
theorem surjective_pairSection_linearization (x : Cover) (hx : x ∈ commonZeros) :
    Function.Surjective (sectionLinearization (F := Fin 2 → ℂ) 𝓘(ℂ, Model) id pairSection x) := by
  have := VectorBundle.finiteDimensional ℂ (Fin 2 → ℂ) PairLine x
  have : FiniteDimensional ℂ (TangentSpace 𝓘(ℂ, Model) x) :=
    inferInstanceAs (FiniteDimensional ℂ Model)
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (sectionLinearization (F := Fin 2 → ℂ) 𝓘(ℂ, Model) id pairSection x).toLinearMap)
    (finrank_model.trans ((by simp : finrank ℂ (Fin 2 → ℂ) = 2).symm.trans
      (VectorBundle.finrank_eq ℂ (Fin 2 → ℂ) PairLine x).symm))).1
    ((injective_iff_map_eq_zero _).2 fun v hv ↦ ?_)
  apply eq_zero_of_forall_coordinateSection_linearization x hx v
  intro i
  rw [← sectionLinearization_pi_apply
    (fun i ↦ (contMDiff_coordinateSection i).mdifferentiableAt (by norm_num)) v i]
  exact congrFun hv i

/-- Any real isomorphism equal to the actual pair linearization preserves the
native complex orientations of the cover tangent and the direct-sum fibre. -/
theorem pairSection_linearization_preserves_orientation (x : Cover)
    (D : TangentSpace 𝓘(ℝ, Model) x ≃L[ℝ] PairLine x)
    (hD : (D : TangentSpace 𝓘(ℝ, Model) x →L[ℝ] PairLine x) =
      sectionLinearization (F := Fin 2 → ℂ) 𝓘(ℝ, Model) id pairSection x) :
    (((complexManifoldOrientation Model Cover).reindex
      (finCongr (by rw [finrank_model]))).orientationAt x).map _ D.toLinearEquiv =
      ((VectorBundleOrientation.complex (Fin 2 → ℂ) PairLine).reindex
        (finCongr (by simp : 2 * finrank ℂ (Fin 2 → ℂ) = 4))) x := by
  have hsd := mdifferentiableAt_pairSection x
  have hlin (v : Model) :
      sectionLinearization (F := Fin 2 → ℂ) 𝓘(ℝ, Model) id pairSection x v =
        sectionLinearization (F := Fin 2 → ℂ) 𝓘(ℂ, Model) id pairSection x v := by
    rw [← modelWithCornersSelf_restrictScalars (𝕜 := ℝ) (𝕜' := ℂ)]
    exact sectionLinearization_restrictScalars_apply ℝ (s := pairSection) hsd v
  have hJ (v : Model) :
      sectionLinearization (F := Fin 2 → ℂ) 𝓘(ℝ, Model) id pairSection x (Complex.I • v) =
        Complex.I • sectionLinearization (F := Fin 2 → ℂ) 𝓘(ℝ, Model) id pairSection x v :=
    (hlin _).trans ((map_smul (sectionLinearization (F := Fin 2 → ℂ)
      𝓘(ℂ, Model) id pairSection x) Complex.I v).trans
        (congrArg (Complex.I • ·) (hlin v).symm))
  have := VectorBundle.finiteDimensional ℂ (Fin 2 → ℂ) PairLine x
  let D' : Model ≃L[ℝ] PairLine x := D
  have hu (v : Model) : D' (Complex.I • v) = Complex.I • D' v := by
    have h := hJ v
    simp only [id_eq] at h
    have hDapp (w : Model) : D' w =
        sectionLinearization (F := Fin 2 → ℂ) 𝓘(ℝ, Model) id pairSection x w :=
      congrArg (fun f : TangentSpace 𝓘(ℝ, Model) x →L[ℝ] PairLine x ↦ f w) hD
    exact (hDapp _).trans (h.trans (congrArg (Complex.I • ·) (hDapp v).symm))
  let Dc : Model ≃ₗ[ℂ] PairLine x := (D'.complexOfMapISmul hu).toLinearEquiv
  have hres : Dc.restrictScalars ℝ = (D.toLinearEquiv : Model ≃ₗ[ℝ] PairLine x) :=
    LinearEquiv.ext fun v ↦ D'.complexOfMapISmul_apply hu v
  have key : Orientation.map (Fin (3 + 1)) (D.toLinearEquiv : Model ≃ₗ[ℝ] PairLine x)
      (Orientation.reindex ℝ Model (finCongr (by rw [finrank_model]))
        (complexOrientation Model)) =
      Orientation.reindex ℝ (PairLine x)
        (finCongr (by rw [← Dc.finrank_eq, finrank_model]))
        (complexOrientation (PairLine x)) := by
    rw [← hres]
    exact (Orientation.map_reindex _ _ _).trans
      ((congrArg _ Dc.map_complexOrientation).trans
        (Orientation.reindex_finCongr_reindex_finCongr _ _ _))
  rw [Manifold.Orientation.orientationAt_reindex,
    orientationAt_complexManifoldOrientation_eq_complexOrientation,
    VectorBundleOrientation.reindex_apply, VectorBundleOrientation.complex_apply,
    Orientation.reindex_finCongr_reindex_finCongr]
  exact key

/-- The actual section pair has local index +1 at every actual simultaneous zero,
for the complex orientation of the native cover and of the native direct sum. -/
theorem pairSection_index_eq_one (x : Cover) (hx : x ∈ commonZeros) :
    ((VectorBundleOrientation.complex (Fin 2 → ℂ) PairLine).reindex
      (finCongr (by simp))).sectionIndex
      (by rw [finrank_real_of_complex]; simp : finrank ℝ (Fin 2 → ℂ) = 3 + 1)
      (((complexManifoldOrientation Model Cover).reindex
        (finCongr (by rw [finrank_model]))).toHomologicalOrientation
          (by rw [finrank_real_of_complex, finrank_model] : finrank ℝ Model = 3 + 1))
      continuous_pairSection x = 1 := by
  have hz : pairSection x = 0 := funext (fun i ↦ hx i)
  have hsd := mdifferentiableAt_pairSection x
  have hlin (v : Model) :
      sectionLinearization (F := Fin 2 → ℂ) 𝓘(ℝ, Model) id pairSection x v =
        sectionLinearization (F := Fin 2 → ℂ) 𝓘(ℂ, Model) id pairSection x v := by
    rw [← modelWithCornersSelf_restrictScalars (𝕜 := ℝ) (𝕜' := ℂ)]
    exact sectionLinearization_restrictScalars_apply ℝ (s := pairSection) hsd v
  have hreg : Function.Surjective
      (sectionLinearization (F := Fin 2 → ℂ) 𝓘(ℝ, Model) id pairSection x) := by
    intro w
    obtain ⟨v, hv⟩ := surjective_pairSection_linearization x hx w
    exact ⟨v, (hlin v).trans hv⟩
  have := VectorBundle.finiteDimensional ℂ (Fin 2 → ℂ) PairLine x
  obtain ⟨D, hD⟩ := exists_continuousLinearEquiv_eq_sectionLinearization_of_surjective
    (F := Fin 2 → ℂ) (E := PairLine) (s := pairSection) (x := x)
    (by rw [finrank_real_of_complex, finrank_model, finrank_real_eq_two_mul_finrank_complex]; simp)
    hreg
  refine VectorBundleOrientation.sectionIndex_toHomologicalOrientation_eq_one
    (by rw [finrank_real_of_complex, finrank_model]) _ (by rw [finrank_real_of_complex]; simp) _
    continuous_pairSection hz ?_ D hD ?_
  · simpa only [modelWithCornersSelf_restrictScalars] using
      mdifferentiableAt_section_restrictScalars ℝ hsd
  · exact pairSection_linearization_preserves_orientation x D hD


end TauCeti.EnriquesHyperplaneSquare
