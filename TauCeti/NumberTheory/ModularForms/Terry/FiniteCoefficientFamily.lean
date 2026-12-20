/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Finite coefficient reconstruction for vector-valued modular functions

A finite-dimensional family of holomorphic vector-valued functions with fixed periodic
meromorphic gauges is determined by finitely many Laurent coefficients.  The selected
coefficients may be chosen as a nonsingular square minor, and hence recover every member of the
family exactly.
-/

public noncomputable section

open UpperHalfPlane Filter Function Set Topology
open scoped Manifold MatrixGroups

namespace TauCeti.UpperHalfPlane

variable {I : Type*}

/-- The scalar gauge attached to coordinate `i` and shift `r i`. -/
@[expose]
def shiftedGauge (w : ℝ) (r : I → ℂ) (F : ℍ → I → ℂ) (i : I) : ℍ → ℂ :=
  fun τ ↦ Complex.exp ((-2 * (Real.pi : ℂ) * Complex.I * r i / (w : ℂ)) * (τ : ℂ)) * F τ i

@[simp]
theorem shiftedGauge_apply (w : ℝ) (r : I → ℂ) (F : ℍ → I → ℂ) (i : I) (τ : ℍ) :
    shiftedGauge w r F i τ =
      Complex.exp ((-2 * (Real.pi : ℂ) * Complex.I * r i / (w : ℂ)) * (τ : ℂ)) * F τ i :=
  rfl

@[simp]
theorem shiftedGauge_zero (w : ℝ) (r : I → ℂ) (i : I) :
    shiftedGauge w r (0 : ℍ → I → ℂ) i = 0 := by
  ext τ
  simp [shiftedGauge]

@[simp]
theorem shiftedGauge_add (w : ℝ) (r : I → ℂ) (F G : ℍ → I → ℂ) (i : I) :
    shiftedGauge w r (F + G) i = shiftedGauge w r F i + shiftedGauge w r G i := by
  ext τ
  simp only [shiftedGauge, Pi.add_apply]
  ring

@[simp]
theorem shiftedGauge_smul (w : ℝ) (r : I → ℂ) (c : ℂ) (F : ℍ → I → ℂ) (i : I) :
    shiftedGauge w r (c • F) i = c • shiftedGauge w r F i := by
  ext τ
  simp only [shiftedGauge, Pi.smul_apply, smul_eq_mul]
  ring

/-- Analytic data for an actual finite-dimensional family of vector-valued functions. -/
structure FiniteCoefficientFamily (w : ℝ) (r : I → ℂ)
    (E : Submodule ℂ (ℍ → I → ℂ)) : Prop where
  width_pos : 0 < w
  holomorphic : ∀ F : E, ∀ i, MDiff fun τ ↦ F.val τ i
  periodic : ∀ F : E, ∀ i, Periodic (shiftedGauge w r F.val i ∘ ofComplex) w
  meromorphic : ∀ F : E, ∀ i, MeromorphicAt (cuspFunction w (shiftedGauge w r F.val i)) 0

variable {w : ℝ} {r : I → ℂ} {E : Submodule ℂ (ℍ → I → ℂ)}

/-- The Laurent coefficient at coordinate `i` and exponent `n`. -/
@[expose]
def familyCoefficient (w : ℝ) (r : I → ℂ) (F : E) (i : I) (n : ℤ) : ℂ :=
  (laurentQExpansion w (shiftedGauge w r F.val i)).coeff n

/-- The actual Laurent coefficient represented by the family coefficient API. -/
theorem familyCoefficient_eq (w : ℝ) (r : I → ℂ) (F : E) (i : I) (n : ℤ) :
    familyCoefficient w r F i n =
      (laurentQExpansion w (shiftedGauge w r F.val i)).coeff n := rfl

/-- Coefficient extraction is complex-linear on the actual family. -/
def familyCoefficientLinearMap (H : FiniteCoefficientFamily w r E) (i : I) (n : ℤ) :
    E →ₗ[ℂ] ℂ where
  toFun F := familyCoefficient w r F i n
  map_add' F G := by
    simpa only [familyCoefficient, Submodule.coe_add, shiftedGauge_add, HahnSeries.coeff_add]
      using congrArg (fun q : LaurentSeries ℂ ↦ q.coeff n)
        (laurentQExpansion_add (H.meromorphic F i) (H.meromorphic G i))
  map_smul' c F := by
    simpa only [familyCoefficient, Submodule.coe_smul, shiftedGauge_smul,
      HahnSeries.coeff_smul, RingHom.id_apply, smul_eq_mul]
      using congrArg (fun q : LaurentSeries ℂ ↦ q.coeff n)
        (laurentQExpansion_smul (H.meromorphic F i) c)

@[simp]
theorem familyCoefficientLinearMap_apply (H : FiniteCoefficientFamily w r E)
    (F : E) (i : I) (n : ℤ) :
    familyCoefficientLinearMap H i n F = familyCoefficient w r F i n := by
  simp [familyCoefficientLinearMap]

/-- All coordinate coefficients, as one linear map. -/
def allFamilyCoefficients (H : FiniteCoefficientFamily w r E) : E →ₗ[ℂ] I × ℤ → ℂ :=
  LinearMap.pi fun p ↦ familyCoefficientLinearMap H p.1 p.2

@[simp]
theorem allFamilyCoefficients_apply (H : FiniteCoefficientFamily w r E)
    (F : E) (p : I × ℤ) :
    allFamilyCoefficients H F p = familyCoefficient w r F p.1 p.2 := by
  simp [allFamilyCoefficients]

private theorem mdifferentiable_shiftedGauge (H : FiniteCoefficientFamily w r E)
    (F : E) (i : I) : MDiff (shiftedGauge w r F.val i) := by
  have hlin : Differentiable ℂ
      (fun z : ℂ ↦ (-2 * (Real.pi : ℂ) * Complex.I * r i / (w : ℂ)) * z) :=
    differentiable_id.const_mul _
  exact (hlin.cexp.mdifferentiable.comp mdifferentiable_coe).mul (H.holomorphic F i)

private theorem shiftedGauge_eq_zero_of_laurentQExpansion_eq_zero
    (H : FiniteCoefficientFamily w r E) (F : E) (i : I)
    (hzero : laurentQExpansion w (shiftedGauge w r F.val i) = 0) :
    shiftedGauge w r F.val i = 0 := by
  have htail : shiftedGauge w r F.val i =ᶠ[atImInfty] (0 : ℍ → ℂ) :=
    (laurentQExpansion_eq_laurentQExpansion_iff H.width_pos (H.periodic F i)
      (by intro z; rfl) (H.meromorphic F i)
      (meromorphicAt_cuspFunction_const (h := w) 0)).mp (by simpa using hzero)
  change {z | shiftedGauge w r F.val i z = 0} ∈ atImInfty at htail
  rcases (atImInfty_mem _).mp htail with ⟨A, hA⟩
  let τ : ℍ := ⟨(max A 0 + 1) * Complex.I, by
    simpa using add_pos_of_nonneg_of_pos (le_max_right A 0) zero_lt_one⟩
  have hτ : A < τ.im := by
    simp [τ]
    linarith [le_max_left A 0]
  have hlocal : ∀ᶠ z : ℍ in 𝓝 τ, A ≤ z.im :=
    Filter.Eventually.mono
      ((isOpen_lt continuous_const UpperHalfPlane.continuous_im).mem_nhds hτ)
      fun _ hz ↦ hz.le
  have hpunctured : ∀ᶠ (z : ℍ) in 𝓝[≠] τ, shiftedGauge w r F.val i z = 0 := by
    filter_upwards [hlocal.filter_mono inf_le_left] with z hz
    exact hA z hz
  exact UpperHalfPlane.eq_zero_of_frequently (mdifferentiable_shiftedGauge H F i)
    (hpunctured.frequently)

/-- If every coefficient of a family member vanishes, then the actual vector-valued function is
zero on the whole upper half-plane. -/
theorem eq_zero_of_forall_familyCoefficient_eq_zero
    (H : FiniteCoefficientFamily w r E) (F : E)
    (hF : ∀ i n, familyCoefficient w r F i n = 0) : F = 0 := by
  apply Subtype.ext
  funext τ i
  have hseries : laurentQExpansion w (shiftedGauge w r F.val i) = 0 := by
    ext n
    simpa [familyCoefficient] using hF i n
  have hg := shiftedGauge_eq_zero_of_laurentQExpansion_eq_zero H F i hseries
  have hvalue := congrFun hg τ
  simp only [shiftedGauge, Pi.zero_apply] at hvalue
  exact (mul_eq_zero.mp hvalue).resolve_left (Complex.exp_ne_zero _)

/-- The complete coefficient map is injective; this is derived from Laurent convergence and the
holomorphic identity principle, not assumed as family data. -/
theorem allFamilyCoefficients_injective (H : FiniteCoefficientFamily w r E) :
    Function.Injective (allFamilyCoefficients H) := by
  rw [← LinearMap.ker_eq_bot]
  ext F
  simp only [LinearMap.mem_ker, Submodule.mem_bot]
  constructor
  · intro hF
    apply eq_zero_of_forall_familyCoefficient_eq_zero H F
    intro i n
    have := congrFun hF (i, n)
    simpa using this
  · rintro rfl
    simp

section FiniteDimensional

variable [FiniteDimensional ℂ E]

/-- A finite-dimensional family has a common integral lower bound for all coordinate Laurent
coefficients.  The bound is derived from a basis and the actual cusp meromorphy. -/
theorem exists_common_familyCoefficient_lowerBound [Finite I]
    (H : FiniteCoefficientFamily w r E) :
    ∃ L : ℤ, L ≤ 0 ∧
      ∀ (F : E) (i : I) (n : ℤ), n < L → familyCoefficient w r F i n = 0 := by
  let := Fintype.ofFinite I
  let D := Module.finrank ℂ E
  let b : Module.Basis (Fin D) ℂ E := Module.finBasis ℂ E
  choose k hk using fun p : Fin D × I ↦
    exists_neg_le_meromorphicOrderAt_cuspFunction w (shiftedGauge w r (b p.1).val p.2)
  let K : ℕ := Finset.univ.sup k
  refine ⟨-(K : ℤ), neg_nonpos.mpr (by positivity), fun F i n hn ↦ ?_⟩
  change familyCoefficientLinearMap H i n F = 0
  rw [← b.sum_repr F, map_sum]
  apply Finset.sum_eq_zero
  intro j _hj
  rw [map_smul, smul_eq_mul]
  suffices familyCoefficient w r (b j) i n = 0 by
    rw [familyCoefficientLinearMap_apply, this, mul_zero]
  apply laurentQExpansion_coeff_eq_zero_of_lt_neg (k := K)
  · have hle : k (j, i) ≤ K := by
      exact Finset.le_sup (s := Finset.univ) (f := k) (by simp)
    have hz : -(K : ℤ) ≤ -(k (j, i) : ℤ) := neg_le_neg (by exact_mod_cast hle)
    exact (WithTop.coe_le_coe.mpr hz).trans (hk (j, i))
  · exact hn

/-- Coefficients with exponent at least `L`, regarded as linear functionals on the family. -/
def admissibleCoefficientMap (H : FiniteCoefficientFamily w r E) (L : ℤ)
    (p : {p : I × ℤ // L ≤ p.2}) : Module.Dual ℂ E :=
  familyCoefficientLinearMap H p.val.1 p.val.2

/-- Once `L` is a common lower bound, the admissible coefficient functionals span the whole
dual.  This is the finite-dimensional separation step behind finite reconstruction. -/
theorem span_range_admissibleCoefficientMap_eq_top (H : FiniteCoefficientFamily w r E) (L : ℤ)
    (hL : ∀ (F : E) (i : I) (n : ℤ), n < L → familyCoefficient w r F i n = 0) :
    Submodule.span ℂ (Set.range (admissibleCoefficientMap H L)) = ⊤ := by
  apply top_unique
  intro K _hK
  apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
  intro F hF
  have hzero : F = 0 := by
    apply eq_zero_of_forall_familyCoefficient_eq_zero H F
    intro i n
    by_cases hn : L ≤ n
    · have hmem : F ∈ LinearMap.ker (admissibleCoefficientMap H L ⟨(i, n), hn⟩) :=
        (Submodule.mem_iInf _).mp hF ⟨(i, n), hn⟩
      exact hmem
    · exact hL F i n (lt_of_not_ge hn)
  simp [hzero]

/-- Exactly `finrank ℂ E` distinct admissible positions suffice to determine every family
member.  In particular all selected exponents lie in one finite interval after taking their
maximum. -/
theorem exists_injective_familyCoefficient_positions (H : FiniteCoefficientFamily w r E)
    (L : ℤ)
    (hL : ∀ (F : E) (i : I) (n : ℤ), n < L → familyCoefficient w r F i n = 0) :
    ∃ p : Fin (Module.finrank ℂ E) → I × ℤ,
      Function.Injective p ∧ (∀ j, L ≤ (p j).2) ∧
        Function.Injective (LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2) := by
  let A := {p : I × ℤ // L ≤ p.2}
  let c : A → Module.Dual ℂ E := admissibleCoefficientMap H L
  have hcspan : Submodule.span ℂ (Set.range c) = ⊤ :=
    span_range_admissibleCoefficientMap_eq_top H L hL
  have hex := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range c)
  rw [hcspan, finrank_top, Subspace.dual_finrank_eq] at hex
  obtain ⟨f, hfmem, hfspan, hfind⟩ := hex
  choose q hq using fun j ↦ hfmem j
  refine ⟨fun j ↦ (q j).val, ?_, fun j ↦ (q j).property, ?_⟩
  · intro a b hab
    apply hfind.injective
    rw [← hq a, ← hq b, Subtype.ext hab]
  · intro F G hFG
    apply sub_eq_zero.mp
    have hselected : ∀ j, f j (F - G) = 0 := by
      intro j
      rw [← hq j]
      have hj := congrFun hFG j
      change familyCoefficientLinearMap H (q j).val.1 (q j).val.2 F =
        familyCoefficientLinearMap H (q j).val.1 (q j).val.2 G at hj
      change familyCoefficientLinearMap H (q j).val.1 (q j).val.2 (F - G) = 0
      rw [map_sub, hj, sub_self]
    apply eq_zero_of_forall_familyCoefficient_eq_zero H (F - G)
    intro i n
    have hmem : familyCoefficientLinearMap H i n ∈ Submodule.span ℂ (Set.range f) := by
      rw [hfspan]
      trivial
    change familyCoefficientLinearMap H i n (F - G) = 0
    refine Submodule.span_induction (p := fun K _ ↦ K (F - G) = 0) ?_ ?_ ?_ ?_ hmem
    · rintro K ⟨j, rfl⟩
      exact hselected j
    · simp
    · intro x y hx hy hx0 hy0
      simp [hx0, hy0]
    · intro a x hx hx0
      simp [hx0]

/-- The square coefficient minor attached to a basis and a list of coefficient positions. -/
@[expose]
def familyCoefficientMatrix (w : ℝ) (r : I → ℂ)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ) :
    Matrix (Fin (Module.finrank ℂ E)) (Fin (Module.finrank ℂ E)) ℂ :=
  fun j k ↦ familyCoefficient w r (b k) (p j).1 (p j).2

omit [FiniteDimensional ℂ E] in
/-- Entrywise evaluation of the selected coefficient matrix. -/
theorem familyCoefficientMatrix_apply (w : ℝ) (r : I → ℂ)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (j k : Fin (Module.finrank ℂ E)) :
    familyCoefficientMatrix w r b p j k = familyCoefficient w r (b k) (p j).1 (p j).2 :=
  rfl

omit [FiniteDimensional ℂ E] in
/-- An injective selected coefficient map gives a nonsingular square coefficient minor in every
basis of the family. -/
theorem familyCoefficientMatrix_det_ne_zero (H : FiniteCoefficientFamily w r E)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hp : Function.Injective
      (LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2)) :
    (familyCoefficientMatrix w r b p).det ≠ 0 := by
  have hmul : Function.Injective (familyCoefficientMatrix w r b p).mulVec := by
    intro x y hxy
    have hfamily : (∑ k, x k • b k : E) = ∑ k, y k • b k := by
      apply hp
      funext j
      have hj := congrFun hxy j
      simpa [familyCoefficientMatrix, Matrix.mulVec, dotProduct, map_sum, map_smul,
        smul_eq_mul, mul_comm] using hj
    apply b.equivFun.symm.injective
    simpa only [b.equivFun_symm_apply] using hfamily
  have hunit : IsUnit (familyCoefficientMatrix w r b p) :=
    Matrix.mulVec_injective_iff_isUnit.mp hmul
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero

/-- Reconstruction from the selected coefficient vector by the inverse coefficient matrix. -/
def reconstructFamilyMember (w : ℝ) (r : I → ℂ)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (v : Fin (Module.finrank ℂ E) → ℂ) : E :=
  ∑ k, ((familyCoefficientMatrix w r b p)⁻¹).mulVec v k • b k

omit [FiniteDimensional ℂ E] in
/-- Exact whole-function reconstruction: the inverse-matrix formula recovers the original
member of `E`, not merely its Laurent germ. -/
theorem reconstructFamilyMember_selectedCoefficients (H : FiniteCoefficientFamily w r E)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hp : Function.Injective
      (LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2)) (F : E) :
    reconstructFamilyMember w r b p (fun j ↦ familyCoefficient w r F (p j).1 (p j).2) = F := by
  let A := familyCoefficientMatrix w r b p
  have hdet : A.det ≠ 0 := familyCoefficientMatrix_det_ne_zero H b p hp
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hcoeff : (fun j ↦ familyCoefficient w r F (p j).1 (p j).2) =
      A.mulVec (b.repr F) := by
    funext j
    change familyCoefficientLinearMap H (p j).1 (p j).2 F = _
    rw [← b.sum_repr F, map_sum]
    simp [A, familyCoefficientMatrix, Matrix.mulVec, dotProduct, map_smul, mul_comm]
  rw [reconstructFamilyMember, hcoeff]
  have hinv : (A⁻¹).mulVec (A.mulVec (b.repr F)) = b.repr F := by
    rw [Matrix.mulVec_mulVec, A.nonsing_inv_mul hunit, Matrix.one_mulVec]
  rw [hinv, b.sum_repr]

/-- An explicit family-dependent upper end for a finite list of positions. -/
def selectedCoefficientUpperBound (L : ℤ) {D : ℕ} (p : Fin D → I × ℤ) : ℤ :=
  L + (∑ j, Int.natAbs ((p j).2 - L) : ℕ)

theorem selectedCoefficient_exponent_le_upperBound (L : ℤ) {D : ℕ}
    (p : Fin D → I × ℤ) (j : Fin D) :
    (p j).2 ≤ selectedCoefficientUpperBound L p := by
  by_cases hp : L ≤ (p j).2
  · have hle : Int.natAbs ((p j).2 - L) ≤ ∑ k, Int.natAbs ((p k).2 - L) :=
      Finset.single_le_sum (f := fun k ↦ Int.natAbs ((p k).2 - L))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have hnonneg : 0 ≤ (p j).2 - L := sub_nonneg.mpr hp
    have habs : (Int.natAbs ((p j).2 - L) : ℤ) = (p j).2 - L := by
      simp [Int.natAbs_of_nonneg hnonneg]
    have _hle' : (Int.natAbs ((p j).2 - L) : ℤ) ≤
        (∑ k, Int.natAbs ((p k).2 - L) : ℕ) := by exact_mod_cast hle
    simp only [selectedCoefficientUpperBound]
    omega
  · have hLU : L ≤ selectedCoefficientUpperBound L p := by
      have hsum : (0 : ℤ) ≤ (∑ k, Int.natAbs ((p k).2 - L) : ℕ) := by positivity
      simpa only [selectedCoefficientUpperBound, le_add_iff_nonneg_right] using hsum
    exact (le_of_not_ge hp).trans hLU

/-- Coordinate-exponent pairs in the complete finite coefficient window `[L, U]`. -/
abbrev finiteCoefficientWindow (I : Type*) (L U : ℤ) :=
  {p : I × ℤ // L ≤ p.2 ∧ p.2 ≤ U}

/-- The complete finite-window coefficient key of a family member. -/
def familyCoefficientWindowLinearMap (H : FiniteCoefficientFamily w r E) (L U : ℤ) :
    E →ₗ[ℂ] finiteCoefficientWindow I L U → ℂ :=
  LinearMap.pi fun p ↦ familyCoefficientLinearMap H p.val.1 p.val.2

omit [FiniteDimensional ℂ E] in
@[simp]
theorem familyCoefficientWindowLinearMap_apply (H : FiniteCoefficientFamily w r E)
    (L U : ℤ) (F : E) (p : finiteCoefficientWindow I L U) :
    familyCoefficientWindowLinearMap H L U F p = familyCoefficient w r F p.val.1 p.val.2 := by
  simp [familyCoefficientWindowLinearMap]

omit [FiniteDimensional ℂ E] in
/-- If a selected separating minor lies in `[L, U]`, then the full coefficient key on that
window is injective. -/
theorem familyCoefficientWindowLinearMap_injective (H : FiniteCoefficientFamily w r E)
    (L U : ℤ) (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hpBounds : ∀ j, L ≤ (p j).2 ∧ (p j).2 ≤ U)
    (hp : Function.Injective
      (LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2)) :
    Function.Injective (familyCoefficientWindowLinearMap H L U) := by
  intro F G hFG
  apply hp
  funext j
  have hj := congrFun hFG ⟨p j, hpBounds j⟩
  change familyCoefficientLinearMap H (p j).1 (p j).2 F =
    familyCoefficientLinearMap H (p j).1 (p j).2 G at hj
  exact hj

omit [FiniteDimensional ℂ E] in
/-- Reconstruct a family member from a full window by reading the selected nonsingular minor. -/
def reconstructFamilyMemberFromWindow (w : ℝ) (r : I → ℂ)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (L U : ℤ) (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hpBounds : ∀ j, L ≤ (p j).2 ∧ (p j).2 ≤ U)
    (v : finiteCoefficientWindow I L U → ℂ) : E :=
  reconstructFamilyMember w r b p fun j ↦ v ⟨p j, hpBounds j⟩

omit [FiniteDimensional ℂ E] in
/-- Reconstruction from the complete coefficient key recovers the original family member. -/
theorem reconstructFamilyMemberFromWindow_coefficients (H : FiniteCoefficientFamily w r E)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (L U : ℤ) (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hpBounds : ∀ j, L ≤ (p j).2 ∧ (p j).2 ≤ U)
    (hp : Function.Injective
      (LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2)) (F : E) :
    reconstructFamilyMemberFromWindow w r b L U p hpBounds
      (familyCoefficientWindowLinearMap H L U F) = F := by
  exact reconstructFamilyMember_selectedCoefficients H b p hp F

omit [FiniteDimensional ℂ E] in
/-- On the image of the complete finite-window key, reconstruction is also a right inverse.
No realizability claim is made for arbitrary redundant window data. -/
theorem familyCoefficientWindow_reconstruct_of_mem_range (H : FiniteCoefficientFamily w r E)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (L U : ℤ) (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hpBounds : ∀ j, L ≤ (p j).2 ∧ (p j).2 ≤ U)
    (hp : Function.Injective
      (LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2))
    (v : finiteCoefficientWindow I L U → ℂ)
    (hv : v ∈ Set.range (familyCoefficientWindowLinearMap H L U)) :
    familyCoefficientWindowLinearMap H L U
      (reconstructFamilyMemberFromWindow w r b L U p hpBounds v) = v := by
  obtain ⟨F, rfl⟩ := hv
  rw [reconstructFamilyMemberFromWindow_coefficients H b L U p hpBounds hp F]

omit [FiniteDimensional ℂ E] in
/-- The selected coefficient and inverse-matrix reconstruction maps are mutual inverses. -/
theorem selectedCoefficients_reconstructFamilyMember (H : FiniteCoefficientFamily w r E)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (p : Fin (Module.finrank ℂ E) → I × ℤ)
    (hp : Function.Injective
      (LinearMap.pi fun j ↦ familyCoefficientLinearMap H (p j).1 (p j).2))
    (v : Fin (Module.finrank ℂ E) → ℂ) :
    (fun j ↦ familyCoefficient w r (reconstructFamilyMember w r b p v) (p j).1 (p j).2) = v := by
  let A := familyCoefficientMatrix w r b p
  have hdet : A.det ≠ 0 := familyCoefficientMatrix_det_ne_zero H b p hp
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
  have hmatrix : A.mulVec ((A⁻¹).mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, A.mul_nonsing_inv hunit, Matrix.one_mulVec]
  funext j
  have hj := congrFun hmatrix j
  change familyCoefficientLinearMap H (p j).1 (p j).2
    (reconstructFamilyMember w r b p v) = v j
  rw [reconstructFamilyMember, map_sum]
  simpa [A, familyCoefficientMatrix, Matrix.mulVec, dotProduct, map_smul, mul_comm] using hj

omit [FiniteDimensional ℂ E] in
/-- Complete finite-window reconstruction package, including dimension zero and empty coordinate
types.  The lower and upper bounds are derived from the family. -/
theorem exists_finite_familyCoefficient_reconstruction [Finite I]
    (H : FiniteCoefficientFamily w r E)
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) :
    ∃ (L U : ℤ) (p : Fin (Module.finrank ℂ E) → I × ℤ),
      L ≤ 0 ∧ L ≤ U ∧
      (∀ (F : E) (i : I) (n : ℤ), n < L → familyCoefficient w r F i n = 0) ∧
      Function.Injective p ∧ (∀ j, L ≤ (p j).2 ∧ (p j).2 ≤ U) ∧
      Function.Injective (familyCoefficientWindowLinearMap H L U) ∧
      (familyCoefficientMatrix w r b p).det ≠ 0 ∧
      (∀ F : E,
        reconstructFamilyMember w r b p (fun j ↦ familyCoefficient w r F (p j).1 (p j).2) = F) ∧
      (∀ v : Fin (Module.finrank ℂ E) → ℂ,
        (fun j ↦
          familyCoefficient w r (reconstructFamilyMember w r b p v) (p j).1 (p j).2) = v) := by
  let _ : FiniteDimensional ℂ E := b.finiteDimensional_of_finite
  obtain ⟨L, hL0, hL⟩ := exists_common_familyCoefficient_lowerBound H
  obtain ⟨p, hp, hpL, hpinj⟩ := exists_injective_familyCoefficient_positions H L hL
  let U := selectedCoefficientUpperBound L p
  have hpBounds : ∀ j, L ≤ (p j).2 ∧ (p j).2 ≤ U := fun j ↦
    ⟨hpL j, selectedCoefficient_exponent_le_upperBound L p j⟩
  refine ⟨L, U, p, hL0, ?_, hL, hp, hpBounds,
    familyCoefficientWindowLinearMap_injective H L U p hpBounds hpinj,
    familyCoefficientMatrix_det_ne_zero H b p hpinj, ?_, ?_⟩
  · simp only [U, selectedCoefficientUpperBound, le_add_iff_nonneg_right]
    exact_mod_cast Nat.zero_le (∑ j, Int.natAbs ((p j).2 - L))
  · exact fun F ↦ reconstructFamilyMember_selectedCoefficients H b p hpinj F
  · exact fun v ↦ selectedCoefficients_reconstructFamilyMember H b p hpinj v

end FiniteDimensional

end TauCeti.UpperHalfPlane
