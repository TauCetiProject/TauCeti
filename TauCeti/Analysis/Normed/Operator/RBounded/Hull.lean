/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LocallyConvex.Bipolar
public import TauCeti.Analysis.Normed.Operator.RBounded.Basic

/-!
# Pointwise hulls of operator families

Let `ν` be a field-symmetric coefficient law with a finite scalar moment of order `p ≥ 1`, such
as uniform signs or phases at every such `p`, or a standard Gaussian law at finite `p`. If every
operator of a family `T` maps each vector `x` into the closed absolutely convex hull of the
values `G x`, `G ∈ S`, then `T` has at most the bound of `S` in the finite tests with output
moment `p` and arbitrary input moment `q`. Consequently, passing to the convex hull, the
absolutely convex hull or the closed absolutely convex hull of a family does not change its
bound. By Hahn–Banach, the hull condition follows from the scalar test
`‖f (F x)‖ ≤ sup_{G ∈ S} ‖f (G x)‖` for all continuous linear functionals `f`.

The main statements are:

* `TauCeti.RBounded.familyBound_le_of_forall_mem_closedAbsConvexHull`: the pointwise hull
  estimate.
* `TauCeti.RBounded.familyBound_closedAbsConvexHull`,
  `TauCeti.RBounded.familyBound_absConvexHull` and `TauCeti.RBounded.familyBound_convexHull`:
  invariance of the bound under the three hulls.
* `TauCeti.RBounded.familyBound_le_of_forall_enorm_apply_le`: the scalar test.

The proof replaces the entries of a finite test one at a time: for the other entries fixed, the
admissible values of one entry form a closed absolutely convex set, because the random norm is
convex, continuous by the finite scalar moment, and invariant under multiplying one entry by a
scalar of norm one. The same coordinatewise argument gives the finite complex phase case
`TauCeti.radBound_of_closedAbsConvexHull_image`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.1.b, Propositions 8.1.21–8.1.22, pp. 180–182.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal ComplexOrder

namespace TauCeti.RBounded

variable {𝕜 : Type*} [RCLike 𝕜]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {ν : Measure 𝕜} [IsProbabilityMeasure ν] {p q : ℝ≥0∞}

omit [IsProbabilityMeasure ν] in
/-- For `1 ≤ p`, the vectors that can replace the `j`-th entry of a tuple without pushing its
random norm above `M` form a convex set. -/
private theorem convex_setOf_lawNorm_update_le (hp : 1 ≤ p) {k : ℕ} (y : Fin k → Y)
    (j : Fin k) (M : ℝ≥0∞) : Convex 𝕜 {z : Y | lawNorm ν p (Function.update y j z) ≤ M} := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  obtain ⟨α, hα, rfl⟩ := RCLike.nonneg_iff_exists_ofReal.mp ha
  obtain ⟨β, hβ, rfl⟩ := RCLike.nonneg_iff_exists_ofReal.mp hb
  have hαβ : α + β = 1 := by exact_mod_cast hab
  -- A convex combination in the `j`-th entry is a convex combination of the whole tuples.
  have hupd : Function.update y j ((α : 𝕜) • z₁ + (β : 𝕜) • z₂) =
      (α : 𝕜) • Function.update y j z₁ + (β : 𝕜) • Function.update y j z₂ := by
    ext i
    rcases eq_or_ne i j with rfl | hi
    · simp
    · simp [Function.update_of_ne hi, ← add_smul, ← RCLike.ofReal_add, hαβ]
  have hnorm : ‖(α : 𝕜)‖ₑ + ‖(β : 𝕜)‖ₑ = 1 := by
    rw [← ofReal_norm, ← ofReal_norm, RCLike.norm_of_nonneg hα,
      RCLike.norm_of_nonneg hβ, ← ENNReal.ofReal_add hα hβ, hαβ, ENNReal.ofReal_one]
  calc lawNorm ν p (Function.update y j ((α : 𝕜) • z₁ + (β : 𝕜) • z₂))
      ≤ ‖(α : 𝕜)‖ₑ * lawNorm ν p (Function.update y j z₁) +
          ‖(β : 𝕜)‖ₑ * lawNorm ν p (Function.update y j z₂) := by
        rw [hupd, ← lawNorm_smul, ← lawNorm_smul]
        exact lawNorm_add_le hp _ _
    _ ≤ ‖(α : 𝕜)‖ₑ * M + ‖(β : 𝕜)‖ₑ * M := by gcongr <;> assumption
    _ = M := by rw [← add_mul, hnorm, one_mul]

/-- For a field-symmetric law and `1 ≤ p`, the vectors that can replace the `j`-th entry of a
tuple without pushing its random norm above `M` form an absolutely convex set. -/
private theorem absConvex_setOf_lawNorm_update_le (hs : SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p)
    {k : ℕ} (y : Fin k → Y) (j : Fin k) (M : ℝ≥0∞) :
    AbsConvex 𝕜 {z : Y | lawNorm ν p (Function.update y j z) ≤ M} := by
  have hconv := convex_setOf_lawNorm_update_le (ν := ν) hp y j M
  refine ⟨fun c hc ↦ ?_, hconv⟩
  rintro _ ⟨z, hz, rfl⟩
  -- Multiplying the `j`-th entry by a scalar of norm one does not change the random norm.
  have hunit (u : 𝕜) (hu : ‖u‖ = 1) :
      lawNorm ν p (Function.update y j (u • z)) ≤ M := by
    have h := lawNorm_unit_smul hs (p := p) (Function.update (fun _ ↦ (1 : 𝕜)) j u)
      (fun i ↦ by rcases eq_or_ne i j with rfl | hi <;> simp [*]) (Function.update y j z)
    have heq : (fun i ↦ Function.update (fun _ ↦ (1 : 𝕜)) j u i • Function.update y j z i) =
        Function.update y j (u • z) := by
      ext i
      rcases eq_or_ne i j with rfl | hi <;> simp [*]
    rw [← heq, h]
    exact hz
  -- Write `c = ‖c‖ * u` and `c • z` as a convex combination of `u • z` and `(-u) • z`.
  obtain ⟨u, hu, hcu⟩ : ∃ u : 𝕜, ‖u‖ = 1 ∧ c = (‖c‖ : 𝕜) * u := by
    rcases eq_or_ne c 0 with rfl | hc0
    · exact ⟨1, norm_one, by simp⟩
    · refine ⟨c / (‖c‖ : 𝕜), by simp [norm_div, hc0], ?_⟩
      have : (‖c‖ : 𝕜) ≠ 0 := by simpa using hc0
      field_simp
  have hmem := hconv (hunit u hu) (hunit (-u) (by rwa [norm_neg]))
    (RCLike.ofReal_nonneg.2 (by linarith [norm_nonneg c] : (0 : ℝ) ≤ (1 + ‖c‖) / 2))
    (RCLike.ofReal_nonneg.2 (by linarith : (0 : ℝ) ≤ (1 - ‖c‖) / 2))
    (by push_cast; ring)
  convert hmem using 1
  rw [smul_smul, smul_smul, ← add_smul]
  refine congrArg (· • z) ?_
  push_cast
  linear_combination hcu

/-- With a finite scalar moment of order `p ≥ 1`, the admissible values of the `j`-th entry of
a tuple form a closed set. -/
private theorem isClosed_setOf_lawNorm_update_le (hν : MemLp id p ν) (hp : 1 ≤ p) {k : ℕ}
    (y : Fin k → Y) (j : Fin k) (M : ℝ≥0∞) :
    IsClosed {z : Y | lawNorm ν p (Function.update y j z) ≤ M} :=
  isClosed_le ((hν.continuous_lawNorm hp).comp (continuous_const.update j continuous_id))
    continuous_const

/-- **Pointwise hull estimate.** Let `ν` be a field-symmetric law with finite scalar moment of
order `p ≥ 1`. If every operator in `T` maps each vector `x` into the closed absolutely convex
hull of `{G x | G ∈ S}`, then `T` has at most the bound of `S`, for every input moment `q`. -/
theorem familyBound_le_of_forall_mem_closedAbsConvexHull (hs : SymmetricLaw 𝕜 id ν)
    (hν : MemLp id p ν) (hp : 1 ≤ p) {S T : Set (X →L[𝕜] Y)}
    (hT : ∀ F ∈ T, ∀ x, F x ∈ closedAbsConvexHull 𝕜 ((fun G : X →L[𝕜] Y ↦ G x) '' S)) :
    familyBound ν p q T ≤ familyBound ν p q S := by
  rcases eq_or_ne (familyBound ν p q S) ∞ with hC | hC
  · exact hC ▸ le_top
  rw [familyBound_def (S := T)]
  refine iSup_le fun k ↦ iSup_le fun F ↦ iSup_le fun hF ↦ iSup_le fun x ↦ ?_
  rcases eq_or_ne (lawNorm ν q x) ∞ with hx | hx
  · simp [hx]
  refine ENNReal.div_le_of_le_mul ?_
  -- Replace the entries in `s` by points of the hulls, one entry at a time.
  suffices key : ∀ (s : Finset (Fin k)) (y : Fin k → Y),
      (∀ i ∈ s, y i ∈ closedAbsConvexHull 𝕜 ((fun G : X →L[𝕜] Y ↦ G (x i)) '' S)) →
      (∀ i ∉ s, y i ∈ (fun G : X →L[𝕜] Y ↦ G (x i)) '' S) →
      lawNorm ν p y ≤ familyBound ν p q S * lawNorm ν q x from
    key Finset.univ _ (fun i _ ↦ hT _ (hF i) (x i)) (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro y _ hy
    choose U hU hUy using fun i ↦ hy i (Finset.notMem_empty i)
    rw [← funext hUy]
    exact lawNorm_le_familyBound_mul hC hU hx
  | insert j s hj ih =>
    intro y hH hA
    have hsub : (fun G : X →L[𝕜] Y ↦ G (x j)) '' S ⊆
        {z | lawNorm ν p (Function.update y j z) ≤ familyBound ν p q S * lawNorm ν q x} := by
      intro z hz
      refine ih _ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
        exact hH i (Finset.mem_insert_of_mem hi)
      · rcases eq_or_ne i j with rfl | hij
        · simpa using hz
        · rw [Function.update_of_ne hij]
          exact hA i (by simp [hij, hi])
    simpa using closedAbsConvexHull_min hsub (absConvex_setOf_lawNorm_update_le hs hp y j _)
      (isClosed_setOf_lawNorm_update_le hν hp y j _) (hH j (Finset.mem_insert_self j s))

/-- Passing to the closed absolutely convex hull does not change the bound of a family, for a
field-symmetric law with finite scalar moment of order `p ≥ 1`. -/
theorem familyBound_closedAbsConvexHull (hs : SymmetricLaw 𝕜 id ν) (hν : MemLp id p ν)
    (hp : 1 ≤ p) (S : Set (X →L[𝕜] Y)) :
    familyBound ν p q (closedAbsConvexHull 𝕜 S) = familyBound ν p q S := by
  refine le_antisymm (familyBound_le_of_forall_mem_closedAbsConvexHull hs hν hp fun F hF x ↦ ?_)
    (familyBound_mono subset_closedAbsConvexHull)
  -- Evaluation at `x` maps the hull of `S` into the hull of the values.
  have hsub : closedAbsConvexHull 𝕜 S ⊆
      (fun G : X →L[𝕜] Y ↦ G x) ⁻¹' closedAbsConvexHull 𝕜 ((fun G : X →L[𝕜] Y ↦ G x) '' S) := by
    refine closedAbsConvexHull_min (fun G hG ↦ subset_closedAbsConvexHull ⟨G, hG, rfl⟩)
      ⟨fun c hc ↦ ?_, absConvex_convexClosedHull.2.linear_preimage
        (ContinuousLinearMap.apply 𝕜 Y x).toLinearMap⟩
      (isClosed_closedAbsConvexHull.preimage (continuous_eval_const x))
    rintro _ ⟨G, hG, rfl⟩
    exact absConvex_convexClosedHull.1 c hc (smul_mem_smul_set hG)
  exact hsub hF

/-- Passing to the absolutely convex hull does not change the bound of a family, for a
field-symmetric law with finite scalar moment of order `p ≥ 1`. -/
theorem familyBound_absConvexHull (hs : SymmetricLaw 𝕜 id ν) (hν : MemLp id p ν) (hp : 1 ≤ p)
    (S : Set (X →L[𝕜] Y)) :
    familyBound ν p q (absConvexHull 𝕜 S) = familyBound ν p q S :=
  le_antisymm
    ((familyBound_mono absConvexHull_subset_closedAbsConvexHull).trans_eq
      (familyBound_closedAbsConvexHull hs hν hp S))
    (familyBound_mono subset_absConvexHull)

/-- Passing to the convex hull does not change the bound of a family, for a field-symmetric law
with finite scalar moment of order `p ≥ 1`. -/
theorem familyBound_convexHull (hs : SymmetricLaw 𝕜 id ν) (hν : MemLp id p ν) (hp : 1 ≤ p)
    (S : Set (X →L[𝕜] Y)) :
    familyBound ν p q (convexHull 𝕜 S) = familyBound ν p q S :=
  le_antisymm
    ((familyBound_mono (convexHull_min subset_absConvexHull convex_absConvexHull)).trans_eq
      (familyBound_absConvexHull hs hν hp S))
    (familyBound_mono (subset_convexHull 𝕜 S))

/-- **Scalar test.** Let `ν` be a field-symmetric law with finite scalar moment of order
`p ≥ 1`. If for every operator `F` in `T`, vector `x` and continuous linear functional `f`,
`‖f (F x)‖ₑ` is at most the supremum of `‖f (G x)‖ₑ` over `G ∈ S`, then `T` has at most the bound
of `S`, for every input moment `q`. -/
theorem familyBound_le_of_forall_enorm_apply_le (hs : SymmetricLaw 𝕜 id ν) (hν : MemLp id p ν)
    (hp : 1 ≤ p) {S T : Set (X →L[𝕜] Y)}
    (hT : ∀ F ∈ T, ∀ x (f : StrongDual 𝕜 Y), ‖f (F x)‖ₑ ≤ ⨆ G ∈ S, ‖f (G x)‖ₑ) :
    familyBound ν p q T ≤ familyBound ν p q S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · -- Over the empty family every operator of `T` vanishes, by Hahn–Banach.
    refine familyBound_le_of_forall fun k F hF x ↦ ?_
    have hF0 (i : Fin k) : F i (x i) = 0 :=
      SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := 𝕜) fun f ↦ by
        simpa using hT _ (hF i) (x i) f
    rw [show (fun i ↦ F i (x i)) = 0 from funext hF0, lawNorm_zero]
    exact zero_le
  refine familyBound_le_of_forall_mem_closedAbsConvexHull hs hν hp fun F hF x ↦ ?_
  -- Test membership in the closed absolutely convex hull by the polar, over the reals.
  let : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ 𝕜 Y
  have : IsScalarTower ℝ 𝕜 Y := .restrictScalars ℝ 𝕜 Y
  rw [StrongDual.mem_closedAbsConvexHull_iff (hne.image _)]
  intro f hf
  rw [StrongDual.mem_polar_iff] at hf
  have hle : ⨆ G ∈ S, ‖f (G x)‖ₑ ≤ 1 := iSup₂_le fun G hG ↦ by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hf _ ⟨G, hG, rfl⟩)
  have h := (hT F hF x f).trans hle
  rwa [← ofReal_norm, ENNReal.ofReal_le_one] at h

end TauCeti.RBounded
