/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
import TauCeti.Analysis.LocallyConvex.Bipolar
import TauCeti.Analysis.Normed.Operator.RBounded.Algebra
import TauCeti.Probability.RandomSums.Norm.Semicontinuity

/-!
# Hulls of operator families

Passing from a family `S` of operators `X →L[𝕜] Y` to a hull does not change its bound
`TauCeti.RBounded.familyBound ν p q S`, for an output moment `1 ≤ p` and any input moment `q`.

* `TauCeti.RBounded.familyBound_le_of_forall_mem_closedAbsConvexHull`: if, for every input `x`,
  each `F x` with `F ∈ T` lies in the closed absolutely convex hull of `insert 0 {G x | G ∈ S}`,
  then `T` has bound at most that of `S`. The coefficient law must be a field-symmetric
  probability law, such as the law of uniform signs or phases or a standard Gaussian law.
* `TauCeti.RBounded.familyBound_le_of_forall_enorm_apply_le`: the same conclusion from the
  scalar test `‖f (F x)‖ₑ ≤ ⨆ G ∈ S, ‖f (G x)‖ₑ` for every continuous linear functional `f`,
  which is equivalent to the hull condition by the bipolar theorem
  (`StrongDual.mem_closedAbsConvexHull_insert_zero_iff`).
  `TauCeti.RBounded.familyBound_le_of_forall_norm_apply_le` states the test in terms of bounds:
  every bound for the numbers `‖f (G x)‖`, `G ∈ S`, is one for the numbers `‖f (F x)‖`, `F ∈ T`.
* `TauCeti.RBounded.familyBound_balancedHull` and `TauCeti.RBounded.familyBound_absConvexHull`:
  adjoining all multiples of the operators by scalars of norm at most one, or passing to the
  absolutely convex hull, does not change the bound of a field-symmetric law. In particular,
  replacing each operator by such a multiple cannot increase the bound.
* `TauCeti.RBounded.familyBound_convexHull`: passing to the convex hull does not change the bound,
  for every coefficient law.
* `TauCeti.RBounded.familyBound_setOf_egauge_le`: if `S` is balanced and has finite bound, then the
  operators of extended gauge at most `M < ∞` with respect to `S` have bound at most `M` times that
  of `S`, for every coefficient law and pair of moments and over every densely normed field.
* `TauCeti.RBounded.familyBound_setOf_egauge_absConvexHull_le`: if `S` has finite bound, then the
  operators of extended gauge at most `M < ∞` with respect to the absolutely convex hull of `S`
  have bound at most `M` times that of `S`, for a field-symmetric probability law.

The hull may be taken separately at each input: the absolutely convex combinations approximating
`F x` can depend on `x`. Fix a finite test and all but one entry of the tuple of outputs. The
values of that entry for which the random norm is at most a given bound form a closed set, by
lower semicontinuity of the random norm, a convex set, by the triangle inequality, and a balanced
set, by the contraction principle for field-symmetric laws. Replacing the entries one at a time
by operators of `S` then reduces each test for `T` to tests for `S`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.1.b, Propositions 8.1.21–8.1.22, pp. 180–182.
* The coordinatewise hull argument follows the uniform phase version
  `TauCeti.radBound_of_closedAbsConvexHull_image`.
-/

public noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal NNReal ComplexOrder Pointwise

namespace TauCeti.RBounded

section DenselyNormedField

variable {𝕜 : Type*} [DenselyNormedField 𝕜] [MeasurableSpace 𝕜]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {ν : Measure 𝕜} {p q : ℝ≥0∞} {S : Set (X →L[𝕜] Y)}

/-- Let `S` be a balanced family with finite bound. The operators whose extended gauge with respect
to `S` is at most `M` have bound at most `M` times that of `S`, for every coefficient law and pair
of moments. The infimum defining the gauge need not be attained. -/
theorem familyBound_setOf_egauge_le (hS : Balanced 𝕜 S) (hfin : familyBound ν p q S ≠ ∞)
    (M : ℝ≥0) : familyBound ν p q {T | egauge 𝕜 S T ≤ M} ≤ M * familyBound ν p q S := by
  -- For `M < r` these operators lie in a dilate of `S` by a scalar of norm between `M` and `r`.
  have key (r : ℝ≥0) (hr : M < r) :
      familyBound ν p q {T | egauge 𝕜 S T ≤ M} ≤ r * familyBound ν p q S := by
    obtain ⟨c, hMc, hcr⟩ := NormedField.exists_lt_nnNorm_lt 𝕜 hr
    have hsub : {T | egauge 𝕜 S T ≤ M} ⊆ c • S := fun T (hT : egauge 𝕜 S T ≤ M) ↦
      mem_smul_of_egauge_lt hS (hT.trans_lt (by exact_mod_cast hMc))
    refine (familyBound_mono hsub).trans ?_
    rw [familyBound_smul]
    gcongr
    exact_mod_cast hcr.le
  have hlim : Tendsto (fun r : ℝ≥0 ↦ (r : ℝ≥0∞) * familyBound ν p q S) (𝓝[>] M)
      (𝓝 (M * familyBound ν p q S)) :=
    (((ENNReal.continuous_mul_const hfin).comp ENNReal.continuous_coe).tendsto M).mono_left
      nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono key)

end DenselyNormedField

variable {𝕜 : Type*} [RCLike 𝕜]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {ν : Measure 𝕜} {p q : ℝ≥0∞} {S T : Set (X →L[𝕜] Y)}

/-- The values of one entry of a tuple for which the random norm stays below `M` form a convex
set, for `1 ≤ p`. -/
private theorem convex_setOf_lawNorm_update_le (hp : 1 ≤ p) {k : ℕ} (y : Fin k → Y)
    (j : Fin k) (M : ℝ≥0∞) : Convex 𝕜 {z : Y | lawNorm ν p (Function.update y j z) ≤ M} := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  -- A convex combination in the `j`-th entry is the same convex combination of whole tuples.
  have hdecomp : Function.update y j (a • z₁ + b • z₂) =
      a • Function.update y j z₁ + b • Function.update y j z₂ := by
    rw [← Function.update_smul, ← Function.update_smul, ← Function.update_add, ← add_smul, hab,
      one_smul]
  simp only [mem_ofPred_eq, hdecomp] at hz₁ hz₂ ⊢
  exact convex_setOf_lawNorm_le hp M hz₁ hz₂ ha hb hab

/-- For a field-symmetric probability law and `1 ≤ p`, the values of one entry of a tuple for
which the random norm stays below `M` form a balanced set. -/
private theorem balanced_setOf_lawNorm_update_le [IsProbabilityMeasure ν]
    (hν : SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p) {k : ℕ} (y : Fin k → Y) (j : Fin k) (M : ℝ≥0∞) :
    Balanced 𝕜 {z : Y | lawNorm ν p (Function.update y j z) ≤ M} := by
  refine balanced_iff_smul_mem.2 fun c hc z hz ↦ ?_
  -- Scaling the `j`-th entry by `c` scales the tuple by the coefficients `update 1 j c`.
  have heq : Function.update y j (c • z) =
      Function.update (1 : Fin k → 𝕜) j c • Function.update y j z := by
    funext i
    simpa using
      (Function.apply_update₂ (fun _ (a : 𝕜) (b : Y) ↦ a • b) (1 : Fin k → 𝕜) y j c z i).symm
  have hcoef (i : Fin k) : ‖Function.update (1 : Fin k → 𝕜) j c i‖ ≤ (1 : ℝ≥0) :=
    (Function.forall_update_iff (1 : Fin k → 𝕜) fun _ (a : 𝕜) ↦ ‖a‖ ≤ (1 : ℝ≥0)).2
      ⟨by simpa using hc, fun _ _ ↦ by simp⟩ i
  simp only [mem_ofPred_eq] at hz ⊢
  rw [heq]
  exact (lawNorm_smul_le_of_forall_norm_le hν hp hcoef _).trans (by simpa using hz)

/-- The values of one entry of a tuple for which the random norm stays below `M` form a closed
set. -/
private theorem isClosed_setOf_lawNorm_update_le {k : ℕ} (y : Fin k → Y) (j : Fin k)
    (M : ℝ≥0∞) : IsClosed {z : Y | lawNorm ν p (Function.update y j z) ≤ M} :=
  (lowerSemicontinuous_iff_isClosed_preimage.1 (lowerSemicontinuous_lawNorm ν p) M).preimage
    (continuous_const.update j continuous_id)

/-- The core of the hull estimates: suppose that for every finite test and every entry `j`, each
value `F x` of an operator of `T` satisfies every bound on the random norm, with the other entries
fixed, that all the values `G x` with `G ∈ S` satisfy. Then `T` has bound at most that of `S`. -/
private theorem familyBound_le_of_forall_lawNorm_update_le
    (hT : ∀ F ∈ T, ∀ (x : X) (k : ℕ) (y : Fin k → Y) (j : Fin k) (M : ℝ≥0∞),
      (∀ G ∈ S, lawNorm ν p (Function.update y j (G x)) ≤ M) →
        lawNorm ν p (Function.update y j (F x)) ≤ M) :
    familyBound ν p q T ≤ familyBound ν p q S := by
  classical
  rw [familyBound_def]
  refine iSup_le fun k ↦ iSup_le fun F ↦ iSup_le fun hF ↦ iSup_le fun x ↦ ?_
  -- The largest output norm of a test of `S` at the inputs `x`.
  set R := ⨆ (G : Fin k → X →L[𝕜] Y) (_ : ∀ i, G i ∈ S), lawNorm ν p (fun i ↦ G i (x i))
  -- Replace the entries indexed by `s` one at a time by values of operators of `S`.
  have key (s : Finset (Fin k)) : ∀ y : Fin k → Y, (∀ i ∈ s, ∃ F' ∈ T, y i = F' (x i)) →
      (∀ i ∉ s, ∃ G ∈ S, y i = G (x i)) → lawNorm ν p y ≤ R := by
    induction s using Finset.induction_on with
    | empty =>
      intro y _ hS
      choose G hG hy using fun i ↦ hS i (Finset.notMem_empty i)
      rw [funext hy]
      exact le_iSup₂ (f := fun (G : Fin k → X →L[𝕜] Y) (_ : ∀ i, G i ∈ S) ↦
        lawNorm ν p (fun i ↦ G i (x i))) G hG
    | insert a s ha ih =>
      intro y hT' hS
      obtain ⟨F', hF', hya⟩ := hT' a (Finset.mem_insert_self a s)
      rw [← Function.update_eq_self a y, hya]
      refine hT F' hF' (x a) k y a R fun G hG ↦ ih _ (fun i hi ↦ ?_) fun i hi ↦ ?_
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
        exact hT' i (Finset.mem_insert_of_mem hi)
      · rcases eq_or_ne i a with rfl | hia
        · exact ⟨G, hG, Function.update_self ..⟩
        · rw [Function.update_of_ne hia]
          exact hS i (by simp [hia, hi])
  have hout := key Finset.univ (fun i ↦ F i (x i)) (fun i _ ↦ ⟨F i, hF i, rfl⟩) (by simp)
  refine (ENNReal.div_le_div_right hout _).trans ?_
  rw [ENNReal.iSup_div]
  refine iSup_le fun G ↦ ?_
  rw [ENNReal.iSup_div]
  exact iSup_le fun hG ↦ div_le_familyBound hG x

/-- **Pointwise hull invariance.** For a field-symmetric probability law `ν` and `1 ≤ p`, if for
every input `x` each `F x` with `F ∈ T` lies in the closed absolutely convex hull of
`insert 0 {G x | G ∈ S}`, then the bound of `T` is at most that of `S`. The input moment `q` is
arbitrary, and the hull may be taken separately at each input. -/
theorem familyBound_le_of_forall_mem_closedAbsConvexHull [IsProbabilityMeasure ν]
    (hν : SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p)
    (hT : ∀ F ∈ T, ∀ x, F x ∈ closedAbsConvexHull 𝕜 (insert 0 ((fun G ↦ G x) '' S))) :
    familyBound ν p q T ≤ familyBound ν p q S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · -- Every operator of `T` vanishes, so every test of `T` has output zero.
    refine familyBound_le_of_forall fun k F hF x ↦ ?_
    have hsub : closedAbsConvexHull 𝕜 ({0} : Set Y) ⊆ {0} :=
      closedAbsConvexHull_min subset_rfl ⟨balanced_zero, convex_singleton 0⟩ isClosed_singleton
    have h0 : (fun i ↦ F i (x i)) = 0 :=
      funext fun i ↦ hsub (by simpa using hT (F i) (hF i) (x i))
    rw [h0, lawNorm_zero]
    exact zero_le
  refine familyBound_le_of_forall_lawNorm_update_le fun F hF x k y j M hM ↦ ?_
  have hsub : (fun G ↦ G x) '' S ⊆ {z : Y | lawNorm ν p (Function.update y j z) ≤ M} := by
    rintro _ ⟨G, hG, rfl⟩
    exact hM G hG
  have habs : AbsConvex 𝕜 {z : Y | lawNorm ν p (Function.update y j z) ≤ M} :=
    ⟨balanced_setOf_lawNorm_update_le hν hp y j M, convex_setOf_lawNorm_update_le hp y j M⟩
  have hzero : insert 0 ((fun G ↦ G x) '' S) ⊆
      {z : Y | lawNorm ν p (Function.update y j z) ≤ M} :=
    insert_subset (habs.1.zero_mem ((hS.image _).mono hsub)) hsub
  exact closedAbsConvexHull_min hzero habs (isClosed_setOf_lawNorm_update_le y j M) (hT F hF x)

/-- **Scalar test.** For a field-symmetric probability law `ν` and `1 ≤ p`, if every continuous
linear functional `f` satisfies `‖f (F x)‖ₑ ≤ ⨆ G ∈ S, ‖f (G x)‖ₑ` for all `F ∈ T` and all inputs
`x`, then the bound of `T` is at most that of `S`. -/
theorem familyBound_le_of_forall_enorm_apply_le [IsProbabilityMeasure ν]
    (hν : SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p)
    (hT : ∀ F ∈ T, ∀ x (f : StrongDual 𝕜 Y), ‖f (F x)‖ₑ ≤ ⨆ G ∈ S, ‖f (G x)‖ₑ) :
    familyBound ν p q T ≤ familyBound ν p q S := by
  refine familyBound_le_of_forall_mem_closedAbsConvexHull hν hp fun F hF x ↦ ?_
  -- The bipolar theorem is stated over the reals underlying `𝕜`.
  let : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ 𝕜 Y
  have : IsScalarTower ℝ 𝕜 Y := IsScalarTower.restrictScalars ℝ 𝕜 Y
  refine StrongDual.mem_closedAbsConvexHull_insert_zero_iff.2 fun f ↦ ?_
  rw [iSup_image]
  exact hT F hF x f

/-- **Scalar test in terms of bounds.** For a field-symmetric probability law `ν` and `1 ≤ p`,
suppose that for every input `x` and every continuous linear functional `f`, each bound `C ≥ 0`
for the numbers `‖f (G x)‖` with `G ∈ S` is also a bound for the numbers `‖f (F x)‖` with
`F ∈ T`. Then the bound of `T` is at most that of `S`. This is the form in which a maximum
principle for scalar functions passes to families of operators. -/
theorem familyBound_le_of_forall_norm_apply_le [IsProbabilityMeasure ν]
    (hν : SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p)
    (hT : ∀ x (f : StrongDual 𝕜 Y) (C : ℝ), 0 ≤ C → (∀ G ∈ S, ‖f (G x)‖ ≤ C) →
      ∀ F ∈ T, ‖f (F x)‖ ≤ C) :
    familyBound ν p q T ≤ familyBound ν p q S := by
  refine familyBound_le_of_forall_enorm_apply_le hν hp fun F hF x f ↦ ?_
  rcases eq_or_ne (⨆ G ∈ S, ‖f (G x)‖ₑ) ∞ with hC | hC
  · exact hC ▸ le_top
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_of_le_toReal
    (hT x f _ ENNReal.toReal_nonneg (fun G hG ↦ ?_) F hF)
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono hC (le_iSup₂ (f := fun G _ ↦ ‖f (G x)‖ₑ) G hG)

/-- For a field-symmetric probability law and `1 ≤ p`, adjoining to a family all multiples of its
operators by scalars of norm at most one does not change its bound. In particular, replacing
each operator by such a multiple cannot increase the bound. -/
@[simp]
theorem familyBound_balancedHull [IsProbabilityMeasure ν] (hν : SymmetricLaw 𝕜 id ν)
    (hp : 1 ≤ p) (S : Set (X →L[𝕜] Y)) :
    familyBound ν p q (balancedHull 𝕜 S) = familyBound ν p q S := by
  refine le_antisymm (familyBound_le_of_forall_lawNorm_update_le fun F hF x k y j M hM ↦ ?_)
    (familyBound_mono (subset_balancedHull 𝕜))
  obtain ⟨r, hr, G, hG, rfl⟩ := mem_balancedHull_iff.1 hF
  exact balanced_setOf_lawNorm_update_le hν hp y j M r hr ⟨G x, hM G hG, rfl⟩

/-- For `1 ≤ p`, passing to the convex hull of a family does not change its bound. This holds
for every coefficient law. -/
@[simp]
theorem familyBound_convexHull (hp : 1 ≤ p) (S : Set (X →L[𝕜] Y)) :
    familyBound ν p q (convexHull 𝕜 S) = familyBound ν p q S := by
  refine le_antisymm (familyBound_le_of_forall_lawNorm_update_le fun F hF x k y j M hM ↦ ?_)
    (familyBound_mono (subset_convexHull 𝕜 S))
  -- The operators whose value at `x` satisfies the bound form a convex set.
  let ev : (X →L[𝕜] Y) →L[𝕜] Y := ContinuousLinearMap.apply 𝕜 Y x
  exact convexHull_min (fun G hG ↦ hM G hG)
    ((convex_setOf_lawNorm_update_le hp y j M).linear_preimage ev.toLinearMap) hF

/-- For a field-symmetric probability law and `1 ≤ p`, passing to the absolutely convex hull of
a family does not change its bound. -/
@[simp]
theorem familyBound_absConvexHull [IsProbabilityMeasure ν] (hν : SymmetricLaw 𝕜 id ν)
    (hp : 1 ≤ p) (S : Set (X →L[𝕜] Y)) :
    familyBound ν p q (absConvexHull 𝕜 S) = familyBound ν p q S := by
  rw [absConvexHull_eq_convexHull_balancedHull, familyBound_convexHull hp,
    familyBound_balancedHull hν hp]

/-- For a field-symmetric probability law and `1 ≤ p`, let `S` be a family with finite bound. The
operators whose extended gauge with respect to the absolutely convex hull of `S` is at most `M` have
bound at most `M` times that of `S`. The infimum defining the gauge need not be attained. -/
theorem familyBound_setOf_egauge_absConvexHull_le [IsProbabilityMeasure ν]
    (hν : SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p) (hS : familyBound ν p q S ≠ ∞) (M : ℝ≥0) :
    familyBound ν p q {T | egauge 𝕜 (absConvexHull 𝕜 S) T ≤ M} ≤ M * familyBound ν p q S := by
  rw [← familyBound_absConvexHull hν hp S] at hS ⊢
  exact familyBound_setOf_egauge_le balanced_absConvexHull hS M

end TauCeti.RBounded
