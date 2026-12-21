/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LocallyConvex.Bipolar
public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
import TauCeti.Data.Set.Pi
import TauCeti.MeasureTheory.Function.LpSeminorm.PhaseContraction
import TauCeti.Probability.RandomSums.Norm.Semicontinuity

/-!
# Pointwise hulls of operator families

Let `ν` be a field-symmetric σ-finite coefficient law and `p ≥ 1`, for example uniform signs
(over `ℝ`), uniform phases, or a standard (real or complex) Gaussian law; no scalar moment is
assumed. If every operator of a family `T` maps each vector `x` into the closed absolutely
convex hull of the values `G x`, `G ∈ S`, together with zero, then `T` has at most the bound of
`S` in the finite tests with output moment `p` and arbitrary input moment `q`. Consequently,
passing to the convex hull, the absolutely convex hull or the closed absolutely convex hull of a
family does not change its bound. Convex hull invariance needs only `p ≥ 1`, without field
symmetry. By Hahn–Banach, the hull condition, with zero adjoined even when `S` is empty, follows
from the scalar test `‖f (F x)‖ ≤ sup_{G ∈ S} ‖f (G x)‖` for all continuous linear functionals
`f`.

The main statements are:

* `TauCeti.RBounded.familyBound_le_of_forall_mem_closedAbsConvexHull`: the pointwise hull
  estimate.
* `TauCeti.RBounded.familyBound_closedAbsConvexHull`,
  `TauCeti.RBounded.familyBound_absConvexHull` and `TauCeti.RBounded.familyBound_convexHull`:
  invariance of the bound under the three hulls.
* `TauCeti.RBounded.familyBound_le_of_forall_enorm_apply_le`: the scalar test.

The proof replaces the entries of a finite test one at a time: for the other entries fixed, the
admissible values of one entry form a closed absolutely convex set, because the random norm is
convex, lower semicontinuous (`MeasureTheory.Measure.lowerSemicontinuous_lawNorm`), and
invariant under multiplying one entry by a scalar of norm one. The same coordinatewise argument
gives the finite complex phase case `TauCeti.radBound_of_closedAbsConvexHull_image`.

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
  {ν : Measure 𝕜} {p q : ℝ≥0∞}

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

/-- For a field-symmetric σ-finite law and `1 ≤ p`, multiplying the vectors of a tuple by
scalars of norm at most one does not increase its random norm. -/
private theorem lawNorm_smul_le_of_forall_norm_le_one [SigmaFinite ν]
    (hs : SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p) {ι : Type*} [Fintype ι] (a : ι → 𝕜)
    (ha : ∀ i, ‖a i‖ ≤ 1) (v : ι → Y) :
    lawNorm ν p (fun i ↦ a i • v i) ≤ lawNorm ν p v := by
  rcases eq_or_ne (lawNorm ν p v) ∞ with hv | hv
  · exact hv ▸ le_top
  -- The random sum of the rescaled tuple is the rescaled sum of the summand functions.
  have hsum (b : ι → 𝕜) : eLpNorm (∑ i, b i • fun z : ι → 𝕜 ↦ z i • v i) p
      (Measure.pi fun _ ↦ ν) = lawNorm ν p (fun i ↦ b i • v i) := by
    rw [lawNorm_def]
    congr 1
    ext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_comm (b _) (z _)]
  have h := eLpNorm_sum_const_smul_le_of_forall_norm_eq_one hp (s := Finset.univ)
    (fun i _ ↦ memLp_eval_smul_of_lawNorm_ne_top hs (zero_lt_one.trans_le hp) v hv i)
    (fun u hu ↦ (hsum u).trans_le (lawNorm_unit_smul hs u hu v).le)
    (t := 1) (a := a) (fun i _ ↦ by simpa using ha i)
  rwa [hsum, ENNReal.coe_one, one_mul] at h

/-- For a field-symmetric law and `1 ≤ p`, the vectors that can replace the `j`-th entry of a
tuple without pushing its random norm above `M` form an absolutely convex set. -/
private theorem absConvex_setOf_lawNorm_update_le [SigmaFinite ν]
    (hs : SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p) {k : ℕ} (y : Fin k → Y) (j : Fin k) (M : ℝ≥0∞) :
    AbsConvex 𝕜 {z : Y | lawNorm ν p (Function.update y j z) ≤ M} := by
  refine ⟨balanced_iff_smul_mem.2 (fun c hc z hz ↦ ?_),
    convex_setOf_lawNorm_update_le hp y j M⟩
  -- Scaling the `j`-th entry by `c` scales the tuple by the coefficients `update 1 j c`.
  have heq : Function.update y j (c • z) =
      fun i ↦ Function.update (fun _ ↦ (1 : 𝕜)) j c i • Function.update y j z i := by
    ext i
    by_cases hi : i = j <;> simp [hi]
  calc lawNorm ν p (Function.update y j (c • z))
      ≤ lawNorm ν p (Function.update y j z) := by
        rw [heq]
        exact lawNorm_smul_le_of_forall_norm_le_one hs hp _
          (fun i ↦ by by_cases hi : i = j <;> simp [hi, hc]) _
    _ ≤ M := hz

/-- The admissible values of the `j`-th entry of a tuple form a closed set, for every
coefficient law and exponent, since the random norm is lower semicontinuous. -/
private theorem isClosed_setOf_lawNorm_update_le {k : ℕ} (y : Fin k → Y) (j : Fin k)
    (M : ℝ≥0∞) : IsClosed {z : Y | lawNorm ν p (Function.update y j z) ≤ M} :=
  ((lowerSemicontinuous_lawNorm ν p).comp
    (continuous_const.update j continuous_id)).isClosed_preimage M

/-- Evaluation at `x`, as a function of the operator, is the continuous linear map
`ContinuousLinearMap.apply 𝕜 Y x`. -/
private theorem eval_eq_apply (x : X) :
    (fun G : X →L[𝕜] Y ↦ G x) = ContinuousLinearMap.apply 𝕜 Y x :=
  funext fun G ↦ (ContinuousLinearMap.apply_apply x G).symm

/-- Evaluation at `x` maps the absolutely convex hull of a family of operators into the
absolutely convex hull of the values of the family at `x`. -/
private theorem apply_mem_absConvexHull_image {S : Set (X →L[𝕜] Y)} {G : X →L[𝕜] Y}
    (hG : G ∈ absConvexHull 𝕜 S) (x : X) :
    G x ∈ absConvexHull 𝕜 ((fun G : X →L[𝕜] Y ↦ G x) '' S) := by
  let e := ContinuousLinearMap.apply 𝕜 Y x
  rw [eval_eq_apply x]
  have hsub : absConvexHull 𝕜 S ⊆ e ⁻¹' absConvexHull 𝕜 (e '' S) :=
    absConvexHull_min (fun G hG ↦ subset_absConvexHull ⟨G, hG, rfl⟩)
      ⟨balanced_absConvexHull.mulActionHom_preimage e.toLinearMap.toMulActionHom,
        convex_absConvexHull.linear_preimage e.toLinearMap⟩
  simpa only [mem_preimage, e, ContinuousLinearMap.apply_apply] using hsub hG

/-- Evaluation at `x` maps the closed absolutely convex hull of a family of operators into the
closed absolutely convex hull of zero and the values of the family at `x`. -/
private theorem apply_mem_closedAbsConvexHull_insert_zero_image {S : Set (X →L[𝕜] Y)}
    {G : X →L[𝕜] Y} (hG : G ∈ closedAbsConvexHull 𝕜 S) (x : X) :
    G x ∈ closedAbsConvexHull 𝕜 (insert 0 ((fun G : X →L[𝕜] Y ↦ G x) '' S)) := by
  rw [closedAbsConvexHull_eq_closure_absConvexHull] at hG ⊢
  exact map_mem_closure (f := fun G : X →L[𝕜] Y ↦ G x) (by fun_prop) hG
    fun G hG ↦ absConvexHull_mono (subset_insert _ _) (apply_mem_absConvexHull_image hG x)

/-- Transfer a finite-test bound through any hull preserving the one-coordinate sublevel sets. -/
private theorem familyBound_le_of_forall_mem_hull (H : Set Y → Set Y)
    (hH : ∀ (k : ℕ) (y : Fin k → Y) j M A,
      A ⊆ {z | lawNorm ν p (Function.update y j z) ≤ M} →
      H A ⊆ {z | lawNorm ν p (Function.update y j z) ≤ M})
    {S T : Set (X →L[𝕜] Y)}
    (hT : ∀ F ∈ T, ∀ x, F x ∈ H ((fun G : X →L[𝕜] Y ↦ G x) '' S)) :
    familyBound ν p q T ≤ familyBound ν p q S := by
  rcases eq_or_ne (familyBound ν p q S) ∞ with hC | hC
  · exact hC ▸ le_top
  rw [familyBound_def (S := T)]
  refine iSup_le fun k ↦ iSup_le fun F ↦ iSup_le fun hF ↦ iSup_le fun x ↦ ?_
  rcases eq_or_ne (lawNorm ν q x) ∞ with hx | hx
  · simp [hx]
  refine ENNReal.div_le_of_le_mul ?_
  apply Set.pi_subset_of_forall_update
    (A := fun i ↦ (fun G : X →L[𝕜] Y ↦ G (x i)) '' S)
    (B := fun i ↦ H ((fun G : X →L[𝕜] Y ↦ G (x i)) '' S))
    (s := {y | lawNorm ν p y ≤ familyBound ν p q S * lawNorm ν q x})
    ?_ (fun y j ↦ hH k y j _ _) (fun i _ ↦ hT _ (hF i) (x i))
  intro y hy
  choose U hU hUy using fun i ↦ hy i (mem_univ i)
  rw [← funext hUy]
  exact lawNorm_le_familyBound_mul hC hU hx

/-- **Pointwise hull estimate.** Let `ν` be a field-symmetric σ-finite law and `1 ≤ p`. If every
operator in `T` maps each vector `x` into the closed absolutely convex hull of
`{0} ∪ {G x | G ∈ S}`, then `T` has at most the bound of `S`, for every input moment `q`.
Adjoining zero includes the case `S = ∅`, when every operator in `T` must vanish. -/
theorem familyBound_le_of_forall_mem_closedAbsConvexHull [SigmaFinite ν]
    (hs : SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p) {S T : Set (X →L[𝕜] Y)}
    (hT : ∀ F ∈ T, ∀ x,
      F x ∈ closedAbsConvexHull 𝕜 (insert 0 ((fun G : X →L[𝕜] Y ↦ G x) '' S))) :
    familyBound ν p q T ≤ familyBound ν p q S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · refine familyBound_le_of_forall fun k F hF x ↦ ?_
    have hzero : closedAbsConvexHull 𝕜 ({0} : Set Y) ⊆ {0} :=
      closedAbsConvexHull_min subset_rfl ⟨balanced_zero, convex_singleton 0⟩ isClosed_singleton
    have hF0 (i : Fin k) : F i (x i) = 0 :=
      hzero (by simpa using hT _ (hF i) (x i))
    rw [show (fun i ↦ F i (x i)) = 0 from funext hF0, lawNorm_zero]
    exact zero_le
  refine familyBound_le_of_forall_mem_hull (closedAbsConvexHull 𝕜)
    (fun k y j M A hA ↦ closedAbsConvexHull_min hA
      (absConvex_setOf_lawNorm_update_le hs hp y j M)
      (isClosed_setOf_lawNorm_update_le y j M)) fun F hF x ↦ ?_
  exact closedAbsConvexHull_min
    (insert_subset (absConvex_convexClosedHull.1.zero_mem
      ((hne.image _).mono subset_closedAbsConvexHull)) subset_closedAbsConvexHull)
    absConvex_convexClosedHull isClosed_closedAbsConvexHull (hT F hF x)

/-- Passing to the closed absolutely convex hull does not change the bound of a family, for a
field-symmetric σ-finite law and `1 ≤ p`. -/
theorem familyBound_closedAbsConvexHull [SigmaFinite ν]
    (hs : SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p) (S : Set (X →L[𝕜] Y)) :
    familyBound ν p q (closedAbsConvexHull 𝕜 S) = familyBound ν p q S := by
  refine le_antisymm (familyBound_le_of_forall_mem_closedAbsConvexHull hs hp
    fun F hF x ↦ apply_mem_closedAbsConvexHull_insert_zero_image hF x)
    (familyBound_mono subset_closedAbsConvexHull)

/-- Passing to the absolutely convex hull does not change the bound of a family, for a
field-symmetric σ-finite law and `1 ≤ p`. -/
theorem familyBound_absConvexHull [SigmaFinite ν] (hs : SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p)
    (S : Set (X →L[𝕜] Y)) :
    familyBound ν p q (absConvexHull 𝕜 S) = familyBound ν p q S := by
  refine le_antisymm (familyBound_le_of_forall_mem_hull (absConvexHull 𝕜)
    (fun k y j M A hA ↦ absConvexHull_min hA
      (absConvex_setOf_lawNorm_update_le hs hp y j M))
    fun F hF x ↦ apply_mem_absConvexHull_image hF x)
    (familyBound_mono subset_absConvexHull)

/-- Passing to the convex hull does not change the bound of a family for `1 ≤ p`, for any
coefficient measure, without symmetry or scalar moment assumptions. -/
theorem familyBound_convexHull (hp : 1 ≤ p) (S : Set (X →L[𝕜] Y)) :
    familyBound ν p q (convexHull 𝕜 S) = familyBound ν p q S := by
  refine le_antisymm (familyBound_le_of_forall_mem_hull (convexHull 𝕜)
    (fun k y j M A hA ↦ convexHull_min hA (convex_setOf_lawNorm_update_le hp y j M))
    fun F hF x ↦ ?_) (familyBound_mono (subset_convexHull 𝕜 S))
  have h := mem_image_of_mem
    (ContinuousLinearMap.apply 𝕜 Y x : (X →L[𝕜] Y) →ₗ[𝕜] Y) hF
  rwa [LinearMap.image_convexHull, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.apply_apply, ← eval_eq_apply x] at h

/-- **Scalar test.** Let `ν` be a field-symmetric σ-finite law and `1 ≤ p`. If for every
operator `F` in `T`, vector `x` and continuous linear functional `f`, `‖f (F x)‖ₑ` is at most
the supremum of `‖f (G x)‖ₑ` over `G ∈ S`, then `T` has at most the bound of `S`, for every
input moment `q`. -/
theorem familyBound_le_of_forall_enorm_apply_le [SigmaFinite ν]
    (hs : SymmetricLaw 𝕜 id ν) (hp : 1 ≤ p) {S T : Set (X →L[𝕜] Y)}
    (hT : ∀ F ∈ T, ∀ x (f : StrongDual 𝕜 Y), ‖f (F x)‖ₑ ≤ ⨆ G ∈ S, ‖f (G x)‖ₑ) :
    familyBound ν p q T ≤ familyBound ν p q S := by
  refine familyBound_le_of_forall_mem_closedAbsConvexHull hs hp fun F hF x ↦ ?_
  -- Test membership in the hull with zero adjoined by its polar, over the reals.
  let : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ 𝕜 Y
  have : IsScalarTower ℝ 𝕜 Y := .restrictScalars ℝ 𝕜 Y
  rw [StrongDual.mem_closedAbsConvexHull_iff (insert_nonempty 0 _)]
  intro f hf
  rw [StrongDual.mem_polar_iff] at hf
  have hle : ⨆ G ∈ S, ‖f (G x)‖ₑ ≤ 1 := iSup₂_le fun G hG ↦ by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hf _ (mem_insert_of_mem 0 ⟨G, hG, rfl⟩))
  have h := (hT F hF x f).trans hle
  rwa [← ofReal_norm, ENNReal.ofReal_le_one] at h

end TauCeti.RBounded
