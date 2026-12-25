/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.HilbertSum

/-!
# The Banach ℓ² sum inside the Hilbert C⋆-module sum

The Banach sum `lp E 2` requires summability of the squared coordinate norms, whereas
`TauCeti.hilbertSum A E` requires only norm convergence of the sum of the coefficient-valued
inner squares. The identity on coordinates therefore gives a contractive complex-linear
injection `lp.toHilbertSum A E`. Its range is dense, since it contains all finite sums of
coordinate vectors, and consists exactly of the families with square-summable coordinate norms.

Taking the coefficient algebra to be an opposite algebra gives the same comparison for right
Hilbert modules. In particular, taking copies of the right self-module compares the Banach
ℓ² space of coefficients with the standard Hilbert module. No completeness of the summands,
countability of the index set, or unit in the coefficient algebra is required.

## References

* E. C. Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 1.
-/

public section

open CStarModule
open scoped InnerProductSpace ENNReal

section Summability

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, Module ℂ (E i)]
  [∀ i, SMul A (E i)] [∀ i, CStarModule A (E i)]

omit [StarOrderedRing A] in
/-- Square-summable coordinate norms imply norm-summability of the coefficient-valued
inner squares. The converse need not hold for a Hilbert C⋆-module. -/
theorem Memℓp.summable_inner_self {x : ∀ i, E i} (hx : Memℓp x 2) :
    Summable fun i ↦ ⟪x i, x i⟫_A := by
  apply Summable.of_norm
  simpa only [← norm_sq_eq A, ENNReal.toReal_ofNat, Real.rpow_two] using
    hx.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

end Summability

namespace lp

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
  [∀ i, SMul A (E i)] [∀ i, CStarModule A (E i)]

variable (A E)

/-- The coordinate-preserving contractive inclusion of the Banach ℓ² sum into the Hilbert
C⋆-module sum. This is not in general an isometry or a surjection. -/
noncomputable def toHilbertSum : lp E 2 →L[ℂ] TauCeti.hilbertSum A E :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨(⇑x : ∀ i, E i),
        TauCeti.mem_hilbertSum_iff.mpr (lp.memℓp x).summable_inner_self⟩
      map_add' := fun _ _ ↦ TauCeti.hilbertSum.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ TauCeti.hilbertSum.ext fun _ ↦ rfl }
    1 fun x ↦ by
      simp only [one_mul]
      apply le_of_sq_le_sq _ (norm_nonneg x)
      apply TauCeti.hilbertSum.norm_sq_le_of_forall_sum_le
      intro s
      calc
        ‖∑ i ∈ s, ⟪x i, x i⟫_A‖ ≤ ∑ i ∈ s, ‖⟪x i, x i⟫_A‖ := norm_sum_le _ _
        _ = ∑ i ∈ s, ‖x i‖ ^ 2 := by simp only [norm_sq_eq A]
        _ ≤ ‖x‖ ^ 2 := by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x s

variable {E}

/-- The Banach-to-module inclusion leaves every coordinate unchanged. -/
@[simp] theorem toHilbertSum_apply (x : lp E 2) (i : ι) : toHilbertSum A E x i = x i := (rfl)

/-- The Banach-to-module inclusion is contractive in operator norm. -/
theorem norm_toHilbertSum_le_one : ‖toHilbertSum A E‖ ≤ 1 := by
  unfold toHilbertSum
  exact LinearMap.mkContinuous_norm_le _ (by norm_num) _

/-- The Hilbert-module sum norm is bounded by the Banach ℓ² norm. -/
theorem norm_toHilbertSum_le (x : lp E 2) : ‖toHilbertSum A E x‖ ≤ ‖x‖ := by
  simpa using (toHilbertSum A E).le_of_opNorm_le (norm_toHilbertSum_le_one A) x

/-- Equality in the Hilbert sum detects equality in the Banach ℓ² sum. -/
theorem toHilbertSum_injective : Function.Injective (toHilbertSum A E) := by
  intro x y h
  exact lp.ext (funext fun i ↦ by simpa using congrArg (fun z : TauCeti.hilbertSum A E ↦ z i) h)

/-- A Hilbert-sum family lies in the image of the Banach sum exactly when it is in `Memℓp`. -/
theorem mem_range_toHilbertSum_iff (x : TauCeti.hilbertSum A E) :
    x ∈ Set.range (toHilbertSum A E) ↔ Memℓp (⇑x) 2 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact lp.memℓp y
  · intro hx
    exact ⟨⟨⇑x, hx⟩, TauCeti.hilbertSum.ext fun _ ↦ rfl⟩

/-- Equivalently, the range consists of the families with summable squared coordinate norms. -/
theorem mem_range_toHilbertSum_iff_summable (x : TauCeti.hilbertSum A E) :
    x ∈ Set.range (toHilbertSum A E) ↔ Summable fun i ↦ ‖x i‖ ^ 2 := by
  rw [mem_range_toHilbertSum_iff]
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal) :
      Memℓp (⇑x) 2 ↔ Summable fun i ↦ ‖x i‖ ^ (2 : ℝ≥0∞).toReal)

/-- A one-coordinate vector is the same in the Banach and Hilbert-module sums. -/
@[simp] theorem toHilbertSum_single [DecidableEq ι] (i : ι) (x : E i) :
    toHilbertSum A E (lp.single 2 i x) = TauCeti.hilbertSum.single A E i x := by
  ext j
  simp

/-- Every Hilbert-sum vector is a limit of images of finite sums of Banach coordinate vectors. -/
theorem denseRange_toHilbertSum : DenseRange (toHilbertSum A E) := by
  classical
  intro x
  apply mem_closure_of_tendsto (TauCeti.hilbertSum.hasSum_single x)
  apply Filter.Eventually.of_forall
  intro s
  exact ⟨∑ i ∈ s, lp.single 2 i (x i), by simp⟩

end lp
