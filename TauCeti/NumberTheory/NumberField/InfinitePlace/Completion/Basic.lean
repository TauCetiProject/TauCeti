/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import TauCeti.Analysis.Normed.Ring.WithAbs
import TauCeti.Analysis.Complex.Basic

/-!
# Normalized absolute values on archimedean completions

`NumberField.InfinitePlace.completionNormalizedAbsValue` is the norm on `w.Completion` raised to
`w.mult`, as a multiplicative map with zero. The exponent is one at real places and two at complex
places. For a number field, its restriction agrees with the normalization in
`NumberField.prod_abs_eq_one`; these completion-side maps supply the archimedean factors of the
idele norm.

`NumberField.InfinitePlace.Completion.norm_extensionEmbedding` and
`NumberField.InfinitePlace.Completion.abs_extensionEmbeddingOfIsReal` say that the embeddings of
the completion into `ℂ` and, at a real place, into `ℝ` preserve norms.
`NumberField.InfinitePlace.Completion.norm_algebraMap` compares the completion norm with the place
absolute value on the dense base field (so natural numbers and numerals keep their usual
absolute value, `NumberField.InfinitePlace.Completion.norm_natCast`),
`NumberField.InfinitePlace.Completion.extensionEmbedding_algebraMap` the embedding of the completion
into `ℂ` with the embedding of the place, and
`NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal_algebraMap` the real embedding of
the completion at a real place with the real embedding of the place. Moreover
`NumberField.InfinitePlace.Completion.funext_of_continuous` says that continuous maps out of the
completion are determined by their values on it. The normalized value is continuous.

Archimedean completions are nontrivially normed fields of characteristic zero, second countable
since they are isometric to `ℝ` or `ℂ`, and the diagonal embeddings form scalar towers over any
commutative semiring base. `NumberField.InfinitePlace.completionAlgebra` names the algebra structure
over `K`, to make it a local instance when `K = ℚ`.

Since there is no ring homomorphism `ℂ →+* ℝ`, the completion at a real place is not isomorphic
to `ℂ` (`NumberField.InfinitePlace.IsReal.not_nonempty_ringEquiv_complex`).

## References

* [J. Neukirch, *Algebraic Number Theory*][Neukirch1992], Chapter II.
-/

public section
noncomputable section

namespace NumberField.InfinitePlace

open NumberField
open scoped WithZero

variable {K : Type*} [Field K]

/-- The algebra structure over `K` on the completion of `K` at an infinite place. For `K = ℚ` the
instance `DivisionRing.toRatAlgebra` also applies, and instance search does not see that the two
agree. Make this definition a local instance of high priority where the algebra structure of the
completion is needed for `K = ℚ`, for example for the points of an algebraic group over `ℚ`. -/
abbrev completionAlgebra (w : InfinitePlace K) : Algebra K w.Completion :=
  inferInstance

/-- An archimedean completion is a nontrivially normed field. -/
instance Completion.instNontriviallyNormedField (v : InfinitePlace K) :
    NontriviallyNormedField v.Completion where
  non_trivial := by
    refine ⟨2, ?_⟩
    rw [← (Completion.isometry_extensionEmbedding v).norm_map_of_map_zero
      (map_zero _), map_ofNat]
    norm_num

/-- The embedding of the completion at an infinite place into `ℂ` preserves norms. -/
@[simp]
theorem Completion.norm_extensionEmbedding (w : InfinitePlace K) (x : w.Completion) :
    ‖Completion.extensionEmbedding w x‖ = ‖x‖ :=
  (Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _) x

/-- The embedding of the completion at a real place into `ℝ` preserves norms: the absolute value
of the image of `x` is `‖x‖`. -/
@[simp]
theorem Completion.abs_extensionEmbeddingOfIsReal {w : InfinitePlace K} (hw : w.IsReal)
    (x : w.Completion) : |Completion.extensionEmbeddingOfIsReal hw x| = ‖x‖ :=
  (Real.norm_eq_abs _).symm.trans
    ((Completion.isometry_extensionEmbeddingOfIsReal hw).norm_map_of_map_zero (map_zero _) x)

/-- An archimedean completion has characteristic zero. -/
instance Completion.instCharZero (w : InfinitePlace K) : CharZero w.Completion :=
  (Completion.extensionEmbedding w).charZero

/-- An archimedean completion is second countable, being isometric to `ℝ` or `ℂ`. -/
instance Completion.instSecondCountableTopology (w : InfinitePlace K) :
    SecondCountableTopology w.Completion := by
  by_cases hw : w.IsReal
  · exact (Completion.isometryEquivRealOfIsReal hw).toHomeomorph.secondCountableTopology
  · exact (Completion.isometryEquivComplexOfIsComplex
      (not_isReal_iff_isComplex.mp hw)).toHomeomorph.secondCountableTopology

/-- The algebra map of `K` into its completion at an infinite place is the coercion. -/
theorem Completion.algebraMap_apply_eq_coe (w : InfinitePlace K) (x : K) :
    algebraMap K w.Completion x = (x : w.Completion) := by
  rw [AbsoluteValue.Completion.algebraMap_def, WithAbs.algebraMap_right_apply,
    Algebra.algebraMap_self_apply]

/-- At a real place `w`, the real embedding of the completion `K_w` restricts on `K` to the real
embedding of `w`. -/
@[simp]
theorem Completion.extensionEmbeddingOfIsReal_algebraMap {w : InfinitePlace K} (hw : w.IsReal)
    (x : K) :
    Completion.extensionEmbeddingOfIsReal hw (algebraMap K w.Completion x) =
      embedding_of_isReal hw x := by
  rw [Completion.algebraMap_apply_eq_coe, Completion.extensionEmbeddingOfIsReal_coe,
    WithAbs.equiv_apply, WithAbs.ofAbs_toAbs]

/-- The embedding of the completion `K_w` into `ℂ` restricts on `K` to the embedding attached to
`w`. -/
@[simp]
theorem Completion.extensionEmbedding_algebraMap (w : InfinitePlace K) (x : K) :
    Completion.extensionEmbedding w (algebraMap K w.Completion x) = w.embedding x := by
  rw [Completion.algebraMap_apply_eq_coe, Completion.extensionEmbedding_coe, WithAbs.equiv_apply,
    WithAbs.ofAbs_toAbs]

/-- At a complex place, the embedding of the completion into `ℂ` cancels the inverse of the ring
isomorphism `w.Completion ≃+* ℂ`. -/
@[simp]
theorem Completion.extensionEmbedding_ringEquivComplexOfIsComplex_symm {w : InfinitePlace K}
    (hw : w.IsComplex) (z : ℂ) :
    Completion.extensionEmbedding w ((Completion.ringEquivComplexOfIsComplex hw).symm z) = z := by
  rw [← Completion.ringEquivComplexOfIsComplex_apply hw, RingEquiv.apply_symm_apply]

/-- At a complex place, the inverse of the ring isomorphism `w.Completion ≃+* ℂ` cancels the
embedding of the completion into `ℂ`. -/
@[simp]
theorem Completion.ringEquivComplexOfIsComplex_symm_extensionEmbedding {w : InfinitePlace K}
    (hw : w.IsComplex) (x : w.Completion) :
    (Completion.ringEquivComplexOfIsComplex hw).symm (Completion.extensionEmbedding w x) = x := by
  rw [← Completion.ringEquivComplexOfIsComplex_apply hw, RingEquiv.symm_apply_apply]

/-- At a complex place, the inverse of the ring isomorphism `w.Completion ≃+* ℂ` sends the image of
an element of `K` under the embedding of `w` to its canonical image in the completion. -/
@[simp]
theorem Completion.ringEquivComplexOfIsComplex_symm_embedding {w : InfinitePlace K}
    (hw : w.IsComplex) (x : K) :
    (Completion.ringEquivComplexOfIsComplex hw).symm (w.embedding x) =
      algebraMap K w.Completion x := by
  rw [← Completion.extensionEmbedding_algebraMap,
    Completion.ringEquivComplexOfIsComplex_symm_extensionEmbedding]

/-- The diagonal algebra structures on an archimedean completion form a scalar tower. -/
instance {R : Type*} [CommSemiring R] [Algebra R K] (w : InfinitePlace K) :
    IsScalarTower R K w.Completion := by
  apply IsScalarTower.of_algebraMap_eq
  intro r
  simp only [AbsoluteValue.Completion.algebraMap_def, WithAbs.algebraMap_right_apply,
    Algebra.algebraMap_self_apply]

/-- The normalized absolute value on the completion at an infinite place. -/
def completionNormalizedAbsValue (w : InfinitePlace K) : w.Completion →*₀ ℝ :=
  (powMonoidWithZeroHom (InfinitePlace.mult_ne_zero (w := w))).comp normHom

/-- Evaluating the normalized absolute value at `x` gives `‖x‖ ^ w.mult`. -/
@[simp]
theorem completionNormalizedAbsValue_apply (w : InfinitePlace K) (x : w.Completion) :
    completionNormalizedAbsValue w x = ‖x‖ ^ w.mult :=
  (rfl)

/-- The norm of a field element in its archimedean completion is its place absolute value. -/
@[simp↓]
theorem Completion.norm_algebraMap (w : InfinitePlace K) (x : K) :
    ‖algebraMap K w.Completion x‖ = w x := by
  rw [Completion.algebraMap_apply_eq_coe]
  exact AbsoluteValue.Completion.norm_coe (WithAbs.toAbs w.val x)

/-- A natural number has its usual absolute value in an archimedean completion. -/
@[simp]
theorem Completion.norm_natCast (w : InfinitePlace K) (n : ℕ) : ‖(n : w.Completion)‖ = n := by
  rw [← map_natCast (algebraMap K w.Completion), Completion.norm_algebraMap, w.map_natCast]

/-- A numeral has its usual absolute value in an archimedean completion. -/
@[simp]
theorem Completion.norm_ofNat (w : InfinitePlace K) (n : ℕ) [n.AtLeastTwo] :
    ‖(ofNat(n) : w.Completion)‖ = ofNat(n) :=
  Completion.norm_natCast w n

/-- Two continuous maps out of an archimedean completion `K_w` into a Hausdorff space agree once
they agree on `K`. -/
theorem Completion.funext_of_continuous {w : InfinitePlace K} {B : Type*} [TopologicalSpace B]
    [T2Space B] {f g : w.Completion → B} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : K, f (algebraMap K w.Completion x) = g (algebraMap K w.Completion x)) : f = g := by
  funext a
  induction a using AbsoluteValue.Completion.induction_on with
  | hp => exact isClosed_eq hf hg
  | ih a =>
    simpa only [Completion.algebraMap_apply_eq_coe, WithAbs.toAbs_ofAbs] using h a.ofAbs

/-- On the dense copy of `K`, the infinite completion value is the normalized
infinite-place value. -/
theorem completionNormalizedAbsValue_algebraMap (w : InfinitePlace K) (x : K) :
    completionNormalizedAbsValue w (algebraMap K w.Completion x) = w x ^ w.mult := by
  rw [completionNormalizedAbsValue_apply, Completion.norm_algebraMap]

/-- On the dense copy of `K`, a real place contributes its ordinary absolute value. -/
theorem completionNormalizedAbsValue_algebraMap_of_isReal
    (w : InfinitePlace K) (hw : w.IsReal) (x : K) :
    completionNormalizedAbsValue w (algebraMap K w.Completion x) = w x := by
  rw [completionNormalizedAbsValue_algebraMap, hw.mult_eq_one, pow_one]

/-- On the dense copy of `K`, a complex place contributes the square of its absolute value. -/
theorem completionNormalizedAbsValue_algebraMap_of_isComplex
    (w : InfinitePlace K) (hw : w.IsComplex) (x : K) :
    completionNormalizedAbsValue w (algebraMap K w.Completion x) = w x ^ 2 := by
  rw [completionNormalizedAbsValue_algebraMap, hw.mult_eq_two]

/-- At a real place the completion value is the ordinary absolute value. -/
theorem completionNormalizedAbsValue_of_isReal
    (w : InfinitePlace K) (hw : w.IsReal) (x : w.Completion) :
    completionNormalizedAbsValue w x = ‖x‖ := by
  rw [completionNormalizedAbsValue_apply, hw.mult_eq_one, pow_one]

/-- At a complex place the completion value is the square of the ordinary absolute value. -/
theorem completionNormalizedAbsValue_of_isComplex
    (w : InfinitePlace K) (hw : w.IsComplex) (x : w.Completion) :
    completionNormalizedAbsValue w x = ‖x‖ ^ 2 := by
  rw [completionNormalizedAbsValue_apply, hw.mult_eq_two]

/-- The infinite completion value is continuous. -/
@[fun_prop]
theorem continuous_completionNormalizedAbsValue (w : InfinitePlace K) :
    Continuous (completionNormalizedAbsValue w : w.Completion → ℝ) := by
  -- Rewrite the bundled hom as a function before applying continuity of powers of the norm.
  convert continuous_norm.pow w.mult using 1
  ext x
  exact completionNormalizedAbsValue_apply w x

/-- The completion of a field at a real place is not isomorphic to `ℂ` as a ring. -/
theorem IsReal.not_nonempty_ringEquiv_complex {w : InfinitePlace K} (hw : w.IsReal) :
    ¬ Nonempty (w.val.Completion ≃+* ℂ) := fun ⟨e⟩ =>
  IsEmpty.false ((Completion.ringEquivRealOfIsReal hw).toRingHom.comp e.symm.toRingHom)

end NumberField.InfinitePlace
