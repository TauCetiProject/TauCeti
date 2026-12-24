/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Shuffle.Regular.Projector
public import TauCeti.Algebra.TypeAHeckeAlgebra.Shuffle.InnerProduct
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Orthogonal
import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# Shuffles of simple modules inside the regular shuffle carrier

The column realization of a seminormal simple module as a left path ideal embeds its shuffle
module into the shuffle of the regular module. The image is exactly the range of right
multiplication by the chosen path idempotent, applied at every mask. This embedding intertwines
the whole Hecke action, so the image of a central Young idempotent on the shuffle of a simple module
has dimension equal to the rank of the corresponding product of regular shuffle projectors.

For positive real parameters these ranks are constant. Consequently the dimensions of the
Young summands of the shuffle of a fixed seminormal shape can be computed at parameter one.
This identifies the dimensions needed for transporting parabolic induction from the
symmetric-group fibre to positive Hecke parameters.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52.
* H. Wenzl, *Hecke algebras of type A and subfactors*, Invent. Math. 92 (1988),
  349–383, Section 2.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

section Field

variable {K : Type*} [Field K] {q : Kˣ} {l : ℕ}
  (hn : ∀ d : ℕ, 0 < d → d ≤ l → additiveContent ((q : K) ^ 2) d ≠ 0)
  (t : Σ μ : l.Partition, StandardYoungTableau (YoungDiagram.ofPartition μ))

/-- Embed the shuffle of a seminormal shape module in the regular shuffle module by inserting
its vectors into the column selected by `t`, independently at each mask. -/
noncomputable def seminormalShuffleEmbedding (k : ℕ) :
    (ShuffleMask k l → (StandardYoungTableau (YoungDiagram.ofPartition t.1) → K)) →ₗ[K]
      (ShuffleMask k l → TypeAHeckeAlgebra K q l) :=
  (((Ideal.span {seminormalPathIdempotent hn t}).subtype.restrictScalars K).comp
    (seminormalPathIdealEquiv hn t).symm.toLinearMap).compLeft (ShuffleMask k l)

/-- The embedding inserts the selected column at every mask. -/
@[simp]
theorem seminormalShuffleEmbedding_apply (k : ℕ)
    (v : ShuffleMask k l → (StandardYoungTableau (YoungDiagram.ofPartition t.1) → K))
    (S : ShuffleMask k l) :
    seminormalShuffleEmbedding hn t k v S =
      ((seminormalPathIdealEquiv hn t).symm (v S) : TypeAHeckeAlgebra K q l) :=
  (rfl)

/-- Inserting columns at all masks is injective. -/
theorem seminormalShuffleEmbedding_injective (k : ℕ) :
    Function.Injective (seminormalShuffleEmbedding hn t k) := by
  exact (Subtype.val_injective.comp (seminormalPathIdealEquiv hn t).symm.injective).comp_left

/-- The shuffle of the simple module is the image of maskwise right multiplication by the
chosen path idempotent on the regular shuffle module. -/
theorem range_seminormalShuffleEmbedding (k : ℕ) :
    LinearMap.range (seminormalShuffleEmbedding hn t k) =
      LinearMap.range ((LinearMap.mulRight K (seminormalPathIdempotent hn t)).compLeft
        (ShuffleMask k l)) := by
  unfold seminormalShuffleEmbedding
  rw [LinearMap.range_compLeft, LinearMap.range_compLeft, LinearEquiv.range_comp,
    LinearMap.range_restrictScalars, Submodule.range_subtype]
  congr 1
  ext
  simp [Ideal.mem_span_singleton', eq_comm]

/-- The column embedding intertwines the entire shuffle action, not only the parabolic action
at the initial mask. -/
theorem seminormalShuffleEmbedding_shuffleRep (k : ℕ)
    (x : TypeAHeckeAlgebra K q (k + l))
    (v : ShuffleMask k l → (StandardYoungTableau (YoungDiagram.ofPartition t.1) → K)) :
    seminormalShuffleEmbedding hn t k (shuffleRep k (seminormalBlockRep hn t.1) x v) =
      shuffleRep k (Algebra.lmul K (TypeAHeckeAlgebra K q l)) x
        (seminormalShuffleEmbedding hn t k v) := by
  let φ := ((Ideal.span {seminormalPathIdempotent hn t}).subtype.restrictScalars K).comp
    (seminormalPathIdealEquiv hn t).symm.toLinearMap
  have hφ (i : Fin (l - 1)) :
      φ ∘ₗ seminormalBlockRep hn t.1 (T q i) =
        Algebra.lmul K (TypeAHeckeAlgebra K q l) (T q i) ∘ₗ φ := by
    apply LinearMap.ext
    intro u
    simpa [φ] using seminormalPathIdealEquiv_symm_seminormalBlockRep hn t (T q i) u
  exact LinearMap.congr_fun (compLeft_comp_shuffleRep φ hφ x) v

/-- Under the column embedding, the image of any Hecke operator on the shuffle of a simple module
is the image of that operator after the maskwise right path projection on the regular module. -/
theorem map_range_shuffleRep_seminormalShuffleEmbedding (k : ℕ)
    (x : TypeAHeckeAlgebra K q (k + l)) :
    (LinearMap.range (shuffleRep k (seminormalBlockRep hn t.1) x)).map
        (seminormalShuffleEmbedding hn t k) =
      LinearMap.range ((shuffleRep k (Algebra.lmul K (TypeAHeckeAlgebra K q l)) x).comp
        ((LinearMap.mulRight K (seminormalPathIdempotent hn t)).compLeft (ShuffleMask k l))) := by
  rw [LinearMap.range_comp, ← range_seminormalShuffleEmbedding]
  rw [← LinearMap.range_comp, ← LinearMap.range_comp]
  congr 1
  exact LinearMap.ext (seminormalShuffleEmbedding_shuffleRep hn t k x)

end Field

section Real

variable {k n : ℕ}

/-- The dimension of a Young summand in the shuffle of a simple module equals the rank of `z_Λ B_t`
on the fixed regular shuffle carrier. The rest module is the seminormal simple of shape `t.1`.
The choice of a tableau selects its column embedding, rather than an additional multiplicity. -/
theorem finrank_range_shuffleRep_seminormal_eq_rank (q : ℝˣ) (hq : 0 < (q : ℝ))
    (Λ : (k + (n + 1)).Partition)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    Module.finrank ℝ (LinearMap.range
      (shuffleRep k (seminormalBlockRep (additiveContent_sq_ne_zero hq) t.1)
        (∑ u, seminormalPathIdempotent (additiveContent_sq_ne_zero hq) ⟨Λ, u⟩))) =
      (regularShuffleYoungProjector k ((q : ℝ) ^ 2) Λ *
        regularShuffleRightProjector k ((q : ℝ) ^ 2) t).rank := by
  classical
  let hn := additiveContent_sq_ne_zero (m := n + 1) hq
  let z : TypeAHeckeAlgebra ℝ q (k + (n + 1)) :=
    ∑ u, seminormalPathIdempotent (additiveContent_sq_ne_zero hq) ⟨Λ, u⟩
  let A := shuffleRep k (Algebra.lmul ℝ (TypeAHeckeAlgebra ℝ q (n + 1))) z
  let B := (LinearMap.mulRight ℝ (seminormalPathIdempotent hn t)).compLeft
    (ShuffleMask k (n + 1))
  have hmatrix : regularShuffleYoungProjector k ((q : ℝ) ^ 2) Λ *
      regularShuffleRightProjector k ((q : ℝ) ^ 2) t =
        LinearMap.toMatrix (regularShuffleBasis q k n) (regularShuffleBasis q k n) (A.comp B) := by
    rw [regularShuffleYoungProjector_sq q hq, regularShuffleRightProjector_eq_toMatrix q hq,
      regularShuffleRep_eq_toMatrixAlgEquiv]
    exact (LinearMap.toMatrix_comp (regularShuffleBasis q k n) (regularShuffleBasis q k n)
      (regularShuffleBasis q k n) A B).symm
  rw [hmatrix, Matrix.rank_eq_finrank_range_toLin _ (regularShuffleBasis q k n)
    (regularShuffleBasis q k n), Matrix.toLin_toMatrix]
  rw [← map_range_shuffleRep_seminormalShuffleEmbedding hn t k z]
  exact (Submodule.equivMapOfInjective (seminormalShuffleEmbedding hn t k)
    (seminormalShuffleEmbedding_injective hn t k) _).finrank_eq

/-- The dimensions of the Young summands of the shuffle of a fixed seminormal shape are
independent of the positive real Hecke parameter. In particular, they can be computed at `q = 1`.
The source algebras have different parameters; their Young and tableau labels are shared. -/
theorem finrank_range_shuffleRep_seminormal_eq (q q' : ℝˣ)
    (hq : 0 < (q : ℝ)) (hq' : 0 < (q' : ℝ))
    (Λ : (k + (n + 1)).Partition)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    Module.finrank ℝ (LinearMap.range
      (shuffleRep k (seminormalBlockRep (additiveContent_sq_ne_zero hq) t.1)
        (∑ u, seminormalPathIdempotent (additiveContent_sq_ne_zero hq) ⟨Λ, u⟩))) =
      Module.finrank ℝ (LinearMap.range
        (shuffleRep k (seminormalBlockRep (additiveContent_sq_ne_zero hq') t.1)
          (∑ u, seminormalPathIdempotent (additiveContent_sq_ne_zero hq') ⟨Λ, u⟩))) := by
  rw [finrank_range_shuffleRep_seminormal_eq_rank q hq,
    finrank_range_shuffleRep_seminormal_eq_rank q' hq']
  exact rank_regularShuffleYoungProjector_mul_regularShuffleRightProjector_eq k
    (sq_pos_of_pos hq) (sq_pos_of_pos hq') Λ t

open Module YoungDiagram

/-- Passing from the seminormal block to Young's orthogonal form, and to the Hilbert carrier of the
shuffle module, does not change the dimension of the image of an element. -/
theorem finrank_range_shuffleHilbertRep_seminormalOrthogonalBlockRep {q : ℝˣ} {l : ℕ}
    (ν : l.Partition)
    (x : TypeAHeckeAlgebra ℝ q (k + l)) :
    finrank ℝ (LinearMap.range (shuffleHilbertRep k (seminormalOrthogonalBlockRep q ν) x)) =
      finrank ℝ (LinearMap.range (shuffleRep k (seminormalBlockRep (fun _ hd _ =>
          additiveContent_natCast_ne_zero_of_pos (sq_pos_of_ne_zero q.ne_zero) hd) ν) x)) := by
  set D := seminormalOrthonormalEquiv (sq_pos_of_ne_zero q.ne_zero) (ofPartition ν)
  let E : (ShuffleMask k l → StandardYoungTableau (ofPartition ν) → ℝ) ≃ₗ[ℝ]
      PiLp 2 fun _ : ShuffleMask k l => EuclideanSpace ℝ (StandardYoungTableau (ofPartition ν)) :=
    (LinearEquiv.piCongrRight fun _ => D).trans (WithLp.linearEquiv 2 ℝ _).symm
  have h := compLeft_comp_shuffleRep (k := k) D.toLinearMap
    (fun i => LinearMap.ext fun φ =>
      (seminormalOrthogonalBlockRep_seminormalOrthonormalEquiv ν _ φ).symm) x
  have hEf (f) : WithLp.ofLp (E f) = D.toLinearMap.compLeft (ShuffleMask k l) f := by
    funext S
    simp [E]
  have hE : shuffleHilbertRep k (seminormalOrthogonalBlockRep q ν) x ∘ₗ E.toLinearMap =
      E.toLinearMap ∘ₗ shuffleRep k (seminormalBlockRep (fun _ hd _ =>
          additiveContent_natCast_ne_zero_of_pos (sq_pos_of_ne_zero q.ne_zero) hd) ν) x := by
    refine LinearMap.ext fun f => PiLp.ext fun S => ?_
    rw [LinearMap.comp_apply, shuffleHilbertRep_apply]
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hEf] using
      (congrFun (LinearMap.congr_fun h f) S).symm
  exact LinearMap.finrank_range_eq_of_comp_eq _ E E.surjective hE

end Real

end TauCeti.TypeAHeckeAlgebra
