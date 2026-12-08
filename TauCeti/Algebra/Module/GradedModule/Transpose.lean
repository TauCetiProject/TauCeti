/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.EulerCharacteristic
public import TauCeti.Algebra.Module.GradedModule.Finsupp
import TauCeti.LinearAlgebra.Finsupp.LSum
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Graded homology of complexes with transposed matrices

Let `I` be a finite set of generators graded by `g : I → ι`, and let `d` be an endomorphism of the
free module `I →₀ K` over a field `K` which is homogeneous of degree `r` for the grading
`TauCeti.InternalGrading.finsupp K g`. Let `d'` be an endomorphism of `I' →₀ K` whose matrix is the
transpose of that of `d`, after relabelling the generators along an equivalence `e : I' ≃ I`: the
coefficient of `i'` in `d' j'` is the coefficient of `e j'` in `d (e i')`. Such pairs arise when
every count from `x` to `y` is read as a count from `y` to `x`, as for the Heegaard Floer complexes
of a three-manifold and of the same manifold with the reversed orientation.

Grade `I'` by the negated degrees `i' ↦ -g (e i')`. Then `d'` is homogeneous of the same degree
`r` (`TauCeti.InternalGrading.isHomogeneous_finsupp_neg_of_transpose`), and when both maps square
to zero, the homology of `d'` in degree `q` has the dimension of the homology of `d` in degree `-q`
(`TauCeti.InternalGrading.finrank_homology_finsupp_piece_neg_eq_of_transpose`). This is the
dimension count behind the duality between the homology of the transposed complex and the
cohomology of the original one, degree by degree: over a field the cohomology of a complex of
finite-dimensional spaces in degree `-q` has the dimension of its homology in degree `-q`.

The proof compares blocks. The block of `d` from the degree-`p` generators to the
degree-`(p + r)` generators and the block of `d'` from the degree-`(-(p + r))` generators to the
degree-`(-p)` generators have transposed matrices, so they have the same rank
(`TauCeti.InternalGrading.finrank_map_finsupp_piece_neg_eq_of_transpose`, through Mathlib's
`Matrix.rank_transpose`). The homology in each degree is the number of generators of that degree
minus the ranks of the two blocks meeting it
(`TauCeti.InternalGrading.finrank_piece_eq_finrank_homology_piece_add`), and the negation of
degrees exchanges the two blocks meeting degree `q` for `d'` with the two blocks meeting degree
`-q` for `d`.

## Main results

* `TauCeti.InternalGrading.isHomogeneous_finsupp_neg_of_transpose`: the transposed map is
  homogeneous of the same degree for the negated grading.
* `TauCeti.InternalGrading.finrank_map_finsupp_piece_neg_eq_of_transpose`: the blocks of the two
  maps between corresponding degrees have the same rank.
* `TauCeti.InternalGrading.finrank_homology_finsupp_piece_neg_eq_of_transpose`: the homology of the
  transposed complex in degree `q` has the dimension of the homology of the original complex in
  degree `-q`.
-/

public section

open Module

namespace TauCeti.InternalGrading

variable {K ι I I' : Type*} [Field K] [AddCommGroup ι] [DecidableEq ι] {g : I → ι} (e : I' ≃ I)
  {r : ι} {d : (I →₀ K) →ₗ[K] I →₀ K} {d' : (I' →₀ K) →ₗ[K] I' →₀ K}

/-- **The transposed map is homogeneous for the negated grading.** If `d` is homogeneous of degree
`r` for the grading of `I →₀ K` by `g`, and the coefficient of `i'` in `d' j'` is the coefficient
of `e j'` in `d (e i')`, then `d'` is homogeneous of degree `r` for the grading of `I' →₀ K` by
`i' ↦ -g (e i')`. -/
theorem isHomogeneous_finsupp_neg_of_transpose
    (hhom : LinearMap.IsHomogeneous d (finsupp K g).piece (finsupp K g).piece r)
    (htr : ∀ i' j', d' (Finsupp.single j' 1) i' = d (Finsupp.single (e i') 1) (e j')) :
    LinearMap.IsHomogeneous d' (finsupp K fun i' => -g (e i')).piece
      (finsupp K fun i' => -g (e i')).piece r := by
  refine LinearMap.isHomogeneous_def.2 fun q c hc => ?_
  rw [mem_finsupp_piece_iff] at hc ⊢
  intro i' hi'
  rw [d'.apply_apply_eq_finsuppSum_mul, Finsupp.sum] at hi'
  obtain ⟨j', -, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi'
  rw [RingHom.id_apply, htr] at hj'
  -- The coefficient of `e j'` in `d (e i')` is nonzero, so `e j'` has degree `g (e i') + r`.
  have hdeg : g (e j') = g (e i') + r := mem_finsupp_piece_iff.mp
    (hhom.map_mem (single_mem_finsupp_piece (e i') 1)) (e j') (right_ne_zero_of_mul hj')
  rw [← hc j' (left_ne_zero_of_mul hj'), hdeg]
  abel

/-- **Transposed blocks have the same rank.** If `d` is homogeneous of degree `r` for the grading
by `g` and `d'` is its transpose along `e`, then the image under `d'` of the generators of degree
`-(p + r)` for the negated grading has the dimension of the image under `d` of the generators of
degree `p`: the two blocks, from degree `p` to degree `p + r` and from the generators of degree
`p + r` back to those of degree `p`, have transposed matrices. -/
theorem finrank_map_finsupp_piece_neg_eq_of_transpose [Finite I]
    (hhom : LinearMap.IsHomogeneous d (finsupp K g).piece (finsupp K g).piece r)
    (htr : ∀ i' j', d' (Finsupp.single j' 1) i' = d (Finsupp.single (e i') 1) (e j')) (p : ι) :
    finrank K (((finsupp K fun i' => -g (e i')).piece (-(p + r))).map d') =
      finrank K (((finsupp K g).piece p).map d) := by
  classical
  have := Finite.of_equiv I e.symm
  have := Fintype.ofFinite I
  have := Fintype.ofFinite I'
  have hhom' := isHomogeneous_finsupp_neg_of_transpose e hhom htr
  have hmem : ∀ x ∈ (finsupp K g).piece p, d x ∈ (finsupp K g).piece (p + r) :=
    fun _ hx => hhom.map_mem hx
  have hmem' : ∀ x ∈ (finsupp K fun i' => -g (e i')).piece (-(p + r)),
      d' x ∈ (finsupp K fun i' => -g (e i')).piece (-p) := fun _ hx => by
    simpa using hhom'.map_mem hx
  -- The ranks of the restrictions of `d` and `d'` to the pieces are those of the blocks.
  rw [← (Submodule.comapSubtypeEquivOfLe (Submodule.map_le_iff_le_comap.2 hmem)).finrank_eq,
    ← (Submodule.comapSubtypeEquivOfLe (Submodule.map_le_iff_le_comap.2 hmem')).finrank_eq,
    ← LinearMap.range_restrict d hmem, ← LinearMap.range_restrict d' hmem']
  -- The generators of degree `-p` and `-(p + r)` for the negated grading are relabelled along `e`
  -- as the generators of degree `p` and `p + r`.
  let σ : {i' // -g (e i') = -p} ≃ {i // g i = p} := e.subtypeEquiv fun _ => neg_inj
  let τ : {i' // -g (e i') = -(p + r)} ≃ {i // g i = p + r} := e.subtypeEquiv fun _ => neg_inj
  refine LinearMap.finrank_range_eq_of_toMatrix_eq_transpose (c := finsuppPieceBasis K g p)
    (c' := finsuppPieceBasis K g (p + r))
    (e := (finsuppPieceBasis K (fun i' => -g (e i')) (-p)).reindex σ)
    (e' := (finsuppPieceBasis K (fun i' => -g (e i')) (-(p + r))).reindex τ) ?_
  ext i j
  simp [LinearMap.toMatrix_apply, σ, τ, htr]

/-- **The graded homology of the transposed complex.** Let `d` be a square-zero endomorphism of
`I →₀ K`, homogeneous of degree `r` for the grading by `g`, and let `d'` be its transpose along
`e : I' ≃ I`, also squaring to zero. Grading `I'` by `i' ↦ -g (e i')`, for which `d'` is
homogeneous of degree `r` (`TauCeti.InternalGrading.isHomogeneous_finsupp_neg_of_transpose`), the
homology of `d'` in degree `q` has the dimension of the homology of `d` in degree `-q`. -/
theorem finrank_homology_finsupp_piece_neg_eq_of_transpose [Finite I]
    (hhom : LinearMap.IsHomogeneous d (finsupp K g).piece (finsupp K g).piece r)
    (hd : d ∘ₗ d = 0)
    (htr : ∀ i' j', d' (Finsupp.single j' 1) i' = d (Finsupp.single (e i') 1) (e j'))
    (hd' : d' ∘ₗ d' = 0) (q : ι) :
    finrank K (((finsupp K fun i' => -g (e i')).homology
        (isHomogeneous_finsupp_neg_of_transpose e hhom htr) hd').piece q) =
      finrank K (((finsupp K g).homology hhom hd).piece (-q)) := by
  have := Finite.of_equiv I e.symm
  have hhom' := isHomogeneous_finsupp_neg_of_transpose e hhom htr
  have h' := (finsupp K fun i' => -g (e i')).finrank_piece_eq_finrank_homology_piece_add hhom' hd' q
  have h := (finsupp K g).finrank_piece_eq_finrank_homology_piece_add hhom hd (-q)
  -- The boundaries of each degree are the images of the pieces one step below.
  have hB₁' : (finsupp K fun i' => -g (e i')).piece q ⊓ LinearMap.range d' =
      ((finsupp K fun i' => -g (e i')).piece (-(-q + r))).map d' := by
    rw [hhom'.map_piece_eq_inf_range, neg_add, neg_neg, neg_add_cancel_right]
  have hB₂' : (finsupp K fun i' => -g (e i')).piece (q + r) ⊓ LinearMap.range d' =
      ((finsupp K fun i' => -g (e i')).piece (-(-q - r + r))).map d' := by
    rw [hhom'.map_piece_eq_inf_range, sub_add_cancel, neg_neg]
  have hB₁ :
      (finsupp K g).piece (-q) ⊓ LinearMap.range d = ((finsupp K g).piece (-q - r)).map d := by
    rw [hhom.map_piece_eq_inf_range, sub_add_cancel]
  have hB₂ :
      (finsupp K g).piece (-q + r) ⊓ LinearMap.range d = ((finsupp K g).piece (-q)).map d := by
    rw [hhom.map_piece_eq_inf_range]
  -- The generators of degree `q` for the negated grading are those of degree `-q` for `g`.
  have hV : finrank K ((finsupp K fun i' => -g (e i')).piece q) =
      finrank K ((finsupp K g).piece (-q)) := by
    rw [finrank_finsupp_piece, finrank_finsupp_piece]
    exact Nat.card_congr (e.subtypeEquiv fun _ => neg_eq_iff_eq_neg)
  rw [hB₁', hB₂', finrank_map_finsupp_piece_neg_eq_of_transpose e hhom htr,
    finrank_map_finsupp_piece_neg_eq_of_transpose e hhom htr] at h'
  rw [hB₁, hB₂] at h
  omega

end TauCeti.InternalGrading
