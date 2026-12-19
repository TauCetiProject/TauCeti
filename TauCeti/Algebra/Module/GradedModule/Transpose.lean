/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Dual.Pairing
public import TauCeti.Algebra.Module.GradedModule.Finsupp
import TauCeti.LinearAlgebra.Finsupp.LSum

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

The proof is the special case of complexes in duality
(`TauCeti.Algebra.Module.GradedModule.Dual.Pairing`). The coordinate pairing
`⟨v, w⟩ = ∑ i', v i' * w (e i')` of `I' →₀ K` with `I →₀ K` pairs the degree-`q` generators of
`I'` for the negated grading with the degree-`(-q)` generators of `I` along `e`, so it is
nondegenerate between those pieces, and a map and its transpose are adjoint for it. The rank of
the blocks (`TauCeti.InternalGrading.finrank_map_finsupp_piece_neg_eq_of_transpose`) and the
homology count then come from `TauCeti.InternalGrading.finrank_map_piece_eq_of_pairing` and
`TauCeti.InternalGrading.finrank_homology_piece_eq_of_pairing` with the shift `c = 0`.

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

/-- The coordinate pairing `⟨v, w⟩ = ∑ i', v i' * w (e i')` of `I' →₀ K` with `I →₀ K`, for which
a map and its transpose along `e` are adjoint. -/
private noncomputable def transposePairing : (I' →₀ K) →ₗ[K] (I →₀ K) →ₗ[K] K :=
  Finsupp.linearCombination K fun i' => FunLike.evalLinearMap K (I →₀ K) (e i')

/-- The coordinate pairing with a basis vector of `I →₀ K` reads off a coordinate. -/
private theorem transposePairing_single_right (v : I' →₀ K) (i' : I') :
    transposePairing e v (Finsupp.single (e i') 1) = v i' := by
  classical
  simp [transposePairing, Finsupp.linearCombination_apply, Finsupp.single_apply_left e.injective,
    Finsupp.single_apply, eq_comm]

/-- The coordinate pairing of a basis vector of `I' →₀ K` reads off a coordinate. -/
private theorem transposePairing_single_left (i' : I') (w : I →₀ K) :
    transposePairing e (Finsupp.single i' 1) w = w (e i') := by
  simp [transposePairing]

/-- A map and its transpose along `e` are adjoint for the coordinate pairing. -/
private theorem transposePairing_map
    (htr : ∀ i' j', d' (Finsupp.single j' 1) i' = d (Finsupp.single (e i') 1) (e j'))
    (v : I' →₀ K) (w : I →₀ K) : transposePairing e (d' v) w = transposePairing e v (d w) := by
  suffices (transposePairing e).comp d' = (transposePairing e).compl₂ d from
    LinearMap.congr_fun₂ this v w
  ext j' i
  obtain ⟨i', rfl⟩ := e.surjective i
  simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, Finsupp.lsingle_apply,
    transposePairing_single_left, transposePairing_single_right, htr]

/-- The coordinate pairing is nondegenerate on the degree-`q` piece of `I' →₀ K` for the negated
grading: a vector of that piece is detected by the basis vectors of degree `-q` of `I →₀ K`. -/
private theorem eq_zero_of_forall_transposePairing_eq_zero_left {q : ι} {v : I' →₀ K}
    (hv : v ∈ (finsupp K fun i' => -g (e i')).piece q)
    (h : ∀ w ∈ (finsupp K g).piece (0 - q), transposePairing e v w = 0) : v = 0 := by
  ext i'
  by_contra hi'
  have hdeg : g (e i') = 0 - q := by
    rw [zero_sub, ← mem_finsupp_piece_iff.mp hv i' hi', neg_neg]
  have h₀ := h _ (hdeg ▸ single_mem_finsupp_piece (g := g) (e i') (1 : K))
  rw [transposePairing_single_right] at h₀
  exact hi' h₀

/-- The coordinate pairing is nondegenerate on the degree-`(-q)` piece of `I →₀ K`: a vector of
that piece is detected by the basis vectors of degree `q` of `I' →₀ K` for the negated grading. -/
private theorem eq_zero_of_forall_transposePairing_eq_zero_right {q : ι} {w : I →₀ K}
    (hw : w ∈ (finsupp K g).piece (0 - q))
    (h : ∀ v ∈ (finsupp K fun i' => -g (e i')).piece q, transposePairing e v w = 0) :
    w = 0 := by
  ext i
  by_contra hi
  have hdeg : -g (e (e.symm i)) = q := by
    rw [e.apply_symm_apply, mem_finsupp_piece_iff.mp hw i hi, zero_sub, neg_neg]
  have h₀ := h _ (hdeg ▸ single_mem_finsupp_piece (g := fun i' => -g (e i')) (e.symm i) (1 : K))
  rw [transposePairing_single_left, e.apply_symm_apply] at h₀
  exact hi h₀

/-- **Transposed blocks have the same rank.** If `d` is homogeneous of degree `r` for the grading
by `g` and `d'` is its transpose along `e`, then the image under `d'` of the generators of degree
`-(p + r)` for the negated grading has the dimension of the image under `d` of the generators of
degree `p`: the two blocks, from degree `p` to degree `p + r` and from the generators of degree
`p + r` back to those of degree `p`, are adjoint for the coordinate pairing. -/
theorem finrank_map_finsupp_piece_neg_eq_of_transpose [Finite I]
    (hhom : LinearMap.IsHomogeneous d (finsupp K g).piece (finsupp K g).piece r)
    (htr : ∀ i' j', d' (Finsupp.single j' 1) i' = d (Finsupp.single (e i') 1) (e j')) (p : ι) :
    finrank K (((finsupp K fun i' => -g (e i')).piece (-(p + r))).map d') =
      finrank K (((finsupp K g).piece p).map d) := by
  have h := finrank_map_piece_eq_of_pairing
    (fun _ _ hv => eq_zero_of_forall_transposePairing_eq_zero_left e hv)
    (fun _ _ hw => eq_zero_of_forall_transposePairing_eq_zero_right e hw)
    (fun _ => inferInstance) (isHomogeneous_finsupp_neg_of_transpose e hhom htr) hhom
    (transposePairing_map e htr) (-(p + r))
  rwa [show (0 : ι) - (-(p + r) + r) = p by abel] at h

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
  rw [show -q = (0 : ι) - q from (zero_sub q).symm]
  exact finrank_homology_piece_eq_of_pairing
    (fun _ _ hv => eq_zero_of_forall_transposePairing_eq_zero_left e hv)
    (fun _ _ hw => eq_zero_of_forall_transposePairing_eq_zero_right e hw)
    (fun _ => inferInstance) _ hhom hd' hd (transposePairing_map e htr) q

end TauCeti.InternalGrading
