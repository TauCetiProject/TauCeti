/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.AtomicModel.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.SchurElement
public import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
import TauCeti.Algebra.TypeAHeckeAlgebra.AtomicModel.Jimbo
import TauCeti.Algebra.TypeAHeckeAlgebra.Regular.Projector
import TauCeti.Algebra.TypeAHeckeAlgebra.Seminormal.Character
import TauCeti.LinearAlgebra.Matrix.Rank.Continuous
import TauCeti.LinearAlgebra.Trace.Idempotent
import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic

/-!
# The Schur expansion of the atomic trace on positive letters

Let `ι` be a finite linearly ordered alphabet of positive letters with weights `p : ι → R`. The
atomic trace `x ↦ tr (ρ(x) * D)` on the Hecke algebra on `n` strands is a trace form, so on a
split semisimple fibre it is a combination of the irreducible characters `χ^λ`. Its coefficients
are the values `s_λ(p)` of the Schur polynomials:

`tr (ρ(x) * D) = ∑_λ s_λ(p) χ^λ(x)`.

This is the character form of the decomposition of tensor space under the Hecke algebra (quantum
Schur–Weyl duality): `S^λ` occurs in the span of the words with a given content as often as there
are semistandard tableaux of shape `λ` with that content. This file proves it over a field of
characteristic zero at `q = 1` and over `ℝ` at every `q > 0`; the case of an arbitrary commutative
ring follows by polynomiality.

At `q = 1` the atomic model is conjugate to the permutation of the letters of a word, so the trace
of `T_σ` is the power-sum product over the cycle type of `σ`, and the expansion is Frobenius's
formula. The coefficient of `χ^λ` at `q > 0` is the atomic trace of a path idempotent `e_t` of shape
`λ`. The action preserves the content of a word, that is, the multiset of its letters
(`TauCeti.TypeAHeckeAlgebra.signedChecked_single_apply_eq_zero`), so this coefficient is the sum
over the contents `d` of `∏_(a ∈ d) p_a` times the rank of the idempotent by which `e_t` acts on
the words of content `d`. These idempotents vary continuously with `q > 0`, by the continuity of
the path projectors on the regular carrier, so their ranks do not depend on `q`.

## Main results

* `TauCeti.TypeAHeckeAlgebra.signedChecked_single_apply_eq_zero`: the signed checked
  representation preserves the content of words.
* `TauCeti.TypeAHeckeAlgebra.atomicTrace_one_Tw`: at `q = 1` the atomic trace of `T_σ` on positive
  letters is the power-sum product over the cycle type of `σ`.
* `TauCeti.TypeAHeckeAlgebra.atomicTrace_one_eq_sum_aeval_schurPoly_mul_seminormalCharacter`,
  `TauCeti.TypeAHeckeAlgebra.atomicTrace_eq_sum_aeval_schurPoly_mul_seminormalCharacter`: the Schur
  expansion of the atomic trace at `q = 1` and at real `q > 0`.

## References

* A. Ram, *A Frobenius formula for the characters of the Hecke algebras*, Invent. Math. 106
  (1991), 461–488, for the decomposition of the weighted trace on tensor space.
* M. Jimbo, *A q-analogue of U(gl(N+1)), Hecke algebra, and the Yang-Baxter equation*, Lett.
  Math. Phys. 11 (1986), 247–252.
-/

public section

open Finsupp Finset

namespace TauCeti.TypeAHeckeAlgebra

/-! ### The content of a word -/

section Content

variable {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι] (pos : ι → Prop) [DecidablePred pos]
  (q : Rˣ) {n : ℕ}

/-- **The signed checked representation preserves contents**: the coefficient of a word `u` in the
image of a word `w` vanishes unless `u` and `w` have the same letters with the same
multiplicities. -/
theorem signedChecked_single_apply_eq_zero (x : TypeAHeckeAlgebra R q n) {u w : Fin n → ι}
    (h : univ.val.map u ≠ univ.val.map w) : signedChecked pos q x (single w 1) u = 0 := by
  -- The words with the content of `w` span an invariant submodule.
  let N : Submodule R ((Fin n → ι) →₀ R) :=
    Finsupp.supported R R {v | univ.val.map v = univ.val.map w}
  have hT (i : Fin (n - 1)) : N ≤ N.comap (signedChecked pos q (T q i)) := by
    simp only [N, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    have hswap : univ.val.map (v ∘ Equiv.swap (BraidGroup.strand i) (BraidGroup.strandSucc i)) =
        univ.val.map w := by
      rw [← hv.out, ← Multiset.map_map, Multiset.map_univ_val_equiv]
    have h₁ := Submodule.subset_span (R := R) (Set.mem_image_of_mem (fun v ↦ single v (1 : R)) hv)
    have h₂ := Submodule.subset_span (R := R) (Set.mem_image_of_mem (fun v ↦ single v (1 : R))
      (show _ ∈ {v : Fin n → ι | univ.val.map v = univ.val.map w} from hswap))
    simp only [SetLike.mem_coe, Submodule.mem_comap]
    by_cases hv' : v (BraidGroup.strand i) = v (BraidGroup.strandSucc i)
    · rw [signedChecked_T_single_of_eq pos hv']
      exact Submodule.smul_mem _ _ h₁
    · rw [signedChecked_T_single_of_ne pos hv']
      exact sub_mem (Submodule.smul_mem _ _ h₁) h₂
  have hx : x ∈ Algebra.adjoin R (Set.range (T (n := n) q)) := by
    rw [adjoin_range_T]
    trivial
  have hN : N ≤ N.comap (signedChecked pos q x) := by
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact hT i
    | algebraMap r =>
      intro v hv
      rw [Submodule.mem_comap, AlgHom.commutes, Module.algebraMap_end_apply]
      exact N.smul_mem r hv
    | add x y _ _ hx hy =>
      intro v hv
      rw [Submodule.mem_comap, map_add, LinearMap.add_apply]
      exact N.add_mem (hx hv) (hy hv)
    | mul x y _ _ hx hy =>
      intro v hv
      rw [Submodule.mem_comap, map_mul, mul_apply_eq_comp]
      exact hx (hy hv)
  have hw : single w (1 : R) ∈ N := Finsupp.single_mem_supported R 1 rfl
  exact (Finsupp.mem_supported' R _).1 (hN hw) u h

end Content

/-! ### The parameter one -/

section One

variable {ι : Type*} [LinearOrder ι] {n : ℕ}

/-- At `q = 1` the element `T_σ` acts in the Jimbo representation by permuting the letters of a
word. -/
private theorem jimbo_one_Tw_single {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin n))
    (w : Fin n → ι) :
    jimbo ι (1 : Rˣ) (Tw 1 (permCoxeterSystem n) σ) (single w 1) = single (w ∘ ⇑σ⁻¹) 1 := by
  induction σ using (permCoxeterSystem n).simple_induction_left with
  | one => simp
  | mul_simple_left σ i ih =>
    rw [← Tw_mul_Tw_of_eq_inv _ inv_one.symm, map_mul, mul_apply_eq_comp, ih, Tw_simple,
      jimbo_T, KnotTheory.jimboGenerator_single_one, mul_inv_rev, permCoxeterSystem_simple,
      BraidGroup.transposition_eq_swap, Equiv.swap_inv, Equiv.Perm.coe_mul, ← Function.comp_assoc]
    split_ifs with h
    · rw [Units.val_one, one_smul, Equiv.comp_swap_eq_update, h, Function.update_eq_self, ← h,
        Function.update_eq_self]
    · rfl
    · simp

variable [Fintype ι]

/-- **The atomic trace at `q = 1`**: on an alphabet of positive letters with weights `p`, the
atomic trace of `T_σ` is the power-sum product over the cycle type of `σ`, evaluated at `p`. -/
theorem atomicTrace_one_Tw {R : Type*} [CommRing R] (p : ι → R) (σ : Equiv.Perm (Fin n)) :
    atomicTrace (fun _ ↦ True) (1 : Rˣ) p n (Tw 1 (permCoxeterSystem n) σ) =
      MvPolynomial.aeval p (MvPolynomial.psumPart ι R σ.partition) := by
  classical
  have h := atomicTrace_eq_trace_jimbo (fun _ : ι ↦ True) (fun _ ↦ trivial)
    (OrderIso.refl ιᵒᵈ) (1 : Rˣ) (p ∘ OrderDual.ofDual) (Tw 1 (permCoxeterSystem n) σ)
  simp only [OrderIso.refl_apply, Function.comp_apply, OrderDual.ofDual_toDual] at h
  rw [h, LinearMap.trace_eq_matrix_trace R Finsupp.basisSingleOne,
    psumPart_partition_eq_sum_prod_X, map_sum, Finset.sum_filter]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, mul_apply_eq_comp,
    Finsupp.coe_basisSingleOne, productDensity_single_one, map_smul, jimbo_one_Tw_single]
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) OrderDual.ofDual) _ _ fun w ↦ ?_
  have hw : w = w ∘ ⇑σ⁻¹ ↔ (OrderDual.ofDual ∘ w) ∘ σ = OrderDual.ofDual ∘ w := by
    rw [Function.comp_assoc, OrderDual.ofDual.injective.comp_left.eq_iff, Equiv.Perm.inv_def,
      eq_comm, Equiv.comp_symm_eq, eq_comm]
  have harr : Equiv.arrowCongr (Equiv.refl _) OrderDual.ofDual w = OrderDual.ofDual ∘ w := rfl
  simp only [harr, smul_apply, Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply,
    Finsupp.single_apply, hw]
  split_ifs <;> simp

variable {K : Type*} [Field K] [CharZero K]

/-- **The Schur expansion of the atomic trace at `q = 1`**, over a field of characteristic zero:
`tr (ρ(x) * D) = ∑_λ s_λ(p) χ^λ(x)`. This is Frobenius's formula. -/
theorem atomicTrace_one_eq_sum_aeval_schurPoly_mul_seminormalCharacter
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent (((1 : Kˣ) : K) ^ 2) d ≠ 0) (p : ι → K)
    (x : TypeAHeckeAlgebra K (1 : Kˣ) n) :
    atomicTrace (fun _ ↦ True) (1 : Kˣ) p n x =
      ∑ l : n.Partition, MvPolynomial.aeval p (schurPoly ι K l) * seminormalCharacter hn l x := by
  suffices h : atomicTrace (fun _ ↦ True) (1 : Kˣ) p n =
      ∑ l : n.Partition, MvPolynomial.aeval p (schurPoly ι K l) • seminormalCharacter hn l by
    simpa using LinearMap.congr_fun h x
  refine (basisTw 1 (permCoxeterSystem n)).ext fun σ ↦ ?_
  have hσ : ConjClasses.mk σ = partitionEquivConjClasses n
      ((partitionEquivConjClasses n).symm (ConjClasses.mk σ)) :=
    ((partitionEquivConjClasses n).apply_symm_apply _).symm
  have hχ (l : n.Partition) :
      seminormalCharacter hn l (Tw 1 (permCoxeterSystem n) σ) = (spechtChar l σ : K) := by
    rw [← character_groupRepresentationEquiv_seminormalBlockRep_one, Representation.character,
      groupRepresentationEquiv_apply, trace_seminormalBlockRep]
  simp only [coe_basisTw, atomicTrace_one_Tw, LinearMap.sum_apply, LinearMap.smul_apply, hχ]
  rw [← psumPart_eq_psumPart_partition K hσ, psumPart_eq_sum_spechtCharValue_smul_schurPoly,
    map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [spechtCharValue_eq_spechtChar l _ hσ, map_zsmul, zsmul_eq_mul, smul_eq_mul, mul_comm]

end One

/-! ### Positive real parameters -/

section Real

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {n : ℕ}

/-- The matrix of a Hecke element on the words in positive letters. -/
private noncomputable def wordMatrix (q : ℝˣ) :
    TypeAHeckeAlgebra ℝ q n →ₐ[ℝ] Matrix (Fin n → ι) (Fin n → ι) ℝ :=
  (LinearMap.toMatrixAlgEquiv Finsupp.basisSingleOne).toAlgHom.comp
    (signedChecked (fun _ : ι ↦ True) q)

private theorem wordMatrix_apply (q : ℝˣ) (x : TypeAHeckeAlgebra ℝ q n) (u w : Fin n → ι) :
    wordMatrix q x u w = signedChecked (fun _ : ι ↦ True) q x (single w 1) u := by
  simp [wordMatrix, LinearMap.toMatrixAlgEquiv_apply]

/-- The diagonal projection onto the words of content `d`. -/
private def contentProj (d : Multiset ι) : Matrix (Fin n → ι) (Fin n → ι) ℝ :=
  Matrix.diagonal fun w ↦ if univ.val.map w = d then 1 else 0

private theorem isIdempotentElem_contentProj (d : Multiset ι) :
    IsIdempotentElem (contentProj (n := n) d) := by
  simp [IsIdempotentElem, contentProj, Matrix.diagonal_mul_diagonal]

private theorem commute_wordMatrix_contentProj (q : ℝˣ) (x : TypeAHeckeAlgebra ℝ q n)
    (d : Multiset ι) : Commute (wordMatrix q x) (contentProj d) := by
  ext u w
  rw [contentProj, Matrix.mul_diagonal, Matrix.diagonal_mul, wordMatrix_apply]
  by_cases h : univ.val.map u = univ.val.map w
  · rw [h, mul_comm]
  · rw [signedChecked_single_apply_eq_zero _ q x h, zero_mul, mul_zero]

/-- The atomic trace, grouped by the contents of the words. -/
private theorem atomicTrace_eq_sum_content (q : ℝˣ) (p : ι → ℝ) (x : TypeAHeckeAlgebra ℝ q n) :
    atomicTrace (fun _ ↦ True) q p n x =
      ∑ d ∈ univ.image fun w : Fin n → ι ↦ univ.val.map w,
        (d.map p).prod * (wordMatrix q x * contentProj d).trace := by
  rw [atomicTrace_eq_sum, ← Finset.sum_fiberwise_of_maps_to
    (fun w _ ↦ Finset.mem_image_of_mem (fun w : Fin n → ι ↦ univ.val.map w) (mem_univ w))]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Matrix.trace, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Matrix.diag_apply, contentProj, Matrix.mul_diagonal, wordMatrix_apply]
  split_ifs with h
  · rw [← h, Multiset.map_map, mul_one, mul_comm]
    rfl
  · simp

/-- The matrix of `T_σ` on words varies continuously with the parameter. -/
private theorem continuous_wordMatrix_Tw {X : Type*} [TopologicalSpace X] {q : X → ℝˣ}
    (hq : Continuous fun t ↦ (q t : ℝ)) (σ : Equiv.Perm (Fin n)) :
    Continuous fun t ↦ wordMatrix (ι := ι) (q t) (Tw (q t) (permCoxeterSystem n) σ) := by
  have hinv : Continuous fun t ↦ (((q t)⁻¹ : ℝˣ) : ℝ) := by
    simp only [Units.val_inv_eq_inv_val]
    exact hq.inv₀ fun t ↦ (q t).ne_zero
  have hT (i : Fin (n - 1)) : Continuous fun t ↦ wordMatrix (ι := ι) (q t) (T (q t) i) := by
    refine continuous_matrix fun u w ↦ ?_
    simp only [wordMatrix_apply]
    by_cases h : w (BraidGroup.strand i) = w (BraidGroup.strandSucc i)
    · simp only [signedChecked_T_single_of_eq _ h, ↓reduceIte, smul_apply, smul_eq_mul]
      fun_prop
    · simp only [signedChecked_T_single_of_ne _ h, sub_apply, smul_apply, smul_eq_mul]
      split_ifs <;> fun_prop
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced σ
  simp only [Tw_wordProd _ hω, map_list_prod, List.map_map, Function.comp_def]
  exact continuous_list_prod _ fun i _ ↦ hT i

/-- The matrix of a path idempotent on words, read off its regular projector. -/
private theorem wordMatrix_seminormalPathIdempotent (q : ℝˣ) (hq : 0 < (q : ℝ))
    (hn : ∀ d : ℕ, 0 < d → d ≤ n + 1 → additiveContent ((q : ℝ) ^ 2) d ≠ 0)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    wordMatrix (ι := ι) q (seminormalPathIdempotent hn t) =
      ∑ σ, regularPathProjector ((q : ℝ) ^ 2) t σ 1 •
        wordMatrix q (Tw q (permCoxeterSystem (n + 1)) σ) := by
  conv_lhs => rw [← (basisTw q (permCoxeterSystem (n + 1))).sum_repr
    (seminormalPathIdempotent hn t)]
  simp only [map_sum, map_smul, coe_basisTw, regularPathProjector_eq_leftMulMatrix q hq hn,
    Algebra.leftMulMatrix_eq_repr_mul, Tw_one, mul_one]

omit [Fintype ι] in
/-- The atomic trace of a path idempotent does not depend on the positive real parameter. -/
private theorem atomicTrace_seminormalPathIdempotent_eq [Finite ι] (p : ι → ℝ) (q : ℝˣ)
    (hq : 0 < (q : ℝ))
    (hn : ∀ d : ℕ, 0 < d → d ≤ n + 1 → additiveContent ((q : ℝ) ^ 2) d ≠ 0)
    (hn₁ : ∀ d : ℕ, 0 < d → d ≤ n + 1 → additiveContent (((1 : ℝˣ) : ℝ) ^ 2) d ≠ 0)
    (t : Σ μ : (n + 1).Partition, StandardYoungTableau (YoungDiagram.ofPartition μ)) :
    atomicTrace (fun _ ↦ True) q p (n + 1) (seminormalPathIdempotent hn t) =
      atomicTrace (fun _ ↦ True) 1 p (n + 1) (seminormalPathIdempotent hn₁ t) := by
  have := Fintype.ofFinite ι
  let u (s : Set.Ioi (0 : ℝ)) : ℝˣ := Units.mk0 s s.property.ne'
  have hu : Continuous fun s ↦ (u s : ℝ) := continuous_subtypeVal
  have hus (s) : 0 < (u s : ℝ) := s.property
  let e (s : Set.Ioi (0 : ℝ)) := seminormalPathIdempotent
    (additiveContent_sq_ne_zero (m := n + 1) (hus s)) t
  -- The matrices of the path idempotents form a continuous family of idempotents.
  have hcont : Continuous fun s ↦ wordMatrix (ι := ι) (u s) (e s) := by
    simp only [e, wordMatrix_seminormalPathIdempotent _ (hus _)]
    refine continuous_finsetSum _ fun σ _ ↦ ?_
    have hreg : Continuous fun s ↦ regularPathProjector ((u s : ℝ) ^ 2) t :=
      (continuousOn_regularPathProjector t).comp_continuous (hu.pow 2) fun s ↦ pow_pos (hus s) 2
    exact (hreg.matrix_elem σ 1).smul (continuous_wordMatrix_Tw hu σ)
  have hidem (s) : IsIdempotentElem (wordMatrix (ι := ι) (u s) (e s)) :=
    ((completeOrthogonalIdempotents_seminormalPathIdempotent _).idem t).map _
  have : PreconnectedSpace (Set.Ioi (0 : ℝ)) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
  have key (d : Multiset ι) (s s' : Set.Ioi (0 : ℝ)) :
      (wordMatrix (u s) (e s) * contentProj d).trace =
        (wordMatrix (u s') (e s') * contentProj d).trace := by
    have hP (s) := (hidem s).mul_of_commute (commute_wordMatrix_contentProj (u s) (e s) d)
      (isIdempotentElem_contentProj d)
    rw [Matrix.IsIdempotentElem.trace_eq_rank (hP s), Matrix.IsIdempotentElem.trace_eq_rank (hP s')]
    exact congrArg _ ((hcont.mul continuous_const).continuousOn.matrix_rank_eq_of_isIdempotentElem
      (fun s _ ↦ hP s) isPreconnected_univ (Set.mem_univ s) (Set.mem_univ s'))
  have hval (s) (q' : ℝˣ) (h : u s = q')
      (hn' : ∀ d : ℕ, 0 < d → d ≤ n + 1 → additiveContent ((q' : ℝ) ^ 2) d ≠ 0) (d : Multiset ι) :
      (wordMatrix (u s) (e s) * contentProj d).trace =
        (wordMatrix q' (seminormalPathIdempotent hn' t) * contentProj d).trace := by
    subst h
    rfl
  have h (d : Multiset ι) := key d ⟨q, hq⟩ ⟨1, one_pos⟩
  simp only [hval ⟨q, hq⟩ q (Units.ext rfl) hn, hval ⟨1, one_pos⟩ 1 (Units.ext rfl) hn₁] at h
  simp only [atomicTrace_eq_sum_content, h]

/-- **The Schur expansion of the atomic trace at a positive real parameter**: on an alphabet of
positive letters with weights `p`, `tr (ρ(x) * D) = ∑_λ s_λ(p) χ^λ(x)`, the sum over the partitions
`λ` of `n`. -/
theorem atomicTrace_eq_sum_aeval_schurPoly_mul_seminormalCharacter {q : ℝˣ} (hq : 0 < (q : ℝ))
    (hn : ∀ d : ℕ, 0 < d → d ≤ n → additiveContent ((q : ℝ) ^ 2) d ≠ 0) (p : ι → ℝ)
    (x : TypeAHeckeAlgebra ℝ q n) :
    atomicTrace (fun _ ↦ True) q p n x =
      ∑ l : n.Partition, MvPolynomial.aeval p (schurPoly ι ℝ l) * seminormalCharacter hn l x := by
  have hn₁ := additiveContent_sq_ne_zero (q := ((1 : ℝˣ) : ℝ)) one_pos (m := n)
  have h1 := atomicTrace_one_eq_sum_aeval_schurPoly_mul_seminormalCharacter (ι := ι) hn₁ p
  cases n with
  | zero =>
    -- The Hecke algebra on no strands is spanned by `1`.
    have hx := (basisTw q (permCoxeterSystem 0)).sum_repr x
    rw [Fintype.sum_unique, coe_basisTw, Equiv.Perm.default_eq, Tw_one] at hx
    have h1 := h1 1
    simp only [atomicTrace_one, seminormalCharacter_one] at h1
    rw [← hx]
    simp only [map_smul, atomicTrace_one, seminormalCharacter_one, h1, Finset.smul_sum,
      mul_smul_comm]
  | succ n =>
    rw [apply_eq_sum_mul_seminormalCharacter hn (atomicTrace_mul_comm _ q p)
      (fun _ ↦ StandardYoungTableau.rowSuperstandard _)]
    refine Finset.sum_congr rfl fun l _ ↦ congrArg (· * _) ?_
    -- The coefficient of `χ^λ` is the one at `q = 1`.
    rw [atomicTrace_seminormalPathIdempotent_eq p q hq hn hn₁, h1, Finset.sum_eq_single l]
    · rw [seminormalCharacter_seminormalPathIdempotent_self, mul_one]
    · intro m _ hm
      rw [← mul_one (seminormalPathIdempotent hn₁ _),
        seminormalCharacter_seminormalPathIdempotent_mul hn₁ hm, mul_zero]
    · simp

end Real

end TauCeti.TypeAHeckeAlgebra
