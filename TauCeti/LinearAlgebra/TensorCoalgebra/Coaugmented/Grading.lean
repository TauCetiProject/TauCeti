/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Multilinear.Basic
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic
public import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.GradedCoderivation

/-!
# The internal total-degree grading of tensor words

The total-letter-degree pieces of the coaugmented tensor coalgebra form an internal direct
sum. Thus every tensor word has a unique finite decomposition by cohomological degree,
independently of its decomposition by tensor length. The empty word has degree zero.

Concatenation adds total degrees, so the pieces make the tensor words a graded monoid for their
concatenation product.

`TensorWords.grading` uses the existing `TensorWords.gradedPiece` submodules. Its Koszul
twist is the letterwise extension of the twist of the generating module. This identifies
the sign in the coalgebra coderivation equation with the sign of the total grading, and
allows the cofree bar comodule to use the tensor-product grading.

The independence proof uses degree projections obtained by extending multilinear maps on
homogeneous pieces. No freeness or flatness assumption on the generating module is needed.

## References

* E. Getzler and J. D. Jones, *A-infinity algebras and the cyclic bar complex*, Sections 1–2.
* B. Keller, *Introduction to A-infinity algebras and modules*, Section 3.6.
-/

public section

open scoped BigOperators DirectSum TensorProduct

namespace TauCeti.TensorWords

universe uR uM

variable {R : Type uR} {M : Type uM} [CommRing R] [AddCommGroup M] [Module R M]

private noncomputable def degreeProjection (G : InternalGrading R M ℤ) (p : ℤ) :
    TensorWords R M →ₗ[R] TensorWords R M :=
  DirectSum.toModule R ℕ _ fun n ↦ PiTensorProduct.lift
    (InternalGrading.multilinearFromPieces (fun _ : Fin n ↦ G) fun d ↦
      if ∑ i, d i = p then
        (of R M n).compMultilinearMap
          ((PiTensorProduct.tprod R).compLinearMap fun i ↦ (G.piece (d i)).subtype)
      else 0)

private theorem degreeProjection_of_tprod (G : InternalGrading R M ℤ) (p : ℤ) {n : ℕ}
    (d : Fin n → ℤ) (x : Fin n → M) (hx : ∀ i, x i ∈ G.piece (d i)) :
    degreeProjection G p (of R M n (PiTensorProduct.tprod R x)) =
      if ∑ i, d i = p then of R M n (PiTensorProduct.tprod R x) else 0 := by
  rw [degreeProjection, of_def, DirectSum.toModule_lof, PiTensorProduct.lift.tprod]
  have h := InternalGrading.multilinearFromPieces_apply (fun _ : Fin n ↦ G)
    (fun d ↦ if ∑ i, d i = p then
      (of R M n).compMultilinearMap
        ((PiTensorProduct.tprod R).compLinearMap fun i ↦ (G.piece (d i)).subtype)
      else 0) d (fun i ↦ ⟨x i, hx i⟩)
  rw [h]
  split <;> simp only [LinearMap.compMultilinearMap_apply,
    MultilinearMap.compLinearMap_apply, Submodule.subtype_apply, of_def,
    zero_apply]

private theorem degreeProjection_apply_of_mem (G : InternalGrading R M ℤ) {d : ℤ}
    {x : TensorWords R M} (hx : x ∈ gradedPiece G d) (p : ℤ) :
    degreeProjection G p x = if d = p then x else 0 := by
  refine gradedPiece_induction
    (motive := fun x ↦ degreeProjection G p x = if d = p then x else 0)
    hx ?_ (by simp) ?_ ?_
  · intro n degree x hx hdegree
    rw [degreeProjection_of_tprod G p degree x hx, hdegree]
  · intro x y _ _ hx hy
    simp only [map_add, hx, hy, ite_add_zero]
  · intro r x _ hx
    simp only [map_smul, hx, smul_ite, smul_zero]

/-- Distinct total-letter-degree pieces are independent, including in characteristic two. -/
theorem iSupIndep_gradedPiece (G : InternalGrading R M ℤ) : iSupIndep (gradedPiece G) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s x hx hsum p hp
  have h := congrArg (degreeProjection G p) hsum
  simp only [map_sum, map_zero] at h
  have hproj : ∑ q ∈ s, degreeProjection G p (x q) = x p := by
    rw [Finset.sum_eq_single p]
    · rw [degreeProjection_apply_of_mem G (hx p hp), ite_eq_left rfl]
    · intro q hq hqp
      rw [degreeProjection_apply_of_mem G (hx q hq), ite_eq_right hqp]
    · exact fun hnot ↦ (hnot hp).elim
  rwa [hproj] at h

/-- The total-degree pieces of the coaugmented tensor coalgebra form an internal direct sum. -/
theorem isInternal_gradedPiece (G : InternalGrading R M ℤ) :
    DirectSum.IsInternal (gradedPiece G) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_gradedPiece G) (iSup_gradedPiece_eq_top G)

/-- Tensor words graded by the sum of the cohomological degrees of their letters. -/
noncomputable def grading (G : InternalGrading R M ℤ) : InternalGrading R (TensorWords R M) ℤ where
  piece := gradedPiece G
  isInternal := isInternal_gradedPiece G

/-- The internal grading uses the total-letter-degree pieces. -/
@[simp]
theorem grading_piece (G : InternalGrading R M ℤ) : (grading G).piece = gradedPiece G := (rfl)

/-- Total-degree decomposition is available on the existing degree pieces. -/
noncomputable instance (G : InternalGrading R M ℤ) : DirectSum.Decomposition (gradedPiece G) :=
  (isInternal_gradedPiece G).chooseDecomposition

/-- The degree-`p` component of a homogeneous pure word is that word when its total degree is
`p`, and zero otherwise. -/
theorem coe_decompose_of_tprod (G : InternalGrading R M ℤ) {n : ℕ}
    (d : Fin n → ℤ) (x : Fin n → M) (hx : ∀ i, x i ∈ G.piece (d i)) (p : ℤ) :
    (DirectSum.decompose (gradedPiece G) (of R M n (PiTensorProduct.tprod R x)) p :
      TensorWords R M) =
        if ∑ i, d i = p then of R M n (PiTensorProduct.tprod R x) else 0 := by
  split_ifs with hp
  · subst p
    exact DirectSum.decompose_of_mem_same _ (mem_gradedPiece_of_tprod G x d hx)
  · exact DirectSum.decompose_of_mem_ne _ (mem_gradedPiece_of_tprod G x d hx) hp

/-- The empty word belongs to degree zero. -/
theorem one_mem_gradedPiece (G : InternalGrading R M ℤ) :
    (1 : TensorWords R M) ∈ gradedPiece G 0 := by
  rw [one_eq_of_zero]
  simpa using mem_gradedPiece_of_tprod G (fun i : Fin 0 ↦ i.elim0)
    (fun i : Fin 0 ↦ i.elim0) (fun i ↦ i.elim0)

/-- Concatenation of tensor words adds total letter degrees. -/
theorem mul_mem_gradedPiece (G : InternalGrading R M ℤ) {p q : ℤ} {u v : TensorWords R M}
    (hu : u ∈ gradedPiece G p) (hv : v ∈ gradedPiece G q) : u * v ∈ gradedPiece G (p + q) := by
  refine gradedPiece_induction (motive := fun u ↦ u * v ∈ gradedPiece G (p + q)) hu ?_
    (by simp) (fun a b _ _ ha hb ↦ by simpa only [add_mul] using add_mem ha hb)
    (fun r a _ ha ↦ by simpa only [smul_mul_assoc] using Submodule.smul_mem _ r ha)
  intro l d x hx hd
  refine gradedPiece_induction
    (motive := fun v ↦ of R M l (PiTensorProduct.tprod R x) * v ∈ gradedPiece G (p + q)) hv ?_
    (by simp) (fun a b _ _ ha hb ↦ by simpa only [mul_add] using add_mem ha hb)
    (fun r a _ ha ↦ by simpa only [mul_smul_comm] using Submodule.smul_mem _ r ha)
  intro n e y hy he
  have hsum : ∑ i, Fin.append d e i = p + q := by
    simp [Fin.sum_univ_add, hd, he]
  rw [of_tprod_mul_of_tprod, ← hsum]
  refine mem_gradedPiece_of_tprod G _ _ fun i ↦ ?_
  refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) i
  · simpa only [Fin.append_left] using hx i
  · simpa only [Fin.append_right] using hy i

/-- The concatenation product of tensor words is graded by total letter degree. -/
instance (G : InternalGrading R M ℤ) : SetLike.GradedMonoid (gradedPiece G) where
  one_mem := one_mem_gradedPiece G
  mul_mem _ _ _ _ := mul_mem_gradedPiece G

/-- The counit is supported in total cohomological degree zero. -/
theorem counit_eq_zero_of_mem_gradedPiece (G : InternalGrading R M ℤ) {p : ℤ}
    {w : TensorWords R M} (hw : w ∈ gradedPiece G p) (hp : p ≠ 0) :
    counit R M w = 0 := by
  refine gradedPiece_induction
    (motive := fun w ↦ counit R M w = 0) hw ?_ (map_zero _) ?_ ?_
  · intro n d x _ hd
    have hn : n ≠ 0 := by
      intro hn
      subst n
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at hd
      exact hp hd.symm
    exact counit_of_of_ne_zero R M hn _
  · intro x y _ _ hx hy
    simp only [map_add, hx, hy, add_zero]
  · intro r x _ hx
    simp only [map_smul, hx, smul_zero]

/-- The total-degree Koszul twist is exactly the letterwise Koszul twist. -/
@[simp]
theorem koszulTwist_grading (G : InternalGrading R M ℤ) (q : ℤ) :
    (grading G).koszulTwist q = map (G.koszulTwist q) := by
  apply InternalGrading.linearMap_ext (grading G)
  intro p x hx
  rw [InternalGrading.koszulTwist_apply_of_mem _ hx]
  exact (map_koszulTwist_apply_of_mem G (by simpa only [grading_piece] using hx) q).symm

/-- Letterwise Koszul twists compose by adding their parameters. -/
theorem map_koszulTwist_comp_map_koszulTwist (G : InternalGrading R M ℤ) (a b : ℤ) :
    map (G.koszulTwist a) ∘ₗ map (G.koszulTwist b) = map (R := R) (G.koszulTwist (a + b)) := by
  rw [← map_comp, InternalGrading.koszulTwist_comp]

/-- Letterwise Koszul twists compose by adding their parameters, pointwise. -/
theorem map_koszulTwist_map_koszulTwist (G : InternalGrading R M ℤ) (a b : ℤ)
    (w : TensorWords R M) :
    map (G.koszulTwist a) (map (G.koszulTwist b) w) = map (G.koszulTwist (a + b)) w := by
  rw [← LinearMap.comp_apply, map_koszulTwist_comp_map_koszulTwist]

/-- Twisting every letter of a block twists exactly that block of the ambient tuple. -/
theorem map_koszulTwist_subword (G : InternalGrading R M ℤ) (q : ℤ) {n : ℕ} (x : Fin n → M)
    (a b : ℕ) :
    map (G.koszulTwist q) (subword R x a b) = subword R (G.twistedTuple q x a b) a b := by
  rw [map_subword]
  by_cases h : a + b ≤ n
  · refine subword_congr R _ _ h h fun i hi ↦ ?_
    rw [InternalGrading.twistedTuple_apply_of_mem_Ico _ _ _ _ _ _
      ⟨by dsimp only; omega, by dsimp only; omega⟩]
  · rw [subword_eq_zero_of_lt_add R _ (by omega), subword_eq_zero_of_lt_add R _ (by omega)]

/-- Deconcatenation preserves total cohomological degree: the degrees of the two cut halves
add to the degree of the original word. -/
theorem isHomogeneous_deconcatenation (G : InternalGrading R M ℤ) :
    LinearMap.IsHomogeneous (deconcatenation R M) (grading G).piece
      ((grading G).tensorProduct (grading G)).piece 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro p w hw
  simp only [grading_piece, add_zero] at hw ⊢
  refine gradedPiece_induction
    (motive := fun w ↦ deconcatenation R M w ∈
      ((grading G).tensorProduct (grading G)).piece p) hw ?_ ?_ ?_ ?_
  · intro n d x hx hd
    rw [deconcatenation_of, deconcatenationComponent_tprod]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    let dl : Fin i.val → ℤ := fun j ↦ d (Fin.castLE (by have := i.isLt; omega) j)
    let dr : Fin (n - i.val) → ℤ := fun j ↦ d ⟨i.val + j.val, by have := j.isLt; omega⟩
    have hsum : (∑ j, dl j) + (∑ j, dr j) = p := by
      rw [← hd]
      have hi : i.val + (n - i.val) = n := by have := i.isLt; omega
      calc
        _ = ∑ j : Fin (i.val + (n - i.val)), d (Fin.cast hi j) := by
          simpa only [dl, dr, Fin.castLE, Fin.cast, Fin.castAdd, Fin.natAdd] using
            (Fin.sum_univ_add (fun j : Fin (i.val + (n - i.val)) ↦ d (Fin.cast hi j))).symm
        _ = ∑ j, d j := Equiv.sum_comp (finCongr hi) d
    rw [← hsum]
    apply InternalGrading.tmul_mem_tensorProduct
    · exact mem_gradedPiece_of_tprod G _ dl (fun j ↦ hx _)
    · exact mem_gradedPiece_of_tprod G _ dr (fun j ↦ hx _)
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact add_mem hx hy
  · intro r x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ r hx

section CounitComponent

universe uN

variable {N : Type uN} [AddCommMonoid N] [Module R N]

/-- Applying the tensor-coalgebra counit to the tensor-word factor preserves total degree for
the tensor-product grading of `N ⊗ Tᶜ(M)`: only the degree-zero part of the tensor word
survives. -/
theorem isHomogeneous_rid_comp_lTensor_counit (G : InternalGrading R N ℤ)
    (H : InternalGrading R M ℤ) :
    LinearMap.IsHomogeneous
      ((TensorProduct.rid R N).toLinearMap ∘ₗ
        (Coalgebra.counit (R := R) (A := TensorWords R M)).lTensor N)
      (G.tensorProduct (grading H)).piece G.piece 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro p z hz
  rw [InternalGrading.tensorProduct_piece_eq_iSup] at hz
  let K := (TensorProduct.rid R N).toLinearMap ∘ₗ
    (Coalgebra.counit (R := R) (A := TensorWords R M)).lTensor N
  have hle :
      (⨆ r, Submodule.map₂ (TensorProduct.mk R N (TensorWords R M))
        (G.piece r) ((grading H).piece (p - r))) ≤
        (G.piece p).comap K := by
    refine iSup_le fun r ↦ Submodule.map₂_le.mpr fun x hx y hy ↦ ?_
    rw [Submodule.mem_comap]
    dsimp only [K]
    rw [TensorProduct.mk_apply, LinearMap.comp_apply,
      LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul]
    by_cases hzero : p - r = 0
    · have hpr : p = r := sub_eq_zero.mp hzero
      rw [hpr]
      exact Submodule.smul_mem _ _ hx
    · have hy' : y ∈ gradedPiece H (p - r) := by
        simpa only [grading_piece] using hy
      rw [counit_eq_counit, counit_eq_zero_of_mem_gradedPiece H hy' hzero, zero_smul]
      exact zero_mem _
  simpa only [add_zero, Submodule.mem_comap] using hle hz

/-- Applying the tensor-coalgebra counit to the tensor-word factor preserves total degree for
the tensor-product grading of `Tᶜ(M) ⊗ N`: only the degree-zero part of the tensor word
survives. -/
theorem isHomogeneous_lid_comp_rTensor_counit (H : InternalGrading R M ℤ)
    (G : InternalGrading R N ℤ) :
    LinearMap.IsHomogeneous
      ((TensorProduct.lid R N).toLinearMap ∘ₗ
        (Coalgebra.counit (R := R) (A := TensorWords R M)).rTensor N)
      ((grading H).tensorProduct G).piece G.piece 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro p z hz
  rw [add_zero]
  refine InternalGrading.tensorProduct_piece_le (grading H) G
    (C := (G.piece p).comap ((TensorProduct.lid R N).toLinearMap ∘ₗ
      (Coalgebra.counit (R := R) (A := TensorWords R M)).rTensor N))
    (fun r y hy x hx ↦ ?_) hz
  rw [Submodule.mem_comap, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearEquiv.coe_toLinearMap,
    TensorProduct.lid_tmul]
  by_cases hzero : r = 0
  · subst hzero
    rw [sub_zero] at hx
    exact Submodule.smul_mem _ _ hx
  · have hy' : y ∈ gradedPiece H r := by
      simpa only [grading_piece] using hy
    rw [counit_eq_counit, counit_eq_zero_of_mem_gradedPiece H hy' hzero, zero_smul]
    exact zero_mem _

end CounitComponent

end TauCeti.TensorWords
