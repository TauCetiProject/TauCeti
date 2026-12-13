/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.Insertion

/-!
# Inserting a list of operations into consecutive blocks of a word

Following Getzler and Jones, the operations `g₁, …, gᵣ : Tᶜ(M) → M` of the reduced tensor coalgebra
of a module `M` with an internal `ℤ`-grading `G` can be inserted, in this order, into disjoint
blocks of consecutive letters of a word, each `gᵢ` carrying the Koszul sign of passing the letters
before its block.  These insertions form an endomorphism of words,
`TauCeti.TensorWords.braceInsertion G L`, defined on the coaugmented tensor coalgebra by recursion
on the list `L` of operations, each with its twist parameter, and on the first letter of a word
(`TauCeti.TensorWords.consRec`): the first letter either opens the block of the first operation or
lies before every block.  Its structural property is the **coproduct identity**
`deconcatenation_comp_braceInsertion`: cutting the result is the same as cutting the word and
inserting the first `i` operations into the left half and the others into the right half, the left
half being twisted by the twist parameters of the operations that pass it.  For a single operation
this is the co-Leibniz rule, so inserting one operation is its graded Taylor expansion.

The multi-brace built from these insertions is in
`TauCeti.LinearAlgebra.TensorCoalgebra.MultiBrace`.

## Main definitions

* `TauCeti.TensorWords.braceInsertion`: insert a list of operations into consecutive blocks.

## Main results

* `TauCeti.TensorWords.braceInsertion_cons_cons`: the recursion on the first letter.
* `TauCeti.TensorWords.deconcatenation_comp_braceInsertion`: the coproduct of an insertion.
* `TauCeti.TensorWords.letter_reducedProjection_braceInsertion_singleton`,
  `TauCeti.TensorWords.letter_reducedProjection_braceInsertion_cons_cons` and
  `TauCeti.TensorWords.counit_braceInsertion_cons`: the letter and empty-word components.
* `TauCeti.TensorWords.braceInsertion_singleton` and
  `TauCeti.TensorWords.restrictReduced_braceInsertion_singleton`: inserting a single operation is
  its graded Taylor expansion.
* `TauCeti.TensorWords.braceInsertion_pair_cons_cons_one`: the Koszul sign of two operations on
  two letters.
* `TauCeti.TensorWords.map_koszulTwist_comp_braceInsertion`: inserting operations homogeneous of
  the degrees of their twist parameters commutes with the letterwise Koszul twists up to sign.
* `TauCeti.TensorWords.reducedProjection_comp_braceInsertion` and
  `TauCeti.TensorWords.restrictReduced_comp_restrictReduced_braceInsertion`: insertions preserve the
  words of positive length.

## References

* E. Getzler and J. D. S. Jones, *A-infinity algebras and the cyclic bar complex*, Illinois
  Journal of Mathematics 34 (1990), 256--283, Section 1.
-/

public section

open scoped TensorProduct

universe uR uM

namespace TauCeti

namespace TensorWords

variable {R : Type uR} {M : Type uM} [CommRing R] [AddCommGroup M] [Module R M]
  (G : InternalGrading R M ℤ)

/-- The recursion step of `braceInsertion` in which the first letter `x` of a word opens the block
of the first operation `g`: for every cut `u ⊗ v` of the rest of the word, `g` is applied to the
block `x u`, twisted by the parameter `q` of the later operations, and the later operations,
inserted by `Φ`, are applied to `v`. -/
private noncomputable def blockStep (g : ReducedTensorWords R M →ₗ[R] M) (q : ℤ)
    (Φ : TensorWords R M →ₗ[R] TensorWords R M) :
    M →ₗ[R] TensorWords R M →ₗ[R] TensorWords R M where
  toFun x := TensorProduct.lift ((cons R M).compl₁₂
      (g ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist q) ∘ₗ cons R M x) Φ) ∘ₗ
    deconcatenation R M
  map_add' x y := by
    rw [← LinearMap.add_comp]
    congr 1
    exact TensorProduct.ext' fun u v ↦ by simp
  map_smul' c x := by
    rw [RingHom.id_apply, ← LinearMap.smul_comp]
    congr 1
    exact TensorProduct.ext' fun u v ↦ by simp

private theorem blockStep_apply (g : ReducedTensorWords R M →ₗ[R] M) (q : ℤ)
    (Φ : TensorWords R M →ₗ[R] TensorWords R M) (x : M) (w : TensorWords R M) :
    blockStep G g q Φ x w = TensorProduct.lift ((cons R M).compl₁₂
      (g ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist q) ∘ₗ cons R M x) Φ)
        (deconcatenation R M w) :=
  rfl

/-- **Insertion of a list of operations into consecutive blocks.**  For a list
`L = [(g₁, q₁), …, (gᵣ, qᵣ)]` of Taylor maps `gᵢ : Tᶜ(M) → M` with twist parameters `qᵢ`,
`braceInsertion G L` sends a word `x₁ ⋯ xₙ` to the signed sum, over all choices of `r` disjoint
nonempty blocks of consecutive letters in this order, of the word obtained by replacing the `i`-th
block `b` by the letter `gᵢ(b)`; the sign is the Koszul sign `(-1)^(qᵢ (|x₁| + ⋯ + |xₖ|))` of each
`gᵢ` passing the letters `x₁, …, xₖ` before its block.  The empty list inserts nothing. -/
noncomputable def braceInsertion :
    List ((ReducedTensorWords R M →ₗ[R] M) × ℤ) → TensorWords R M →ₗ[R] TensorWords R M
  | [] => LinearMap.id
  | (g, q) :: L => consRec 0 (blockStep G g (L.map Prod.snd).sum (braceInsertion L))
      (cons R M ∘ₗ G.koszulTwist (q + (L.map Prod.snd).sum))

/-- Inserting no operations is the identity. -/
@[simp]
theorem braceInsertion_nil : braceInsertion G [] = LinearMap.id := by
  rw [braceInsertion]

/-- Inserting at least one operation into the empty word gives zero, since every block is
nonempty. -/
@[simp]
theorem braceInsertion_cons_one (g : ReducedTensorWords R M →ₗ[R] M) (q : ℤ)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    braceInsertion G ((g, q) :: L) 1 = 0 := by
  rw [braceInsertion, consRec_one]

/-- **The recursion of `braceInsertion` on the first letter.**  In a word `x w`, either `x`
opens the block of the first operation `g`, whose block is `x u` for a cut `u ⊗ v` of `w`, the
remaining operations being inserted into `v`; or `x` lies before every block, and is twisted by
the total twist parameter of all the operations. -/
theorem braceInsertion_cons_cons (g : ReducedTensorWords R M →ₗ[R] M) (q : ℤ)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) (x : M) (w : TensorWords R M) :
    braceInsertion G ((g, q) :: L) (cons R M x w) =
      TensorProduct.lift ((cons R M).compl₁₂
          (g ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist (L.map Prod.snd).sum) ∘ₗ
            cons R M x) (braceInsertion G L)) (deconcatenation R M w) +
        cons R M (G.koszulTwist (q + (L.map Prod.snd).sum) x)
          (braceInsertion G ((g, q) :: L) w) := by
  rw [braceInsertion, consRec_cons, blockStep_apply, LinearMap.comp_apply]

/-- A word assembled from a cut by prepending a letter has zero counit. -/
private theorem counit_comp_lift_compl₁₂_cons (c : TensorWords R M →ₗ[R] M)
    (Φ : TensorWords R M →ₗ[R] TensorWords R M) :
    counit R M ∘ₗ TensorProduct.lift ((cons R M).compl₁₂ c Φ) = 0 :=
  TensorProduct.ext' fun u v ↦ by simp

/-- The letter component of a word assembled from a cut by prepending a letter. -/
private theorem letter_reducedProjection_comp_lift_compl₁₂_cons (c : TensorWords R M →ₗ[R] M)
    (Φ : TensorWords R M →ₗ[R] TensorWords R M) :
    ReducedTensorWords.letter R M ∘ₗ reducedProjection R M ∘ₗ
        TensorProduct.lift ((cons R M).compl₁₂ c Φ) =
      c ∘ₗ (TensorProduct.rid R (TensorWords R M)).toLinearMap ∘ₗ
        (counit R M ∘ₗ Φ).lTensor (TensorWords R M) :=
  TensorProduct.ext' fun u v ↦ by simp

/-- Inserting at least one operation leaves no empty word. -/
@[simp]
theorem counit_braceInsertion_cons (g : ReducedTensorWords R M →ₗ[R] M) (q : ℤ)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) (w : TensorWords R M) :
    counit R M (braceInsertion G ((g, q) :: L) w) = 0 := by
  refine LinearMap.congr_fun (linearMap_ext_cons'
    (f := counit R M ∘ₗ braceInsertion G ((g, q) :: L)) (g := 0) (by simp) fun x w _ ↦ ?_) w
  rw [LinearMap.comp_apply, braceInsertion_cons_cons, map_add, counit_cons, add_zero,
    ← LinearMap.comp_apply (counit R M), counit_comp_lift_compl₁₂_cons, LinearMap.zero_apply,
    LinearMap.zero_apply]

/-- **The letter component of a single inserted operation** is the operation itself. -/
@[simp]
theorem letter_reducedProjection_braceInsertion_singleton
    (g : ReducedTensorWords R M →ₗ[R] M) (q : ℤ) (w : TensorWords R M) :
    ReducedTensorWords.letter R M (reducedProjection R M (braceInsertion G [(g, q)] w)) =
      g (reducedProjection R M w) := by
  refine LinearMap.congr_fun (linearMap_ext_cons'
    (f := ReducedTensorWords.letter R M ∘ₗ reducedProjection R M ∘ₗ braceInsertion G [(g, q)])
    (g := g ∘ₗ reducedProjection R M) (by simp) fun x w _ ↦ ?_) w
  have h := LinearMap.congr_fun (letter_reducedProjection_comp_lift_compl₁₂_cons
    (g ∘ₗ reducedProjection R M ∘ₗ cons R M x) LinearMap.id) (deconcatenation R M w)
  have hε := LinearMap.congr_fun (lTensor_counit_comp_deconcatenation R M) w
  simp only [LinearMap.comp_id, LinearMap.comp_apply] at h hε
  simp only [LinearMap.comp_apply, braceInsertion_cons_cons, List.map_nil, List.sum_nil,
    braceInsertion_nil, InternalGrading.koszulTwist_zero, map_id, LinearMap.id_comp, map_add, h,
    hε, letter_reducedProjection_cons, counit_braceInsertion_cons, zero_smul, add_zero]
  simp

/-- **The letter component of at least two inserted operations vanishes**, since each of them
contributes its own letter. -/
@[simp]
theorem letter_reducedProjection_braceInsertion_cons_cons
    (g g' : ReducedTensorWords R M →ₗ[R] M) (q q' : ℤ)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) (w : TensorWords R M) :
    ReducedTensorWords.letter R M
      (reducedProjection R M (braceInsertion G ((g, q) :: (g', q') :: L) w)) = 0 := by
  refine LinearMap.congr_fun (linearMap_ext_cons'
    (f := ReducedTensorWords.letter R M ∘ₗ reducedProjection R M ∘ₗ
      braceInsertion G ((g, q) :: (g', q') :: L)) (g := 0) (by simp) fun x w _ ↦ ?_) w
  have h := LinearMap.congr_fun (letter_reducedProjection_comp_lift_compl₁₂_cons
    (g ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist ((g', q') :: L |>.map Prod.snd).sum) ∘ₗ
      cons R M x) (braceInsertion G ((g', q') :: L))) (deconcatenation R M w)
  have h0 : counit R M ∘ₗ braceInsertion G ((g', q') :: L) = 0 :=
    LinearMap.ext fun v ↦ counit_braceInsertion_cons G g' q' L v
  simp only [LinearMap.comp_apply] at h
  simp only [LinearMap.comp_apply, braceInsertion_cons_cons, map_add, h, h0,
    letter_reducedProjection_cons, counit_braceInsertion_cons, zero_smul, add_zero,
    LinearMap.lTensor_zero, LinearMap.zero_apply, map_zero]

/-! ### The coproduct of an insertion -/

omit [AddCommGroup M] in
/-- The twist parameters of a list split at any position add up to the total. -/
private theorem sum_take_add_sum_drop_snd {α : Type*} (L : List (α × ℤ)) (j : ℕ) :
    ((L.take j).map Prod.snd).sum + ((L.drop j).map Prod.snd).sum = (L.map Prod.snd).sum := by
  rw [List.map_take, List.map_drop, List.sum_take_add_sum_drop]

/-- Letterwise Koszul twists of words compose by adding their parameters. -/
private theorem map_koszulTwist_map_koszulTwist (a b : ℤ) (w : TensorWords R M) :
    map (G.koszulTwist a) (map (G.koszulTwist b) w) = map (G.koszulTwist (a + b)) w := by
  rw [← LinearMap.comp_apply, ← map_comp, InternalGrading.koszulTwist_comp]

/-- Applying a tensor product of maps to the cuts of `x w`: the cut before `x`, and the cuts of `w`
with `x` prepended to the left half. -/
private theorem map_deconcatenation_cons (A B : TensorWords R M →ₗ[R] TensorWords R M) (x : M)
    (w : TensorWords R M) :
    TensorProduct.map A B (deconcatenation R M (cons R M x w)) =
      A 1 ⊗ₜ[R] B (cons R M x w) +
        TensorProduct.map (A ∘ₗ cons R M x) B (deconcatenation R M w) := by
  rw [deconcatenation_cons, map_add, TensorProduct.map_tmul, ← LinearMap.comp_apply
    (TensorProduct.map A B), LinearMap.map_comp_rTensor]

/-- The map of triples of blocks behind the coproduct of a block step: the outer block step with the
operations after position `j` split off. -/
private noncomputable def blockSplit (g : ReducedTensorWords R M →ₗ[R] M)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) (x : M) (j : ℕ) :
    TensorWords R M ⊗[R] (TensorWords R M ⊗[R] TensorWords R M) →ₗ[R]
      TensorWords R M ⊗[R] TensorWords R M :=
  TensorProduct.map (TensorProduct.lift ((cons R M).compl₁₂
      (g ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist ((L.take j).map Prod.snd).sum) ∘ₗ
        cons R M (G.koszulTwist ((L.drop j).map Prod.snd).sum x))
      (braceInsertion G (L.take j)))) (braceInsertion G (L.drop j)) ∘ₗ
    (TensorProduct.assoc R (TensorWords R M) (TensorWords R M)
      (TensorWords R M)).symm.toLinearMap ∘ₗ
    TensorProduct.map (map (G.koszulTwist ((L.drop j).map Prod.snd).sum))
      (TensorProduct.map (map (G.koszulTwist ((L.drop j).map Prod.snd).sum)) LinearMap.id)

/-- The split block step, on the cuts of the right half, after cutting a word: this is the
coassociativity of deconcatenation. -/
private theorem map_blockStep_deconcatenation (g : ReducedTensorWords R M →ₗ[R] M)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) (x : M) (j : ℕ) (w : TensorWords R M) :
    TensorProduct.map (blockStep G g ((L.take j).map Prod.snd).sum (braceInsertion G (L.take j))
          (G.koszulTwist ((L.drop j).map Prod.snd).sum x) ∘ₗ
        map (G.koszulTwist ((L.drop j).map Prod.snd).sum))
      (braceInsertion G (L.drop j)) (deconcatenation R M w) =
      blockSplit G g L x j ((deconcatenation R M).lTensor _ (deconcatenation R M w)) := by
  have key : TensorProduct.map (blockStep G g ((L.take j).map Prod.snd).sum
        (braceInsertion G (L.take j)) (G.koszulTwist ((L.drop j).map Prod.snd).sum x) ∘ₗ
        map (G.koszulTwist ((L.drop j).map Prod.snd).sum)) (braceInsertion G (L.drop j)) =
      blockSplit G g L x j ∘ₗ (TensorProduct.assoc R (TensorWords R M) (TensorWords R M)
        (TensorWords R M)).toLinearMap ∘ₗ (deconcatenation R M).rTensor (TensorWords R M) := by
    refine TensorProduct.ext' fun u w₂ ↦ ?_
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul,
      blockStep_apply]
    rw [← LinearMap.comp_apply (deconcatenation R M), deconcatenation_natural,
      LinearMap.comp_apply]
    induction deconcatenation R M u using TensorProduct.inductionOn with
    | tmul a b => simp [blockSplit]
    | add y y' hy hy' => simp only [map_add, TensorProduct.add_tmul, hy, hy']
  rw [← LinearMap.comp_apply ((deconcatenation R M).lTensor _), ← deconcatenation_coassoc, key]
  simp only [LinearMap.comp_apply]

/-- **The coproduct of a block step.**  Cutting the result of the block step for `g` before the
remaining operations `L` either cuts before the whole word, or cuts after the operations of
`L.take j`, which then share the left half with `g`. -/
private theorem deconcatenation_blockStep (g : ReducedTensorWords R M →ₗ[R] M)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ))
    (hL : deconcatenation R M ∘ₗ braceInsertion G L =
      ∑ j ∈ Finset.range (L.length + 1),
        TensorProduct.map (braceInsertion G (L.take j) ∘ₗ
          map (G.koszulTwist ((L.drop j).map Prod.snd).sum)) (braceInsertion G (L.drop j)) ∘ₗ
          deconcatenation R M)
    (x : M) (w : TensorWords R M) :
    deconcatenation R M (blockStep G g (L.map Prod.snd).sum (braceInsertion G L) x w) =
      (1 : TensorWords R M) ⊗ₜ[R] blockStep G g (L.map Prod.snd).sum (braceInsertion G L) x w +
        ∑ j ∈ Finset.range (L.length + 1),
          TensorProduct.map (blockStep G g ((L.take j).map Prod.snd).sum
              (braceInsertion G (L.take j)) (G.koszulTwist ((L.drop j).map Prod.snd).sum x) ∘ₗ
            map (G.koszulTwist ((L.drop j).map Prod.snd).sum))
          (braceInsertion G (L.drop j)) (deconcatenation R M w) := by
  simp only [map_blockStep_deconcatenation]
  rw [blockStep_apply]
  -- Cutting each assembled word `(g u) Φ(v)`: before it, or inside `Φ(v)`.
  have hsplit (u : TensorWords R M) (j : ℕ) (y : TensorWords R M ⊗[R] TensorWords R M) :
      (cons R M (g (reducedProjection R M (map (G.koszulTwist (L.map Prod.snd).sum)
        (cons R M x u))))).rTensor _ (TensorProduct.map (braceInsertion G (L.take j) ∘ₗ
          map (G.koszulTwist ((L.drop j).map Prod.snd).sum)) (braceInsertion G (L.drop j)) y) =
        blockSplit G g L x j (u ⊗ₜ[R] y) := by
    induction y using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [blockSplit, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul,
        LinearEquiv.coe_toLinearMap, TensorProduct.assoc_symm_tmul, TensorProduct.lift.tmul,
        LinearMap.compl₁₂_apply, LinearMap.id_apply, ← map_cons, map_koszulTwist_map_koszulTwist,
        sum_take_add_sum_drop_snd]
    | add y y' hy hy' => simp only [map_add, TensorProduct.tmul_add, hy, hy']
  induction deconcatenation R M w using TensorProduct.inductionOn with
  | tmul u v =>
    have hv := LinearMap.congr_fun hL v
    simp only [LinearMap.comp_apply, LinearMap.sum_apply] at hv
    simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
      deconcatenation_cons, hv, map_sum, LinearMap.lTensor_tmul, hsplit]
  | add y y' hy hy' =>
    simp only [map_add, hy, hy', TensorProduct.tmul_add, Finset.sum_add_distrib]
    abel

/-- The recursion of `braceInsertion` on the first letter, in terms of the block step. -/
private theorem braceInsertion_cons_cons_eq_blockStep (g : ReducedTensorWords R M →ₗ[R] M)
    (q : ℤ) (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) (x : M) (w : TensorWords R M) :
    braceInsertion G ((g, q) :: L) (cons R M x w) =
      blockStep G g (L.map Prod.snd).sum (braceInsertion G L) x w +
        cons R M (G.koszulTwist (q + (L.map Prod.snd).sum) x)
          (braceInsertion G ((g, q) :: L) w) := by
  rw [braceInsertion_cons_cons, blockStep_apply]

/-- The recursion of `braceInsertion` on the first letter, after a letterwise Koszul twist. -/
private theorem braceInsertion_comp_map_koszulTwist_comp_cons (g : ReducedTensorWords R M →ₗ[R] M)
    (q : ℤ) (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) (d : ℤ) (x : M) :
    braceInsertion G ((g, q) :: L) ∘ₗ map (G.koszulTwist d) ∘ₗ cons R M x =
      blockStep G g (L.map Prod.snd).sum (braceInsertion G L) (G.koszulTwist d x) ∘ₗ
          map (G.koszulTwist d) +
        cons R M (G.koszulTwist (q + (L.map Prod.snd).sum + d) x) ∘ₗ
          braceInsertion G ((g, q) :: L) ∘ₗ map (G.koszulTwist d) := by
  refine LinearMap.ext fun w ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.add_apply, map_cons,
    braceInsertion_cons_cons_eq_blockStep, ← LinearMap.comp_apply (G.koszulTwist _),
    InternalGrading.koszulTwist_comp]

/-- **The coproduct of an insertion.**  Cutting a word into which the operations of `L` have been
inserted is the same as cutting the original word and inserting the first `i` operations into the
left half and the others into the right half, for every `i`; the left half is twisted by the total
twist parameter of the operations inserted into the right half, which pass it.  For a single
operation this is the co-Leibniz rule of a graded coderivation. -/
theorem deconcatenation_comp_braceInsertion (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    deconcatenation R M ∘ₗ braceInsertion G L =
      ∑ i ∈ Finset.range (L.length + 1),
        TensorProduct.map (braceInsertion G (L.take i) ∘ₗ
          map (G.koszulTwist ((L.drop i).map Prod.snd).sum)) (braceInsertion G (L.drop i)) ∘ₗ
          deconcatenation R M := by
  induction L with
  | nil => simp [TensorProduct.map_id]
  | cons P L ih =>
    obtain ⟨g, q⟩ := P
    rw [Finset.sum_range_succ']
    simp only [List.take_succ_cons, List.drop_succ_cons, List.take_zero, List.drop_zero,
      braceInsertion_nil, LinearMap.id_comp, List.length_cons, List.map_cons, List.sum_cons]
    refine linearMap_ext_cons' (by simp) fun x w hw ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply] at hw ⊢
    have hτ : map (G.koszulTwist (q + (L.map Prod.snd).sum)) ∘ₗ cons R M x =
        cons R M (G.koszulTwist (q + (L.map Prod.snd).sum) x) ∘ₗ
          map (G.koszulTwist (q + (L.map Prod.snd).sum)) :=
      LinearMap.ext fun v ↦ map_cons _ x v
    have hr (A B : TensorWords R M →ₗ[R] TensorWords R M) (a : M)
        (z : TensorWords R M ⊗[R] TensorWords R M) :
        (cons R M a).rTensor _ (TensorProduct.map A B z) =
          TensorProduct.map (cons R M a ∘ₗ A) B z := by
      rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_map]
    -- Cut `x w` before `x` or inside `w`, and expand each insertion on its first letter.
    simp only [map_deconcatenation_cons, LinearMap.comp_assoc,
      braceInsertion_comp_map_koszulTwist_comp_cons, hτ, LinearMap.comp_apply, map_one,
      braceInsertion_cons_one, TensorProduct.zero_tmul, zero_add, TensorProduct.map_add_left,
      LinearMap.add_apply, add_assoc, sum_take_add_sum_drop_snd]
    rw [braceInsertion_cons_cons_eq_blockStep, map_add, deconcatenation_blockStep G g L ih,
      deconcatenation_cons, hw, map_add, map_sum]
    simp only [hr, TensorProduct.tmul_add, Finset.sum_add_distrib]
    abel

/-! ### A single operation -/

/-- Inserting a single operation of twist parameter `q` is a `q`-twisted graded coderivation. -/
theorem isGradedCoderivation_braceInsertion_singleton (g : ReducedTensorWords R M →ₗ[R] M)
    (q : ℤ) : IsGradedCoderivation G q (braceInsertion G [(g, q)]) := by
  rw [isGradedCoderivation_iff, deconcatenation_comp_braceInsertion]
  simp only [List.length_singleton, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]
  simp [add_comm, LinearMap.rTensor_def]

/-- **Inserting a single operation is its graded Taylor expansion**: the graded coderivation of the
coaugmented tensor coalgebra whose Taylor map is the operation, extended by zero on the empty
word. -/
theorem braceInsertion_singleton (g : ReducedTensorWords R M →ₗ[R] M) (q : ℤ) :
    braceInsertion G [(g, q)] = gradedCoderiv G (g ∘ₗ reducedProjection R M) q :=
  (isGradedCoderivation_braceInsertion_singleton G g q).eq_gradedCoderiv.trans <|
    congrArg (gradedCoderiv G · q) (LinearMap.ext fun w ↦ by simp)

/-- On the words of positive length, inserting a single operation is the graded Taylor expansion
`TauCeti.ReducedTensorWords.gradedCoderiv` of the reduced tensor coalgebra. -/
@[simp]
theorem restrictReduced_braceInsertion_singleton (g : ReducedTensorWords R M →ₗ[R] M) (q : ℤ) :
    restrictReduced (braceInsertion G [(g, q)]) = ReducedTensorWords.gradedCoderiv G g q := by
  rw [braceInsertion_singleton, gradedCoderiv_of_map_one_eq_zero G (by simp),
    restrictReduced_extendReduced, LinearMap.comp_assoc, reducedProjection_comp_reducedInclusion,
    LinearMap.comp_id]

/-- **The Koszul sign of two operations on two letters.**  Inserting `g` and then `h` into the word
`x y` applies `g` to `x` and `h` to `y`, with the sign `(-1)^(p e)` of the operation `h` of twist
parameter `p` passing the letter `x` of degree `e`; no sign comes from `g`, which passes no
letter. -/
theorem braceInsertion_pair_cons_cons_one (g h : ReducedTensorWords R M →ₗ[R] M) (q p : ℤ)
    {x : M} {e : ℤ} (hx : x ∈ G.piece e) (y : M) :
    braceInsertion G [(g, q), (h, p)] (cons R M x (cons R M y 1)) =
      (p * e).negOnePow • cons R M (g (ReducedTensorWords.ofLetter R M x))
        (cons R M (h (ReducedTensorWords.ofLetter R M y)) 1) := by
  have hproj (z : M) :
      reducedProjection R M (cons R M z 1) = ReducedTensorWords.ofLetter R M z := by
    rw [cons_one, reducedProjection_reducedInclusion]
  simp [braceInsertion_cons_cons, deconcatenation_cons, map_cons, hproj,
    G.koszulTwist_eq_negOnePow_smul hx]

/-! ### Koszul twists and words of positive length -/

/-- Koszul twists of letters compose by adding their parameters. -/
private theorem koszulTwist_koszulTwist_apply (a b : ℤ) (y : M) :
    G.koszulTwist a (G.koszulTwist b y) = G.koszulTwist (a + b) y := by
  rw [← LinearMap.comp_apply, InternalGrading.koszulTwist_comp]

/-- Prepending a signed letter to a signed word multiplies the signs. -/
private theorem cons_smul_smul (u u' : ℤˣ) (y : M) (z : TensorWords R M) :
    cons R M (u • y) (u' • z) = (u * u') • cons R M y z := by
  simp only [map_zsmul_unit, LinearMap.smul_apply, mul_smul]
  rw [smul_comm]

variable {G} in
/-- A Taylor map homogeneous of degree `p` commutes with the Koszul twist of parameter `a` up to
the sign `(-1)^(a p)`. -/
private theorem koszulTwist_apply_reducedProjection {g : ReducedTensorWords R M →ₗ[R] M}
    {p : ℤ} (hg : LinearMap.IsHomogeneous g (ReducedTensorWords.gradedPiece G) G.piece p)
    (a : ℤ) (z : TensorWords R M) :
    G.koszulTwist a (g (reducedProjection R M z)) =
      (a * p).negOnePow • g (reducedProjection R M (map (G.koszulTwist a) z)) := by
  have h : LinearMap.IsHomogeneous (g ∘ₗ reducedProjection R M) (grading G).piece G.piece p := by
    simpa using hg.comp (isHomogeneous_reducedProjection G)
  rw [← LinearMap.comp_apply g, h.koszulTwist_apply a z, koszulTwist_grading, Units.smul_def,
    Int.cast_smul_eq_zsmul, LinearMap.comp_apply]

variable {G} in
/-- **Inserting homogeneous operations commutes with the letterwise Koszul twists**, up to the
sign `(-1)^(a (q₁ + ⋯ + qᵣ))`, when each operation `gᵢ` is homogeneous of degree equal to its twist
parameter `qᵢ`: twisting the result by `a` passes `a` through each inserted operation. -/
theorem map_koszulTwist_comp_braceInsertion {L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)}
    (hL : ∀ P ∈ L, LinearMap.IsHomogeneous P.1 (ReducedTensorWords.gradedPiece G) G.piece P.2)
    (a : ℤ) :
    map (G.koszulTwist a) ∘ₗ braceInsertion G L =
      (a * (L.map Prod.snd).sum).negOnePow • (braceInsertion G L ∘ₗ map (G.koszulTwist a)) := by
  induction L with
  | nil => simp
  | cons P L ih =>
    obtain ⟨g, q⟩ := P
    have hg := hL (g, q) List.mem_cons_self
    have ih := ih fun P hP ↦ hL P (List.mem_cons_of_mem _ hP)
    refine linearMap_ext_cons' (by simp) fun x w hw ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hw ⊢
    -- The words in which `x` opens the block of `g`, as a map of the cuts of the rest.
    have key : map (G.koszulTwist a) ∘ₗ TensorProduct.lift ((cons R M).compl₁₂
          (g ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist (L.map Prod.snd).sum) ∘ₗ cons R M x)
          (braceInsertion G L)) =
        (a * ((g, q) :: L |>.map Prod.snd).sum).negOnePow • (TensorProduct.lift ((cons R M).compl₁₂
          (g ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist (L.map Prod.snd).sum) ∘ₗ
            cons R M (G.koszulTwist a x)) (braceInsertion G L)) ∘ₗ
          TensorProduct.map (map (G.koszulTwist a)) (map (G.koszulTwist a))) := by
      refine TensorProduct.ext' fun u v ↦ ?_
      have hv := LinearMap.congr_fun ih v
      simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hv
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, TensorProduct.map_tmul,
        TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, map_cons, hv,
        koszulTwist_apply_reducedProjection hg, cons_smul_smul, koszulTwist_koszulTwist_apply,
        map_koszulTwist_map_koszulTwist, add_comm a]
      congr 1
      simp only [List.map_cons, List.sum_cons, ← Int.negOnePow_add]
      ring_nf
    rw [map_cons, braceInsertion_cons_cons, braceInsertion_cons_cons, map_add, map_cons, hw,
      ← LinearMap.comp_apply (deconcatenation R M), deconcatenation_natural,
      ← LinearMap.comp_apply (map _), key, smul_add]
    congr 1
    rw [← one_smul ℤˣ (G.koszulTwist a _), cons_smul_smul, one_mul,
      koszulTwist_koszulTwist_apply, koszulTwist_koszulTwist_apply, add_comm a]

/-- Inserting operations into a word of positive length leaves no empty word. -/
@[simp]
theorem counit_braceInsertion_reducedInclusion
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) (w : ReducedTensorWords R M) :
    counit R M (braceInsertion G L (reducedInclusion R M w)) = 0 := by
  rcases L with _ | ⟨⟨g, q⟩, L⟩
  · simp
  · exact counit_braceInsertion_cons G g q L _

/-- Inserting operations preserves the words of positive length. -/
@[simp]
theorem reducedInclusion_reducedProjection_braceInsertion_reducedInclusion
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) (w : ReducedTensorWords R M) :
    reducedInclusion R M (reducedProjection R M (braceInsertion G L (reducedInclusion R M w))) =
      braceInsertion G L (reducedInclusion R M w) := by
  have h := reducedInclusion_reducedProjection_add_algebraMap_counit R M
    (braceInsertion G L (reducedInclusion R M w))
  rwa [counit_braceInsertion_reducedInclusion, map_zero, add_zero] at h

/-- The positive-length part of an insertion only depends on the positive-length part of the
word. -/
theorem reducedProjection_comp_braceInsertion
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    reducedProjection R M ∘ₗ braceInsertion G L =
      restrictReduced (braceInsertion G L) ∘ₗ reducedProjection R M := by
  refine LinearMap.ext fun w ↦ ?_
  have h₁ : reducedProjection R M (braceInsertion G L 1) = 0 := by
    rcases L with _ | ⟨⟨g, q⟩, L⟩ <;> simp
  conv_lhs => rw [← reducedInclusion_reducedProjection_add_algebraMap_counit R M w]
  simp [Algebra.algebraMap_eq_smul_one, h₁]

/-- Restricting to the words of positive length is compatible with composing after an
insertion. -/
theorem restrictReduced_comp_restrictReduced_braceInsertion
    (Φ : TensorWords R M →ₗ[R] TensorWords R M)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    restrictReduced Φ ∘ₗ restrictReduced (braceInsertion G L) =
      restrictReduced (Φ ∘ₗ braceInsertion G L) :=
  LinearMap.ext fun w ↦ by
    rw [LinearMap.comp_apply, restrictReduced_apply Φ, restrictReduced_apply,
      reducedInclusion_reducedProjection_braceInsertion_reducedInclusion, restrictReduced_apply,
      LinearMap.comp_apply]

end TensorWords

end TauCeti
