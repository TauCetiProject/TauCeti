/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.Insertion
import TauCeti.Algebra.BigOperators.Group.List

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
`TauCeti.LinearAlgebra.TensorCoalgebra.MultiBrace.Basic`, and the composition of two insertions,
which gives the brace relation, is in `TauCeti.LinearAlgebra.TensorCoalgebra.MultiBrace.Relation`.

## Main definitions

* `TauCeti.TensorWords.cutApply`: cut a word, apply maps to the two halves and prepend the
  letter obtained from the left half to the word obtained from the right half.
* `TauCeti.TensorWords.braceInsertion`: insert a list of operations into consecutive blocks.

## Main results

* `TauCeti.TensorWords.braceInsertion_cons_cons` and
  `TauCeti.TensorWords.braceInsertion_cons_comp_cons`: the recursion on the first letter.
* `TauCeti.TensorWords.deconcatenation_comp_braceInsertion`: the coproduct of an insertion, and
  `TauCeti.TensorWords.cutApply_comp_braceInsertion`, its form after `cutApply`.
* `TauCeti.TensorWords.letter_reducedProjection_braceInsertion_singleton`,
  `TauCeti.TensorWords.letter_reducedProjection_braceInsertion_cons_cons` and
  `TauCeti.TensorWords.counit_braceInsertion_cons`: the letter and empty-word components.
* `TauCeti.TensorWords.braceInsertion_singleton` and
  `TauCeti.TensorWords.restrictReduced_braceInsertion_singleton`: inserting a single operation is
  its graded Taylor expansion.
* `TauCeti.TensorWords.braceInsertion_pair_cons_cons_one`: the Koszul sign of two operations on
  two letters.

## References

* E. Getzler and J. D. S. Jones, *A-infinity algebras and the cyclic bar complex*, Illinois
  Journal of Mathematics 34 (1990), 256--283, Section 1.
-/

public section

open scoped TensorProduct

universe uR uM

namespace TauCeti

namespace TensorWords

section CutApply

variable {R : Type uR} {M : Type uM} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- **Cutting a word, applying `α` and `Φ` to the two halves and prepending.**  For every cut
`u ⊗ v` of a word, the word `α(u) Φ(v)` obtained by prepending the letter `α(u)` to `Φ(v)`; this
is the shape of the recursion of `braceInsertion` on the first letter
(`TauCeti.TensorWords.braceInsertion_cons_comp_cons`). -/
noncomputable def cutApply : (TensorWords R M →ₗ[R] M) →ₗ[R]
    (TensorWords R M →ₗ[R] TensorWords R M) →ₗ[R] TensorWords R M →ₗ[R] TensorWords R M :=
  LinearMap.mk₂ R (fun α Φ ↦ TensorProduct.lift ((cons R M).compl₁₂ α Φ) ∘ₗ deconcatenation R M)
    (fun α₁ α₂ Φ ↦ by
      rw [← LinearMap.add_comp]; congr 1; exact TensorProduct.ext' fun u v ↦ by simp)
    (fun c α Φ ↦ by
      rw [← LinearMap.smul_comp]; congr 1; exact TensorProduct.ext' fun u v ↦ by simp)
    (fun α Φ₁ Φ₂ ↦ by
      rw [← LinearMap.add_comp]; congr 1; exact TensorProduct.ext' fun u v ↦ by simp)
    (fun c α Φ ↦ by
      rw [← LinearMap.smul_comp]; congr 1; exact TensorProduct.ext' fun u v ↦ by simp)

/-- `cutApply α Φ` cuts a word and assembles `α(u) Φ(v)` from each cut `u ⊗ v`. -/
theorem cutApply_def (α : TensorWords R M →ₗ[R] M) (Φ : TensorWords R M →ₗ[R] TensorWords R M) :
    cutApply α Φ = TensorProduct.lift ((cons R M).compl₁₂ α Φ) ∘ₗ deconcatenation R M :=
  (rfl)

/-- `cutApply α Φ` applies `Φ` to the right halves of the cuts and then assembles them with the
identity on the right. -/
theorem cutApply_eq_lTensor (α : TensorWords R M →ₗ[R] M)
    (Φ : TensorWords R M →ₗ[R] TensorWords R M) :
    cutApply α Φ = TensorProduct.lift ((cons R M).compl₁₂ α LinearMap.id) ∘ₗ
      Φ.lTensor (TensorWords R M) ∘ₗ deconcatenation R M := by
  rw [cutApply_def, ← LinearMap.comp_assoc]
  congr 1
  exact TensorProduct.ext' fun u v ↦ by simp

/-- Applying a letterwise map before `cutApply` applies it before `α` and `Φ`. -/
theorem cutApply_comp_map (α : TensorWords R M →ₗ[R] M)
    (Φ : TensorWords R M →ₗ[R] TensorWords R M) (f : M →ₗ[R] M) :
    cutApply α Φ ∘ₗ map f = cutApply (α ∘ₗ map f) (Φ ∘ₗ map f) := by
  rw [cutApply_def, cutApply_def, LinearMap.comp_assoc, deconcatenation_natural,
    ← LinearMap.comp_assoc, TensorProduct.lift_comp_map, ← LinearMap.compl₁₂_comp_left,
    ← LinearMap.compl₁₂_comp_right]

/-- Applying a letterwise map after `cutApply` applies it after `α` and `Φ`. -/
theorem map_comp_cutApply (α : TensorWords R M →ₗ[R] M)
    (Φ : TensorWords R M →ₗ[R] TensorWords R M) (f : M →ₗ[R] M) :
    map f ∘ₗ cutApply α Φ = cutApply (f ∘ₗ α) (map f ∘ₗ Φ) := by
  rw [cutApply_def, cutApply_def, ← LinearMap.comp_assoc]
  congr 1
  exact TensorProduct.ext' fun u v ↦ by simp

end CutApply

variable {R : Type uR} {M : Type uM} [CommRing R] [AddCommGroup M] [Module R M]
  (G : InternalGrading R M ℤ)

/-- The recursion step of `braceInsertion` in which the first letter `x` of a word opens the block
of the first operation `g`: for every cut `u ⊗ v` of the rest of the word, `g` is applied to the
block `x u`, twisted by the parameter `q` of the later operations, and the later operations,
inserted by `Φ`, are applied to `v`. -/
private noncomputable def blockStep (g : ReducedTensorWords R M →ₗ[R] M) (q : ℤ)
    (Φ : TensorWords R M →ₗ[R] TensorWords R M) :
    M →ₗ[R] TensorWords R M →ₗ[R] TensorWords R M where
  toFun x := cutApply (g ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist q) ∘ₗ cons R M x) Φ
  map_add' x y := by simp only [map_add, LinearMap.comp_add, LinearMap.add_apply]
  map_smul' c x := by
    simp only [map_smul, LinearMap.comp_smul, LinearMap.smul_apply, RingHom.id_apply]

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

/-- The empty word is sent to a multiple of itself or to zero, so its image has no letters of
positive length. -/
theorem reducedProjection_braceInsertion_one (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    reducedProjection R M (braceInsertion G L 1) = 0 := by
  rcases L with _ | ⟨⟨g, q⟩, L⟩ <;> simp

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

/-- **The recursion of `braceInsertion` on the first letter**, in terms of `cutApply`: on the
words `x w`, inserting is the cut-and-assemble map of the block opened by `x`, plus prepending the
twisted letter `x` to the insertion into `w`. -/
theorem braceInsertion_cons_comp_cons (g : ReducedTensorWords R M →ₗ[R] M) (q : ℤ)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) (x : M) :
    braceInsertion G ((g, q) :: L) ∘ₗ cons R M x =
      cutApply (g ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist (L.map Prod.snd).sum) ∘ₗ
          cons R M x) (braceInsertion G L) +
        cons R M (G.koszulTwist (((g, q) :: L).map Prod.snd).sum x) ∘ₗ
          braceInsertion G ((g, q) :: L) :=
  LinearMap.ext fun w ↦ by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, braceInsertion_cons_cons, cutApply_def,
      List.map_cons, List.sum_cons]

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
        List.sum_map_take_add_sum_map_drop]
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
  have h := LinearMap.congr_fun (braceInsertion_cons_comp_cons G g q L x) w
  simp only [LinearMap.comp_apply, LinearMap.add_apply, List.map_cons, List.sum_cons] at h
  -- `blockStep G g q Φ x` is `cutApply` of the block opened by `x`, by definition.
  exact h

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
      LinearMap.add_apply, add_assoc, List.sum_map_take_add_sum_map_drop]
    rw [braceInsertion_cons_cons_eq_blockStep, map_add, deconcatenation_blockStep G g L ih,
      deconcatenation_cons, hw, map_add, map_sum]
    simp only [hr, TensorProduct.tmul_add, Finset.sum_add_distrib]
    abel

/-- Inserting after `cutApply`: by the coproduct identity, the operations inserted into the left
half of each cut are those of `L.take j`, twisted past by the others, which go into the right
half. -/
theorem cutApply_comp_braceInsertion (β : TensorWords R M →ₗ[R] M)
    (Ξ : TensorWords R M →ₗ[R] TensorWords R M)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    cutApply β Ξ ∘ₗ braceInsertion G L =
      ∑ j ∈ Finset.range (L.length + 1),
        cutApply (β ∘ₗ braceInsertion G (L.take j) ∘ₗ
          map (G.koszulTwist ((L.drop j).map Prod.snd).sum))
          (Ξ ∘ₗ braceInsertion G (L.drop j)) := by
  rw [cutApply_def, LinearMap.comp_assoc, deconcatenation_comp_braceInsertion]
  refine LinearMap.ext fun w ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, cutApply_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← LinearMap.comp_apply (TensorProduct.lift _), TensorProduct.lift_comp_map,
    ← LinearMap.compl₁₂_comp_left, ← LinearMap.compl₁₂_comp_right]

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

end TensorWords

end TauCeti
