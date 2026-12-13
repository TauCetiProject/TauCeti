/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorCoalgebra.Brace
public import TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.BraceInsertion

/-!
# Multi-braces of Taylor maps

Let `M` carry an internal `ℤ`-grading `G`.  Following Getzler and Jones, the **multi-brace**
`F{g₁, …, gᵣ}` of Taylor maps `F, g₁, …, gᵣ : Tᶜ(M) → M` of the reduced tensor coalgebra (suspended
Hochschild cochains, when `M` is a suspension `sA`) is the sum over all ways of inserting
`g₁, …, gᵣ`, in this order, into disjoint blocks of consecutive inputs of `F`, each `gᵢ` carrying
the Koszul sign of passing the inputs before its block.  For one operation it is the brace
`F{g} = F ∘ D g` of `TauCeti.ReducedTensorWords.brace`, and for none it is `F`.

The insertions themselves are the endomorphism of words `TauCeti.TensorWords.braceInsertion G L`
of `TauCeti.LinearAlgebra.TensorCoalgebra.Coaugmented.BraceInsertion`; inserting one operation is
its graded Taylor expansion, which identifies the one-operation multi-brace with the brace.

Multi-braces compose by the **brace relation** of Getzler and Jones: `(F{g₁, …, gᵣ}){h₁, …, hₛ}` is
the signed sum of the multi-braces `F{N}` over the lists `N` interleaving `h₁, …, hₛ` with
`g₁{…}, …, gᵣ{…}`, each `gᵢ` receiving a block of consecutive operations `hⱼ` and carrying the sign
of passing the operations `hⱼ` placed before it.  It holds once every `hⱼ` is homogeneous of degree
equal to its twist parameter, and it comes from the corresponding composition formula for the
insertions themselves.  For one operation on each side it reads
`F{g}{h} = F{g, h} + F{g{h}} + (-1)^(q p) F{h, g}`.

## Main definitions

* `TauCeti.ReducedTensorWords.multiBrace`: the multi-brace `F{g₁, …, gᵣ}`.
* `TauCeti.ReducedTensorWords.braceTerms`: the signed terms of the brace relation.

## Main results

* `TauCeti.ReducedTensorWords.multiBrace_nil` and `TauCeti.ReducedTensorWords.multiBrace_singleton`:
  `F{} = F` and `F{g}` is the brace.
* `TauCeti.TensorWords.braceInsertion_comp_braceInsertion`: the composite of two insertions is the
  signed sum of the insertions of the interleaved lists.
* `TauCeti.ReducedTensorWords.multiBrace_multiBrace`: the brace relation.
* `TauCeti.ReducedTensorWords.brace_brace`: the brace relation for single braces.

## References

* E. Getzler and J. D. S. Jones, *A-infinity algebras and the cyclic bar complex*, Illinois
  Journal of Mathematics 34 (1990), 256--283, Section 1.
* M. Gerstenhaber and A. A. Voronov, *Homotopy G-algebras and moduli space operad*,
  International Mathematics Research Notices 1995, no. 3, 141--153.
-/

public section

open scoped TensorProduct

universe uR uM

namespace TauCeti

namespace ReducedTensorWords

variable {R : Type uR} {M : Type uM} [CommRing R] [AddCommGroup M] [Module R M]
  (G : InternalGrading R M ℤ)

/-- The **multi-brace** `F{g₁, …, gᵣ}` of Taylor maps of the reduced tensor coalgebra, for the list
`L = [(g₁, q₁), …, (gᵣ, qᵣ)]` of operations `gᵢ` with twist parameters `qᵢ`: on a word, the sum
over all ways of inserting `g₁, …, gᵣ` in this order into disjoint blocks of consecutive letters,
each `gᵢ` with the Koszul sign of passing the letters before its block, followed by `F`.  For
the empty list it is `F`, and for a single operation it is the brace `F{g}`. -/
noncomputable def multiBrace (F : ReducedTensorWords R M →ₗ[R] M)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) : ReducedTensorWords R M →ₗ[R] M :=
  F ∘ₗ TensorWords.restrictReduced (TensorWords.braceInsertion G L)

theorem multiBrace_def (F : ReducedTensorWords R M →ₗ[R] M)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    multiBrace G F L = F ∘ₗ TensorWords.restrictReduced (TensorWords.braceInsertion G L) :=
  (rfl)

/-- The multi-brace with no operations is the Taylor map itself: `F{} = F`. -/
@[simp]
theorem multiBrace_nil (F : ReducedTensorWords R M →ₗ[R] M) : multiBrace G F [] = F :=
  LinearMap.ext fun w ↦ by simp [multiBrace_def]

/-- The multi-brace with one operation is the brace: `F{g} = TauCeti.ReducedTensorWords.brace`. -/
@[simp]
theorem multiBrace_singleton (F g : ReducedTensorWords R M →ₗ[R] M) (q : ℤ) :
    multiBrace G F [(g, q)] = brace G F g q := by
  rw [multiBrace_def, TensorWords.restrictReduced_braceInsertion_singleton, brace_def]

/-- The multi-brace is additive in the outer Taylor map. -/
@[simp]
theorem multiBrace_add_left (F₁ F₂ : ReducedTensorWords R M →ₗ[R] M)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    multiBrace G (F₁ + F₂) L = multiBrace G F₁ L + multiBrace G F₂ L :=
  LinearMap.add_comp _ _ _

/-- The multi-brace is `R`-linear in the outer Taylor map. -/
@[simp]
theorem multiBrace_smul_left (c : R) (F : ReducedTensorWords R M →ₗ[R] M)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    multiBrace G (c • F) L = c • multiBrace G F L :=
  LinearMap.smul_comp _ _ _

/-- The multi-brace of the zero map vanishes. -/
@[simp]
theorem multiBrace_zero_left (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    multiBrace G 0 L = 0 :=
  LinearMap.zero_comp _

/-! ### The brace relation -/

/-- **The terms of the brace relation.**  For lists `L = [(g₁, q₁), …, (gᵣ, qᵣ)]` and
`K = [(h₁, p₁), …, (hₛ, pₛ)]` of operations with twist parameters, the list of pairs `(e, N)` such
that `(F{g₁, …, gᵣ}){h₁, …, hₛ}` is the sum of the iterated braces `(-1)^e • F{N}`: each `N`
interleaves the operations `h₁, …, hₛ`, in this order, with `g₁{…}, …, gᵣ{…}`, where `gᵢ` receives
the consecutive operations `h_{a+1}, …, h_b` as a multi-brace of twist parameter
`qᵢ + p_{a+1} + ⋯ + p_b`, and `e` adds `qᵢ (p₁ + ⋯ + pₐ)` for every `gᵢ` and the operations
`h₁, …, hₐ` placed before it.  The list is built by choosing the operations of `K` placed before
`g₁` and inside `g₁`, and recursing on the rest. -/
noncomputable def braceTerms :
    List ((ReducedTensorWords R M →ₗ[R] M) × ℤ) → List ((ReducedTensorWords R M →ₗ[R] M) × ℤ) →
      List (ℤ × List ((ReducedTensorWords R M →ₗ[R] M) × ℤ))
  | [], K => [(0, K)]
  | (g, q) :: L, K =>
    (List.range (K.length + 1)).flatMap fun i ↦
      (List.range ((K.drop i).length + 1)).flatMap fun j ↦
        (braceTerms L ((K.drop i).drop j)).map fun t ↦
          (t.1 + (q + (L.map Prod.snd).sum) * ((K.take i).map Prod.snd).sum +
              (L.map Prod.snd).sum * (((K.drop i).take j).map Prod.snd).sum,
            K.take i ++ (multiBrace G g ((K.drop i).take j),
              q + (((K.drop i).take j).map Prod.snd).sum) :: t.2)

/-- A multi-brace with no outer operations receives every operation as it stands. -/
@[simp]
theorem braceTerms_nil_left (K : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    braceTerms G [] K = [(0, K)] := by
  rw [braceTerms]

/-- Every term of the brace relation carries the total twist parameter of both lists. -/
theorem sum_map_snd_of_mem_braceTerms {L K : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)}
    {t : ℤ × List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)} (ht : t ∈ braceTerms G L K) :
    (t.2.map Prod.snd).sum = (L.map Prod.snd).sum + (K.map Prod.snd).sum := by
  induction L generalizing K t with
  | nil => simp_all
  | cons P L ih =>
    obtain ⟨g, q⟩ := P
    simp only [braceTerms, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨i, -, j, -, t', ht', rfl⟩ := ht
    have h₁ := List.sum_take_add_sum_drop (K.map Prod.snd) i
    have h₂ := List.sum_take_add_sum_drop ((K.drop i).map Prod.snd) j
    simp only [List.map_drop] at h₁ h₂ ih
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.map_take,
      List.map_drop, ih ht']
    omega

end ReducedTensorWords

namespace TensorWords

variable {R : Type uR} {M : Type uM} [CommRing R] [AddCommGroup M] [Module R M]
  (G : InternalGrading R M ℤ)

/-! ### Composition of insertions

Inserting `K₁`, then `g`, then `L` cuts a word into the part before the block of `g`, the block, and
the part after it (`braceInsertion_append_cons`).  Composing with the insertion of `K` distributes
`K` over the three parts by the coproduct identity of insertions, which expresses the composite
of two insertions through the terms of `TauCeti.ReducedTensorWords.braceTerms`. -/

/-- Assemble a word from a cut `u ⊗ v`: the letter `c u` followed by the word `Φ v`. -/
private noncomputable def assemble (c : TensorWords R M →ₗ[R] M)
    (Φ : TensorWords R M →ₗ[R] TensorWords R M) :
    TensorWords R M ⊗[R] TensorWords R M →ₗ[R] TensorWords R M :=
  TensorProduct.lift ((cons R M).compl₁₂ c Φ)

/-- `assemble` on a pure tensor. -/
@[simp]
private theorem assemble_tmul (c : TensorWords R M →ₗ[R] M)
    (Φ : TensorWords R M →ₗ[R] TensorWords R M) (u v : TensorWords R M) :
    assemble c Φ (u ⊗ₜ[R] v) = cons R M (c u) (Φ v) := by
  simp [assemble]

/-- `assemble` after a tensor product of maps of the two halves. -/
private theorem assemble_map (c : TensorWords R M →ₗ[R] M)
    (Φ A B : TensorWords R M →ₗ[R] TensorWords R M) (z : TensorWords R M ⊗[R] TensorWords R M) :
    assemble c Φ (TensorProduct.map A B z) = assemble (c ∘ₗ A) (Φ ∘ₗ B) z := by
  induction z using TensorProduct.inductionOn with
  | tmul u v => simp
  | add z z' hz hz' => simp only [map_add, hz, hz']

/-- `assemble` after a map of the left half. -/
private theorem assemble_rTensor (c : TensorWords R M →ₗ[R] M)
    (Φ f : TensorWords R M →ₗ[R] TensorWords R M) (z : TensorWords R M ⊗[R] TensorWords R M) :
    assemble c Φ (f.rTensor _ z) = assemble (c ∘ₗ f) Φ z := by
  induction z using TensorProduct.inductionOn with
  | tmul u v => simp
  | add z z' hz hz' => simp only [map_add, hz, hz']

/-- The recursion of `braceInsertion` on the first letter, through `assemble`. -/
private theorem braceInsertion_cons_cons' (g : ReducedTensorWords R M →ₗ[R] M) (q : ℤ)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) (x : M) (w : TensorWords R M) :
    braceInsertion G ((g, q) :: L) (cons R M x w) =
      assemble (g ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist (L.map Prod.snd).sum) ∘ₗ
          cons R M x) (braceInsertion G L) (deconcatenation R M w) +
        cons R M (G.koszulTwist (q + (L.map Prod.snd).sum) x)
          (braceInsertion G ((g, q) :: L) w) :=
  braceInsertion_cons_cons G g q L x w

/-- `assemble` after a tensor product of maps of the two halves, as linear maps. -/
private theorem assemble_comp_map (c : TensorWords R M →ₗ[R] M)
    (Φ A B : TensorWords R M →ₗ[R] TensorWords R M) :
    assemble c Φ ∘ₗ TensorProduct.map A B = assemble (c ∘ₗ A) (Φ ∘ₗ B) :=
  TensorProduct.ext' fun u v ↦ by simp

/-- Signs of the letter and of the word pull out of `assemble`. -/
private theorem assemble_smul (u u' : ℤˣ) (c : TensorWords R M →ₗ[R] M)
    (Φ : TensorWords R M →ₗ[R] TensorWords R M) :
    assemble (u • c) (u' • Φ) = (u * u') • assemble c Φ :=
  TensorProduct.ext' fun x y ↦ by
    simp only [assemble_tmul, LinearMap.smul_apply, map_zsmul_unit, LinearMap.smul_apply,
      mul_smul]
    rw [smul_comm]

/-- Concatenate the image of the part of a word before a block with the block's letter `φ b`
followed by the image of the part after it, over all ways of cutting the word into these three
parts. -/
private noncomputable def splitAt (Φ : TensorWords R M →ₗ[R] TensorWords R M)
    (φ : TensorWords R M →ₗ[R] M) (Ψ : TensorWords R M →ₗ[R] TensorWords R M) :
    TensorWords R M →ₗ[R] TensorWords R M :=
  LinearMap.mul' R (TensorWords R M) ∘ₗ
    TensorProduct.map Φ (assemble φ Ψ ∘ₗ deconcatenation R M) ∘ₗ deconcatenation R M

/-- Concatenation with a left part beginning with a letter begins with that letter. -/
private theorem mul'_comp_map_comp_cons (Φ H : TensorWords R M →ₗ[R] TensorWords R M) (y : M)
    (z : TensorWords R M ⊗[R] TensorWords R M) :
    LinearMap.mul' R (TensorWords R M) (TensorProduct.map (cons R M y ∘ₗ Φ) H z) =
      cons R M y (LinearMap.mul' R (TensorWords R M) (TensorProduct.map Φ H z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul u v => simp [cons_mul]
  | add z z' hz hz' => simp only [map_add, hz, hz']

/-- Cutting off a letter before a pinned block is coassociative. -/
private theorem assemble_splitAt (χ : TensorWords R M →ₗ[R] M)
    (Φ H : TensorWords R M →ₗ[R] TensorWords R M) :
    assemble χ (LinearMap.mul' R (TensorWords R M) ∘ₗ TensorProduct.map Φ H ∘ₗ
        deconcatenation R M) ∘ₗ deconcatenation R M =
      LinearMap.mul' R (TensorWords R M) ∘ₗ
        TensorProduct.map (assemble χ Φ ∘ₗ deconcatenation R M) H ∘ₗ deconcatenation R M := by
  have h₁ : assemble χ (LinearMap.mul' R (TensorWords R M) ∘ₗ TensorProduct.map Φ H ∘ₗ
        deconcatenation R M) =
      TensorProduct.lift ((cons R M).compl₁₂ χ
        (LinearMap.mul' R (TensorWords R M) ∘ₗ TensorProduct.map Φ H)) ∘ₗ
        (deconcatenation R M).lTensor (TensorWords R M) :=
    TensorProduct.ext' fun u v ↦ by simp
  have h₂ : TensorProduct.lift ((cons R M).compl₁₂ χ
        (LinearMap.mul' R (TensorWords R M) ∘ₗ TensorProduct.map Φ H)) ∘ₗ
        (TensorProduct.assoc R _ _ _).toLinearMap =
      LinearMap.mul' R (TensorWords R M) ∘ₗ TensorProduct.map (assemble χ Φ) H :=
    TensorProduct.ext_threefold fun u v v' ↦ by simp [cons_mul]
  rw [h₁, LinearMap.comp_assoc, ← deconcatenation_coassoc, ← LinearMap.comp_assoc,
    ← LinearMap.comp_assoc, h₂, ← LinearMap.map_comp_rTensor]
  simp only [LinearMap.comp_assoc]

/-- The recursion of an insertion on the first letter of a twisted word: the letter, twisted by
`c`, either opens the block of the first operation or lies before every block. -/
private theorem braceInsertion_cons_comp_map_koszulTwist_comp_cons
    (h : ReducedTensorWords R M →ₗ[R] M) (p : ℤ)
    (K₁ : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) (c : ℤ) (x : M) :
    braceInsertion G ((h, p) :: K₁) ∘ₗ map (G.koszulTwist c) ∘ₗ cons R M x =
      assemble (h ∘ₗ reducedProjection R M ∘ₗ
          map (G.koszulTwist ((K₁.map Prod.snd).sum + c)) ∘ₗ cons R M x)
        (braceInsertion G K₁ ∘ₗ map (G.koszulTwist c)) ∘ₗ deconcatenation R M +
      cons R M (G.koszulTwist (p + (K₁.map Prod.snd).sum + c) x) ∘ₗ
        braceInsertion G ((h, p) :: K₁) ∘ₗ map (G.koszulTwist c) := by
  have hxx (a b : ℤ) : G.koszulTwist a (G.koszulTwist b x) = G.koszulTwist (a + b) x := by
    rw [← LinearMap.comp_apply, InternalGrading.koszulTwist_comp]
  have hτ (a b : ℤ) (z : TensorWords R M) :
      map (G.koszulTwist a) (map (G.koszulTwist b) z) = map (G.koszulTwist (a + b)) z := by
    rw [← LinearMap.comp_apply, ← map_comp, InternalGrading.koszulTwist_comp]
  refine LinearMap.ext fun u ↦ ?_
  have hd := LinearMap.congr_fun (deconcatenation_natural (G.koszulTwist c)) u
  have ha := LinearMap.congr_fun (assemble_comp_map
    (h ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist (K₁.map Prod.snd).sum) ∘ₗ
      cons R M (G.koszulTwist c x)) (braceInsertion G K₁) (map (G.koszulTwist c))
      (map (G.koszulTwist c))) (deconcatenation R M u)
  simp only [LinearMap.comp_apply] at hd ha
  have hχ : (h ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist (K₁.map Prod.snd).sum) ∘ₗ
      cons R M (G.koszulTwist c x)) ∘ₗ map (G.koszulTwist c) =
      h ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist ((K₁.map Prod.snd).sum + c)) ∘ₗ
        cons R M x :=
    LinearMap.ext fun v ↦ by simp only [LinearMap.comp_apply, map_cons, hxx, hτ]
  simp only [LinearMap.comp_apply, LinearMap.add_apply, map_cons, braceInsertion_cons_cons',
    hd, ha, hχ, hxx]

/-- **Insertion around a pinned block.**  Inserting `K₁`, then `g`, then `L` into a word cuts the
word into the part before the block of `g`, which receives `K₁`, the block of `g`, and the part
after it, which receives `L`; the first two parts are passed by the operations after them. -/
private theorem braceInsertion_append_cons (K₁ : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ))
    (g : ReducedTensorWords R M →ₗ[R] M) (q : ℤ)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    braceInsertion G (K₁ ++ (g, q) :: L) =
      splitAt (braceInsertion G K₁ ∘ₗ map (G.koszulTwist (q + (L.map Prod.snd).sum)))
        (g ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist (L.map Prod.snd).sum))
        (braceInsertion G L) := by
  induction K₁ with
  | nil =>
    simp only [List.nil_append, braceInsertion_nil, LinearMap.id_comp]
    refine linearMap_ext_cons' (by simp [splitAt]) fun x w hw ↦ ?_
    have hτ : map (G.koszulTwist (q + (L.map Prod.snd).sum)) ∘ₗ cons R M x =
        cons R M (G.koszulTwist (q + (L.map Prod.snd).sum) x) ∘ₗ
          map (G.koszulTwist (q + (L.map Prod.snd).sum)) :=
      LinearMap.ext fun v ↦ map_cons _ x v
    rw [braceInsertion_cons_cons', hw]
    simp only [splitAt, LinearMap.comp_apply, deconcatenation_cons, map_add,
      TensorProduct.map_tmul, map_one, one_mul, assemble_tmul, assemble_rTensor,
      reducedProjection_one, map_zero,
      LinearMap.zero_apply, zero_add, LinearMap.map_rTensor, hτ, mul'_comp_map_comp_cons,
      LinearMap.mul'_apply, LinearMap.comp_assoc]
  | cons P K₁ ih =>
    obtain ⟨h, p⟩ := P
    set c := q + (L.map Prod.snd).sum
    set H := assemble (g ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist (L.map Prod.snd).sum))
      (braceInsertion G L) ∘ₗ deconcatenation R M
    have hσ : ((K₁ ++ (g, q) :: L).map Prod.snd).sum = (K₁.map Prod.snd).sum + c := by
      simp [c]
    simp only [List.cons_append]
    refine linearMap_ext_cons' (by simp [splitAt]) fun x w hw ↦ ?_
    have hB := braceInsertion_cons_comp_map_koszulTwist_comp_cons G h p K₁ c x
    rw [braceInsertion_cons_cons', hw, ih, hσ]
    simp only [splitAt, LinearMap.comp_apply, deconcatenation_cons, map_add,
      TensorProduct.map_tmul, map_one, braceInsertion_cons_one, zero_mul, LinearMap.mul'_apply,
      zero_add,
      LinearMap.map_rTensor]
    have hs := LinearMap.congr_fun (assemble_splitAt
      (h ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist ((K₁.map Prod.snd).sum + c)) ∘ₗ
        cons R M x) (braceInsertion G K₁ ∘ₗ map (G.koszulTwist c)) H) w
    simp only [LinearMap.comp_apply] at hs
    rw [LinearMap.comp_assoc, hB, TensorProduct.map_add_left, LinearMap.add_apply, map_add,
      mul'_comp_map_comp_cons, ← hs, add_assoc]

/-- Cutting the result of an insertion off at a block of an operation `φ`. -/
private theorem assemble_comp_deconcatenation_comp_braceInsertion (φ : TensorWords R M →ₗ[R] M)
    (Ψ : TensorWords R M →ₗ[R] TensorWords R M)
    (K : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    assemble φ Ψ ∘ₗ deconcatenation R M ∘ₗ braceInsertion G K =
      ∑ j ∈ Finset.range (K.length + 1),
        assemble (φ ∘ₗ braceInsertion G (K.take j) ∘ₗ
          map (G.koszulTwist ((K.drop j).map Prod.snd).sum))
          (Ψ ∘ₗ braceInsertion G (K.drop j)) ∘ₗ deconcatenation R M := by
  refine LinearMap.ext fun w ↦ ?_
  have hw := LinearMap.congr_fun (deconcatenation_comp_braceInsertion G K) w
  simp only [LinearMap.comp_apply, LinearMap.sum_apply] at hw ⊢
  simp only [hw, map_sum, assemble_map]

/-- **Inserting around a pinned block after an insertion.**  Composing with the insertion of `K`
distributes the operations of `K` over the three parts of the word. -/
private theorem splitAt_comp_braceInsertion (Φ : TensorWords R M →ₗ[R] TensorWords R M)
    (φ : TensorWords R M →ₗ[R] M) (Ψ : TensorWords R M →ₗ[R] TensorWords R M)
    (K : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    splitAt Φ φ Ψ ∘ₗ braceInsertion G K =
      ∑ i ∈ Finset.range (K.length + 1), ∑ j ∈ Finset.range ((K.drop i).length + 1),
        splitAt (Φ ∘ₗ braceInsertion G (K.take i) ∘ₗ
            map (G.koszulTwist ((K.drop i).map Prod.snd).sum))
          (φ ∘ₗ braceInsertion G ((K.drop i).take j) ∘ₗ
            map (G.koszulTwist (((K.drop i).drop j).map Prod.snd).sum))
          (Ψ ∘ₗ braceInsertion G ((K.drop i).drop j)) := by
  refine LinearMap.ext fun w ↦ ?_
  have hw := LinearMap.congr_fun (deconcatenation_comp_braceInsertion G K) w
  simp only [LinearMap.comp_apply, LinearMap.sum_apply] at hw
  have hmap (f : TensorWords R M →ₗ[R] TensorWords R M) (s : Finset ℕ)
      (g : ℕ → TensorWords R M →ₗ[R] TensorWords R M) :
      TensorProduct.map f (∑ j ∈ s, g j) = ∑ j ∈ s, TensorProduct.map f (g j) := by
    simpa only [TensorProduct.mapBilinear_apply] using
      map_sum (TensorProduct.mapBilinear (RingHom.id R) _ _ _ _ f) g s
  simp only [splitAt, LinearMap.comp_apply, LinearMap.sum_apply, hw, map_sum,
    TensorProduct.map_map, LinearMap.comp_assoc,
    assemble_comp_deconcatenation_comp_braceInsertion, hmap]

/-- Signs in the three parts pull out of `splitAt`. -/
private theorem splitAt_smul (u u' u'' : ℤˣ) (Φ : TensorWords R M →ₗ[R] TensorWords R M)
    (φ : TensorWords R M →ₗ[R] M) (Ψ : TensorWords R M →ₗ[R] TensorWords R M) :
    splitAt (u • Φ) (u' • φ) (u'' • Ψ) = (u * (u' * u'')) • splitAt Φ φ Ψ := by
  have h := assemble_smul u' u'' φ Ψ
  refine LinearMap.ext fun w ↦ ?_
  simp only [splitAt, LinearMap.comp_apply, LinearMap.smul_apply, h]
  induction deconcatenation R M w using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [TensorProduct.map_tmul, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.mul'_apply, Units.smul_def, ← Int.cast_smul_eq_zsmul R, smul_mul_assoc,
      mul_smul_comm, smul_smul, Units.val_mul, Int.cast_mul]
    congr 1
    ring
  | add z z' hz hz' => simp only [map_add, hz, hz', smul_add]

/-- `splitAt` is additive in the map of the part after the block. -/
private theorem splitAt_list_sum {ι : Type*} (l : List ι) (u : ι → ℤˣ)
    (Φ : TensorWords R M →ₗ[R] TensorWords R M) (φ : TensorWords R M →ₗ[R] M)
    (Ψ : ι → TensorWords R M →ₗ[R] TensorWords R M) :
    splitAt Φ φ (l.map fun t ↦ u t • Ψ t).sum =
      (l.map fun t ↦ u t • splitAt Φ φ (Ψ t)).sum := by
  have hadd (Ψ₁ Ψ₂ : TensorWords R M →ₗ[R] TensorWords R M) :
      splitAt Φ φ (Ψ₁ + Ψ₂) = splitAt Φ φ Ψ₁ + splitAt Φ φ Ψ₂ := by
    have h : assemble φ (Ψ₁ + Ψ₂) = assemble φ Ψ₁ + assemble φ Ψ₂ :=
      TensorProduct.ext' fun a b ↦ by simp
    simp only [splitAt, h, LinearMap.add_comp, TensorProduct.map_add_right, LinearMap.comp_add]
  have hzero : splitAt Φ φ 0 = 0 := by
    have h : assemble φ 0 = 0 := TensorProduct.ext' fun a b ↦ by simp
    simp only [splitAt, h, LinearMap.zero_comp, TensorProduct.map_zero_right, LinearMap.comp_zero]
  have hsmul (v : ℤˣ) (Ψ' : TensorWords R M →ₗ[R] TensorWords R M) :
      splitAt Φ φ (v • Ψ') = v • splitAt Φ φ Ψ' := by
    simpa using splitAt_smul 1 1 v Φ φ Ψ'
  induction l with
  | nil => simpa using hzero
  | cons t l ih => simp only [List.map_cons, List.sum_cons, hadd, hsmul, ih]

/-- **One term of the composite of two insertions.**  After inserting `K₁ ++ K₂ ++ K₃`, the
insertion of `g` followed by `L` with `K₁` before the block of `g`, `K₂` inside it and `K₃` after
it is the signed sum of the insertions of the lists `K₁ ++ g{K₂} :: N`, for the merged lists `N`
of `L` and `K₃`. -/
private theorem splitAt_term (g : ReducedTensorWords R M →ₗ[R] M) (q : ℤ)
    (L K₁ K₂ K₃ : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ))
    (hK₁ : ∀ P ∈ K₁, LinearMap.IsHomogeneous P.1 (ReducedTensorWords.gradedPiece G) G.piece P.2)
    (hK₂ : ∀ P ∈ K₂, LinearMap.IsHomogeneous P.1 (ReducedTensorWords.gradedPiece G) G.piece P.2) :
    splitAt (map (G.koszulTwist (q + (L.map Prod.snd).sum)) ∘ₗ braceInsertion G K₁ ∘ₗ
        map (G.koszulTwist ((K₂.map Prod.snd).sum + (K₃.map Prod.snd).sum)))
      ((g ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist (L.map Prod.snd).sum)) ∘ₗ
        braceInsertion G K₂ ∘ₗ map (G.koszulTwist (K₃.map Prod.snd).sum))
      ((ReducedTensorWords.braceTerms G L K₃).map fun t ↦
        t.1.negOnePow • braceInsertion G t.2).sum =
    ((ReducedTensorWords.braceTerms G L K₃).map fun t ↦
      (t.1 + (q + (L.map Prod.snd).sum) * (K₁.map Prod.snd).sum +
          (L.map Prod.snd).sum * (K₂.map Prod.snd).sum).negOnePow •
        braceInsertion G (K₁ ++
          (ReducedTensorWords.multiBrace G g K₂, q + (K₂.map Prod.snd).sum) :: t.2)).sum := by
  -- Move the twists of the parts before and inside the block of `g` past the insertions.
  have h₁ (c d : ℤ) : map (G.koszulTwist c) ∘ₗ braceInsertion G K₁ ∘ₗ map (G.koszulTwist d) =
      (c * (K₁.map Prod.snd).sum).negOnePow •
        (braceInsertion G K₁ ∘ₗ map (G.koszulTwist (c + d))) := by
    rw [← LinearMap.comp_assoc, map_koszulTwist_comp_braceInsertion hK₁, LinearMap.smul_comp,
      LinearMap.comp_assoc, ← map_comp, InternalGrading.koszulTwist_comp]
  have h₂ (s e : ℤ) : (g ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist s)) ∘ₗ
      braceInsertion G K₂ ∘ₗ map (G.koszulTwist e) = (s * (K₂.map Prod.snd).sum).negOnePow •
        (ReducedTensorWords.multiBrace G g K₂ ∘ₗ reducedProjection R M ∘ₗ
          map (G.koszulTwist (s + e))) := LinearMap.ext fun w ↦ by
    have h := LinearMap.congr_fun (map_koszulTwist_comp_braceInsertion hK₂ s)
      (map (G.koszulTwist e) w)
    have hp := LinearMap.congr_fun (reducedProjection_comp_braceInsertion G K₂)
      (map (G.koszulTwist s) (map (G.koszulTwist e) w))
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h hp ⊢
    rw [h, map_zsmul_unit, map_zsmul_unit, hp, ← LinearMap.comp_apply (map _), ← map_comp,
      InternalGrading.koszulTwist_comp, ReducedTensorWords.multiBrace_def, LinearMap.comp_apply]
  have hsmul (u u' : ℤˣ) (Φ : TensorWords R M →ₗ[R] TensorWords R M)
      (φ : TensorWords R M →ₗ[R] M) (Ψ : TensorWords R M →ₗ[R] TensorWords R M) :
      splitAt (u • Φ) (u' • φ) Ψ = (u * u') • splitAt Φ φ Ψ := by
    simpa using splitAt_smul u u' 1 Φ φ Ψ
  rw [h₁, h₂, hsmul, splitAt_list_sum, List.smul_sum]
  simp only [List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t ht ↦ ?_)
  have ht₂ := ReducedTensorWords.sum_map_snd_of_mem_braceTerms G ht
  simp only [Function.comp_apply, braceInsertion_append_cons]
  rw [show (L.map Prod.snd).sum + (K₃.map Prod.snd).sum = (t.2.map Prod.snd).sum by omega,
    show q + (L.map Prod.snd).sum + ((K₂.map Prod.snd).sum + (K₃.map Prod.snd).sum) =
      q + (K₂.map Prod.snd).sum + (t.2.map Prod.snd).sum by omega,
    smul_smul, ← Int.negOnePow_add, ← Int.negOnePow_add]
  congr 2
  ring

/-- **Composition of insertions.**  Inserting the operations of `K` and then those of `L` is the
signed sum, over the terms `(e, N)` of `TauCeti.ReducedTensorWords.braceTerms G L K`, of the
insertions of the merged lists `N`, provided every operation of `K` is homogeneous of degree equal
to its twist parameter. -/
theorem braceInsertion_comp_braceInsertion (L K : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ))
    (hK : ∀ P ∈ K, LinearMap.IsHomogeneous P.1 (ReducedTensorWords.gradedPiece G) G.piece P.2) :
    braceInsertion G L ∘ₗ braceInsertion G K =
      ((ReducedTensorWords.braceTerms G L K).map fun t ↦
        t.1.negOnePow • braceInsertion G t.2).sum := by
  induction L generalizing K with
  | nil => simp
  | cons P L ih =>
    obtain ⟨g, q⟩ := P
    have hA := braceInsertion_append_cons G [] g q L
    simp only [List.nil_append, braceInsertion_nil, LinearMap.id_comp] at hA
    rw [hA, splitAt_comp_braceInsertion]
    -- Both sides are double sums over the parts of `K` before and inside the block of `g`.
    simp only [ReducedTensorWords.braceTerms, List.flatMap, List.map_flatten, List.sum_flatten,
      List.map_map, Finset.sum, Finset.range_val, Multiset.range, Multiset.map_coe,
      Multiset.sum_coe, Function.comp_def]
    refine congrArg List.sum (List.map_congr_left fun i _ ↦ ?_)
    refine congrArg List.sum (List.map_congr_left fun j _ ↦ ?_)
    have hK' (P) (hP : P ∈ K.drop i) := hK P (List.mem_of_mem_drop hP)
    have hd : (((K.drop i).take j).map Prod.snd).sum + (((K.drop i).drop j).map Prod.snd).sum =
        ((K.drop i).map Prod.snd).sum := by
      rw [← List.sum_append, ← List.map_append, List.take_append_drop]
    rw [← hd, ih _ fun P hP ↦ hK' P (List.mem_of_mem_drop hP)]
    exact splitAt_term G g q L (K.take i) ((K.drop i).take j) ((K.drop i).drop j)
      (fun P hP ↦ hK P (List.mem_of_mem_take hP)) (fun P hP ↦ hK' P (List.mem_of_mem_take hP))

end TensorWords

namespace ReducedTensorWords

variable {R : Type uR} {M : Type uM} [CommRing R] [AddCommGroup M] [Module R M]
  (G : InternalGrading R M ℤ)

/-- A Taylor map after the restriction of a signed sum of insertions is the signed sum of the
multi-braces. -/
private theorem comp_restrictReduced_list_sum (F : ReducedTensorWords R M →ₗ[R] M)
    (l : List (ℤ × List ((ReducedTensorWords R M →ₗ[R] M) × ℤ))) :
    F ∘ₗ TensorWords.restrictReduced
        ((l.map fun t ↦ t.1.negOnePow • TensorWords.braceInsertion G t.2).sum) =
      (l.map fun t ↦ t.1.negOnePow • multiBrace G F t.2).sum := by
  induction l with
  | nil => exact LinearMap.ext fun w ↦ by simp
  | cons t l ih =>
    refine LinearMap.ext fun w ↦ ?_
    have hw := LinearMap.congr_fun ih w
    simp only [LinearMap.comp_apply, TensorWords.restrictReduced_apply] at hw
    simp only [List.map_cons, List.sum_cons, LinearMap.comp_apply,
      TensorWords.restrictReduced_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add,
      map_zsmul_unit, hw, multiBrace_def]

/-- **The brace relation** of Getzler and Jones.  If every operation `hⱼ` of
`K = [(h₁, p₁), …, (hₛ, pₛ)]` is homogeneous of degree equal to its twist parameter `pⱼ`, then for
`L = [(g₁, q₁), …, (gᵣ, qᵣ)]`

`(F{g₁, …, gᵣ}){h₁, …, hₛ} = ∑ (-1)^e • F{N}`,

the sum over the terms `(e, N)` of `TauCeti.ReducedTensorWords.braceTerms`: the lists `N` that
interleave `h₁, …, hₛ` with `g₁{h_{a₁+1}, …, h_{b₁}}, …, gᵣ{h_{aᵣ+1}, …, h_{bᵣ}}` in this order,
with the sign of each `gᵢ` passing the operations `h₁, …, h_{aᵢ}` before it. -/
theorem multiBrace_multiBrace (F : ReducedTensorWords R M →ₗ[R] M)
    (L K : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ))
    (hK : ∀ P ∈ K, LinearMap.IsHomogeneous P.1 (gradedPiece G) G.piece P.2) :
    multiBrace G (multiBrace G F L) K =
      ((braceTerms G L K).map fun t ↦ t.1.negOnePow • multiBrace G F t.2).sum := by
  rw [multiBrace_def, multiBrace_def, LinearMap.comp_assoc,
    TensorWords.restrictReduced_comp_restrictReduced_braceInsertion,
    TensorWords.braceInsertion_comp_braceInsertion G L K hK, comp_restrictReduced_list_sum]

/-- The terms of the brace relation for one operation on each side: `g` before `h`, `h` inside
`g`, and `h` before `g` with the sign of `g` passing it. -/
theorem braceTerms_singleton_singleton (g h : ReducedTensorWords R M →ₗ[R] M) (q p : ℤ) :
    braceTerms G [(g, q)] [(h, p)] =
      [(0, [(g, q), (h, p)]), (0, [(brace G g h p, q + p)]), (q * p, [(h, p), (g, q)])] := by
  simp [braceTerms, List.range_succ]

/-- **The brace relation for single braces**: `F{g}{h} = F{g, h} + F{g{h}} + (-1)^(q p) F{h, g}`
for `h` homogeneous of degree `p`. -/
theorem brace_brace (F g h : ReducedTensorWords R M →ₗ[R] M) (q p : ℤ)
    (hh : LinearMap.IsHomogeneous h (gradedPiece G) G.piece p) :
    brace G (brace G F g q) h p =
      multiBrace G F [(g, q), (h, p)] + brace G F (brace G g h p) (q + p) +
        (q * p).negOnePow • multiBrace G F [(h, p), (g, q)] := by
  simpa [braceTerms_singleton_singleton, add_assoc] using
    multiBrace_multiBrace G F [(g, q)] [(h, p)] (by simpa using hh)

end ReducedTensorWords

end TauCeti
