/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorCoalgebra.Grading
public import TauCeti.LinearAlgebra.TensorCoalgebra.MultiBrace.Basic
import TauCeti.Algebra.Module.LinearMap.BigOperators

/-!
# The brace relation

Let `M` carry an internal `ℤ`-grading `G`.  The **brace relation** of Getzler and Jones expresses
the multi-brace of a multi-brace as a signed sum of multi-braces,
`(F{g₁, …, gᵣ}){h₁, …, hₛ} = ∑ ± F{…, hⱼ, …, gᵢ{hₐ, …, h_b}, …}`:
the operations `h₁, …, hₛ` are inserted, in order, either directly into `F`, between the blocks of
the `gᵢ`, or into the inputs of some `gᵢ`, giving the inner brace `gᵢ{hₐ, …, h_b}` of `gᵢ` with a
run of consecutive `hⱼ`.  The sign is the Koszul sign `(-1) ^ (pⱼ * qᵢ)` for each `hⱼ`, of
degree `pⱼ`, placed before some `gᵢ`, of twist parameter `qᵢ`; an inner brace `gᵢ{hₐ, …, h_b}` has
twist parameter `qᵢ + pₐ + ⋯ + p_b`.

The configurations and their signs form the list
`TauCeti.ReducedTensorWords.braceConfigs G L K`, defined by recursion on the first operations of
the two lists: either `h₁` comes first, passing all of `g₁, …, gᵣ`, or the block of `g₁` comes
first and takes the run `h₁, …, hⱼ` as its inner brace, which then passes `g₂, …, gᵣ`.

The relation is proved for the insertions themselves, as an identity of endomorphisms of words,
by induction on the first letter of a word: both sides satisfy the same recursion, by the
coproduct identity `TauCeti.TensorWords.deconcatenation_comp_braceInsertion` of the insertions.
The degree hypothesis on the `hⱼ` lets their Koszul twists be moved past the operations.

## Main definitions

* `TauCeti.ReducedTensorWords.braceConfigs`: the signed configurations of the brace relation.

## Main results

* `TauCeti.TensorWords.map_koszulTwist_comp_braceInsertion`: twisting the letters of inserted
  words by `a` is inserting into the twisted word, up to the sign `(-1) ^ (a * ∑ pⱼ)`.
* `TauCeti.TensorWords.braceInsertion_comp_braceInsertion`: the composite of two insertions is the
  signed sum of the insertions of the configurations.
* `TauCeti.ReducedTensorWords.multiBrace_multiBrace`: the brace relation
  `(F{g₁, …, gᵣ}){h₁, …, hₛ} = ∑ ± F{…}`.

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

namespace TensorWords

variable {R : Type uR} {M : Type uM} [CommRing R] [AddCommGroup M] [Module R M]
  (G : InternalGrading R M ℤ)

/-- A Taylor map that is homogeneous of degree `p` commutes with letterwise Koszul twists. -/
private theorem koszulTwist_comp_comp_reducedProjection {h : ReducedTensorWords R M →ₗ[R] M} {p : ℤ}
    (hh : LinearMap.IsHomogeneous h (ReducedTensorWords.gradedPiece G) G.piece p) (a : ℤ) :
    G.koszulTwist a ∘ₗ h ∘ₗ reducedProjection R M =
      negOnePowCast R (a * p) • (h ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist a)) := by
  have hh' : LinearMap.IsHomogeneous h (ReducedTensorWords.grading G).piece G.piece p := by
    rwa [ReducedTensorWords.grading_piece]
  rw [reducedProjection_comp_map, ← LinearMap.comp_assoc, hh'.koszulTwist_comp_eq_smul,
    ReducedTensorWords.koszulTwist_grading, LinearMap.smul_comp, LinearMap.comp_assoc,
    negOnePowCast_eq_intCast]

/-- The words obtained by cutting a word, applying `Φ` to the right half and prepending the image
under `α` of the left half. -/
private noncomputable def cutApply : (TensorWords R M →ₗ[R] M) →ₗ[R]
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

private theorem cutApply_def (α : TensorWords R M →ₗ[R] M)
    (Φ : TensorWords R M →ₗ[R] TensorWords R M) :
    cutApply α Φ = TensorProduct.lift ((cons R M).compl₁₂ α Φ) ∘ₗ deconcatenation R M :=
  rfl

private theorem cutApply_eq_lTensor (α : TensorWords R M →ₗ[R] M)
    (Φ : TensorWords R M →ₗ[R] TensorWords R M) :
    cutApply α Φ = TensorProduct.lift ((cons R M).compl₁₂ α LinearMap.id) ∘ₗ
      Φ.lTensor (TensorWords R M) ∘ₗ deconcatenation R M := by
  rw [cutApply_def, ← LinearMap.comp_assoc]
  congr 1
  exact TensorProduct.ext' fun u v ↦ by simp

private theorem cutApply_comp_map (α : TensorWords R M →ₗ[R] M)
    (Φ : TensorWords R M →ₗ[R] TensorWords R M) (f : M →ₗ[R] M) :
    cutApply α Φ ∘ₗ map f = cutApply (α ∘ₗ map f) (Φ ∘ₗ map f) := by
  rw [cutApply_def, cutApply_def, LinearMap.comp_assoc, deconcatenation_natural,
    ← LinearMap.comp_assoc, TensorProduct.lift_comp_map]
  rfl

private theorem map_comp_cutApply (α : TensorWords R M →ₗ[R] M)
    (Φ : TensorWords R M →ₗ[R] TensorWords R M) (f : M →ₗ[R] M) :
    map f ∘ₗ cutApply α Φ = cutApply (f ∘ₗ α) (map f ∘ₗ Φ) := by
  rw [cutApply_def, cutApply_def, ← LinearMap.comp_assoc]
  congr 1
  exact TensorProduct.ext' fun u v ↦ by simp

/-- The recursion of `braceInsertion` on the first letter, in terms of `cutApply`. -/
private theorem braceInsertion_cons_comp_cons (g : ReducedTensorWords R M →ₗ[R] M) (q : ℤ)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) (x : M) :
    braceInsertion G ((g, q) :: L) ∘ₗ cons R M x =
      cutApply (g ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist (L.map Prod.snd).sum) ∘ₗ
          cons R M x) (braceInsertion G L) +
        cons R M (G.koszulTwist (((g, q) :: L).map Prod.snd).sum x) ∘ₗ
          braceInsertion G ((g, q) :: L) :=
  LinearMap.ext fun w ↦ by
    simp only [LinearMap.comp_apply, LinearMap.add_apply, braceInsertion_cons_cons, cutApply_def,
      List.map_cons, List.sum_cons]

/-- `cutApply` followed by an insertion -/
private theorem cutApply_comp_braceInsertion (β : TensorWords R M →ₗ[R] M)
    (Ξ : TensorWords R M →ₗ[R] TensorWords R M)
    (K : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    cutApply β Ξ ∘ₗ braceInsertion G K =
      ∑ j ∈ Finset.range (K.length + 1),
        cutApply (β ∘ₗ braceInsertion G (K.take j) ∘ₗ
          map (G.koszulTwist ((K.drop j).map Prod.snd).sum))
          (Ξ ∘ₗ braceInsertion G (K.drop j)) := by
  rw [cutApply_def, LinearMap.comp_assoc, deconcatenation_comp_braceInsertion]
  refine LinearMap.ext fun w ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum, cutApply_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← LinearMap.comp_apply (TensorProduct.lift _), TensorProduct.lift_comp_map]
  rfl

private theorem koszulTwist_koszulTwist_apply (a b : ℤ) (x : M) :
    G.koszulTwist a (G.koszulTwist b x) = G.koszulTwist (a + b) x := by
  rw [← LinearMap.comp_apply, InternalGrading.koszulTwist_comp]

private theorem map_koszulTwist_map_koszulTwist_apply (a b : ℤ) (w : TensorWords R M) :
    map (G.koszulTwist a) (map (G.koszulTwist b) w) = map (G.koszulTwist (a + b)) w := by
  rw [← LinearMap.comp_apply, map_koszulTwist_comp_map_koszulTwist]

/-- **Twisting the letters of the inserted words.** When every operation `hᵢ` of `K` is
homogeneous of degree its twist parameter `pᵢ`, twisting the letters of the inserted words by `a`
is twisting the letters of the word by `a` and then inserting, up to the sign
`(-1) ^ (a * ∑ pᵢ)`. -/
theorem map_koszulTwist_comp_braceInsertion (a : ℤ)
    (K : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ))
    (hK : ∀ c ∈ K, LinearMap.IsHomogeneous c.1 (ReducedTensorWords.gradedPiece G) G.piece c.2) :
    map (G.koszulTwist a) ∘ₗ braceInsertion G K =
      negOnePowCast R (a * (K.map Prod.snd).sum) •
        (braceInsertion G K ∘ₗ map (G.koszulTwist a)) := by
  induction K with
  | nil => simp
  | cons c K ih =>
    obtain ⟨h, p⟩ := c
    have hh := hK (h, p) List.mem_cons_self
    have ih := ih fun c hc ↦ hK c (List.mem_cons_of_mem _ hc)
    refine linearMap_ext_cons' (by simp) fun x w hw ↦ ?_
    have hα : G.koszulTwist a ∘ₗ h ∘ₗ reducedProjection R M ∘ₗ
          map (G.koszulTwist (K.map Prod.snd).sum) ∘ₗ cons R M x =
        negOnePowCast R (a * p) • ((h ∘ₗ reducedProjection R M ∘ₗ
          map (G.koszulTwist (K.map Prod.snd).sum) ∘ₗ cons R M (G.koszulTwist a x)) ∘ₗ
            map (G.koszulTwist a)) := by
      refine LinearMap.ext fun u ↦ ?_
      have e := LinearMap.congr_fun (koszulTwist_comp_comp_reducedProjection G hh a)
        (map (G.koszulTwist (K.map Prod.snd).sum) (cons R M x u))
      simp only [LinearMap.comp_apply, LinearMap.smul_apply] at e ⊢
      rw [e]
      simp only [map_cons, map_koszulTwist_map_koszulTwist_apply, koszulTwist_koszulTwist_apply]
      rw [add_comm a]
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hw ⊢
    rw [← LinearMap.comp_apply (braceInsertion G _), braceInsertion_cons_comp_cons, map_cons,
      ← LinearMap.comp_apply (braceInsertion G _) (cons R M _), braceInsertion_cons_comp_cons]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, map_cons, hw]
    rw [← LinearMap.comp_apply (map _) (cutApply _ _), map_comp_cutApply,
      ← LinearMap.comp_apply (cutApply _ _) (map _), cutApply_comp_map, LinearMap.comp_assoc, hα,
      ih]
    simp only [map_smul, LinearMap.smul_apply, smul_smul, ← negOnePowCast_add,
      koszulTwist_koszulTwist_apply, smul_add, List.map_cons, List.sum_cons]
    rw [show a * (K.map Prod.snd).sum + a * p = a * (p + (K.map Prod.snd).sum) by ring,
      add_comm a]
    simp only [LinearMap.comp_assoc]

/-- The empty word goes to a word of positive length or to zero: its projection vanishes. -/
private theorem reducedProjection_braceInsertion_one
    (K : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    reducedProjection R M (braceInsertion G K 1) = 0 := by
  rcases K with _ | ⟨⟨g, q⟩, K⟩
  · simp
  · simp

end TensorWords

namespace ReducedTensorWords

variable {R : Type uR} {M : Type uM} [CommRing R] [AddCommGroup M] [Module R M]
  (G : InternalGrading R M ℤ)

/-- The multi-brace of `F`, read on the positive-length part of a word of the coaugmented tensor
coalgebra, is `F` read on the positive-length part of the inserted words. -/
theorem multiBrace_comp_reducedProjection (F : ReducedTensorWords R M →ₗ[R] M)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    multiBrace G F L ∘ₗ TensorWords.reducedProjection R M =
      F ∘ₗ TensorWords.reducedProjection R M ∘ₗ TensorWords.braceInsertion G L := by
  refine LinearMap.ext fun w ↦ ?_
  conv_rhs => rw [← TensorWords.reducedInclusion_reducedProjection_add_algebraMap_counit R M w]
  simp [multiBrace_def, Algebra.algebraMap_eq_smul_one,
    TensorWords.reducedProjection_braceInsertion_one]

/-- The signed configurations of the **brace relation** for `L = [(g₁, q₁), …, (gᵣ, qᵣ)]` and
`K = [(h₁, p₁), …, (hₛ, pₛ)]`: the pairs `(e, P)` with
`(F{g₁, …, gᵣ}){h₁, …, hₛ} = ∑ (-1) ^ e • F{P}`.  Each list `P` interleaves the `hⱼ` placed
directly into `F` with the inner braces `gᵢ{hₐ, …, h_b}` (possibly `gᵢ{} = gᵢ`), of twist parameter
`qᵢ + pₐ + ⋯ + p_b`, both in their original orders; the exponent `e` adds `pⱼ * qᵢ` whenever
`hⱼ`, directly or inside an inner brace, comes before `gᵢ`.

The recursion is on the first operations: for `L = []` the only configuration is `(0, K)`, and
otherwise either `h₁` comes first, before the block of `g₁`, and passes every `gᵢ`, or the block
`g₁{h₁, …, hⱼ}` comes first, for some `j ≤ s`, and `h₁, …, hⱼ` pass `g₂, …, gᵣ`. -/
noncomputable def braceConfigs :
    List ((ReducedTensorWords R M →ₗ[R] M) × ℤ) → List ((ReducedTensorWords R M →ₗ[R] M) × ℤ) →
      List (ℤ × List ((ReducedTensorWords R M →ₗ[R] M) × ℤ))
  | [], K => [(0, K)]
  | (g, q) :: L, K =>
    (match K with
      | [] => []
      | (h, p) :: K' => (braceConfigs ((g, q) :: L) K').map fun c ↦
          (p * (q + (L.map Prod.snd).sum) + c.1, (h, p) :: c.2)) ++
    (List.range (K.length + 1)).flatMap fun j ↦ (braceConfigs L (K.drop j)).map fun c ↦
      ((L.map Prod.snd).sum * ((K.take j).map Prod.snd).sum + c.1,
        (multiBrace G g (K.take j), q + ((K.take j).map Prod.snd).sum) :: c.2)
termination_by L K => L.length + K.length
decreasing_by
  · simp
  · simp only [List.length_cons, List.length_drop]
    omega

/-- Without outer operations the only configuration inserts every `hⱼ` directly. -/
@[simp]
theorem braceConfigs_nil_left (K : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    braceConfigs G [] K = [(0, K)] := by
  rw [braceConfigs]

private theorem braceConfigs_cons_nil (g : ReducedTensorWords R M →ₗ[R] M) (q : ℤ)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    braceConfigs G ((g, q) :: L) [] =
      (braceConfigs G L []).map fun c ↦ (c.1, (g, q) :: c.2) := by
  rw [braceConfigs]
  simp

/-- The recursion of the configurations when both lists are nonempty: either `h₁` comes first,
passing `g₁, …, gᵣ`, or the block `g₁{h₁, …, hⱼ}` comes first and `h₁, …, hⱼ` pass
`g₂, …, gᵣ`. -/
theorem braceConfigs_cons_cons (g : ReducedTensorWords R M →ₗ[R] M) (q : ℤ)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) (h : ReducedTensorWords R M →ₗ[R] M) (p : ℤ)
    (K : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    braceConfigs G ((g, q) :: L) ((h, p) :: K) =
      (braceConfigs G ((g, q) :: L) K).map (fun c ↦
          (p * (q + (L.map Prod.snd).sum) + c.1, (h, p) :: c.2)) ++
        (List.range (K.length + 2)).flatMap fun j ↦
          (braceConfigs G L (((h, p) :: K).drop j)).map fun c ↦
            ((L.map Prod.snd).sum * ((((h, p) :: K).take j).map Prod.snd).sum + c.1,
              (multiBrace G g (((h, p) :: K).take j),
                q + ((((h, p) :: K).take j).map Prod.snd).sum) :: c.2) := by
  rw [braceConfigs]
  rfl

/-- Without inner operations the only configuration is the list of outer operations. -/
@[simp]
theorem braceConfigs_nil_right (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    braceConfigs G L [] = [(0, L)] := by
  induction L with
  | nil => simp
  | cons c L ih => obtain ⟨g, q⟩ := c; simp [braceConfigs_cons_nil, ih]

/-- Every configuration has total twist parameter the sum of all the twist parameters. -/
theorem sum_snd_of_mem_braceConfigs (L K : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ))
    {c : ℤ × List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)} (hc : c ∈ braceConfigs G L K) :
    (c.2.map Prod.snd).sum = (L.map Prod.snd).sum + (K.map Prod.snd).sum := by
  induction L, K using braceConfigs.induct generalizing c with
  | case1 K => simp_all
  | case2 g q L K ih₁ ih₂ =>
    rcases K with _ | ⟨⟨h, p⟩, K⟩
    · simp only [braceConfigs_nil_right, List.mem_singleton] at hc
      simp [hc]
    rw [braceConfigs_cons_cons] at hc
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
      simp only [List.map_cons, List.sum_cons] at ih₁ ⊢
      rw [ih₁ hc']
      ring
    · obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hc
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hj
      simp only [List.map_cons, List.sum_cons]
      have := List.sum_take_add_sum_drop (((h, p) :: K).map Prod.snd) j
      rw [← List.map_take, ← List.map_drop] at this
      simp only [List.map_cons, List.sum_cons] at this
      rw [ih₂ j hc']
      omega

end ReducedTensorWords

namespace TensorWords

open ReducedTensorWords (braceConfigs)

variable {R : Type uR} {M : Type uM} [CommRing R] [AddCommGroup M] [Module R M]
  (G : InternalGrading R M ℤ)

/-- The signed sum of the insertions of a list of configurations. -/
private noncomputable def configSum (C : List (ℤ × List ((ReducedTensorWords R M →ₗ[R] M) × ℤ))) :
    TensorWords R M →ₗ[R] TensorWords R M :=
  (C.map fun c ↦ negOnePowCast R c.1 • braceInsertion G c.2).sum

@[simp]
private theorem configSum_nil : configSum G (R := R) (M := M) [] = 0 := rfl

@[simp]
private theorem configSum_cons (c : ℤ × List ((ReducedTensorWords R M →ₗ[R] M) × ℤ))
    (C : List (ℤ × List ((ReducedTensorWords R M →ₗ[R] M) × ℤ))) :
    configSum G (c :: C) = negOnePowCast R c.1 • braceInsertion G c.2 + configSum G C := by
  simp [configSum]

private theorem configSum_append (C D : List (ℤ × List ((ReducedTensorWords R M →ₗ[R] M) × ℤ))) :
    configSum G (C ++ D) = configSum G C + configSum G D := by
  simp [configSum]

private theorem configSum_flatMap_range (n : ℕ)
    (f : ℕ → List (ℤ × List ((ReducedTensorWords R M →ₗ[R] M) × ℤ))) :
    configSum G ((List.range n).flatMap f) = ∑ j ∈ Finset.range n, configSum G (f j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, configSum_append, ih,
      Finset.sum_range_succ, List.flatMap_singleton]

private theorem configSum_map_prepend_comp_cons
    (C : List (ℤ × List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)))
    (k : ReducedTensorWords R M →ₗ[R] M) (r e s : ℤ) (x : M)
    (hs : ∀ c ∈ C, (c.2.map Prod.snd).sum = s) :
    configSum G (C.map fun c ↦ (e + c.1, (k, r) :: c.2)) ∘ₗ cons R M x =
      negOnePowCast R e • cutApply (k ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist s) ∘ₗ
        cons R M x) (configSum G C) +
      cons R M (G.koszulTwist (r + s) x) ∘ₗ
        configSum G (C.map fun c ↦ (e + c.1, (k, r) :: c.2)) := by
  induction C with
  | nil => simp
  | cons c C ih =>
    have hc := hs c List.mem_cons_self
    rw [List.map_cons, configSum_cons, configSum_cons, LinearMap.add_comp,
      ih fun c hc ↦ hs c (List.mem_cons_of_mem _ hc), LinearMap.smul_comp,
      braceInsertion_cons_comp_cons, map_add, LinearMap.comp_add]
    simp only [negOnePowCast_add, mul_smul, map_smul, smul_add, LinearMap.comp_smul, List.map_cons,
      List.sum_cons, hc]
    abel

/-- **The signed sum of configurations on a word `x w`.** -/
private theorem configSum_braceConfigs_cons_cons_comp_cons (g : ReducedTensorWords R M →ₗ[R] M)
    (q : ℤ)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) (h : ReducedTensorWords R M →ₗ[R] M) (p : ℤ)
    (K : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) (x : M) :
    configSum G (braceConfigs G ((g, q) :: L) ((h, p) :: K)) ∘ₗ cons R M x =
      negOnePowCast R (p * (q + (L.map Prod.snd).sum)) •
          cutApply (h ∘ₗ reducedProjection R M ∘ₗ
            map (G.koszulTwist (q + (L.map Prod.snd).sum + (K.map Prod.snd).sum)) ∘ₗ cons R M x)
            (configSum G (braceConfigs G ((g, q) :: L) K)) +
        ∑ j ∈ Finset.range (K.length + 2),
          negOnePowCast R ((L.map Prod.snd).sum * ((((h, p) :: K).take j).map Prod.snd).sum) •
            cutApply (ReducedTensorWords.multiBrace G g (((h, p) :: K).take j) ∘ₗ
              reducedProjection R M ∘ₗ map (G.koszulTwist ((L.map Prod.snd).sum +
                ((((h, p) :: K).drop j).map Prod.snd).sum)) ∘ₗ cons R M x)
              (configSum G (braceConfigs G L (((h, p) :: K).drop j))) +
        cons R M (G.koszulTwist (q + (L.map Prod.snd).sum + (p + (K.map Prod.snd).sum)) x) ∘ₗ
          configSum G (braceConfigs G ((g, q) :: L) ((h, p) :: K)) := by
  have hdecomp := ReducedTensorWords.braceConfigs_cons_cons G g q L h p K
  rw [hdecomp, configSum_append, configSum_flatMap_range, LinearMap.add_comp,
    LinearMap.finsetSum_comp,
    configSum_map_prepend_comp_cons (s := q + (L.map Prod.snd).sum + (K.map Prod.snd).sum)
      (hs := fun c hc ↦ by simpa using ReducedTensorWords.sum_snd_of_mem_braceConfigs G _ _ hc)]
  rw [Finset.sum_congr rfl fun j _ ↦ configSum_map_prepend_comp_cons G _ _ _ _
    ((L.map Prod.snd).sum + ((((h, p) :: K).drop j).map Prod.snd).sum) x
      fun c hc ↦ ReducedTensorWords.sum_snd_of_mem_braceConfigs G _ _ hc]
  have ht (j : ℕ) : q + ((((h, p) :: K).take j).map Prod.snd).sum +
      ((L.map Prod.snd).sum + ((((h, p) :: K).drop j).map Prod.snd).sum) =
        q + (L.map Prod.snd).sum + (p + (K.map Prod.snd).sum) := by
    have := List.sum_take_add_sum_drop (((h, p) :: K).map Prod.snd) j
    rw [← List.map_take, ← List.map_drop] at this
    simp only [List.map_cons, List.sum_cons] at this
    omega
  simp only [ht, Finset.sum_add_distrib, ← LinearMap.comp_finsetSum]
  rw [LinearMap.comp_add, show p + (q + (L.map Prod.snd).sum + (K.map Prod.snd).sum) =
      q + (L.map Prod.snd).sum + (p + (K.map Prod.snd).sum) by ring]
  abel

/-- Cutting the left half once more: `cutApply` of a map of left halves that cuts them is the
three-block assembly after cutting twice, by coassociativity. -/
private theorem cutApply_comp_deconcatenation (β : TensorWords R M ⊗[R] TensorWords R M →ₗ[R] M)
    (Ξ : TensorWords R M →ₗ[R] TensorWords R M) :
    cutApply (β ∘ₗ deconcatenation R M) Ξ =
      TensorProduct.lift ((cons R M).compl₁₂ β Ξ) ∘ₗ
        (TensorProduct.assoc R _ _ _).symm.toLinearMap ∘ₗ
          (deconcatenation R M).lTensor (TensorWords R M) ∘ₗ deconcatenation R M := by
  refine LinearMap.ext fun w ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    ← LinearMap.comp_apply ((deconcatenation R M).lTensor _), ← deconcatenation_coassoc,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply, cutApply_def, LinearMap.comp_apply, LinearMap.comp_apply]
  induction deconcatenation R M w using TensorProduct.inductionOn with
  | tmul a b => simp
  | add y z hy hz => simp only [map_add, hy, hz]

/-- Applying a tensor product of maps inside the three-block assembly. -/
private theorem lift_comp_assoc_symm_comp_lTensor_map
    (β : TensorWords R M ⊗[R] TensorWords R M →ₗ[R] M)
    (Ξ A B : TensorWords R M →ₗ[R] TensorWords R M) :
    TensorProduct.lift ((cons R M).compl₁₂ β Ξ) ∘ₗ
        (TensorProduct.assoc R _ _ _).symm.toLinearMap ∘ₗ
          (TensorProduct.map A B).lTensor (TensorWords R M) =
      TensorProduct.lift ((cons R M).compl₁₂ (β ∘ₗ A.lTensor (TensorWords R M)) (Ξ ∘ₗ B)) ∘ₗ
        (TensorProduct.assoc R _ _ _).symm.toLinearMap := by
  refine TensorProduct.ext' fun u z ↦ ?_
  induction z using TensorProduct.inductionOn with
  | tmul a b => simp
  | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]

/-- An insertion after the assembly of a cut word. -/
private theorem braceInsertion_cons_comp_cutApply (g : ReducedTensorWords R M →ₗ[R] M) (q : ℤ)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) (α : TensorWords R M →ₗ[R] M)
    (Ξ : TensorWords R M →ₗ[R] TensorWords R M) :
    braceInsertion G ((g, q) :: L) ∘ₗ cutApply α Ξ =
      cutApply (G.koszulTwist (((g, q) :: L).map Prod.snd).sum ∘ₗ α)
          (braceInsertion G ((g, q) :: L) ∘ₗ Ξ) +
        TensorProduct.lift ((cons R M).compl₁₂ ((g ∘ₗ reducedProjection R M ∘ₗ
            map (G.koszulTwist (L.map Prod.snd).sum)) ∘ₗ
              TensorProduct.lift ((cons R M).compl₁₂ α LinearMap.id)) (braceInsertion G L)) ∘ₗ
          (TensorProduct.assoc R _ _ _).symm.toLinearMap ∘ₗ
            (deconcatenation R M ∘ₗ Ξ).lTensor (TensorWords R M) ∘ₗ deconcatenation R M := by
  have key : braceInsertion G ((g, q) :: L) ∘ₗ TensorProduct.lift ((cons R M).compl₁₂ α Ξ) =
      TensorProduct.lift ((cons R M).compl₁₂
          (G.koszulTwist (((g, q) :: L).map Prod.snd).sum ∘ₗ α)
          (braceInsertion G ((g, q) :: L) ∘ₗ Ξ)) +
        TensorProduct.lift ((cons R M).compl₁₂ ((g ∘ₗ reducedProjection R M ∘ₗ
            map (G.koszulTwist (L.map Prod.snd).sum)) ∘ₗ
              TensorProduct.lift ((cons R M).compl₁₂ α LinearMap.id)) (braceInsertion G L)) ∘ₗ
          (TensorProduct.assoc R _ _ _).symm.toLinearMap ∘ₗ
            (deconcatenation R M ∘ₗ Ξ).lTensor (TensorWords R M) := by
    refine TensorProduct.ext' fun u v ↦ ?_
    simp only [LinearMap.comp_apply, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
      braceInsertion_cons_cons, LinearMap.add_apply, LinearMap.lTensor_tmul,
      LinearEquiv.coe_toLinearMap, List.map_cons, List.sum_cons]
    rw [add_comm]
    congr 1
    induction deconcatenation R M (Ξ v) using TensorProduct.inductionOn with
    | tmul a b => simp
    | add y z hy hz => simp only [TensorProduct.tmul_add, map_add, hy, hz]
  rw [cutApply_def, cutApply_def, ← LinearMap.comp_assoc, key, LinearMap.add_comp]
  simp only [LinearMap.comp_assoc]

omit [AddCommGroup M] [Module R M] in
private theorem lTensor_finset_sum {ι N P Q : Type*} [AddCommMonoid N] [Module R N]
    [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q] (s : Finset ι)
    (f : ι → P →ₗ[R] Q) : (∑ i ∈ s, f i).lTensor N = ∑ i ∈ s, (f i).lTensor N :=
  map_sum (LinearMap.lTensorHom (R := R) N) f s

/-- The three-block assembly after cutting the right half of a cut word and applying a tensor
product of maps to the two pieces. -/
private theorem lift_comp_assoc_symm_comp_lTensor_map_comp (γ α : TensorWords R M →ₗ[R] M)
    (Φ A B : TensorWords R M →ₗ[R] TensorWords R M) :
    TensorProduct.lift ((cons R M).compl₁₂
        (γ ∘ₗ TensorProduct.lift ((cons R M).compl₁₂ α LinearMap.id)) Φ) ∘ₗ
      (TensorProduct.assoc R _ _ _).symm.toLinearMap ∘ₗ
        (TensorProduct.map A B ∘ₗ deconcatenation R M).lTensor (TensorWords R M) ∘ₗ
          deconcatenation R M =
      cutApply ((γ ∘ₗ TensorProduct.lift ((cons R M).compl₁₂ α A)) ∘ₗ deconcatenation R M)
        (Φ ∘ₗ B) := by
  have hβ : (γ ∘ₗ TensorProduct.lift ((cons R M).compl₁₂ α LinearMap.id)) ∘ₗ
      A.lTensor (TensorWords R M) = γ ∘ₗ TensorProduct.lift ((cons R M).compl₁₂ α A) :=
    TensorProduct.ext' fun u v ↦ by simp
  refine LinearMap.ext fun w ↦ ?_
  have h := LinearMap.congr_fun (lift_comp_assoc_symm_comp_lTensor_map
    (γ ∘ₗ TensorProduct.lift ((cons R M).compl₁₂ α LinearMap.id)) Φ A B)
      ((deconcatenation R M).lTensor _ (deconcatenation R M w))
  rw [hβ] at h
  rw [cutApply_comp_deconcatenation]
  simp only [LinearMap.comp_apply, LinearMap.lTensor_comp] at h ⊢
  exact h

/-- **Inserting two lists of operations into a word `x w`**, the expansion along the first letter
of the composite of the two insertions. -/
private theorem braceInsertion_comp_braceInsertion_cons_comp_cons
    (g : ReducedTensorWords R M →ₗ[R] M)
    (q : ℤ) (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) (h : ReducedTensorWords R M →ₗ[R] M)
    (p : ℤ) (K : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) (x : M) :
    braceInsertion G ((g, q) :: L) ∘ₗ braceInsertion G ((h, p) :: K) ∘ₗ cons R M x =
      cutApply (G.koszulTwist (((g, q) :: L).map Prod.snd).sum ∘ₗ h ∘ₗ reducedProjection R M ∘ₗ
          map (G.koszulTwist (K.map Prod.snd).sum) ∘ₗ cons R M x)
          (braceInsertion G ((g, q) :: L) ∘ₗ braceInsertion G K) +
        ∑ j ∈ Finset.range (K.length + 1),
          cutApply (((g ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist (L.map Prod.snd).sum)) ∘ₗ
              TensorProduct.lift ((cons R M).compl₁₂ (h ∘ₗ reducedProjection R M ∘ₗ
                map (G.koszulTwist (K.map Prod.snd).sum) ∘ₗ cons R M x)
                (braceInsertion G (K.take j) ∘ₗ
                  map (G.koszulTwist ((K.drop j).map Prod.snd).sum)))) ∘ₗ deconcatenation R M)
            (braceInsertion G L ∘ₗ braceInsertion G (K.drop j)) +
        (∑ j ∈ Finset.range (((h, p) :: K).length + 1),
          cutApply ((g ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist (L.map Prod.snd).sum) ∘ₗ
              cons R M (G.koszulTwist (((h, p) :: K).map Prod.snd).sum x)) ∘ₗ
                braceInsertion G (((h, p) :: K).take j) ∘ₗ
                  map (G.koszulTwist ((((h, p) :: K).drop j).map Prod.snd).sum))
            (braceInsertion G L ∘ₗ braceInsertion G (((h, p) :: K).drop j)) +
        (cons R M (G.koszulTwist (((g, q) :: L).map Prod.snd).sum
            (G.koszulTwist (((h, p) :: K).map Prod.snd).sum x)) ∘ₗ
          braceInsertion G ((g, q) :: L)) ∘ₗ braceInsertion G ((h, p) :: K)) := by
  rw [braceInsertion_cons_comp_cons G h p K x, LinearMap.comp_add,
    braceInsertion_cons_comp_cutApply,
    ← LinearMap.comp_assoc (braceInsertion G ((h, p) :: K)) (cons R M _),
    braceInsertion_cons_comp_cons G g q L, LinearMap.add_comp, cutApply_comp_braceInsertion,
    deconcatenation_comp_braceInsertion]
  simp only [lTensor_finset_sum, LinearMap.finsetSum_comp, LinearMap.comp_finsetSum]
  rw [Finset.sum_congr rfl fun j _ ↦ lift_comp_assoc_symm_comp_lTensor_map_comp
    (g ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist (L.map Prod.snd).sum))
    (h ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist (K.map Prod.snd).sum) ∘ₗ cons R M x)
    (braceInsertion G L) _ _]

/-- The pointwise form of `map_koszulTwist_comp_braceInsertion`. -/
private theorem map_koszulTwist_braceInsertion (a : ℤ)
    (K : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ))
    (hK : ∀ c ∈ K, LinearMap.IsHomogeneous c.1 (ReducedTensorWords.gradedPiece G) G.piece c.2)
    (w : TensorWords R M) :
    map (G.koszulTwist a) (braceInsertion G K w) =
      negOnePowCast R (a * (K.map Prod.snd).sum) •
        braceInsertion G K (map (G.koszulTwist a) w) := by
  simpa using LinearMap.congr_fun (map_koszulTwist_comp_braceInsertion G a K hK) w

/-- Twisting the letters after inserting `h` and a run of operations into the two halves of a cut
word: the twist passes `h` and the run, with their Koszul signs. -/
private theorem map_koszulTwist_comp_lift_comp_deconcatenation (h : ReducedTensorWords R M →ₗ[R] M)
    (p : ℤ) (K : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ))
    (hK : ∀ c ∈ (h, p) :: K,
      LinearMap.IsHomogeneous c.1 (ReducedTensorWords.gradedPiece G) G.piece c.2)
    (a : ℤ) (x : M) (j : ℕ) :
    map (G.koszulTwist a) ∘ₗ TensorProduct.lift ((cons R M).compl₁₂ (h ∘ₗ
      reducedProjection R M ∘ₗ map (G.koszulTwist (K.map Prod.snd).sum) ∘ₗ cons R M x)
        (braceInsertion G (K.take j) ∘ₗ map (G.koszulTwist ((K.drop j).map Prod.snd).sum))) ∘ₗ
          deconcatenation R M =
      negOnePowCast R (a * p) • negOnePowCast R (a * ((K.take j).map Prod.snd).sum) •
        cutApply ((h ∘ₗ reducedProjection R M ∘ₗ
          map (G.koszulTwist ((K.take j).map Prod.snd).sum) ∘ₗ
            cons R M (G.koszulTwist (a + ((K.drop j).map Prod.snd).sum) x)) ∘ₗ
              map (G.koszulTwist (a + ((K.drop j).map Prod.snd).sum)))
          (braceInsertion G (K.take j) ∘ₗ
            map (G.koszulTwist (a + ((K.drop j).map Prod.snd).sum))) := by
  have hsum : ((K.take j).map Prod.snd).sum + ((K.drop j).map Prod.snd).sum =
      (K.map Prod.snd).sum := by
    rw [List.map_take, List.map_drop, List.sum_take_add_sum_drop]
  set σt := ((K.take j).map Prod.snd).sum
  set σd := ((K.drop j).map Prod.snd).sum
  -- The left halves: `h` opens the block.
  have hα : G.koszulTwist a ∘ₗ h ∘ₗ reducedProjection R M ∘ₗ
      map (G.koszulTwist (K.map Prod.snd).sum) ∘ₗ cons R M x =
      negOnePowCast R (a * p) • ((h ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist σt) ∘ₗ
        cons R M (G.koszulTwist (a + σd) x)) ∘ₗ map (G.koszulTwist (a + σd))) := by
    refine LinearMap.ext fun u ↦ ?_
    have e := LinearMap.congr_fun
      (koszulTwist_comp_comp_reducedProjection G (hK _ List.mem_cons_self) a)
      (map (G.koszulTwist (K.map Prod.snd).sum) (cons R M x u))
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at e ⊢
    rw [e]
    simp only [map_cons, map_koszulTwist_map_koszulTwist_apply, koszulTwist_koszulTwist_apply]
    rw [← hsum, show a + (σt + σd) = σt + (a + σd) by ring]
  -- The right halves: the run of operations.
  have hΦ : map (G.koszulTwist a) ∘ₗ braceInsertion G (K.take j) ∘ₗ map (G.koszulTwist σd) =
      negOnePowCast R (a * σt) •
        (braceInsertion G (K.take j) ∘ₗ map (G.koszulTwist (a + σd))) := by
    refine LinearMap.ext fun u ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply,
      map_koszulTwist_braceInsertion G a _ fun c hc ↦
        hK c (List.mem_cons_of_mem _ (List.mem_of_mem_take hc)),
      map_koszulTwist_map_koszulTwist_apply]
    rfl
  rw [← cutApply_def, map_comp_cutApply, hα, hΦ, map_smul, map_smul, LinearMap.smul_apply,
    smul_comm]

/-- The coefficient of an inner brace `g{h, k₁, …, kⱼ}` in the expansion of the two insertions on
a word `x w`: the block of `g` either starts with the block of `h`, or with `x`. -/
private theorem lift_comp_add_comp_eq_smul_multiBrace (g h : ReducedTensorWords R M →ₗ[R] M) (p : ℤ)
    (L K : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ))
    (hK : ∀ c ∈ (h, p) :: K,
      LinearMap.IsHomogeneous c.1 (ReducedTensorWords.gradedPiece G) G.piece c.2)
    (x : M) (j : ℕ) :
    ((g ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist (L.map Prod.snd).sum)) ∘ₗ
        TensorProduct.lift ((cons R M).compl₁₂ (h ∘ₗ reducedProjection R M ∘ₗ
          map (G.koszulTwist (K.map Prod.snd).sum) ∘ₗ cons R M x)
          (braceInsertion G (K.take j) ∘ₗ map (G.koszulTwist ((K.drop j).map Prod.snd).sum)))) ∘ₗ
        deconcatenation R M +
      (g ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist (L.map Prod.snd).sum) ∘ₗ
          cons R M (G.koszulTwist (p + (K.map Prod.snd).sum) x)) ∘ₗ
        braceInsertion G ((h, p) :: K.take j) ∘ₗ map (G.koszulTwist ((K.drop j).map Prod.snd).sum) =
      negOnePowCast R ((L.map Prod.snd).sum * (p + ((K.take j).map Prod.snd).sum)) •
        (ReducedTensorWords.multiBrace G g ((h, p) :: K.take j) ∘ₗ reducedProjection R M ∘ₗ
          map (G.koszulTwist ((L.map Prod.snd).sum + ((K.drop j).map Prod.snd).sum)) ∘ₗ
            cons R M x) := by
  have hKt' : ∀ c ∈ (h, p) :: K.take j,
      LinearMap.IsHomogeneous c.1 (ReducedTensorWords.gradedPiece G) G.piece c.2 :=
    fun c hc ↦ by
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hK _ List.mem_cons_self
      · exact hK c (List.mem_cons_of_mem _ (List.mem_of_mem_take hc))
  have hsum : ((K.take j).map Prod.snd).sum + ((K.drop j).map Prod.snd).sum =
      (K.map Prod.snd).sum := by
    rw [List.map_take, List.map_drop, List.sum_take_add_sum_drop]
  have hmb (z : TensorWords R M) : ReducedTensorWords.multiBrace G g ((h, p) :: K.take j)
      (reducedProjection R M z) =
        g (reducedProjection R M (braceInsertion G ((h, p) :: K.take j) z)) :=
    LinearMap.congr_fun (ReducedTensorWords.multiBrace_comp_reducedProjection G g _) z
  refine LinearMap.ext fun u ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, hmb, map_cons]
  rw [braceInsertion_cons_cons]
  have e1 := LinearMap.congr_fun
    (map_koszulTwist_comp_lift_comp_deconcatenation G h p K hK (L.map Prod.snd).sum x j) u
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at e1
  set σL := (L.map Prod.snd).sum
  set σt := ((K.take j).map Prod.snd).sum
  set σd := ((K.drop j).map Prod.snd).sum
  have e2 : TensorProduct.lift ((cons R M).compl₁₂ (h ∘ₗ reducedProjection R M ∘ₗ
      map (G.koszulTwist ((K.take j).map Prod.snd).sum) ∘ₗ cons R M (G.koszulTwist (σL + σd) x))
        (braceInsertion G (K.take j))) (deconcatenation R M (map (G.koszulTwist (σL + σd)) u)) =
      cutApply ((h ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist σt) ∘ₗ
          cons R M (G.koszulTwist (σL + σd) x)) ∘ₗ map (G.koszulTwist (σL + σd)))
          (braceInsertion G (K.take j) ∘ₗ map (G.koszulTwist (σL + σd))) u := by
    rw [← cutApply_comp_map, LinearMap.comp_apply, cutApply_def, LinearMap.comp_apply]
  have e3 := map_koszulTwist_braceInsertion G σL _ hKt' (map (G.koszulTwist σd) u)
  rw [e1, e2, e3]
  simp only [List.map_cons, List.sum_cons, map_smul, map_add, smul_add, smul_smul,
    ← negOnePowCast_add, map_koszulTwist_map_koszulTwist_apply, koszulTwist_koszulTwist_apply]
  have e4 : σL + (p + (K.map Prod.snd).sum) = p + σt + (σL + σd) := by rw [← hsum]; ring
  rw [e4, show σL * p + σL * σt = σL * (p + σt) by ring]

/-- The pointwise form of `lift_comp_add_comp_eq_smul_multiBrace`, after cutting a word and
applying `Φ` to the right half. -/
private theorem cutApply_add_cutApply_eq_smul_multiBrace (g h : ReducedTensorWords R M →ₗ[R] M)
    (p : ℤ) (L K : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ))
    (hK : ∀ c ∈ (h, p) :: K,
      LinearMap.IsHomogeneous c.1 (ReducedTensorWords.gradedPiece G) G.piece c.2)
    (x : M) (j : ℕ) (Φ : TensorWords R M →ₗ[R] TensorWords R M) (w : TensorWords R M) :
    cutApply (((g ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist (L.map Prod.snd).sum)) ∘ₗ
        TensorProduct.lift ((cons R M).compl₁₂ (h ∘ₗ reducedProjection R M ∘ₗ
          map (G.koszulTwist (K.map Prod.snd).sum) ∘ₗ cons R M x)
          (braceInsertion G (K.take j) ∘ₗ map (G.koszulTwist ((K.drop j).map Prod.snd).sum)))) ∘ₗ
          deconcatenation R M) Φ w +
      cutApply ((g ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist (L.map Prod.snd).sum) ∘ₗ
        cons R M (G.koszulTwist (p + (K.map Prod.snd).sum) x)) ∘ₗ
          braceInsertion G ((h, p) :: K.take j) ∘ₗ
            map (G.koszulTwist ((K.drop j).map Prod.snd).sum)) Φ w =
      negOnePowCast R ((L.map Prod.snd).sum * (p + ((K.take j).map Prod.snd).sum)) •
        cutApply (ReducedTensorWords.multiBrace G g ((h, p) :: K.take j) ∘ₗ
          reducedProjection R M ∘ₗ
            map (G.koszulTwist ((L.map Prod.snd).sum + ((K.drop j).map Prod.snd).sum)) ∘ₗ
              cons R M x) Φ w := by
  rw [← LinearMap.add_apply, ← LinearMap.map_add₂,
    lift_comp_add_comp_eq_smul_multiBrace G g h p L K hK x j, LinearMap.map_smul₂,
    LinearMap.smul_apply]

/-- Agreement after cutting determines the value. -/
private theorem eq_of_lTensor_deconcatenation_eq {Φ Ψ : TensorWords R M →ₗ[R] TensorWords R M}
    {w : TensorWords R M}
    (h : Φ.lTensor (TensorWords R M) (deconcatenation R M w) =
      Ψ.lTensor (TensorWords R M) (deconcatenation R M w)) : Φ w = Ψ w := by
  have key (Ξ : TensorWords R M →ₗ[R] TensorWords R M) :
      TensorProduct.lid R (TensorWords R M) ((counit R M).rTensor (TensorWords R M)
        (Ξ.lTensor (TensorWords R M) (deconcatenation R M w))) = Ξ w := by
    rw [← LinearMap.comp_apply ((counit R M).rTensor _), LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply,
      ← LinearMap.comp_apply ((counit R M).rTensor _), rTensor_counit_comp_deconcatenation]
    simp
  rw [← key Φ, h, key]

private theorem cutApply_apply_congr (α : TensorWords R M →ₗ[R] M)
    {Φ Ψ : TensorWords R M →ₗ[R] TensorWords R M} {w : TensorWords R M}
    (h : Φ.lTensor (TensorWords R M) (deconcatenation R M w) =
      Ψ.lTensor (TensorWords R M) (deconcatenation R M w)) :
    cutApply α Φ w = cutApply α Ψ w := by
  rw [cutApply_eq_lTensor, cutApply_eq_lTensor, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, h]

/-- The inductive step of `braceInsertion_comp_braceInsertion`: agreement after cutting a word
`w` gives agreement on `x w`. -/
private theorem braceInsertion_braceInsertion_cons (g : ReducedTensorWords R M →ₗ[R] M) (q : ℤ)
    (L : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) (h : ReducedTensorWords R M →ₗ[R] M) (p : ℤ)
    (K : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ))
    (hK : ∀ c ∈ (h, p) :: K,
      LinearMap.IsHomogeneous c.1 (ReducedTensorWords.gradedPiece G) G.piece c.2)
    (x : M) (w : TensorWords R M)
    (ih : ∀ L K : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ),
      (∀ c ∈ K, LinearMap.IsHomogeneous c.1 (ReducedTensorWords.gradedPiece G) G.piece c.2) →
        (braceInsertion G L ∘ₗ braceInsertion G K).lTensor (TensorWords R M)
            (deconcatenation R M w) =
          (configSum G (braceConfigs G L K)).lTensor (TensorWords R M) (deconcatenation R M w)) :
    braceInsertion G ((g, q) :: L) (braceInsertion G ((h, p) :: K) (cons R M x w)) =
      configSum G (braceConfigs G ((g, q) :: L) ((h, p) :: K)) (cons R M x w) := by
  have hKK : ∀ c ∈ K, LinearMap.IsHomogeneous c.1 (ReducedTensorWords.gradedPiece G) G.piece c.2 :=
    fun c hc ↦ hK c (List.mem_cons_of_mem _ hc)
  have hL := LinearMap.congr_fun
    (braceInsertion_comp_braceInsertion_cons_comp_cons G g q L h p K x) w
  have hR := LinearMap.congr_fun (configSum_braceConfigs_cons_cons_comp_cons G g q L h p K x) w
  have hw := eq_of_lTensor_deconcatenation_eq (ih ((g, q) :: L) _ hK)
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smul_apply] at hL hR hw
  rw [hL, hR, hw, cutApply_apply_congr _ (ih _ _ hKK),
    Finset.sum_congr rfl fun j _ ↦ cutApply_apply_congr _
      (ih L (K.drop j) fun c hc ↦ hKK c (List.mem_of_mem_drop hc)),
    Finset.sum_congr rfl fun j _ ↦ cutApply_apply_congr _
      (ih L (((h, p) :: K).drop j) fun c hc ↦ hK c (List.mem_of_mem_drop hc))]
  rw [List.length_cons, show K.length + 2 = K.length + 1 + 1 from rfl,
    Finset.sum_range_succ' _ (K.length + 1), Finset.sum_range_succ' _ (K.length + 1)]
  simp only [List.take_succ_cons, List.drop_succ_cons, List.take_zero, List.drop_zero,
    List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, mul_zero, negOnePowCast_zero,
    one_smul, ReducedTensorWords.multiBrace_nil, braceInsertion_nil, LinearMap.id_comp]
  -- The term in which `h` comes first.
  have hA : G.koszulTwist (q + (L.map Prod.snd).sum) ∘ₗ h ∘ₗ reducedProjection R M ∘ₗ
      map (G.koszulTwist (K.map Prod.snd).sum) ∘ₗ cons R M x =
      negOnePowCast R (p * (q + (L.map Prod.snd).sum)) • (h ∘ₗ reducedProjection R M ∘ₗ
        map (G.koszulTwist (q + (L.map Prod.snd).sum + (K.map Prod.snd).sum)) ∘ₗ cons R M x) := by
    refine LinearMap.ext fun u ↦ ?_
    have e := LinearMap.congr_fun (koszulTwist_comp_comp_reducedProjection G
      (hK (h, p) List.mem_cons_self) (q + (L.map Prod.snd).sum))
        (map (G.koszulTwist (K.map Prod.snd).sum) (cons R M x u))
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at e ⊢
    rw [e, map_koszulTwist_map_koszulTwist_apply, mul_comm]
  -- The term in which `g` comes first, with an empty inner brace.
  have h0 : (g ∘ₗ reducedProjection R M ∘ₗ map (G.koszulTwist (L.map Prod.snd).sum) ∘ₗ
      cons R M (G.koszulTwist (p + (K.map Prod.snd).sum) x)) ∘ₗ
        map (G.koszulTwist (p + (K.map Prod.snd).sum)) =
      g ∘ₗ reducedProjection R M ∘ₗ
        map (G.koszulTwist ((L.map Prod.snd).sum + (p + (K.map Prod.snd).sum))) ∘ₗ cons R M x := by
    refine LinearMap.ext fun u ↦ ?_
    simp only [LinearMap.comp_apply, map_cons, map_koszulTwist_map_koszulTwist_apply,
      koszulTwist_koszulTwist_apply]
  rw [hA, h0, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    ← Finset.sum_congr rfl fun j _ ↦ cutApply_add_cutApply_eq_smul_multiBrace G g h p L K hK x j
      (configSum G (braceConfigs G L (K.drop j))) w,
    Finset.sum_add_distrib, koszulTwist_koszulTwist_apply]
  abel

private theorem configSum_map_prepend_apply_one
    (C : List (ℤ × List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)))
    (k : ReducedTensorWords R M →ₗ[R] M) (r e : ℤ) :
    configSum G (C.map fun c ↦ (e + c.1, (k, r) :: c.2)) 1 = 0 := by
  induction C with
  | nil => simp
  | cons c C ih => simp [ih]

/-- The two insertions and the signed sum agree on a word `x w` once they agree after cutting
`w`. -/
private theorem braceInsertion_braceInsertion_apply_cons
    (L K : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ))
    (hK : ∀ c ∈ K, LinearMap.IsHomogeneous c.1 (ReducedTensorWords.gradedPiece G) G.piece c.2)
    (x : M) (w : TensorWords R M)
    (ih : ∀ L K : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ),
      (∀ c ∈ K, LinearMap.IsHomogeneous c.1 (ReducedTensorWords.gradedPiece G) G.piece c.2) →
        (braceInsertion G L ∘ₗ braceInsertion G K).lTensor (TensorWords R M)
            (deconcatenation R M w) =
          (configSum G (braceConfigs G L K)).lTensor (TensorWords R M) (deconcatenation R M w)) :
    braceInsertion G L (braceInsertion G K (cons R M x w)) =
      configSum G (braceConfigs G L K) (cons R M x w) := by
  rcases L with _ | ⟨⟨g, q⟩, L⟩
  · simp
  rcases K with _ | ⟨⟨h, p⟩, K⟩
  · simp
  exact braceInsertion_braceInsertion_cons G g q L h p K hK x w ih

/-- The two insertions and the signed sum agree on the empty word. -/
private theorem braceInsertion_braceInsertion_one
    (L K : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ)) :
    braceInsertion G L (braceInsertion G K 1) = configSum G (braceConfigs G L K) 1 := by
  rcases L with _ | ⟨⟨g, q⟩, L⟩
  · simp
  rcases K with _ | ⟨⟨h, p⟩, K⟩
  · simp
  rw [ReducedTensorWords.braceConfigs_cons_cons, configSum_append, configSum_flatMap_range]
  simp [configSum_map_prepend_apply_one]

/-- The composite of two insertions is the signed sum of insertions over the configurations of the
brace relation, phrased with `configSum`. -/
private theorem braceInsertion_comp_braceInsertion_eq_configSum
    (L K : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ))
    (hK : ∀ c ∈ K, LinearMap.IsHomogeneous c.1 (ReducedTensorWords.gradedPiece G) G.piece c.2) :
    braceInsertion G L ∘ₗ braceInsertion G K = configSum G (braceConfigs G L K) := by
  let ι := {LK : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ) ×
    List ((ReducedTensorWords R M →ₗ[R] M) × ℤ) //
      ∀ c ∈ LK.2, LinearMap.IsHomogeneous c.1 (ReducedTensorWords.gradedPiece G) G.piece c.2}
  have key := linearMap_ext_cons
    (f := fun i : ι ↦ (braceInsertion G i.val.1 ∘ₗ braceInsertion G i.val.2).lTensor
      (TensorWords R M) ∘ₗ deconcatenation R M)
    (g := fun i : ι ↦ (configSum G (braceConfigs G i.val.1 i.val.2)).lTensor (TensorWords R M) ∘ₗ
      deconcatenation R M)
    (fun i ↦ by
      simp only [LinearMap.comp_apply, deconcatenation_one, LinearMap.lTensor_tmul,
        braceInsertion_braceInsertion_one])
    (fun x w hw i ↦ by
      have hcomm (Φ : TensorWords R M →ₗ[R] TensorWords R M) :
          Φ.lTensor (TensorWords R M) ((cons R M x).rTensor (TensorWords R M)
            (deconcatenation R M w)) =
          (cons R M x).rTensor (TensorWords R M) (Φ.lTensor (TensorWords R M)
            (deconcatenation R M w)) := by
        rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
          ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply]
      have hw' (i : ι) := hw i
      simp only [LinearMap.comp_apply] at hw' ⊢
      rw [deconcatenation_cons, map_add, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
        hcomm, hcomm, hw' i, LinearMap.comp_apply,
        braceInsertion_braceInsertion_apply_cons G _ _ i.property x w
          fun L K hK ↦ hw' ⟨(L, K), hK⟩])
    ⟨(L, K), hK⟩
  exact LinearMap.ext fun w ↦ eq_of_lTensor_deconcatenation_eq (LinearMap.congr_fun key w)

/-- **Composing two insertions.** Inserting the operations of `K` into a word and then those of `L`
into the result is the signed sum, over the configurations `(e, P)` of
`TauCeti.ReducedTensorWords.braceConfigs G L K`, of `(-1) ^ e` times inserting the operations of
`P`.
The operations of `K` must be homogeneous of degree their twist parameters, which is what the
Koszul signs of the configurations require; those of `L` are arbitrary. -/
theorem braceInsertion_comp_braceInsertion (L K : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ))
    (hK : ∀ c ∈ K, LinearMap.IsHomogeneous c.1 (ReducedTensorWords.gradedPiece G) G.piece c.2) :
    braceInsertion G L ∘ₗ braceInsertion G K =
      ((braceConfigs G L K).map fun c ↦ negOnePowCast R c.1 • braceInsertion G c.2).sum :=
  braceInsertion_comp_braceInsertion_eq_configSum G L K hK

end TensorWords

namespace ReducedTensorWords

variable {R : Type uR} {M : Type uM} [CommRing R] [AddCommGroup M] [Module R M]
  (G : InternalGrading R M ℤ)

/-- **The brace relation** of Getzler and Jones: the multi-brace of a multi-brace,
`(F{g₁, …, gᵣ}){h₁, …, hₛ}`, is the signed sum over the configurations `(e, P)` of
`TauCeti.ReducedTensorWords.braceConfigs G L K` of `(-1) ^ e • F{P}`, where each `P` interleaves the
`hⱼ` with the inner braces `gᵢ{hₐ, …, h_b}`.  The operations `hⱼ` must be homogeneous of degree
their twist parameters; the `gᵢ` are arbitrary. -/
theorem multiBrace_multiBrace (F : ReducedTensorWords R M →ₗ[R] M)
    (L K : List ((ReducedTensorWords R M →ₗ[R] M) × ℤ))
    (hK : ∀ c ∈ K, LinearMap.IsHomogeneous c.1 (gradedPiece G) G.piece c.2) :
    multiBrace G (multiBrace G F L) K =
      ((braceConfigs G L K).map fun c ↦ negOnePowCast R c.1 • multiBrace G F c.2).sum := by
  have key : multiBrace G (multiBrace G F L) K = F ∘ₗ TensorWords.restrictReduced
      ((braceConfigs G L K).map fun c ↦
        negOnePowCast R c.1 • TensorWords.braceInsertion G c.2).sum := by
    refine LinearMap.ext fun w ↦ ?_
    rw [multiBrace_def G (multiBrace G F L) K,
      ← TensorWords.braceInsertion_comp_braceInsertion G L K hK]
    simp only [LinearMap.comp_apply, TensorWords.restrictReduced_apply]
    exact LinearMap.congr_fun (multiBrace_comp_reducedProjection G F L) _
  rw [key]
  induction braceConfigs G L K with
  | nil => exact LinearMap.ext fun w ↦ by simp
  | cons c C ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ← ih]
    exact LinearMap.ext fun w ↦ by simp [multiBrace_def]

end ReducedTensorWords

end TauCeti
