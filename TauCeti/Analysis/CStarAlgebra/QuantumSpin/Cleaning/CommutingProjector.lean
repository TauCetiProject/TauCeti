/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.NoncommProd
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.Cleaning.SiteDistance
import Mathlib.Data.Fintype.BigOperators

/-!
# Commuting-projector quantum codes and the BPT union lemma

A *commuting-projector family* (`TauCeti.QuantumSpin.CommutingProjectorFamily`) on a finite set
`Λ` of qudit sites with local basis `S` consists of star projections `proj a` supported on regions
`supp a ⊆ Λ` whose embeddings `term a = inclusion (supp_subset a) (proj a)` pairwise commute.
Their product `globalProj` is the orthogonal projection onto the common `+1`-eigenspace
`codeSpace`, the code of the Hamiltonian `∑ a, (1 - term a)`.

This file defines commuting-projector families, external boundaries (`extBoundary`), and the code
space, and proves the Bravyi–Poulin–Terhal (BPT) union lemma:

* **Union lemma** (`CommutingProjectorFamily.isCorrectable_union_of_separated`): if `A` and `B`
  are disjoint correctable regions and no projector overlaps both `A` and `B`, then `A ∪ B` is
  correctable.

An adjacent-boundary enlargement theorem lives in
`TauCeti.Analysis.CStarAlgebra.QuantumSpin.Cleaning.BoundaryEnlargement`; the boundary-supported
unitary factorization of BPT Lemma 1 (the Disentangling Lemma) remains outstanding.

## References

* S. Bravyi, D. Poulin, B. Terhal, *Tradeoffs for reliable quantum information storage in 2D
  systems*, Phys. Rev. Lett. 104 (2010), 050503; arXiv:0909.5200v1, Lemma 2.
* S. Bravyi, M. B. Hastings, S. Michalakis, *Topological quantum order: stability under local
  perturbations*, J. Math. Phys. 51 (2010), 093512; arXiv:1001.0344v1, §2.3.
-/

public section

open Matrix
open scoped ComplexOrder

namespace TauCeti.QuantumSpin

/-! ### Helper lemmas for star-projection code spaces and local spans -/

section Helpers

variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] {Λ A B : Finset L}

private theorem star_mulVec_dotProduct_eq {α : Type*} [Fintype α]
    (P : Matrix α α ℂ) (u v : α → ℂ) :
    star (P *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (Pᴴ *ᵥ v) := by
  simp only [star_mulVec, dotProduct_mulVec]

omit [DecidableEq L] [Fintype S] [DecidableEq S] in
/-- On the range of a star projection `P`, detectability of `E` is equivalent to
`P * E * P = c • P`. -/
theorem isDetectable_range_iff {α : Type*} [Fintype α]
    {P : Matrix α α ℂ} (hP : IsStarProjection P) (E : Matrix α α ℂ) :
    (LinearMap.range P.mulVecLin).IsDetectable E ↔ ∃ c : ℂ, P * E * P = c • P := by
  have hPh : Pᴴ = P := hP.isSelfAdjoint.star_eq
  rw [Submodule.isDetectable_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, Matrix.ext_iff_mulVec.2 fun v => ?_⟩
    have hdot (u : α → ℂ) : star u ⬝ᵥ ((P * E * P - c • P) *ᵥ v) = 0 := by
      have h1 := hc (P *ᵥ u) ⟨u, rfl⟩ (P *ᵥ v) ⟨v, rfl⟩
      have hPu : star (P *ᵥ u) ⬝ᵥ (E *ᵥ (P *ᵥ v)) = star u ⬝ᵥ ((P * E * P) *ᵥ v) := by
        rw [star_mulVec_dotProduct_eq, hPh, mulVec_mulVec, mulVec_mulVec]
      have hP0 : star (P *ᵥ u) ⬝ᵥ (P *ᵥ v) = star u ⬝ᵥ (P *ᵥ v) := by
        rw [star_mulVec_dotProduct_eq, hPh, mulVec_mulVec, hP.isIdempotentElem.eq]
      rw [hPu, hP0] at h1
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul, h1, sub_self]
    exact sub_eq_zero.1 (by rw [← sub_mulVec]; exact dotProduct_star_self_eq_zero.1 (hdot _))
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    calc star (P *ᵥ u) ⬝ᵥ (E *ᵥ (P *ᵥ v))
        = star u ⬝ᵥ ((P * E * P) *ᵥ v) := by
            rw [star_mulVec_dotProduct_eq, hPh, mulVec_mulVec, mulVec_mulVec]
      _ = star u ⬝ᵥ ((c • P) *ᵥ v) := by rw [hc]
      _ = c * (star (P *ᵥ u) ⬝ᵥ (P *ᵥ v)) := by
            rw [smul_mulVec, dotProduct_smul, smul_eq_mul, star_mulVec_dotProduct_eq, hPh,
              mulVec_mulVec, hP.isIdempotentElem.eq]

/-- Every term in the matrix product expanding
`inclusion hA (single σA τA 1) * inclusion hB (single σB τB 1)`
vanishes except at the unique midpoint gluing `τA` on `A` and `ρ` outside `A`. -/
private theorem inclusion_single_mul_entry (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    (σ τ : ↥(A ∪ B) → S) (ρ ζ η : ↥Λ → S)
    (hne : inclusion hA (single (Finset.restrict₂ (π := fun _ => S) Finset.subset_union_left σ)
        (Finset.restrict₂ (π := fun _ => S) Finset.subset_union_left τ) (1 : ℂ)) ρ ζ *
      inclusion hB (single (Finset.restrict₂ (π := fun _ => S) Finset.subset_union_right σ)
        (Finset.restrict₂ (π := fun _ => S) Finset.subset_union_right τ) (1 : ℂ)) ζ η ≠ 0) :
    (∀ i : ↥Λ, (i : L) ∉ A → ρ i = ζ i) ∧
    (∀ i : ↥Λ, (i : L) ∉ B → ζ i = η i) ∧
    Finset.restrict₂ (π := fun _ => S) hA ρ =
      Finset.restrict₂ (π := fun _ => S) Finset.subset_union_left σ ∧
    Finset.restrict₂ (π := fun _ => S) hA ζ =
      Finset.restrict₂ (π := fun _ => S) Finset.subset_union_left τ ∧
    Finset.restrict₂ (π := fun _ => S) hB ζ =
      Finset.restrict₂ (π := fun _ => S) Finset.subset_union_right σ ∧
    Finset.restrict₂ (π := fun _ => S) hB η =
      Finset.restrict₂ (π := fun _ => S) Finset.subset_union_right τ := by
  have ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
  rw [inclusion_apply] at h1 h2
  have ha1 : ∀ i : ↥Λ, (i : L) ∉ A → ρ i = ζ i := by
    by_contra hc; rw [ite_eq_right hc] at h1; exact h1 rfl
  have hb1 : ∀ i : ↥Λ, (i : L) ∉ B → ζ i = η i := by
    by_contra hc; rw [ite_eq_right hc] at h2; exact h2 rfl
  rw [ite_eq_left ha1] at h1; rw [ite_eq_left hb1] at h2
  have ha2 : Finset.restrict₂ (π := fun _ => S) hA ρ =
        Finset.restrict₂ (π := fun _ => S) Finset.subset_union_left σ ∧
      Finset.restrict₂ (π := fun _ => S) hA ζ =
        Finset.restrict₂ (π := fun _ => S) Finset.subset_union_left τ := by
    by_contra hc
    rw [Matrix.single_apply, ite_eq_right (fun h => hc ⟨h.1.symm, h.2.symm⟩)] at h1
    exact h1 rfl
  have hb2 : Finset.restrict₂ (π := fun _ => S) hB ζ =
        Finset.restrict₂ (π := fun _ => S) Finset.subset_union_right σ ∧
      Finset.restrict₂ (π := fun _ => S) hB η =
        Finset.restrict₂ (π := fun _ => S) Finset.subset_union_right τ := by
    by_contra hc
    rw [Matrix.single_apply, ite_eq_right (fun h => hc ⟨h.1.symm, h.2.symm⟩)] at h2
    exact h2 rfl
  exact ⟨ha1, hb1, ha2.1, ha2.2, hb2.1, hb2.2⟩

/-- Evaluation of the unique surviving term in the matrix-unit factorization on `A ∪ B`. -/
private theorem inclusion_union_single_match (hA : A ⊆ Λ) (hB : B ⊆ Λ) (hd : Disjoint A B)
    (σ τ : ↥(A ∪ B) → S) {ρ η : ↥Λ → S}
    (hoff : ∀ i : ↥Λ, (i : L) ∉ A ∪ B → ρ i = η i)
    (hρσ : Finset.restrict₂ (π := fun _ => S) (Finset.union_subset hA hB) ρ = σ)
    (hητ : Finset.restrict₂ (π := fun _ => S) (Finset.union_subset hA hB) η = τ) :
    ∑ ζ : ↥Λ → S,
      inclusion hA (Matrix.single (Finset.restrict₂ (π := fun _ => S) Finset.subset_union_left σ)
        (Finset.restrict₂ (π := fun _ => S) Finset.subset_union_left τ) (1 : ℂ)) ρ ζ *
      inclusion hB (Matrix.single (Finset.restrict₂ (π := fun _ => S) Finset.subset_union_right σ)
        (Finset.restrict₂ (π := fun _ => S) Finset.subset_union_right τ) (1 : ℂ)) ζ η = 1 := by
  let ζ₀ : ↥Λ → S := fun i =>
    if hi : (i : L) ∈ A then τ ⟨i.val, Finset.mem_union_left B hi⟩ else ρ i
  rw [Finset.sum_eq_single ζ₀]
  · have ha1 : ∀ i : ↥Λ, (i : L) ∉ A → ρ i = ζ₀ i := fun i hi => by simp [ζ₀, hi]
    have hb1 : ∀ i : ↥Λ, (i : L) ∉ B → ζ₀ i = η i := fun i hi => by
      by_cases hiA : (i : L) ∈ A
      · simpa [ζ₀, hiA] using (congrFun hητ ⟨i.val, Finset.mem_union_left B hiA⟩).symm
      · simpa [ζ₀, hiA] using hoff i (by simp [hiA, hi])
    have hρA : Finset.restrict₂ (π := fun _ => S) hA ρ =
        Finset.restrict₂ (π := fun _ => S) Finset.subset_union_left σ :=
      funext fun i => congrFun hρσ ⟨i.val, Finset.mem_union_left B i.property⟩
    have hηB : Finset.restrict₂ (π := fun _ => S) hB η =
        Finset.restrict₂ (π := fun _ => S) Finset.subset_union_right τ :=
      funext fun i => congrFun hητ ⟨i.val, Finset.mem_union_right A i.property⟩
    have hζA : Finset.restrict₂ (π := fun _ => S) hA ζ₀ =
        Finset.restrict₂ (π := fun _ => S) Finset.subset_union_left τ :=
      funext fun i => by simp [ζ₀, i.property]
    have hζB : Finset.restrict₂ (π := fun _ => S) hB ζ₀ =
        Finset.restrict₂ (π := fun _ => S) Finset.subset_union_right σ :=
      funext fun i => by
        simpa [ζ₀, Finset.disjoint_right.1 hd i.property] using
          congrFun hρσ ⟨i.val, Finset.mem_union_right A i.property⟩
    rw [inclusion_apply, ite_eq_left ha1, Matrix.single_apply, ite_eq_left ⟨hρA.symm, hζA.symm⟩,
        inclusion_apply, ite_eq_left hb1, Matrix.single_apply, ite_eq_left ⟨hζB.symm, hηB.symm⟩,
        one_mul]
  · intro ζ _ hne; by_contra h0
    obtain ⟨ha1, _, _, hζA, _, _⟩ := inclusion_single_mul_entry hA hB σ τ ρ ζ η h0
    apply hne; funext i
    by_cases hiA : (i : L) ∈ A
    · simpa [ζ₀, hiA] using congrFun hζA ⟨i.val, hiA⟩
    · simpa [ζ₀, hiA] using (ha1 i hiA).symm
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Every matrix unit on `A ∪ B` (for disjoint `A, B ⊆ Λ`) factors as a product of an operator
supported on `A` and an operator supported on `B`. -/
theorem inclusion_union_single (hA : A ⊆ Λ) (hB : B ⊆ Λ) (hd : Disjoint A B)
    (σ τ : ↥(A ∪ B) → S) :
    inclusion (Finset.union_subset hA hB) (Matrix.single σ τ (1 : ℂ)) =
      inclusion hA (Matrix.single (Finset.restrict₂ (π := fun _ => S) Finset.subset_union_left σ)
        (Finset.restrict₂ (π := fun _ => S) Finset.subset_union_left τ) (1 : ℂ)) *
      inclusion hB (Matrix.single (Finset.restrict₂ (π := fun _ => S) Finset.subset_union_right σ)
        (Finset.restrict₂ (π := fun _ => S) Finset.subset_union_right τ) (1 : ℂ)) := by
  ext ρ η
  rw [Matrix.mul_apply, inclusion_apply]
  by_cases hL : (∀ i : ↥Λ, (i : L) ∉ A ∪ B → ρ i = η i) ∧
      Finset.restrict₂ (π := fun _ => S) (Finset.union_subset hA hB) ρ = σ ∧
      Finset.restrict₂ (π := fun _ => S) (Finset.union_subset hA hB) η = τ
  · rcases hL with ⟨hoff, hρσ, hητ⟩
    rw [ite_eq_left hoff, Matrix.single_apply, ite_eq_left ⟨hρσ.symm, hητ.symm⟩]
    exact (inclusion_union_single_match hA hB hd σ τ hoff hρσ hητ).symm
  · have hlhs : (if ∀ i : ↥Λ, (i : L) ∉ A ∪ B → ρ i = η i then
        Matrix.single σ τ (1 : ℂ)
          (Finset.restrict₂ (π := fun _ => S) (Finset.union_subset hA hB) ρ)
          (Finset.restrict₂ (π := fun _ => S) (Finset.union_subset hA hB) η) else 0) = 0 := by
      by_cases hoff : ∀ i : ↥Λ, (i : L) ∉ A ∪ B → ρ i = η i
      · rw [ite_eq_left hoff, Matrix.single_apply,
          ite_eq_right (fun h => hL ⟨hoff, h.1.symm, h.2.symm⟩)]
      · exact ite_eq_right hoff
    rw [hlhs]; symm
    refine Finset.sum_eq_zero fun ζ _ => ?_; by_contra h0
    obtain ⟨ha1, hb1, hrA, hζA, hζB, hhB⟩ := inclusion_single_mul_entry hA hB σ τ ρ ζ η h0
    exact hL ⟨fun i hi => by
        rw [Finset.mem_union, not_or] at hi; exact (ha1 i hi.1).trans (hb1 i hi.2),
      funext fun i => by
        rcases Finset.mem_union.1 i.property with hi | hi
        · exact congrFun hrA ⟨i.val, hi⟩
        · exact (ha1 ⟨i.val, hB hi⟩ (Finset.disjoint_right.1 hd hi)).trans
            (congrFun hζB ⟨i.val, hi⟩),
      funext fun i => by
        rcases Finset.mem_union.1 i.property with hi | hi
        · exact (hb1 ⟨i.val, hA hi⟩ (Finset.disjoint_left.1 hd hi)).symm.trans
            (congrFun hζA ⟨i.val, hi⟩)
        · exact congrFun hhB ⟨i.val, hi⟩⟩

/-- Detectability on `A ∪ B` reduces to detectability of all products
`inclusion hA O_A * inclusion hB O_B`. -/
theorem isCorrectable_union_of_mul (Q : Submodule ℂ ((Λ → S) → ℂ))
    (hA : A ⊆ Λ) (hB : B ⊆ Λ) (hd : Disjoint A B)
    (h : ∀ (O_A : Matrix (↥A → S) (↥A → S) ℂ) (O_B : Matrix (↥B → S) (↥B → S) ℂ),
      Q.IsDetectable (inclusion hA O_A * inclusion hB O_B)) :
    Q.IsCorrectable (inclusion (S := S) (R := ℂ) (Finset.union_subset hA hB)) := by
  rw [isCorrectable_inclusion_iff]
  intro O
  have hexp : O = ∑ σ, ∑ τ, O σ τ • Matrix.single σ τ (1 : ℂ) := by
    ext σ τ; simp [Matrix.single_apply, ite_and]
  rw [hexp, map_sum, ← Submodule.mem_detectableOperators]
  refine Q.detectableOperators.sum_mem fun σ _ => ?_
  rw [map_sum]
  refine Q.detectableOperators.sum_mem fun τ _ => ?_
  rw [map_smul, inclusion_union_single hA hB hd σ τ]
  exact Submodule.mem_detectableOperators.2 ((h _ _).smul (O σ τ))

end Helpers

/-! ### Commuting-projector families and external boundaries -/

/-- A family of star projections supported on subsets `supp a ⊆ Λ` whose embeddings into the
full region `Λ` pairwise commute. -/
@[ext]
structure CommutingProjectorFamily {L : Type*} [DecidableEq L] (Λ : Finset L) (S : Type*)
    [Fintype S] [DecidableEq S] {ι : Type*} (supp : ι → Finset L) where
  /-- Each projector support lies in the ambient region `Λ`. -/
  supp_subset : ∀ a, supp a ⊆ Λ
  /-- The local star projection on `supp a`. -/
  proj : ∀ a, Matrix (supp a → S) (supp a → S) ℂ
  /-- Every local operator is a star projection. -/
  isStarProjection_proj : ∀ a, IsStarProjection (proj a)
  /-- The embedded projectors pairwise commute. -/
  commute_proj : ∀ a b,
    Commute (inclusion (supp_subset a) (proj a)) (inclusion (supp_subset b) (proj b))

/-- The external boundary of `A` relative to a family of supports `supp`: the sites outside `A`
that lie in some support intersecting `A`. -/
def extBoundary {L ι : Type*} [DecidableEq L] [Fintype ι]
    (supp : ι → Finset L) (A : Finset L) : Finset L :=
  (Finset.univ.biUnion fun a => if Disjoint (supp a) A then ∅ else supp a) \ A

/-- Membership in the external boundary `extBoundary supp A`. -/
theorem mem_extBoundary_iff {L ι : Type*} [DecidableEq L] [Fintype ι]
    {supp : ι → Finset L} {A : Finset L} {x : L} :
    x ∈ extBoundary supp A ↔ x ∉ A ∧ ∃ a, ¬ Disjoint (supp a) A ∧ x ∈ supp a := by
  simp only [extBoundary, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨a, ha⟩, hx⟩
    refine ⟨hx, a, ?_⟩
    by_cases hd : Disjoint (supp a) A
    · simp [hd] at ha
    · exact ⟨hd, by simpa [hd] using ha⟩
  · rintro ⟨hx, a, hd, hxa⟩
    exact ⟨⟨a, by simpa [hd] using hxa⟩, hx⟩

/-- A region is disjoint from its external boundary. -/
theorem disjoint_extBoundary {L ι : Type*} [DecidableEq L] [Fintype ι]
    (supp : ι → Finset L) (A : Finset L) : Disjoint A (extBoundary supp A) :=
  Finset.disjoint_left.2 fun _ hx hmem => (mem_extBoundary_iff.1 hmem).1 hx

/-- The external boundary of any region lies inside `Λ` when every support does. -/
theorem extBoundary_subset {L ι : Type*} [DecidableEq L] [Fintype ι]
    {supp : ι → Finset L} {Λ : Finset L} (hsupp : ∀ a, supp a ⊆ Λ) (A : Finset L) :
    extBoundary supp A ⊆ Λ := fun _ hx => by
  obtain ⟨_, a, _, hxa⟩ := mem_extBoundary_iff.1 hx
  exact hsupp a hxa

/-- Every support intersecting `A` is contained in `A ∪ extBoundary supp A`. -/
theorem supp_subset_union_extBoundary {L ι : Type*} [DecidableEq L] [Fintype ι]
    {supp : ι → Finset L} {A : Finset L} {a : ι} (h : ¬ Disjoint (supp a) A) :
    supp a ⊆ A ∪ extBoundary supp A := fun x hxa => by
  by_cases hx : x ∈ A
  · exact Finset.mem_union_left _ hx
  · exact Finset.mem_union_right _ (mem_extBoundary_iff.2 ⟨hx, a, h, hxa⟩)

namespace CommutingProjectorFamily

variable {L S ι : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] {Λ : Finset L}
  {supp : ι → Finset L} (F : CommutingProjectorFamily Λ S supp)

/-- The `a`-th projector embedded into the full region `Λ`. -/
@[expose]
def term (a : ι) : Matrix (Λ → S) (Λ → S) ℂ :=
  inclusion (F.supp_subset a) (F.proj a)

/-- Each embedded term `F.term a` is a star projection. -/
theorem isStarProjection_term (a : ι) : IsStarProjection (F.term a) := by
  have h := F.isStarProjection_proj a
  exact ⟨by rw [IsIdempotentElem, term, ← map_mul, h.isIdempotentElem.eq],
    by rw [IsSelfAdjoint, term, ← map_star, h.isSelfAdjoint.star_eq]⟩

/-- Any two embedded terms of a commuting-projector family commute. -/
theorem commute_term (a b : ι) : Commute (F.term a) (F.term b) :=
  F.commute_proj a b

/-- The product of the embedded projectors indexed by `s`. -/
def subProj (s : Finset ι) : Matrix (Λ → S) (Λ → S) ℂ :=
  s.noncommProd F.term fun a _ b _ _ => F.commute_term a b

/-- Every subset product `F.subProj s` is a star projection. -/
theorem isStarProjection_subProj (s : Finset ι) : IsStarProjection (F.subProj s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h1 : F.subProj ∅ = 1 := Finset.noncommProd_empty F.term _
      rw [h1]
      exact ⟨by simp [IsIdempotentElem], by simp [IsSelfAdjoint]⟩
  | insert a s ha ih =>
    have hcomm : Commute (F.term a) (F.subProj s) :=
      Finset.noncommProd_commute s F.term _ (F.term a) fun b _ => F.commute_term a b
    have hprod : F.subProj (insert a s) = F.term a * F.subProj s :=
      Finset.noncommProd_insert_of_notMem s a F.term _ ha
    rw [hprod]
    exact ⟨(F.isStarProjection_term a).isIdempotentElem.mul_of_commute hcomm ih.isIdempotentElem,
      by rw [IsSelfAdjoint, star_mul, (F.isStarProjection_term a).isSelfAdjoint.star_eq,
        ih.isSelfAdjoint.star_eq, hcomm.symm.eq]⟩

/-- Any two subset products `F.subProj s` and `F.subProj t` commute. -/
theorem commute_subProj (s t : Finset ι) : Commute (F.subProj s) (F.subProj t) :=
  (Finset.noncommProd_commute s F.term _ (F.subProj t) fun a _ =>
    (Finset.noncommProd_commute t F.term _ (F.term a) fun b _ => F.commute_term a b).symm).symm

/-- On disjoint index sets, `subProj` converts unions into products. -/
theorem subProj_union_of_disjoint [DecidableEq ι] {s t : Finset ι} (h : Disjoint s t) :
    F.subProj (s ∪ t) = F.subProj s * F.subProj t :=
  Finset.noncommProd_union_of_disjoint h F.term _

/-- A subset product commutes with every operator whose support is disjoint from its terms. -/
theorem commute_subProj_inclusion {s : Finset ι} {A : Finset L} (hA : A ⊆ Λ)
    (hd : ∀ a ∈ s, Disjoint (supp a) A) (O : Matrix (↥A → S) (↥A → S) ℂ) :
    Commute (F.subProj s) (inclusion hA O) :=
  (Finset.noncommProd_commute s F.term _ (inclusion hA O) fun a ha =>
    (commute_inclusion_inclusion (F.supp_subset a) hA (hd a ha) (F.proj a) O).symm).symm

/-- If every projector indexed by `s` is supported inside `B ⊆ Λ`, then `F.subProj s` is the
inclusion of a star projection on `B`. -/
theorem exists_inclusion_subProj {s : Finset ι} {B : Finset L} (hB : B ⊆ Λ)
    (hs : ∀ a ∈ s, supp a ⊆ B) :
    ∃ p : Matrix (↥B → S) (↥B → S) ℂ, IsStarProjection p ∧ F.subProj s = inclusion hB p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨1, ⟨by simp [IsIdempotentElem], by simp [IsSelfAdjoint]⟩,
        (Finset.noncommProd_empty F.term _).trans (map_one _).symm⟩
  | insert a s ha ih =>
    obtain ⟨p, hp, hpeq⟩ := ih fun b hb => hs b (Finset.mem_insert_of_mem hb)
    have haB : supp a ⊆ B := hs a (Finset.mem_insert_self a s)
    let pa : Matrix (↥B → S) (↥B → S) ℂ := inclusion haB (F.proj a)
    have hpa : IsStarProjection pa := by
      have h := F.isStarProjection_proj a
      exact ⟨by rw [IsIdempotentElem, ← map_mul, h.isIdempotentElem.eq],
        by rw [IsSelfAdjoint, ← map_star, h.isSelfAdjoint.star_eq]⟩
    have hcomm_Λ : Commute (inclusion hB pa) (inclusion hB p) := by
      rw [show inclusion hB pa = F.term a from inclusion_inclusion haB hB _, ← hpeq]
      exact Finset.noncommProd_commute s F.term _ (F.term a) fun b _ => F.commute_term a b
    have hcomm : Commute pa p := by
      by_cases hne : Nonempty S
      · exact inclusion_injective hB (by rw [map_mul, map_mul, hcomm_Λ.eq])
      · by_cases hBne : B.Nonempty
        · obtain ⟨b, hb⟩ := hBne
          have : IsEmpty (↥B → S) := ⟨fun σ => hne ⟨σ ⟨b, hb⟩⟩⟩
          exact Subsingleton.elim (pa * p) (p * pa)
        · have : IsEmpty ↥B := ⟨fun x => hBne ⟨x.val, x.property⟩⟩
          have : Unique (↥B → S) := Pi.uniqueOfIsEmpty _
          ext σ τ; simp [Matrix.mul_apply, Subsingleton.elim _ σ, mul_comm]
    refine ⟨pa * p, ⟨hpa.isIdempotentElem.mul_of_commute hcomm hp.isIdempotentElem,
      by rw [IsSelfAdjoint, star_mul, hpa.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq,
        hcomm.symm.eq]⟩, ?_⟩
    rw [show F.subProj (insert a s) = F.term a * F.subProj s from
        Finset.noncommProd_insert_of_notMem s a F.term _ ha,
      map_mul, show inclusion hB pa = F.term a from inclusion_inclusion haB hB _, ← hpeq]

section Global

variable [Fintype ι]

/-- The global ground projector `∏ a, term a`. -/
@[expose]
def globalProj : Matrix (Λ → S) (Λ → S) ℂ :=
  F.subProj Finset.univ

/-- The global ground projector `F.globalProj` is a star projection. -/
theorem isStarProjection_globalProj : IsStarProjection F.globalProj :=
  F.isStarProjection_subProj Finset.univ

/-- Right multiplication by any subset projector leaves `F.globalProj` invariant. -/
theorem globalProj_mul_subProj (s : Finset ι) : F.globalProj * F.subProj s = F.globalProj := by
  classical
  have hunion : (Finset.univ : Finset ι) = s ∪ (Finset.univ \ s) := by ext a; simp
  have hsplit : F.subProj Finset.univ = F.subProj s * F.subProj (Finset.univ \ s) := by
    conv_lhs => rw [hunion]
    exact F.subProj_union_of_disjoint Finset.disjoint_sdiff
  unfold globalProj
  rw [hsplit, Matrix.mul_assoc, (F.commute_subProj (Finset.univ \ s) s).eq,
    ← Matrix.mul_assoc, (F.isStarProjection_subProj s).isIdempotentElem.eq]

/-- Left multiplication by any subset projector leaves `F.globalProj` invariant. -/
theorem subProj_mul_globalProj (s : Finset ι) : F.subProj s * F.globalProj = F.globalProj := by
  unfold globalProj
  rw [← (F.commute_subProj Finset.univ s).eq]
  exact F.globalProj_mul_subProj s

/-- The code space: the common `+1`-eigenspace (range of `globalProj`). -/
def codeSpace : Submodule ℂ ((Λ → S) → ℂ) :=
  LinearMap.range F.globalProj.mulVecLin

/-- An operator is detectable on `F.codeSpace` iff its compression by `F.globalProj` is scalar. -/
theorem isDetectable_codeSpace_iff (E : Matrix (Λ → S) (Λ → S) ℂ) :
    F.codeSpace.IsDetectable E ↔ ∃ c : ℂ, F.globalProj * E * F.globalProj = c • F.globalProj :=
  isDetectable_range_iff F.isStarProjection_globalProj E

/-- Membership in `codeSpace` means being fixed by every local projector. -/
theorem mem_codeSpace_iff {ψ : (Λ → S) → ℂ} :
    ψ ∈ F.codeSpace ↔ ∀ a, F.term a *ᵥ ψ = ψ := by
  constructor
  · rintro ⟨v, rfl⟩ a
    have hmul : F.term a * F.globalProj = F.globalProj := by
      have : F.subProj {a} = F.term a := Finset.noncommProd_singleton a F.term
      rw [← this]; exact F.subProj_mul_globalProj {a}
    exact (Matrix.mulVec_mulVec v (F.term a) F.globalProj).trans (by rw [hmul]; rfl)
  · intro h
    refine ⟨ψ, ?_⟩
    suffices hs : ∀ s : Finset ι, F.subProj s *ᵥ ψ = ψ from hs Finset.univ
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [show F.subProj ∅ = 1 from Finset.noncommProd_empty F.term _, one_mulVec]
    | insert a s ha ih =>
      have hprod : F.subProj (insert a s) = F.term a * F.subProj s :=
        Finset.noncommProd_insert_of_notMem s a F.term _ ha
      rw [hprod, ← mulVec_mulVec, ih, h a]

/-! ### BPT Lemma 2: Union Lemma -/

omit [DecidableEq S] in
private theorem separated_mul_detectable {P PA PC OA OB : Matrix (Λ → S) (Λ → S) ℂ}
    {cA cB : ℂ} (hP : P = PA * PC) (hcomm : Commute PA PC)
    (hPA_abs : P * PA = P) (hPC_abs : P * PC = P)
    (hA_PC : Commute OA PC) (hB_PA : Commute PA OB)
    (hcA : P * OA * P = cA • P) (hcB : P * OB * P = cB • P) :
    P * (OA * OB) * P = (cA * cB) • P := by
  have hP' : PC * PA = P := hcomm.symm.eq.trans hP.symm
  calc P * (OA * OB) * P
      = P * OA * (OB * (PA * PC)) := by
          conv_lhs => arg 2; rw [hP]
          simp only [Matrix.mul_assoc]
    _ = P * OA * (PA * (OB * PC)) := by
          rw [← Matrix.mul_assoc OB, hB_PA.symm.eq, Matrix.mul_assoc]
          simp only [Matrix.mul_assoc]
    _ = (P * OA * PA) * (OB * PC) := by simp only [Matrix.mul_assoc]
    _ = (P * OA * (PC * PA)) * (OB * PC) := by
          congr 1
          conv_lhs => rw [← hPC_abs]
          rw [Matrix.mul_assoc P PC OA, hA_PC.symm.eq, ← Matrix.mul_assoc P OA PC,
              Matrix.mul_assoc (P * OA) PC PA]
    _ = (P * OA * P) * (OB * PC) := by rw [hP']
    _ = cA • (P * OB * PC) := by rw [hcA, Matrix.smul_mul, Matrix.mul_assoc]
    _ = cA • (P * OB * (PA * PC)) := by
          congr 1
          conv_lhs => rw [← hPA_abs]
          rw [Matrix.mul_assoc P PA OB, hB_PA.eq, ← Matrix.mul_assoc P OB PA,
              Matrix.mul_assoc (P * OB) PA PC]
    _ = cA • (P * OB * P) := by rw [← hP]
    _ = (cA * cB) • P := by rw [hcB, smul_smul]

/-- **BPT Union Lemma**: if `A` and `B` are disjoint erasure-correctable regions and no projector
intersects both `A` and `B`, then `A ∪ B` is erasure-correctable. -/
theorem isCorrectable_union_of_separated {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    (hd : Disjoint A B) (hsep : ∀ a, Disjoint (supp a) A ∨ Disjoint (supp a) B)
    (hcorrA : F.codeSpace.IsCorrectable (inclusion (S := S) (R := ℂ) hA))
    (hcorrB : F.codeSpace.IsCorrectable (inclusion (S := S) (R := ℂ) hB)) :
    F.codeSpace.IsCorrectable (inclusion (S := S) (R := ℂ) (Finset.union_subset hA hB)) := by
  rw [isCorrectable_inclusion_iff] at hcorrA hcorrB
  classical
  let sA : Finset ι := Finset.univ.filter fun a => ¬ Disjoint (supp a) A
  let sC : Finset ι := Finset.univ \ sA
  have hPeq : F.globalProj = F.subProj sA * F.subProj sC := by
    unfold globalProj
    have hu : (Finset.univ : Finset ι) = sA ∪ sC := by ext a; simp [sC]
    rw [hu, F.subProj_union_of_disjoint Finset.disjoint_sdiff]
  refine isCorrectable_union_of_mul F.codeSpace hA hB hd fun O_A O_B => ?_
  obtain ⟨cA, hcA⟩ := (F.isDetectable_codeSpace_iff _).1 (hcorrA O_A)
  obtain ⟨cB, hcB⟩ := (F.isDetectable_codeSpace_iff _).1 (hcorrB O_B)
  have hcomm_A_PC : Commute (inclusion hA O_A) (F.subProj sC) :=
    (F.commute_subProj_inclusion hA (fun a ha => by
      simp only [sC, Finset.mem_sdiff, Finset.mem_univ, true_and, sA, Finset.mem_filter,
        not_not] at ha; exact ha) O_A).symm
  have hcomm_B_PA : Commute (F.subProj sA) (inclusion hB O_B) :=
    F.commute_subProj_inclusion hB (fun a ha => by
      simp only [sA, Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact (hsep a).resolve_left ha) O_B
  exact (F.isDetectable_codeSpace_iff _).2 ⟨cA * cB,
    separated_mul_detectable hPeq (F.commute_subProj sA sC)
      (F.globalProj_mul_subProj sA) (F.globalProj_mul_subProj sC)
      hcomm_A_PC hcomm_B_PA hcA hcB⟩

end Global

end CommutingProjectorFamily

end TauCeti.QuantumSpin
