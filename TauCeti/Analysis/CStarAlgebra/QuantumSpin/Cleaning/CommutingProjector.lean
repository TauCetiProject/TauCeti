/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.NoncommProd
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.Cleaning.SiteDistance
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Data.Matrix.Basis
import TauCeti.LinearAlgebra.Matrix.DotProduct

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
        rw [Matrix.star_mulVec_dotProduct, hPh, mulVec_mulVec, mulVec_mulVec]
      have hP0 : star (P *ᵥ u) ⬝ᵥ (P *ᵥ v) = star u ⬝ᵥ (P *ᵥ v) := by
        rw [Matrix.star_mulVec_dotProduct, hPh, mulVec_mulVec, hP.isIdempotentElem.eq]
      rw [hPu, hP0] at h1
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul, h1, sub_self]
    exact sub_eq_zero.1 (by rw [← sub_mulVec]; exact dotProduct_star_self_eq_zero.1 (hdot _))
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    calc star (P *ᵥ u) ⬝ᵥ (E *ᵥ (P *ᵥ v))
        = star u ⬝ᵥ ((P * E * P) *ᵥ v) := by
            rw [Matrix.star_mulVec_dotProduct, hPh, mulVec_mulVec, mulVec_mulVec]
      _ = star u ⬝ᵥ ((c • P) *ᵥ v) := by rw [hc]
      _ = c * (star (P *ᵥ u) ⬝ᵥ (P *ᵥ v)) := by
            rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.star_mulVec_dotProduct, hPh,
              mulVec_mulVec, hP.isIdempotentElem.eq]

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
  rw [inclusion_apply, inclusion_mul_inclusion_apply hA hB hd]
  have hoff : (∀ i : ↥Λ, (i : L) ∉ A ∪ B → ρ i = η i) ↔
      ∀ i : ↥Λ, (i : L) ∉ A → (i : L) ∉ B → ρ i = η i := by
    simp only [Finset.mem_union, not_or, and_imp]
  have hres (ξ : ↥Λ → S) (ζ : ↥(A ∪ B) → S) :
      ζ = Finset.restrict₂ (π := fun _ => S) (Finset.union_subset hA hB) ξ ↔
        Finset.restrict₂ (π := fun _ => S) Finset.subset_union_left ζ =
          Finset.restrict₂ (π := fun _ => S) hA ξ ∧
        Finset.restrict₂ (π := fun _ => S) Finset.subset_union_right ζ =
          Finset.restrict₂ (π := fun _ => S) hB ξ := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩; funext i
      rcases Finset.mem_union.1 i.property with hi | hi
      · exact congrFun h1 ⟨i.val, hi⟩
      · exact congrFun h2 ⟨i.val, hi⟩
  refine if_congr hoff ?_ rfl
  simp only [Matrix.single_apply, mul_ite, mul_one, mul_zero, hres]
  by_cases h1 : Finset.restrict₂ (π := fun _ => S) Finset.subset_union_left σ =
      Finset.restrict₂ (π := fun _ => S) hA ρ <;>
    by_cases h2 : Finset.restrict₂ (π := fun _ => S) Finset.subset_union_right σ =
      Finset.restrict₂ (π := fun _ => S) hB ρ <;>
    by_cases h3 : Finset.restrict₂ (π := fun _ => S) Finset.subset_union_left τ =
      Finset.restrict₂ (π := fun _ => S) hA η <;>
    by_cases h4 : Finset.restrict₂ (π := fun _ => S) Finset.subset_union_right τ =
      Finset.restrict₂ (π := fun _ => S) hB η <;>
    simp [h1, h2, h3, h4]

/-- Detectability on `A ∪ B` reduces to detectability of all products
`inclusion hA O_A * inclusion hB O_B`. -/
theorem isCorrectable_union_of_mul (Q : Submodule ℂ ((Λ → S) → ℂ))
    (hA : A ⊆ Λ) (hB : B ⊆ Λ) (hd : Disjoint A B)
    (h : ∀ (O_A : Matrix (↥A → S) (↥A → S) ℂ) (O_B : Matrix (↥B → S) (↥B → S) ℂ),
      Q.IsDetectable (inclusion hA O_A * inclusion hB O_B)) :
    Q.IsCorrectable (inclusion (S := S) (R := ℂ) (Finset.union_subset hA hB)) := by
  rw [isCorrectable_inclusion_iff]
  intro O
  rw [show inclusion (Finset.union_subset hA hB) O =
      ∑ σ, ∑ τ, O σ τ • inclusion (Finset.union_subset hA hB) (Matrix.single σ τ (1 : ℂ)) from
    (inclusion (Finset.union_subset hA hB)).toAlgHom.toLinearMap.apply_eq_sum_sum_smul_single O,
    ← Submodule.mem_detectableOperators]
  refine Q.detectableOperators.sum_mem fun σ _ => Q.detectableOperators.sum_mem fun τ _ => ?_
  rw [inclusion_union_single hA hB hd σ τ]
  exact Submodule.mem_detectableOperators.2 ((h _ _).smul (O σ τ))

/-- Multiplicative compression of a commuting product of two detectable operators: if
`P = PA * PC` with `PA` and `PC` commuting and absorbed by `P`, `OA` commutes with `PC`, `OB`
commutes with `PA`, and `P * OA * P = cA • P`, `P * OB * P = cB • P`, then
`P * (OA * OB) * P = (cA * cB) • P`. -/
theorem separated_mul_detectable {R A : Type*} [Monoid R] [Semigroup A] [MulAction R A]
    [IsScalarTower R A A] {P PA PC OA OB : A} {cA cB : R} (hP : P = PA * PC)
    (hcomm : Commute PA PC) (hPA_abs : P * PA = P) (hPC_abs : P * PC = P)
    (hA_PC : Commute OA PC) (hB_PA : Commute PA OB)
    (hcA : P * OA * P = cA • P) (hcB : P * OB * P = cB • P) :
    P * (OA * OB) * P = (cA * cB) • P := by
  have hP' : PC * PA = P := hcomm.symm.eq.trans hP.symm
  calc P * (OA * OB) * P
      = P * OA * (OB * (PA * PC)) := by
          conv_lhs => arg 2; rw [hP]
          simp only [mul_assoc]
    _ = (P * OA * PA) * (OB * PC) := by
          rw [← mul_assoc OB, hB_PA.symm.eq]; simp only [mul_assoc]
    _ = (P * OA * (PC * PA)) * (OB * PC) := by
          congr 1
          conv_lhs => rw [← hPC_abs]
          rw [mul_assoc P PC OA, hA_PC.symm.eq, ← mul_assoc P OA PC, mul_assoc (P * OA) PC PA]
    _ = (P * OA * P) * (OB * PC) := by rw [hP']
    _ = cA • (P * OB * PC) := by rw [hcA, smul_mul_assoc, mul_assoc]
    _ = cA • (P * OB * (PA * PC)) := by
          congr 1
          conv_lhs => rw [← hPA_abs]
          rw [mul_assoc P PA OB, hB_PA.eq, ← mul_assoc P OB PA, mul_assoc (P * OB) PA PC]
    _ = cA • (P * OB * P) := by rw [← hP]
    _ = (cA * cB) • P := by rw [hcB, smul_smul]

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
theorem isStarProjection_term (a : ι) : IsStarProjection (F.term a) :=
  (F.isStarProjection_proj a).map (inclusion (F.supp_subset a))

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
      rw [show F.subProj ∅ = 1 from Finset.noncommProd_empty F.term _]
      exact IsStarProjection.one _
  | insert a s ha ih =>
      have hcomm : Commute (F.term a) (F.subProj s) :=
        Finset.noncommProd_commute s F.term _ (F.term a) fun b _ => F.commute_term a b
      rw [show F.subProj (insert a s) = F.term a * F.subProj s from
        Finset.noncommProd_insert_of_notMem s a F.term _ ha]
      exact (F.isStarProjection_term a).mul ih hcomm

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
      exact ⟨1, IsStarProjection.one _,
        (Finset.noncommProd_empty F.term _).trans (map_one _).symm⟩
  | insert a s ha ih =>
    obtain ⟨p, hp, hpeq⟩ := ih fun b hb => hs b (Finset.mem_insert_of_mem hb)
    have haB : supp a ⊆ B := hs a (Finset.mem_insert_self a s)
    let pa : Matrix (↥B → S) (↥B → S) ℂ := inclusion haB (F.proj a)
    have hpa : IsStarProjection pa := (F.isStarProjection_proj a).map (inclusion haB)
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
    refine ⟨pa * p, hpa.mul hp hcomm, ?_⟩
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

/-- Factorization of `F.globalProj` into a subset product `F.subProj s` and its complement. -/
theorem globalProj_eq_subProj_mul_sdiff [DecidableEq ι] (s : Finset ι) :
    F.globalProj = F.subProj s * F.subProj (Finset.univ \ s) := by
  unfold globalProj
  conv_lhs => rw [← Finset.union_sdiff_of_subset (Finset.subset_univ s)]
  exact F.subProj_union_of_disjoint Finset.disjoint_sdiff

/-- Partition the projector indices into those overlapping `A` and the remainder, yielding a
factorization `F.globalProj = F.subProj sA * F.subProj sR` whose right factor commutes with every
observable supported on `A`. -/
theorem exists_globalProj_factor_touching {A : Finset L} (hA : A ⊆ Λ) :
    ∃ sA sR : Finset ι,
      (∀ a ∈ sA, ¬ Disjoint (supp a) A) ∧
      F.globalProj = F.subProj sA * F.subProj sR ∧
      ∀ O_A : Matrix (↥A → S) (↥A → S) ℂ, Commute (inclusion hA O_A) (F.subProj sR) := by
  classical
  let sA : Finset ι := Finset.univ.filter fun a => ¬ Disjoint (supp a) A
  refine ⟨sA, Finset.univ \ sA, fun a ha => (Finset.mem_filter.1 ha).2,
    F.globalProj_eq_subProj_mul_sdiff sA, fun O_A =>
      (F.commute_subProj_inclusion hA (fun a ha => by
        simp only [sA, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
          not_not] at ha; exact ha) O_A).symm⟩

/-- Right multiplication by any subset projector leaves `F.globalProj` invariant. -/
theorem globalProj_mul_subProj (s : Finset ι) : F.globalProj * F.subProj s = F.globalProj := by
  classical
  rw [F.globalProj_eq_subProj_mul_sdiff s, Matrix.mul_assoc,
    (F.commute_subProj (Finset.univ \ s) s).eq, ← Matrix.mul_assoc,
    (F.isStarProjection_subProj s).isIdempotentElem.eq]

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

/-- **BPT Union Lemma**: if `A` and `B` are disjoint erasure-correctable regions and no projector
intersects both `A` and `B`, then `A ∪ B` is erasure-correctable. -/
theorem isCorrectable_union_of_separated {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    (hd : Disjoint A B) (hsep : ∀ a, Disjoint (supp a) A ∨ Disjoint (supp a) B)
    (hcorrA : F.codeSpace.IsCorrectable (inclusion (S := S) (R := ℂ) hA))
    (hcorrB : F.codeSpace.IsCorrectable (inclusion (S := S) (R := ℂ) hB)) :
    F.codeSpace.IsCorrectable (inclusion (S := S) (R := ℂ) (Finset.union_subset hA hB)) := by
  rw [isCorrectable_inclusion_iff] at hcorrA hcorrB
  obtain ⟨sA, sC, hsA, hPeq, hcomm_A_PC⟩ := F.exists_globalProj_factor_touching hA
  refine isCorrectable_union_of_mul F.codeSpace hA hB hd fun O_A O_B => ?_
  obtain ⟨cA, hcA⟩ := (F.isDetectable_codeSpace_iff _).1 (hcorrA O_A)
  obtain ⟨cB, hcB⟩ := (F.isDetectable_codeSpace_iff _).1 (hcorrB O_B)
  have hcomm_B_PA : Commute (F.subProj sA) (inclusion hB O_B) :=
    F.commute_subProj_inclusion hB (fun a ha => (hsep a).resolve_left (hsA a ha)) O_B
  exact (F.isDetectable_codeSpace_iff _).2 ⟨cA * cB,
    separated_mul_detectable hPeq (F.commute_subProj sA sC)
      (F.globalProj_mul_subProj sA) (F.globalProj_mul_subProj sC)
      (hcomm_A_PC O_A) hcomm_B_PA hcA hcB⟩

end Global

end CommutingProjectorFamily

end TauCeti.QuantumSpin
