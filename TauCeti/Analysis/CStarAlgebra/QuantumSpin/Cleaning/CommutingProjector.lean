/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.NoncommProd
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.SiteDistance

/-!
# Commuting-projector quantum codes and the BPT union lemma

A *commuting-projector family* (`TauCeti.QuantumSpin.CommutingProjectorFamily`) on a finite set
`Λ` of qudit sites with local basis `S` consists of star projections `proj a` supported on regions
`supp a ⊆ Λ` whose embeddings `term a = inclusion (supp_subset a) (proj a)` pairwise commute.
Their product `globalProj` is the orthogonal projection onto the common `+1`-eigenspace
`codeSpace`, the code of the Hamiltonian `∑ a, (1 - term a)`.

This file defines commuting-projector families, external boundaries (`extBoundary`), partial
products (`partialProd`), and the code space, and proves the Bravyi–Poulin–Terhal (BPT) union
lemma:

* **Union lemma** (`CommutingProjectorFamily.isCorrectable_union_of_disjoint_or_disjoint`): if `A`
  and `B` are erasure-correctable regions and no projector overlaps both `A` and `B`, then `A ∪ B`
  is erasure-correctable.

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
@[simp]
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
def term (a : ι) : Matrix (Λ → S) (Λ → S) ℂ :=
  inclusion (F.supp_subset a) (F.proj a)

/-- The defining formula for `CommutingProjectorFamily.term`. -/
theorem term_def (a : ι) : F.term a = inclusion (F.supp_subset a) (F.proj a) :=
  (rfl)

/-- Each embedded term `F.term a` is a star projection. -/
theorem isStarProjection_term (a : ι) : IsStarProjection (F.term a) :=
  (F.isStarProjection_proj a).map (inclusion (F.supp_subset a))

/-- Any two embedded terms of a commuting-projector family commute. -/
theorem commute_term (a b : ι) : Commute (F.term a) (F.term b) :=
  F.commute_proj a b

/-- The partial product of the embedded projectors indexed by `s`. -/
def partialProd (s : Finset ι) : Matrix (Λ → S) (Λ → S) ℂ :=
  s.noncommProd F.term fun a _ b _ _ => F.commute_term a b

/-- The defining formula for `CommutingProjectorFamily.partialProd`. -/
theorem partialProd_def (s : Finset ι) :
    F.partialProd s = s.noncommProd F.term fun a _ b _ _ => F.commute_term a b :=
  (rfl)

/-- The empty partial product is the identity. -/
@[simp]
theorem partialProd_empty : F.partialProd ∅ = 1 :=
  Finset.noncommProd_empty F.term _

/-- A singleton partial product equals the corresponding embedded term. -/
@[simp]
theorem partialProd_singleton (a : ι) : F.partialProd {a} = F.term a :=
  Finset.noncommProd_singleton a F.term

/-- Inserting an index multiplies the partial product on the left by its term. -/
@[simp]
theorem partialProd_insert [DecidableEq ι] (a : ι) (s : Finset ι) :
    F.partialProd (insert a s) = F.term a * F.partialProd s := by
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha]
    have hsplit : F.partialProd s = F.term a * F.partialProd (s.erase a) := by
      conv_lhs => rw [← Finset.insert_erase ha]
      exact Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase a s)
    rw [hsplit, ← Matrix.mul_assoc, (F.isStarProjection_term a).isIdempotentElem.eq]
  · exact Finset.noncommProd_insert_of_notMem s a F.term _ ha

/-- Every embedded term commutes with every partial product. -/
theorem commute_term_partialProd (a : ι) (s : Finset ι) :
    Commute (F.term a) (F.partialProd s) :=
  Finset.noncommProd_commute s F.term _ (F.term a) fun b _ => F.commute_term a b

/-- Every partial product `F.partialProd s` is a star projection. -/
theorem isStarProjection_partialProd (s : Finset ι) : IsStarProjection (F.partialProd s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [F.partialProd_empty]
      exact IsStarProjection.one _
  | insert a s _ ih =>
      rw [F.partialProd_insert]
      exact (F.isStarProjection_term a).mul ih (F.commute_term_partialProd a s)

/-- Any two partial products `F.partialProd s` and `F.partialProd t` commute. -/
theorem commute_partialProd (s t : Finset ι) : Commute (F.partialProd s) (F.partialProd t) :=
  (Finset.noncommProd_commute s F.term _ (F.partialProd t) fun a _ =>
    (F.commute_term_partialProd a t).symm).symm

/-- `partialProd` converts unions into products (without a disjointness assumption). -/
theorem partialProd_union [DecidableEq ι] (s t : Finset ι) :
    F.partialProd (s ∪ t) = F.partialProd s * F.partialProd t := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
      rw [Finset.insert_union, F.partialProd_insert, ih, F.partialProd_insert, Matrix.mul_assoc]

/-- A partial product commutes with every operator whose support is disjoint from its terms. -/
theorem commute_partialProd_inclusion {s : Finset ι} {A : Finset L} (hA : A ⊆ Λ)
    (hd : ∀ a ∈ s, Disjoint (supp a) A) (O : Matrix (↥A → S) (↥A → S) ℂ) :
    Commute (F.partialProd s) (inclusion hA O) :=
  (Finset.noncommProd_commute s F.term _ (inclusion hA O) fun a ha => by
    rw [term_def]
    exact (commute_inclusion_inclusion (F.supp_subset a) hA (hd a ha) (F.proj a) O).symm).symm

/-- If every projector indexed by `s` is supported inside `B ⊆ Λ`, then `F.partialProd s` is the
inclusion of a star projection on `B`. -/
theorem exists_partialProd_eq_inclusion {s : Finset ι} {B : Finset L} (hB : B ⊆ Λ)
    (hs : ∀ a ∈ s, supp a ⊆ B) :
    ∃ p : Matrix (↥B → S) (↥B → S) ℂ, IsStarProjection p ∧ F.partialProd s = inclusion hB p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨1, IsStarProjection.one _, F.partialProd_empty.trans (map_one _).symm⟩
  | insert a s _ ih =>
    obtain ⟨p, hp, hpeq⟩ := ih fun b hb => hs b (Finset.mem_insert_of_mem hb)
    have haB : supp a ⊆ B := hs a (Finset.mem_insert_self a s)
    let pa : Matrix (↥B → S) (↥B → S) ℂ := inclusion haB (F.proj a)
    have hpa : IsStarProjection pa := (F.isStarProjection_proj a).map (inclusion haB)
    have hpa_term : inclusion hB pa = F.term a := by
      rw [term_def]
      exact inclusion_inclusion haB hB _
    have hcomm_Λ : Commute (inclusion hB pa) (inclusion hB p) := by
      rw [hpa_term, ← hpeq]
      exact F.commute_term_partialProd a s
    refine ⟨pa * p, hpa.mul hp ((commute_inclusion_iff hB).1 hcomm_Λ), ?_⟩
    rw [F.partialProd_insert, map_mul, hpa_term, ← hpeq]

section Global

variable [Fintype ι]

/-- The global ground projector `∏ a, term a`. -/
def globalProj : Matrix (Λ → S) (Λ → S) ℂ :=
  F.partialProd Finset.univ

/-- The defining formula for `CommutingProjectorFamily.globalProj`. -/
theorem globalProj_def : F.globalProj = F.partialProd Finset.univ :=
  (rfl)

/-- The global ground projector `F.globalProj` is a star projection. -/
theorem isStarProjection_globalProj : IsStarProjection F.globalProj :=
  F.isStarProjection_partialProd Finset.univ

/-- Factorization of `F.globalProj` into a partial product `F.partialProd s` and its
complement. -/
theorem globalProj_eq_partialProd_mul_sdiff [DecidableEq ι] (s : Finset ι) :
    F.globalProj = F.partialProd s * F.partialProd (Finset.univ \ s) := by
  rw [globalProj_def]
  conv_lhs => rw [← Finset.union_sdiff_of_subset (Finset.subset_univ s)]
  exact F.partialProd_union s (Finset.univ \ s)

/-- The global projector factors as `F.partialProd sA * F.partialProd sR`, where every projector
indexed by `sA` overlaps `A` and `F.partialProd sR` commutes with every observable supported on
`A`. -/
theorem exists_globalProj_eq_partialProd_mul_partialProd {A : Finset L} (hA : A ⊆ Λ) :
    ∃ sA sR : Finset ι,
      (∀ a ∈ sA, ¬ Disjoint (supp a) A) ∧
      F.globalProj = F.partialProd sA * F.partialProd sR ∧
      ∀ O_A : Matrix (↥A → S) (↥A → S) ℂ, Commute (inclusion hA O_A) (F.partialProd sR) := by
  classical
  let sA : Finset ι := Finset.univ.filter fun a => ¬ Disjoint (supp a) A
  refine ⟨sA, Finset.univ \ sA, fun a ha => (Finset.mem_filter.1 ha).2,
    F.globalProj_eq_partialProd_mul_sdiff sA, fun O_A =>
      (F.commute_partialProd_inclusion hA (fun a ha => by
        simp only [sA, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
          not_not] at ha; exact ha) O_A).symm⟩

/-- Right multiplication by any partial product leaves `F.globalProj` invariant. -/
@[simp]
theorem globalProj_mul_partialProd (s : Finset ι) :
    F.globalProj * F.partialProd s = F.globalProj := by
  classical
  rw [F.globalProj_eq_partialProd_mul_sdiff s, Matrix.mul_assoc,
    (F.commute_partialProd (Finset.univ \ s) s).eq, ← Matrix.mul_assoc,
    (F.isStarProjection_partialProd s).isIdempotentElem.eq]

/-- Left multiplication by any partial product leaves `F.globalProj` invariant. -/
@[simp]
theorem partialProd_mul_globalProj (s : Finset ι) :
    F.partialProd s * F.globalProj = F.globalProj := by
  rw [globalProj_def, ← (F.commute_partialProd Finset.univ s).eq]
  exact F.globalProj_mul_partialProd s

/-- Left multiplication by any single embedded term leaves `F.globalProj` invariant. -/
@[simp]
theorem term_mul_globalProj (a : ι) : F.term a * F.globalProj = F.globalProj := by
  rw [← F.partialProd_singleton a]
  exact F.partialProd_mul_globalProj {a}

/-- Right multiplication by any single embedded term leaves `F.globalProj` invariant. -/
@[simp]
theorem globalProj_mul_term (a : ι) : F.globalProj * F.term a = F.globalProj := by
  rw [← F.partialProd_singleton a]
  exact F.globalProj_mul_partialProd {a}

/-- The code space: the common `+1`-eigenspace (range of `globalProj`). -/
def codeSpace : Submodule ℂ ((Λ → S) → ℂ) :=
  LinearMap.range F.globalProj.mulVecLin

/-- The code space is the range of `F.globalProj.mulVecLin`. -/
theorem codeSpace_eq_range : F.codeSpace = LinearMap.range F.globalProj.mulVecLin :=
  (rfl)

/-- A vector lies in `F.codeSpace` iff it is fixed by `F.globalProj`. -/
theorem mem_codeSpace_iff_globalProj_mulVec {ψ : (Λ → S) → ℂ} :
    ψ ∈ F.codeSpace ↔ F.globalProj *ᵥ ψ = ψ := by
  constructor
  · rintro ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      F.isStarProjection_globalProj.isIdempotentElem.eq]
  · intro h
    exact ⟨ψ, by rw [Matrix.mulVecLin_apply, h]⟩

/-- An operator is detectable on `F.codeSpace` iff its compression by `F.globalProj` is scalar. -/
theorem isDetectable_codeSpace_iff (E : Matrix (Λ → S) (Λ → S) ℂ) :
    F.codeSpace.IsDetectable E ↔ ∃ c : ℂ, F.globalProj * E * F.globalProj = c • F.globalProj :=
  F.isStarProjection_globalProj.isDetectable_range_iff E

/-- Membership in `codeSpace` means being fixed by every local projector. -/
@[simp]
theorem mem_codeSpace_iff {ψ : (Λ → S) → ℂ} :
    ψ ∈ F.codeSpace ↔ ∀ a, F.term a *ᵥ ψ = ψ := by
  constructor
  · rintro ⟨v, rfl⟩ a
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, F.term_mul_globalProj a]
  · intro h
    rw [F.mem_codeSpace_iff_globalProj_mulVec, globalProj_def, partialProd_def]
    exact Finset.noncommProd_induction Finset.univ F.term _ (fun M => M *ᵥ ψ = ψ)
      (fun a b ha hb => by rw [← mulVec_mulVec, hb, ha]) (one_mulVec ψ) (fun a _ => h a)

/-! ### BPT Lemma 2: Union Lemma -/

/-- Multiplicativity of compression by a product of commuting elements: if `p = p₁ * p₂` with
`p₁` and `p₂` commuting and absorbed by `p`, `x` commutes with `p₂`, `y` commutes with `p₁`, and
`p * x * p = c₁ • p`, `p * y * p = c₂ • p`, then `p * (x * y) * p = (c₁ * c₂) • p`. -/
theorem _root_.TauCeti.QuantumSpin.mul_mul_mul_eq_mul_smul_of_commute
    {M α : Type*} [Mul M] [Semigroup α] [SMul M α]
    [IsScalarTower M M α] [IsScalarTower M α α]
    {p p₁ p₂ x y : α} {c₁ c₂ : M}
    (hp : p = p₁ * p₂) (hcomm : Commute p₁ p₂) (hp₁ : p * p₁ = p) (hp₂ : p * p₂ = p)
    (hx : Commute x p₂) (hy : Commute p₁ y)
    (hc₁ : p * x * p = c₁ • p) (hc₂ : p * y * p = c₂ • p) :
    p * (x * y) * p = (c₁ * c₂) • p := by
  have hp' : p₂ * p₁ = p := hcomm.symm.eq.trans hp.symm
  have h1 : p * x * p₁ = p * x * p := by
    calc p * x * p₁ = p * p₂ * x * p₁ := by rw [hp₂]
      _ = p * x * (p₂ * p₁) := by rw [mul_assoc p p₂ x, hx.symm.eq]; simp only [mul_assoc]
      _ = p * x * p := by rw [hp']
  have h2 : p * y * p₂ = p * y * p := by
    calc p * y * p₂ = p * p₁ * y * p₂ := by rw [hp₁]
      _ = p * y * (p₁ * p₂) := by rw [mul_assoc p p₁ y, hy.eq]; simp only [mul_assoc]
      _ = p * y * p := by rw [← hp]
  calc p * (x * y) * p
      = p * (x * y) * (p₁ * p₂) := by rw [← hp]
    _ = p * x * (y * p₁) * p₂ := by simp only [mul_assoc]
    _ = (p * x * p₁) * (y * p₂) := by rw [hy.symm.eq]; simp only [mul_assoc]
    _ = c₁ • (p * y * p₂) := by rw [h1, hc₁, smul_mul_assoc, mul_assoc]
    _ = (c₁ * c₂) • p := by rw [h2, hc₂, ← smul_assoc, smul_eq_mul]

/-- **BPT Union Lemma**: if `A` and `B` are erasure-correctable regions and no projector intersects
both `A` and `B`, then `A ∪ B` is erasure-correctable. -/
theorem isCorrectable_union_of_disjoint_or_disjoint {A B : Finset L} (hA : A ⊆ Λ) (hB : B ⊆ Λ)
    (hsep : ∀ a, Disjoint (supp a) A ∨ Disjoint (supp a) B)
    (hcorrA : F.codeSpace.IsCorrectable (inclusion (S := S) (R := ℂ) hA))
    (hcorrB : F.codeSpace.IsCorrectable (inclusion (S := S) (R := ℂ) hB)) :
    F.codeSpace.IsCorrectable (inclusion (S := S) (R := ℂ) (Finset.union_subset hA hB)) := by
  rw [Submodule.isCorrectable_inclusion_iff] at hcorrA hcorrB
  obtain ⟨sA, sC, hsA, hPeq, hcomm_A_PC⟩ := F.exists_globalProj_eq_partialProd_mul_partialProd hA
  refine Submodule.isCorrectable_union_of_mul F.codeSpace hA hB fun O_A O_B => ?_
  obtain ⟨cA, hcA⟩ := (F.isDetectable_codeSpace_iff _).1 (hcorrA O_A)
  obtain ⟨cB, hcB⟩ := (F.isDetectable_codeSpace_iff _).1 (hcorrB O_B)
  have hcomm_B_PA : Commute (F.partialProd sA) (inclusion hB O_B) :=
    F.commute_partialProd_inclusion hB (fun a ha => (hsep a).resolve_left (hsA a ha)) O_B
  exact (F.isDetectable_codeSpace_iff _).2 ⟨cA * cB,
    mul_mul_mul_eq_mul_smul_of_commute hPeq (F.commute_partialProd sA sC)
      (F.globalProj_mul_partialProd sA) (F.globalProj_mul_partialProd sC)
      (hcomm_A_PC O_A) hcomm_B_PA hcA hcB⟩

end Global

end CommutingProjectorFamily

end TauCeti.QuantumSpin
