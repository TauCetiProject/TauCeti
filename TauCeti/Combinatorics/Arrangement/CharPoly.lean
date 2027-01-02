/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Topology.Bornology.Constructions
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Hyperplane arrangements, intersection poset, and Whitney's formula

A hyperplane arrangement (`TauCeti.Arrangement`) is a family of affine hyperplanes
`{x : d → K | a i ⬝ᵥ x = c i}` with nonzero normals `a i`; repeated hyperplanes are permitted.

## Main declarations

* `TauCeti.Arrangement`, `flat`, `complement`, `IsCentral`, `rank`, `IsEssential`, `delete`,
  `map`, `traceNormal`, `traceOffset`, `restrict`, `restrictMap`, `regions`,
  `relativelyBoundedRegions`.
* `TauCeti.Arrangement.IntersectionPoset`, `IntersectionPoset.space`, `mu_space_eq_sum`.
* `TauCeti.Arrangement.charPoly`, `charPoly_eq_sum` (Whitney's formula), `restrictOrderIso`,
  `charPoly_eq_charPoly_delete_sub`, `charPoly_eq_charPoly_delete_of_exists_eq`,
  `charPoly_restrict_eq`.

## References

* R. P. Stanley, *An introduction to hyperplane arrangements*, IAS/Park City Math. Ser. 13, AMS,
  2007, Definitions 1.1 and 1.3, Lemma 2.2, and Theorem 2.4.
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., CUP, 2012, Prop. 3.11.5.
* F. Ardila, *Algebraic and geometric methods in enumerative combinatorics*, CRC Press, 2015,
  Section 6.3, Theorem 6.3.1 and Proposition 6.3.2.
-/

public section

open Finset Function
open scoped Matrix Polynomial

namespace TauCeti

/-- A hyperplane arrangement in `d → K`: affine hyperplanes `{x | normal i ⬝ᵥ x = offset i}`
with nonzero normals. Only `[Zero K]` is required so integral arrangements fit directly. -/
structure Arrangement (K ι d : Type*) [Zero K] where
  /-- The normal vector of the `i`-th hyperplane. -/
  normal : ι → d → K
  /-- The right-hand side of the equation of the `i`-th hyperplane. -/
  offset : ι → K
  /-- Every normal vector is nonzero. -/
  normal_ne_zero : ∀ i, normal i ≠ 0

namespace Arrangement

section Basic

/-- Deletion of the hyperplane indexed by `i₀`. -/
@[expose]
def delete {K ι d : Type*} [Zero K] (A : Arrangement K ι d) (i₀ : ι) :
    Arrangement K {i // i ≠ i₀} d :=
  ⟨fun i ↦ A.normal i.val, fun i ↦ A.offset i.val, fun i ↦ A.normal_ne_zero i.val⟩
/-- Base change of an arrangement along a ring homomorphism `f`, given nonzero image normals. -/
@[expose]
def map {R K ι d : Type*} [Semiring R] [Semiring K] (f : R →+* K) (A : Arrangement R ι d)
    (h : ∀ i, (fun k ↦ f (A.normal i k)) ≠ 0) : Arrangement K ι d :=
  ⟨fun i k ↦ f (A.normal i k), fun i ↦ f (A.offset i), h⟩
/-- An injective ring homomorphism preserves nonvanishing of normal vectors. -/
theorem map_normal_ne_zero_of_injective {R K ι d : Type*} [Semiring R] [Semiring K] {f : R →+* K}
    (hf : Injective f) (A : Arrangement R ι d) (i : ι) : (fun k ↦ f (A.normal i k)) ≠ 0 :=
  fun h0 ↦ A.normal_ne_zero i (funext fun k ↦ hf (by simpa using congrFun h0 k))
/-- Over a ring of characteristic zero, the normals of an integral arrangement remain nonzero. -/
theorem map_intCast_ne_zero {ι d : Type*} (K : Type*) [Ring K] [CharZero K]
    (A : Arrangement ℤ ι d) (i : ι) : (fun k ↦ Int.castRingHom K (A.normal i k)) ≠ 0 :=
  map_normal_ne_zero_of_injective Int.cast_injective A i

variable {K ι d : Type*} [Semiring K] (A : Arrangement K ι d)

/-- The rank of `A`: the dimension of the span of its normal vectors. -/
noncomputable def rank : ℕ := Module.finrank K (Submodule.span K (Set.range A.normal))
/-- An arrangement is essential when its normal vectors span `d → K`. -/
def IsEssential : Prop := Submodule.span K (Set.range A.normal) = ⊤

variable [Fintype d]

/-- The intersection of the hyperplanes indexed by `B`; the whole space when `B = ∅`. -/
def flat (B : Finset ι) : Set (d → K) := {x | ∀ i ∈ B, A.normal i ⬝ᵥ x = A.offset i}
/-- The complement of the union of the hyperplanes of `A`. -/
def complement : Set (d → K) := {x | ∀ i, A.normal i ⬝ᵥ x ≠ A.offset i}
/-- An arrangement is central when all its hyperplanes share a common point. -/
def IsCentral : Prop := ∃ x : d → K, ∀ i, A.normal i ⬝ᵥ x = A.offset i

@[simp] theorem mem_flat {B : Finset ι} {x : d → K} :
    x ∈ A.flat B ↔ ∀ i ∈ B, A.normal i ⬝ᵥ x = A.offset i := Iff.rfl
@[simp] theorem flat_empty : A.flat ∅ = Set.univ := by ext x; simp
theorem flat_anti {B₁ B₂ : Finset ι} (h : B₁ ⊆ B₂) : A.flat B₂ ⊆ A.flat B₁ :=
  fun _ hx i hi ↦ hx i (h hi)
theorem flat_delete (i₀ : ι) (B : Finset {i // i ≠ i₀}) :
    (A.delete i₀).flat B = A.flat (B.map (Embedding.subtype _)) := by ext x; simp [delete]
@[simp] theorem mem_complement {x : d → K} :
    x ∈ A.complement ↔ ∀ i, A.normal i ⬝ᵥ x ≠ A.offset i := Iff.rfl
theorem isCentral_iff_nonempty_flat_univ [Fintype ι] :
    A.IsCentral ↔ (A.flat univ).Nonempty := by simp [IsCentral, Set.Nonempty]

/-- No hyperplane of `A` equals the whole ambient space, since every normal is nonzero. -/
theorem flat_singleton_ne_univ (i : ι) : A.flat {i} ≠ Set.univ := by
  classical
  intro huniv
  have hoff : A.offset i = 0 :=
    (by simpa using (huniv.symm ▸ Set.mem_univ (0 : d → K) : (0 : d → K) ∈ A.flat {i}) :
      (0 : K) = A.offset i).symm
  obtain ⟨k, hk⟩ : ∃ k : d, A.normal i k ≠ 0 := by
    by_contra hall; push Not at hall; exact A.normal_ne_zero i (funext hall)
  have h1 : Pi.single k (1 : K) ∈ A.flat {i} := huniv.symm ▸ Set.mem_univ _
  exact hk (by simpa [dotProduct_single, hoff] using h1)

/-- Deleting a hyperplane that coincides with another leaves the complement unchanged. -/
theorem complement_delete_eq_of_exists_eq (i₀ : ι) (hrep : ∃ i ≠ i₀, A.flat {i} = A.flat {i₀}) :
    (A.delete i₀).complement = A.complement := by
  obtain ⟨i₁, hi₁, heq⟩ := hrep
  ext x; simp only [mem_complement, delete]
  refine ⟨fun h i ↦ (eq_or_ne i i₀).elim (fun hi hx ↦ h ⟨i₁, hi₁⟩ ?_) (fun hi ↦ h ⟨i, hi⟩),
    fun h i ↦ h i.val⟩
  rw [hi] at hx
  simpa using (heq.symm ▸ (by simpa using hx : x ∈ A.flat {i₀}) : x ∈ A.flat {i₁})

private theorem flat_erase_of_flat_eq [DecidableEq ι] {i₀ i₁ : ι} (hi₁ : i₁ ≠ i₀)
    (heq : A.flat {i₁} = A.flat {i₀}) {B : Finset ι} (hi₀ : i₀ ∈ B) :
    A.flat (B.erase i₁) = A.flat B := by
  ext x; simp only [mem_flat, mem_erase]
  refine ⟨fun h i hi ↦ (eq_or_ne i i₁).elim (fun hEq ↦ ?_) (fun hne ↦ h i ⟨hne, hi⟩),
    fun h i hi ↦ h i hi.right⟩
  rw [hEq]; exact by simpa using (heq.symm ▸ (by simpa using h i₀ ⟨hi₁.symm, hi₀⟩ :
    x ∈ A.flat {i₀}) : x ∈ A.flat {i₁})

end Basic

private theorem subtype_map_eq {α : Type*} {p : α → Prop} [DecidablePred p]
    {B : Finset α} (hB : ∀ i ∈ B, p i) : (B.subtype p).map (Embedding.subtype p) = B := by
  ext i; simp only [mem_map, mem_subtype, Embedding.coe_subtype, Subtype.exists, exists_and_right,
    exists_eq_right]; exact ⟨fun ⟨_, hi⟩ ↦ hi, fun hi ↦ ⟨hB i hi, hi⟩⟩

section LinearAlgebra

variable {K ι d : Type*} [Fintype d]

/-- Over a division ring, every individual hyperplane of an arrangement is nonempty. -/
theorem nonempty_flat_singleton [DivisionRing K] (A : Arrangement K ι d) (i : ι) :
    (A.flat {i}).Nonempty := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : d, A.normal i k ≠ 0 := by
    by_contra hall; push Not at hall; exact A.normal_ne_zero i (funext hall)
  exact ⟨Pi.single k ((A.normal i k)⁻¹ * A.offset i),
    by simp [dotProduct_single, mul_inv_cancel_left₀ hk]⟩

/-- The direction submodule of a nonempty flat `A.flat B`: the common kernel of its normals. -/
def flatDir [CommSemiring K] (A : Arrangement K ι d) (B : Finset ι) : Submodule K (d → K) where
  carrier := {v | ∀ i ∈ B, A.normal i ⬝ᵥ v = 0}
  zero_mem' i _ := dotProduct_zero _
  add_mem' hx hy i hi := by rw [dotProduct_add, hx i hi, hy i hi, add_zero]
  smul_mem' c x hx i hi := by rw [dotProduct_smul, smul_eq_mul, hx i hi, mul_zero]

/-- For any nonempty flat `A.flat B`, its direction `vectorSpan K (A.flat B)` is `A.flatDir B`. -/
theorem vectorSpan_flat_eq_flatDir [CommRing K] (A : Arrangement K ι d) {B : Finset ι}
    (hB : (A.flat B).Nonempty) : vectorSpan K (A.flat B) = A.flatDir B := by
  obtain ⟨x₀, hx₀⟩ := hB
  refine le_antisymm ?_ fun v hv ↦ by
    have hmem : v + x₀ ∈ A.flat B := fun i hi ↦ by rw [dotProduct_add, hv i hi, zero_add, hx₀ i hi]
    simpa using vsub_mem_vectorSpan K hmem hx₀
  rw [vectorSpan_def, Submodule.span_le]
  rintro v ⟨x, hx, y, hy, rfl⟩ i hi
  simp only [vsub_eq_sub, dotProduct_sub]; rw [hx i hi, hy i hi, sub_self]

/-- Over a field, the rank of an arrangement is at most `Fintype.card d`. -/
theorem rank_le_card [Field K] (A : Arrangement K ι d) : A.rank ≤ Fintype.card d := by
  simpa [rank, Module.finrank_pi] using Submodule.finrank_le (Submodule.span K (Set.range A.normal))

/-- Over a field, an arrangement is essential if and only if its rank equals `Fintype.card d`. -/
theorem isEssential_iff_rank_eq_card [Field K] (A : Arrangement K ι d) :
    A.IsEssential ↔ A.rank = Fintype.card d :=
  ⟨fun h ↦ by unfold rank; rw [show Submodule.span K (Set.range A.normal) = ⊤ from h,
    finrank_top, Module.finrank_pi],
   fun h ↦ Submodule.eq_top_of_finrank_eq (by simpa [rank, Module.finrank_pi] using h)⟩

/-- Dimension formula for a nonempty flat: `dim (A.flat B) + dim span(B) = card d`. -/
theorem finrank_vectorSpan_flat_add_finrank_span [Field K] (A : Arrangement K ι d) {B : Finset ι}
    (hB : (A.flat B).Nonempty) :
    Module.finrank K (vectorSpan K (A.flat B)) +
      Module.finrank K (Submodule.span K (A.normal '' (B : Set ι))) = Fintype.card d := by
  classical
  rw [A.vectorSpan_flat_eq_flatDir hB]
  let M : Matrix B d K := Matrix.of fun i k ↦ A.normal i.val k
  have hker : LinearMap.ker M.mulVecLin = A.flatDir B := by
    ext v; simp [M, LinearMap.mem_ker, Matrix.mulVec, funext_iff, flatDir]
  have hrange : LinearMap.range Mᵀ.mulVecLin = Submodule.span K (A.normal '' (B : Set ι)) := by
    rw [Matrix.range_mulVecLin, Submodule.span_eq_span]
    · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i.val, i.prop, rfl⟩
    · rintro _ ⟨i, hi, rfl⟩; exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
  have hnull := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rwa [Module.finrank_pi, hker, add_comm, Matrix.finrank_range_mulVecLin,
    ← Matrix.rank_transpose M, ← Matrix.finrank_range_mulVecLin, hrange] at hnull

/-- Every individual hyperplane of an arrangement over a field has dimension `card d - 1`. -/
theorem finrank_vectorSpan_flat_singleton [Field K] (A : Arrangement K ι d) (i : ι) :
    Module.finrank K (vectorSpan K (A.flat {i})) = Fintype.card d - 1 := by
  have hadd := A.finrank_vectorSpan_flat_add_finrank_span (A.nonempty_flat_singleton i)
  have hspan : Module.finrank K (Submodule.span K (A.normal '' ({i} : Finset ι))) = 1 := by
    rw [coe_singleton, Set.image_singleton]; exact finrank_span_singleton (A.normal_ne_zero i)
  omega

end LinearAlgebra

section IntersectionPoset

variable {K ι d : Type*} [Semiring K] [Fintype d] (A : Arrangement K ι d)

/-- The intersection poset `L(A)`: nonempty intersections of finite subfamilies of hyperplanes
of `A`, ordered by reverse inclusion so that the whole space is the least element. -/
@[expose]
def IntersectionPoset : Set (Set (d → K))ᵒᵈ :=
  Set.range fun B : {B : Finset ι // (A.flat B).Nonempty} ↦ OrderDual.toDual (A.flat B.val)

noncomputable instance [Finite ι] : Finite A.IntersectionPoset := (Set.finite_range _).to_subtype
noncomputable instance [Finite ι] : Fintype A.IntersectionPoset := Fintype.ofFinite _
open Classical in
noncomputable instance [Finite ι] : LocallyFiniteOrder A.IntersectionPoset :=
  Fintype.toLocallyFiniteOrder

namespace IntersectionPoset

/-- The whole ambient space as the least element of the intersection poset. -/
@[expose]
def space (A : Arrangement K ι d) : A.IntersectionPoset :=
  ⟨OrderDual.toDual Set.univ, ⟨∅, by simp⟩, by simp⟩

/-- Construct an element of the intersection poset from a finite subfamily with nonempty flat. -/
@[expose]
def ofFlat (A : Arrangement K ι d) (B : Finset ι) (hB : (A.flat B).Nonempty) :
    A.IntersectionPoset := ⟨OrderDual.toDual (A.flat B), ⟨B, hB⟩, rfl⟩

theorem mem_iff {S : (Set (d → K))ᵒᵈ} : S ∈ A.IntersectionPoset ↔
    ∃ B : Finset ι, (A.flat B).Nonempty ∧ OrderDual.toDual (A.flat B) = S := by
  simp [IntersectionPoset]
@[ext] theorem ext {A : Arrangement K ι d} {X Y : A.IntersectionPoset}
    (h : OrderDual.ofDual X.val = OrderDual.ofDual Y.val) : X = Y :=
  Subtype.ext (OrderDual.ofDual.injective h)
theorem le_iff {A : Arrangement K ι d} {X Y : A.IntersectionPoset} :
    X ≤ Y ↔ OrderDual.ofDual Y.val ⊆ OrderDual.ofDual X.val := Iff.rfl
theorem nonempty {A : Arrangement K ι d} (X : A.IntersectionPoset) :
    (OrderDual.ofDual X.val).Nonempty := by obtain ⟨⟨B, hB⟩, hX⟩ := X.prop; simpa [← hX] using hB
@[simp] theorem ofDual_space (A : Arrangement K ι d) :
    OrderDual.ofDual (space A).val = Set.univ := rfl
@[simp] theorem ofDual_ofFlat (A : Arrangement K ι d) (B : Finset ι) (hB : (A.flat B).Nonempty) :
    OrderDual.ofDual (ofFlat A B hB).val = A.flat B := rfl
instance instOrderBot : OrderBot A.IntersectionPoset :=
  { bot := space A, bot_le _ := Set.subset_univ _ }
theorem eq_space_iff {A : Arrangement K ι d} {X : A.IntersectionPoset} :
    X = space A ↔ OrderDual.ofDual X.val = Set.univ := ⟨fun h ↦ h ▸ rfl, fun h ↦ ext h⟩

end IntersectionPoset

/-- Deleting a hyperplane that coincides with another leaves the intersection poset unchanged. -/
theorem intersectionPoset_delete_eq_of_exists_eq (i₀ : ι)
    (hrep : ∃ i ≠ i₀, A.flat {i} = A.flat {i₀}) :
    (A.delete i₀).IntersectionPoset = A.IntersectionPoset := by
  classical
  obtain ⟨i₁, hi₁, heq⟩ := hrep
  ext S; simp only [IntersectionPoset.mem_iff, flat_delete]
  refine ⟨fun ⟨B, hB, hS⟩ ↦ ⟨B.map (Embedding.subtype _), hB, hS⟩, fun ⟨B, hB, hS⟩ ↦ ?_⟩
  let B' : Finset ι := if i₀ ∈ B then (insert i₁ B).erase i₀ else B
  have hflat : A.flat B' = A.flat B := by
    by_cases hi₀ : i₀ ∈ B
    · simp only [B', ite_eq_left hi₀]
      have h1 := A.flat_erase_of_flat_eq hi₁.symm heq.symm (mem_insert_self i₁ B)
      by_cases hi₁B : i₁ ∈ B
      · simpa [insert_eq_of_mem hi₁B] using h1
      · rw [h1, ← A.flat_erase_of_flat_eq hi₁ heq (mem_insert_of_mem hi₀), erase_insert hi₁B]
    · simp [B', ite_eq_right hi₀]
  have hnot : i₀ ∉ B' := by by_cases hi₀ : i₀ ∈ B <;> simp [B', hi₀]
  have hmap := subtype_map_eq (p := (· ≠ i₀)) (B := B') fun i hi hEq ↦ hnot (hEq ▸ hi)
  exact ⟨B'.subtype (· ≠ i₀), by simpa [hmap, hflat] using hB, by simpa [hmap, hflat] using hS⟩

open Classical in
private theorem sum_Iic_sum_flat_eq_ite [Fintype ι] {R : Type*} [Ring R]
    (X : A.IntersectionPoset) :
    (∑ Y ∈ Iic X,
      ∑ B ∈ (univ : Finset (Finset ι)) with A.flat B = OrderDual.ofDual Y.val, (-1 : R) ^ #B) =
      if X = IntersectionPoset.space A then 1 else 0 := by
  let sX : Finset ι := univ.filter fun i ↦ OrderDual.ofDual X.val ⊆ A.flat {i}
  have hmem (B : Finset ι) : B ∈ sX.powerset ↔ OrderDual.ofDual X.val ⊆ A.flat B := by
    simp only [mem_powerset, subset_iff, sX, mem_filter, mem_univ, true_and, Set.subset_def,
      mem_flat, mem_singleton, forall_eq]
    exact ⟨fun h x hx i hi ↦ h hi x hx, fun h i hi x hx ↦ h x hx i hi⟩
  have hfib : (∑ Y ∈ Iic X, ∑ B ∈ (univ : Finset (Finset ι)) with
      A.flat B = OrderDual.ofDual Y.val, (-1 : R) ^ #B) = ∑ B ∈ sX.powerset, (-1 : R) ^ #B := by
    let g (B : Finset ι) : A.IntersectionPoset :=
      if hB : (A.flat B).Nonempty then IntersectionPoset.ofFlat A B hB else ⊥
    rw [← Finset.sum_fiberwise_of_maps_to (t := Iic X) (g := g) (fun B hB ↦ by
      have hsub := (hmem B).mp hB
      simp [g, dite_eq_left ((IntersectionPoset.nonempty X).mono hsub),
        IntersectionPoset.le_iff, hsub])]
    refine sum_congr rfl fun Y hY ↦ sum_congr ?_ fun _ _ ↦ rfl
    ext B; simp only [mem_filter, mem_univ, true_and, hmem]
    refine ⟨fun hEq ↦ ?_, fun ⟨hsub, hYeq⟩ ↦ ?_⟩
    · have hsub := hEq.symm ▸ IntersectionPoset.le_iff.mp (mem_Iic.mp hY)
      exact ⟨hsub, by
        simp only [g, dite_eq_left ((IntersectionPoset.nonempty X).mono hsub)]
        exact IntersectionPoset.ext hEq⟩
    · simp only [g, dite_eq_left ((IntersectionPoset.nonempty X).mono hsub)] at hYeq
      exact congrArg (fun Z : A.IntersectionPoset ↦ OrderDual.ofDual Z.val) hYeq
  have hsX : sX = ∅ ↔ X = IntersectionPoset.space A := by
    rw [IntersectionPoset.eq_space_iff]
    refine ⟨fun hempty ↦ ?_, fun huniv ↦ ext fun i ↦ ?_⟩
    · obtain ⟨⟨B, _⟩, hX⟩ := X.prop
      have hB : B = ∅ := by
        by_contra hne; obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.mp hne
        exact notMem_empty i <| hempty ▸ mem_filter.mpr
          ⟨mem_univ _, by simpa [← hX] using A.flat_anti (singleton_subset_iff.mpr hi)⟩
      simp [← hX, hB]
    · simp only [sX, mem_filter, mem_univ, true_and, huniv, notMem_empty, iff_false]
      exact fun hsub ↦ A.flat_singleton_ne_univ i (Set.eq_univ_of_subset hsub rfl)
  rw [hfib, show (∑ B ∈ sX.powerset, (-1 : R) ^ #B) = if sX = ∅ then 1 else 0 by
    simpa using congrArg (Int.cast (R := R)) (Finset.sum_powerset_neg_one_pow_card (x := sX))]
  simp [hsX]

open Classical in
/-- In `L(A)`, `μ(V, X)` over any ring `R` equals `∑_{flat B = X} (-1)^|B|`. -/
theorem mu_space_eq_sum [Fintype ι] {R : Type*} [Ring R] (X : A.IntersectionPoset) :
    IncidenceAlgebra.mu R (IntersectionPoset.space A) X =
      ∑ B ∈ (univ : Finset (Finset ι)) with A.flat B = OrderDual.ofDual X.val, (-1 : R) ^ #B := by
  let f : A.IntersectionPoset → R := fun Y ↦
    ∑ B ∈ (univ : Finset (Finset ι)) with A.flat B = OrderDual.ofDual Y.val, (-1 : R) ^ #B
  let g : A.IntersectionPoset → R := fun Y ↦ if Y = IntersectionPoset.space A then 1 else 0
  have hinv := IncidenceAlgebra.moebius_inversion_bot f g
    (fun Y ↦ (A.sum_Iic_sum_flat_eq_ite (R := R) Y).symm) X
  have hsum : ∑ Y ∈ Iic X, IncidenceAlgebra.mu R Y X * g Y =
      IncidenceAlgebra.mu R (IntersectionPoset.space A) X := by
    rw [Finset.sum_eq_single (IntersectionPoset.space A) (fun _ _ hY ↦ by simp [g, hY])
      (fun hbot ↦ absurd (mem_Iic.mpr bot_le) hbot)]
    simp [g]
  exact hsum.symm.trans hinv.symm

end IntersectionPoset

section CharPoly

open Classical in
private noncomputable def setCharPoly {K d : Type*} [Ring K] (S : Set (Set (d → K))ᵒᵈ) [Finite S]
    (h0 : OrderDual.toDual (Set.univ : Set (d → K)) ∈ S) : ℤ[X] :=
  letI : Fintype S := Fintype.ofFinite S
  letI : LocallyFiniteOrder S := Fintype.toLocallyFiniteOrder
  ∑ X : S, Polynomial.C (IncidenceAlgebra.mu ℤ ⟨OrderDual.toDual Set.univ, h0⟩ X) *
    Polynomial.X ^ Module.finrank K (vectorSpan K (OrderDual.ofDual X.val))

private theorem setCharPoly_congr {K d : Type*} [Ring K] {S₁ S₂ : Set (Set (d → K))ᵒᵈ}
    [Finite S₁] [Finite S₂] {h₁ : OrderDual.toDual (Set.univ : Set (d → K)) ∈ S₁}
    {h₂ : OrderDual.toDual (Set.univ : Set (d → K)) ∈ S₂} (h : S₁ = S₂) :
    setCharPoly S₁ h₁ = setCharPoly S₂ h₂ := by subst h; rfl

variable {K ι d : Type*} [Ring K] [Fintype d] (A : Arrangement K ι d)

open Classical in
/-- The characteristic polynomial `χ_A(q) = ∑_{X ∈ L(A)} μ(V, X) q^(dim X)` in `ℤ[X]`. -/
noncomputable def charPoly [Finite ι] : ℤ[X] :=
  ∑ X : A.IntersectionPoset,
    Polynomial.C (IncidenceAlgebra.mu ℤ (IntersectionPoset.space A) X) *
      Polynomial.X ^ Module.finrank K (vectorSpan K (OrderDual.ofDual X.val))
/-- Two arrangements in `d → K` with the same intersection poset have the same `charPoly`. -/
theorem charPoly_eq_of_intersectionPoset_eq {ι' : Type*} [Finite ι] [Finite ι']
    (A' : Arrangement K ι' d) (h : A.IntersectionPoset = A'.IntersectionPoset) :
    A.charPoly = A'.charPoly := setCharPoly_congr h
/-- Deleting a hyperplane that coincides with another leaves `charPoly` unchanged. -/
theorem charPoly_eq_charPoly_delete_of_exists_eq [Finite ι] (i₀ : ι)
    (hrep : ∃ i ≠ i₀, A.flat {i} = A.flat {i₀}) : A.charPoly = (A.delete i₀).charPoly :=
  A.charPoly_eq_of_intersectionPoset_eq (A.delete i₀)
    (A.intersectionPoset_delete_eq_of_exists_eq i₀ hrep).symm

open Classical in
/-- Whitney's formula: `χ_A(q) = ∑_{B : (flat B).Nonempty} (-1)^|B| q^(dim (flat B))`. -/
theorem charPoly_eq_sum [Fintype ι] :
    A.charPoly = ∑ B ∈ (univ : Finset (Finset ι)) with (A.flat B).Nonempty,
      (-1) ^ #B * Polynomial.X ^ Module.finrank K (vectorSpan K (A.flat B)) := by
  unfold charPoly
  let g (B : Finset ι) : A.IntersectionPoset :=
    if hB : (A.flat B).Nonempty then IntersectionPoset.ofFlat A B hB else ⊥
  trans ∑ X : A.IntersectionPoset,
      ∑ B ∈ (univ : Finset (Finset ι)) with A.flat B = OrderDual.ofDual X.val,
        (-1 : ℤ[X]) ^ #B * Polynomial.X ^ Module.finrank K (vectorSpan K (A.flat B))
  · refine sum_congr rfl fun X _ ↦ ?_
    rw [A.mu_space_eq_sum X, map_sum, sum_mul]
    exact sum_congr rfl fun B hB ↦ by rw [← (mem_filter.mp hB).right]; simp
  · rw [← Finset.sum_fiberwise_of_maps_to
      (s := (univ : Finset (Finset ι)).filter fun B ↦ (A.flat B).Nonempty)
      (t := (univ : Finset A.IntersectionPoset)) (g := g) (fun _ _ ↦ mem_univ _)]
    refine sum_congr rfl fun X _ ↦ sum_congr ?_ fun _ _ ↦ rfl
    ext B; simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun hEq ↦ ?_, fun ⟨hne, hX⟩ ↦ ?_⟩
    · have hne : (A.flat B).Nonempty := hEq.symm ▸ IntersectionPoset.nonempty X
      exact ⟨hne, by simp only [g, dite_eq_left hne]; exact IntersectionPoset.ext hEq⟩
    · simp only [g, dite_eq_left hne] at hX
      exact congrArg (fun Z : A.IntersectionPoset ↦ OrderDual.ofDual Z.val) hX

private theorem finrank_vectorSpan_flat_empty [StrongRankCondition K] :
    Module.finrank K (vectorSpan K (A.flat ∅)) = Fintype.card d := by
  have hvs : vectorSpan K (Set.univ : Set (d → K)) = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    simpa using vsub_mem_vectorSpan K (Set.mem_univ v) (Set.mem_univ (0 : d → K))
  rw [flat_empty, hvs, finrank_top, Module.finrank_pi]

/-- The empty arrangement in `d → K` has characteristic polynomial `X ^ (Fintype.card d)`. -/
theorem charPoly_of_isEmpty [StrongRankCondition K] [Finite ι] [IsEmpty ι] :
    A.charPoly = Polynomial.X ^ Fintype.card d := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [A.charPoly_eq_sum, show ((univ : Finset (Finset ι)).filter fun B ↦ (A.flat B).Nonempty) = {∅}
    by ext B; rw [mem_filter, mem_singleton]
       exact ⟨fun _ ↦ Finset.eq_empty_of_isEmpty B, fun h ↦ ⟨mem_univ _, by simp [h]⟩⟩]
  simp [A.finrank_vectorSpan_flat_empty]

/-- A single-hyperplane arrangement over a field has `χ_A = X ^ n - X ^ (n - 1)`. -/
theorem charPoly_of_subsingleton {K : Type*} [Field K] [Subsingleton ι] [Nonempty ι]
    (A : Arrangement K ι d) :
    A.charPoly = Polynomial.X ^ Fintype.card d - Polynomial.X ^ (Fintype.card d - 1) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have : Fintype ι := Fintype.ofFinite ι
  rw [A.charPoly_eq_sum,
    show ((univ : Finset (Finset ι)).filter fun B ↦ (A.flat B).Nonempty) = {∅, {i₀}} by
      ext B; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      rcases subset_singleton_iff.mp (fun i _ ↦ mem_singleton.mpr (Subsingleton.elim i i₀) :
        B ⊆ {i₀}) with rfl | rfl <;> simp [A.nonempty_flat_singleton i₀]]
  rw [sum_insert (by simp), sum_singleton, A.finrank_vectorSpan_flat_empty,
    A.finrank_vectorSpan_flat_singleton i₀]
  simp [sub_eq_add_neg]

open Classical in
/-- Splitting Whitney's formula at `i₀`: subsets omitting `i₀` yield `(A.delete i₀).charPoly`. -/
theorem charPoly_eq_charPoly_delete_add [Fintype ι] (i₀ : ι) :
    A.charPoly = (A.delete i₀).charPoly +
      ∑ B ∈ (univ : Finset (Finset ι)) with i₀ ∈ B ∧ (A.flat B).Nonempty,
        (-1) ^ #B * Polynomial.X ^ Module.finrank K (vectorSpan K (A.flat B)) := by
  rw [A.charPoly_eq_sum, (A.delete i₀).charPoly_eq_sum, ← Finset.sum_filter_add_sum_filter_not
    ((univ : Finset (Finset ι)).filter fun B ↦ (A.flat B).Nonempty) (fun B ↦ i₀ ∈ B), add_comm]
  congr 1
  · refine Finset.sum_nbij' (fun B ↦ B.subtype (· ≠ i₀)) (fun C ↦ C.map (Embedding.subtype _))
      (fun B hB ↦ by
        simp only [mem_filter, mem_univ, true_and] at hB ⊢
        simpa [flat_delete, subtype_map_eq (p := (· ≠ i₀)) (B := B)
          fun _ hi hEq ↦ hB.right (hEq ▸ hi)] using hB.left)
      (fun C hC ↦ by
        simp only [mem_filter, mem_univ, true_and, flat_delete] at hC ⊢; exact ⟨hC, by simp⟩)
      (fun B hB ↦ subtype_map_eq fun i hi hEq ↦ (mem_filter.mp hB).right (hEq ▸ hi))
      (fun _ _ ↦ by ext i; simp [i.prop]) (fun B hB ↦ ?_)
    have hmap := subtype_map_eq (p := (· ≠ i₀)) (B := B)
      fun i hi hEq ↦ (mem_filter.mp hB).right (hEq ▸ hi)
    rw [flat_delete, hmap, show #(B.subtype (· ≠ i₀)) = #B by
      simpa [card_map] using congrArg Finset.card hmap]
  · refine sum_congr ?_ fun _ _ ↦ rfl; ext B; simp [and_comm]

end CharPoly

section Restrict

variable {K ι d : Type*} [Field K] (A : Arrangement K ι d)

/-- The normal of the trace of `H_i` on `H_{i₀}` in the coordinates other than `j`. -/
@[expose]
def traceNormal (i₀ : ι) (j : d) (i : ι) : {k // k ≠ j} → K :=
  fun k ↦ A.normal i k.val - A.normal i j * A.normal i₀ k.val / A.normal i₀ j
/-- The offset of the trace of `H_i` on `H_{i₀}` after eliminating coordinate `j`. -/
@[expose]
def traceOffset (i₀ : ι) (j : d) (i : ι) : K :=
  A.offset i - A.normal i j * A.offset i₀ / A.normal i₀ j
/-- The restriction of `A` to `H_{i₀}`, in coordinates `{k // k ≠ j}` obtained by solving the
equation of `H_{i₀}` for `x_j`: traces of hyperplanes meeting `H_{i₀}` without containing it. -/
@[expose]
def restrict (i₀ : ι) (j : d) (_h : A.normal i₀ j ≠ 0) :
    Arrangement K {i // i ≠ i₀ ∧ A.traceNormal i₀ j i ≠ 0} {k // k ≠ j} :=
  ⟨fun i ↦ A.traceNormal i₀ j i.val, fun i ↦ A.traceOffset i₀ j i.val, fun i ↦ i.prop.right⟩

variable [Fintype d]

/-- The linear part of the coordinate parametrization of `H_{i₀}` obtained by solving for `x_j`. -/
noncomputable def restrictLinear [DecidableEq d] (i₀ : ι) (j : d) :
    ({k // k ≠ j} → K) →ₗ[K] (d → K) where
  toFun y k :=
    if hk : k = j then -(∑ m : {m // m ≠ j}, A.normal i₀ m.val * y m) / A.normal i₀ j else y ⟨k, hk⟩
  map_add' y₁ y₂ := by
    ext k; by_cases hk : k = j
    · simp only [dite_eq_left hk, Pi.add_apply, mul_add, sum_add_distrib, neg_add, add_div]
    · simp [dite_eq_right hk]
  map_smul' c y := by
    ext k; by_cases hk : k = j
    · simp only [dite_eq_left hk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [show ∑ m : {m // m ≠ j}, A.normal i₀ m.val * (c * y m) =
        c * ∑ m : {m // m ≠ j}, A.normal i₀ m.val * y m by
        rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring]
      ring
    · simp [dite_eq_right hk]

/-- The affine parametrization of `H_{i₀}` obtained by solving for coordinate `j`. -/
noncomputable def restrictMap [DecidableEq d] (i₀ : ι) (j : d) :
    ({k // k ≠ j} → K) →ᵃ[K] (d → K) :=
  ⟨fun y ↦ A.restrictLinear i₀ j y + Pi.single j (A.offset i₀ / A.normal i₀ j),
    A.restrictLinear i₀ j, fun _ _ ↦ by simp only [vadd_eq_add, map_add]; abel⟩
theorem restrictMap_apply_eq [DecidableEq d] (i₀ : ι) (j : d) (y : {k // k ≠ j} → K) :
    A.restrictMap i₀ j y j =
      (A.offset i₀ - ∑ m : {m // m ≠ j}, A.normal i₀ m.val * y m) / A.normal i₀ j := by
  simp only [restrictMap, restrictLinear, AffineMap.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.add_apply, ↓reduceDIte, Pi.single_eq_same]; ring
@[simp] theorem proj_restrictMap [DecidableEq d] (i₀ : ι) (j : d) (y : {k // k ≠ j} → K)
    (k : {k // k ≠ j}) : A.restrictMap i₀ j y k.val = y k := by
  simp [restrictMap, restrictLinear, dite_eq_right k.prop, Pi.single_eq_of_ne k.prop]
theorem restrictMap_injective [DecidableEq d] (i₀ : ι) (j : d) :
    Injective (A.restrictMap i₀ j) := fun _ _ h ↦
  funext fun k ↦ by simpa [proj_restrictMap] using congrFun h k.val
private theorem dotProduct_split [DecidableEq d] (j : d) (u v : d → K) :
    u ⬝ᵥ v = u j * v j + ∑ k : {k // k ≠ j}, u k.val * v k.val := by
  rw [dotProduct, ← Finset.add_sum_erase univ (fun k ↦ u k * v k) (mem_univ j)]; congr 1
  exact Finset.sum_bij (fun k hk ↦ ⟨k, (mem_erase.mp hk).left⟩) (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun k _ ↦ ⟨k.val, mem_erase.mpr ⟨k.prop, mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl)
/-- Solving for coordinate `j` lands in the hyperplane `H_{i₀}`. -/
theorem restrictMap_mem_flat_singleton [DecidableEq d] (i₀ : ι) (j : d) (h : A.normal i₀ j ≠ 0)
    (y : {k // k ≠ j} → K) : A.restrictMap i₀ j y ∈ A.flat {i₀} := by
  simp only [mem_flat, mem_singleton, forall_eq]
  rw [dotProduct_split j, A.restrictMap_apply_eq]; simp_rw [A.proj_restrictMap]
  field_simp [h]; ring
/-- On `H_{i₀}`, projecting away coordinate `j` inverts `restrictMap`. -/
theorem restrictMap_comp_proj [DecidableEq d] (i₀ : ι) (j : d) (h : A.normal i₀ j ≠ 0) {x : d → K}
    (hx : x ∈ A.flat {i₀}) : A.restrictMap i₀ j (fun k ↦ x k.val) = x := by
  ext k; rcases eq_or_ne k j with hk | hk
  · rw [hk, A.restrictMap_apply_eq]
    have hdot : A.normal i₀ ⬝ᵥ x = A.offset i₀ := by simpa using hx
    rw [dotProduct_split j] at hdot; field_simp [h]; linear_combination -hdot
  · exact A.proj_restrictMap i₀ j (fun m ↦ x m.val) ⟨k, hk⟩
/-- The image of `restrictMap i₀ j` is precisely the hyperplane `H_{i₀}`. -/
theorem range_restrictMap [DecidableEq d] (i₀ : ι) (j : d) (h : A.normal i₀ j ≠ 0) :
    Set.range (A.restrictMap i₀ j) = A.flat {i₀} := by
  ext x; exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ A.restrictMap_mem_flat_singleton i₀ j h y,
    fun hx ↦ ⟨fun k ↦ x k.val, A.restrictMap_comp_proj i₀ j h hx⟩⟩

/-- `restrictMap i₀ j y` lies on `H_i` if and only if `y` satisfies the trace equation. -/
theorem restrictMap_mem_flat_singleton_iff [DecidableEq d] (i₀ : ι) (j : d)
    (h : A.normal i₀ j ≠ 0) (i : ι) (y : {k // k ≠ j} → K) :
    A.restrictMap i₀ j y ∈ A.flat {i} ↔ A.traceNormal i₀ j i ⬝ᵥ y = A.traceOffset i₀ j i := by
  have hdot : A.normal i ⬝ᵥ A.restrictMap i₀ j y =
      A.traceNormal i₀ j i ⬝ᵥ y + A.normal i j * A.offset i₀ / A.normal i₀ j := by
    rw [dotProduct_split j, A.restrictMap_apply_eq]
    simp_rw [A.proj_restrictMap, dotProduct, traceNormal, sub_mul, sum_sub_distrib]
    rw [show ∑ k : {k // k ≠ j}, A.normal i j * A.normal i₀ k.val / A.normal i₀ j * y k =
      A.normal i j * (∑ k : {k // k ≠ j}, A.normal i₀ k.val * y k) / A.normal i₀ j by
      rw [div_eq_mul_inv, mul_sum, sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring]
    field_simp [h]; ring
  simp only [mem_flat, mem_singleton, forall_eq, hdot, traceOffset]; exact eq_sub_iff_add_eq.symm

private theorem trace_zero_of_subset (i₀ : ι) (j : d) (h : A.normal i₀ j ≠ 0) {i : ι}
    (hsub : A.flat {i₀} ⊆ A.flat {i}) : A.traceNormal i₀ j i = 0 ∧ A.traceOffset i₀ j i = 0 := by
  classical
  have hall (y : {k // k ≠ j} → K) : A.traceNormal i₀ j i ⬝ᵥ y = A.traceOffset i₀ j i :=
    (A.restrictMap_mem_flat_singleton_iff i₀ j h i y).mp
      (hsub (A.restrictMap_mem_flat_singleton i₀ j h y))
  have hoff : A.traceOffset i₀ j i = 0 := by simpa using (hall 0).symm
  exact ⟨funext fun k ↦ by simpa [dotProduct_single, hoff] using hall (Pi.single k 1), hoff⟩

/-- `traceNormal` and `traceOffset` both vanish precisely when `H_i = H_{i₀}`. -/
theorem traceNormal_eq_zero_and_traceOffset_eq_zero_iff (i₀ : ι) (j : d) (h : A.normal i₀ j ≠ 0)
    (i : ι) : A.traceNormal i₀ j i = 0 ∧ A.traceOffset i₀ j i = 0 ↔ A.flat {i} = A.flat {i₀} := by
  refine ⟨fun ⟨hnorm, hoff⟩ ↦ ?_, fun heq ↦ A.trace_zero_of_subset i₀ j h (heq ▸ Set.Subset.rfl)⟩
  set lam : K := A.normal i j / A.normal i₀ j
  have hvec : A.normal i = lam • A.normal i₀ := funext fun k ↦ (eq_or_ne k j).elim
    (fun hk ↦ by rw [hk]; simp only [Pi.smul_apply, smul_eq_mul, lam]; field_simp [h])
    (fun hk ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, lam]
      rw [sub_eq_zero.mp (congrFun hnorm ⟨k, hk⟩)]; ring)
  have hc : A.offset i = lam * A.offset i₀ := by
    rw [sub_eq_zero.mp hoff]; simp [lam, div_mul_eq_mul_div]
  ext x; simp only [mem_flat, mem_singleton, forall_eq, hvec, smul_dotProduct, smul_eq_mul, hc]
  exact mul_right_inj' fun hl ↦ A.normal_ne_zero i (by simp [hvec, hl])

/-- `traceNormal i₀ j i = 0` iff `H_i = H_{i₀}` or `H_i` is parallel to (disjoint from) `H_{i₀}`. -/
theorem traceNormal_eq_zero_iff (i₀ : ι) (j : d) (h : A.normal i₀ j ≠ 0) (i : ι) :
    A.traceNormal i₀ j i = 0 ↔ A.flat {i} = A.flat {i₀} ∨ Disjoint (A.flat {i₀}) (A.flat {i}) := by
  classical
  refine ⟨fun hnorm ↦ ?_, fun hcase ↦ hcase.elim
    (fun heq ↦ ((A.traceNormal_eq_zero_and_traceOffset_eq_zero_iff i₀ j h i).mpr heq).left)
    (fun hdisj ↦ funext fun k ↦ by
      by_contra hk
      exact Set.disjoint_left.mp hdisj (A.restrictMap_mem_flat_singleton i₀ j h _)
        ((A.restrictMap_mem_flat_singleton_iff i₀ j h i
          (Pi.single k (A.traceOffset i₀ j i / A.traceNormal i₀ j i k))).mpr
          (by simp [dotProduct_single, mul_div_cancel₀ _ hk])))⟩
  by_cases hoff : A.traceOffset i₀ j i = 0
  · exact Or.inl ((A.traceNormal_eq_zero_and_traceOffset_eq_zero_iff i₀ j h i).mp ⟨hnorm, hoff⟩)
  · refine Or.inr (Set.disjoint_left.mpr fun x hx₀ hxi ↦ hoff ?_)
    rw [← A.restrictMap_comp_proj i₀ j h hx₀, A.restrictMap_mem_flat_singleton_iff i₀ j h,
      hnorm, zero_dotProduct] at hxi; exact hxi.symm

/-- `traceNormal i₀ j i ≠ 0` iff `H_i` meets `H_{i₀}` without containing it. -/
theorem traceNormal_ne_zero_iff (i₀ : ι) (j : d) (h : A.normal i₀ j ≠ 0) (i : ι) :
    A.traceNormal i₀ j i ≠ 0 ↔
      (A.flat {i₀} ∩ A.flat {i}).Nonempty ∧ ¬ A.flat {i₀} ⊆ A.flat {i} := by
  rw [ne_eq, A.traceNormal_eq_zero_iff i₀ j h, not_or, Set.not_disjoint_iff_nonempty_inter]
  exact ⟨fun ⟨hne, hne'⟩ ↦ ⟨hne', fun hsub ↦ hne
      ((A.traceNormal_eq_zero_and_traceOffset_eq_zero_iff i₀ j h i).mp
        (A.trace_zero_of_subset i₀ j h hsub))⟩,
    fun ⟨hne', hnsub⟩ ↦ ⟨fun heq ↦ hnsub (heq ▸ Set.Subset.rfl), hne'⟩⟩

/-- Each hyperplane of the restriction is the preimage under `restrictMap` of its parent. -/
theorem preimage_flat_restrict [DecidableEq d] (i₀ : ι) (j : d) (h : A.normal i₀ j ≠ 0)
    (i : {i // i ≠ i₀ ∧ A.traceNormal i₀ j i ≠ 0}) :
    A.restrictMap i₀ j ⁻¹' A.flat {i.val} = (A.restrict i₀ j h).flat {i} := by
  ext y; simp [Arrangement.restrict, A.restrictMap_mem_flat_singleton_iff i₀ j h]

/-- `restrictMap` carries flats of `A.restrict i₀ j h` onto flats of `A` containing `i₀`. -/
theorem image_flat_restrict [DecidableEq d] [DecidableEq ι] (i₀ : ι) (j : d)
    (h : A.normal i₀ j ≠ 0) (B : Finset {i // i ≠ i₀ ∧ A.traceNormal i₀ j i ≠ 0}) :
    A.restrictMap i₀ j '' (A.restrict i₀ j h).flat B =
      A.flat (insert i₀ (B.map (Embedding.subtype _))) := by
  ext x; refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rw [← hyx]; simp only [mem_flat, mem_insert, mem_map, Embedding.coe_subtype, Subtype.exists]
    rintro i (hi | ⟨i', hi', hiB, rfl⟩)
    · rw [hi]; simpa using A.restrictMap_mem_flat_singleton i₀ j h y
    · simpa using (A.restrictMap_mem_flat_singleton_iff i₀ j h i' y).mpr (hy ⟨i', hi'⟩ hiB)
  · have hx₀ : x ∈ A.flat {i₀} := A.flat_anti (singleton_subset_iff.mpr (mem_insert_self _ _)) hx
    refine ⟨fun k ↦ x k.val, fun i hi ↦ ?_, A.restrictMap_comp_proj i₀ j h hx₀⟩
    exact (A.restrictMap_mem_flat_singleton_iff i₀ j h i.val _).mp (by
      rw [A.restrictMap_comp_proj i₀ j h hx₀]
      simpa using hx i.val (mem_insert_of_mem (mem_map.mpr ⟨i, hi, rfl⟩)))

/-- `restrictMap` preserves the dimension of `vectorSpan K` of every set. -/
theorem finrank_vectorSpan_image_restrictMap [DecidableEq d] (i₀ : ι) (j : d)
    (s : Set ({k // k ≠ j} → K)) :
    Module.finrank K (vectorSpan K (A.restrictMap i₀ j '' s)) =
      Module.finrank K (vectorSpan K s) := by
  rw [← AffineMap.map_vectorSpan]
  have hinj : Injective (A.restrictLinear i₀ j) := fun _ _ h ↦
    funext fun k ↦ by simpa [restrictLinear, dite_eq_right k.prop] using congrFun h k.val
  exact (Submodule.equivMapOfInjective (A.restrictLinear i₀ j) hinj
    (vectorSpan K s)).finrank_eq.symm

private theorem preimage_mem_intersectionPoset_restrict [DecidableEq d] (i₀ : ι) (j : d)
    (h : A.normal i₀ j ≠ 0)
    (X : Set.Ici (IntersectionPoset.ofFlat A {i₀} (A.nonempty_flat_singleton i₀))) :
    OrderDual.toDual (A.restrictMap i₀ j ⁻¹' OrderDual.ofDual X.val.val) ∈
      (A.restrict i₀ j h).IntersectionPoset := by
  classical
  obtain ⟨⟨C, ⟨x₀, hx₀⟩⟩, hX⟩ := X.val.prop
  have hsub : A.flat C ⊆ A.flat {i₀} := by
    simpa [← hX] using IntersectionPoset.le_iff.mp (Set.mem_Ici.mp X.prop)
  let B := C.subtype fun i ↦ i ≠ i₀ ∧ A.traceNormal i₀ j i ≠ 0
  have hpre : A.restrictMap i₀ j ⁻¹' A.flat C = (A.restrict i₀ j h).flat B := by
    ext y; simp only [Set.mem_preimage, mem_flat, B, mem_subtype, Arrangement.restrict]
    refine ⟨fun hy i hi ↦ (A.restrictMap_mem_flat_singleton_iff i₀ j h i.val y).mp
      (by simpa using hy i.val hi), fun hy i hi ↦ ?_⟩
    by_cases hcond : i ≠ i₀ ∧ A.traceNormal i₀ j i ≠ 0
    · simpa using (A.restrictMap_mem_flat_singleton_iff i₀ j h i y).mpr (hy ⟨i, hcond⟩ hi)
    · rcases not_and_or.mp hcond with hiEq | htn
      · rw [not_not.mp hiEq]; simpa using A.restrictMap_mem_flat_singleton i₀ j h y
      · exact ((A.traceNormal_eq_zero_iff i₀ j h i).mp (not_not.mp htn)).elim
          (fun heq ↦ by simpa using (heq.symm ▸ A.restrictMap_mem_flat_singleton i₀ j h y :
            _ ∈ A.flat {i}))
          (fun hdisj ↦ absurd (hx₀ i hi) (by simpa using Set.disjoint_left.mp hdisj (hsub hx₀)))
  rw [IntersectionPoset.mem_iff]
  exact ⟨B, ⟨fun k ↦ x₀ k.val, by
    rw [← hpre, Set.mem_preimage, A.restrictMap_comp_proj i₀ j h (hsub hx₀)]; exact hx₀⟩,
    by simp [← hX, hpre]⟩

/-- Solving for coordinate `j` induces an order isomorphism from `L(A^(i₀))` onto `Set.Ici H_{i₀}`,
the flats of `A` contained in `H_{i₀}`. -/
noncomputable def restrictOrderIso [DecidableEq d] (i₀ : ι) (j : d) (h : A.normal i₀ j ≠ 0) :
    (A.restrict i₀ j h).IntersectionPoset ≃o
      Set.Ici (IntersectionPoset.ofFlat A {i₀} (A.nonempty_flat_singleton i₀)) where
  toFun Y :=
    ⟨⟨OrderDual.toDual (A.restrictMap i₀ j '' OrderDual.ofDual Y.val), by
      classical
      obtain ⟨⟨B, hB⟩, hY⟩ := Y.prop; rw [IntersectionPoset.mem_iff]
      refine ⟨insert i₀ (B.map (Embedding.subtype _)), ?_, by simp [← hY, A.image_flat_restrict]⟩
      rw [← A.image_flat_restrict i₀ j h B]; exact hB.image _⟩, by
      rw [Set.mem_Ici, IntersectionPoset.le_iff, IntersectionPoset.ofDual_ofFlat]
      rintro _ ⟨y, _, rfl⟩; exact A.restrictMap_mem_flat_singleton i₀ j h y⟩
  invFun X :=
    ⟨OrderDual.toDual (A.restrictMap i₀ j ⁻¹' OrderDual.ofDual X.val.val),
      A.preimage_mem_intersectionPoset_restrict i₀ j h X⟩
  left_inv Y := IntersectionPoset.ext (Set.preimage_image_eq _ (A.restrictMap_injective i₀ j))
  right_inv X := Subtype.ext <| IntersectionPoset.ext <| Set.image_preimage_eq_iff.mpr <| by
    rw [A.range_restrictMap i₀ j h]; exact IntersectionPoset.le_iff.mp (Set.mem_Ici.mp X.prop)
  map_rel_iff' := Set.image_subset_image_iff (A.restrictMap_injective i₀ j)

/-- The order isomorphism `restrictOrderIso` preserves the dimension of every flat. -/
theorem finrank_restrictOrderIso [DecidableEq d] (i₀ : ι) (j : d) (h : A.normal i₀ j ≠ 0)
    (Y : (A.restrict i₀ j h).IntersectionPoset) :
    Module.finrank K (vectorSpan K (OrderDual.ofDual (A.restrictOrderIso i₀ j h Y).val.val)) =
      Module.finrank K (vectorSpan K (OrderDual.ofDual Y.val)) :=
  A.finrank_vectorSpan_image_restrictMap i₀ j _

private theorem insert_subtype_eq_of_hrep [DecidableEq ι] (i₀ : ι) (j : d) (h : A.normal i₀ j ≠ 0)
    [DecidablePred fun i ↦ i ≠ i₀ ∧ A.traceNormal i₀ j i ≠ 0]
    (hrep : ∀ i ≠ i₀, A.flat {i} ≠ A.flat {i₀}) {B : Finset ι}
    (hi₀ : i₀ ∈ B) (hne : (A.flat B).Nonempty) :
    insert i₀ ((B.subtype fun i ↦ i ≠ i₀ ∧ A.traceNormal i₀ j i ≠ 0).map
      (Embedding.subtype _)) = B := by
  ext i; simp only [mem_insert, mem_map, mem_subtype, Embedding.coe_subtype, Subtype.exists,
    exists_and_right, exists_eq_right]
  refine ⟨fun hi ↦ hi.elim (fun heq ↦ heq ▸ hi₀) fun ⟨_, hiB⟩ ↦ hiB, fun hiB ↦
    (eq_or_ne i i₀).elim Or.inl fun hi ↦ Or.inr ⟨⟨hi, fun htn ↦ ?_⟩, hiB⟩⟩
  exact ((A.traceNormal_eq_zero_iff i₀ j h i).mp htn).elim (hrep i hi) fun hdisj ↦
    let ⟨x, hx⟩ := hne
    Set.disjoint_left.mp hdisj (by simpa using hx i₀ hi₀) (by simpa using hx i hiB)

/-- Deletion-restriction: if no other hyperplane equals `H_{i₀}`, then
`χ_A = χ_(A \ i₀) - χ_(A^(i₀))`. -/
theorem charPoly_eq_charPoly_delete_sub [DecidableEq d] [Finite ι] (i₀ : ι) (j : d)
    (h : A.normal i₀ j ≠ 0) (hrep : ∀ i ≠ i₀, A.flat {i} ≠ A.flat {i₀}) :
    A.charPoly = (A.delete i₀).charPoly - (A.restrict i₀ j h).charPoly := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [A.charPoly_eq_charPoly_delete_add i₀, (A.restrict i₀ j h).charPoly_eq_sum, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_nbij' (fun B ↦ B.subtype fun i ↦ i ≠ i₀ ∧ A.traceNormal i₀ j i ≠ 0)
    (fun C ↦ insert i₀ (C.map (Embedding.subtype _)))
    (fun B hB ↦ by
      simp only [mem_filter, mem_univ, true_and] at hB ⊢
      exact (by rw [A.image_flat_restrict, A.insert_subtype_eq_of_hrep i₀ j h hrep hB.left
        hB.right]; exact hB.right : (A.restrictMap i₀ j '' _).Nonempty).of_image)
    (fun C hC ↦ by
      simp only [mem_filter, mem_univ, true_and] at hC ⊢
      exact ⟨mem_insert_self _ _, by rw [← A.image_flat_restrict i₀ j h]; exact hC.image _⟩)
    (fun B hB ↦ A.insert_subtype_eq_of_hrep i₀ j h hrep
      (mem_filter.mp hB).right.left (mem_filter.mp hB).right.right)
    (fun _ _ ↦ by ext i; simp [i.prop.left, i.prop.right]) (fun B hB ↦ ?_)
  simp only [mem_filter, mem_univ, true_and] at hB
  set C := B.subtype fun i ↦ i ≠ i₀ ∧ A.traceNormal i₀ j i ≠ 0
  have hmap := A.insert_subtype_eq_of_hrep i₀ j h hrep hB.left hB.right
  have hcard : #B = #C + 1 := by rw [← hmap, card_insert_of_notMem (by simp), card_map]
  have hdim : Module.finrank K (vectorSpan K (A.flat B)) =
      Module.finrank K (vectorSpan K ((A.restrict i₀ j h).flat C)) := by
    rw [← hmap, ← A.image_flat_restrict i₀ j h C]
    exact A.finrank_vectorSpan_image_restrictMap i₀ j _
  rw [hcard, hdim, pow_succ]; ring

/-- `χ_(A^(i₀))` does not depend on the choice of admissible coordinate `j`. -/
theorem charPoly_restrict_eq [DecidableEq d] [Finite ι] (i₀ : ι) {j₁ j₂ : d}
    (h₁ : A.normal i₀ j₁ ≠ 0) (h₂ : A.normal i₀ j₂ ≠ 0) :
    (A.restrict i₀ j₁ h₁).charPoly = (A.restrict i₀ j₂ h₂).charPoly := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hiff (i : ι) :
      (i ≠ i₀ ∧ A.traceNormal i₀ j₁ i ≠ 0) ↔ (i ≠ i₀ ∧ A.traceNormal i₀ j₂ i ≠ 0) := by
    simp only [A.traceNormal_ne_zero_iff i₀ j₁ h₁, A.traceNormal_ne_zero_iff i₀ j₂ h₂]
  let e := Equiv.subtypeEquivRight hiff
  have himg (B : Finset _) : A.restrictMap i₀ j₂ '' (A.restrict i₀ j₂ h₂).flat (B.map e.toEmbedding)
      = A.restrictMap i₀ j₁ '' (A.restrict i₀ j₁ h₁).flat B := by
    rw [A.image_flat_restrict, A.image_flat_restrict]; congr 2; ext i
    simp only [mem_map, Embedding.coe_subtype, Equiv.coe_toEmbedding, Subtype.exists]
    exact ⟨fun ⟨_, _, ⟨a, ha, haB, hEq⟩, hEq'⟩ ↦
        ⟨a, ha, haB, (congrArg Subtype.val hEq).trans hEq'⟩,
      fun ⟨a, ha, haB, hEq⟩ ↦ ⟨a, (hiff a).mp ha, ⟨a, ha, haB, rfl⟩, hEq⟩⟩
  rw [(A.restrict i₀ j₁ h₁).charPoly_eq_sum, (A.restrict i₀ j₂ h₂).charPoly_eq_sum]
  refine Finset.sum_nbij' (fun B ↦ B.map e.toEmbedding) (fun C ↦ C.map e.symm.toEmbedding)
    (fun B hB ↦ by simp only [mem_filter, mem_univ, true_and] at hB ⊢
                   exact ((himg B).symm ▸ hB.image _).of_image)
    (fun C hC ↦ by
      simp only [mem_filter, mem_univ, true_and] at hC ⊢
      exact (by rw [← himg, show (C.map e.symm.toEmbedding).map e.toEmbedding = C by
        ext i; simp [e]]; exact hC.image _ : (A.restrictMap i₀ j₁ '' _).Nonempty).of_image)
    (fun _ _ ↦ by ext i; simp [e]) (fun _ _ ↦ by ext i; simp [e]) (fun B _ ↦ ?_)
  have hdim : Module.finrank K (vectorSpan K ((A.restrict i₀ j₁ h₁).flat B)) =
      Module.finrank K (vectorSpan K ((A.restrict i₀ j₂ h₂).flat (B.map e.toEmbedding))) := by
    rw [← A.finrank_vectorSpan_image_restrictMap i₀ j₁,
      ← A.finrank_vectorSpan_image_restrictMap i₀ j₂, himg B]
  simp [card_map, hdim]

end Restrict

section Real

variable {ι d : Type*} [Fintype d] (A : Arrangement ℝ ι d)

/-- The regions of a real hyperplane arrangement: the connected components of its complement. -/
def regions : Set (Set (d → ℝ)) :=
  {R | ∃ x ∈ A.complement, R = connectedComponentIn A.complement x}

/-- The relatively bounded regions: regions bounded on the span of the normals. -/
def relativelyBoundedRegions : Set (Set (d → ℝ)) :=
  {R ∈ A.regions | Bornology.IsBounded (R ∩ (Submodule.span ℝ (Set.range A.normal) : Set (d → ℝ)))}

@[simp] theorem mem_regions_iff {R : Set (d → ℝ)} :
    R ∈ A.regions ↔ ∃ x ∈ A.complement, R = connectedComponentIn A.complement x := Iff.rfl
/-- For an essential real arrangement, the relatively bounded regions are the bounded regions. -/
theorem relativelyBoundedRegions_eq_of_isEssential (hA : A.IsEssential) :
    A.relativelyBoundedRegions = {R ∈ A.regions | Bornology.IsBounded R} := by
  ext R; simp [relativelyBoundedRegions, IsEssential] at hA ⊢; simp [hA]
/-- Deleting a repeated hyperplane does not change the regions of a real arrangement. -/
theorem regions_delete_eq_of_exists_eq (i₀ : ι) (hrep : ∃ i ≠ i₀, A.flat {i} = A.flat {i₀}) :
    (A.delete i₀).regions = A.regions := by
  simp [regions, A.complement_delete_eq_of_exists_eq i₀ hrep]
/-- The empty arrangement in `d → ℝ` has a single region, namely `Set.univ`. -/
theorem regions_of_isEmpty [IsEmpty ι] : A.regions = {Set.univ} := by
  have hcomp : A.complement = Set.univ := by ext x; simp
  have hcc (x : d → ℝ) : connectedComponentIn Set.univ x = Set.univ :=
    (connectedComponentIn_univ x).trans (PreconnectedSpace.connectedComponent_eq_univ x)
  ext R; simp only [mem_regions_iff, hcomp, Set.mem_univ, true_and, Set.mem_singleton_iff, hcc]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hR ↦ ⟨0, hR⟩⟩
/-- The empty arrangement in `d → ℝ` has exactly one region. -/
theorem ncard_regions_of_isEmpty [IsEmpty ι] : A.regions.ncard = 1 := by simp [A.regions_of_isEmpty]

end Real

end Arrangement

section Checks

open Arrangement

/-- Check: the empty arrangement in `Fin 0 → ℝ` has `χ = 1` and one region. -/
example :
    let A : Arrangement ℝ Empty (Fin 0) := ⟨Empty.elim, Empty.elim, fun i ↦ i.elim⟩
    A.charPoly = 1 ∧ A.regions.ncard = 1 := by
  intro A; exact ⟨by simpa using A.charPoly_of_isEmpty, A.ncard_regions_of_isEmpty⟩
/-- Check: the coordinate hyperplanes in `K³` have `χ = (X - 1) ^ 3` over every field `K`. -/
example (K : Type*) [Field K] :
    let A : Arrangement K (Fin 3) (Fin 3) :=
      ⟨fun i ↦ Pi.single i 1, fun _ ↦ 0,
        fun i h ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h i)⟩
    A.charPoly = (Polynomial.X - 1) ^ 3 := by
  classical
  intro A; rw [A.charPoly_eq_sum]
  have hne (B : Finset (Fin 3)) : (A.flat B).Nonempty := ⟨0, fun i _ ↦ by simp [A]⟩
  have hdim (B : Finset (Fin 3)) : Module.finrank K (vectorSpan K (A.flat B)) = 3 - #B := by
    have hadd := A.finrank_vectorSpan_flat_add_finrank_span (hne B)
    have hlin : LinearIndependent K (fun i : B ↦ A.normal i.val) := by
      convert (Pi.basisFun K (Fin 3)).linearIndependent.comp Subtype.val Subtype.val_injective
      ext i; simp [A, Pi.basisFun_apply]
    have hspan : Module.finrank K (Submodule.span K (A.normal '' (B : Set (Fin 3)))) = #B := by
      rw [show A.normal '' (B : Set (Fin 3)) = Set.range (fun i : B ↦ A.normal i.val) by
        ext v; simp, finrank_span_eq_card hlin, Fintype.card_coe]
    simp only [Fintype.card_fin] at hadd; omega
  rw [filter_true_of_mem fun B _ ↦ hne B]; simp_rw [hdim]
  rw [show (univ : Finset (Finset (Fin 3))) = (univ : Finset (Fin 3)).powerset by simp,
    Finset.sum_powerset_apply_card (f := fun k ↦ (-1 : ℤ[X]) ^ k * Polynomial.X ^ (3 - k))]
  simp [Finset.sum_range_succ]; ring

private def repeatedLine : Arrangement ℝ (Fin 2) (Fin 2) :=
  ⟨fun _ ↦ ![1, 1], fun _ ↦ 0, fun _ h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun h 0)⟩
/-- Sharpness of `hrep` in `charPoly_eq_charPoly_delete_sub`: for `x + y = 0` taken twice in `ℝ²`,
`χ_A = χ_(A \ 0) = X² - X`, while `χ_(A^(0)) = X`, so `χ_A ≠ χ_(A \ 0) - χ_(A^(0))`. -/
example :
    repeatedLine.charPoly = Polynomial.X ^ 2 - Polynomial.X ∧
      (repeatedLine.delete 0).charPoly = Polynomial.X ^ 2 - Polynomial.X ∧
      (repeatedLine.restrict 0 0 (by simp [repeatedLine])).charPoly = Polynomial.X ∧
      repeatedLine.charPoly ≠ (repeatedLine.delete 0).charPoly -
        (repeatedLine.restrict 0 0 (by simp [repeatedLine])).charPoly := by
  have h00 : repeatedLine.normal 0 0 ≠ 0 := by simp [repeatedLine]
  have : Subsingleton {i : Fin 2 // i ≠ 0} := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ Subtype.ext <| Fin.ext <| by
    dsimp; have := a.isLt; have := b.isLt
    have : a.val ≠ 0 := fun h ↦ ha (Fin.ext h); have : b.val ≠ 0 := fun h ↦ hb (Fin.ext h); omega⟩
  have : Nonempty {i : Fin 2 // i ≠ 0} := ⟨⟨1, by decide⟩⟩
  have hdel : (repeatedLine.delete 0).charPoly = Polynomial.X ^ 2 - Polynomial.X := by
    simpa using (repeatedLine.delete 0).charPoly_of_subsingleton
  have hA : repeatedLine.charPoly = Polynomial.X ^ 2 - Polynomial.X :=
    (repeatedLine.charPoly_eq_charPoly_delete_of_exists_eq 0
      ⟨1, by decide, by ext x; simp [repeatedLine]⟩).trans hdel
  have : IsEmpty {i : Fin 2 // i ≠ 0 ∧ repeatedLine.traceNormal 0 0 i ≠ 0} := ⟨fun ⟨_, _, htn⟩ ↦
    htn (funext fun ⟨k, hk⟩ ↦ by fin_cases k <;> simp [traceNormal, repeatedLine] at hk ⊢)⟩
  have hres : (repeatedLine.restrict 0 0 h00).charPoly = Polynomial.X := by
    simpa [show Fintype.card {k : Fin 2 // k ≠ 0} = 1 by decide] using
      (repeatedLine.restrict 0 0 h00).charPoly_of_isEmpty
  refine ⟨hA, hdel, hres, fun hEq ↦ ?_⟩
  rw [hA, hdel, hres] at hEq
  exact Polynomial.X_ne_zero (by linear_combination hEq : (Polynomial.X : ℤ[X]) = 0)

/-- Sharpness of `[DivisionRing K]` in `nonempty_flat_singleton`: over `ℤ`, `2x = 1` has nonzero
normal yet defines an empty flat. -/
example :
    let A : Arrangement ℤ (Fin 1) (Fin 1) :=
      ⟨fun _ ↦ ![2], fun _ ↦ 1, fun _ h ↦ by simpa using congrFun h 0⟩
    A.flat {0} = ∅ := by
  intro A; ext x
  simp only [mem_flat, mem_singleton, forall_eq, Set.mem_empty_iff_false, iff_false]
  rw [show A.normal 0 ⬝ᵥ x = 2 * x 0 by simp [A, Matrix.vecHead]]; change 2 * x 0 ≠ 1; omega

end Checks

end TauCeti
