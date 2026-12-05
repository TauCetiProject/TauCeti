/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import TauCeti.Algebra.BigOperators.Finset.PartialSum
public import TauCeti.Combinatorics.Hive.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.BigOperators.Fin

/-!
# Clockwise hive boundaries and dominant-weight triples

Clockwise edge differences along `A → B → C → A` define an ambient linear map
`TauCeti.Hive.boundaryLinear` on `Hive.Vertex n → R` whose values telescope to zero
(`TauCeti.Hive.sum_boundaryLinear`, `TauCeti.Hive.sum_boundary`) and decrease weakly along each
side for any rhombus-concave labelling (`TauCeti.Hive.IsRhombusConcave.boundaryLinear_antitone`)
and hence for any hive (`TauCeti.Hive.boundary_antitone`). Consequently, each side of an integer
hive defines a `TauCeti.DominantWeight` (`TauCeti.Hive.boundaryWeight`), and a
Littlewood–Richardson triple `(λ, μ, γ)` corresponds to the cyclic boundary `(λ, μ, γ*)`
(`TauCeti.Hive.productBoundary`).

Rotation shifts boundary sides cyclically (`TauCeti.Hive.boundary_rotate`), while reflection
reverses them and applies `TauCeti.DominantWeight.dual` (`TauCeti.Hive.boundary_reflect`,
`TauCeti.Hive.boundaryWeight_reflect`). At size `2`, `Δ₂` has no strictly interior vertices, so the
boundary map is injective (`TauCeti.Hive.boundary_injective_two`).

## Main definitions

* `TauCeti.Hive.boundaryLinear`, `TauCeti.Hive.boundary`: ambient linear and hive clockwise
  boundary maps.
* `TauCeti.Hive.boundaryWeight`, `TauCeti.Hive.productBoundary`: dominant-weight boundary
  packaging and cyclic product boundaries `(λ, μ, γ*)`.

## Main results

* `TauCeti.Hive.sum_boundary`, `TauCeti.Hive.IsRhombusConcave.boundaryLinear_antitone`,
  `TauCeti.Hive.boundary_antitone`, `TauCeti.Hive.apply_ofChart_zero_left`,
  `TauCeti.Hive.apply_ofChart_right`, `TauCeti.Hive.apply_ofChart_self`.
* `TauCeti.Hive.rotate_rotate_apply_ofChart`, `TauCeti.Hive.boundary_rotate`,
  `TauCeti.Hive.boundaryWeight_reflect`, `TauCeti.Hive.boundary_injective_two`.

## References

* A. Knutson and T. Tao, *The honeycomb model of $\mathrm{GL}_n(\mathbb{C})$ tensor products I:
  proof of the saturation conjecture*, J. Amer. Math. Soc. **12** (1999), 1055–1090, §2 and
  Appendix 2, Proposition 4.
* A. Knutson, T. Tao, and C. Woodward, *A positive proof of the Littlewood–Richardson rule using
  the octahedron recurrence*, Electron. J. Combin. **11** (2004), R61, §2.
-/

public section

open scoped BigOperators

namespace TauCeti

namespace Hive

/-! ### Linear boundary restriction and `boundary_antitone` -/

section Boundary

variable {n : ℕ} {R : Type*}

/-- The clockwise edge-difference operator on the ambient space `Vertex n → R`, an `S`-linear map
before restricting to the hive cone. -/
def boundaryLinear (S : Type*) (n : ℕ) (R : Type*) [Semiring S] [AddCommGroup R] [Module S R] :
    (Vertex n → R) →ₗ[S] (Fin 3 → Fin n → R) where
  toFun f s i := f (Vertex.edgePoint n s i.succ) - f (Vertex.edgePoint n s i.castSucc)
  map_add' _ _ := by ext s i; simp only [Pi.add_apply]; abel
  map_smul' _ _ := by ext s i; simp [smul_sub]

@[simp] theorem boundaryLinear_apply (S : Type*) [Semiring S] [AddCommGroup R] [Module S R]
    (f : Vertex n → R) (s : Fin 3) (i : Fin n) :
    boundaryLinear S n R f s i =
      f (Vertex.edgePoint n s i.succ) - f (Vertex.edgePoint n s i.castSucc) := (rfl)

section Ambient

variable [AddCommGroup R] (S : Type*) [Semiring S] [Module S R]

/-- The function underlying the ambient boundary linear map. -/
theorem coe_boundaryLinear :
    ⇑(boundaryLinear S n R) = fun f s i =>
      f (Vertex.edgePoint n s i.succ) - f (Vertex.edgePoint n s i.castSucc) := by
  funext f s i
  exact boundaryLinear_apply S f s i

/-- Reflecting a labelling reverses the side order and negates the reversed differences. -/
@[simp] theorem boundaryLinear_reflect (f : Vertex n → R) :
    boundaryLinear S n R (fun p => f p.reflect) =
      fun s i => -boundaryLinear S n R f s.rev i.rev := by
  funext s i
  simp only [boundaryLinear_apply, Vertex.reflect_edgePoint, ← Fin.rev_castSucc,
    ← Fin.rev_succ]; abel

/-- The clockwise slopes of a barycentric-affine labelling. -/
@[simp] theorem boundaryLinear_barycentricLinear (c₀ α β γ : R) :
    boundaryLinear S n R (barycentricLinear c₀ α β γ) =
      ![fun _ => β - α, fun _ => γ - β, fun _ => α - γ] := by
  ext s i
  have hsub : n - i.val = (n - (i.val + 1)) + 1 := by omega
  fin_cases s <;> simp [barycentricLinear_apply, hsub, add_nsmul] <;> abel

/-- Rotating a labelling cycles its clockwise boundary sides. -/
@[simp] theorem boundaryLinear_rotate (f : Vertex n → R) :
    boundaryLinear S n R (fun p => f p.rotate) = fun s => boundaryLinear S n R f (s + 1) := by
  funext s i; simp only [boundaryLinear_apply, Vertex.rotate_edgePoint]

@[simp] theorem boundaryLinear_const (c : R) :
    boundaryLinear S n R (fun _ => c) = 0 := by ext s i; simp

/-- Boundary differences do not depend on the additive gauge. -/
@[simp] theorem boundaryLinear_add_const (f : Vertex n → R) (c : R) :
    boundaryLinear S n R (fun p => f p + c) = boundaryLinear S n R f := by ext s i; simp

@[simp] theorem boundaryLinear_const_add (c : R) (f : Vertex n → R) :
    boundaryLinear S n R (fun p => c + f p) = boundaryLinear S n R f := by ext s i; simp

@[simp] theorem boundaryLinear_sub_const (f : Vertex n → R) (c : R) :
    boundaryLinear S n R (fun p => f p - c) = boundaryLinear S n R f := by ext s i; simp

/-- The ambient boundary commutes with any distributive scalar action. -/
@[simp] theorem boundaryLinear_smul {K : Type*} [DistribSMul K R] (c : K) (f : Vertex n → R) :
    boundaryLinear S n R (c • f) = c • boundaryLinear S n R f := by
  ext s i; simp only [boundaryLinear_apply, Pi.smul_apply, smul_sub]

end Ambient

/-- Along the first `k` steps of side `s`, the edge differences telescope to
`f(edgePoint n s k) - f(edgePoint n s 0)`. -/
theorem sum_boundaryLinear_lt {S : Type*} [Semiring S] [AddCommGroup R] [Module S R]
    (f : Vertex n → R) (s : Fin 3) (k : ℕ) (hk : k ≤ n) :
    (∑ i : Fin n with i.val < k, boundaryLinear S n R f s i) =
      f (Vertex.edgePoint n s ⟨k, by omega⟩) - f (Vertex.edgePoint n s 0) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hsplit : ({i : Fin n | i.val < m + 1} : Finset (Fin n)) =
        insert ⟨m, by omega⟩ ({i : Fin n | i.val < m} : Finset (Fin n)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnm : (⟨m, by omega⟩ : Fin n) ∉ ({i : Fin n | i.val < m} : Finset (Fin n)) := by simp
    rw [hsplit, Finset.sum_insert hnm, ih (by omega), boundaryLinear_apply, Fin.succ_mk,
      Fin.castSucc_mk]; abel

/-- Along side `s`, the `n` edge differences telescope to the difference of its two corners. -/
theorem sum_boundaryLinear_side {S : Type*} [Semiring S] [AddCommGroup R] [Module S R]
    (f : Vertex n → R) (s : Fin 3) :
    (∑ i : Fin n, boundaryLinear S n R f s i) =
      f (Vertex.edgePoint n s (Fin.last n)) - f (Vertex.edgePoint n s 0) := by
  simpa only [boundaryLinear_apply] using
    Fin.sum_univ_succ_sub_castSucc (fun i => f (Vertex.edgePoint n s i))

/-- The cyclic trace `∑ s, ∑ i, boundaryLinear f s i` vanishes for every lattice function `f`. -/
theorem sum_boundaryLinear {S : Type*} [Semiring S] [AddCommGroup R] [Module S R]
    (f : Vertex n → R) :
    (∑ s : Fin 3, ∑ i : Fin n, boundaryLinear S n R f s i) = 0 := by
  simp only [Fin.sum_univ_three, sum_boundaryLinear_side]
  rw [← Vertex.edgePoint_add_one_zero n 0, ← Vertex.edgePoint_add_one_zero n 1,
    Vertex.edgePoint_zero_zero, Vertex.edgePoint_two_last,
    zero_add, show (1 : Fin 3) + 1 = 2 from rfl]; abel

section HiveBoundary

variable [AddCommGroup R] [Preorder R]

/-- The clockwise cyclic boundary of a hive along `A → B`, `B → C`, and `C → A`. -/
def boundary (h : Hive n R) : Fin 3 → Fin n → R := boundaryLinear ℤ n R h

theorem boundary_def (h : Hive n R) : h.boundary = boundaryLinear ℤ n R h := (rfl)

theorem boundary_apply (h : Hive n R) (s : Fin 3) (i : Fin n) :
    h.boundary s i = h (Vertex.edgePoint n s i.succ) - h (Vertex.edgePoint n s i.castSucc) := (rfl)

@[simp] theorem boundaryLinear_coe (S : Type*) [Semiring S] [Module S R] (h : Hive n R) :
    boundaryLinear S n R h = h.boundary := by ext s i; rw [boundaryLinear_apply, boundary_apply]

/-- Bundling a normalized rhombus-concave function preserves its edge differences. -/
@[simp] theorem boundary_mk (f : Vertex n → R) (hA : f (Vertex.cornerA n) = 0)
    (hf : ∀ {a b c d : Vertex n}, IsRhombus a b c d → f b + f d ≤ f a + f c) :
    (Hive.mk f hA hf).boundary = boundaryLinear ℤ n R f := (rfl)

/-- Normalization leaves the clockwise boundary unchanged. -/
@[simp] theorem boundary_ofRhombusConcave [IsOrderedAddMonoid R]
    (f : Vertex n → R) (hf : IsRhombusConcave f) :
    (ofRhombusConcave f hf).boundary = boundaryLinear ℤ n R f := by
  rw [boundary_def, coe_ofRhombusConcave, boundaryLinear_sub_const]

/-- A subtriangle has the boundary of its translated, unnormalized labelling. -/
@[simp] theorem boundary_subtriangle [IsOrderedAddMonoid R]
    {m : ℕ} (h : Hive (m + n) R) (p : Vertex m) :
    (h.subtriangle p).boundary = boundaryLinear ℤ n R (fun q => h (p.add q)) := by
  rw [boundary_def, coe_subtriangle, boundaryLinear_sub_const]

@[simp] theorem boundary_zero : (0 : Hive n R).boundary = 0 :=
  _root_.map_zero (boundaryLinear ℤ n R)

@[simp] theorem boundary_add [IsOrderedAddMonoid R] (h₁ h₂ : Hive n R) :
    (h₁ + h₂).boundary = h₁.boundary + h₂.boundary := _root_.map_add (boundaryLinear ℤ n R) ⇑h₁ ⇑h₂

@[simp] theorem boundary_nsmul [IsOrderedAddMonoid R] (k : ℕ) (h : Hive n R) :
    (k • h).boundary = k • h.boundary := by ext s i; simp [boundary_apply, smul_sub]

@[simp] theorem boundary_smul_nonneg {S : Type*} [Semiring S] [PartialOrder S]
    [Module S R] [PosSMulMono S R] (c : Nonneg S) (h : Hive n R) :
    (c • h).boundary = c.val • h.boundary := by ext s i; simp [boundary_apply, smul_sub]

@[simp] theorem boundary_map {S : Type*} [AddCommGroup S] [Preorder S]
    (φ : R →+o S) (h : Hive n R) :
    (h.map φ).boundary = fun s i => φ (h.boundary s i) := by
  ext s i; simp [boundary_apply, map_sub]

@[simp] theorem boundary_affine (β γ : R) :
    (affine n β γ).boundary = ![fun _ => β, fun _ => γ - β, fun _ => -γ] := by
  have heq : (barycentricLinear (0 : R) 0 β γ : Vertex n → R) = ⇑(affine n β γ) := by
    funext p; simp
  simpa only [heq, boundaryLinear_coe, sub_zero, zero_sub] using
    boundaryLinear_barycentricLinear (n := n) ℤ (0 : R) 0 β γ

/-- The cyclic trace `∑ s, ∑ i, h.boundary s i` of any hive vanishes. -/
@[simp] theorem sum_boundary (h : Hive n R) : (∑ s : Fin 3, ∑ i : Fin n, h.boundary s i) = 0 :=
  sum_boundaryLinear h

/-- Value of a hive at the `k`-th vertex of side `A → B` (`s = 0`) in terms of its boundary. -/
theorem apply_edgePoint_zero (h : Hive n R) (k : Fin (n + 1)) :
    h (Vertex.edgePoint n 0 k) = ∑ i : Fin n with i.val < k.val, h.boundary 0 i := by
  have ht := sum_boundaryLinear_lt (S := ℤ) (⇑h) 0 k.val (Nat.le_of_lt_succ k.isLt)
  rw [boundaryLinear_coe, Fin.eta, Vertex.edgePoint_zero_zero, h.apply_cornerA, sub_zero] at ht
  exact ht.symm

/-- Value of a hive at the `k`-th vertex of side `B → C` (`s = 1`) in terms of its boundary. -/
theorem apply_edgePoint_one (h : Hive n R) (k : Fin (n + 1)) :
    h (Vertex.edgePoint n 1 k) =
      (∑ i : Fin n, h.boundary 0 i) + ∑ i : Fin n with i.val < k.val, h.boundary 1 i := by
  have ht1 := sum_boundaryLinear_lt (S := ℤ) (⇑h) 1 k.val (Nat.le_of_lt_succ k.isLt)
  have ht0 := sum_boundaryLinear_side (S := ℤ) (⇑h) 0
  rw [boundaryLinear_coe, Fin.eta] at ht1
  rw [boundaryLinear_coe, Vertex.edgePoint_zero_zero, h.apply_cornerA, sub_zero,
    ← Vertex.edgePoint_add_one_zero n 0, zero_add] at ht0
  rw [ht0, ht1]; abel

/-- Value of a hive at the `k`-th vertex of side `C → A` (`s = 2`) in terms of its boundary. -/
theorem apply_edgePoint_two (h : Hive n R) (k : Fin (n + 1)) :
    h (Vertex.edgePoint n 2 k) = -∑ i : Fin n with k.val ≤ i.val, h.boundary 2 i := by
  have hcompl : (∑ i : Fin n with i.val < k.val, h.boundary 2 i) +
      (∑ i : Fin n with k.val ≤ i.val, h.boundary 2 i) = ∑ i : Fin n, h.boundary 2 i := by
    simpa [not_lt] using Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n => i.val < k.val) (h.boundary 2)
  have ht := sum_boundaryLinear_lt (S := ℤ) (⇑h) 2 k.val (Nat.le_of_lt_succ k.isLt)
  have hfull := sum_boundaryLinear_side (S := ℤ) (⇑h) 2
  rw [boundaryLinear_coe, Fin.eta] at ht
  rw [boundaryLinear_coe, Vertex.edgePoint_two_last, h.apply_cornerA, zero_sub] at hfull
  rw [ht, hfull] at hcompl
  exact eq_neg_of_add_eq_zero_left (by
    calc h (Vertex.edgePoint n 2 k) + ∑ i : Fin n with k.val ≤ i.val, h.boundary 2 i
        = ((h (Vertex.edgePoint n 2 k) - h (Vertex.edgePoint n 2 0)) +
            ∑ i : Fin n with k.val ≤ i.val, h.boundary 2 i) + h (Vertex.edgePoint n 2 0) := by abel
      _ = -h (Vertex.edgePoint n 2 0) + h (Vertex.edgePoint n 2 0) := by rw [hcompl]
      _ = 0 := neg_add_cancel _)

/-- Along `A → B` (`i = 0`), `h(0, j)` equals `TauCeti.prefixSum j (h.boundary 0)`. -/
theorem apply_ofChart_zero_left (h : Hive n R) {j : ℕ} (hj : j ≤ n) :
    h (Vertex.ofChart n 0 j (Nat.zero_le j) hj) = TauCeti.prefixSum j (h.boundary 0) := by
  rw [Vertex.ofChart_zero_left, h.apply_edgePoint_zero, TauCeti.prefixSum_def]

/-- Along `B → C` (`j = n`), `h(i, n)` equals
`(∑ r, h.boundary 0 r) + TauCeti.prefixSum i (h.boundary 1)`. -/
theorem apply_ofChart_right (h : Hive n R) {i : ℕ} (hi : i ≤ n) :
    h (Vertex.ofChart n i n hi le_rfl) =
      (∑ r : Fin n, h.boundary 0 r) + TauCeti.prefixSum i (h.boundary 1) := by
  rw [Vertex.ofChart_right, h.apply_edgePoint_one, TauCeti.prefixSum_def]

/-- Along `C → A` (`i = j`), `h(j, j) = TauCeti.prefixSum j (fun r => -h.boundary 2 r.rev)`. -/
theorem apply_ofChart_self (h : Hive n R) {j : ℕ} (hj : j ≤ n) :
    h (Vertex.ofChart n j j le_rfl hj) = TauCeti.prefixSum j (fun r => -h.boundary 2 r.rev) := by
  rw [Vertex.ofChart_self, h.apply_edgePoint_two, Fin.val_mk,
    TauCeti.prefixSum_comp_rev hj (fun r => -h.boundary 2 r), Finset.sum_neg_distrib]

/-- Side `0` edge differences of any rhombus-concave function are antitone. -/
private theorem antitone_boundaryLinear_zero_of_isRhombusConcave
    (S : Type*) [Semiring S] [Module S R]
    [IsOrderedAddMonoid R] {f : Vertex n → R} (hf : IsRhombusConcave f) :
    Antitone (boundaryLinear S n R f 0) := by
  match n with
  | 0 | 1 => exact Subsingleton.antitone _
  | k + 2 =>
    rw [Fin.antitone_iff_succ_le]; intro i
    let t : Vertex k := ⟨k - i.val, i.val, 0, by omega⟩
    have hp₀ : t.add (Vertex.cornerA 2) = Vertex.edgePoint (k + 2) 0 i.castSucc.castSucc := by
      ext <;> simp [t]; omega
    have hp₁ : t.add ⟨1, 1, 0, rfl⟩ = Vertex.edgePoint (k + 2) 0 i.castSucc.succ := by
      ext <;> simp [t]; omega
    have hp₁' : t.add (⟨1, 0, 1, rfl⟩ : Vertex 2).rotate =
        Vertex.edgePoint (k + 2) 0 i.castSucc.succ := by ext <;> simp [t]; omega
    have hp₂ : t.add (Vertex.cornerA 2).rotate = Vertex.edgePoint (k + 2) 0 i.succ.succ := by
      ext <;> simp [t]
    have hq₀ : t.add (⟨0, 1, 1, rfl⟩ : Vertex 2).rotate = t.add ⟨1, 0, 1, rfl⟩ := by ext <;> simp
    have hq₁ : t.add (⟨1, 1, 0, rfl⟩ : Vertex 2).rotate = t.add ⟨0, 1, 1, rfl⟩ := by ext <;> simp
    have h₁ := hf.le (isRhombus_at_cornerA.add t)
    have h₂ := hf.le (isRhombus_at_cornerA.rotate.swap_opposite.reverse.add t)
    rw [hp₀, hp₁] at h₁; rw [hp₂, hq₀, hp₁', hq₁] at h₂
    set q₀ := t.add ⟨1, 0, 1, rfl⟩; set q₁ := t.add ⟨0, 1, 1, rfl⟩
    set p₀ := Vertex.edgePoint (k + 2) 0 i.castSucc.castSucc
    set p₁ := Vertex.edgePoint (k + 2) 0 i.castSucc.succ
    set p₂ := Vertex.edgePoint (k + 2) 0 i.succ.succ
    have hconc : f p₀ + f p₂ ≤ f p₁ + f p₁ := le_of_add_le_add_right (a := f q₀ + f q₁) <|
      calc (f p₀ + f p₂) + (f q₀ + f q₁) = (f p₀ + f q₁) + (f p₂ + f q₀) := by abel
        _ ≤ (f p₁ + f q₀) + (f p₁ + f q₁) := add_le_add h₁ h₂
        _ = (f p₁ + f p₁) + (f q₀ + f q₁) := by abel
    rw [boundaryLinear_apply, boundaryLinear_apply, Fin.castSucc_succ]
    calc f p₂ - f p₁ = (f p₀ + f p₂) - (f p₀ + f p₁) := by abel
      _ ≤ (f p₁ + f p₁) - (f p₀ + f p₁) := sub_le_sub_right hconc _
      _ = f p₁ - f p₀ := by abel

/-- Each side of an unnormalized rhombus-concave labelling has antitone differences. -/
theorem IsRhombusConcave.boundaryLinear_antitone {S : Type*} [Semiring S] [Module S R]
    [IsOrderedAddMonoid R] {f : Vertex n → R} (hf : IsRhombusConcave f) (s : Fin 3) :
    Antitone (boundaryLinear S n R f s) := by
  -- The cyclic-shift lemmas use side numerals; fin_cases instead produces Fin constructors.
  -- The change steps identify these indices without unfolding the boundary operator.
  fin_cases s
  · exact antitone_boundaryLinear_zero_of_isRhombusConcave S hf
  · change Antitone (boundaryLinear S n R f 1)
    simpa only [boundaryLinear_rotate, zero_add] using
      antitone_boundaryLinear_zero_of_isRhombusConcave S hf.rotate
  · change Antitone (boundaryLinear S n R f 2)
    have heq : boundaryLinear S n R f 2 =
        boundaryLinear S n R (fun p => f p.rotate.rotate) 0 := by
      calc boundaryLinear S n R f 2 = boundaryLinear S n R (fun p => f p.rotate) 1 :=
            (congrFun (boundaryLinear_rotate S f) 1).symm
        _ = boundaryLinear S n R (fun p => f p.rotate.rotate) 0 :=
            (congrFun (boundaryLinear_rotate S (fun p => f p.rotate)) 0).symm
    rw [heq]
    exact antitone_boundaryLinear_zero_of_isRhombusConcave S hf.rotate.rotate

/-- **Each boundary side of a hive is antitone**: for every hive over an ordered abelian group and
every side `s : Fin 3`, the successive clockwise edge differences `h.boundary s` decrease weakly. -/
theorem boundary_antitone [IsOrderedAddMonoid R] (h : Hive n R) (s : Fin 3) :
    Antitone (h.boundary s) := h.isRhombusConcave.boundaryLinear_antitone s

end HiveBoundary

@[simp] theorem boundary_ofInt [Ring R] [PartialOrder R] [IsOrderedRing R] (h : IntegerHive n) :
    (ofInt R h).boundary = fun s i => (h.boundary s i : R) := by
  ext s i; simp [boundary_apply]

/-- Side `s` of an integer hive packaged as a `TauCeti.DominantWeight`. -/
def boundaryWeight (h : IntegerHive n) (s : Fin 3) : DominantWeight n :=
  ⟨h.boundary s, h.boundary_antitone s⟩

@[simp] theorem coe_boundaryWeight (h : IntegerHive n) (s : Fin 3) :
    (h.boundaryWeight s : Fin n → ℤ) = h.boundary s := (rfl)

/-- The zero hive has zero weight on every side. -/
@[simp] theorem boundaryWeight_zero (s : Fin 3) : (0 : IntegerHive n).boundaryWeight s = 0 := by
  ext i; simp [coe_boundaryWeight]

/-- Side weights are additive in the hive. -/
@[simp] theorem boundaryWeight_add (h g : IntegerHive n) (s : Fin 3) :
    (h + g).boundaryWeight s = h.boundaryWeight s + g.boundaryWeight s := by
  ext i; simp [coe_boundaryWeight]

/-- Side weights commute with natural scaling. -/
@[simp] theorem boundaryWeight_nsmul (k : ℕ) (h : IntegerHive n) (s : Fin 3) :
    (k • h).boundaryWeight s = k • h.boundaryWeight s := by
  ext i; simp [coe_boundaryWeight]

/-- The cyclic boundary `(λ, μ, γ*)` counting the multiplicity of `V_γ` in `V_λ ⊗ V_μ`. -/
def productBoundary (lam μ γ : DominantWeight n) : Fin 3 → Fin n → ℤ := ![lam.val, μ.val,
    γ.dual.val]

theorem productBoundary_def (lam μ γ : DominantWeight n) :
    productBoundary lam μ γ = ![lam.val, μ.val, γ.dual.val] := (rfl)

/-- Zero weights give the zero cyclic boundary. -/
@[simp] theorem productBoundary_zero_zero_zero :
    productBoundary (0 : DominantWeight n) 0 0 = 0 := by
  ext s i; fin_cases s <;> simp [productBoundary_def]

/-- Cyclic product boundaries are additive in their three weights. -/
@[simp] theorem productBoundary_add (lam μ γ lam' μ' γ' : DominantWeight n) :
    productBoundary (lam + lam') (μ + μ') (γ + γ') =
      productBoundary lam μ γ + productBoundary lam' μ' γ' := by
  ext s i; fin_cases s <;> simp [productBoundary_def]

/-- Cyclic product boundaries commute with simultaneous natural scaling. -/
@[simp] theorem productBoundary_nsmul (k : ℕ) (lam μ γ : DominantWeight n) :
    productBoundary (k • lam) (k • μ) (k • γ) = k • productBoundary lam μ γ := by
  ext s i; fin_cases s <;> simp [productBoundary_def]

@[simp] theorem productBoundary_zero (lam μ γ : DominantWeight n) :
    productBoundary lam μ γ 0 = lam.val := (rfl)
@[simp] theorem productBoundary_one (lam μ γ : DominantWeight n) :
    productBoundary lam μ γ 1 = μ.val := (rfl)
@[simp] theorem productBoundary_two (lam μ γ : DominantWeight n) :
    productBoundary lam μ γ 2 = γ.dual.val := (rfl)

/-- Cyclic trace zero for `productBoundary lam μ γ` is degree conservation `|λ| + |μ| = |γ|`. -/
theorem sum_productBoundary_eq_zero_iff (lam μ γ : DominantWeight n) :
    (∑ s : Fin 3, ∑ i : Fin n, productBoundary lam μ γ s i) = 0 ↔
      (∑ i, lam.val i) + (∑ i, μ.val i) = ∑ i, γ.val i := by
  simp only [Fin.sum_univ_three, productBoundary_zero, productBoundary_one, productBoundary_two,
    DominantWeight.sum_dual]; omega

theorem apply_ofChart_zero_left_of_productBoundary {lam μ γ : DominantWeight n}
    {h : IntegerHive n} (hb : h.boundary = productBoundary lam μ γ) {j : ℕ} (hj : j ≤ n) :
    h (Vertex.ofChart n 0 j (Nat.zero_le j) hj) = TauCeti.prefixSum j lam.val := by
  rw [h.apply_ofChart_zero_left hj, hb, productBoundary_zero]

theorem apply_ofChart_right_of_productBoundary {lam μ γ : DominantWeight n}
    {h : IntegerHive n} (hb : h.boundary = productBoundary lam μ γ) {i : ℕ} (hi : i ≤ n) :
    h (Vertex.ofChart n i n hi le_rfl) = (∑ r : Fin n, lam.val r) + TauCeti.prefixSum i μ.val := by
  rw [h.apply_ofChart_right hi, hb, productBoundary_zero, productBoundary_one]

theorem apply_ofChart_self_of_productBoundary {lam μ γ : DominantWeight n}
    {h : IntegerHive n} (hb : h.boundary = productBoundary lam μ γ) {j : ℕ} (hj : j ≤ n) :
    h (Vertex.ofChart n j j le_rfl hj) = TauCeti.prefixSum j γ.val := by
  rw [h.apply_ofChart_self hj]; exact congrArg (TauCeti.prefixSum j) (funext fun r => by simp [hb])

end Boundary

/-! ### Dihedral action on boundaries -/

section Symmetries

variable {n : ℕ} {R : Type*} [AddCommGroup R] [Preorder R]

/-- In the product chart, `h.rotate.rotate` evaluates `h` at `⟨j - i, i, n - j, _⟩` shifted by the
constant gauge offset `∑ r : Fin n, h.boundary 2 r`. -/
theorem rotate_rotate_apply_ofChart [IsOrderedAddMonoid R] (h : Hive n R) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ n) :
    h.rotate.rotate (Vertex.ofChart n i j hij hj) =
      h ⟨j - i, i, n - j, by omega⟩ + ∑ r : Fin n, h.boundary 2 r := by
  have hC : (Vertex.cornerA n).rotate.rotate = Vertex.edgePoint n 2 0 := by ext <;> simp
  have hall : ({r : Fin n | 0 ≤ r.val} : Finset (Fin n)) = Finset.univ := by ext r; simp
  rw [h.rotate_rotate_apply, Vertex.rotate_rotate_ofChart, hC, h.apply_edgePoint_two 0,
    Fin.val_zero, hall, sub_neg_eq_add]

/-- Rotating a hive cyclically shifts its boundary sides: `h.rotate.boundary s = h.boundary (s+1)`.
-/
@[simp] theorem boundary_rotate [IsOrderedAddMonoid R] (h : Hive n R) :
    h.rotate.boundary = fun s => h.boundary (s + 1) := by
  rw [boundary_def, coe_rotate, boundaryLinear_sub_const, boundaryLinear_rotate, boundaryLinear_coe]

@[simp] theorem boundaryWeight_rotate (h : IntegerHive n) (s : Fin 3) :
    h.rotate.boundaryWeight s = h.boundaryWeight (s + 1) := by ext i; simp [coe_boundaryWeight]

/-- Reflecting a hive reverses the side order (`0 ↔ 2`, fixing `1`) and dualizes each side weight.
-/
@[simp] theorem boundary_reflect (h : Hive n R) :
    h.reflect.boundary = fun s i => -h.boundary s.rev i.rev := by
  rw [boundary_def, coe_reflect, boundaryLinear_reflect, boundaryLinear_coe]

@[simp] theorem boundaryWeight_reflect (h : IntegerHive n) (s : Fin 3) :
    h.reflect.boundaryWeight s = (h.boundaryWeight s.rev).dual := by
  ext i; simp [coe_boundaryWeight]

/-- Reflecting and rotating once sends boundary `(λ, μ, γ*)` to `(μ*, λ*, γ**)`. -/
theorem boundary_reflect_rotate_of_productBoundary {lam μ γ : DominantWeight n}
    {h : IntegerHive n} (hb : h.boundary = productBoundary lam μ γ) :
    h.reflect.rotate.boundary = productBoundary μ.dual lam.dual γ.dual := by
  ext s i; fin_cases s <;> simp [hb]

end Symmetries

/-! ### Small-rank boundary properties and chirality checks -/

section SmallRank

variable {R : Type*} [AddCommGroup R] [Preorder R]

@[simp] theorem boundary_equivOne_symm (b c : R) :
    (equivOne.symm (b, c)).boundary = ![fun _ => b, fun _ => c - b, fun _ => -c] := by
  ext s i; fin_cases i; fin_cases s <;> simp [boundary_apply]

/-- At size `2`, `Δ₂` has no strictly interior vertices, so `boundary` is injective. -/
theorem boundary_injective_two : Function.Injective (boundary (n := 2) (R := R)) := by
  intro h₁ h₂ hb; ext p; have := p.sum_eq
  rcases (by omega : p.z = 0 ∨ p.x = 0 ∨ p.y = 0) with hz | hx | hy
  · rw [show p = Vertex.edgePoint 2 0 ⟨p.y, by omega⟩ by ext <;> simp [hz]; omega,
      apply_edgePoint_zero, apply_edgePoint_zero, hb]
  · rw [show p = Vertex.edgePoint 2 1 ⟨p.z, by omega⟩ by ext <;> simp [hx]; omega,
      apply_edgePoint_one, apply_edgePoint_one, hb]
  · rw [show p = Vertex.edgePoint 2 2 ⟨p.x, by omega⟩ by ext <;> simp [hy]; omega,
      apply_edgePoint_two, apply_edgePoint_two, hb]

/-- Chirality check at size `2`: `isRhombus_at_cornerA` has slack `-(λ₂ + μ₁ + ν₂)`. -/
theorem rhombusSlack_at_cornerA_two (h : Hive 2 R) :
    rhombusSlack h ⟨1, 1, 0, rfl⟩ (Vertex.cornerA 2) ⟨1, 0, 1, rfl⟩ ⟨0, 1, 1, rfl⟩ =
      -(h.boundary 0 1 + h.boundary 1 0 + h.boundary 2 1) := by
  rw [rhombusSlack_def, h.apply_cornerA,
    show (⟨1, 1, 0, rfl⟩ : Vertex 2) = Vertex.edgePoint 2 0 1 by ext <;> simp,
    show (⟨0, 1, 1, rfl⟩ : Vertex 2) = Vertex.edgePoint 2 1 1 by ext <;> simp,
    show (⟨1, 0, 1, rfl⟩ : Vertex 2) = Vertex.edgePoint 2 2 1 by ext <;> simp,
    apply_edgePoint_zero, apply_edgePoint_one, apply_edgePoint_two,
    show ({i : Fin 2 | i.val < (1 : Fin 3).val} : Finset (Fin 2)) = {0} by decide,
    show ({i : Fin 2 | (1 : Fin 3).val ≤ i.val} : Finset (Fin 2)) = {1} by decide,
    Fin.sum_univ_two]
  simp only [Finset.sum_singleton]; abel

theorem boundary_exampleTwo :
    exampleTwo.boundary =
      productBoundary ⟨![1, 0], by decide⟩ ⟨![1, 0], by decide⟩ ⟨![2, 0], by decide⟩ := by
  ext s i; fin_cases i <;> fin_cases s <;> simp [boundary_apply]

theorem boundary_detTwo :
    detTwo.boundary =
      productBoundary ⟨![1, 0], by decide⟩ ⟨![1, 0], by decide⟩ ⟨![1, 1], by decide⟩ := by
  ext s i; fin_cases i <;> fin_cases s <;> simp [boundary_apply]

end SmallRank

end Hive

end TauCeti
