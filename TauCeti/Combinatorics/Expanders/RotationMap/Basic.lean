/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Adjacency matrices of rotation maps

For a map `R : V × P → V × P` on vertices and ports, `TauCeti.adjCount` counts the
ports leading from one vertex to another, and `TauCeti.normAdj` divides these counts
by the number of ports. Involutivity gives symmetry via port reversal, and the row-sum
formula partitions the port set into fibers of the destination map. With a nonempty
port type, the rows of `TauCeti.normAdj` sum to one, and for an involution it belongs
to Mathlib’s `doublyStochastic` submonoid.
`TauCeti.adjCount_mulVec` expresses adjacency multiplication as a sum over ports, and
`TauCeti.normAdj_eq_inv_card_smul_map_adjCount` expresses normalization as scalar multiplication,
`TauCeti.normAdj_mulVec_apply` writes the normalized action as an average over ports,
and `TauCeti.normAdj_eq_of_adjCount_eq` shows that the normalized matrix depends only on the
counts. With a port, the normalized matrix fixes the constant vectors
(`TauCeti.normAdj_mulVec_one`, `TauCeti.normAdj_mulVec_const`), and for an involution it
preserves coordinate sums (`TauCeti.sum_normAdj_mulVec`), so it maps vectors of coordinate sum
zero to such vectors (`TauCeti.sum_normAdj_mulVec_eq_zero`, which needs no port).
The identity `Equiv.Perm.normAdj_mulVec_eq_compression_permMatrix` expresses the normalized matrix’s
action on vertex functions using Mathlib’s `Equiv.Perm.permMatrix` on vertex-port pairs.
`TauCeti.relabelPorts` renames the ports along an equivalence. It preserves involutivity
and the adjacency counts (`TauCeti.relabelPorts_involutive_iff`, `TauCeti.adjCount_relabelPorts`).
Conversely, `TauCeti.exists_involutive_adjCount_eq` guarantees that every symmetric
natural-number matrix whose rows sum to the number of ports is `adjCount R` for
some involutive `R`.

## References

* O. Reingold, S. Vadhan, and A. Wigderson, *Entropy waves, the zig-zag graph product,
  and new constant-degree expanders*, Ann. of Math. 155 (2002), §2.1.
-/

public section

open Finset
open scoped BigOperators Matrix

namespace TauCeti

variable {V P : Type*} [DecidableEq V] [Fintype P]

/-- The `(v, w)` entry of the adjacency-count matrix counts ports at `v` that
`R` sends to `w`. In particular a fixed port contributes one to the diagonal. -/
def adjCount (R : V × P → V × P) : Matrix V V ℕ :=
  Matrix.of fun v w ↦ (univ.filter fun i ↦ (R (v, i)).1 = w).card

/-- The entry `adjCount R v w` is the cardinality of the fiber of ports going from
`v` to `w`. -/
@[simp] theorem adjCount_apply (R : V × P → V × P) (v w : V) :
    adjCount R v w = (univ.filter fun i ↦ (R (v, i)).1 = w).card := by
  rw [adjCount, Matrix.of_apply]

/-- An involution `R` pairs ports from `v` to `w` with ports from `w` to `v`,
so its adjacency-count matrix is symmetric. -/
theorem isSymm_adjCount {R : V × P → V × P} (hR : Function.Involutive R) : (adjCount R).IsSymm := by
  have reverse_port {v w : V} {i : P} (h : (R (v, i)).1 = w) :
      R (w, (R (v, i)).2) = (v, i) := by
    rw [← h, Prod.eta]
    exact hR (v, i)
  apply Matrix.IsSymm.ext
  intro v w
  simp only [adjCount_apply]
  refine card_nbij' (fun i ↦ (R (w, i)).2) (fun i ↦ (R (v, i)).2) ?_ ?_ ?_ ?_ <;>
    simp only [Set.MapsTo, Set.LeftInvOn, Set.RightInvOn, mem_coe, mem_filter, mem_univ, true_and]
  · intro i hi
    exact congrArg Prod.fst (reverse_port hi)
  · intro i hi
    exact congrArg Prod.fst (reverse_port hi)
  · intro i hi
    exact congrArg Prod.snd (reverse_port hi)
  · intro i hi
    exact congrArg Prod.snd (reverse_port hi)

/-- Every port at `v` has exactly one destination, so the row sum of `adjCount R`
at `v` is the number of ports, even without involutivity. -/
theorem sum_adjCount [Fintype V] (R : V × P → V × P) (v : V) :
    ∑ w, adjCount R v w = Fintype.card P := by
  simp only [adjCount_apply]
  exact (card_eq_sum_card_fiberwise (f := fun i ↦ (R (v, i)).1) fun _ _ ↦ mem_univ _).symm

/-- Multiplying the cast of `adjCount R` by `g` sums `g` over the destinations
of all ports at each vertex. -/
theorem adjCount_mulVec [Fintype V] {S : Type*} [NonAssocSemiring S]
    (R : V × P → V × P) (g : V → S) :
    (adjCount R).map (Nat.cast : ℕ → S) *ᵥ g = fun v ↦ ∑ i : P, g (R (v, i)).1 := by
  funext v
  simpa only [Matrix.mulVec_apply_eq_sum, Matrix.map_apply, adjCount_apply, Finset.sum_const,
    nsmul_eq_mul] using Finset.sum_fiberwise' univ (fun i : P ↦ (R (v, i)).1) g

/-- A symmetric natural matrix `A` whose rows sum to the number of ports is `adjCount R`
for some involutive rotation map `R` (Reingold–Vadhan–Wigderson, §2.1, p. 166). -/
theorem exists_involutive_adjCount_eq [Fintype V] {A : Matrix V V ℕ}
    (hA : A.IsSymm) (hrow : ∀ v, ∑ w, A v w = Fintype.card P) :
    ∃ R : V × P → V × P, Function.Involutive R ∧ adjCount R = A := by
  let ports (v : V) : P ≃ (Σ w : V, Fin (A v w)) :=
    Fintype.equivOfCardEq (by simpa only [Fintype.card_sigma, Fintype.card_fin] using (hrow v).symm)
  let reverse (v : V) (q : Σ w : V, Fin (A v w)) : V × P :=
    (q.1, (ports q.1).symm ⟨v, q.2.cast (hA.apply v q.1).symm⟩)
  let R (p : V × P) : V × P := reverse p.1 (ports p.1 p.2)
  have rotate (v w : V) (k : Fin (A v w)) :
      R (v, (ports v).symm ⟨w, k⟩) =
        (w, (ports w).symm ⟨v, k.cast (hA.apply v w).symm⟩) := by
    exact congrArg (reverse v) ((ports v).apply_symm_apply ⟨w, k⟩)
  have involutive : Function.Involutive R := by
    rintro ⟨v, i⟩
    obtain ⟨⟨w, k⟩, rfl⟩ := (ports v).symm.surjective i
    have hcast : (k.cast (hA.apply v w).symm).cast (hA.apply w v).symm = k :=
      Fin.ext rfl
    simp only [rotate, hcast]
  have count (v w : V) : adjCount R v w = A v w := by
    rw [adjCount_apply, ← Fintype.card_fin (A v w)]
    symm
    refine card_bij (s := (univ : Finset (Fin (A v w))))
      (fun k _ ↦ (ports v).symm ⟨w, k⟩) ?_ ?_ ?_
    · intro k _
      simp only [mem_filter, mem_univ, true_and, rotate]
    · intro k _ l _ hkl
      exact sigma_mk_injective (β := fun u ↦ Fin (A v u)) ((ports v).symm.injective hkl)
    · intro i hi
      obtain ⟨⟨u, k⟩, rfl⟩ := (ports v).symm.surjective i
      have hu : u = w := by
        simpa only [mem_filter, mem_univ, true_and, rotate] using hi
      subst u
      exact ⟨k, mem_univ _, rfl⟩
  exact ⟨R, involutive, Matrix.ext count⟩

/-- With an empty port type `P`, the adjacency-count matrix is zero. -/
@[simp] theorem adjCount_eq_zero_of_isEmpty [IsEmpty P] (R : V × P → V × P) : adjCount R = 0 := by
  ext v w
  simp [adjCount_apply]

/-- The real adjacency matrix obtained by dividing each entry of `adjCount R`
by `Fintype.card P`. If there are no ports, the matrix is zero. -/
noncomputable def normAdj (R : V × P → V × P) : Matrix V V ℝ :=
  (adjCount R).map fun n ↦ (n : ℝ) / (Fintype.card P : ℝ)

/-- The entry `normAdj R v w` is the corresponding count divided by the number of ports. -/
@[simp] theorem normAdj_apply (R : V × P → V × P) (v w : V) :
    normAdj R v w = (adjCount R v w : ℝ) / (Fintype.card P : ℝ) := by
  rw [normAdj, Matrix.map_apply]

/-- The matrix `normAdj R` is the real cast of `adjCount R` scaled by the reciprocal
of the port count, also when the port type is empty. -/
theorem normAdj_eq_inv_card_smul_map_adjCount (R : V × P → V × P) :
    normAdj R = (Fintype.card P : ℝ)⁻¹ • (adjCount R).map (Nat.cast : ℕ → ℝ) := by
  ext v w
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  rw [normAdj_apply, div_eq_inv_mul]

/-- Multiplying by the normalized adjacency matrix averages a vector over the destinations of the
ports at each vertex. If there are no ports, both sides are zero. -/
theorem normAdj_mulVec_apply [Fintype V] (R : V × P → V × P) (x : V → ℝ) (v : V) :
    (normAdj R *ᵥ x) v = (∑ i, x (R (v, i)).1) / Fintype.card P := by
  rw [normAdj_eq_inv_card_smul_map_adjCount, Matrix.smul_mulVec, adjCount_mulVec, Pi.smul_apply,
    smul_eq_mul, div_eq_inv_mul]

/-- With an empty port type `P`, the normalized adjacency matrix is zero. -/
@[simp] theorem normAdj_eq_zero_of_isEmpty [IsEmpty P] (R : V × P → V × P) : normAdj R = 0 := by
  have hP : (Fintype.card P : ℝ) = 0 := by simp
  ext v w
  rw [normAdj_apply, hP, div_zero, Matrix.zero_apply]

/-- The normalized adjacency matrix depends only on the adjacency counts, even for rotation
maps with different port types: equal counts have equal row sums, hence equal port numbers. -/
theorem normAdj_eq_of_adjCount_eq [Finite V] {P' : Type*} [Fintype P'] {R : V × P → V × P}
    {R' : V × P' → V × P'} (h : adjCount R = adjCount R') : normAdj R = normAdj R' := by
  have := Fintype.ofFinite V
  ext v w
  have hcard : Fintype.card P = Fintype.card P' := by
    rw [← sum_adjCount R v, ← sum_adjCount R' v, h]
  rw [normAdj_apply, normAdj_apply, h, hcard]

/-- Relabel the ports of a rotation map `R : V × P → V × P` along an equivalence `e : P ≃ P'`:
the conjugate of `R` by `Equiv.prodCongr (Equiv.refl V) e`. -/
def relabelPorts {P' : Type*} (e : P ≃ P') (R : V × P → V × P) : V × P' → V × P' :=
  (Equiv.prodCongr (Equiv.refl V) e).conj R

omit [DecidableEq V] [Fintype P] in
/-- Applying `relabelPorts e R` translates the port back along `e.symm`, applies `R`, and
translates the arrival port forward along `e`. -/
@[simp] theorem relabelPorts_apply {P' : Type*} (e : P ≃ P') (R : V × P → V × P)
    (x : V × P') :
    relabelPorts e R x = ((R (x.1, e.symm x.2)).1, e (R (x.1, e.symm x.2)).2) := (rfl)

omit [DecidableEq V] [Fintype P] in
/-- A port-relabeled rotation map is involutive if and only if the original rotation map is
involutive. -/
@[simp] theorem relabelPorts_involutive_iff {P' : Type*} (e : P ≃ P') (R : V × P → V × P) :
    Function.Involutive (relabelPorts e R) ↔ Function.Involutive R := by
  have hid : (Equiv.prodCongr (Equiv.refl V) e).conj id = id := by
    funext x
    simp only [Equiv.conj_apply, id_eq, Equiv.apply_symm_apply]
  simp only [relabelPorts, Function.involutive_iff_iter_2_eq_id,
    Function.iterate_succ _ 1, Function.iterate_one]
  rw [← Equiv.conj_comp, ← hid, (Equiv.prodCongr (Equiv.refl V) e).conj.injective.eq_iff]

/-- Relabeling ports preserves the adjacency count matrix. -/
@[simp] theorem adjCount_relabelPorts {P' : Type*} [Fintype P']
    (e : P ≃ P') (R : V × P → V × P) :
    adjCount (relabelPorts e R) = adjCount R := by
  ext v w
  simp only [adjCount_apply, relabelPorts_apply]
  exact Finset.card_equiv e.symm fun p' ↦ by simp

/-- The normalized adjacency matrix of an involution `R` is symmetric. -/
theorem isSymm_normAdj {R : V × P → V × P} (hR : Function.Involutive R) : (normAdj R).IsSymm := by
  rw [normAdj]
  exact (isSymm_adjCount hR).map _

/-- Every row of the normalized adjacency matrix sums to one when there is a port. -/
theorem sum_normAdj [Fintype V] [Nonempty P] (R : V × P → V × P) (v : V) :
    ∑ w, normAdj R v w = 1 := by
  have hP : (Fintype.card P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [normAdj_apply]
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_adjCount]
  exact div_self hP

/-- The normalized adjacency matrix of an involution with a nonempty port type is
doubly stochastic. -/
theorem normAdj_mem_doublyStochastic [Fintype V] [Nonempty P]
    {R : V × P → V × P} (hR : Function.Involutive R) :
    normAdj R ∈ doublyStochastic ℝ V := by
  simp only [mem_doublyStochastic_iff_sum]
  refine ⟨?_, ?_, ?_⟩
  · intro v w
    simp only [normAdj_apply]
    positivity
  · exact sum_normAdj R
  · intro w
    calc
      (∑ v, normAdj R v w) = ∑ v, normAdj R w v :=
        Finset.sum_congr rfl fun v _ ↦ (isSymm_normAdj hR).apply w v
      _ = 1 := sum_normAdj R w

/-- With a port, the normalized adjacency matrix fixes the constant vector `1`. -/
@[simp] theorem normAdj_mulVec_one [Fintype V] [Nonempty P] (R : V × P → V × P) :
    normAdj R *ᵥ 1 = 1 := by
  funext v
  simpa only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] using sum_normAdj R v

/-- With a port, the normalized adjacency matrix fixes every constant vector. -/
@[simp] theorem normAdj_mulVec_const [Fintype V] [Nonempty P] (R : V × P → V × P) (c : ℝ) :
    normAdj R *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  funext v
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul, sum_normAdj, one_mul]

/-- With a port, multiplication by the normalized adjacency matrix of an involution preserves
the coordinate sum. -/
theorem sum_normAdj_mulVec [Fintype V] [Nonempty P] {R : V × P → V × P}
    (hR : Function.Involutive R) (x : V → ℝ) : ∑ v, (normAdj R *ᵥ x) v = ∑ v, x v :=
  sum_mulVec_of_mem_doublyStochastic (normAdj_mem_doublyStochastic hR)

/-- Multiplication by the normalized adjacency matrix of an involution maps vectors with
coordinate sum zero to vectors with coordinate sum zero. No port is needed: without ports the
matrix is zero. -/
theorem sum_normAdj_mulVec_eq_zero [Fintype V] {R : V × P → V × P}
    (hR : Function.Involutive R) {x : V → ℝ} (hx : ∑ v, x v = 0) :
    ∑ v, (normAdj R *ᵥ x) v = 0 := by
  cases isEmpty_or_nonempty P
  · simp
  · rw [sum_normAdj_mulVec hR, hx]

end TauCeti

namespace Equiv.Perm

variable {V P : Type*} [DecidableEq V] [Fintype P]

/-- The normalized adjacency of a permutation of vertex-port pairs acts on a vertex
function by lifting it constantly across ports, applying the permutation matrix, and
averaging over ports. No involutivity or nonempty port assumption is needed
(Reingold–Vadhan–Wigderson, proof of Claim 4.2). -/
theorem normAdj_mulVec_eq_compression_permMatrix [Fintype V] [DecidableEq P]
    (R : Equiv.Perm (V × P)) (β : V → ℝ) :
    TauCeti.normAdj R *ᵥ β =
      fun v ↦ (∑ i : P, (R.permMatrix ℝ *ᵥ fun x ↦ β x.1) (v, i)) /
        (Fintype.card P : ℝ) := by
  rw [Matrix.permMatrix_mulVec, TauCeti.normAdj_eq_inv_card_smul_map_adjCount,
    Matrix.smul_mulVec, TauCeti.adjCount_mulVec]
  funext v
  simp only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, Function.comp_apply]

end Equiv.Perm
