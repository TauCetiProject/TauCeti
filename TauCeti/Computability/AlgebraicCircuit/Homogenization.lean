/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Computability.AlgebraicCircuit.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Homogenization of arithmetic circuits

One homogeneous circuit can compute all components of degrees at most `d` of all the values
of a circuit. At an addition gate the components add degree by degree. At a multiplication
gate the degree-`e` component is a sum of `e + 1` products of components, and takes at most
`2 * e + 1` new gates. Summing these costs bounds the overhead per original gate by
`(d + 1) ^ 2`.

The gate-by-gate construction follows Saptharishi, *A survey of lower bounds in arithmetic
circuit complexity*, Lemma 5.2, and Shpilka–Yehudayoff, *Arithmetic circuits: a survey of recent
results and open questions*, Theorem 2.2. Here the coefficients can lie in any commutative
semiring, and the gate count includes the inputs. The multiplication step uses
`MvPolynomial.homogeneousComponent_mul`.
-/

public section

open MvPolynomial

namespace TauCeti

variable {V R : Type*} [CommSemiring R]

/-- A circuit whose gate values are each homogeneous, possibly in different degrees. -/
private structure HomogeneousCircuit (V R : Type*) [CommSemiring R] (s : ℕ) where
  circuit : Circuit V R s
  homogeneous : ∀ k, ∃ e, (circuit.val k).IsHomogeneous e

namespace HomogeneousCircuit

variable {s t : ℕ}

/-- The polynomials available as gate values. -/
private noncomputable abbrev values (c : HomogeneousCircuit V R s) : Set (MvPolynomial V R) :=
  Set.range c.circuit.val

private theorem exists_snoc (c : HomogeneousCircuit V R s) (g : Gate V R s)
    (hg : ∃ e, (g.eval c.circuit.val).IsHomogeneous e) :
    ∃ c' : HomogeneousCircuit V R (s + 1), c.values ⊆ c'.values ∧
      g.eval c.circuit.val ∈ c'.values := by
  obtain ⟨c', hprefix, hlast⟩ := c.circuit.exists_val_snoc g
  have hhom (k : Fin (s + 1)) : ∃ e, (c'.val k).IsHomogeneous e := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · rwa [hlast]
    · rw [hprefix]
      exact c.homogeneous i
  refine ⟨⟨c', hhom⟩, ?_, ⟨Fin.last s, hlast⟩⟩
  rintro _ ⟨k, rfl⟩
  exact ⟨k.castSucc, hprefix k⟩

private theorem exists_add (c : HomogeneousCircuit V R s) {p q : MvPolynomial V R} {e : ℕ}
    (hp : p ∈ c.values) (hq : q ∈ c.values) (hpq : (p + q).IsHomogeneous e) :
    ∃ c' : HomogeneousCircuit V R (s + 1), c.values ⊆ c'.values ∧ p + q ∈ c'.values := by
  obtain ⟨i, rfl⟩ := hp
  obtain ⟨j, rfl⟩ := hq
  simpa only [Gate.eval_add] using c.exists_snoc (.add i j) ⟨e, by rwa [Gate.eval_add]⟩

private theorem exists_mul (c : HomogeneousCircuit V R s) {p q : MvPolynomial V R}
    (hp : p ∈ c.values) (hq : q ∈ c.values) :
    ∃ c' : HomogeneousCircuit V R (s + 1), c.values ⊆ c'.values ∧ p * q ∈ c'.values := by
  obtain ⟨i, rfl⟩ := hp
  obtain ⟨j, rfl⟩ := hq
  obtain ⟨di, hi⟩ := c.homogeneous i
  obtain ⟨dj, hj⟩ := c.homogeneous j
  simpa only [Gate.eval_mul] using c.exists_snoc (.mul i j) ⟨di + dj, by
    rw [Gate.eval_mul]
    exact hi.mul hj⟩

private theorem exists_pad (c : HomogeneousCircuit V R s) (hst : s ≤ t) :
    ∃ c' : HomogeneousCircuit V R t, c.values ⊆ c'.values := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hst
  let z : Circuit V R r := fun _ ↦ .const 0
  obtain ⟨c', hprefix, hzero⟩ := c.circuit.exists_val_append z
  have hz (k : Fin r) : z.val k = 0 := by
    rw [Circuit.val_apply]
    simp [z]
  have hhom (k : Fin (s + r)) : ∃ e, (c'.val k).IsHomogeneous e := by
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
    · rw [hprefix]
      exact c.homogeneous i
    · rw [hzero, hz]
      exact ⟨0, isHomogeneous_zero _ _ _⟩
  refine ⟨⟨c', hhom⟩, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact ⟨k.castAdd r, hprefix k⟩

/-- Accumulate a nonempty sum of products of the same degree. Each term after the first
requires one product gate and one addition gate. -/
private theorem exists_sum_mul (c : HomogeneousCircuit V R s)
    (a b : ℕ → MvPolynomial V R) (e m : ℕ)
    (hm : ∀ i ≤ m, a i ∈ c.values ∧ b i ∈ c.values ∧ (a i * b i).IsHomogeneous e) :
    ∃ c' : HomogeneousCircuit V R (s + 2 * m + 1), c.values ⊆ c'.values ∧
      (∑ i ∈ Finset.range (m + 1), a i * b i) ∈ c'.values := by
  induction m with
  | zero =>
    obtain ⟨ha, hb, -⟩ := hm 0 le_rfl
    simpa using c.exists_mul ha hb
  | succ m ih =>
    obtain ⟨c₁, hc₁, hsum⟩ := ih fun i hi ↦ hm i (hi.trans (Nat.le_succ m))
    obtain ⟨ha, hb, -⟩ := hm (m + 1) le_rfl
    obtain ⟨c₂, hc₂, hterm⟩ := c₁.exists_mul (hc₁ ha) (hc₁ hb)
    have hhom : (∑ i ∈ Finset.range (m + 2), a i * b i).IsHomogeneous e := by
      refine IsHomogeneous.sum _ _ _ fun i hi ↦ ?_
      exact (hm i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).2.2
    rw [Finset.sum_range_succ] at hhom ⊢
    obtain ⟨c₃, hc₃, hresult⟩ := c₂.exists_add (hc₂ hsum) hterm hhom
    have hsize : s + 2 * (m + 1) + 1 = s + 2 * m + 1 + 1 + 1 := by omega
    rw [hsize]
    exact ⟨c₃, hc₁.trans (hc₂.trans hc₃), hresult⟩

/-- Once the components of a gate's inputs are available, its degree-`e` component costs
at most `2 * e + 1` gates. -/
private theorem exists_component_eval {n : ℕ} (c : HomogeneousCircuit V R s)
    (g : Gate V R n) (l : Fin n → MvPolynomial V R) (e : ℕ)
    (hl : ∀ i j, j ≤ e → homogeneousComponent j (l i) ∈ c.values) :
    ∃ t ≤ s + 2 * e + 1, ∃ c' : HomogeneousCircuit V R t,
      c.values ⊆ c'.values ∧ homogeneousComponent e (g.eval l) ∈ c'.values := by
  rcases g with v | a | ⟨i, j⟩ | ⟨i, j⟩
  · rw [Gate.eval_var, homogeneousComponent_of_mem (isHomogeneous_X R v)]
    split_ifs
    · obtain ⟨c', hc', hv⟩ := c.exists_snoc (.var v) ⟨1, by simpa using isHomogeneous_X R v⟩
      exact ⟨s + 1, by omega, c', hc', by simpa using hv⟩
    · obtain ⟨c', hc', hz⟩ := c.exists_snoc (.const 0) ⟨0, by simp [isHomogeneous_zero]⟩
      exact ⟨s + 1, by omega, c', hc', by simpa using hz⟩
  · rw [Gate.eval_const, homogeneousComponent_of_mem (isHomogeneous_C (σ := V) a)]
    let b : R := if e = 0 then a else 0
    obtain ⟨c', hc', hb⟩ := c.exists_snoc (.const b) ⟨0, by simpa using isHomogeneous_C (σ := V) b⟩
    exact ⟨s + 1, by omega, c', hc', by simpa [b, apply_ite C] using hb⟩
  · rw [Gate.eval_add, map_add]
    have hi := homogeneousComponent_isHomogeneous e (l i)
    have hj := homogeneousComponent_isHomogeneous e (l j)
    obtain ⟨c', hc', hout⟩ := c.exists_add (hl i e le_rfl) (hl j e le_rfl) (hi.add hj)
    exact ⟨s + 1, by omega, c', hc', hout⟩
  · rw [Gate.eval_mul, homogeneousComponent_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine ⟨_, le_rfl, c.exists_sum_mul _ _ e e fun a ha ↦ ?_⟩
    refine ⟨hl i a ha, hl j (e - a) (Nat.sub_le ..), ?_⟩
    have hi := homogeneousComponent_isHomogeneous a (l i)
    have hj := homogeneousComponent_isHomogeneous (e - a) (l j)
    simpa only [Nat.add_sub_of_le ha] using hi.mul hj

/-- Appending the first `d` components of a gate, in increasing order of degree, costs
at most `d ^ 2` gates. -/
private theorem exists_components_eval {n : ℕ} (c : HomogeneousCircuit V R s)
    (g : Gate V R n) (l : Fin n → MvPolynomial V R) (d : ℕ)
    (hl : ∀ i j, j < d → homogeneousComponent j (l i) ∈ c.values) :
    ∃ t ≤ s + d ^ 2, ∃ c' : HomogeneousCircuit V R t,
      c.values ⊆ c'.values ∧ ∀ j < d, homogeneousComponent j (g.eval l) ∈ c'.values := by
  induction d with
  | zero => exact ⟨s, by simp, c, fun _ h ↦ h, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
  | succ d ih =>
    obtain ⟨t, ht, c₁, hc₁, hcomp⟩ := ih fun i j hj ↦ hl i j (Nat.lt_succ_of_lt hj)
    obtain ⟨t', ht', c₂, hc₂, hout⟩ := c₁.exists_component_eval g l d
      fun i j hj ↦ hc₁ (hl i j (Nat.lt_succ_of_le hj))
    have hsquare : (d + 1) ^ 2 = d ^ 2 + 2 * d + 1 := by ring
    refine ⟨t', by omega, c₂, hc₁.trans hc₂, fun j hj ↦ ?_⟩
    obtain hj | rfl := lt_or_eq_of_le (Nat.le_of_lt_succ hj)
    · exact hc₂ (hcomp j hj)
    · exact hout

end HomogeneousCircuit

/-- A single homogeneous circuit contains all the components of degrees at most `d` of all
the gate values of `c`. Its size is `s * (d + 1) ^ 2 + 1`. -/
theorem Circuit.exists_homogeneous_circuit {s : ℕ} (c : Circuit V R s) (d : ℕ) :
    ∃ c' : Circuit V R (s * (d + 1) ^ 2 + 1), (∀ k, ∃ e, (c'.val k).IsHomogeneous e) ∧
      ∀ (k : Fin s) (e : Fin (d + 1)), ∃ j, c'.val j = homogeneousComponent e (c.val k) := by
  -- Process prefixes of the original circuit, keeping all previously computed components.
  have hprefix (n : ℕ) (hn : n ≤ s) :
      ∃ t ≤ n * (d + 1) ^ 2, ∃ c' : HomogeneousCircuit V R t,
        ∀ (k : Fin s), k.val < n → ∀ e ≤ d, homogeneousComponent e (c.val k) ∈ c'.values := by
    induction n with
    | zero =>
      exact ⟨0, by simp, ⟨fun k ↦ k.elim0, fun k ↦ k.elim0⟩,
        fun k hk ↦ (Nat.not_lt_zero k hk).elim⟩
    | succ n ih =>
      obtain ⟨t, ht, c₁, hcomp⟩ := ih (Nat.le_of_succ_le hn)
      let k : Fin s := ⟨n, Nat.lt_of_succ_le hn⟩
      let l (i : Fin n) := c.val (Fin.castLT i (i.isLt.trans k.isLt))
      obtain ⟨t', ht', c₂, hc₂, hnew⟩ := c₁.exists_components_eval (c k) l (d + 1)
        fun i e he ↦ hcomp _ i.isLt e (Nat.le_of_lt_succ he)
      refine ⟨t', by rw [Nat.succ_mul]; omega, c₂, fun i hi e he ↦ ?_⟩
      obtain hi | hi := lt_or_eq_of_le (Nat.le_of_lt_succ hi)
      · exact hc₂ (hcomp i hi e he)
      · have hik : i = k := Fin.ext hi
        subst i
        rw [Circuit.val_apply c k]
        exact hnew e (Nat.lt_succ_of_le he)
  obtain ⟨t, ht, c₁, hcomp⟩ := hprefix s le_rfl
  -- Pad to the specified size with homogeneous zero gates.
  obtain ⟨c₂, hc₂⟩ := c₁.exists_pad (t := s * (d + 1) ^ 2 + 1) (by omega)
  exact ⟨c₂.circuit, c₂.homogeneous, fun k e ↦ hc₂ (hcomp k k.isLt e (Nat.le_of_lt_succ e.isLt))⟩

/-- If `f` has a circuit with `s` gates, one circuit of size `s * (d + 1) ^ 2 + 1` with
homogeneous gate values computes all the components of `f` of degrees at most `d`. -/
theorem exists_homogeneous_circuit {f : MvPolynomial V R} {s : ℕ}
    (hf : Computes f s) (d : ℕ) :
    ∃ c : Circuit V R (s * (d + 1) ^ 2 + 1), (∀ k, ∃ j, (c.val k).IsHomogeneous j) ∧
      ∀ i : Fin (d + 1), ∃ k, c.val k = homogeneousComponent i f := by
  obtain ⟨c, o, rfl⟩ := computes_iff.mp hf
  obtain ⟨c', hhom, hcomp⟩ := c.exists_homogeneous_circuit d
  exact ⟨c', hhom, hcomp o⟩

end TauCeti
