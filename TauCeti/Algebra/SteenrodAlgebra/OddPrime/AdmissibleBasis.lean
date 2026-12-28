/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Basic
public import TauCeti.Algebra.SteenrodAlgebra.Admissible.Bockstein
public import TauCeti.Algebra.SteenrodAlgebra.OddPrime.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Algebra.BigOperators.Group.List.Filter
import TauCeti.Algebra.HopfAlgebra.Milnor.ReducedPower
import TauCeti.Algebra.SteenrodAlgebra.OddPrime.MilnorExterior
import TauCeti.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The admissible basis of the Steenrod algebra at an odd prime

Let `p` be an odd prime and let `A` be the Steenrod algebra at `p`, defined by the generators `β`
and `P^i`, the relations `β² = 0` and `P^0 = 1`, and the Adem relations. This file proves the
theorem of Cartan and Serre that the admissible products

`β^ε₀ P^i₁ β^ε₁ ⋯ P^iₖ β^εₖ`, with `εⱼ ∈ {0, 1}`, `iⱼ > 0` and `iⱼ ≥ p iⱼ₊₁ + εⱼ` for `j ≥ 1`,

form a basis of `A` over `𝔽_p`.

## The proof

The Adem relations rewrite a product as a sum of admissible ones. This is an induction on
`i₁ + ⋯ + iₖ`: for an admissible product `x = P^j β^ε ⋯`, the Adem relations express `P^i x` for
`i < p j` and `P^i β x` for `i ≤ p j` by products in which the reduced power next to the rest of `x`
has an exponent `c < j`, except that `β P^(p j) x` occurs in the second one for `i = p j`, and this
is admissible.

For the independence, let `A` act on `E ⊗ B`, where `E = Λ(Q₀, Q₁, …)` is the exterior algebra on
Milnor's primitive elements and `B` is the dual of the Milnor Hopf algebra `𝔽_p[ξ₁, ξ₂, …]`
(`TauCeti.MilnorExterior.tensorAction`). An admissible product takes `1 ⊗ 1` to

`± Q_{s₁} ⋯ Q_{sₘ} ⊗ P^j₁ ⋯ P^jₖ` + terms `Q_{t₁} ⋯ Q_{tᵣ} ⊗ y` with `∑ t < ∑ s`,

where `s` and `j` are the sequences `TauCeti.primitiveIndices` (with `0` in front if `ε₀ = 1`) and
`TauCeti.reducedPowerIndices`. Products with different sets `s` are therefore independent of each
other, and those with the same set `s` are distinguished by the products `P^j₁ ⋯ P^jₖ`, which are
admissible and hence independent (`TauCeti.MilnorHopfAlgebra.linearIndependent_prod_reducedPower`).

## Main definitions

* `TauCeti.OddPrimeSteenrodAlgebra.bocksteinProd`: the product `β^ε₀ P^i₁ β^ε₁ ⋯ P^iₖ β^εₖ`.
* `TauCeti.OddPrimeSteenrodAlgebra.admissibleBasis`: the Serre–Cartan basis.

## Main results

* `TauCeti.OddPrimeSteenrodAlgebra.span_bocksteinProd`: the admissible products span.
* `TauCeti.OddPrimeSteenrodAlgebra.linearIndependent_bocksteinProd`: they are linearly independent.

## References

* H. Cartan, *Sur l'itération des opérations de Steenrod*, Comment. Math. Helv. 29 (1955), 40–58.
* J. Milnor, *The Steenrod algebra and its dual*, Ann. of Math. (2) 67 (1958), 150–171.
* N. E. Steenrod and D. B. A. Epstein, *Cohomology operations*, Annals of Mathematics Studies 50,
  Princeton University Press (1962), Chapter VI.
-/

public section

open Finset
open scoped TensorProduct

namespace TauCeti

variable {p : ℕ}

namespace OddPrimeSteenrodAlgebra

/-! ### Products of reduced powers and Bocksteins -/

/-- The product `β^ε₀ P^i₁ β^ε₁ ⋯ P^iₖ β^εₖ` in the Steenrod algebra at an odd prime, for `ε₀` and
the list `(i₁, ε₁), …, (iₖ, εₖ)`. -/
noncomputable def bocksteinProd (e : Fin 2) (l : List (ℕ × Fin 2)) : OddPrimeSteenrodAlgebra p :=
  bockstein ^ (e : ℕ) * (l.map fun x ↦ reducedPower x.1 * bockstein ^ (x.2 : ℕ)).prod

/-- The definition of the products `β^ε₀ P^i₁ β^ε₁ ⋯ P^iₖ β^εₖ`. -/
theorem bocksteinProd_def (e : Fin 2) (l : List (ℕ × Fin 2)) :
    (bocksteinProd e l : OddPrimeSteenrodAlgebra p) =
      bockstein ^ (e : ℕ) * (l.map fun x ↦ reducedPower x.1 * bockstein ^ (x.2 : ℕ)).prod := (rfl)

@[simp]
theorem bocksteinProd_nil (e : Fin 2) :
    bocksteinProd e [] = (bockstein ^ (e : ℕ) : OddPrimeSteenrodAlgebra p) := by
  simp [bocksteinProd]

/-- `P^i β^ε ⋯` is the product of `P^i` and `β^ε ⋯`. -/
theorem bocksteinProd_zero_cons (x : ℕ × Fin 2) (l : List (ℕ × Fin 2)) :
    (bocksteinProd 0 (x :: l) : OddPrimeSteenrodAlgebra p) =
      reducedPower x.1 * bocksteinProd x.2 l := by
  simp [bocksteinProd, mul_assoc]

/-- Multiplication by `β` adds a Bockstein at the left end of a product, and gives zero if there is
one already. -/
theorem bockstein_mul_bocksteinProd (e : Fin 2) (l : List (ℕ × Fin 2)) :
    (bockstein * bocksteinProd e l : OddPrimeSteenrodAlgebra p) =
      if e = 0 then bocksteinProd 1 l else 0 := by
  fin_cases e <;> simp [bocksteinProd, ← mul_assoc]

/-! ### Admissible products span -/

/-- The span of the admissible products `β^ε₀ P^i₁ β^ε₁ ⋯ P^iₖ β^εₖ` with `i₁ + ⋯ + iₖ = d`. -/
private noncomputable def admissibleSpan (p d : ℕ) :
    Submodule (ZMod p) (OddPrimeSteenrodAlgebra p) :=
  Submodule.span (ZMod p) {x | ∃ e l, IsAdmissibleBocksteinSequence p l ∧ (l.map Prod.fst).sum = d ∧
    bocksteinProd e l = x}

private theorem bocksteinProd_mem_admissibleSpan {e : Fin 2} {l : List (ℕ × Fin 2)} {d : ℕ}
    (hl : IsAdmissibleBocksteinSequence p l) (hd : (l.map Prod.fst).sum = d) :
    bocksteinProd e l ∈ admissibleSpan p d :=
  Submodule.subset_span ⟨e, l, hl, hd, rfl⟩

private theorem mul_mem_of_forall {d : ℕ} {a : OddPrimeSteenrodAlgebra p}
    {W : Submodule (ZMod p) (OddPrimeSteenrodAlgebra p)}
    (h : ∀ e l, IsAdmissibleBocksteinSequence p l → (l.map Prod.fst).sum = d →
      a * bocksteinProd e l ∈ W) {x : OddPrimeSteenrodAlgebra p} (hx : x ∈ admissibleSpan p d) :
    a * x ∈ W := by
  have : admissibleSpan p d ≤ W.comap (LinearMap.mulLeft (ZMod p) a) :=
    Submodule.span_le.2 (by rintro _ ⟨e, l, hl, hd, rfl⟩; exact h e l hl hd)
  exact this hx

private theorem bockstein_mul_mem {d : ℕ} {x : OddPrimeSteenrodAlgebra p}
    (hx : x ∈ admissibleSpan p d) : bockstein * x ∈ admissibleSpan p d :=
  mul_mem_of_forall (fun e l hl hd ↦ by
    rw [bockstein_mul_bocksteinProd]
    split_ifs
    exacts [bocksteinProd_mem_admissibleSpan hl hd, zero_mem _]) hx

/-- The products `P^(k - c) P^c β^ε ⋯` and `P^(k - c) β P^c β^ε ⋯` which occur on the right hand
side of the Adem relations are sums of admissible products if every `P^i` maps sums of admissible
products of smaller degree to sums of admissible products. -/
private theorem reducedPower_mul_mul_bocksteinProd_mem {n : ℕ}
    (H : ∀ n' < n, ∀ (i : ℕ), ∀ x ∈ admissibleSpan p n',
      reducedPower i * x ∈ admissibleSpan p (i + n'))
    {j c k : ℕ} {e : Fin 2} {l : List (ℕ × Fin 2)} (hl : IsAdmissibleBocksteinSequence p l)
    (hn : j + (l.map Prod.fst).sum = n) (hj : j ≠ 0) (hc : c < j) :
    reducedPower (k + j - c) * (reducedPower c * bocksteinProd e l) ∈ admissibleSpan p (k + n) ∧
      reducedPower (k + j - c) * (bockstein * (reducedPower c * bocksteinProd e l)) ∈
        admissibleSpan p (k + n) := by
  have h := H _ (by lia) c _ (bocksteinProd_mem_admissibleSpan (e := e) hl rfl)
  have e : k + j - c + (c + (l.map Prod.fst).sum) = k + n := by lia
  exact ⟨e ▸ H _ (by lia) _ _ h, e ▸ H _ (by lia) _ _ (bockstein_mul_mem h)⟩

/-- The induction step for `P^i P^j β^ε ⋯` with `i < p j`. -/
private theorem reducedPower_mul_bocksteinProd_zero_mem {n : ℕ}
    (H : ∀ n' < n, ∀ (i : ℕ), ∀ x ∈ admissibleSpan p n',
      reducedPower i * x ∈ admissibleSpan p (i + n'))
    {i : ℕ} {x : ℕ × Fin 2} {l : List (ℕ × Fin 2)}
    (hl : IsAdmissibleBocksteinSequence p (x :: l)) (hn : ((x :: l).map Prod.fst).sum = n)
    (hi : i < p * x.1) :
    reducedPower i * bocksteinProd 0 (x :: l) ∈ admissibleSpan p (i + n) := by
  obtain ⟨hj, -, hl⟩ := isAdmissibleBocksteinSequence_cons.1 hl
  rw [bocksteinProd_zero_cons, ← mul_assoc, reducedPower_mul_reducedPower hi, sum_mul]
  refine Submodule.sum_mem _ fun c hc ↦ ?_
  rw [smul_mul_assoc, mul_assoc]
  exact zsmul_mem (reducedPower_mul_mul_bocksteinProd_mem H hl (by simpa using hn) hj
    ((Nat.lt_succ_iff.1 (mem_range.1 hc)).trans_lt (Nat.div_lt_of_lt_mul hi))).1 _

/-- The induction step for `P^(i + 1) β P^j β^ε ⋯` with `i + 1 ≤ p j`. -/
private theorem reducedPower_mul_bocksteinProd_one_mem {n : ℕ}
    (H : ∀ n' < n, ∀ (i : ℕ), ∀ x ∈ admissibleSpan p n',
      reducedPower i * x ∈ admissibleSpan p (i + n'))
    {i : ℕ} {x : ℕ × Fin 2} {l : List (ℕ × Fin 2)}
    (hl : IsAdmissibleBocksteinSequence p (x :: l)) (hn : ((x :: l).map Prod.fst).sum = n)
    (hi : i < p * x.1) :
    reducedPower (i + 1) * bocksteinProd 1 (x :: l) ∈ admissibleSpan p (i + 1 + n) := by
  obtain ⟨hj, -, hl'⟩ := isAdmissibleBocksteinSequence_cons.1 hl
  have hp : 0 < p := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hi
  have hb := bockstein_mul_bocksteinProd (p := p) 0 (x :: l)
  rw [ite_eq_left rfl, bocksteinProd_zero_cons] at hb
  have hmem {c : ℕ} (hc : c < x.1) :=
    reducedPower_mul_mul_bocksteinProd_mem H (k := i + 1) (e := x.2) hl' (by simpa using hn) hj hc
  rw [← hb, ← mul_assoc, ← mul_assoc, reducedPower_succ_mul_bockstein_mul_reducedPower hi, add_mul,
    sum_mul, sum_mul]
  refine add_mem (Submodule.sum_mem _ fun c hc ↦ ?_) (Submodule.sum_mem _ fun c hc ↦ ?_) <;>
    rw [smul_mul_assoc, mul_assoc, mul_assoc] <;> refine zsmul_mem ?_ _
  · refine bockstein_mul_mem ?_
    obtain hcj | hcj := lt_or_ge c x.1
    · exact (hmem hcj).1
    · -- The term with `c = j`, which occurs for `i + 1 = p * j`, is admissible.
      have hc' : p * c ≤ i + 1 := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hp).1 (Nat.lt_succ_iff.1 (mem_range.1 hc))
      obtain rfl : c = x.1 := le_antisymm (Nat.le_of_mul_le_mul_left (c := p) (by lia) hp) hcj
      rw [Nat.add_sub_cancel, ← bocksteinProd_zero_cons, ← bocksteinProd_zero_cons (i + 1, 0)]
      exact bocksteinProd_mem_admissibleSpan
        (isAdmissibleBocksteinSequence_cons.2 ⟨by simp, by simpa using hc', hl⟩) (by simp [← hn])
  · exact (hmem ((Nat.lt_succ_iff.1 (mem_range.1 hc)).trans_lt (Nat.div_lt_of_lt_mul hi))).2

/-- A reduced power maps admissible products to sums of admissible products. -/
private theorem reducedPower_mul_mem (n : ℕ) : ∀ (i : ℕ), ∀ x ∈ admissibleSpan p n,
    reducedPower i * x ∈ admissibleSpan p (i + n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    refine fun i x hx ↦ mul_mem_of_forall (fun e l hl hln ↦ ?_) hx
    by_cases hi : i = 0
    · simpa [hi] using bocksteinProd_mem_admissibleSpan hl hln
    by_cases hil : p * (l.headD 0).1 + e ≤ i
    · rw [← bocksteinProd_zero_cons (i, e)]
      exact bocksteinProd_mem_admissibleSpan (isAdmissibleBocksteinSequence_cons.2 ⟨hi, hil, hl⟩)
        (by simp [hln])
    cases l with
    | nil =>
      simp at hil
      lia
    | cons y l =>
      revert e
      refine Fin.forall_fin_two.2 ⟨fun hil ↦ ?_, fun hil ↦ ?_⟩
      · exact reducedPower_mul_bocksteinProd_zero_mem ih hl hln (by simpa using hil)
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hi
        exact reducedPower_mul_bocksteinProd_one_mem ih hl hln (by simpa using hil)

/-- **The admissible products span the Steenrod algebra at an odd prime.** -/
theorem span_bocksteinProd :
    Submodule.span (ZMod p) (Set.range fun x : {x : Fin 2 × List (ℕ × Fin 2) //
      IsAdmissibleBocksteinSequence p x.2} ↦ bocksteinProd x.val.1 x.val.2) =
        (⊤ : Submodule (ZMod p) (OddPrimeSteenrodAlgebra p)) := by
  set U := Submodule.span (ZMod p) (Set.range fun x : {x : Fin 2 × List (ℕ × Fin 2) //
    IsAdmissibleBocksteinSequence p x.2} ↦
      (bocksteinProd x.val.1 x.val.2 : OddPrimeSteenrodAlgebra p))
  have hle (d : ℕ) : admissibleSpan p d ≤ U :=
    Submodule.span_mono (by rintro _ ⟨e, l, hl, -, rfl⟩; exact ⟨⟨(e, l), hl⟩, rfl⟩)
  have hmul (a : OddPrimeSteenrodAlgebra p)
      (ha : ∀ e l, IsAdmissibleBocksteinSequence p l → a * bocksteinProd e l ∈ U) :
      U ≤ U.comap (LinearMap.mulLeft (ZMod p) a) :=
    Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; exact ha _ _ x.property)
  refine Submodule.eq_top_iff'.2 fun a ↦ ?_
  have ha : a ∈ Algebra.adjoin (ZMod p)
      (insert bockstein (Set.range reducedPower) : Set (OddPrimeSteenrodAlgebra p)) := by
    rw [adjoin_insert_bockstein_range_reducedPower]
    exact Algebra.mem_top
  suffices ∀ u ∈ U, a * u ∈ U by
    simpa using this 1 (Submodule.subset_span ⟨⟨(0, []), by simp⟩, by simp⟩)
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    refine fun u hu ↦ hmul a (fun e l hl ↦ ?_) hu
    obtain rfl | ⟨i, rfl⟩ := ha
    · exact hle _ (bockstein_mul_mem (bocksteinProd_mem_admissibleSpan hl rfl))
    · exact hle _ (reducedPower_mul_mem _ i _ (bocksteinProd_mem_admissibleSpan hl rfl))
  | algebraMap r =>
    intro u hu
    rw [← Algebra.smul_def]
    exact U.smul_mem r hu
  | add a b _ _ ha hb => exact fun u hu ↦ by rw [add_mul]; exact add_mem (ha u hu) (hb u hu)
  | mul a b _ _ ha hb => exact fun u hu ↦ by rw [mul_assoc]; exact ha _ (hb u hu)

/-! ### The leading term of the action of an admissible product -/

section LeadingTerm

open MilnorExterior

variable {B : Type*} [Ring B] [Algebra (ZMod p) B]

/-- The span of the elements `Q_{l₁} ⋯ Q_{lᵣ} ⊗ y` with `∑ (lⱼ + m) < n`. -/
private noncomputable def lowerTerms (p : ℕ) (B : Type*) [Ring B] [Algebra (ZMod p) B] (m n : ℕ) :
    Submodule (ZMod p) (MilnorExterior p ⊗[ZMod p] B) :=
  Submodule.span (ZMod p) {z | ∃ (L : List ℕ) (y : B), (L.map (· + m)).sum < n ∧
    (L.map (primitive p)).prod ⊗ₜ y = z}

private theorem tmul_mem_lowerTerms {m n : ℕ} {L : List ℕ} (h : (L.map (· + m)).sum < n) (y : B) :
    (L.map (primitive p)).prod ⊗ₜ y ∈ lowerTerms p B m n :=
  Submodule.subset_span ⟨L, y, h, rfl⟩

private theorem lowerTerms_mono {m n n' : ℕ} (h : n ≤ n') :
    lowerTerms p B m n ≤ lowerTerms p B m n' :=
  Submodule.span_mono (by rintro _ ⟨L, y, hL, rfl⟩; exact ⟨L, y, hL.trans_le h, rfl⟩)

private theorem primitive_mul_mem_lowerTerms (k : ℕ) {m n : ℕ} {z : MilnorExterior p ⊗[ZMod p] B}
    (hz : z ∈ lowerTerms p B m n) :
    (LinearMap.mulLeft (ZMod p) (primitive p k)).rTensor B z ∈ lowerTerms p B m (k + m + n) := by
  refine (Submodule.span_le (p := (lowerTerms p B m (k + m + n)).comap
    ((LinearMap.mulLeft (ZMod p) (primitive p k)).rTensor B))).2 ?_ hz
  rintro _ ⟨L, y, hL, rfl⟩
  simpa using tmul_mem_lowerTerms (p := p) (L := k :: L) (m := m) (n := k + m + n)
    (by simpa using hL) y

private theorem sum_map_add_one_map_add (L : List ℕ) (m : ℕ) :
    ((L.map (· + 1)).map (· + m)).sum = (L.map (· + (m + 1))).sum := by
  simp only [List.map_map, Function.comp_def, add_assoc, add_comm 1]

/-- Modulo lower terms, `P^i` maps `Q_{l₁} ⋯ Q_{lᵣ} ⊗ y` to `Q_{l₁ + 1} ⋯ Q_{lᵣ + 1} ⊗ T_j y` with
`j = i - ∑ p ^ lⱼ`, or to zero if `i < ∑ p ^ lⱼ`. -/
private theorem tensorReducedPower_tmul_sub_mem_lowerTerms (T : ℕ → B) (m i : ℕ) (L : List ℕ)
    (y : B) :
    tensorReducedPower T i ((L.map (primitive p)).prod ⊗ₜ y) -
      (if (L.map (p ^ ·)).sum ≤ i then
        ((L.map (· + 1)).map (primitive p)).prod ⊗ₜ[ZMod p] (T (i - (L.map (p ^ ·)).sum) * y)
        else 0) ∈ lowerTerms p B m (L.map (· + (m + 1))).sum := by
  induction L generalizing i with
  | nil =>
    convert zero_mem (lowerTerms p B m _)
    rw [List.map_nil, List.prod_nil, tensorReducedPower_tmul,
      sum_eq_single_of_mem (0, i) (by simp) fun ij hij h ↦ ?_]
    · simp
    · have : ij.1 ≠ 0 := fun h' ↦ h (Prod.ext h' (by simpa [h'] using hij))
      simp [this]
  | cons k L ih =>
    have hmul (x : MilnorExterior p) (y : B) (k : ℕ) : (primitive p k * x) ⊗ₜ[ZMod p] y =
      (LinearMap.mulLeft (ZMod p) (primitive p k)).rTensor B (x ⊗ₜ y) := by simp
    -- The first term of the commutation relation, with `Qₖ` unchanged, is lower.
    have h₁ : tensorReducedPower T i ((L.map (primitive p)).prod ⊗ₜ y) ∈
        lowerTerms p B m ((L.map (· + (m + 1))).sum + 1) := by
      rw [← sub_add_cancel (tensorReducedPower T i _)]
      refine add_mem (lowerTerms_mono (Nat.le_succ _) (ih i)) ?_
      split_ifs
      · exact tmul_mem_lowerTerms (by rw [sum_map_add_one_map_add]; exact Nat.lt_succ_self _) _
      · exact zero_mem _
    replace h₁ := primitive_mul_mem_lowerTerms k h₁
    rw [List.map_cons (f := primitive p), List.prod_cons, hmul, tensorReducedPower_primitive_mul,
      add_sub_assoc]
    have e : k + m + ((L.map (· + (m + 1))).sum + 1) = ((k :: L).map (· + (m + 1))).sum := by
      simp
      lia
    refine add_mem (e ▸ h₁) ?_
    have e' : k + 1 + m + (L.map (· + (m + 1))).sum = ((k :: L).map (· + (m + 1))).sum := by
      simp
      lia
    by_cases hk : p ^ k ≤ i
    · have h₂ := primitive_mul_mem_lowerTerms (k + 1) (ih (i - p ^ k))
      rw [e', map_sub] at h₂
      convert h₂ using 2
      · rw [ite_eq_left hk]
      · have : (L.map (p ^ ·)).sum ≤ i - p ^ k ↔ ((k :: L).map (p ^ ·)).sum ≤ i := by
          simp
          lia
        simp only [this]
        split_ifs <;> simp [Nat.sub_sub]
    · rw [ite_eq_right hk, ite_eq_right (by simp; lia), sub_zero]
      exact zero_mem _

/-- The reduced powers preserve lower terms, up to a shift of the index `m`. -/
private theorem tensorReducedPower_mem_lowerTerms (T : ℕ → B) (i : ℕ) {m n : ℕ}
    {z : MilnorExterior p ⊗[ZMod p] B} (hz : z ∈ lowerTerms p B (m + 1) n) :
    tensorReducedPower T i z ∈ lowerTerms p B m n := by
  refine (Submodule.span_le (p := (lowerTerms p B m n).comap (tensorReducedPower T i))).2 ?_ hz
  rintro _ ⟨L, y, hL, rfl⟩
  simp only [Submodule.comap_coe, Set.mem_preimage, SetLike.mem_coe]
  rw [← sub_add_cancel (tensorReducedPower T i _)]
  refine add_mem (lowerTerms_mono hL.le (tensorReducedPower_tmul_sub_mem_lowerTerms T m i L y)) ?_
  split_ifs
  · exact tmul_mem_lowerTerms (by rwa [sum_map_add_one_map_add]) _
  · exact zero_mem _

/-- The coordinate at `s` in `Λ(Q₀, Q₁, …)` vanishes on the terms lower than `s`. -/
private theorem repr_eq_zero_of_mem_lowerTerms {n : ℕ} {s : Finset ℕ} (hs : n ≤ ∑ i ∈ s, i)
    {z : MilnorExterior p ⊗[ZMod p] B} (hz : z ∈ lowerTerms p B 0 n) :
    TensorProduct.equivFinsuppOfBasisLeft (MilnorExterior.basis p) z s = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (FunLike.evalLinearMap (ZMod p) (Finset ℕ →₀ B) s ∘ₗ
    (TensorProduct.equivFinsuppOfBasisLeft (MilnorExterior.basis p)).toLinearMap))).2 ?_ hz
  rintro _ ⟨L, y, hL, rfl⟩
  obtain ⟨u, hu⟩ := exists_prod_primitive_eq_smul_basis (p := p) L
  simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, FunLike.evalLinearMap_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, hu]
  split_ifs with hnd
  · have : L.toFinset ≠ s := by
      rintro rfl
      rw [List.sum_toFinset _ hnd] at hs
      simp at hL hs
      lia
    simp [this]
  · simp

variable [Fact p.Prime] {T : ℕ → B} (hT₀ : T 0 = 1) (hT : IsAdemFamily p fun i j ↦ T i * T j)

/-- Modulo lower terms, an admissible product `β^ε P^i₁ β^ε₁ ⋯ P^iₖ β^εₖ` maps `1 ⊗ 1` to
`Q_{s₁} ⋯ Q_{sₘ} ⊗ T_{j₁} ⋯ T_{jₖ}`, where `s` and `j` are given by `primitiveIndices` and
`reducedPowerIndices`. -/
private theorem tensorAction_bocksteinProd_sub_mem_lowerTerms (m : ℕ) (e : Fin 2)
    {l : List (ℕ × Fin 2)} (hl : IsAdmissibleBocksteinSequence p l) :
    tensorAction hT₀ hT (bocksteinProd e l) (1 ⊗ₜ 1) -
      ((List.replicate e 0 ++ primitiveIndices l).map (primitive p)).prod ⊗ₜ[ZMod p]
        ((reducedPowerIndices p l).map T).prod ∈
      lowerTerms p B m ((List.replicate e 0 ++ primitiveIndices l).map (· + m)).sum := by
  induction l generalizing e m with
  | nil =>
    convert zero_mem (lowerTerms p B m _)
    simp
  | cons x l ih =>
    have h₀ : tensorAction hT₀ hT (bocksteinProd 0 (x :: l)) (1 ⊗ₜ 1) -
        ((primitiveIndices (x :: l)).map (primitive p)).prod ⊗ₜ[ZMod p]
          ((reducedPowerIndices p (x :: l)).map T).prod ∈
        lowerTerms p B m ((primitiveIndices (x :: l)).map (· + m)).sum := by
      have h₁ := tensorReducedPower_mem_lowerTerms T x.1
        (ih (m + 1) x.2 (isAdmissibleBocksteinSequence_cons.1 hl).2.2)
      have h₂ := tensorReducedPower_tmul_sub_mem_lowerTerms (p := p) T m x.1
        (List.replicate x.2 0 ++ primitiveIndices l) ((reducedPowerIndices p l).map T).prod
      rw [map_sub] at h₁
      rw [ite_eq_left hl.sum_map_pow_replicate_append_primitiveIndices_le] at h₂
      simpa only [bocksteinProd_zero_cons, map_mul, tensorAction_reducedPower, mul_apply_eq_comp,
        reducedPowerIndices_cons, List.map_cons, List.prod_cons, primitiveIndices_cons,
        sum_map_add_one_map_add, sub_add_sub_cancel] using add_mem h₁ h₂
    revert e
    refine Fin.forall_fin_two.2 ⟨by simpa using h₀, ?_⟩
    have h := bockstein_mul_bocksteinProd (p := p) 0 (x :: l)
    rw [ite_eq_left rfl] at h
    rw [← h]
    simpa using primitive_mul_mem_lowerTerms 0 h₀

/-- The coordinate at `s` in `Λ(Q₀, Q₁, …)` of the image of `1 ⊗ 1` under an admissible product
vanishes unless `s` is the set of the indices of its leading term, where it is
`± T_{j₁} ⋯ T_{jₖ}`, or the sum over `s` is smaller than the sum over that set. -/
private theorem exists_repr_tensorAction_bocksteinProd (e : Fin 2) {l : List (ℕ × Fin 2)}
    (hl : IsAdmissibleBocksteinSequence p l) {s : Finset ℕ}
    (hs : ¬ ∑ i ∈ s, i < ∑ i ∈ (List.replicate e 0 ++ primitiveIndices l).toFinset, i) :
    ∃ u : ℤˣ, TensorProduct.equivFinsuppOfBasisLeft (MilnorExterior.basis p)
      (tensorAction hT₀ hT (bocksteinProd e l) (1 ⊗ₜ 1)) s =
        if s = (List.replicate e 0 ++ primitiveIndices l).toFinset then
          u • ((reducedPowerIndices p l).map T).prod else 0 := by
  have hnd : (List.replicate e 0 ++ primitiveIndices l).Nodup :=
    (pairwise_replicate_append_primitiveIndices e l).imp ne_of_lt
  obtain ⟨u, hu⟩ := exists_prod_primitive_eq_smul_basis (p := p)
    (List.replicate e 0 ++ primitiveIndices l)
  refine ⟨u, ?_⟩
  rw [not_lt, List.sum_toFinset _ hnd] at hs
  have h := repr_eq_zero_of_mem_lowerTerms (s := s) (by simpa using hs)
    (tensorAction_bocksteinProd_sub_mem_lowerTerms hT₀ hT 0 e hl)
  rw [map_sub, sub_apply, sub_eq_zero] at h
  rw [h, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, hu, ite_eq_left hnd]
  simp only [map_zsmul_unit, Module.Basis.repr_self, smul_apply, Finsupp.single_apply,
    eq_comm (a := s)]
  split_ifs <;> simp

end LeadingTerm

/-! ### The basis -/

/-- The index sets `s` of the products `Q_{s₁} ⋯ Q_{sₘ}`, ranked by the sum of their elements. This
is a structure because `Finset ℕ` already has an order, by inclusion. -/
private structure RankedIndexSet where
  /-- The underlying finite set. -/
  toFinset : Finset ℕ

private instance : Preorder RankedIndexSet := .lift fun s ↦ ∑ i ∈ s.toFinset, i

private theorem RankedIndexSet.lt_iff {s t : RankedIndexSet} :
    s < t ↔ ∑ i ∈ s.toFinset, i < ∑ i ∈ t.toFinset, i := .rfl

/-- **The admissible products are linearly independent.** -/
theorem linearIndependent_bocksteinProd [Fact p.Prime] :
    LinearIndependent (ZMod p) fun x : {x : Fin 2 × List (ℕ × Fin 2) //
      IsAdmissibleBocksteinSequence p x.2} ↦
        (bocksteinProd x.val.1 x.val.2 : OddPrimeSteenrodAlgebra p) := by
  have hT₀ := MilnorHopfAlgebra.reducedPower_zero (R := ZMod p) (p := p)
  have hT := MilnorHopfAlgebra.isAdemFamily_reducedPower_mul_reducedPower p
  let κ (x : {x : Fin 2 × List (ℕ × Fin 2) // IsAdmissibleBocksteinSequence p x.2}) :
      RankedIndexSet := ⟨(List.replicate x.val.1 0 ++ primitiveIndices x.val.2).toFinset⟩
  -- The coordinate at `s` in the exterior algebra of the image of `1 ⊗ 1`.
  let f (s : RankedIndexSet) :=
    FunLike.evalLinearMap (ZMod p) (Finset ℕ →₀ _) s.toFinset ∘ₗ
      (TensorProduct.equivFinsuppOfBasisLeft (MilnorExterior.basis p)).toLinearMap ∘ₗ
        LinearMap.applyₗ (1 ⊗ₜ 1) ∘ₗ (MilnorExterior.tensorAction hT₀ hT).toLinearMap
  have hf (s : RankedIndexSet) (x) (hs : ¬ s < κ x) : ∃ u : ℤˣ,
      f s (bocksteinProd x.val.1 x.val.2) = if s.toFinset = (κ x).toFinset then u •
        ((reducedPowerIndices p x.val.2).map (MilnorHopfAlgebra.reducedPower (ZMod p) p)).prod
        else 0 := by
    simpa [f, κ] using exists_repr_tensorAction_bocksteinProd hT₀ hT x.val.1 x.property
      (RankedIndexSet.lt_iff.not.1 hs)
  refine .of_linearIndepOn_of_not_lt f κ (fun s x hx hs ↦ ?_) fun s ↦ ?_
  · obtain ⟨u, hu⟩ := hf s x hs
    rw [hu, ite_eq_right fun h ↦ hx (congrArg RankedIndexSet.mk h.symm)]
  · choose u hu using fun x : {x | κ x = s} ↦ hf s x (by rw [x.property]; exact lt_irrefl _)
    have hinj : Function.Injective fun x : {x | κ x = s} ↦
        (⟨_, x.val.property.isAdmissibleSequence_filter_reducedPowerIndices⟩ :
          {l // IsAdmissibleSequence p l}) := by
      intro x y hxy
      have hκ : κ x = κ y := x.property.trans y.property.symm
      simp only [κ, RankedIndexSet.mk.injEq, Finset.ext_iff, List.mem_toFinset] at hκ
      obtain ⟨h₁, h₂⟩ := x.val.property.eq_and_eq_of_indices_eq (NeZero.ne p) y.val.property
        ((pairwise_replicate_append_primitiveIndices _ _).eq_of_mem_iff
          (pairwise_replicate_append_primitiveIndices _ _) hκ) (congrArg Subtype.val hxy)
      exact Subtype.ext (Subtype.ext (Prod.ext h₁ h₂))
    rw [LinearIndepOn]
    convert ((MilnorHopfAlgebra.linearIndependent_prod_reducedPower (ZMod p) p).comp _
      hinj).group_smul u using 1
    funext x
    rw [hu, ite_eq_left (congrArg _ x.property.symm), Pi.smul_apply', Function.comp_apply,
      List.prod_map_filter_of_ne (p := (· ≠ 0)) fun i _ h hi ↦ h (hi ▸ hT₀)]

/-- **The Serre–Cartan basis** of the Steenrod algebra at an odd prime `p`: the products
`β^ε₀ P^i₁ β^ε₁ ⋯ P^iₖ β^εₖ` with `iⱼ > 0` and `iⱼ ≥ p iⱼ₊₁ + εⱼ` for `j ≥ 1`. -/
noncomputable def admissibleBasis (p : ℕ) [Fact p.Prime] :
    Module.Basis {x : Fin 2 × List (ℕ × Fin 2) // IsAdmissibleBocksteinSequence p x.2} (ZMod p)
      (OddPrimeSteenrodAlgebra p) :=
  .mk linearIndependent_bocksteinProd span_bocksteinProd.ge

@[simp]
theorem admissibleBasis_apply [Fact p.Prime]
    (x : {x : Fin 2 × List (ℕ × Fin 2) // IsAdmissibleBocksteinSequence p x.2}) :
    admissibleBasis p x = bocksteinProd x.val.1 x.val.2 := by
  simp [admissibleBasis]

end OddPrimeSteenrodAlgebra

end TauCeti
