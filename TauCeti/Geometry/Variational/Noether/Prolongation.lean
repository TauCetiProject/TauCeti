/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
public import TauCeti.RingTheory.Derivation.MultivariateLeibniz
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Sub.Prod
import TauCeti.Algebra.BigOperators.Pi

/-!
# Prolonged rows of a first-order Noether identity

Split the equations into distinguished components `inl a` (time components in a density
basis) and the remaining `inr b`. The derivative of `inl a` in direction `t` occurs with
coefficient `-1`. The other first derivatives hit only `inr b`. All undifferentiated
terms, including connection terms mixing the distinguished components, are allowed.

At derivative cutoff `q`, each dependent slot corresponds to exactly one differentiated
identity, including its component label. The row `correction` records the full Leibniz
expansion apart from the leading minus sign. Its coefficient jets can live in a smaller
ring than the differential algebra, since a finite jet stage need not be closed under
total derivatives.

## References

G. Barnich, F. Brandt and M. Henneaux, *Local BRST cohomology in gauge theories*,
Phys. Rep. 338 (2000), [§5.1.3, equations (5.10)–(5.13)](https://arxiv.org/abs/hep-th/0002245),
split the prolonged equations into independent and dependent components. Here the
finite-order matrices and their inverses are constructed over a coefficient ring.
-/

public section

open Finset

noncomputable section

namespace TauCeti.Noether

/-- Coefficients of a first-order identity in solved principal form. -/
@[ext]
structure Coefficients (ι γ δ S : Type*) where
  /-- Coefficients of derivatives of the remaining equations. -/
  first : γ → ι → δ → S
  /-- Coefficients of all undifferentiated equations. -/
  lower : γ → γ ⊕ δ → S

variable {ι γ δ S R A : Type*} [Fintype ι]

section

variable [Fintype γ] [Fintype δ] [CommSemiring R] [CommRing A] [Algebra R A]

/-- The transpose on an equation column. The Noether identity is its vanishing. -/
def transpose (t : ι) (d : ι → Derivation R A A) (c : Coefficients ι γ δ A)
    (E : γ ⊕ δ → A) (a : γ) : A :=
  -d t (E (.inl a)) + ((∑ i, ∑ b, c.first a i b * d i (E (.inr b))) +
    ∑ l, c.lower a l * E l)

theorem transpose_apply (t : ι) (d : ι → Derivation R A A) (c : Coefficients ι γ δ A)
    (E : γ ⊕ δ → A) (a : γ) :
    transpose t d c E a = -d t (E (.inl a)) +
      ((∑ i, ∑ b, c.first a i b * d i (E (.inr b))) + ∑ l, c.lower a l * E l) :=
  (rfl)

end

variable [DecidableEq ι]

/-- Equation components with up to `q` derivatives. -/
abbrev Slot (ι γ δ : Type*) [Fintype ι] [DecidableEq ι] (q : ℕ) :=
  (γ ⊕ δ) × ↥(multiIndicesLE ι q)

/-- Coefficient derivatives in a first-order identity have order strictly below the
equation cutoff. There are no coefficient entries at cutoff zero. -/
abbrev CoefficientIndex (ι : Type*) [Fintype ι] (q : ℕ) :=
  {I : ι → ℕ // ∑ i, I i < q}

/-- Enumerate the coefficient labels by filtering the bounded multi-indices. -/
instance instFintypeCoefficientIndex (ι : Type*) [Fintype ι] [DecidableEq ι] (q : ℕ) :
    Fintype (CoefficientIndex ι q) :=
  Fintype.subtype ((multiIndicesLE ι q).filter fun I ↦ ∑ i, I i < q) fun _ ↦ by
    rw [mem_filter, mem_multiIndicesLE, and_iff_right_iff_imp]
    exact Nat.le_of_lt

variable {q : ℕ} (t : ι)

/-- Keep all remaining equations and all distinguished equations without a time derivative. -/
def Independent (s : Slot ι γ δ q) : Prop :=
  Sum.elim (fun _ ↦ s.2.val t = 0) (fun _ ↦ True) s.1

@[simp] theorem independent_inl (a : γ) (I : ↥(multiIndicesLE ι q)) :
    Independent t (δ := δ) (.inl a, I) ↔ I.val t = 0 :=
  Iff.rfl

@[simp] theorem independent_inr (b : δ) (I : ↥(multiIndicesLE ι q)) :
    Independent t (γ := γ) (.inr b, I) :=
  trivial

/-- Each eliminated equation is indexed by one component and a multi-index of order
strictly below the cutoff. In particular there are no such slots for `q = 0`. -/
theorem not_independent_iff (s : Slot ι γ δ q) :
    ¬Independent t s ↔ ∃ (a : γ) (J : ι → ℕ) (h : ∑ i, J i < q),
      s = (.inl a, raiseIndex t J h) := by
  constructor
  · rintro hs
    obtain ⟨a | b, I, hI⟩ := s
    · obtain ⟨J, rfl⟩ := Pi.exists_eq_add_single_one
        (Nat.pos_of_ne_zero (mt (independent_inl t a ⟨I, hI⟩ (δ := δ)).mpr hs))
      have hJ : ∑ i, J i < q := by simpa [sum_add_distrib] using mem_multiIndicesLE.mp hI
      exact ⟨a, J, hJ, Prod.ext rfl (Subtype.ext (raiseIndex_val t J hJ).symm)⟩
    · exact (hs (independent_inr t b _)).elim
  · rintro ⟨a, J, h, rfl⟩
    simp

/-- Bijection with the identity labels, retaining the component even at derivative order zero. -/
def dependentEquiv (γ δ : Type*) (q : ℕ) :
    (γ × CoefficientIndex ι q) ≃ {s : Slot ι γ δ q // ¬Independent t s} :=
  Equiv.ofBijective (fun ⟨a, J⟩ ↦
    ⟨(.inl a, raiseIndex t J.val J.property),
      (not_independent_iff t _).mpr ⟨a, J.val, J.property, rfl⟩⟩) (by
      constructor
      · rintro ⟨a, J⟩ ⟨b, K⟩ h
        have he := congrArg Subtype.val h
        -- Expose the two components of the subtype value for product injectivity.
        change (Sum.inl (β := δ) a, raiseIndex t J.val J.property) =
          (Sum.inl b, raiseIndex t K.val K.property) at he
        obtain ⟨hab, hJK⟩ := Prod.mk.inj he
        have hv := congrArg Subtype.val hJK
        rw [raiseIndex_val, raiseIndex_val] at hv
        exact Prod.ext (Sum.inl.inj hab) (Subtype.ext (add_right_cancel hv))
      · rintro ⟨s, hs⟩
        obtain ⟨a, J, h, rfl⟩ := (not_independent_iff t s).mp hs
        exact ⟨(a, ⟨J, h⟩), rfl⟩)

@[simp] theorem dependentEquiv_apply (a : γ) (J : CoefficientIndex ι q) :
    (dependentEquiv t γ δ q (a, J)).val = (.inl a, raiseIndex t J.val J.property) :=
  (rfl)

section

variable [Semiring S]

/-- Projection, extended by zero outside the truncation for unbundled index arithmetic. -/
def entry (q : ℕ) (l : γ ⊕ δ) (I : ι → ℕ) : (Slot ι γ δ q → S) →ₗ[S] S :=
  if h : I ∈ multiIndicesLE ι q then LinearMap.proj (l, ⟨I, h⟩) else 0

theorem entry_apply (v : Slot ι γ δ q → S) (l : γ ⊕ δ) (I : ι → ℕ) :
    entry q l I v = if h : I ∈ multiIndicesLE ι q then v (l, ⟨I, h⟩) else 0 := by
  unfold entry
  split <;> rfl

end

/-- The coefficient index left after assigning derivatives with index `K` to the
equation. Truncated subtraction preserves the strict order bound. -/
def CoefficientIndex.sub (J : CoefficientIndex ι q) (K : ι → ℕ) : CoefficientIndex ι q :=
  ⟨J.val - K, lt_of_le_of_lt (sum_le_sum fun i _ ↦ Nat.sub_le (J.val i) (K i)) J.property⟩

omit [DecidableEq ι] in
@[simp] theorem CoefficientIndex.sub_val (J : CoefficientIndex ι q) (K : ι → ℕ) :
    (J.sub K).val = J.val - K :=
  (rfl)

variable [CommSemiring S] [Fintype γ] [Fintype δ]

/-- Nonleading part of the `J`-th differentiated identity. In the summand with index `K`,
the equation receives `K` derivatives and its coefficient receives `J - K`. -/
def correction (q : ℕ) (C : CoefficientIndex ι q → Coefficients ι γ δ S)
    (a : γ) (J : CoefficientIndex ι q) :
    (Slot ι γ δ q → S) →ₗ[S] S :=
  (∑ i, ∑ b, ∑ K ∈ Iic J.val, multiIndexChoose J.val K •
    ((C (J.sub K)).first a i b • entry q (.inr b) (K + Pi.single i 1))) +
  ∑ l, ∑ K ∈ Iic J.val, multiIndexChoose J.val K • ((C (J.sub K)).lower a l • entry q l K)

theorem correction_apply (C : CoefficientIndex ι q → Coefficients ι γ δ S)
    (a : γ) (J : CoefficientIndex ι q)
    (v : Slot ι γ δ q → S) :
    correction q C a J v = (∑ i, ∑ b, ∑ K ∈ Iic J.val, multiIndexChoose J.val K •
      ((C (J.sub K)).first a i b * entry q (.inr b) (K + Pi.single i 1) v)) +
      ∑ l, ∑ K ∈ Iic J.val, multiIndexChoose J.val K •
        ((C (J.sub K)).lower a l * entry q l K v) := by
  simp only [correction, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]

end TauCeti.Noether
