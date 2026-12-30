/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import TauCeti.ModelTheory.Definability.UniformFamily
public import TauCeti.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import TauCeti.RingTheory.Valuation.ResidueCharacteristic

/-!
# Recognizing valuation rings in definable families

A uniform definition of valuation rings may give arbitrary sets at some parameters.
The parameter formula `FirstOrder.Language.Formula.fiberIsProperValuationSubring`
tests whether a unary fibre is a proper valuation subring, in the language of rings alone.
The test uses pairs with product one so it needs no inverse symbol.

If all proper valuation subrings occur, guarding and intersecting the nonempty fibres
defines the elements integral over the integers. In positive characteristic these are
exactly the constants. The sentence `FirstOrder.Language.Formula.existsHalfOutside`
applied to the intersection detects characteristic zero.

This is the filtering step in uniform definitions of the nonarchimedean places of
global fields (R. Rumely, *Undecidability and definability for the theory of global
fields*, Trans. Amer. Math. Soc. **262** (1980), §2, Theorem 1).
-/

public section

namespace FirstOrder.Language.Formula

open FirstOrder.Ring Term

variable {β : Type*} {K : Type*} [Field K] [CompatibleRing K]

private def atTerm (φ : ring.Formula (Unit ⊕ β)) (t : ring.Term (β ⊕ Fin 2)) :
    ring.Formula (β ⊕ Fin 2) :=
  φ.subst (Sum.elim (fun _ ↦ t) (var ∘ Sum.inl))

private theorem realize_atTerm {M : Type*} [ring.Structure M]
    {φ : ring.Formula (Unit ⊕ β)} {t : ring.Term (β ⊕ Fin 2)}
    {b : β → M} {v : Fin 2 → M} :
    (atTerm φ t).Realize (Sum.elim b v) ↔
      (fun _ ↦ t.realize (Sum.elim b v)) ∈ φ.fiber b := by
  rw [atTerm, mem_fiber, Formula.Realize, BoundedFormula.realize_subst, Formula.Realize]
  apply iff_of_eq
  congr 1
  funext i
  cases i <;> simp

/-- Test the subring axioms, the valuation alternative and properness of a unary fibre. -/
noncomputable def fiberIsProperValuationSubring (φ : ring.Formula (Unit ⊕ β)) :
    ring.Formula β :=
  let x : ring.Term (β ⊕ Fin 2) := var (.inr 0)
  let y : ring.Term (β ⊕ Fin 2) := var (.inr 1)
  let p := atTerm φ
  (p 0 ⊓ p 1 ⊓ ((p x ⊓ p y).imp (p (-x) ⊓ p (x + y) ⊓ p (x * y))) ⊓
    (((x * y).equal 1).imp (p x ⊔ p y))).iAlls (Fin 2) ⊓
    ((φ.relabel Sum.swap).iAlls Unit).not

variable {φ : ring.Formula (Unit ⊕ β)} {b : β → K}

/-- The test accepts exactly the fibres of proper valuation subrings. -/
@[simp]
theorem realize_fiberIsProperValuationSubring :
    φ.fiberIsProperValuationSubring.Realize b ↔
      ∃ O : ValuationSubring K, O ≠ ⊤ ∧ φ.fiber b = {x | x () ∈ O} := by
  simp only [fiberIsProperValuationSubring, realize_inf, realize_iAlls, realize_imp,
    realize_atTerm, realize_sup, realize_equal, realize_zero, realize_one, realize_neg,
    realize_add, realize_mul, realize_var, Sum.elim_inr, realize_not, realize_relabel,
    Sum.elim_swap]
  simp only [← mem_fiber]
  constructor
  · rintro ⟨h, hp⟩
    let S : Subring K :=
      { carrier := {x | (fun _ ↦ x) ∈ φ.fiber b}
        zero_mem' := (h 0).1.1.1
        one_mem' := (h 0).1.1.2
        neg_mem' := fun {x} hx ↦ ((h ![x, x]).1.2 ⟨hx, hx⟩).1.1
        add_mem' := fun {x y} hx hy ↦ ((h ![x, y]).1.2 ⟨hx, hy⟩).1.2
        mul_mem' := fun {x y} hx hy ↦ ((h ![x, y]).1.2 ⟨hx, hy⟩).2 }
    let O := ValuationSubring.ofSubring S fun x ↦ by
      by_cases hx : x = 0
      · exact Or.inl (hx.symm ▸ S.zero_mem)
      · exact (h ![x, x⁻¹]).2 (mul_inv_cancel₀ hx)
    have he : φ.fiber b = {x | x () ∈ O} := by
      -- The carrier of O was defined by testing constant tuples.
      ext x
      have hx : (fun _ : Unit ↦ x ()) = x := by ext i; cases i; rfl
      exact iff_of_eq (congrArg (· ∈ φ.fiber b) hx.symm)
    refine ⟨O, ?_, he⟩
    intro ht
    apply hp
    rw [he, ht]
    exact fun _ ↦ trivial
  · rintro ⟨O, hO, he⟩
    rw [he]
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun v ↦ ⟨⟨⟨O.zero_mem, O.one_mem⟩, fun h ↦
      ⟨⟨neg_mem h.1, add_mem h.1 h.2⟩, mul_mem h.1 h.2⟩⟩, ?_⟩, ?_⟩
    · intro h
      rw [← inv_eq_of_mul_eq_one_right h]
      exact O.mem_or_inv_mem _
    · exact fun h ↦ hO (top_unique fun x _ ↦ h (fun _ ↦ x))

/-- If every proper valuation subring occurs, guarding gives precisely this family with
empty failed fibres. There is no condition on the other original fibres. -/
theorem definesFamily_guard_fiberIsProperValuationSubring
    (h : ∀ O : ValuationSubring K, O ≠ ⊤ → ∃ b, φ.fiber b = {x | x () ∈ O}) :
    (φ.guard φ.fiberIsProperValuationSubring).DefinesFamily
      {S | ∃ O : ValuationSubring K, O ≠ ⊤ ∧ S = {x | x () ∈ O}} := by
  let P : Set (Unit → K) → Prop := fun S ↦
    ∃ O : ValuationSubring K, O ≠ ⊤ ∧ S = {x | x () ∈ O}
  have he : {S ∈ Set.range φ.fiber | P S} = {S | P S} := by
    ext S
    refine ⟨And.right, fun hs ↦ ⟨?_, hs⟩⟩
    obtain ⟨O, hO, rfl⟩ := hs
    exact h O hO
  exact he ▸ (φ.definesFamily_range_fiber.guard (P := P)
    (G := φ.fiberIsProperValuationSubring) fun _ ↦ realize_fiberIsProperValuationSubring)

variable [Finite β]
  (hf : φ.DefinesFamily {S | ∃ O : ValuationSubring K, O ≠ ⊤ ∧ S = {x | x () ∈ O}})

include hf in
/-- Intersecting the accepted fibres defines the integral closure of the integers, hence
the ring of integers in a number field. -/
theorem DefinesFamily.realize_interFibers_iff_isIntegral
    {x : Unit → K} :
    φ.interFibers.Realize x ↔ IsIntegral ℤ (x ()) := by
  have he := hf.setOfPred_realize_interFibers_of_empty_notMem (by
    rintro ⟨O, _, he⟩
    have hz : (0 : Unit → K) ∈ ({x | x () ∈ O} : Set (Unit → K)) := O.zero_mem
    rw [← he] at hz
    exact hz)
  have hm := Set.ext_iff.mp he x
  rw [Set.mem_ofPred_eq, Set.mem_sInter] at hm
  rw [hm, ValuationSubring.isIntegral_iff_forall_algebraMap_mem]
  constructor
  · intro hx O _
    by_cases hO : O = ⊤
    · simp [hO]
    exact hx _ ⟨O, hO, rfl⟩
  · rintro hx _ ⟨O, _, rfl⟩
    exact hx O fun a ↦ by simp

include hf in
/-- In positive characteristic the same intersection defines the constant field. -/
theorem DefinesFamily.realize_interFibers_iff_mem_algebraicClosure
    (hc : ringChar K ≠ 0) {x : Unit → K} :
    φ.interFibers.Realize x ↔
      x () ∈ algebraicClosure (⊥ : Subfield K) K := by
  rw [hf.realize_interFibers_iff_isIntegral]
  refine ⟨fun hx ↦ mem_algebraicClosure_iff.mpr (hx.tower_top.isAlgebraic), ?_⟩
  intro hx
  exact ValuationSubring.isIntegral_iff_forall_algebraMap_mem.mpr fun O _ ↦
    (O.ringChar_residueField_eq_iff_algebraicClosure_subset.mp
      (O.ringChar_residueField_of_ringChar_ne_zero hc)) hx

/-- The sentence asserting that there is a solution of `x + x = 1` outside the set
defined by a unary formula. -/
noncomputable def existsHalfOutside (ψ : ring.Formula Unit) : ring.Sentence :=
  let x : ring.Term Unit := var ()
  ((((x + x).equal 1) ⊓ ψ.not).relabel Sum.inr).iExs Unit

@[simp]
theorem realize_existsHalfOutside {R : Type*} [Add R] [Mul R] [Neg R] [One R] [Zero R]
    [CompatibleRing R] {ψ : ring.Formula Unit} :
    ψ.existsHalfOutside.Realize R ↔ ∃ x : Unit → R, x () + x () = 1 ∧ ¬ψ.Realize x := by
  simp [existsHalfOutside, Sentence.Realize]

include hf in
/-- The intersection of all proper valuation subrings omits a half exactly in
characteristic zero. Thus a uniform family of these rings gives a single sentence
separating number fields from global function fields. -/
theorem DefinesFamily.realize_existsHalfOutside_interFibers_iff :
    φ.interFibers.existsHalfOutside.Realize K ↔ CharZero K := by
  rw [realize_existsHalfOutside]
  constructor
  · rintro ⟨x, hx, hn⟩
    rw [← CharP.ringChar_zero_iff_CharZero]
    by_contra hc
    apply hn
    rw [hf.realize_interFibers_iff_mem_algebraicClosure hc]
    rw [← two_mul] at hx
    rw [← inv_eq_of_mul_eq_one_right hx]
    exact inv_mem (by simp)
  · intro h
    refine ⟨fun _ ↦ ((1 / 2 : ℚ) : K), by norm_num, ?_⟩
    rw [hf.realize_interFibers_iff_isIntegral, isIntegral_ratCast_iff,
      IsIntegrallyClosed.isIntegral_iff]
    rintro ⟨z, hz⟩
    rw [eq_intCast, eq_div_iff (by norm_num)] at hz
    have hz' : z * 2 = 1 := by exact_mod_cast hz
    omega

end FirstOrder.Language.Formula
