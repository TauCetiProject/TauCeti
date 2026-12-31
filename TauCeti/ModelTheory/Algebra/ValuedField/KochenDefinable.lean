/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.Algebra.Ring.Basic
public import Mathlib.ModelTheory.Algebra.Ring.FreeCommRing
public import TauCeti.RingTheory.Valuation.PValuation.FormallyPadic

/-!
# The valuation ring of an unramified p-valuation is existentially definable

Let `0 < f` and let `V` be a henselian p-valuation of type `(1, f)` on `K` (so `p` is prime and
`K` has characteristic `0`). By `TauCeti.range_kochenOperator_eq` the valuation ring `V` is the
image of the Kochen operator
`γ(h) = p⁻¹ * ((h ^ q - h) - (h ^ q - h)⁻¹)⁻¹` with `q = p ^ f`. Eliminating the inverses gives
the polynomial relation `p * x * ((h ^ q - h) ^ 2 - 1) = h ^ q - h`
(`TauCeti.kochenOperator_eq_iff`). Consequently `x ∈ V` holds exactly when there exists `h` with
this relation: the valuation ring is defined by the parameter-free existential ring-language
formula `kochenValuationFormula p f`.

## Main definitions

* `TauCeti.kochenValuationFormula`: the existential `Language.ring`-formula
  `∃ h, p * x * ((h ^ q - h) ^ 2 - 1) = h ^ q - h`, `q = p ^ f`, in the free variable `x`.

## Main results

* `TauCeti.kochenValuationFormula_realize`: the formula holds at `x` exactly when there is `h`
  with `p * x * ((h ^ q - h) ^ 2 - 1) = h ^ q - h`.
* `TauCeti.isDefinable₁_valuationSubring`: for a henselian p-valuation of type `(1, f)`, the
  valuation ring is definable over the empty set in `Language.ring`, by `kochenValuationFormula`.

## References

* A. Prestel and P. Roquette, *Formally p-adic Fields*, Lecture Notes in Mathematics 1050,
  Springer, 1984, Theorem 6.15 (p.115).
* S. Kochen, *Integer valued rational functions over the p-adic numbers: a p-adic analogue of the
  theory of real fields*, Proc. Sympos. Pure Math. 12 (1969), 57–73.
-/

public section

open FirstOrder FirstOrder.Language FirstOrder.Ring

namespace TauCeti

/-- The parameter-free existential formula in `Language.ring` defining the valuation ring of a
henselian p-valuation of type `(1, f)` in the free variable `x`:
`∃ h, p * x * ((h ^ q - h) ^ 2 - 1) = h ^ q - h`, where `q = p ^ f`. -/
noncomputable def kochenValuationFormula (p f : ℕ) : Language.ring.Formula (Fin 1) :=
  let x : FreeCommRing (Fin 1 ⊕ Unit) := FreeCommRing.of (Sum.inl 0)
  let h : FreeCommRing (Fin 1 ⊕ Unit) := FreeCommRing.of (Sum.inr ())
  let y : FreeCommRing (Fin 1 ⊕ Unit) := h ^ (p ^ f) - h
  (Term.equal (termOfFreeCommRing ((p : FreeCommRing _) * x * (y ^ 2 - 1)))
    (termOfFreeCommRing y)).iExs Unit

@[simp]
theorem kochenValuationFormula_realize {K : Type*} [CommRing K] [Ring.CompatibleRing K]
    (p f : ℕ) (v : Fin 1 → K) :
    (kochenValuationFormula p f).Realize v ↔
      ∃ h : K, (p : K) * v 0 * ((h ^ (p ^ f) - h) ^ 2 - 1) = h ^ (p ^ f) - h := by
  rw [kochenValuationFormula, Formula.realize_iExs]
  simp only [Formula.realize_equal, realize_termOfFreeCommRing, Sum.elim_inl, Sum.elim_inr,
    FreeCommRing.lift_of, map_mul, map_sub, map_pow, map_one, map_natCast]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i (), ?_⟩
    simpa using hi
  · rintro ⟨h, hh⟩
    refine ⟨fun _ => h, ?_⟩
    simpa using hh

/-- **Definability of the valuation ring** (Prestel–Roquette, Theorem 6.15). Let `0 < f` and let
`V` be a henselian p-valuation of type `(1, f)` on `K`, so `p` is prime and `K` has characteristic
`0`. Then `V` is definable over the empty set in the language of rings by the existential formula
`kochenValuationFormula p f`. -/
theorem isDefinable₁_valuationSubring {K : Type*} [Field K]
    [Ring.CompatibleRing K] {p f : ℕ} (hf : 0 < f)
    (V : ValuationSubring K) [HenselianLocalRing V] (hV : IsPValuationOfType p 1 f V) :
    (∅ : Set K).Definable₁ Language.ring (V.toSubring : Set K) := by
  rw [Set.Definable₁, Set.empty_definable_iff]
  refine ⟨kochenValuationFormula p f, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq]
  rw [kochenValuationFormula_realize]
  rw [SetLike.mem_coe, V.mem_toSubring (v 0)]
  have : CharZero K := (let ⟨_, hd⟩ := hV.exists_isPValuation; hd.charZero)
  have hp := hV.prime
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hrange := range_kochenOperator_eq (p := p) (K := K) (f := f) hf V hV
  have hrange_mem : ∀ x : K, x ∈ Set.range (kochenOperator (p : K) 1 (p ^ f)) ↔ x ∈ V := by
    intro x
    rw [hrange]
    exact V.mem_toSubring x
  have hmem := ((isPValuationOfType_iff_forall_kochenOperator_mem (p := p) (e := 1) (f := f)
    hp hf).mp hV).2
  constructor
  · intro hv
    obtain ⟨h, hγ⟩ := (hrange_mem (v 0)).mpr hv
    refine ⟨h, ?_⟩
    exact (kochenOperator_eq_iff hp0 (hmem h).1).mp hγ
  · rintro ⟨h, heq⟩
    have hγ : kochenOperator (p : K) 1 (p ^ f) h = v 0 :=
      (kochenOperator_eq_iff hp0 (hmem h).1).mpr heq
    exact (hrange_mem (v 0)).mp ⟨h, hγ⟩

end TauCeti
