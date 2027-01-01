/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Algebra.ValuedField.Theory
public import Mathlib.ModelTheory.Algebra.Ring.FreeCommRing
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# The first-order theory of henselian valued fields

A valued field `(K, V)` is henselian when its valuation ring `V` is a henselian local ring
(`HenselianLocalRing V`): every monic polynomial `f ∈ V[X]` with a simple root modulo the
maximal ideal, that is, an `a₀ ∈ V` with `f(a₀) ∈ 𝔪` and `f'(a₀)` a unit, has a root `a ∈ V`
with `a - a₀ ∈ 𝔪`. For a fixed degree `n` this is a single first-order sentence in the language
`valLang` of valued fields, `TauCeti.henselSentence n`: it quantifies over the `n` lower
coefficients of `f` and over `a₀`, all relativized to `V`, where `x ∈ V` is written `1 ∣ x`, an
element `x` of `V` lies in `𝔪` exactly when `¬ x ∣ 1`, and it is a unit exactly when `x ∣ 1`.

`TauCeti.Theory.henselianValuedField` is the theory of valued fields together with all of these
sentences. Its models are exactly the henselian valued fields.

## Main definitions

* `TauCeti.henselSentence n`: Hensel's lemma for monic polynomials of degree `n` over the
  valuation ring, as a `valLang`-sentence.
* `TauCeti.Theory.henselianValuedField`: the theory of henselian valued fields.

## Main results

* `ValuationSubring.realize_henselSentence`: in a field with valuation subring `V`,
  `henselSentence n` holds exactly when Hensel's lemma holds in `V` for monic polynomials of
  degree `n`.
* `ValuationSubring.model_henselianValuedField_iff`: a field with valuation subring `V` is a model
  of `Theory.henselianValuedField` exactly when `V` is a henselian local ring.
* `TauCeti.model_henselianValuedField_iff`, `TauCeti.henselianLocalRing_valuationSubringOfModel`:
  the same for an abstract model of the theory of valued fields and the valuation subring
  `TauCeti.valuationSubringOfModel` recovered from it.
* `FirstOrder.Language.ElementarilyEquivalent.henselianLocalRing`: a valued field elementarily
  equivalent to a henselian valued field is henselian.

Because henselianity is axiomatized, it passes to every model of the complete theory of a
henselian valued field, for instance to its saturated elementary extensions; the
Ax–Kochen–Ershov principle compares henselian valued fields through such extensions.

## References

* L. van den Dries, *Lectures on the model theory of valued fields*, in *Model Theory in Algebra,
  Analysis and Arithmetic*, Lecture Notes in Math. 2111, Springer, 2014. Henselian local rings
  are its Definition 1.6 and the language `L_val` its Definition 3.26.
-/

public section

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure FirstOrder.Ring Polynomial
open IsLocalRing

namespace TauCeti

section Polynomial

variable {R : Type*} [CommRing R]

/-- The monic polynomial `X ^ n + ∑ i < n, c i * X ^ i` with lower coefficients `c`. -/
private noncomputable def monicOfCoeffs {n : ℕ} (c : Fin n → R) : R[X] :=
  X ^ n + ∑ i : Fin n, C (c i) * X ^ (i : ℕ)

private theorem monic_monicOfCoeffs {n : ℕ} (c : Fin n → R) : (monicOfCoeffs c).Monic :=
  monic_X_pow_add (degree_sum_fin_lt c)

private theorem natDegree_monicOfCoeffs [Nontrivial R] {n : ℕ} (c : Fin n → R) :
    (monicOfCoeffs c).natDegree = n := by
  rw [monicOfCoeffs, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt c

private theorem map_monicOfCoeffs {S : Type*} [CommRing S] (φ : R →+* S) {n : ℕ}
    (c : Fin n → R) : (monicOfCoeffs c).map φ = monicOfCoeffs (φ ∘ c) := by
  simp [monicOfCoeffs, Polynomial.map_sum]

/-- A monic polynomial of degree `n` is `monicOfCoeffs` of its lower coefficients. -/
private theorem monicOfCoeffs_coeff {f : R[X]} (hf : f.Monic) :
    monicOfCoeffs (fun i : Fin f.natDegree ↦ f.coeff i) = f := by
  rw [monicOfCoeffs, Fin.sum_univ_eq_sum_range (fun i ↦ C (f.coeff i) * X ^ i)]
  exact hf.as_sum.symm

end Polynomial

/-- The generic monic polynomial of degree `n`, over the free commutative ring on `n + 1`
variables, whose lower coefficients are the first `n` variables. The last variable is reserved
for the point at which it is evaluated. -/
private noncomputable def henselPoly (n : ℕ) : (FreeCommRing (Fin (n + 1)))[X] :=
  monicOfCoeffs (FreeCommRing.of ∘ Fin.castSucc)

private theorem lift_eval_henselPoly {R : Type*} [CommRing R] {n : ℕ} (d : Fin (n + 1) → R) :
    FreeCommRing.lift d ((henselPoly n).eval (FreeCommRing.of (Fin.last n))) =
      (monicOfCoeffs (d ∘ Fin.castSucc)).eval (d (Fin.last n)) := by
  rw [← eval_map_apply, henselPoly, map_monicOfCoeffs, FreeCommRing.lift_of]
  congr 2
  ext i
  simp

private theorem lift_eval_derivative_henselPoly {R : Type*} [CommRing R] {n : ℕ}
    (d : Fin (n + 1) → R) :
    FreeCommRing.lift d ((henselPoly n).derivative.eval (FreeCommRing.of (Fin.last n))) =
      (monicOfCoeffs (d ∘ Fin.castSucc)).derivative.eval (d (Fin.last n)) := by
  rw [← eval_map_apply, ← derivative_map, henselPoly, map_monicOfCoeffs, FreeCommRing.lift_of]
  congr 3
  ext i
  simp

/-- The `valLang`-formula `t ∣ 1`. For an element `t` of the valuation ring it says that `t` is a
unit of the valuation ring. -/
private abbrev dvdOne {α : Type*} {m : ℕ} (t : Language.ring.Term (α ⊕ Fin m)) :
    valLang.BoundedFormula α m :=
  valDvd.boundedFormula₂ (LHom.sumInl.onTerm t) (LHom.sumInl.onTerm 1)

/-- The `valLang`-formula `1 ∣ t`, which says that `t` lies in the valuation ring. -/
private abbrev oneDvd {α : Type*} {m : ℕ} (t : Language.ring.Term (α ⊕ Fin m)) :
    valLang.BoundedFormula α m :=
  valDvd.boundedFormula₂ (LHom.sumInl.onTerm 1) (LHom.sumInl.onTerm t)

/-- Hensel's lemma for monic polynomials of degree `n` over the valuation ring, as a
`valLang`-sentence. For all `c₀, …, cₙ₋₁, a₀` in the valuation ring, with
`f = Xⁿ + cₙ₋₁Xⁿ⁻¹ + ⋯ + c₀`: if `f(a₀)` is not a unit and `f'(a₀)` is a unit, then some `a` in
the valuation ring has `f(a) = 0` and `a - a₀` not a unit. -/
noncomputable def henselSentence (n : ℕ) : valLang.Sentence :=
  (BoundedFormula.iInf (fun j : Fin (n + 1) ↦ oneDvd (&j)) ⟹
    ∼(dvdOne ((termOfFreeCommRing
      ((henselPoly n).eval (FreeCommRing.of (Fin.last n)))).relabel Sum.inr)) ⟹
    dvdOne ((termOfFreeCommRing
      ((henselPoly n).derivative.eval (FreeCommRing.of (Fin.last n)))).relabel Sum.inr) ⟹
    ∃' (oneDvd (&(Fin.last (n + 1))) ⊓
      Term.bdEqual (LHom.sumInl.onTerm ((termOfFreeCommRing
          ((henselPoly n).eval (FreeCommRing.of (Fin.last n)))).relabel
          (Sum.inr ∘ Fin.lastCases (Fin.last (n + 1)) (fun i ↦ i.castSucc.castSucc))))
        (LHom.sumInl.onTerm 0) ⊓
      ∼(dvdOne (&(Fin.last (n + 1)) + -&(Fin.last n).castSucc)))).alls

/-- The first-order theory of henselian valued fields: the theory of valued fields together with
Hensel's lemma for monic polynomials of every degree. -/
noncomputable def Theory.henselianValuedField : valLang.Theory :=
  Theory.valuedField ∪ Set.range henselSentence

/-- Hensel's lemma holds in a local ring `R` for monic polynomials of degree `n`. -/
private def HenselOfDegree (R : Type*) [CommRing R] [IsLocalRing R] (n : ℕ) : Prop :=
  ∀ f : R[X], f.Monic → f.natDegree = n → ∀ a₀ : R, f.eval a₀ ∈ maximalIdeal R →
    IsUnit (f.derivative.eval a₀) → ∃ a : R, f.IsRoot a ∧ a - a₀ ∈ maximalIdeal R

private theorem henselianLocalRing_iff_forall_henselOfDegree (R : Type*) [CommRing R]
    [IsLocalRing R] : HenselianLocalRing R ↔ ∀ n, HenselOfDegree R n :=
  ⟨fun h _ f hf _ a₀ h₁ h₂ ↦ h.is_henselian f hf a₀ h₁ h₂,
    fun h ↦ ⟨fun f hf a₀ h₁ h₂ ↦ h _ f hf rfl a₀ h₁ h₂⟩⟩

section Realize

variable {K : Type*} [Field K]

/-- For elements of a valuation subring `V`, the polynomial `monicOfCoeffs` evaluates in `K` as
it does in `V`. -/
private theorem coe_eval_monicOfCoeffs (V : ValuationSubring K) {n : ℕ} (c : Fin n → V) (x : V) :
    (monicOfCoeffs (fun i ↦ (c i : K))).eval (x : K) = ((monicOfCoeffs c).eval x : V) := by
  rw [← V.coe_subtype, ← eval_map_apply, map_monicOfCoeffs, Function.comp_def]

private theorem coe_eval_derivative_monicOfCoeffs (V : ValuationSubring K) {n : ℕ}
    (c : Fin n → V) (x : V) :
    (monicOfCoeffs (fun i ↦ (c i : K))).derivative.eval (x : K) =
      ((monicOfCoeffs c).derivative.eval x : V) := by
  rw [← V.coe_subtype, ← eval_map_apply, ← derivative_map, map_monicOfCoeffs, Function.comp_def]

/-- For an element `u` of a valuation subring `V`, a multiple of `u` by an element of `V` equals
`1` exactly when `u` is a unit of `V`, that is, when `u` is not in the maximal ideal. -/
private theorem exists_mem_mul_eq_one_iff (V : ValuationSubring K) (u : V) :
    (∃ a ∈ V, a * (u : K) = 1) ↔ u ∉ maximalIdeal V := by
  rw [notMem_maximalIdeal, isUnit_iff_exists_inv']
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨⟨a, ha⟩, Subtype.ext h⟩,
    fun ⟨b, hb⟩ ↦ ⟨b, b.property, congrArg Subtype.val hb⟩⟩

variable [valLang.Structure K] [CompatibleRing K]
  [(LHom.sumInl : Language.ring →ᴸ valLang).IsExpansionOn K]

/-- The semantics of `henselSentence n` in a field whose divisibility relation is the one induced
by a valuation subring `V`. -/
private theorem realize_henselSentence_iff_of_relMap (V : ValuationSubring K)
    (hV : ∀ x y : K, RelMap valDvd ![x, y] ↔ ∃ a ∈ V, a * x = y) (n : ℕ) :
    K ⊨ henselSentence n ↔ HenselOfDegree V n := by
  rw [henselSentence, Sentence.Realize, BoundedFormula.realize_alls]
  simp only [BoundedFormula.realize_imp, BoundedFormula.realize_iInf, BoundedFormula.realize_not,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
    BoundedFormula.realize_rel₂, LHom.realize_onTerm, Term.realize_relabel,
    realize_termOfFreeCommRing, Ring.realize_add, Ring.realize_neg, Ring.realize_one,
    Ring.realize_zero, hV]
  simp only [Function.comp_apply, Term.realize_var, Sum.elim_inr, mul_one,
    Fin.snoc_last, Fin.snoc_castSucc, lift_eval_henselPoly, lift_eval_derivative_henselPoly,
    Fin.lastCases_last, Function.comp_def, Fin.lastCases_castSucc, exists_eq_right]
  have hsub (a b : V) : (a : K) + -(b : K) = ((a - b : V) : K) := by
    simp [sub_eq_add_neg]
  constructor
  · intro H f hf hn a₀ h₁ h₂
    subst hn
    obtain ⟨b, ⟨hb, hfb⟩, hba⟩ := H (Fin.snoc (fun i ↦ ((f.coeff i : V) : K)) (a₀ : K))
      (Fin.lastCases (by simp) (by simp))
      (by simpa [coe_eval_monicOfCoeffs, monicOfCoeffs_coeff hf, exists_mem_mul_eq_one_iff])
      (by simpa [coe_eval_derivative_monicOfCoeffs, monicOfCoeffs_coeff hf,
        exists_mem_mul_eq_one_iff, notMem_maximalIdeal])
    lift b to V using hb
    rw [Fin.snoc_last, hsub, exists_mem_mul_eq_one_iff, not_not] at hba
    refine ⟨b, ?_, hba⟩
    simpa [coe_eval_monicOfCoeffs, monicOfCoeffs_coeff hf] using hfb
  · intro H xs hxs h₁ h₂
    lift xs to Fin (n + 1) → V using hxs
    obtain ⟨b, hfb, hba⟩ := H _ (monic_monicOfCoeffs (fun i ↦ xs i.castSucc))
      (natDegree_monicOfCoeffs _) (xs (Fin.last n))
      (by simpa [coe_eval_monicOfCoeffs, exists_mem_mul_eq_one_iff] using h₁)
      (by simpa [coe_eval_derivative_monicOfCoeffs, exists_mem_mul_eq_one_iff,
        notMem_maximalIdeal] using h₂)
    refine ⟨b, ⟨b.property, ?_⟩, ?_⟩
    · simpa [coe_eval_monicOfCoeffs] using hfb
    · rwa [hsub, exists_mem_mul_eq_one_iff, not_not]

/-- Hensel's lemma for monic polynomials of degree `n` holds in the valuation ring recovered from a
model of the theory of valued fields exactly when the model satisfies `henselSentence n`. -/
theorem realize_henselSentence [K ⊨ Theory.valuedField] (n : ℕ) :
    K ⊨ henselSentence n ↔
      ∀ f : (valuationSubringOfModel (K := K))[X], f.Monic → f.natDegree = n →
        ∀ a₀, f.eval a₀ ∈ maximalIdeal _ → IsUnit (f.derivative.eval a₀) →
          ∃ a, f.IsRoot a ∧ a - a₀ ∈ maximalIdeal _ :=
  realize_henselSentence_iff_of_relMap _ relMap_valDvd_iff_exists n

/-- The theory of henselian valued fields contains the theory of valued fields. -/
instance model_valuedField_of_model_henselianValuedField {M : Type*} [valLang.Structure M]
    [M ⊨ Theory.henselianValuedField] : M ⊨ Theory.valuedField :=
  Theory.Model.mono ‹_› Set.subset_union_left

/-- A model of the theory of valued fields is a model of the theory of henselian valued fields
exactly when its recovered valuation subring is a henselian local ring. -/
theorem model_henselianValuedField_iff [K ⊨ Theory.valuedField] :
    K ⊨ Theory.henselianValuedField ↔ HenselianLocalRing (valuationSubringOfModel (K := K)) := by
  rw [Theory.henselianValuedField, Theory.model_union_iff,
    henselianLocalRing_iff_forall_henselOfDegree,
    Theory.model_iff (Set.range henselSentence), Set.forall_mem_range]
  exact (and_iff_right ‹_›).trans (forall_congr' realize_henselSentence)

/-- The valuation subring recovered from a model of the theory of henselian valued fields is a
henselian local ring. -/
instance henselianLocalRing_valuationSubringOfModel [K ⊨ Theory.henselianValuedField] :
    HenselianLocalRing (valuationSubringOfModel (K := K)) :=
  model_henselianValuedField_iff.mp ‹_›

end Realize

end TauCeti

namespace ValuationSubring

open TauCeti

variable {K : Type*} [Field K] (V : ValuationSubring K)

/-- In a field with valuation subring `V`, the sentence `henselSentence n` says that Hensel's lemma
holds in `V` for monic polynomials of degree `n`. -/
theorem realize_henselSentence (n : ℕ) :
    @Sentence.Realize valLang K V.valStructure (henselSentence n) ↔
      ∀ f : V[X], f.Monic → f.natDegree = n → ∀ a₀ : V, f.eval a₀ ∈ maximalIdeal V →
        IsUnit (f.derivative.eval a₀) → ∃ a : V, f.IsRoot a ∧ a - a₀ ∈ maximalIdeal V := by
  let := Ring.compatibleRingOfRing K
  let := V.valStructure
  have := V.valStructure_isExpansionOn
  exact realize_henselSentence_iff_of_relMap V
    (fun x y ↦ V.valStructure_relMap_valDvd_iff_exists ![x, y]) n

/-- A field with valuation subring `V` is a model of the theory of henselian valued fields exactly
when `V` is a henselian local ring. -/
theorem model_henselianValuedField_iff :
    @Theory.Model valLang K V.valStructure Theory.henselianValuedField ↔ HenselianLocalRing V := by
  let := V.valStructure
  rw [Theory.henselianValuedField, Theory.model_union_iff,
    henselianLocalRing_iff_forall_henselOfDegree, Theory.model_iff (Set.range henselSentence),
    Set.forall_mem_range]
  exact (and_iff_right V.model_valuedField).trans (forall_congr' V.realize_henselSentence)

/-- A henselian valued field is a model of the theory of henselian valued fields. -/
instance model_henselianValuedField [HenselianLocalRing V] :
    @Theory.Model valLang K V.valStructure Theory.henselianValuedField :=
  V.model_henselianValuedField_iff.mpr ‹_›

end ValuationSubring

namespace FirstOrder.Language.ElementarilyEquivalent

open TauCeti

/-- A valued field elementarily equivalent to a henselian valued field is henselian. -/
theorem henselianLocalRing {K K' : Type*} [Field K] [Field K'] {V : ValuationSubring K}
    {V' : ValuationSubring K'} [HenselianLocalRing V]
    (h : @ElementarilyEquivalent valLang K K' V.valStructure V'.valStructure) :
    HenselianLocalRing V' := by
  let := V.valStructure
  let := V'.valStructure
  exact V'.model_henselianValuedField_iff.mp h.theory_model

end FirstOrder.Language.ElementarilyEquivalent
