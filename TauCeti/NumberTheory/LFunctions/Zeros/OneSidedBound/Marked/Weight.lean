/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cutoff
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.FrobeniusOrbit
import TauCeti.GroupTheory.OrderOfElement.MarkedFibers

/-!
# Weight balance at conjugate marked places

The primes induced by the cyclotomic labels are pullbacks of the prime at the reference
embedding. At an inert prime of odd reduced signed Frobenius order, the marked fibers and
their conjugates avoid the large cutoff weights. Multiplication by the signed Frobenius
interchanges the two families of fibers for the weight sum.

This applies the balance of `New.Data.IsMarked.sum_placesInducing_eq_sum_placesInducingConj`
in `New/UpperBound/Divisibility/MarkedPrimes.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh/src).
-/

public section

open IsCyclotomicExtension NumberField
open TauCeti.NumberField (complexConjugationAt orderOf_complexConjugationAt)
open scoped NumberField Pointwise

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : NNReal} {x : ℕ} (D : AdmissibleData P C x)

local notation "s" => (22 * D.e)
local notation "E" => P.hostField s
local notation "Φ" => (ZMod (P.q₁ s))ˣ
local notation "red" => ZMod.unitsMap (P.q₀_dvd_q₁ s)
local notation "φ" => MulEquiv.symm (autEquivPow E (P.irreducible_cyclotomic_baseField s))

open Classical in
/-- The sums of a function of the cutoff weight and prime agree over the marked and
conjugate fibers at an inert prime with odd reduced signed Frobenius order. The prime
`Q` is the one at the reference embedding; `w σ` pulls it back along the automorphism
of label `σ`. Each marked prime must be induced by a long-row label in `D.aPlaces`. -/
theorem sum_marked_weight_eq_sum_conj {p : ℕ} (Q : Ideal (𝓞 E)) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (hinert : legendreSym P.d p = -1)
    (hg : Odd (orderOf (red (P.placeOfInt s (-(p : ℤ))))))
    {A : Type*} [AddCommMonoid A] (mark : Finset (Ideal (𝓞 E)))
    (F : ℕ → Ideal (𝓞 E) → A) :
    let v := InfinitePlace.mk (P.hostField s).val.toRingHom
    let hv : v.IsRamified ℚ := InfinitePlace.isRamified_iff.mpr
      ⟨IsTotallyComplex.isComplex _, IsTotallyReal.isReal _⟩
    let c := complexConjugationAt ℚ v hv
    let w : Φ → Ideal (𝓞 E) := fun σ ↦ φ σ⁻¹ • Q
    (∀ l ∈ mark, ∃ τ ∈ D.aPlaces, w τ = l) →
    (∑ σ ∈ Finset.univ.filter (fun σ ↦ w σ ∈ mark), F (D.cutoffWeight σ) (w σ)) =
    ∑ σ ∈ Finset.univ.filter (fun σ ↦ c • w σ ∈ mark), F (D.cutoffWeight σ) (c • w σ) := by
  intro v hv c w hmark
  let g := P.placeOfInt s (-(p : ℤ))
  have hmove (u t : Φ) : φ (u / t) • w u = w t := by
    dsimp only [w]
    rw [← mul_smul, ← map_mul, div_mul_eq_mul_div, mul_inv_cancel, one_div]
  have hpartner (σ : Φ) : w (g * σ) = c • w σ := by
    have h := (P.smul_eq_complexConjugationAt_pow_smul_iff (w (g * σ)) hinert v hv g 1).2
      ⟨1, Nat.ModEq.refl 1, (pow_one g).symm⟩
    have he : w σ = c • w (g * σ) := by
      rw [← hmove (g * σ) σ, mul_div_cancel_right]
      simpa only [pow_one] using h
    have hc₂ : c ^ 2 = 1 := by
      simpa only [c, orderOf_complexConjugationAt] using
        pow_orderOf_eq_one (complexConjugationAt ℚ v hv)
    rw [he, ← mul_smul, ← pow_two, hc₂, one_smul]
  simp only [D.cutoffWeight_def]
  refine (red).sum_marked_weights_eq_sum_conjugate (g := toUnits g) P.units_q₀_neg_one_ne_one
    (by simpa only [val_toUnits_apply] using hg) D.bPlaces_class ?_
    (by simpa only [val_toUnits_apply] using hpartner) D.b (x * D.b / D.x₁) F
  intro l hl
  obtain ⟨τ, hτ, rfl⟩ := hmark l hl
  refine ⟨τ, D.mem_aPlaces.mp hτ, fun σ hσ ↦ ?_⟩
  have h := P.mem_zpowers_placeOfInt_neg_iff (w σ) hinert v hv (σ / τ)
  have hm : σ / τ ∈ Subgroup.zpowers g := h.mpr (by
    rw [hmove]
    exact hσ.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr h.symm))
  obtain ⟨i, hi⟩ := (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr hm
  exact ⟨i, by simpa only [val_toUnits_apply] using div_eq_iff_eq_mul.mp hi.symm⟩

end TauCeti.OneSidedBound.AdmissibleData
