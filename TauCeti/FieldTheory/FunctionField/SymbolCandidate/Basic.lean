/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.TameValue
public import TauCeti.RingTheory.MilnorK.Residue

/-!
# Symbol candidates and their tame values

A **symbol candidate** over a field `K` is a finitely supported function `α : Kˣ × Kˣ →₀ ℤ`, read
as the formal sum `∑ n_{(f, g)} {f, g}` of symbols. Explicit elements of `K₂` of a curve are given
as such sums of symbols in `K₂` of its function field whose tame values vanish at every place;
the candidate is the finite data, before any relation of `K₂` is imposed, on which that condition
is checked one place at a time.

The class of `α` in `K₂(K)`, taken to be the degree-two Milnor K-group `K₂ᴹ(K)`
(`TauCeti.MilnorK.degree K 2`), is `SymbolCandidate.toK2 α = ∑ n_{(f, g)} {f, g}`; every element
of `K₂ᴹ(K)` arises this way. The tame value of `α` at a place `P` is
`SymbolCandidate.tame P α = ∏ tameValue P f g ^ n_{(f, g)}`, multiplicative in `α`. It is the
residue at `P` of the class of `α`: the residue map `Valuation.milnorResidue` of the valuation of
`P` sends `toK2 α` to `{tame P α}` in `K₁ᴹ` of the residue field.

The candidate carrier comes before the Steinberg quotient: for `r + s = 1` the candidate
`single (r, s) 1` is nonzero, while its class in `K₂ᴹ(K)` is zero and its tame value is one at
every place.

## Main definitions

* `TauCeti.SymbolCandidate K`: finite formal integer combinations of symbols `{f, g}`.
* `TauCeti.SymbolCandidate.tame P α`: the tame value of `α` at a place `P`.
* `TauCeti.SymbolCandidate.toK2 α`: the class of `α` in `K₂ᴹ(K)`.

## Main results

* `TauCeti.SymbolCandidate.tame_add`, `TauCeti.SymbolCandidate.tame_zsmul`,
  `TauCeti.SymbolCandidate.tame_sum`: the tame value is a homomorphism of the candidate.
* `TauCeti.SymbolCandidate.tame_of_forall_ord_eq_zero`: the tame value is one at a place where
  every function in the candidate has order zero.
* `TauCeti.SymbolCandidate.toK2_single_of_add_eq_one`,
  `TauCeti.SymbolCandidate.toK2_single_one_sub`: Steinberg candidates have zero class.
* `TauCeti.SymbolCandidate.toK2_surjective`: every element of `K₂ᴹ(K)` is the class of a candidate.
* `TauCeti.SymbolCandidate.map_milnorResidue_toK2`: the residue of the class of `α` at `P` is the
  tame value of `α` at `P`; in particular it vanishes exactly when that tame value is one
  (`TauCeti.SymbolCandidate.milnorResidue_toK2_eq_zero_iff`).
* `TauCeti.Place.map_milnorSpecialization_ofUnit`,
  `TauCeti.Place.map_milnorSpecialization_map_algebraMap`: the specialization at a place sends a
  unit to its residue and restricts to constants as the map to the residue field.
* `TauCeti.Place.injective_milnorK_map_algebraMap`: at a place of degree one the constants map
  injectively into the Milnor K-theory of the residue field.

## References

* T. Dokchitser, R. de Jeu and D. Zagier, *Numerical verification of Beilinson's conjecture for
  K₂ of hyperelliptic curves*, (3.1) and §4.
-/

public section

namespace TauCeti

/-- A **symbol candidate** over a field `K`: a finite formal integer combination
`∑ n_{(f, g)} {f, g}` of symbols of units of `K`, recorded as the finitely supported function
`(f, g) ↦ n_{(f, g)}`. No relation of `K₂` is imposed; the class in `K₂ᴹ(K)` is
`TauCeti.SymbolCandidate.toK2`. -/
abbrev SymbolCandidate (K : Type*) [Field K] := (Kˣ × Kˣ) →₀ ℤ

namespace SymbolCandidate

open MilnorK

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-! ### The tame value of a candidate -/

section Tame

variable (P : Place k K)

/-- The **tame value** of a symbol candidate `α = ∑ n_{(f, g)} {f, g}` at a place `P`: the product
`∏ tameValue P f g ^ n_{(f, g)}` in the units of the residue field of `P`. -/
noncomputable def tame (α : SymbolCandidate K) : P.ResidueFieldˣ :=
  α.prod fun fg n ↦ P.tameValue fg.1 fg.2 ^ n

theorem tame_def (α : SymbolCandidate K) :
    tame P α = α.prod fun fg n ↦ P.tameValue fg.1 fg.2 ^ n :=
  (rfl)

/-- The zero candidate has tame value one. -/
@[simp]
theorem tame_zero : tame P (0 : SymbolCandidate K) = 1 :=
  Finsupp.prod_zero_index

/-- The tame value of `n {f, g}` is `tameValue P f g ^ n`. -/
@[simp]
theorem tame_single (f g : Kˣ) (n : ℤ) :
    tame P (Finsupp.single (f, g) n) = P.tameValue f g ^ n :=
  Finsupp.prod_single_index (zpow_zero _)

/-- The tame value of a sum of candidates is the product of their tame values. -/
@[simp]
theorem tame_add (α β : SymbolCandidate K) : tame P (α + β) = tame P α * tame P β :=
  Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) fun _ ↦ zpow_add _

/-- The tame value at `P`, as an additive homomorphism to the units of the residue field. -/
private noncomputable def tameAddHom : SymbolCandidate K →+ Additive P.ResidueFieldˣ where
  toFun α := .ofMul (tame P α)
  map_zero' := by simp
  map_add' α β := by simp [tame_add]

/-- Negating a candidate inverts its tame value. -/
@[simp]
theorem tame_neg (α : SymbolCandidate K) : tame P (-α) = (tame P α)⁻¹ :=
  congrArg Additive.toMul (map_neg (tameAddHom P) α)

/-- The tame value of a difference of candidates is the quotient of their tame values. -/
@[simp]
theorem tame_sub (α β : SymbolCandidate K) : tame P (α - β) = tame P α / tame P β :=
  congrArg Additive.toMul (map_sub (tameAddHom P) α β)

/-- The tame value of an integer multiple of a candidate is the corresponding power. -/
@[simp]
theorem tame_zsmul (n : ℤ) (α : SymbolCandidate K) : tame P (n • α) = tame P α ^ n :=
  congrArg Additive.toMul (map_zsmul (tameAddHom P) n α)

/-- The tame value of a finite sum of candidates is the product of their tame values. -/
@[simp]
theorem tame_sum {ι : Type*} (s : Finset ι) (α : ι → SymbolCandidate K) :
    tame P (∑ i ∈ s, α i) = ∏ i ∈ s, tame P (α i) :=
  congrArg Additive.toMul (map_sum (tameAddHom P) α s)

/-- **A candidate has tame value one at a place where all its functions have order zero.** -/
theorem tame_of_forall_ord_eq_zero {α : SymbolCandidate K}
    (h : ∀ fg ∈ α.support, P.ord (fg.1 : K) = 0 ∧ P.ord (fg.2 : K) = 0) : tame P α = 1 :=
  Finset.prod_eq_one fun fg hfg ↦ by
    dsimp only
    rw [P.tameValue_of_ord_eq_zero (h fg hfg).1 (h fg hfg).2, one_zpow]

end Tame

/-! ### The class in `K₂` -/

/-- The **class** `∑ n_{(f, g)} {f, g}` of a symbol candidate in the degree-two Milnor K-group
`K₂ᴹ(K)`, which is `K₂(K)` by Matsumoto's theorem. -/
noncomputable def toK2 : SymbolCandidate K →+ MilnorK.degree K 2 :=
  Finsupp.liftAddHom fun fg ↦
    zmultiplesHom _ ⟨symbol [fg.1, fg.2], symbol_mem_degree [fg.1, fg.2]⟩

/-- The class of `n {f, g}` is `n • ({f} * {g})`. -/
@[simp]
theorem coe_toK2_single (f g : Kˣ) (n : ℤ) :
    (toK2 (Finsupp.single (f, g) n) : MilnorK K) = n • (ofUnit f * ofUnit g) := by
  simp [toK2, symbol_cons]

/-- **The Steinberg relation**: a candidate supported on a pair `(r, s)` with `r + s = 1` has
class zero in `K₂ᴹ(K)`, although it is a nonzero candidate as soon as its coefficient is. -/
theorem toK2_single_of_add_eq_one {r s : Kˣ} (h : (r : K) + s = 1) (n : ℤ) :
    toK2 (Finsupp.single (r, s) n) = 0 := by
  ext
  simp [ofUnit_mul_ofUnit_of_add_eq_one h]

/-- **The Steinberg relation** for `f ≠ 0, 1`: a candidate supported on the pair `(f, 1 - f)` has
class zero in `K₂ᴹ(K)`. -/
theorem toK2_single_one_sub {f : Kˣ} (hf : (f : K) ≠ 1) (n : ℤ) :
    toK2 (Finsupp.single (f, Units.mk0 (1 - f) (sub_ne_zero.2 hf.symm)) n) = 0 :=
  toK2_single_of_add_eq_one (by simp) n

/-- **Every element of `K₂ᴹ(K)` is the class of a symbol candidate.** -/
theorem toK2_surjective : Function.Surjective (toK2 (K := K)) := by
  rintro ⟨x, hx⟩
  obtain ⟨α, -, hα⟩ := surjOn_degree_of_symbol_mem_image
    ((MilnorK.degree K 2).subtype.toAddMonoidHom.comp toK2) (A := ⊤) (fun l hl ↦ by
      obtain ⟨f, g, rfl⟩ := List.length_eq_two.1 hl
      exact ⟨Finsupp.single (f, g) 1, trivial, by simp [symbol_cons]⟩) hx
  exact ⟨α, Subtype.ext hα⟩

/-- **The residue of the class of a candidate is its tame value.** For a place `P` and `t` of
order one at `P`, the residue map `∂_P : K₂ᴹ(K) → K₁ᴹ(K_P)` of Milnor K-theory sends the class of
`α` to `{tame P α}`. The residue does not depend on `t`
(`Valuation.milnorResidue_eq_milnorResidue`). -/
theorem map_milnorResidue_toK2 (P : Place k K) {t : Kˣ} (ht : P.ord (t : K) = 1)
    (α : SymbolCandidate K) :
    MilnorK.map (P.residueFieldEquivValuationSubring.symm : _ →+* P.ResidueField)
      (P.valuation.milnorResidue t (by rwa [Place.ord_valuation]) (toK2 α)) =
      ofUnit (tame P α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add α β hα hβ => rw [map_add, Submodule.coe_add, map_add, map_add, hα, hβ, tame_add, ofUnit_mul]
  | single fg n =>
    rw [coe_toK2_single, map_zsmul, map_zsmul, Valuation.milnorResidue_ofUnit_mul_ofUnit,
      map_ofUnit, tame_single, ofUnit_zpow]
    -- the two sides differ only in the route by which `residueFieldEquivValuationSubring.symm`
    -- is coerced to a monoid homomorphism
    congr 2
    ext
    simp [P.tameValue_def]

/-- **The residue of the class of a candidate vanishes exactly where its tame value is one.** For
a place `P` and `t` of order one at `P`, the residue `∂_P : K₂ᴹ(K) → K₁ᴹ(K_P)` kills the class of
`α` if and only if `tame P α = 1`. -/
theorem milnorResidue_toK2_eq_zero_iff (P : Place k K) {t : Kˣ} (ht : P.ord (t : K) = 1)
    (α : SymbolCandidate K) :
    P.valuation.milnorResidue t (by rwa [Place.ord_valuation]) (toK2 α) = 0 ↔ tame P α = 1 := by
  rw [← ofUnit_eq_zero, ← map_milnorResidue_toK2 P ht α]
  refine ⟨fun h ↦ by rw [h, map_zero], fun h ↦ ?_⟩
  -- `MilnorK.map` along the identification of the two residue fields is undone by its inverse
  simpa [RingEquiv.comp_symm] using
    congrArg (MilnorK.map P.residueFieldEquivValuationSubring.toRingHom) h

end SymbolCandidate

/-! ### The specialization at a place -/

namespace Place

open MilnorK

variable {k K : Type*} [Field k] [Field K] [Algebra k K] (P : Place k K)

/-- **The specialization of a unit is its residue.** For `t` of order one at `P`, the
specialization `λ_t : K_*ᴹ(K) → K_*ᴹ(K_P)` sends `{f}` to `{f(P)}` when `f` has order zero. -/
theorem map_milnorSpecialization_ofUnit {t : Kˣ} (ht : P.ord (t : K) = 1) {f : Kˣ}
    (hf : P.ord (f : K) = 0) :
    MilnorK.map (P.residueFieldEquivValuationSubring.symm : _ →+* P.ResidueField)
      (P.valuation.milnorSpecialization t (by rwa [Place.ord_valuation]) (ofUnit f)) =
        ofUnit (P.residueUnit f hf) := by
  rw [Valuation.milnorSpecialization_ofUnit, map_ofUnit,
    P.valuation.unitPartResidue_of_ord_eq_zero t _ (by rwa [Place.ord_valuation]),
    P.residueUnit_eq_map_unitGroupToResidueFieldUnits hf]
  -- the two sides differ only in the route by which `residueFieldEquivValuationSubring.symm`
  -- is coerced to a monoid homomorphism
  congr 1

/-- **The specialization at a place restricts to constants as the map to the residue field.** -/
theorem map_milnorSpecialization_map_algebraMap {t : Kˣ} (ht : P.ord (t : K) = 1)
    (x : MilnorK k) :
    MilnorK.map (P.residueFieldEquivValuationSubring.symm : _ →+* P.ResidueField)
      (P.valuation.milnorSpecialization t (by rwa [Place.ord_valuation])
        (MilnorK.map (algebraMap k K) x)) = MilnorK.map (algebraMap k P.ResidueField) x := by
  suffices H : ((MilnorK.map (P.residueFieldEquivValuationSubring.symm : _ →+* P.ResidueField)).comp
      (P.valuation.milnorSpecialization t (by rwa [Place.ord_valuation]))).comp
        (MilnorK.map (algebraMap k K)) = MilnorK.map (algebraMap k P.ResidueField) from
    RingHom.congr_fun H x
  refine MilnorK.ringHom_ext fun c ↦ ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, map_ofUnit, map_ofUnit,
    P.map_milnorSpecialization_ofUnit ht (by simp), P.residueUnit_map_algebraMap]

/-- At a place of degree one the constants map injectively into the Milnor K-theory of the
residue field, which is then `k` itself. -/
theorem injective_milnorK_map_algebraMap (hP : P.degree = 1) :
    Function.Injective (MilnorK.map (algebraMap k P.ResidueField)) := by
  refine Function.LeftInverse.injective (g := MilnorK.map
    ((P.residueFieldEquivOfDegreeEqOne hP).symm : P.ResidueField →+* k)) fun x ↦ ?_
  rw [map_map]
  convert RingHom.congr_fun MilnorK.map_id x
  ext c
  rw [RingHom.comp_apply, ← P.residueFieldEquivOfDegreeEqOne_apply hP]
  exact (P.residueFieldEquivOfDegreeEqOne hP).symm_apply_apply c

end Place

end TauCeti
