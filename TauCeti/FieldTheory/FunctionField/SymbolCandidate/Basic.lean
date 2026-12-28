/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.TameValue
public import TauCeti.RingTheory.MilnorK.Grading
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
* `TauCeti.SymbolCandidate.map φ α`: the image `∑ n_{(f, g)} {φ f, φ g}` of `α` under a
  multiplicative map `φ` of fields.
* `TauCeti.SymbolCandidate.tame P α`: the tame value of `α` at a place `P`.
* `TauCeti.SymbolCandidate.toK2 α`: the class of `α` in `K₂ᴹ(K)`.

## Main results

* `TauCeti.SymbolCandidate.tame_add`, `TauCeti.SymbolCandidate.tame_zsmul`,
  `TauCeti.SymbolCandidate.tame_sum`: the tame value is a homomorphism of the candidate.
* `TauCeti.SymbolCandidate.tame_of_forall_ord_eq_zero`: the tame value is one at a place where
  every function in the candidate has order zero.
* `TauCeti.SymbolCandidate.tame_map`: the tame value is invariant under isomorphisms of
  function fields.
* `TauCeti.SymbolCandidate.toK2_single_of_add_eq_one`,
  `TauCeti.SymbolCandidate.toK2_single_one_sub`: Steinberg candidates have zero class.
* `TauCeti.SymbolCandidate.toK2_surjective`: every element of `K₂ᴹ(K)` is the class of a candidate.
* `TauCeti.SymbolCandidate.degreeMap_toK2_single` and `TauCeti.SymbolCandidate.toK2_map`: the class
  of a symbol, and so of a candidate, is natural in the field.
* `TauCeti.SymbolCandidate.map_milnorResidue_toK2`: the residue of the class of `α` at `P` is the
  tame value of `α` at `P`; in particular it vanishes exactly when that tame value is one
  (`TauCeti.SymbolCandidate.milnorResidue_toK2_eq_zero_iff`).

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

/-! ### The image of a candidate under a map of fields -/

section Map

variable {K' K'' : Type*} [Field K'] [Field K'']

/-- The **image** `∑ n_{(f, g)} {φ f, φ g}` of a symbol candidate `∑ n_{(f, g)} {f, g}` under a
multiplicative map `φ` of fields, additive in the candidate. -/
noncomputable def map (φ : K →* K') : SymbolCandidate K →+ SymbolCandidate K' :=
  Finsupp.mapDomain.addMonoidHom (Prod.map (Units.map φ) (Units.map φ))

theorem map_apply (φ : K →* K') (α : SymbolCandidate K) :
    map φ α = α.mapDomain (Prod.map (Units.map φ) (Units.map φ)) :=
  (rfl)

/-- The image of `n {f, g}` is `n {φ f, φ g}`. -/
@[simp]
theorem map_single (φ : K →* K') (f g : Kˣ) (n : ℤ) :
    map φ (Finsupp.single (f, g) n) = Finsupp.single (Units.map φ f, Units.map φ g) n :=
  Finsupp.mapDomain_single

/-- The identity leaves every candidate unchanged. -/
@[simp]
theorem map_id (α : SymbolCandidate K) : map (MonoidHom.id K) α = α := by
  simp [map_apply]

/-- The image under a composite is the image of the image. -/
@[simp]
theorem map_map (ψ : K' →* K'') (φ : K →* K') (α : SymbolCandidate K) :
    map ψ (map φ α) = map (ψ.comp φ) α := by
  rw [map_apply, map_apply, map_apply, ← Finsupp.mapDomain_comp, Prod.map_comp_map, Units.map_comp,
    MonoidHom.coe_comp]

end Map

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

/-- **The tame value of a candidate is invariant under isomorphisms of function fields**: the image
of the candidate under `e` has at the transported place `P.map e` the image of the tame value at
`P`. -/
@[simp]
theorem tame_map {K' : Type*} [Field K'] [Algebra k K'] (e : K ≃ₐ[k] K')
    (α : SymbolCandidate K) :
    tame (P.map e) (map (e : K →* K') α) =
      Units.map (P.residueFieldEquivMap e : P.ResidueField →* (P.map e).ResidueField)
        (tame P α) := by
  rw [tame_def, map_apply, Finsupp.prod_mapDomain_index (fun _ ↦ zpow_zero _) (fun _ ↦ zpow_add _),
    tame_def, map_finsuppProd]
  simp only [Prod.map_fst, Prod.map_snd, Place.tameValue_map, map_zpow]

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

/-- Under the identification of `K₂ᴹ(K)` with the symbol group, the class of `n {f, g}` is `n` times
the symbol `{f, g}`. -/
@[simp]
theorem degreeTwoEquiv_toK2_single (f g : Kˣ) (n : ℤ) :
    degreeTwoEquiv K (toK2 (Finsupp.single (f, g) n)) = n • SymbolGroup.symbol f g := by
  rw [← LinearEquiv.eq_symm_apply]
  ext
  simp

/-- The class of a symbol is multiplicative in the first argument. -/
theorem toK2_single_mul_left (f₁ f₂ g : Kˣ) (n : ℤ) :
    toK2 (Finsupp.single (f₁ * f₂, g) n) =
      toK2 (Finsupp.single (f₁, g) n) + toK2 (Finsupp.single (f₂, g) n) :=
  (degreeTwoEquiv K).injective (by simp)

/-- The class of a symbol is multiplicative in the second argument. -/
theorem toK2_single_mul_right (f g₁ g₂ : Kˣ) (n : ℤ) :
    toK2 (Finsupp.single (f, g₁ * g₂) n) =
      toK2 (Finsupp.single (f, g₁) n) + toK2 (Finsupp.single (f, g₂) n) :=
  (degreeTwoEquiv K).injective (by simp)

/-- **Antisymmetry**: swapping the arguments of a symbol negates its class. -/
theorem toK2_single_swap (f g : Kˣ) (n : ℤ) :
    toK2 (Finsupp.single (f, g) n) = -toK2 (Finsupp.single (g, f) n) :=
  (degreeTwoEquiv K).injective (by simp [SymbolGroup.symbol_swap f g])

/-- The map `K₂ᴹ(K) → K₂ᴹ(L)` induced by a field homomorphism `φ` sends the class of `n {c, d}` to
the class of `n {φ c, φ d}`. -/
@[simp]
theorem degreeMap_toK2_single {L : Type*} [Field L] (φ : K →+* L) (c d : Kˣ) (n : ℤ) :
    degreeMap φ 2 (toK2 (Finsupp.single (c, d) n)) =
      toK2 (Finsupp.single (Units.map (φ : K →* L) c, Units.map (φ : K →* L) d) n) := by
  ext
  simp

/-- **The class of a candidate is natural in the field**: the class of the image of `α` under a
field homomorphism `φ` is the image of the class of `α` under the induced map `K₂ᴹ(K) → K₂ᴹ(L)`. -/
theorem toK2_map {L : Type*} [Field L] (φ : K →+* L) (α : SymbolCandidate K) :
    toK2 (map (φ : K →* L) α) = degreeMap φ 2 (toK2 α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add α β hα hβ => simp only [map_add, hα, hβ]
  | single fg n => rw [map_single, degreeMap_toK2_single]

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

/-- The image of the map `K₂ᴹ(K) → K₂ᴹ(L)` induced by a field homomorphism `φ` lies in a subgroup as
soon as all symbols `{φ c, φ d}` do, since `K₂ᴹ(K)` is generated by symbols. -/
theorem degreeMap_mem_of_forall_toK2_single_mem {L : Type*} [Field L] (φ : K →+* L)
    {H : AddSubgroup (degree L 2)}
    (h : ∀ c d : Kˣ,
      toK2 (Finsupp.single (Units.map (φ : K →* L) c, Units.map (φ : K →* L) d) 1) ∈ H)
    (y : degree K 2) : degreeMap φ 2 y ∈ H := by
  obtain ⟨α, rfl⟩ := toK2_surjective y
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hα hβ => rw [map_add, map_add]; exact add_mem hα hβ
  | single cd n =>
    rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul, degreeMap_toK2_single]
    exact zsmul_mem (h cd.1 cd.2) n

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

end TauCeti
