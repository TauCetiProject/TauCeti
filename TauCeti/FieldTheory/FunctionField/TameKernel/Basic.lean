/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.Map
public import TauCeti.FieldTheory.FunctionField.SymbolCandidate.Certificate
import TauCeti.FieldTheory.FunctionField.Place.Zeros
import TauCeti.RingTheory.MilnorK.Ramification
import TauCeti.RingTheory.Valuation.Discrete.TameSymbol.SymbolGroup

/-!
# The tame kernel of a function field

Let `K / k` be a field extension and let `P` be a place of `K / k`. The tame value
`(f, g) ↦ tameValue P f g` satisfies the Steinberg relation, so it factors through a homomorphism
`Place.tameHom P : K₂(K) → k(P)ˣ`, where `K₂(K)` is the degree-two Milnor K-group
`TauCeti.MilnorK.degree K 2`. The **tame kernel** `tameKernel k K` is the subgroup of the classes
killed by these homomorphisms at every place.

For the function field `K` of a regular projective curve `X` over `k` this is the target of the map
`K₂(X) → K₂(K)`: by the localisation sequence, the image of that map is the tame kernel. Its
elements are the classes of the symbol candidates with tame value one at every place, equivalently
of those with a certificate (`TauCeti.mem_tameKernel_iff_exists_certificate`), and it contains the
image of `K₂(k)`.

## Main definitions

* `TauCeti.Place.tameHom P`: the tame symbol at `P` as a homomorphism on `K₂ᴹ(K)`.
* `TauCeti.tameKernel k K`: the classes in `K₂ᴹ(K)` with trivial tame symbol at every place of
  `K / k`.

## Main results

* `TauCeti.Place.tameHom_toK2`: the tame symbol of the class of a candidate is its tame value.
* `TauCeti.Place.tameHom_eq_zero_iff_tameSymbolHom`: `tameHom P` and the tame symbol of the
  valuation of `P` have the same kernel.
* `TauCeti.Place.tameHom_eq_zero_iff`: `tameHom P` and the residue map of Milnor K-theory at `P`
  have the same kernel on `K₂ᴹ(K)`.
* `TauCeti.Place.finite_setOf_tameHom_ne_zero`: over a function field, a class has nontrivial tame
  symbol at only finitely many places.
* `TauCeti.SymbolCandidate.toK2_mem_tameKernel_iff`: the class of `α` lies in the tame kernel
  exactly when `α` has tame value one at every place.
* `TauCeti.degreeMap_algebraMap_mem_tameKernel`: the image of `K₂ᴹ(k)` lies in the tame kernel.
* `TauCeti.Place.tameHom_degreeMap_algebraMap_eq_zero_iff`: along an extension of places, the
  restriction of a class `x` is tame exactly when `e x` is, for the ramification index `e`.
* `TauCeti.Place.tameHom_map_degreeMap`: the tame symbol is invariant under isomorphisms over `k`.
* `TauCeti.degreeMap_mem_tameKernel_iff`: an isomorphism over `k` carries tame kernels to tame
  kernels.

## References

* T. Dokchitser, R. de Jeu and D. Zagier, *Numerical verification of Beilinson's conjecture for
  K₂ of hyperelliptic curves*, §3.
* C. Weibel, *The K-book*, Lemma III.6.3 and Localization Theorem III.6.5.
-/

public section

namespace TauCeti

open SymbolCandidate

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

namespace Place

variable (P : Place k K)

/-- The **tame symbol at a place `P`** as a homomorphism from `K₂ᴹ(K)` to the units of the residue
field of `P`, written additively. It sends `{f, g}` to `tameValue P f g`
(`TauCeti.Place.tameHom_toK2`). -/
noncomputable def tameHom : MilnorK.degree K 2 →+ Additive P.ResidueFieldˣ :=
  (Units.map (P.residueFieldEquivValuationSubring.symm : _ →* P.ResidueField)).toAdditive.comp
    (P.valuation.tameSymbolHom.comp (MilnorK.degreeTwoEquiv K).toLinearMap.toAddMonoidHom)

/-- **The tame symbol of the class of a candidate is its tame value.** -/
@[simp]
theorem tameHom_toK2 (α : SymbolCandidate K) :
    P.tameHom (toK2 α) = Additive.ofMul (tame P α) := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add α β hα hβ => rw [map_add, map_add, hα, hβ, tame_add, ofMul_mul]
  | single fg n =>
    obtain ⟨f, g⟩ := fg
    simp [tameHom, tameValue_def]

/-- The tame symbol at `P` vanishes on a class exactly when the tame symbol of the valuation of `P`
does. -/
theorem tameHom_eq_zero_iff_tameSymbolHom (x : MilnorK.degree K 2) :
    P.tameHom x = 0 ↔ P.valuation.tameSymbolHom (MilnorK.degreeTwoEquiv K x) = 0 := by
  have hinj := Units.map_injective
    (f := MonoidHom.ofClass P.residueFieldEquivValuationSubring.symm)
      P.residueFieldEquivValuationSubring.symm.injective
  simpa [tameHom] using (map_eq_one_iff _ hinj).trans toMul_eq_one

/-- The tame symbol at `P` and the residue map `∂_P : K₂ᴹ(K) → K₁ᴹ(k(P))` of Milnor K-theory have
the same kernel. The residue map is formed with an element `t` of order one at `P`, on which it
does not depend. -/
theorem tameHom_eq_zero_iff {t : Kˣ} (ht : P.ord (t : K) = 1) (x : MilnorK.degree K 2) :
    P.tameHom x = 0 ↔ P.valuation.milnorResidue t (by rwa [ord_valuation]) x = 0 := by
  obtain ⟨α, rfl⟩ := toK2_surjective x
  rw [milnorResidue_toK2_eq_zero_iff P ht, tameHom_toK2, ofMul_eq_zero]

/-- **Tameness along an extension of function fields**: let the place `P'` of `K' / k'` extend `P`,
with `ord_{P'} f = e · ord_P f` for `f ∈ K`. Then the tame symbol at `P'` of the restriction to `K'`
of a class `x` of `K₂ᴹ(K)` is trivial exactly when that of `e x` at `P` is. -/
theorem tameHom_degreeMap_algebraMap_eq_zero_iff {k' K' : Type*} [Field k'] [Field K']
    [Algebra k' K'] [Algebra K K'] (P' : Place k' K') [P.valuation.HasExtension P'.valuation]
    {e : ℕ} (h : ∀ f : K, P'.ord (algebraMap K K' f) = e * P.ord f) (x : MilnorK.degree K 2) :
    P'.tameHom (MilnorK.degreeMap (algebraMap K K') 2 x) = 0 ↔ P.tameHom (e • x) = 0 := by
  obtain ⟨t, ht⟩ := P.valuation.surjective_iff_exists_ord_eq_one.1 P.valuation_surjective
  obtain ⟨s, hs⟩ := P'.valuation.surjective_iff_exists_ord_eq_one.1 P'.valuation_surjective
  rw [P'.tameHom_eq_zero_iff (by rwa [← ord_valuation]), P.tameHom_eq_zero_iff
    (by rwa [← ord_valuation]), ← Valuation.coe_degreeMilnorResidue_apply,
    ← Valuation.coe_degreeMilnorResidue_apply, ZeroMemClass.coe_eq_zero, ZeroMemClass.coe_eq_zero,
    P.valuation.degreeMilnorResidue_degreeMap_algebraMap P'.valuation t ht s hs (e := e)
      (by simpa only [ord_valuation] using h),
    natCast_zsmul, ← map_nsmul,
    map_eq_zero_iff _ (MilnorK.degreeMap_one_injective (FaithfulSMul.algebraMap_injective _ _)),
    ← map_nsmul]

/-- **A class of `K₂ᴹ(K)` has nontrivial tame symbol at only finitely many places** of a function
field. -/
theorem finite_setOf_tameHom_ne_zero (hK : IsFunctionField k K) (x : MilnorK.degree K 2) :
    {P : Place k K | P.tameHom x ≠ 0}.Finite := by
  obtain ⟨α, rfl⟩ := toK2_surjective x
  refine (α.support.finite_toSet.biUnion fun fg _ ↦ (finite_setOf_ord_ne_zero hK (fg.1 : K)).union
    (finite_setOf_ord_ne_zero hK (fg.2 : K))).subset fun P hP ↦ ?_
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq, not_exists, not_or, not_not] at h
  exact hP (by rw [tameHom_toK2, tame_of_forall_ord_eq_zero P h, ofMul_one])

end Place

variable (k K) in
/-- The **tame kernel** of `K / k`: the subgroup of the classes in `K₂ᴹ(K)` whose tame symbol is
trivial at every place of `K / k`. -/
noncomputable def tameKernel : AddSubgroup (MilnorK.degree K 2) :=
  ⨅ P : Place k K, P.tameHom.ker

/-- A class lies in the tame kernel exactly when its tame symbol at every place is trivial. -/
theorem mem_tameKernel_iff {x : MilnorK.degree K 2} :
    x ∈ tameKernel k K ↔ ∀ P : Place k K, P.tameHom x = 0 := by
  simp [tameKernel, AddSubgroup.mem_iInf]

/-- **The class of a candidate lies in the tame kernel exactly when its tame value is one at every
place.** -/
@[simp]
theorem SymbolCandidate.toK2_mem_tameKernel_iff {α : SymbolCandidate K} :
    toK2 α ∈ tameKernel k K ↔ ∀ P : Place k K, tame P α = 1 := by
  simp [mem_tameKernel_iff]

/-- **The class of a certified candidate lies in the tame kernel.** -/
theorem SymbolCertificate.toK2_mem_tameKernel {α : SymbolCandidate K} (c : SymbolCertificate k α) :
    toK2 α ∈ tameKernel k K :=
  toK2_mem_tameKernel_iff.2 c.tame_eq_one_everywhere

/-- **Over a function field, the tame kernel consists of the classes of the certified
candidates.** -/
theorem mem_tameKernel_iff_exists_certificate (hK : IsFunctionField k K)
    {x : MilnorK.degree K 2} :
    x ∈ tameKernel k K ↔
      ∃ α : SymbolCandidate K, toK2 α = x ∧ Nonempty (SymbolCertificate k α) := by
  simp only [SymbolCertificate.nonempty_iff hK, ← toK2_mem_tameKernel_iff]
  refine ⟨fun hx ↦ ?_, fun ⟨_, h, hα⟩ ↦ h ▸ hα⟩
  obtain ⟨α, rfl⟩ := toK2_surjective x
  exact ⟨α, rfl, hx⟩

/-- **The image of `K₂ᴹ(k)` lies in the tame kernel**: constants have order zero at every place. -/
theorem degreeMap_algebraMap_mem_tameKernel (y : MilnorK.degree k 2) :
    MilnorK.degreeMap (algebraMap k K) 2 y ∈ tameKernel k K :=
  degreeMap_mem_of_forall_toK2_single_mem _ (fun c d ↦ toK2_mem_tameKernel_iff.2 fun P ↦ by
    rw [tame_single, P.tameValue_of_ord_eq_zero (by simp) (by simp), one_zpow]) y

/-! ### Transport along isomorphisms -/

section Map

variable {K' : Type*} [Field K'] [Algebra k K']

/-- **The tame symbol is invariant under isomorphisms of function fields**: the tame symbol at the
transported place `P.map e` of the image of a class `x` of `K₂ᴹ(K)` is the image of the tame symbol
of `x` at `P`. -/
@[simp]
theorem Place.tameHom_map_degreeMap (P : Place k K) (e : K ≃ₐ[k] K') (x : MilnorK.degree K 2) :
    (P.map e).tameHom (MilnorK.degreeMap (e : K →+* K') 2 x) =
      (Units.map (P.residueFieldEquivMap e : P.ResidueField →* (P.map e).ResidueField)).toAdditive
        (P.tameHom x) := by
  obtain ⟨α, rfl⟩ := toK2_surjective x
  rw [← toK2_map, tameHom_toK2, tameHom_toK2]
  exact congrArg Additive.ofMul (tame_map P e α)

/-- **An isomorphism over `k` carries tame kernels to tame kernels.** -/
theorem degreeMap_mem_tameKernel_iff (e : K ≃ₐ[k] K') {x : MilnorK.degree K 2} :
    MilnorK.degreeMap (e : K →+* K') 2 x ∈ tameKernel k K' ↔ x ∈ tameKernel k K := by
  rw [mem_tameKernel_iff, mem_tameKernel_iff, ← (Place.mapEquiv e).forall_congr_right]
  refine forall_congr' fun P ↦ ?_
  have hinj : Function.Injective (Units.map
      (P.residueFieldEquivMap e : P.ResidueField →* (P.map e).ResidueField)).toAdditive :=
    Units.map_injective (P.residueFieldEquivMap e).injective
  rw [Place.mapEquiv_apply, P.tameHom_map_degreeMap, map_eq_zero_iff _ hinj]

end Map

end TauCeti
