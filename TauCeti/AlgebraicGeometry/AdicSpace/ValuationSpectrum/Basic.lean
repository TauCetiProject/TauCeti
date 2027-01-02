/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import TauCeti.RingTheory.Valuation.ValuativeRel.Comap
public import TauCeti.RingTheory.Valuation.ValuativeRel.Localization
public import TauCeti.RingTheory.Valuation.Trivial
public import Mathlib.RingTheory.Valuation.Quotient
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Mathlib.Topology.Order
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# The valuation spectrum of a ring

We define the valuation spectrum `Spv A` following Wedhorn, *Adic Spaces*
(arXiv:1910.05934v1), Definition 4.1.

## Main definitions

* `TauCeti.ValuationSpectrum A` : The valuation spectrum, the type of `ValuativeRel` instances
  on `A`.
* `TauCeti.ValuationSpectrum.basicOpen f s` : The basic open set `{v ∈ Spv A | v(f) ≤ v(s) ≠ 0}`.
* `TauCeti.ValuationSpectrum.comap φ` : The continuous map `Spv B → Spv A` induced by
  `φ : A →+* B`.
* `TauCeti.ValuationSpectrum.supp v` : The support ideal `{a ∈ A | v(a) = 0}`.
* `TauCeti.ValuationSpectrum.ofValuation_valuationSubring_valuation`,
  `ValuationSubring.valuationSubring_valuation_ofValuation`,
  `TauCeti.ValuationSpectrum.ofValuation_comap_valuation`,
  `TauCeti.ValuationSpectrum.comap_ofValuation_valuation` and
  `TauCeti.ValuationSpectrum.valuationSubring_valuation_comap` : over a field, a point is the
  point of its valuation subring, compatibly with pullback.
* `TauCeti.ValuationSpectrum.mem_basicOpen_iff_mul_inv_mem` : over a field, the basic open set of
  `f` and `s ≠ 0` consists of the points whose valuation subring contains `f / s`.
* `TauCeti.ValuationSpectrum.valuationSubring_valuation_injective` and
  `TauCeti.ValuationSpectrum.comap_eq_comap_iff_valuationSubring_comap_eq` : over fields, points
  and their pullbacks are compared through valuation subrings.
* `TauCeti.ValuationSpectrum.basicOpenFinset_inter` : **Wedhorn's step (i)** in the proof of
  Lemma 7.5, that the rational opens are stable under finite intersection.
* `TauCeti.ValuationSpectrum.isTopologicalBasis_setOf_subset_valuationSubring` : over a field `K`,
  the sets of points whose valuation subring contains a finite set form a basis of `Spv K`.
* `TauCeti.ValuationSpectrum.basicOpenFinset_image_mul_right` : scaling every numerator and the
  denominator by a unit gives the same rational open.
* `TauCeti.ValuationSpectrum.basicOpenFinset_image_pow` : raising the numerators and denominator
  to a common positive power preserves the rational open.
* `TauCeti.ValuationSpectrum.comap_preimage_basicOpenFinset` : a rational open pulls back to the
  rational open presented by the images of its numerators and denominator.
* `TauCeti.ValuationSpectrum.isClosed_setOfPred_forall_vlt_one` : the sub-unit locus of a set
  of ring elements is closed — the closedness behind Wedhorn's Corollary 7.12.
* `TauCeti.ValuationSpectrum.specializes_of_forall_mem_basicOpen` : a point specializes to every
  point whose basic open neighbourhoods all contain it.
* `TauCeti.ValuationSpectrum.vle_of_specializes` and
  `TauCeti.ValuationSpectrum.vlt_of_specializes` : comparisons `w(f) ≤ w(s) ≠ 0` at a
  specialization `w` of `v` hold at `v`, and strict comparisons `v(s) < v(f)` persist at `w` unless
  `w(f) = w(s) = 0`.
* `TauCeti.ValuationSpectrum.valuation_le_one_of_specializes` : a generization of a point bounded
  by `1` is bounded by `1`.
* `TauCeti.ValuationSpectrum.quotientLift 𝔞 h` : Lift the implicitly inferred point `v` with
  `𝔞 ≤ supp v` to `Spv (A ⧸ 𝔞)`.
* `TauCeti.ValuationSpectrum.localizationComapSection S B v hS` : Lift `v` to a localization
  `Spv B`.
* `TauCeti.ValuationSpectrum.localization_comap_isEmbedding` : pullback from the valuation
  spectrum of a localization is a topological embedding.
* `TauCeti.ValuationSpectrum.suppFun` : The continuous support map `Spv A → Spec A`.
* `TauCeti.ValuationSpectrum.trivialSection` : The continuous section of `suppFun` given by
  the trivial valuation attached to a prime ideal; in particular `suppFun` is surjective
  (`suppFun_surjective`). It is a topological embedding (`isEmbedding_trivialSection`), whose
  image consists of the valuations with values in `{0, 1}` (`mem_range_trivialSection_iff`).

## References

* T. Wedhorn, *Adic Spaces*, arXiv:1910.05934v1, Definition 4.1, Remark 4.3, Remark 4.4,
  Remark 4.6, Proposition 4.7(2)

Ported from the open Mathlib pull request
[leanprover-community/mathlib4#38009](https://github.com/leanprover-community/mathlib4/pull/38009)
(which supersedes an earlier draft in AINTLIB `projects/AdicSpaces`); this copy is deleted in
favour of the Mathlib declarations once that pull request reaches the pinned Mathlib.

The localization embedding follows the organization and generated-topology argument of Mathlib's
`PrimeSpectrum.localization_comap_isEmbedding`, adapted here from prime ideals to valuative
relations.
-/

public section

namespace TauCeti

/-- The *valuation spectrum* `Spv A` of a commutative ring `A`. A point of `Spv A` is a
`ValuativeRel A`, but `Spv A` is kept as a distinct type so it can carry its own topology
without affecting `ValuativeRel A`. -/
@[ext]
structure ValuationSpectrum (A : Type*) [CommRing A] where
  ofValuativeRel ::
  /-- The underlying `ValuativeRel A` of a point `v : Spv A`. -/
  toValuativeRel : ValuativeRel A

@[inherit_doc] scoped notation "Spv" => ValuationSpectrum

/-- Over a subsingleton ring, the valuation spectrum is empty. -/
instance [CommRing A] [Subsingleton A] : IsEmpty (Spv A) :=
  ⟨fun v ↦ v.toValuativeRel.not_vle_one_zero
    (Subsingleton.elim (1 : A) 0 ▸ v.toValuativeRel.vle_refl 0)⟩

namespace ValuationSpectrum

variable {A : Type*} [CommRing A]

/-- Two points of `Spv A` are equal as soon as their underlying `vle` relations agree. -/
lemma ext' {v₁ v₂ : Spv A}
    (h : ∀ x y, v₁.toValuativeRel.vle x y ↔ v₂.toValuativeRel.vle x y) : v₁ = v₂ :=
  ValuationSpectrum.ext (ValuativeRel.ext (funext₂ fun x y ↦ propext (h x y)))

/-- Construct a point of `Spv A` from a valuation `v : Valuation A Γ₀`. -/
def ofValuation {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation A Γ₀) : Spv A :=
  ⟨ValuativeRel.ofValuation v⟩

/-- Two equivalent valuations define the same point of `Spv A`. -/
lemma ofValuation_eq_of_isEquiv {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {Γ'₀ : Type*} [LinearOrderedCommGroupWithZero Γ'₀]
    {v₁ : Valuation A Γ₀} {v₂ : Valuation A Γ'₀} (h : v₁.IsEquiv v₂) :
    ofValuation v₁ = ofValuation v₂ :=
  ext' fun x y ↦ h x y

/-- The basic open subset `Spv(A)(f/s) = {v ∈ Spv A | v(f) ≤ v(s) ∧ v(s) ≠ 0}`. -/
def basicOpen (f s : A) : Set (Spv A) :=
  {v | v.toValuativeRel.vle f s ∧ ¬ v.toValuativeRel.vle s 0}

/-- Membership in the basic open subset `Spv(A)(f/s)`, as a normal form. -/
@[simp]
lemma mem_basicOpen_iff (f s : A) (v : Spv A) :
    v ∈ basicOpen f s ↔ v.toValuativeRel.vle f s ∧ ¬ v.toValuativeRel.vle s 0 := Iff.rfl

/-- Scaling numerator and denominator by `t` shrinks the basic open subset:
`Spv(A)(tf/ts) ⊆ Spv(A)(f/s)`. -/
lemma basicOpen_mul_subset (t f s : A) : basicOpen (t * f) (t * s) ⊆ basicOpen f s := by
  rintro v ⟨h1, h2⟩
  have ht : ¬ v.toValuativeRel.vle t 0 :=
    fun ht ↦ h2 (by simpa using v.toValuativeRel.mul_vle_mul_left ht s)
  refine ⟨v.toValuativeRel.vle_mul_cancel ht ?_, fun hs ↦ h2 ?_⟩
  · rwa [mul_comm t f, mul_comm t s] at h1
  · simpa [mul_comm s t] using v.toValuativeRel.mul_vle_mul_left hs t

/-- The basic open subset for `f = s = 1` is the whole spectrum: `Spv(A)(1/1) = Spv A`.
Not `@[simp]`: `basicOpen_one_right` together with `ValuativeRel.vle_refl` already reduces
the left-hand side, so a `simp` attribute here would be redundant (`simpNF`). -/
lemma basicOpen_one : basicOpen (1 : A) 1 = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun v ↦
    ⟨v.toValuativeRel.vle_refl 1, v.toValuativeRel.not_vle_one_zero⟩

/-- The basic open subset for `f = s` consists of the points where `v(s) ≠ 0`:
`Spv(A)(s/s) = {v ∈ Spv A | v(s) ≠ 0}`. -/
lemma basicOpen_self (s : A) :
    basicOpen s s = {v : Spv A | ¬ v.toValuativeRel.vle s 0} :=
  Set.ext fun v ↦ ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨v.toValuativeRel.vle_refl s, h⟩⟩

/-- The basic open subset at denominator `1` needs no nonvanishing clause:
`Spv(A)(f/1) = {v ∈ Spv A | v(f) ≤ 1}`. -/
@[simp]
lemma basicOpen_one_right (f : A) :
    basicOpen f 1 = {v : Spv A | v.toValuativeRel.vle f 1} :=
  Set.ext fun v ↦ and_iff_left v.toValuativeRel.not_vle_one_zero

/-- The topology on `Spv A` generated by the basic open sets `basicOpen f s`
for `f, s : A`. -/
instance instTopologicalSpace : TopologicalSpace (Spv A) :=
  TopologicalSpace.generateFrom {U | ∃ f s : A, U = basicOpen f s}

/-- Each basic open subset is open in `Spv A`. -/
lemma isOpen_basicOpen (f s : A) : IsOpen (basicOpen f s) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨f, s, rfl⟩

/-- The topology of `Spv A` is generated by the basic opens (the defining equation of the
instance). -/
lemma instTopologicalSpace_eq_generateFrom :
    (instTopologicalSpace : TopologicalSpace (Spv A))
      = TopologicalSpace.generateFrom {U | ∃ f s : A, U = basicOpen f s} := (rfl)

/-- **Specialization from basic opens.** `v` specializes to `w` (that is, `w` lies in the
closure of `v`) as soon as every basic open containing `w` contains `v`, since the basic opens
generate the topology. -/
lemma specializes_of_forall_mem_basicOpen {v w : Spv A}
    (h : ∀ f s : A, w ∈ basicOpen f s → v ∈ basicOpen f s) : v ⤳ w := by
  simp only [Specializes, TopologicalSpace.nhds_generateFrom]
  refine biInf_mono ?_
  rintro U ⟨hwU, f, s, rfl⟩
  exact ⟨h f s hwU, f, s, rfl⟩

/-- **Comparisons at a specialization hold at the generization.** If `v ⤳ w`, then
`w(f) ≤ w(s) ≠ 0` implies `v(f) ≤ v(s)`: the basic open `Spv(A)(f/s)` contains `w`, hence `v`.
A partial converse of `specializes_of_forall_mem_basicOpen`. -/
lemma vle_of_specializes {v w : Spv A} (h : v ⤳ w) {f s : A}
    (hfs : w.toValuativeRel.vle f s) (hs : ¬ w.toValuativeRel.vle s 0) :
    v.toValuativeRel.vle f s :=
  (h.mem_open (isOpen_basicOpen f s) ⟨hfs, hs⟩).1

/-- **Strict comparisons at a generization hold at a specialization**, provided one side is
nonzero there: if `v ⤳ w` and `v(s) < v(f)`, then `w(s) < w(f)` unless `w(f) = w(s) = 0`. -/
lemma vlt_of_specializes {v w : Spv A} (h : v ⤳ w) {f s : A}
    (hsf : v.toValuativeRel.vlt s f)
    (hw : ¬ w.toValuativeRel.vle s 0 ∨ ¬ w.toValuativeRel.vle f 0) :
    w.toValuativeRel.vlt s f := by
  refine fun hfs ↦ hsf (vle_of_specializes h hfs ?_)
  rcases hw with hw | hw
  · exact hw
  · exact fun hs ↦ hw (w.toValuativeRel.vle_trans hfs hs)

/-- The valuative relation of a point is determined by its basic opens: `v(f) ≤ v(s)` holds
iff `v` lies in `basicOpen f s`, or `s` and `f` both lie in the support — the latter being
detected by the diagonal basic opens `basicOpen s s` and `basicOpen f f`. -/
lemma vle_iff_mem_basicOpen_or (v : Spv A) (f s : A) :
    v.toValuativeRel.vle f s ↔
      v ∈ basicOpen f s ∨ (v ∉ basicOpen s s ∧ v ∉ basicOpen f f) := by
  simp only [mem_basicOpen_iff, not_and, not_not, ValuativeRel.vle_refl, forall_const]
  constructor
  · intro h
    by_cases hs : v.toValuativeRel.vle s 0
    · exact Or.inr ⟨hs, v.toValuativeRel.vle_trans h hs⟩
    · exact Or.inl ⟨h, hs⟩
  · rintro (⟨h, _⟩ | ⟨_, hf⟩)
    · exact h
    · exact v.toValuativeRel.vle_trans hf (v.toValuativeRel.zero_vle s)

/-- **The sub-unit locus of a set of ring elements is closed**: demanding `v(a) < 1` at every
`a ∈ S` cuts out a closed subset of `Spv A`. The complement is the union over `a ∈ S` of the
basic opens `Spv(A)(1/a)` — the condition `1 ≤ v(a)` already forces `v(a) ≠ 0`, so no separate
nonvanishing clause survives.

This is the closedness underlying Wedhorn's Corollary 7.12: Theorem 7.10 describes `Cont A`
inside `Spv (A, IA)` by exactly such conditions, so `Cont A` is the trace of a closed set. -/
theorem isClosed_setOfPred_forall_vlt_one (S : Set A) :
    IsClosed {v : Spv A | ∀ a ∈ S, v.toValuativeRel.vlt a 1} := by
  rw [← isOpen_compl_iff]
  have h : {v : Spv A | ∀ a ∈ S, v.toValuativeRel.vlt a 1}ᶜ = ⋃ a ∈ S, basicOpen 1 a := by
    ext v
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, ValuativeRel.vlt, not_forall, not_not,
      Set.mem_iUnion, mem_basicOpen_iff, exists_prop]
    constructor
    · rintro ⟨a, haS, h1⟩
      exact ⟨a, haS, h1, fun h0 ↦ v.toValuativeRel.not_vle_one_zero
        (v.toValuativeRel.vle_trans h1 h0)⟩
    · rintro ⟨a, haS, h1, -⟩
      exact ⟨a, haS, h1⟩
  rw [h]
  exact isOpen_biUnion fun a _ ↦ isOpen_basicOpen 1 a

/-- `Spv A` is T0: inseparable points agree on every basic open, hence carry the same
valuative relation. -/
instance : T0Space (Spv A) := by
  refine ⟨fun v w h ↦ ?_⟩
  have hmem : ∀ a b : A, v ∈ basicOpen a b ↔ w ∈ basicOpen a b := fun a b ↦
    h.mem_open_iff (isOpen_basicOpen a b)
  refine ext' fun f s ↦ ?_
  rw [vle_iff_mem_basicOpen_or, vle_iff_mem_basicOpen_or, hmem, hmem, hmem]

section Functoriality

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

/-- The contravariant map `Spv B → Spv A` induced by `φ : A →+* B`. -/
def comap (φ : A →+* B) (v : Spv B) : Spv A :=
  ⟨ValuativeRel.comap φ v.toValuativeRel⟩

/-- The relation of a pulled-back point compares images under `φ`. -/
@[simp]
lemma comap_vle (φ : A →+* B) (v : Spv B) {a₁ a₂ : A} :
    (comap φ v).toValuativeRel.vle a₁ a₂ = v.toValuativeRel.vle (φ a₁) (φ a₂) :=
  propext (ValuativeRel.comap_vle φ v.toValuativeRel a₁ a₂)

/-- The strict relation of a pulled-back point compares images under `φ`. -/
@[simp]
lemma comap_vlt (φ : A →+* B) (v : Spv B) {a₁ a₂ : A} :
    (comap φ v).toValuativeRel.vlt a₁ a₂ = v.toValuativeRel.vlt (φ a₁) (φ a₂) :=
  propext (ValuativeRel.comap_vlt φ v.toValuativeRel a₁ a₂)

/-- `comap` is compatible with `ofValuation`. -/
@[simp]
lemma comap_ofValuation {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (φ : A →+* B) (v : Valuation B Γ₀) :
    comap φ (ofValuation v) = ofValuation (v.comap φ) :=
  ext' fun x y ↦ ValuativeRel.comap_vle φ (ValuativeRel.ofValuation v) x y

/-- The preimage of `Spv(A)(f/s)` under `comap φ` is `Spv(B)(φ(f)/φ(s))`. -/
lemma comap_preimage_basicOpen (φ : A →+* B) (f s : A) :
    comap φ ⁻¹' basicOpen f s = basicOpen (φ f) (φ s) := by
  ext v
  simp [basicOpen]

/-- `comap φ` is continuous. -/
lemma continuous_comap (φ : A →+* B) : Continuous (comap φ) :=
  continuous_generateFrom_iff.mpr fun _ ⟨f, s, hU⟩ ↦
    hU ▸ comap_preimage_basicOpen φ f s ▸ isOpen_basicOpen (φ f) (φ s)

/-- `comap` of the identity is the identity. -/
@[simp]
lemma comap_id : comap (RingHom.id A) = id := by
  funext v
  exact ValuationSpectrum.ext (ValuativeRel.comap_id v.toValuativeRel)

/-- `comap` is contravariantly functorial: `comap (ψ ∘ φ) = comap φ ∘ comap ψ`. -/
@[simp]
lemma comap_comp (φ : A →+* B) (ψ : B →+* C) :
    comap (ψ.comp φ) = comap φ ∘ comap ψ := by
  funext v
  exact ValuationSpectrum.ext (ValuativeRel.comap_comp φ ψ v.toValuativeRel)

/-- Pulling back along `ψ` and then along `φ` is pulling back along `ψ.comp φ`: the pointwise
form of `comap_comp`. Not `@[simp]`, since `comap_comp` rewrites the right side back. -/
lemma comap_comap (φ : A →+* B) (ψ : B →+* C) (v : Spv C) :
    comap φ (comap ψ v) = comap (ψ.comp φ) v := by
  rw [comap_comp, Function.comp_apply]

/-- `comap φ` is injective when `φ` is surjective. -/
lemma comap_injective {φ : A →+* B} (hφ : Function.Surjective φ) :
    Function.Injective (comap φ) := by
  intro v₁ v₂ h
  refine ext' fun b₁ b₂ ↦ ?_
  obtain ⟨a₁, rfl⟩ := hφ b₁; obtain ⟨a₂, rfl⟩ := hφ b₂
  exact iff_of_eq (by simpa only [comap_vle] using congr_arg (fun v ↦ v.toValuativeRel.vle a₁ a₂) h)

end Functoriality

open CategoryTheory
/-- Pulling back along two composable morphisms of commutative rings is pulling back along their
composite. -/
theorem comap_hom_comap_hom {X Y Z : CommRingCat} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (w : Spv Z) :
    comap φ.hom (comap ψ.hom w) = comap (φ ≫ ψ).hom w := by
  rw [CommRingCat.hom_comp, comap_comp, Function.comp_apply]

/-- Pulling a valuation back along the identification `eqToHom` of the rings at two equal indices
is transporting it along the equality: the two valuations are heterogeneously equal. -/
theorem comap_eqToHom_eq_iff_heq {ι : Type*} (S : ι → CommRingCat) {a b : ι} (h : a = b)
    (u : Spv (S a)) (u' : Spv (S b)) :
    u = comap (eqToHom (congrArg S h)).hom u' ↔ HEq u u' := by
  subst h
  rw [eqToHom_refl, CommRingCat.hom_id, comap_id, heq_iff_eq, id]

/-- Pulling a valuation on the residue field of `B` back to `A`, along the map of residue fields
induced by a local homomorphism `f : A → B` and then the residue map of `A`, is pulling it back to
`B` and then along `f`. -/
theorem comap_residue_comap_residueFieldMap {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (f : A →+* B) [IsLocalHom f]
    (w : Spv (IsLocalRing.ResidueField B)) :
    comap (IsLocalRing.residue A) (comap (IsLocalRing.ResidueField.map f) w) =
      comap f (comap (IsLocalRing.residue B) w) := by
  rw [← Function.comp_apply (f := comap _), ← comap_comp,
    IsLocalRing.ResidueField.map_comp_residue, comap_comp, Function.comp_apply]

/-- The support ideal `{a ∈ A | v(a) = 0}` of a point `v : Spv A`. -/
def supp (v : Spv A) : Ideal A :=
  let := v.toValuativeRel
  ValuativeRel.supp A

/-- Membership in the support, as the relation `v(x) ≤ v(0)`. -/
@[simp]
lemma mem_supp_iff (v : Spv A) (x : A) : x ∈ v.supp ↔ v.toValuativeRel.vle x 0 :=
  let := v.toValuativeRel
  ValuativeRel.supp_def x

/-- The support of a point `v : Spv A` is a prime ideal. -/
instance instIsPrimeSupp (v : Spv A) : v.supp.IsPrime :=
  let := v.toValuativeRel
  inferInstanceAs (ValuativeRel.supp A).IsPrime

/-- A positive power of `x` lies in the support of `v` exactly when `x` does, since the support is
prime. -/
lemma vle_pow_zero_iff (v : Spv A) (x : A) {n : ℕ} (hn : n ≠ 0) :
    v.toValuativeRel.vle (x ^ n) 0 ↔ v.toValuativeRel.vle x 0 := by
  rw [← mem_supp_iff, ← mem_supp_iff]
  exact Ideal.IsPrime.pow_mem_iff_mem inferInstance n (Nat.pos_of_ne_zero hn)

/-- `(ofValuation v).vle x y ↔ v x ≤ v y`. -/
@[simp]
lemma vle_ofValuation {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation A Γ₀) (x y : A) :
    (ofValuation v).toValuativeRel.vle x y ↔ v x ≤ v y := Iff.rfl

/-- The support of `ofValuation v` equals `v.supp`. -/
@[simp]
lemma supp_ofValuation {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation A Γ₀) : (ofValuation v).supp = v.supp := by
  ext x
  simp [mem_supp_iff, Valuation.mem_supp_iff]

/-- The canonical valuation associated to a point `v : Spv A`. -/
noncomputable def valuation (v : Spv A) :
    Valuation A (@ValuativeRel.ValueGroupWithZero A _ v.toValuativeRel) :=
  @ValuativeRel.valuation A _ v.toValuativeRel

/-- **`v.valuation` is `ValuativeRel.valuation` for the valuative relation of `v`.**

The two sides are definitionally equal, but the definition of
`TauCeti.ValuationSpectrum.valuation` is not exposed outside this module, so a downstream module
cannot match `v.valuation` against Mathlib's `ValuativeRel.valuation` API without this equation.
It exists to cross that module boundary, not to abbreviate. -/
lemma valuation_def (v : Spv A) :
    v.valuation = @ValuativeRel.valuation A _ v.toValuativeRel := (rfl)

/-- Comparison under the canonical valuation of a point is the point's valuative relation. -/
@[simp]
lemma valuation_le_iff (v : Spv A) (x y : A) :
    v.valuation x ≤ v.valuation y ↔ v.toValuativeRel.vle x y :=
  let := v.toValuativeRel
  ((ValuativeRel.valuation A).vle_iff_le (x := x) (y := y)).symm

/-- Comparison at a point of the valuation spectrum is unchanged by taking equal positive powers. -/
@[simp]
lemma vle_pow_pow_iff (v : Spv A) (x y : A) {n : ℕ} (hn : n ≠ 0) :
    v.toValuativeRel.vle (x ^ n) (y ^ n) ↔ v.toValuativeRel.vle x y := by
  rw [← valuation_le_iff, ← valuation_le_iff, map_pow, map_pow,
    pow_le_pow_iff_left₀ zero_le zero_le hn]

/-- Strict comparison under the canonical valuation of a point is the point's strict valuative
relation — the strict sibling of `valuation_le_iff`, and the direct bridge between strict
valuation inequalities and `vlt` hypotheses. -/
@[simp]
lemma valuation_lt_iff (v : Spv A) (x y : A) :
    v.valuation x < v.valuation y ↔ v.toValuativeRel.vlt x y :=
  let := v.toValuativeRel
  ((ValuativeRel.valuation A).vlt_iff_lt (x := x) (y := y)).symm

/-- Membership in a basic open subset, read through the canonical valuation of the point:
`v ∈ Spv(A)(f/s)` iff `v(f) ≤ v(s)` and `v(s) ≠ 0`. -/
lemma mem_basicOpen_iff_valuation (f s : A) (v : Spv A) :
    v ∈ basicOpen f s ↔ v.valuation f ≤ v.valuation s ∧ v.valuation s ≠ 0 := by
  rw [mem_basicOpen_iff, ← valuation_le_iff, ← valuation_le_iff, map_zero, nonpos_iff_eq_zero]

/-- Comparison with a unit defines a closed strict inequality on the valuation spectrum. -/
theorem isClosed_setOfPred_valuation_lt {b : A} (hb : IsUnit b) (a : A) :
    IsClosed {v : Spv A | v.valuation a < v.valuation b} := by
  rw [← isOpen_compl_iff]
  convert isOpen_basicOpen b a using 1
  ext v
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, mem_basicOpen_iff_valuation]
  exact (and_iff_left_of_imp fun h ↦
    ((pos_iff_ne_zero.mpr (hb.map v.valuation).ne_zero).trans_le h).ne').symm

/-- The support of `v : Spv A` equals the support of its canonical valuation. -/
lemma supp_eq_valuation_supp (v : Spv A) : v.supp = v.valuation.supp :=
  @ValuativeRel.supp_eq_valuation_supp A _ v.toValuativeRel

/-- An element lies in the support of `v : Spv A` exactly when the canonical valuation of `v`
vanishes there. -/
lemma mem_supp_iff_valuation_eq_zero (v : Spv A) (f : A) : f ∈ v.supp ↔ v.valuation f = 0 := by
  rw [supp_eq_valuation_supp, Valuation.mem_supp_iff]

/-- Points of `Spv A` with the same support have canonical valuations vanishing at the same
elements. -/
lemma valuation_eq_zero_iff_of_supp_eq {v w : Spv A} (h : v.supp = w.supp) (f : A) :
    v.valuation f = 0 ↔ w.valuation f = 0 := by
  rw [← mem_supp_iff_valuation_eq_zero, h, mem_supp_iff_valuation_eq_zero]

/-- **Generizations preserve the bound by `1`.** A generization `w` of a point `v` of `Spv A`
bounded by `1` is bounded by `1`: each `v(f) ≤ v(1)` puts `v` in a basic open, which then
contains `w`. -/
theorem valuation_le_one_of_specializes {v w : Spv A} (h : w ⤳ v) (hv : ∀ f, v.valuation f ≤ 1)
    (f : A) : w.valuation f ≤ 1 := by
  rw [← map_one w.valuation, valuation_le_iff]
  refine vle_of_specializes h ?_ fun h0 ↦ ?_
  · rw [← valuation_le_iff, map_one]
    exact hv f
  · rw [← valuation_le_iff, map_one, map_zero] at h0
    exact one_ne_zero (le_antisymm h0 zero_le)

/-- The support of a pullback is the preimage of the support. -/
lemma supp_comap {B : Type*} [CommRing B] (φ : A →+* B) (v : Spv B) :
    (comap φ v).supp = v.supp.comap φ :=
  Ideal.ext fun a ↦ by simp

/-- If `w` pulls back to `v` along `φ`, then `w` compares images under `φ` as `v` compares the
elements themselves. -/
lemma valuation_map_le_iff {B : Type*} [CommRing B] {φ : A →+* B} {v : Spv A} {w : Spv B}
    (hw : comap φ w = v) (a b : A) :
    w.valuation (φ a) ≤ w.valuation (φ b) ↔ v.valuation a ≤ v.valuation b := by
  rw [valuation_le_iff, valuation_le_iff, ← hw, comap_vle]

/-- If `w` pulls back to `v` along `φ`, then `w(φ a) ≤ 1` iff `v(a) ≤ 1`. -/
lemma valuation_map_le_one_iff {B : Type*} [CommRing B] {φ : A →+* B} {v : Spv A} {w : Spv B}
    (hw : comap φ w = v) (a : A) : w.valuation (φ a) ≤ 1 ↔ v.valuation a ≤ 1 := by
  simpa using valuation_map_le_iff hw a 1

/-- If `w` pulls back to `v` along `φ`, then `w(φ a) < 1` iff `v(a) < 1`. -/
lemma valuation_map_lt_one_iff {B : Type*} [CommRing B] {φ : A →+* B} {v : Spv A} {w : Spv B}
    (hw : comap φ w = v) (a : A) : w.valuation (φ a) < 1 ↔ v.valuation a < 1 := by
  simpa [not_le] using (valuation_map_le_iff hw 1 a).not

/-- If `w` pulls back to `v` along `φ`, then `w(φ a) = 0` iff `v(a) = 0`. -/
lemma valuation_map_eq_zero_iff {B : Type*} [CommRing B] {φ : A →+* B} {v : Spv A} {w : Spv B}
    (hw : comap φ w = v) (a : A) : w.valuation (φ a) = 0 ↔ v.valuation a = 0 := by
  rw [← mem_supp_iff_valuation_eq_zero, ← mem_supp_iff_valuation_eq_zero, ← hw, supp_comap,
    Ideal.mem_comap]

/-- An element `b` outside a maximal ideal `𝔮` has an inverse `y` modulo `𝔮`, and
`w(y) * w(b) = 1` at every point `w` with support `𝔮`. -/
lemma exists_valuation_mul_eq_one {q : Ideal A} (hq : q.IsMaximal) {b : A} (hb : b ∉ q) :
    ∃ y : A, ∀ w : Spv A, w.supp = q → w.valuation y * w.valuation b = 1 := by
  obtain ⟨y, i, hi, hyi⟩ := hq.exists_inv hb
  refine ⟨y, fun w hw ↦ ?_⟩
  rw [← map_mul, ← w.valuation.map_add_supp (y * b) (s := i)
    (by rwa [← supp_eq_valuation_supp, hw]), hyi, map_one]

/-- The canonical valuation gives back the same point of `Spv`. -/
@[simp]
lemma ofValuation_valuation (v : Spv A) : ofValuation v.valuation = v := by
  let := v.toValuativeRel
  exact ext' fun x y ↦ (ValuativeRel.valuation A).vle_iff_le.symm

/-- A point of `Spv A` is the point defined by its canonical valuation restricted to its value
group. -/
@[simp]
theorem ofValuation_valuation_restrict (v : Spv A) : ofValuation v.valuation.restrict = v :=
  (ofValuation_eq_of_isEquiv v.valuation.isEquiv_restrict.symm).trans (ofValuation_valuation v)

/-- The canonical valuation of the point determined by `w` is equivalent to `w`. -/
lemma isEquiv_valuation_ofValuation {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (w : Valuation A Γ₀) : Valuation.IsEquiv (ofValuation w).valuation w := by
  intro x y
  rw [valuation_le_iff, vle_ofValuation]

section Field

variable {K L : Type*} [Field K] [Field L]

/-- A point of the valuation spectrum of a field is the point of its valuation subring. -/
@[simp]
theorem ofValuation_valuationSubring_valuation (w : Spv K) :
    ofValuation w.valuation.valuationSubring.valuation = w :=
  (ofValuation_eq_of_isEquiv
    (Valuation.isEquiv_valuation_valuationSubring w.valuation).symm).trans (ofValuation_valuation w)

/-- An element lies in the valuation subring of a point of `Spv K` if and only if its valuation is
at most `1`. -/
theorem mem_valuationSubring_iff_vle {w : Spv K} {x : K} :
    x ∈ w.valuation.valuationSubring ↔ w.toValuativeRel.vle x 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← map_one w.valuation, valuation_le_iff]

/-- Over a field, the basic open set `{v | v(f) ≤ v(s) ≠ 0}` with `s ≠ 0` is the set of points
whose valuation subring contains `f / s`. -/
theorem mem_basicOpen_iff_mul_inv_mem {w : Spv K} {f s : K} (hs : s ≠ 0) :
    w ∈ basicOpen f s ↔ f * s⁻¹ ∈ w.valuation.valuationSubring := by
  have hs' : w.valuation s ≠ 0 := (Valuation.ne_zero_iff _).mpr hs
  rw [mem_basicOpen_iff_valuation, and_iff_left hs', Valuation.mem_valuationSubring_iff, map_mul,
    map_inv₀, ← div_eq_mul_inv, div_le_one₀ (pos_iff_ne_zero.mpr hs')]

/-- Pulling back the valuation of a valuation subring along a field homomorphism gives the point
of the pulled-back valuation subring. -/
@[simp]
theorem ofValuation_comap_valuation (g : K →+* L) (W : ValuationSubring L) :
    ofValuation (W.valuation.comap g) = ofValuation (W.comap g).valuation := by
  refine ofValuation_eq_of_isEquiv ?_
  rw [Valuation.isEquiv_iff_valuationSubring, ValuationSubring.valuationSubring_valuation]
  ext x
  simp [Valuation.mem_valuationSubring_iff, ValuationSubring.valuation_le_one_iff]

/-- Pulling back the point of a valuation subring along a field homomorphism gives the point of
the pulled-back valuation subring. Not `@[simp]`: `comap_ofValuation` and
`ofValuation_comap_valuation` rewrite the left side to the right side. -/
theorem comap_ofValuation_valuation (g : K →+* L) (W : ValuationSubring L) :
    comap g (ofValuation W.valuation) = ofValuation (W.comap g).valuation := by
  rw [comap_ofValuation, ofValuation_comap_valuation]

/-- The valuation subring of a pulled-back point of the valuation spectrum of a field is the
pullback of its valuation subring. -/
@[simp]
theorem valuationSubring_valuation_comap (g : K →+* L) (w : Spv L) :
    (comap g w).valuation.valuationSubring = w.valuation.valuationSubring.comap g := by
  ext x
  have := valuation_le_iff (comap g w) x 1
  rw [map_one, comap_vle, ← valuation_le_iff, map_one] at this
  simpa [Valuation.mem_valuationSubring_iff] using this

/-- A point of the valuation spectrum of a field is determined by its valuation subring. -/
theorem valuationSubring_valuation_injective :
    Function.Injective fun w : Spv K ↦ w.valuation.valuationSubring := by
  intro y y' h
  dsimp only at h
  rw [← ofValuation_valuationSubring_valuation y, h, ofValuation_valuationSubring_valuation]

/-- Over fields, two points have the same pullback exactly when their valuation subrings do. -/
theorem comap_eq_comap_iff_valuationSubring_comap_eq (g : K →+* L) {y y' : Spv L} :
    comap g y = comap g y' ↔
      y.valuation.valuationSubring.comap g = y'.valuation.valuationSubring.comap g := by
  rw [← valuationSubring_valuation_comap, ← valuationSubring_valuation_comap]
  exact valuationSubring_valuation_injective.eq_iff.symm

end Field

section Quotient

variable (𝔞 : Ideal A)

/-- `𝔞 ≤ supp(comap(mk 𝔞, w))` for all `w : Spv (A ⧸ 𝔞)`. -/
lemma self_le_supp_comap (w : Spv (A ⧸ 𝔞)) :
    𝔞 ≤ (comap (Ideal.Quotient.mk 𝔞) w).supp :=
  fun a ha ↦ by simp [Ideal.Quotient.eq_zero_iff_mem.mpr ha]

/-- Lift a point `v ∈ Spv A` with `𝔞 ≤ supp v` to `Spv (A ⧸ 𝔞)`. -/
noncomputable def quotientLift ⦃v : Spv A⦄ (h : 𝔞 ≤ v.supp) : Spv (A ⧸ 𝔞) :=
  ofValuation (v.valuation.onQuot (v.supp_eq_valuation_supp ▸ h))

/-- `comap (mk 𝔞) (quotientLift 𝔞 h) = v`. -/
@[simp]
lemma comap_quotientLift ⦃v : Spv A⦄ (h : 𝔞 ≤ v.supp) :
    comap (Ideal.Quotient.mk 𝔞) (quotientLift 𝔞 h) = v := by
  rw [quotientLift, comap_ofValuation,
    Valuation.onQuot_comap_eq v.valuation (v.supp_eq_valuation_supp ▸ h)]
  exact ofValuation_valuation v

/-- `quotientLift 𝔞 (self_le_supp_comap 𝔞 w) = w`. -/
@[simp]
lemma quotientLift_comap (w : Spv (A ⧸ 𝔞)) :
    quotientLift 𝔞 (self_le_supp_comap 𝔞 w) = w := by
  refine ext' fun x y ↦ ?_
  obtain ⟨a₁, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨a₂, rfl⟩ := Ideal.Quotient.mk_surjective y
  let : ValuativeRel A := ValuativeRel.comap (Ideal.Quotient.mk 𝔞) w.toValuativeRel
  exact (ValuativeRel.valuation A).vle_iff_le.symm.trans
    (ValuativeRel.comap_vle (Ideal.Quotient.mk 𝔞) w.toValuativeRel a₁ a₂)

/-- The range of `comap (mk 𝔞)` is `{v ∈ Spv A | 𝔞 ≤ supp v}`. -/
lemma quotientMk_comap_range :
    Set.range (comap (Ideal.Quotient.mk 𝔞)) = {v : Spv A | 𝔞 ≤ v.supp} :=
  Set.ext fun _ ↦ ⟨fun ⟨w, hw⟩ ↦ hw ▸ self_le_supp_comap 𝔞 w,
    fun h ↦ ⟨quotientLift 𝔞 h, comap_quotientLift 𝔞 h⟩⟩

/-- For a surjective ring map `φ`, the range of `comap φ` is `{v ∈ Spv A | ker φ ≤ supp v}`. -/
lemma range_comap_of_surjective {B : Type*} [CommRing B] {φ : A →+* B}
    (hφ : Function.Surjective φ) :
    Set.range (comap φ) = {v : Spv A | RingHom.ker φ ≤ v.supp} := by
  let e := RingHom.quotientKerEquivOfSurjective hφ
  have he : (e.symm : B →+* A ⧸ RingHom.ker φ).comp φ = Ideal.Quotient.mk (RingHom.ker φ) :=
    RingHom.ext fun a ↦ e.injective (by simp [e])
  have hid : (e : A ⧸ RingHom.ker φ →+* B).comp e.symm = RingHom.id B :=
    e.toRingHom_comp_symm_toRingHom
  have hsurj : Function.Surjective (comap (e.symm : B →+* A ⧸ RingHom.ker φ)) := fun w ↦
    ⟨comap (e : A ⧸ RingHom.ker φ →+* B) w, by rw [comap_comap, hid, comap_id, id]⟩
  rw [← quotientMk_comap_range, ← he, comap_comp, Set.range_comp, hsurj.range_eq,
    Set.image_univ]

/-- `comap (mk 𝔞) : Spv (A ⧸ 𝔞) → Spv A` is a topological embedding. -/
lemma isEmbedding_comap_quotientMk :
    Topology.IsEmbedding (comap (Ideal.Quotient.mk 𝔞)) where
  eq_induced := by
    simp only [instTopologicalSpace, induced_generateFrom_eq]
    congr 1
    ext U
    constructor
    · rintro ⟨f', s', rfl⟩
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f'
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s'
      exact ⟨_, ⟨f, s, rfl⟩, comap_preimage_basicOpen _ f s⟩
    · rintro ⟨_, ⟨f, s, rfl⟩, rfl⟩
      exact ⟨_, _, comap_preimage_basicOpen _ f s⟩
  injective := comap_injective Ideal.Quotient.mk_surjective

end Quotient

section Localization

variable (S : Submonoid A) (B : Type*) [CommRing B] [Algebra A B] [IsLocalization S B]

/-- Send `v ∈ Spv A` with `S ≤ (supp v).primeCompl` to the localization `Spv B`, where `B` is a
localization of `A` at the submonoid `S`. -/
noncomputable def localizationComapSection (v : Spv A) (hS : S ≤ v.supp.primeCompl) : Spv B :=
  ofValuation ((v.valuation.extendToLocalization (fun _ hs ↦ Ideal.mem_primeCompl_iff.mpr
    (v.supp_eq_valuation_supp ▸ Ideal.mem_primeCompl_iff.mp (hS hs))) B))

/-- `comap (algebraMap A B) (localizationComapSection S B v hS) = v`. -/
@[simp]
lemma comap_localizationComapSection (v : Spv A) (hS : S ≤ v.supp.primeCompl) :
    comap (algebraMap A B) (localizationComapSection S B v hS) = v := by
  have hS' : S ≤ v.valuation.supp.primeCompl := fun _ hs ↦
    Ideal.mem_primeCompl_iff.mpr (v.supp_eq_valuation_supp ▸ Ideal.mem_primeCompl_iff.mp (hS hs))
  have key : (v.valuation.extendToLocalization hS' B).comap (algebraMap A B) = v.valuation :=
    Valuation.ext fun a ↦ Valuation.extendToLocalization_apply_map_apply _ hS' B a
  unfold localizationComapSection
  rw [comap_ofValuation, key]
  exact ofValuation_valuation v

/-- `S` is disjoint from `supp(comap(algebraMap, w))` for `w : Spv B`. -/
lemma submonoid_le_supp_primeCompl_comap_algebraMap (w : Spv B) :
    S ≤ (comap (algebraMap A B) w).supp.primeCompl := by
  intro s hs hmem
  rw [SetLike.mem_coe, mem_supp_iff, comap_vle, map_zero] at hmem
  let := w.toValuativeRel
  exact ValuativeRel.not_vle_zero_of_isUnit (IsLocalization.map_units B ⟨s, hs⟩) hmem

/-- The range of `comap (algebraMap A B)` is `{v | S ≤ supp(v).primeCompl}`. -/
lemma localization_comap_range :
    Set.range (comap (algebraMap A B)) = {v : Spv A | S ≤ v.supp.primeCompl} := by
  ext v
  simpa using ⟨fun ⟨w, hw⟩ ↦ hw ▸ submonoid_le_supp_primeCompl_comap_algebraMap S B w,
    fun h ↦ ⟨localizationComapSection S B v h, comap_localizationComapSection S B v h⟩⟩

include S in
/-- Pullback of valuative relations along a localization map is injective. -/
lemma localization_comap_injective : Function.Injective (comap (algebraMap A B)) := by
  intro v₁ v₂ h
  refine ext' fun x y ↦ ?_
  obtain ⟨⟨a₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective S x
  obtain ⟨⟨a₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective S y
  rw [@ValuativeRel.vle_mk'_iff A _ S B _ _ _ v₁.toValuativeRel,
    @ValuativeRel.vle_mk'_iff A _ S B _ _ _ v₂.toValuativeRel]
  exact iff_of_eq (by
    simpa only [comap_vle] using
      (congrArg (fun v ↦ v.toValuativeRel.vle (a₁ * s₂) (a₂ * s₁)) h))

/-- The preimage under localization pullback of the basic open obtained by clearing denominators
is the basic open defined by the original fractions. -/
lemma comap_preimage_basicOpen_mk' (a₁ a₂ : A) (s₁ s₂ : S) :
    comap (algebraMap A B) ⁻¹' basicOpen (a₁ * s₂) (a₂ * s₁) =
      basicOpen (IsLocalization.mk' B a₁ s₁) (IsLocalization.mk' B a₂ s₂) := by
  ext v
  let := v.toValuativeRel
  simp only [Set.mem_preimage, mem_basicOpen_iff, comap_vle, map_zero]
  rw [← ValuativeRel.vle_mk'_iff S B, ValuativeRel.not_vle_algebraMap_mul_den_zero_iff S B]

include S in
/-- Pullback of valuative relations along a localization map induces the source topology. -/
lemma localization_comap_isInducing : Topology.IsInducing (comap (algebraMap A B)) where
  eq_induced := by
    simp only [instTopologicalSpace, induced_generateFrom_eq]
    congr 1
    ext U
    constructor
    · rintro ⟨f, s, rfl⟩
      obtain ⟨⟨a₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective S f
      obtain ⟨⟨a₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective S s
      exact ⟨_, ⟨a₁ * s₂, a₂ * s₁, rfl⟩,
        comap_preimage_basicOpen_mk' S B a₁ a₂ s₁ s₂⟩
    · rintro ⟨_, ⟨f, s, rfl⟩, rfl⟩
      exact ⟨_, _, comap_preimage_basicOpen (algebraMap A B) f s⟩

include S in
/-- Pullback of valuative relations along a localization map is a topological embedding. -/
lemma localization_comap_isEmbedding : Topology.IsEmbedding (comap (algebraMap A B)) :=
  ⟨localization_comap_isInducing S B, localization_comap_injective S B⟩

end Localization

section PrimeSpectrum

/-! ### The support map to the prime spectrum -/

/-- The support map `Spv A → Spec A`. -/
def suppFun : Spv A → PrimeSpectrum A := fun v ↦ ⟨v.supp, inferInstance⟩

/-- The prime ideal underlying `suppFun v` is the support of `v`. -/
@[simp]
lemma suppFun_asIdeal (v : Spv A) : (suppFun v).asIdeal = v.supp := (rfl)

/-- `suppFun ⁻¹' D(f) = Spv(A)(f/f)`. -/
lemma suppFun_preimage_basicOpen (f : A) :
    suppFun ⁻¹' (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum A)) = basicOpen f f := by
  ext v
  simp [basicOpen_self, mem_supp_iff]

/-- `suppFun` is continuous. -/
theorem continuous_suppFun : Continuous (suppFun : Spv A → PrimeSpectrum A) :=
  PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr fun _ ⟨f, hf⟩ ↦
    hf ▸ suppFun_preimage_basicOpen f ▸ isOpen_basicOpen f f

/-- `supp ∘ Spv(φ) = Spec(φ) ∘ supp`. -/
theorem suppFun_comap {B : Type*} [CommRing B] (φ : A →+* B) (v : Spv B) :
    suppFun (comap φ v) = PrimeSpectrum.comap φ (suppFun v) := by
  ext; simp [mem_supp_iff, comap_vle]

/-! ### The trivial-valuation section of the support map -/

/-- The trivial-valuation section of the support map (Wedhorn, Remark 4.6): the point of
`Spv A` given by the trivial valuation attached to a prime ideal. -/
noncomputable def trivialSection (p : PrimeSpectrum A) : Spv A :=
  ofValuation
    (p.asIdeal.trivialValuation : Valuation A (WithZero (Multiplicative ℤ)))

/-- The defining equation of `trivialSection`: the point of the trivial valuation of `p`. -/
lemma trivialSection_eq_ofValuation (p : PrimeSpectrum A) :
    trivialSection p =
      ofValuation (p.asIdeal.trivialValuation : Valuation A (WithZero (Multiplicative ℤ))) := by
  rw [trivialSection]

/-- The valuative relation of a trivial-valuation point: `v(f) ≤ v(s)` holds precisely
when `f` lies in the prime or `s` does not. -/
@[simp]
lemma trivialSection_vle_iff (p : PrimeSpectrum A) (f s : A) :
    (trivialSection p).toValuativeRel.vle f s ↔ f ∈ p.asIdeal ∨ s ∉ p.asIdeal := by
  classical
  rw [trivialSection, vle_ofValuation, Ideal.trivialValuation_apply,
    Ideal.trivialValuation_apply]
  split_ifs <;> simp_all

/-- `trivialSection` is a section of the support map. -/
@[simp]
lemma suppFun_trivialSection (p : PrimeSpectrum A) : suppFun (trivialSection p) = p := by
  ext x
  rw [suppFun_asIdeal, trivialSection, supp_ofValuation, Valuation.mem_supp_iff,
    Ideal.trivialValuation_eq_zero_iff]

/-- The support of the trivial valuation `trivialSection p` is `p`. -/
@[simp]
lemma supp_trivialSection (p : PrimeSpectrum A) : (trivialSection p).supp = p.asIdeal :=
  congrArg PrimeSpectrum.asIdeal (suppFun_trivialSection p)

/-- The pullback of the trivial valuation of a prime `q` along `φ` is the trivial valuation of
`φ⁻¹(q)`. -/
@[simp]
lemma comap_trivialSection {B : Type*} [CommRing B] (φ : A →+* B) (q : PrimeSpectrum B) :
    comap φ (trivialSection q) = trivialSection (PrimeSpectrum.comap φ q) :=
  ext' fun a a' ↦ by simp [comap_vle]

/-- The preimage of a basic open under `trivialSection` is the corresponding basic open of
the prime spectrum: `trivialSection ⁻¹' Spv(A)(f/s) = D(s)`. -/
lemma trivialSection_preimage_basicOpen (f s : A) :
    trivialSection ⁻¹' basicOpen f s = (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum A)) := by
  ext p
  have h0 : (0 : A) ∈ p.asIdeal := p.asIdeal.zero_mem
  simp only [Set.mem_preimage, mem_basicOpen_iff, trivialSection_vle_iff, SetLike.mem_coe,
    PrimeSpectrum.mem_basicOpen, h0, not_true_eq_false, or_false]
  tauto

/-- `trivialSection` is continuous. -/
lemma continuous_trivialSection :
    Continuous (trivialSection : PrimeSpectrum A → Spv A) :=
  continuous_generateFrom_iff.mpr fun _ ⟨f, s, hU⟩ ↦
    hU ▸ trivialSection_preimage_basicOpen f s ▸ (PrimeSpectrum.basicOpen s).isOpen

/-- The support map is surjective; the trivial valuations provide a section. -/
theorem suppFun_surjective : Function.Surjective (suppFun : Spv A → PrimeSpectrum A) :=
  fun p ↦ ⟨trivialSection p, suppFun_trivialSection p⟩

/-- `trivialSection` is injective: the support of the trivial valuation of a prime is that prime. -/
theorem trivialSection_injective : Function.Injective (trivialSection : PrimeSpectrum A → Spv A) :=
  Function.LeftInverse.injective suppFun_trivialSection

/-- **Wedhorn, Remark 4.6(2)**: `trivialSection` is a topological embedding. Equivalently, the
support map restricts to a homeomorphism from the subspace of trivial valuations onto `Spec A`. -/
theorem isEmbedding_trivialSection :
    Topology.IsEmbedding (trivialSection : PrimeSpectrum A → Spv A) :=
  Function.LeftInverse.isEmbedding suppFun_trivialSection continuous_suppFun
    continuous_trivialSection

/-- **The trivial valuations** are the points of `Spv A` taking only the values `0` and `1`: every
element is in the support or has value exactly `1`. -/
theorem mem_range_trivialSection_iff (v : Spv A) :
    v ∈ Set.range trivialSection ↔ ∀ a : A, v.toValuativeRel.vle a 0 ∨
      v.toValuativeRel.vle 1 a ∧ v.toValuativeRel.vle a 1 := by
  constructor
  · rintro ⟨p, rfl⟩ a
    have h1 : (1 : A) ∉ p.asIdeal := (Ideal.ne_top_iff_one _).mp p.isPrime.ne_top
    simp only [trivialSection_vle_iff, p.asIdeal.zero_mem, h1, not_true_eq_false, or_false,
      not_false_eq_true, or_true, false_or, and_true]
    tauto
  · refine fun h ↦ ⟨suppFun v, ext' fun x y ↦ ?_⟩
    simp only [trivialSection_vle_iff, suppFun_asIdeal, mem_supp_iff, ← valuation_le_iff,
      map_zero, map_one] at h ⊢
    refine ⟨?_, fun hxy ↦ or_iff_not_imp_right.mpr fun hy ↦ hxy.trans (not_not.mp hy)⟩
    -- `x` has value `0`, or `y` has value `1`, which bounds every value
    rintro (hx | hy)
    · exact hx.trans zero_le
    · obtain hy' | hy' := h y
      · exact absurd hy' hy
      obtain hx | hx := h x
      · exact hx.trans zero_le
      · exact hx.2.trans hy'.1

/-- A point of `Spv A` bounded by `1` that is not a trivial valuation takes a value strictly
between `0` and `1`. -/
theorem exists_valuation_ne_zero_lt_one {v : Spv A} (hv : ∀ a, v.valuation a ≤ 1)
    (h : v ∉ Set.range trivialSection) : ∃ a, v.valuation a ≠ 0 ∧ v.valuation a < 1 := by
  rw [mem_range_trivialSection_iff] at h
  push Not at h
  obtain ⟨a, ha0, ha1⟩ := h
  rw [← valuation_le_iff, map_zero, nonpos_iff_eq_zero] at ha0
  rw [← valuation_le_iff, ← valuation_le_iff, map_one] at ha1
  exact ⟨a, ha0, lt_of_le_of_ne (hv a) fun h ↦ ha1 h.ge (hv a)⟩

end PrimeSpectrum

section RationalOpenFinset

open Set

/-! ### Rational opens with a finite numerator set -/

/-- **Wedhorn's `Spv(A)(T/s)`** for a finite set `T`: the points where every `t ∈ T` is
dominated by `s`, and `s` is not in the support. -/
def basicOpenFinset (T : Finset A) (s : A) : Set (Spv A) :=
  {v | (∀ t ∈ T, v.toValuativeRel.vle t s) ∧ ¬ v.toValuativeRel.vle s 0}

@[simp]
lemma mem_basicOpenFinset_iff (T : Finset A) (s : A) (v : Spv A) :
    v ∈ basicOpenFinset T s ↔
      (∀ t ∈ T, v.toValuativeRel.vle t s) ∧ ¬ v.toValuativeRel.vle s 0 := Iff.rfl

/-- Each numerator gives back an ordinary basic open. -/
lemma basicOpenFinset_subset_basicOpen {T : Finset A} {s t : A} (ht : t ∈ T) :
    basicOpenFinset T s ⊆ basicOpen t s :=
  fun _ hv ↦ (mem_basicOpen_iff t s _).mpr ⟨hv.1 t ht, hv.2⟩

/-- `Spv(A)(T/s)` is the finite intersection of the basic opens `Spv(A)(t/s)` for `t` ranging
over `T ∪ {s}`; the extra `s` is what carries the nonvanishing clause when `T` is empty. -/
lemma basicOpenFinset_eq_biInter (T : Finset A) (s : A) :
    basicOpenFinset T s = ⋂ t ∈ insert s (T : Set A), basicOpen t s := by
  ext v
  simp only [mem_basicOpenFinset_iff, mem_iInter, mem_basicOpen_iff, Set.mem_insert_iff,
    Finset.mem_coe]
  refine ⟨fun h t ht ↦ ?_, fun h ↦ ⟨fun t ht ↦ (h t (Or.inr ht)).1, fun hs ↦ ?_⟩⟩
  · rcases ht with rfl | ht
    · exact ⟨v.toValuativeRel.vle_refl t, h.2⟩
    · exact ⟨h.1 t ht, h.2⟩
  · exact (h s (Or.inl rfl)).2 hs

lemma isOpen_basicOpenFinset (T : Finset A) (s : A) : IsOpen (basicOpenFinset T s) := by
  rw [basicOpenFinset_eq_biInter]
  exact Set.Finite.isOpen_biInter (T.finite_toSet.insert s) fun t _ ↦ isOpen_basicOpen t s

open scoped Classical in
/-- Inserting the denominator among the numerators changes nothing: the extra condition it adds
is `v s ≤ v s`. -/
@[simp]
lemma basicOpenFinset_insert_self (T : Finset A) (s : A) :
    basicOpenFinset (insert s T) s = basicOpenFinset T s := by
  ext v
  simp only [mem_basicOpenFinset_iff, Finset.mem_insert]
  exact ⟨fun ⟨h, hs⟩ ↦ ⟨fun t ht ↦ h t (Or.inr ht), hs⟩,
    fun ⟨h, hs⟩ ↦ ⟨fun t ht ↦ ht.elim (fun e ↦ e ▸ v.toValuativeRel.vle_refl s) (h t), hs⟩⟩

open scoped Classical in
/-- **Multiplying a presentation by a unit changes nothing.** If `u` is a unit, then multiplying
every numerator and the denominator of `Spv(A)(T/s)` by `u` gives the same rational open.

No injectivity of `t ↦ t * u` is needed. -/
@[simp]
lemma basicOpenFinset_image_mul_right (T : Finset A) (s u : A) (hu : IsUnit u) :
    basicOpenFinset (T.image fun t ↦ t * u) (s * u) = basicOpenFinset T s := by
  have hu0 (v : Spv A) : ¬ v.toValuativeRel.vle u 0 :=
    @TauCeti.ValuativeRel.not_vle_zero_of_isUnit A _ v.toValuativeRel u hu
  have hmul (v : Spv A) (x y : A) :
      v.toValuativeRel.vle (x * u) (y * u) ↔ v.toValuativeRel.vle x y :=
    v.toValuativeRel.mul_vle_mul_iff_left (hu0 v)
  have hzero (v : Spv A) (x : A) :
      v.toValuativeRel.vle (x * u) 0 ↔ v.toValuativeRel.vle x 0 := by
    simpa only [zero_mul] using hmul v x 0
  ext v
  simp only [mem_basicOpenFinset_iff]
  constructor
  · rintro ⟨hT, hs⟩
    exact ⟨fun t ht ↦ (hmul v t s).mp (hT (t * u) (Finset.mem_image_of_mem (fun x ↦ x * u) ht)),
      fun h ↦ hs ((hzero v s).mpr h)⟩
  · rintro ⟨hT, hs⟩
    refine ⟨?_, fun h ↦ hs ((hzero v s).mp h)⟩
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    exact (hmul v x s).mpr (hT x hx)

open scoped Classical in
/-- A common positive power preserves the basic open on the valuation spectrum. -/
@[simp]
theorem basicOpenFinset_image_pow (T : Finset A) (s : A) {m : ℕ} (hm : m ≠ 0) :
    basicOpenFinset (T.image (· ^ m)) (s ^ m) = basicOpenFinset T s := by
  ext v
  have cmp (x : A) : v.toValuativeRel.vle (x ^ m) (s ^ m) ↔ v.toValuativeRel.vle x s := by
    rw [← valuation_le_iff, ← valuation_le_iff, map_pow, map_pow]
    exact pow_le_pow_iff_left₀ zero_le zero_le hm
  simp only [mem_basicOpenFinset_iff, Finset.forall_mem_image, cmp, vle_pow_zero_iff v s hm]

open scoped Classical in
/-- The preimage of `Spv(A)(T/s)` under `comap φ` is `Spv(B)(φ(T)/φ(s))`, the finite-numerator
form of `comap_preimage_basicOpen`. -/
lemma comap_preimage_basicOpenFinset {B : Type*} [CommRing B] (φ : A →+* B) (T : Finset A)
    (s : A) :
    comap φ ⁻¹' basicOpenFinset T s = basicOpenFinset (T.image φ) (φ s) := by
  ext v
  simp only [Set.mem_preimage, mem_basicOpenFinset_iff, comap_vle, map_zero, Finset.mem_image,
    forall_exists_index, and_imp]
  exact ⟨fun h ↦ ⟨fun _ t ht hte ↦ hte ▸ h.1 t ht, h.2⟩,
    fun h ↦ ⟨fun t ht ↦ h.1 (φ t) t ht rfl, h.2⟩⟩

open scoped Classical Pointwise in
/-- **Wedhorn's step (i) in the proof of Lemma 7.5**: the rational opens are stable under finite
intersection. Writing `Uᵢ = insert sᵢ Tᵢ` for the numerator set augmented by its own denominator,

```text
Spv(A)(T₁/s₁) ∩ Spv(A)(T₂/s₂) = Spv(A)(U₁U₂ / s₁s₂).
```

The numerator sets on the right carry their own denominators, which
`basicOpenFinset_insert_self` shows costs nothing — the same absorption `IsAdmissible` performs
for the admissibility condition. -/
@[simp]
lemma basicOpenFinset_inter (T₁ T₂ : Finset A) (s₁ s₂ : A) :
    basicOpenFinset T₁ s₁ ∩ basicOpenFinset T₂ s₂
      = basicOpenFinset (insert s₁ T₁ * insert s₂ T₂) (s₁ * s₂) := by
  rw [← basicOpenFinset_insert_self T₁ s₁, ← basicOpenFinset_insert_self T₂ s₂]
  set U₁ := insert s₁ T₁
  set U₂ := insert s₂ T₂
  have h₁ : s₁ ∈ U₁ := Finset.mem_insert_self _ _
  have h₂ : s₂ ∈ U₂ := Finset.mem_insert_self _ _
  ext v
  simp only [Set.mem_inter_iff, mem_basicOpenFinset_iff, ← mem_supp_iff,
    (instIsPrimeSupp v).mul_mem_iff_mem_or_mem, not_or]
  constructor
  · rintro ⟨⟨hT₁, hs₁⟩, ⟨hT₂, hs₂⟩⟩
    refine ⟨?_, hs₁, hs₂⟩
    rintro _ ht
    obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := Finset.mem_mul.mp ht
    exact v.toValuativeRel.mul_vle_mul (hT₁ t₁ ht₁) (hT₂ t₂ ht₂)
  · rintro ⟨hT, hs₁, hs₂⟩
    refine ⟨⟨fun t₁ ht₁ ↦ ?_, hs₁⟩, fun t₂ ht₂ ↦ ?_, hs₂⟩
    · exact v.toValuativeRel.vle_mul_cancel hs₂ (hT _ (Finset.mul_mem_mul ht₁ h₂))
    · refine v.toValuativeRel.vle_mul_cancel hs₁ ?_
      have := hT _ (Finset.mul_mem_mul h₁ ht₂)
      rwa [mul_comm s₁ t₂, mul_comm s₁ s₂] at this

open TopologicalSpace in
/-- **A basis of the valuation spectrum of a field.** The sets of points of `Spv K` whose valuation
subring contains a finite set `s ⊆ K` form a basis of the topology of `Spv K`. -/
theorem isTopologicalBasis_setOf_subset_valuationSubring {K : Type*} [Field K] :
    IsTopologicalBasis (Set.range fun s : Finset K ↦
      {w : Spv K | (s : Set K) ⊆ w.valuation.valuationSubring}) := by
  classical
  refine isTopologicalBasis_of_subbasis_of_finiteInter (le_antisymm ?_ ?_) ⟨⟨∅, by simp⟩, ?_⟩
  · -- the set of points containing `s` is the rational open `{v | v(t) ≤ 1 for t ∈ s}`
    refine le_generateFrom ?_
    rintro _ ⟨s, rfl⟩
    have hs : {w : Spv K | (s : Set K) ⊆ w.valuation.valuationSubring} = basicOpenFinset s 1 := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.subset_def, SetLike.mem_coe, mem_valuationSubring_iff_vle,
        mem_basicOpenFinset_iff, w.toValuativeRel.not_vle_one_zero, not_false_eq_true, and_true]
    exact (congrArg IsOpen hs).mpr (isOpen_basicOpenFinset s 1)
  · -- a basic open is empty or the set of points containing one element
    rw [instTopologicalSpace_eq_generateFrom]
    refine le_generateFrom ?_
    rintro _ ⟨f, s, rfl⟩
    rcases eq_or_ne s 0 with rfl | hs
    · have h : basicOpen f (0 : K) = ∅ :=
        Set.eq_empty_of_forall_notMem fun w hw ↦
          ((mem_basicOpen_iff _ _ _).mp hw).2 (w.toValuativeRel.vle_refl 0)
      exact h ▸ @isOpen_empty _ (generateFrom _)
    · refine isOpen_generateFrom_of_mem ⟨{f * s⁻¹}, ?_⟩
      ext w
      simp [mem_basicOpen_iff_mul_inv_mem hs, -mem_basicOpen_iff]
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
    exact ⟨s ∪ t, by ext w; simp [Set.union_subset_iff]⟩

end RationalOpenFinset
end ValuationSpectrum

end TauCeti

namespace ValuationSubring

open TauCeti.ValuationSpectrum

/-- The valuation subring of the point of `Spv K` given by a valuation subring `O` of a field `K`
is `O`. -/
@[simp]
theorem valuationSubring_valuation_ofValuation {K : Type*} [Field K] (O : ValuationSubring K) :
    (ofValuation O.valuation).valuation.valuationSubring = O :=
  ((Valuation.isEquiv_iff_valuationSubring _ _).mp
    (isEquiv_valuation_ofValuation O.valuation)).trans O.valuationSubring_valuation

end ValuationSubring
