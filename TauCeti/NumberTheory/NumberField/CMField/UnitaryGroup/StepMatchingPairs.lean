/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.StepMatching
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BaseChange.Integral
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.BaseChange
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.RepresentationTheory.FunLeft
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic
import TauCeti.NumberTheory.NumberField.FinitePlace.Transport
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction

/-!
# Hecke-stable sets of matching pairs

Let `E'/E` be a step for a character `μ` (`IsStep`), `σ ≠ 1` in `Gal(E'/E)`, and `S` a set of
split places of `E` that are matched (`IsMatchedPlace`). This file builds a set of matching pairs
of level `B` above `S` (`IsMatchingPairAbove`) that contains the indicator function of `B` and is
stable under the split Hecke operators at each place of `S` and at a place above it. Here `B` is
the group of elements of `G_f(E')` integral at the places above `S` and their conjugates.

The pairs are the bi-invariant pairs at a set `V` of places of `E'` with one place above each pair
`{w, conj w}`, `w ∈ S`: for `F` on `G_f(E')` invariant on both sides under the elements integral at
`V`, the pair of `F ∘ baseChange` and `F` times the indicator function of the elements integral at
the other places above the places below `V`.

## Main definitions

* `TauCeti.NumberField.IsCMField.otherConjugates`: the places outside `V` above a place below `V`.
* `TauCeti.NumberField.IsCMField.IsBiInvariantAt`: invariance on both sides under the elements
  integral at `V`.
* `TauCeti.NumberField.IsCMField.biInvariantPairs`: the bi-invariant pairs at `V`.
* `TauCeti.NumberField.IsCMField.IsHeckeStableAt`: stability under the Hecke operators
  `(T_{w,j}, T_{u,j})` of left translation.
* `TauCeti.NumberField.IsCMField.IsHeckeStableMatching`: a Hecke-stable set of matching pairs.

## Main results

* `TauCeti.NumberField.IsCMField.exists_places_above_one_side`: a set `V` with one place above
  each conjugate pair of `S`.
* `TauCeti.NumberField.IsCMField.IsStep.isMatchingPairAbove_of_mem_biInvariantPairs`: the
  bi-invariant pairs are matching pairs.
* `TauCeti.NumberField.IsCMField.isHeckeStableAt_biInvariantPairs`: the bi-invariant pairs are
  Hecke stable.
* `TauCeti.NumberField.IsCMField.IsStep.exists_isHeckeStableMatching`: Hecke-stable matchings
  exist.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti.GlobalNumberFields
open TauCeti TauCeti.finiteAdelicUnitaryGroup
open scoped NumberField.AdeleRing Pointwise

namespace TauCeti.NumberField.IsCMField

section

variable {E E' : Type*} [Field E] [NumberField E] [IsCMField E] [Field E'] [NumberField E']
  [IsCMField E'] [Algebra E E']

omit [NumberField E'] [IsCMField E'] in
/-- **One place above each conjugate pair.** Let `S` be a set of split places of `E`. There is a
set `V` of places of `E'` above `S`, with at most one place above each place of `E`, such that the
places below `V` include no place together with its conjugate and have, with their conjugates,
the same places above them as `S`. -/
theorem exists_places_above_one_side {S : Set (HeightOneSpectrum (𝓞 E))}
    (h_split : ∀ w ∈ S, w.conjPlace ≠ w) :
    ∃ V : Set (HeightOneSpectrum (𝓞 E')), (∀ u ∈ V, u.under (𝓞 E) ∈ S) ∧
      Set.InjOn (under (𝓞 E)) V ∧
      (∀ w ∈ under (𝓞 E) '' V, w.conjPlace ∉ under (𝓞 E) '' V) ∧
      placesAboveConj E E' S = placesAboveConj E E' (under (𝓞 E) '' V) := by
  classical
  -- choose `S₀ ⊆ S` meeting each pair `{w, conj w}` with `w ∈ S` once, and a place above each
  obtain ⟨S₀, hS₀, hbij⟩ := Set.exists_subset_bijOn S fun w ↦ s(w, w.conjPlace)
  choose sec hsec using under_surjective (𝓞 E) (𝓞 E')
  have himage : under (𝓞 E) '' (sec '' S₀) = S₀ := by
    rw [Set.image_image]
    simp [hsec]
  have hcover (w : HeightOneSpectrum (𝓞 E)) (hw : w ∈ S) : w ∈ S₀ ∨ w.conjPlace ∈ S₀ := by
    obtain ⟨w', hw', h⟩ := hbij.surjOn ⟨w, hw, rfl⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [.inl hw', .inr hw']
  refine ⟨sec '' S₀, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [hsec]
    exact hS₀ hw
  · rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ h
    rw [hsec, hsec] at h
    rw [h]
  · rw [himage]
    intro w hw hcw
    refine h_split w (hS₀ hw) (hbij.injOn hcw hw ?_)
    simp only [conjPlace_conjPlace, Sym2.eq_swap]
  · rw [himage]
    ext u
    simp only [mem_placesAboveConj_iff]
    constructor
    · rintro (h | h)
      · exact hcover _ h
      · rcases hcover _ h with h' | h'
        · exact .inr h'
        · rw [conjPlace_conjPlace] at h'
          exact .inl h'
    · rintro (h | h)
      exacts [.inl (hS₀ h), .inr (hS₀ h)]

/-- The places above `T` and its conjugate are the places above `T` and their conjugates. -/
theorem placesAboveConj_eq_union_preimage (T : Set (HeightOneSpectrum (𝓞 E))) :
    placesAboveConj E E' T =
      primesAbove (𝓞 E) (𝓞 E') T ∪ conjPlace ⁻¹' primesAbove (𝓞 E) (𝓞 E') T := by
  ext u
  simp [mem_placesAboveConj_iff]

variable (E) in
/-- The places of `E'` outside `V` above the same place of `E` as a place of `V`. -/
def otherConjugates (V : Set (HeightOneSpectrum (𝓞 E'))) : Set (HeightOneSpectrum (𝓞 E')) :=
  primesAbove (𝓞 E) (𝓞 E') (under (𝓞 E) '' V) \ V

omit [NumberField E] [IsCMField E] [NumberField E'] [IsCMField E'] in
/-- The defining condition of `otherConjugates`. -/
theorem mem_otherConjugates_iff {V : Set (HeightOneSpectrum (𝓞 E'))}
    {u : HeightOneSpectrum (𝓞 E')} :
    u ∈ otherConjugates E V ↔ u.under (𝓞 E) ∈ under (𝓞 E) '' V ∧ u ∉ V := by
  rw [otherConjugates, Set.mem_sdiff, mem_primesAbove_iff]

variable {n : ℕ}

/-- An element is integral at the places above the places below `V` and their conjugates exactly
when it is integral at `V` and at `otherConjugates E V`. -/
theorem integralOn_placesAboveConj_image (V : Set (HeightOneSpectrum (𝓞 E'))) :
    integralOn E' (Fin n) (placesAboveConj E E' (under (𝓞 E) '' V)) =
      integralOn E' (Fin n) V ⊓ integralOn E' (Fin n) (otherConjugates E V) := by
  rw [placesAboveConj_eq_union_preimage, integralOn_union_preimage_conjPlace, ← integralOn_union,
    otherConjugates, Set.union_sdiff_self, Set.union_eq_right.2]
  intro u hu
  exact (mem_primesAbove_iff ..).2 ⟨u, hu, rfl⟩

variable {A : Type*} [CommSemiring A]

/-- `F` is invariant on both sides under the elements integral at `V`. -/
def IsBiInvariantAt (V : Set (HeightOneSpectrum (𝓞 E')))
    (F : finiteAdelicUnitaryGroup E' (Fin n) → A) : Prop :=
  ∀ k ∈ integralOn E' (Fin n) V, ∀ g, F (k * g) = F g ∧ F (g * k) = F g

omit [CommSemiring A] in
/-- The defining condition of bi-invariance. -/
theorem isBiInvariantAt_iff {V : Set (HeightOneSpectrum (𝓞 E'))}
    {F : finiteAdelicUnitaryGroup E' (Fin n) → A} :
    IsBiInvariantAt V F ↔ ∀ k ∈ integralOn E' (Fin n) V, ∀ g, F (k * g) = F g ∧ F (g * k) = F g :=
  Iff.rfl

variable (E n A) in
/-- The pairs `(F ∘ baseChange, 1_K · F)` with `F` bi-invariant at `V` and `K` the elements
integral at `otherConjugates E V`. -/
def biInvariantPairs (V : Set (HeightOneSpectrum (𝓞 E'))) :
    Set ((finiteAdelicUnitaryGroup E (Fin n) → A) × (finiteAdelicUnitaryGroup E' (Fin n) → A)) :=
  {x | ∃ F, IsBiInvariantAt V F ∧ x = (F ∘ baseChange E E' (Fin n),
    fun g ↦ (integralOn E' (Fin n) (otherConjugates E V) : Set _).indicator 1 g * F g)}

/-- The defining condition of the bi-invariant pairs. -/
theorem mem_biInvariantPairs_iff {V : Set (HeightOneSpectrum (𝓞 E'))}
    {x : (finiteAdelicUnitaryGroup E (Fin n) → A) × (finiteAdelicUnitaryGroup E' (Fin n) → A)} :
    x ∈ biInvariantPairs E n A V ↔ ∃ F, IsBiInvariantAt V F ∧ x = (F ∘ baseChange E E' (Fin n),
      fun g ↦ (integralOn E' (Fin n) (otherConjugates E V) : Set _).indicator 1 g * F g) :=
  Iff.rfl

end

section

open Matrix Polynomial

variable {E E' : Type*} [Field E] [NumberField E] [IsCMField E] [Field E'] [NumberField E']
  [IsCMField E'] [Algebra E E'] {n : ℕ}

/-- The level at the places above `T` and their conjugates is stable under `Gal(E' / E)`. -/
theorem galoisAction_mem_integralOn_placesAboveConj (σ : E' ≃ₐ[E] E')
    {T : Set (HeightOneSpectrum (𝓞 E))} {k : finiteAdelicUnitaryGroup E' (Fin n)}
    (hk : k ∈ integralOn E' (Fin n) (placesAboveConj E E' T)) :
    galoisAction E (Fin n) σ k ∈ integralOn E' (Fin n) (placesAboveConj E E' T) := by
  rw [placesAboveConj_eq_union_preimage, integralOn_union_preimage_conjPlace,
    mem_integralOn_iff] at hk ⊢
  intro u hu
  refine (proj_galoisAction_mem_range_iff σ u k).2 (hk _ ?_)
  rw [mem_primesAbove_iff, under_smul]
  exact (mem_primesAbove_iff ..).1 hu

omit [NumberField E] [IsCMField E] [IsCMField E'] in
/-- Transporting `1 + 1_S (X - 1)` by `σ ^ i` gives `1 + 1_{σ ^ i S} (X - 1)`. -/
theorem iterate_map_one_add_indicatorOne_smul (σ : E' ≃ₐ[E] E')
    (S : Set (HeightOneSpectrum (𝓞 E'))) (i : ℕ) :
    (⇑(mapRingHom (finiteAdeleEquiv E' E' σ.toRingEquiv : 𝔸ᶠ[E'] →+* 𝔸ᶠ[E'])))^[i]
        (1 + FiniteAdeleRing.indicatorOne (K := E') S • (X - 1 : (𝔸ᶠ[E'])[X])) =
      1 + FiniteAdeleRing.indicatorOne (K := E') {u | (σ ^ i)⁻¹ • u ∈ S} •
        (X - 1 : (𝔸ᶠ[E'])[X]) := by
  induction i with
  | zero => simp only [Function.iterate_zero_apply, pow_zero, inv_one, one_smul, Set.ofPred_mem_eq]
  | succ i ih =>
    have himg : HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ.toRingEquiv) ''
        {u | (σ ^ i)⁻¹ • u ∈ S} = {u | (σ ^ (i + 1))⁻¹ • u ∈ S} := by
      ext u
      simp only [Set.mem_image, Set.mem_ofPred_eq, equivOfRingEquiv_mapRingEquiv_toRingEquiv]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rwa [pow_succ', _root_.mul_inv_rev, mul_smul, inv_smul_smul]
      · intro hu
        refine ⟨σ⁻¹ • u, ?_, smul_inv_smul σ u⟩
        rwa [pow_succ', _root_.mul_inv_rev, mul_smul] at hu
    rw [Function.iterate_succ_apply', ih]
    simp only [map_add, map_one, coe_mapRingHom, Polynomial.map_smul, Polynomial.map_sub, map_X,
      Polynomial.map_one, RingHom.coe_coe, finiteAdeleEquiv_indicatorOne, himg]

omit [IsCMField E'] in
open Classical in
/-- At `u`, `1 + 1_S (X - 1)` is `X` if `u ∈ S` and `1` otherwise. -/
theorem map_proj_one_add_indicatorOne_smul (S : Set (HeightOneSpectrum (𝓞 E')))
    (u : HeightOneSpectrum (𝓞 E')) :
    (1 + FiniteAdeleRing.indicatorOne (K := E') S • (X - 1 : (𝔸ᶠ[E'])[X])).map
        (FiniteAdeleRing.proj E' u).toRingHom = if u ∈ S then X else 1 := by
  rw [Polynomial.map_add, Polynomial.map_one, FiniteAdeleRing.map_proj_indicatorOne_smul]
  split_ifs <;> simp

variable {M : Type*} [CommGroup M]

omit [IsCMField E'] in
/-- In a step, every `σ ≠ 1` has order `[E' : E]`. -/
theorem IsStep.orderOf_eq_finrank (μ : (𝔸ᶠ[E])ˣ →* M) [IsStep E E' μ] {σ : E' ≃ₐ[E] E'}
    (hσ : σ ≠ 1) : orderOf σ = Module.finrank E E' := by
  have hp : (Nat.card (E' ≃ₐ[E] E')).Prime := by
    rw [IsGalois.card_aut_eq_finrank]
    exact Fact.out
  rcases (Nat.dvd_prime hp).1 (orderOf_dvd_natCard σ) with h | h
  · exact absurd (orderOf_eq_one_iff.1 h) hσ
  · rw [h, IsGalois.card_aut_eq_finrank]

omit [IsCMField E'] in
/-- In a step, every `σ ≠ 1` generates `Gal(E' / E)`. -/
theorem IsStep.mem_zpowers (μ : (𝔸ᶠ[E])ˣ →* M) [IsStep E E' μ] {σ : E' ≃ₐ[E] E'}
    (hσ : σ ≠ 1) (τ : E' ≃ₐ[E] E') : τ ∈ Subgroup.zpowers σ := by
  have : Fact (Nat.card (E' ≃ₐ[E] E')).Prime := ⟨by
    rw [IsGalois.card_aut_eq_finrank]
    exact Fact.out⟩
  rw [zpowers_eq_top_of_prime_card rfl hσ]
  exact Subgroup.mem_top τ

omit [NumberField E] [IsCMField E] [NumberField E'] [IsCMField E'] in
/-- If `Gal(E' / E)` acts freely on a set `V` of places meeting each fibre at most once, then at
most one `σ ^ i` with `i` below the order of `σ` carries a place of `V` to `u`. -/
theorem eq_of_inv_pow_smul_mem {σ : E' ≃ₐ[E] E'} {V : Set (HeightOneSpectrum (𝓞 E'))}
    (hV_inj : Set.InjOn (under (𝓞 E)) V)
    (h_free : ∀ v ∈ V, ∀ τ : E' ≃ₐ[E] E', τ • v = v → τ = 1) {u : HeightOneSpectrum (𝓞 E')}
    {i j : ℕ} (hi : i < orderOf σ) (hj : j < orderOf σ) (hui : (σ ^ i)⁻¹ • u ∈ V)
    (huj : (σ ^ j)⁻¹ • u ∈ V) : i = j := by
  have h_eq : (σ ^ i)⁻¹ • u = (σ ^ j)⁻¹ • u := hV_inj hui huj (by rw [under_smul, under_smul])
  have h1 : ((σ ^ j)⁻¹ * σ ^ i) • ((σ ^ i)⁻¹ • u) = (σ ^ i)⁻¹ • u := by
    rw [mul_smul, smul_inv_smul, h_eq]
  have h2 := h_free _ hui _ h1
  rw [inv_mul_eq_one, pow_inj_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2
  exact h2.symm

omit [IsCMField E] [IsCMField E'] in
/-- If `σ` generates `Gal(E' / E)`, every place above a place below `V` is `σ ^ i` of a place of
`V`, for some `i` below the order of `σ`. -/
theorem exists_inv_pow_smul_mem [IsGalois E E'] {σ : E' ≃ₐ[E] E'}
    (hgen : ∀ τ : E' ≃ₐ[E] E', τ ∈ Subgroup.zpowers σ) {V : Set (HeightOneSpectrum (𝓞 E'))}
    {u : HeightOneSpectrum (𝓞 E')} (hu : u.under (𝓞 E) ∈ under (𝓞 E) '' V) :
    ∃ i < orderOf σ, (σ ^ i)⁻¹ • u ∈ V := by
  classical
  have : Algebra.IsInvariant (𝓞 E) (𝓞 E') (E' ≃ₐ[E] E') :=
    (inferInstance : IsGaloisGroup (E' ≃ₐ[E] E') (𝓞 E) (𝓞 E')).isInvariant
  obtain ⟨v, hv, hvu⟩ := hu
  have horb : u ∈ MulAction.orbit (E' ≃ₐ[E] E') v :=
    (mem_orbit_iff_under_eq (A := 𝓞 E)).2 hvu.symm
  obtain ⟨τ, hτ⟩ := MulAction.mem_orbit_iff.1 horb
  obtain ⟨i, hi⟩ : τ ∈ Submonoid.powers σ := mem_powers_iff_mem_zpowers.2 (hgen τ)
  refine ⟨i % orderOf σ, Nat.mod_lt _ (orderOf_pos σ), ?_⟩
  have hi' : σ ^ i = τ := hi
  rw [pow_mod_orderOf, hi', ← hτ, inv_smul_smul]
  exact hv

end

section

open Matrix Polynomial

variable {E E' : Type*} [Field E] [NumberField E] [IsCMField E] [Field E'] [NumberField E']
  [IsCMField E'] [Algebra E E'] {n : ℕ} {M : Type*} [CommGroup M]

omit [IsCMField E'] in
/-- At a place above a place below `V`, the twisted norm of `1 + 1_V (X - 1)` is `X`, if
`Gal(E' / E)` acts freely on `V` and `V` meets each fibre at most once. -/
theorem IsStep.map_proj_twistedNorm_one_add_indicatorOne_smul (μ : (𝔸ᶠ[E])ˣ →* M)
    [IsStep E E' μ] {σ : E' ≃ₐ[E] E'} (hσ : σ ≠ 1) {V : Set (HeightOneSpectrum (𝓞 E'))}
    (hV_inj : Set.InjOn (under (𝓞 E)) V)
    (h_free : ∀ v ∈ V, ∀ τ : E' ≃ₐ[E] E', τ • v = v → τ = 1) {u : HeightOneSpectrum (𝓞 E')}
    (hu : u.under (𝓞 E) ∈ under (𝓞 E) '' V) :
    (MonoidHom.twistedNorm (mapRingHom (finiteAdeleEquiv E' E' σ.toRingEquiv :
      𝔸ᶠ[E'] →+* 𝔸ᶠ[E']) : (𝔸ᶠ[E'])[X] →* (𝔸ᶠ[E'])[X]) (Module.finrank E E')
        (1 + FiniteAdeleRing.indicatorOne (K := E') V • (X - 1 : (𝔸ᶠ[E'])[X]))).map
          (FiniteAdeleRing.proj E' u).toRingHom = X := by
  classical
  rw [MonoidHom.twistedNorm_eq_prod_iterate, Polynomial.map_prod,
    ← IsStep.orderOf_eq_finrank μ hσ]
  simp only [MonoidHom.coe_ofClass, iterate_map_one_add_indicatorOne_smul,
    map_proj_one_add_indicatorOne_smul, Set.mem_ofPred_eq]
  obtain ⟨i₀, hi₀, hmem⟩ := exists_inv_pow_smul_mem (IsStep.mem_zpowers μ hσ) hu
  rw [Finset.prod_eq_single_of_mem i₀ (Finset.mem_range.2 hi₀) fun j hj hne ↦ ?_]
  · simp only [hmem, ↓reduceIte]
  · rw [ite_eq_right_iff]
    intro hj
    exact absurd (eq_of_inv_pow_smul_mem hV_inj h_free (Finset.mem_range.1 ‹_›) hi₀ hj hmem) hne

variable {A : Type*} [CommSemiring A]

/-- The functions `1_K · F` of `biInvariantPairs` are invariant under twisted conjugation by the
elements integral at the places above `V` and their conjugates. -/
theorem indicator_mul_twisted_conj_eq (σ : E' ≃ₐ[E] E') {V : Set (HeightOneSpectrum (𝓞 E'))}
    {F : finiteAdelicUnitaryGroup E' (Fin n) → A} (hF : IsBiInvariantAt V F)
    {k : finiteAdelicUnitaryGroup E' (Fin n)}
    (hk : k ∈ integralOn E' (Fin n) (placesAboveConj E E' (under (𝓞 E) '' V)))
    (δ : finiteAdelicUnitaryGroup E' (Fin n)) :
    (integralOn E' (Fin n) (otherConjugates E V) : Set _).indicator 1
        (k⁻¹ * δ * galoisAction E (Fin n) σ k) * F (k⁻¹ * δ * galoisAction E (Fin n) σ k) =
      (integralOn E' (Fin n) (otherConjugates E V) : Set _).indicator 1 δ * F δ := by
  classical
  rw [isBiInvariantAt_iff] at hF
  have hσk := galoisAction_mem_integralOn_placesAboveConj σ hk
  rw [integralOn_placesAboveConj_image, Subgroup.mem_inf] at hk hσk
  have hmem : k⁻¹ * δ * galoisAction E (Fin n) σ k ∈ integralOn E' (Fin n) (otherConjugates E V) ↔
      δ ∈ integralOn E' (Fin n) (otherConjugates E V) := by
    rw [Subgroup.mul_mem_cancel_right _ hσk.2, Subgroup.mul_mem_cancel_left _ (inv_mem hk.2)]
  have hF' : F (k⁻¹ * δ * galoisAction E (Fin n) σ k) = F δ := by
    rw [(hF _ hσk.1 _).2, (hF _ (inv_mem hk.1) _).1]
  simp only [Set.indicator_apply, SetLike.mem_coe, hmem, hF', Pi.one_apply]

/-- The membership condition of the matching pairs `biInvariantPairs`: if `a` is `1` at
`otherConjugates E V` and `γ` at `V`, and `N δ = γ` with `δ` integral at `otherConjugates E V`,
then `a⁻¹ δ` is integral at the places above `V` and their conjugates. -/
theorem IsStep.inv_mul_mem_integralOn (μ : (𝔸ᶠ[E])ˣ →* M) [IsStep E E' μ] {σ : E' ≃ₐ[E] E'}
    (hσ : σ ≠ 1) {V : Set (HeightOneSpectrum (𝓞 E'))} (hV_inj : Set.InjOn (under (𝓞 E)) V)
    (h_free : ∀ v ∈ V, ∀ τ : E' ≃ₐ[E] E', τ • v = v → τ = 1)
    {γ a δ : finiteAdelicUnitaryGroup E' (Fin n)}
    (ha : a ∈ integralOn E' (Fin n) (otherConjugates E V))
    (hγa : γ⁻¹ * a ∈ integralOn E' (Fin n) V)
    (hδ : δ ∈ integralOn E' (Fin n) (otherConjugates E V))
    (hN : (galoisAction E (Fin n) σ).toMonoidHom.twistedNorm (Module.finrank E E') δ = γ) :
    a⁻¹ * δ ∈ integralOn E' (Fin n) (placesAboveConj E E' (under (𝓞 E) '' V)) := by
  set τ := (galoisAction E (Fin n) σ).toMonoidHom
  -- the conjugates `σ^[i] δ`, `0 < i < [E' : E]`, are integral at `V`
  have h_iter (i : ℕ) (hi₀ : i ≠ 0) (hi : i < Module.finrank E E') :
      (⇑τ)^[i] δ ∈ integralOn E' (Fin n) V := by
    rw [mem_integralOn_iff]
    intro u hu
    refine (proj_iterate_galoisAction_mem_range_iff σ i u δ).2 (mem_integralOn_iff.1 hδ _ ?_)
    refine mem_otherConjugates_iff.2 ⟨⟨u, hu, by rw [under_smul]⟩, fun h ↦ hi₀ ?_⟩
    rw [← IsStep.orderOf_eq_finrank μ hσ] at hi
    exact eq_of_inv_pow_smul_mem hV_inj h_free hi (orderOf_pos σ) h (by simpa using hu)
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_one_of_ne_zero
    (Fact.out : (Module.finrank E E').Prime).ne_zero
  have h_tail (m : ℕ) (hm : m ≤ q) : τ (τ.twistedNorm m δ) ∈ integralOn E' (Fin n) V := by
    induction m with
    | zero => rw [MonoidHom.twistedNorm_zero, map_one]; exact one_mem _
    | succ m ih =>
      rw [MonoidHom.twistedNorm_succ', map_mul, ← Function.iterate_succ_apply' τ]
      exact mul_mem (ih (by omega)) (h_iter _ (by omega) (by rw [hq]; omega))
  rw [hq, MonoidHom.twistedNorm_succ] at hN
  rw [integralOn_placesAboveConj_image, Subgroup.mem_inf]
  refine ⟨?_, mul_mem (inv_mem ha) hδ⟩
  have : a⁻¹ * δ = (γ⁻¹ * a)⁻¹ * (τ (τ.twistedNorm q δ))⁻¹ := by
    rw [← hN]
    group
  rw [this]
  exact mul_mem (inv_mem hγa) (inv_mem (h_tail q le_rfl))

omit [NumberField E] [IsCMField E] in
/-- The components of a root quotient of `1_B · (1 + 1_V (X - 1))`: `1` at the other places above
the places below `V`, and those of `γ` at `V`. -/
theorem mem_integralOn_of_isRootQuotient {V : Set (HeightOneSpectrum (𝓞 E'))}
    {γ a : finiteAdelicUnitaryGroup E' (Fin n)}
    (h_at : ∀ u : HeightOneSpectrum (𝓞 E'), u.under (𝓞 E) ∈ under (𝓞 E) '' V →
      (FiniteAdeleRing.proj E' u).toRingHom.mapMatrix
          (unitarySubgroupUnitsEquiv a : Matrix (Fin n) (Fin n) 𝔸ᶠ[E']) =
        aeval ((FiniteAdeleRing.proj E' u).toRingHom.mapMatrix
          (unitarySubgroupUnitsEquiv γ : Matrix (Fin n) (Fin n) 𝔸ᶠ[E']))
          ((1 + FiniteAdeleRing.indicatorOne (K := E') V • (X - 1 : (𝔸ᶠ[E'])[X])).map
            (FiniteAdeleRing.proj E' u).toRingHom)) :
    a ∈ integralOn E' (Fin n) (otherConjugates E V) ∧ γ⁻¹ * a ∈ integralOn E' (Fin n) V := by
  classical
  refine ⟨mem_integralOn_iff.2 fun u hu ↦ ?_, mem_integralOn_iff.2 fun u hu ↦ ?_⟩
  · obtain ⟨hu₁, hu₂⟩ := mem_otherConjugates_iff.1 hu
    have h := h_at u hu₁
    simp only [map_proj_one_add_indicatorOne_smul, hu₂, ↓reduceIte, aeval_one,
      ← coe_proj_eq_mapMatrix] at h
    rw [show proj E' (Fin n) u a = 1 from Units.ext h]
    exact one_mem _
  · have h := h_at u ⟨u, hu, rfl⟩
    simp only [map_proj_one_add_indicatorOne_smul, hu, ↓reduceIte, aeval_X,
      ← coe_proj_eq_mapMatrix] at h
    rw [map_mul, map_inv, show proj E' (Fin n) u a = proj E' (Fin n) u γ from Units.ext h,
      inv_mul_cancel]
    exact one_mem _

/-- **Bi-invariant pairs are matching pairs.** Let `E' / E` be a step for `μ`, `σ ≠ 1`, and `V` a
set of places of `E'` above matched places, with at most one place above each place of `E`, such
that the places below `V` include no place together with its conjugate. Then every pair of
`biInvariantPairs E n A V` is a matching pair above the places below `V`, at the level of the
elements integral at the places above them and their conjugates. -/
theorem IsStep.isMatchingPairAbove_of_mem_biInvariantPairs (μ : (𝔸ᶠ[E])ˣ →* M)
    [IsStep E E' μ] {σ : E' ≃ₐ[E] E'} (hσ : σ ≠ 1) {V : Set (HeightOneSpectrum (𝓞 E'))}
    (h_matched : ∀ v ∈ V, IsMatchedPlace E' μ (v.under (𝓞 E)))
    (hV_inj : Set.InjOn (under (𝓞 E)) V)
    (hV_side : ∀ w ∈ under (𝓞 E) '' V, w.conjPlace ∉ under (𝓞 E) '' V)
    {x : (finiteAdelicUnitaryGroup E (Fin n) → A) × (finiteAdelicUnitaryGroup E' (Fin n) → A)}
    (hx : x ∈ biInvariantPairs E n A V) :
    IsMatchingPairAbove σ μ (under (𝓞 E) '' V)
      (integralOn E' (Fin n) (placesAboveConj E E' (under (𝓞 E) '' V))) x.1 x.2 := by
  classical
  obtain ⟨F, hF, rfl⟩ := mem_biInvariantPairs_iff.1 hx
  have h_free (v : HeightOneSpectrum (𝓞 E')) (hv : v ∈ V) (τ : E' ≃ₐ[E] E') (h : τ • v = v) :
      τ = 1 := by_contra fun hne ↦ ((isMatchedPlace_iff.1 (h_matched v hv)).2 v rfl).2 τ hne h
  have : NeZero (Module.finrank E E') := ⟨(Fact.out : (Module.finrank E E').Prime).ne_zero⟩
  have hμ_loc :
      ∀ w ∈ under (𝓞 E) '' V, ∀ x, μ (FiniteAdeleRing.unitsOfAdicCompletion E w x) = 1 := by
    rintro _ ⟨v, hv, rfl⟩
    exact (isMatchedPlace_iff.1 (h_matched v hv)).1
  have h_one (u : HeightOneSpectrum (𝓞 E')) (hu : u.under (𝓞 E) ∉ under (𝓞 E) '' V) :
      (1 + FiniteAdeleRing.indicatorOne (K := E') V • (X - 1 : (𝔸ᶠ[E'])[X])).map
        (FiniteAdeleRing.proj E' u).toRingHom = 1 := by
    simp only [map_proj_one_add_indicatorOne_smul, show u ∉ V from fun h ↦ hu ⟨u, h, rfl⟩,
      ↓reduceIte]
  refine (isMatchingPairAbove_iff.trans Matrix.isMatchingPair_iff).2 ⟨?_, fun P _ _ ↦
    ⟨1 + FiniteAdeleRing.indicatorOne (K := E') V • (X - 1 : (𝔸ᶠ[E'])[X]), ?_⟩⟩
  · rintro _ ⟨k, hk, rfl⟩ δ
    obtain ⟨δ, rfl⟩ := unitarySubgroupUnitsEquiv.surjective δ
    simpa only [MulEquiv.coe_toMonoidHom, Function.comp_apply,
      ← unitarySubgroupUnitsEquiv_galoisAction, ← map_inv, ← map_mul,
      MulEquiv.symm_apply_apply] using indicator_mul_twisted_conj_eq σ hF hk δ
  obtain ⟨h_root, h_at⟩ := IsStep.isNormRoot_of_one_side (n := Fin n) (P := P) σ hμ_loc hV_side
    h_one fun u hu ↦ by
      rw [IsStep.map_proj_twistedNorm_one_add_indicatorOne_smul μ hσ hV_inj h_free hu, sub_self]
      exact dvd_zero _
  refine ⟨h_root, fun γ a _ ha ↦ ?_⟩
  obtain ⟨γ, rfl⟩ := unitarySubgroupUnitsEquiv.surjective γ
  obtain ⟨a, rfl⟩ := unitarySubgroupUnitsEquiv.surjective a
  obtain ⟨haA, hγaV⟩ := mem_integralOn_of_isRootQuotient (h_at _ _ ha)
  rw [isBiInvariantAt_iff] at hF
  refine ⟨fun g hg _ ↦ ?_, fun δ hδN hδ0 ↦ ?_⟩
  · have hg' : baseChange E E' (Fin n) g = γ := unitarySubgroupUnitsEquiv.injective hg
    have hFa : F a = F γ := by rw [← mul_inv_cancel_left γ a, (hF _ hγaV _).2]
    simp only [Function.comp_apply, MulEquiv.symm_apply_apply, hg', Set.indicator_apply,
      SetLike.mem_coe, haA, ↓reduceIte, Pi.one_apply, one_mul, hFa]
  obtain ⟨δ, rfl⟩ := unitarySubgroupUnitsEquiv.surjective δ
  have hN : (galoisAction E (Fin n) σ).toMonoidHom.twistedNorm (Module.finrank E E') δ = γ :=
    unitarySubgroupUnitsEquiv.injective <| (MonoidHom.map_twistedNorm
      (unitarySubgroupUnitsEquiv : finiteAdelicUnitaryGroup E' (Fin n) ≃* _).toMonoidHom
      (τ := (galoisAction E (Fin n) σ).toMonoidHom)
      (fun g ↦ unitarySubgroupUnitsEquiv_galoisAction σ g) _ δ).trans hδN
  have hδA : δ ∈ integralOn E' (Fin n) (otherConjugates E V) := by
    by_contra h
    exact hδ0 (by simp only [Function.comp_apply, MulEquiv.symm_apply_apply, Set.indicator_apply,
      SetLike.mem_coe, h, ↓reduceIte, zero_mul])
  exact ⟨a⁻¹ * δ, IsStep.inv_mul_mem_integralOn μ hσ hV_inj h_free haA hγaV hδA hN, by simp⟩

end

section

open Representation HeckeRing.GLn

variable {E E' : Type*} [Field E] [NumberField E] [IsCMField E] [Field E'] [NumberField E']
  [IsCMField E'] [Algebra E E'] {n : ℕ} {A : Type*} [CommSemiring A]

variable (A) in
/-- A set `St` of pairs `(f, φ)` of functions on `G_f(E)` and `G_f(E')` is **Hecke stable at**
`(w, u)` if it is stable under `(T_{w,j}, T_{u,j})` for every `j`, the Hecke operators of left
translation. The condition is empty unless `w` and `u` are split. -/
def IsHeckeStableAt
    (St : Set ((finiteAdelicUnitaryGroup E (Fin n) → A) ×
      (finiteAdelicUnitaryGroup E' (Fin n) → A)))
    (w : HeightOneSpectrum (𝓞 E)) (u : HeightOneSpectrum (𝓞 E')) : Prop :=
  ∀ x ∈ St, ∀ (hw : w.conjPlace ≠ w) (hu : u.conjPlace ≠ u) (j : ℕ),
    ((funLeft (trivial A (finiteAdelicUnitaryGroup E (Fin n)) A)
        (finiteAdelicUnitaryGroup E (Fin n))).splitHeckeOperator w hw j x.1,
      (funLeft (trivial A (finiteAdelicUnitaryGroup E' (Fin n)) A)
        (finiteAdelicUnitaryGroup E' (Fin n))).splitHeckeOperator u hu j x.2) ∈ St

omit [Algebra E E'] in
/-- The defining condition of Hecke stability. -/
theorem isHeckeStableAt_iff
    {St : Set ((finiteAdelicUnitaryGroup E (Fin n) → A) ×
      (finiteAdelicUnitaryGroup E' (Fin n) → A))}
    {w : HeightOneSpectrum (𝓞 E)} {u : HeightOneSpectrum (𝓞 E')} :
    IsHeckeStableAt A St w u ↔ ∀ x ∈ St, ∀ (hw : w.conjPlace ≠ w) (hu : u.conjPlace ≠ u) (j : ℕ),
      ((funLeft (trivial A (finiteAdelicUnitaryGroup E (Fin n)) A)
          (finiteAdelicUnitaryGroup E (Fin n))).splitHeckeOperator w hw j x.1,
        (funLeft (trivial A (finiteAdelicUnitaryGroup E' (Fin n)) A)
          (finiteAdelicUnitaryGroup E' (Fin n))).splitHeckeOperator u hu j x.2) ∈ St :=
  Iff.rfl

/-- Let `V` meet each fibre at most once, with no place below `V` together with its conjugate, and
let `u` lie in `V` or be conjugate to a place of `V`. Then a place of `V` above the place `w` below
`u` or above `conj w` is `u` or `conj u`. -/
theorem mem_pair_of_under_mem_pair {V : Set (HeightOneSpectrum (𝓞 E'))}
    (hV_inj : Set.InjOn (under (𝓞 E)) V)
    (hV_side : ∀ w ∈ under (𝓞 E) '' V, w.conjPlace ∉ under (𝓞 E) '' V)
    {u : HeightOneSpectrum (𝓞 E')} (hu_conj : u ∈ V ∨ u.conjPlace ∈ V)
    {v : HeightOneSpectrum (𝓞 E')} (hv : v ∈ V)
    (hvw : v.under (𝓞 E) ∈ ({u.under (𝓞 E), (u.under (𝓞 E)).conjPlace} : Set _)) :
    v ∈ ({u, u.conjPlace} : Set _) := by
  have hconj : u.conjPlace.under (𝓞 E) = (u.under (𝓞 E)).conjPlace :=
    under_conjPlace_eq_conjPlace_under u
  rcases hu_conj with huV | huV <;> rcases hvw with h | h
  · exact .inl (hV_inj hv huV h)
  · exact absurd (show (u.under (𝓞 E)).conjPlace ∈ under (𝓞 E) '' V from ⟨v, hv, h⟩)
      (hV_side _ ⟨u, huV, rfl⟩)
  · refine absurd (show u.under (𝓞 E) ∈ under (𝓞 E) '' V from ⟨v, hv, h⟩) ?_
    have := hV_side _ ⟨_, huV, rfl⟩
    rwa [hconj, conjPlace_conjPlace] at this
  · exact .inr (hV_inj hv huV (h.trans hconj.symm))

/-- With `V` and `u` as in `mem_pair_of_under_mem_pair`, the elements supported at the places above
`w` and `conj w` other than `u` and `conj u`, for `w` below `u`, are integral at `V`. -/
theorem supportedOn_sdiff_le_integralOn {V : Set (HeightOneSpectrum (𝓞 E'))}
    (hV_inj : Set.InjOn (under (𝓞 E)) V)
    (hV_side : ∀ w ∈ under (𝓞 E) '' V, w.conjPlace ∉ under (𝓞 E) '' V)
    {u : HeightOneSpectrum (𝓞 E')} (hu_conj : u ∈ V ∨ u.conjPlace ∈ V) :
    supportedOn E' (Fin n) (primesAbove (𝓞 E) (𝓞 E')
        {u.under (𝓞 E), (u.under (𝓞 E)).conjPlace} \ {u, u.conjPlace}) ≤
      integralOn E' (Fin n) V := fun k hk ↦ mem_integralOn_iff.2 fun v hv ↦ by
  have hvS : v ∉ primesAbove (𝓞 E) (𝓞 E') {u.under (𝓞 E), (u.under (𝓞 E)).conjPlace} \
      {u, u.conjPlace} := fun hvS ↦
    hvS.2 (mem_pair_of_under_mem_pair hV_inj hV_side hu_conj hv
      ((mem_primesAbove_iff _ _ _ _).1 hvS.1))
  rw [mem_supportedOn_iff.1 hk v hvS]
  exact one_mem _

/-- With `V` and `u` as in `mem_pair_of_under_mem_pair` and `u` above a split place, the elements
supported at `u` and `conj u` are integral at `otherConjugates E V`. -/
theorem supportedOn_pair_le_integralOn_otherConjugates {V : Set (HeightOneSpectrum (𝓞 E'))}
    (hV_inj : Set.InjOn (under (𝓞 E)) V)
    (hV_side : ∀ w ∈ under (𝓞 E) '' V, w.conjPlace ∉ under (𝓞 E) '' V)
    {u : HeightOneSpectrum (𝓞 E')} (hu_conj : u ∈ V ∨ u.conjPlace ∈ V)
    (hw : (u.under (𝓞 E)).conjPlace ≠ u.under (𝓞 E)) :
    supportedOn E' (Fin n) {u, u.conjPlace} ≤
      integralOn E' (Fin n) (otherConjugates E V) := fun k hk ↦ mem_integralOn_iff.2 fun v hv ↦ by
  have hconj : u.conjPlace.under (𝓞 E) = (u.under (𝓞 E)).conjPlace :=
    under_conjPlace_eq_conjPlace_under u
  have hvu : v ∉ ({u, u.conjPlace} : Set _) := by
    intro hmem
    obtain ⟨⟨v', hv', hv'v⟩, hvV⟩ := mem_otherConjugates_iff.1 hv
    have hv'w : v'.under (𝓞 E) ∈ ({u.under (𝓞 E), (u.under (𝓞 E)).conjPlace} : Set _) := by
      rcases hmem with rfl | rfl
      · exact .inl hv'v
      · exact .inr (hv'v.trans hconj)
    rcases mem_pair_of_under_mem_pair hV_inj hV_side hu_conj hv' hv'w with h1 | h1 <;>
      rcases hmem with h2 | h2
    · exact hvV (by rw [h2, ← h1]; exact hv')
    · exact hw (by rw [← hconj, ← h2, ← hv'v, h1])
    · exact hw (by rw [← hconj, ← h1, hv'v, h2])
    · exact hvV (by rw [h2, ← h1]; exact hv')
  rw [mem_supportedOn_iff.1 hk v hvu]
  exact one_mem _

/-- **The bi-invariant pairs are Hecke stable.** Let `V` be a set of places of `E'` meeting each
fibre at most once, whose places below include no place together with its conjugate, and let `u`
lie in `V` or be conjugate to a place of `V`, with `E_w → E'_u` bijective for `w` below `u`. Then
`biInvariantPairs E n A V` is Hecke stable at `(w, u)`. -/
theorem isHeckeStableAt_biInvariantPairs {V : Set (HeightOneSpectrum (𝓞 E'))}
    (hV_inj : Set.InjOn (under (𝓞 E)) V)
    (hV_side : ∀ w ∈ under (𝓞 E) '' V, w.conjPlace ∉ under (𝓞 E) '' V)
    {u : HeightOneSpectrum (𝓞 E')} (hu_conj : u ∈ V ∨ u.conjPlace ∈ V)
    (hbij : Function.Bijective (adicCompletionExtension E E' (u.under (𝓞 E)) u)) :
    IsHeckeStableAt A (biInvariantPairs E n A V) (u.under (𝓞 E)) u := by
  classical
  rintro _ hx hw hu j
  obtain ⟨F, hF, rfl⟩ := mem_biInvariantPairs_iff.1 hx
  rw [isBiInvariantAt_iff] at hF
  set ρ' := funLeft (trivial A (finiteAdelicUnitaryGroup E' (Fin n)) A)
    (finiteAdelicUnitaryGroup E' (Fin n)) with hρ'
  have hL' (k g : finiteAdelicUnitaryGroup E' (Fin n))
      (φ : finiteAdelicUnitaryGroup E' (Fin n) → A) : ρ' k φ g = φ (k⁻¹ * g) := by
    simp [hρ']
  -- elements integral at `V` are integral at `u`
  have h_at_u {k : finiteAdelicUnitaryGroup E' (Fin n)} (hk : k ∈ integralOn E' (Fin n) V) :
      proj E' (Fin n) u k ∈
        integralGL (u.adicCompletionIntegers E') (u.adicCompletion E') (Fin n) := by
    rcases hu_conj with huV | huV
    · exact mem_integralOn_iff.1 hk u huV
    · rw [← integralOn_preimage_conjPlace] at hk
      exact mem_integralOn_iff.1 hk u huV
  have hF_sph : F ∈ ρ'.splitSphericalVectors u hu := by
    refine (mem_splitSphericalVectors_iff hu).2 fun g hg ↦ funext fun x ↦ ?_
    rw [hL']
    exact (hF _ (integralAdelicUnitaryGroup_le_integralOn _ <|
      sphericalSubgroup_le_integralAdelicUnitaryGroup hu (inv_mem hg)) x).1
  set B := integralOn E' (Fin n) (otherConjugates E V)
  refine mem_biInvariantPairs_iff.2 ⟨ρ'.splitHeckeOperator u hu j F,
    isBiInvariantAt_iff.2 fun k hk g ↦ ⟨?_, ?_⟩, Prod.ext ?_ ?_⟩
  · have h := splitHeckeOperator_apply_comm_of_proj_mem hu hF_sph (h_at_u (inv_mem hk)) j
    rw [show ρ' k⁻¹ F = F from funext fun x ↦ by
      rw [hL', inv_inv]; exact (hF k hk x).1] at h
    have := congrFun h g
    rw [hL', inv_inv] at this
    exact this.symm
  · have h := map_splitHeckeOperator_apply (ρ := ρ') (ρ' := ρ') hu
      (LinearMap.funLeft A A (· * k)) (fun x y ↦ by ext; simp [hL', mul_assoc]) j F
    rw [show LinearMap.funLeft A A (· * k) F = F from funext fun x ↦ (hF k hk x).2] at h
    exact congrFun h g
  · dsimp only
    rw [splitHeckeOperator_funLeft_comp, splitHeckeOperator_comp_baseChange_apply hu hw hbij
      hF_sph (fun k hk ↦ funext fun x ↦ by
        rw [hL']
        exact (hF _ (inv_mem (supportedOn_sdiff_le_integralOn hV_inj hV_side hu_conj hk)) x).1) j]
  · -- multiplication by the indicator of `B` commutes with translations at `u`
    have h := map_splitHeckeOperator_apply (ρ := ρ') (ρ' := ρ') hu
      (LinearMap.mulLeft A ((B : Set _).indicator 1)) (fun x y ↦ by
        ext z
        have := Subgroup.mul_mem_cancel_left B
          (inv_mem (supportedOn_pair_le_integralOn_otherConjugates hV_inj hV_side hu_conj hw
            (ofSplitPlace_mem_supportedOn hu x))) (y := z)
        simp only [LinearMap.mulLeft_apply, Pi.mul_apply, hL', Set.indicator_apply,
          SetLike.mem_coe, this, Pi.one_apply]) j F
    exact h.symm
end

section

open Matrix

variable {E E' : Type*} [Field E] [NumberField E] [IsCMField E] [Field E'] [NumberField E']
  [IsCMField E'] [Algebra E E'] {n : ℕ} {A : Type*} [CommSemiring A] {M : Type*} [CommGroup M]

variable (A) in
/-- A **Hecke-stable matching** of level `B` above `S`: a set `St` of pairs of functions on
`G_f(E)` and `G_f(E')`, all matching pairs of level `B` above `S`, which contains the indicator
function of `B` paired with its composition with base change, and which is Hecke stable at each
`w ∈ S` and some place above `w`. -/
structure IsHeckeStableMatching (σ : E' ≃ₐ[E] E') (μ : (𝔸ᶠ[E])ˣ →* M)
    (S : Set (HeightOneSpectrum (𝓞 E))) (B : Subgroup (finiteAdelicUnitaryGroup E' (Fin n)))
    (St : Set ((finiteAdelicUnitaryGroup E (Fin n) → A) ×
      (finiteAdelicUnitaryGroup E' (Fin n) → A))) : Prop where
  /-- `St` contains the indicator function of `B`, paired with its composition with base
  change. -/
  indicator_mem :
    ((B : Set _).indicator 1 ∘ baseChange E E' (Fin n), (B : Set _).indicator 1) ∈ St
  /-- Every member of `St` is a matching pair of level `B` above `S`. -/
  isMatchingPairAbove : ∀ x ∈ St, IsMatchingPairAbove σ μ S B x.1 x.2
  /-- Above each `w ∈ S` there is a place `u` such that `St` is Hecke stable at `(w, u)`. -/
  exists_isHeckeStableAt : ∀ w ∈ S, ∃ u, u.under (𝓞 E) = w ∧ IsHeckeStableAt A St w u

/-- A place `w` of `E` below or conjugate to a place below `V` lies below a place of `E'` in `V`
or conjugate to a place of `V`. -/
theorem exists_under_eq_and_mem_or_conjPlace_mem {V : Set (HeightOneSpectrum (𝓞 E'))}
    {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ under (𝓞 E) '' V ∪ conjPlace ⁻¹' (under (𝓞 E) '' V)) :
    ∃ u : HeightOneSpectrum (𝓞 E'), u.under (𝓞 E) = w ∧ (u ∈ V ∨ u.conjPlace ∈ V) := by
  rcases hw with ⟨v, hv, hvw⟩ | ⟨v, hv, hvw⟩
  · exact ⟨v, hvw, .inl hv⟩
  · refine ⟨v.conjPlace, ?_, .inr (by rwa [conjPlace_conjPlace])⟩
    rw [under_conjPlace_eq_conjPlace_under, hvw, conjPlace_conjPlace]

variable (A) in
/-- **Hecke-stable matchings exist.** Let `E' / E` be a step for `μ`, `σ ≠ 1` in `Gal(E' / E)`,
and `S` a set of split places of `E` that are matched. Then there is a Hecke-stable matching of
level `B` above `S`, where `B` is the group of elements integral at the places above `S` and their
conjugates. -/
theorem IsStep.exists_isHeckeStableMatching (μ : (𝔸ᶠ[E])ˣ →* M) [IsStep E E' μ]
    {σ : E' ≃ₐ[E] E'} (hσ : σ ≠ 1) {S : Set (HeightOneSpectrum (𝓞 E))}
    (h_split : ∀ w ∈ S, w.conjPlace ≠ w) (h_matched : ∀ w ∈ S, IsMatchedPlace E' μ w) :
    ∃ St, IsHeckeStableMatching A σ μ S (integralOn E' (Fin n) (placesAboveConj E E' S)) St := by
  classical
  obtain ⟨V, hV, hV_inj, hV_side, hV_conj⟩ := exists_places_above_one_side (E' := E') h_split
  have h_ind : IsBiInvariantAt V ((integralOn E' (Fin n) V :
      Set (finiteAdelicUnitaryGroup E' (Fin n))).indicator
      (1 : finiteAdelicUnitaryGroup E' (Fin n) → A)) :=
    isBiInvariantAt_iff.2 fun k hk g ↦ by
      simp only [Set.indicator_apply, SetLike.mem_coe, Subgroup.mul_mem_cancel_left _ hk,
        Subgroup.mul_mem_cancel_right _ hk, and_self, Pi.one_apply]
  -- an element from `E` integral at `V` is integral at the other conjugates
  have h_int (g : finiteAdelicUnitaryGroup E (Fin n))
      (hg : baseChange E E' (Fin n) g ∈ integralOn E' (Fin n) V) :
      baseChange E E' (Fin n) g ∈ integralOn E' (Fin n) (otherConjugates E V) :=
    mem_integralOn_iff.2 fun u hu ↦ by
      obtain ⟨⟨v, hv, hvu⟩, -⟩ := mem_otherConjugates_iff.1 hu
      have h := mem_integralOn_iff.1 hg v hv
      rw [proj_baseChange_mem_range_iff, hvu] at h
      rwa [proj_baseChange_mem_range_iff]
  refine ⟨biInvariantPairs E n A V, ⟨?_, fun x hx ↦ ?_, fun w hw ↦ ?_⟩⟩
  · refine mem_biInvariantPairs_iff.2 ⟨_, h_ind, ?_⟩
    rw [hV_conj, integralOn_placesAboveConj_image]
    refine Prod.ext (funext fun g ↦ ?_) (funext fun g ↦ ?_)
    · by_cases hg : baseChange E E' (Fin n) g ∈ integralOn E' (Fin n) V
      · simp only [Function.comp_apply, Set.indicator_apply, SetLike.mem_coe, Subgroup.mem_inf,
          hg, h_int g hg, and_self, ↓reduceIte, Pi.one_apply]
      · simp only [Function.comp_apply, Set.indicator_apply, SetLike.mem_coe, Subgroup.mem_inf,
          hg, false_and, ↓reduceIte]
    · by_cases hg : g ∈ integralOn E' (Fin n) V <;>
        by_cases hg' : g ∈ integralOn E' (Fin n) (otherConjugates E V) <;>
        simp only [Set.indicator_apply, SetLike.mem_coe, Subgroup.mem_inf, hg, hg', and_self,
          and_false, false_and, ↓reduceIte, Pi.one_apply, mul_one, mul_zero]
  · refine isMatchingPairAbove_iff.2 ?_
    rw [hV_conj]
    exact isMatchingPairAbove_iff.1 (IsStep.isMatchingPairAbove_of_mem_biInvariantPairs μ hσ
      (fun v hv ↦ h_matched _ (hV v hv)) hV_inj hV_side hx)
  · -- a place above `w` in `V` or conjugate to a place of `V`
    obtain ⟨u₀, hu₀⟩ := under_surjective (𝓞 E) (𝓞 E') w
    have h₀ : u₀ ∈ placesAboveConj E E' (under (𝓞 E) '' V) :=
      hV_conj ▸ mem_placesAboveConj_iff.2 (.inl (by rw [hu₀]; exact hw))
    obtain ⟨u, rfl, hu_conj⟩ := exists_under_eq_and_mem_or_conjPlace_mem (V := V) (w := w)
      (by rw [← hu₀]; exact mem_placesAboveConj_iff.1 h₀)
    have h_free := ((isMatchedPlace_iff.1 (h_matched _ hw)).2 u rfl).2
    have hbij := adicCompletionExtension_bijective_of_stabilizer_eq_bot (u.under (𝓞 E)) u <| by
      rw [← stabilizer_eq_stabilizer_asIdeal]
      exact eq_bot_iff.2 fun τ hτ ↦ Subgroup.mem_bot.2 <|
        by_contra fun hne ↦ h_free τ hne (MulAction.mem_stabilizer_iff.1 hτ)
    exact ⟨u, rfl, isHeckeStableAt_biInvariantPairs hV_inj hV_side hu_conj hbij⟩

end

end TauCeti.NumberField.IsCMField
