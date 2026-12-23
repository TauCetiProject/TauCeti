/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.StepMatching.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BaseChange.Integral
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.BaseChange
public import TauCeti.Algebra.Group.Subgroup.BiInvariant
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IntegralOn
public import TauCeti.RepresentationTheory.FunLeft
import TauCeti.Data.Set.Function
import TauCeti.FieldTheory.Galois.Cyclic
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

* `TauCeti.NumberField.IsCMField.otherPlacesAbove`: the places outside `V` above a place below
  `V`.
* `TauCeti.NumberField.IsCMField.biInvariantPairs`: the bi-invariant pairs at `V`, for the
  functions `Subgroup.BiInvariant` under the elements integral at `V`.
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

## References

Adapted from `New.biInvariantPairs`, `New.IsHeckeStableAt`, `New.IsHeckeStableMatching`,
`New.isMatchingPairAbove_of_mem_biInvariantPairs`, `New.isHeckeStableAt_biInvariantPairs` and
`New.exists_isHeckeStableMatching` in `src/Lib/GaloisRep/BaseChange/StepMatchingPairs.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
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
places below `V` include no place together with its conjugate and have, with their conjugates, the
same places above them as `S` with its conjugates. -/
theorem exists_places_above_one_side {S : Set (HeightOneSpectrum (𝓞 E))}
    (h_split : ∀ w ∈ S, w.conjPlace ≠ w) :
    ∃ V : Set (HeightOneSpectrum (𝓞 E')), (∀ u ∈ V, u.under (𝓞 E) ∈ S) ∧
      Set.InjOn (under (𝓞 E)) V ∧
      (∀ w ∈ under (𝓞 E) '' V, w.conjPlace ∉ under (𝓞 E) '' V) ∧
      placesAboveConj E E' S = placesAboveConj E E' (under (𝓞 E) '' V) := by
  have hinv : Function.Involutive (conjPlace : HeightOneSpectrum (𝓞 E) → _) := conjPlace_conjPlace
  obtain ⟨V, h₁, h₂, h₃, h₄⟩ := Set.exists_subset_one_side_of_involutive (f := under (𝓞 E))
    (fun w _ ↦ under_surjective (𝓞 E) (𝓞 E') w) hinv h_split
  refine ⟨V, h₁, h₂, h₃, Set.ext fun u ↦ ?_⟩
  have h := Set.ext_iff.1 h₄ (u.under (𝓞 E))
  rw [hinv.image_eq_preimage_symm] at h
  simpa only [mem_placesAboveConj_iff, Set.mem_union, Set.mem_preimage] using h

/-- The places above `T` and its conjugate are the places above `T` and their conjugates. -/
theorem placesAboveConj_eq_union_preimage (T : Set (HeightOneSpectrum (𝓞 E))) :
    placesAboveConj E E' T =
      primesAbove (𝓞 E) (𝓞 E') T ∪ conjPlace ⁻¹' primesAbove (𝓞 E) (𝓞 E') T := by
  ext u
  simp [mem_placesAboveConj_iff]

variable (E) in
/-- The places of `E'` outside `V` above the same place of `E` as a place of `V`. -/
def otherPlacesAbove (V : Set (HeightOneSpectrum (𝓞 E'))) : Set (HeightOneSpectrum (𝓞 E')) :=
  primesAbove (𝓞 E) (𝓞 E') (under (𝓞 E) '' V) \ V

omit [NumberField E] [IsCMField E] [NumberField E'] [IsCMField E'] in
/-- The defining condition of `otherPlacesAbove`. -/
@[simp]
theorem mem_otherPlacesAbove_iff {V : Set (HeightOneSpectrum (𝓞 E'))}
    {u : HeightOneSpectrum (𝓞 E')} :
    u ∈ otherPlacesAbove E V ↔ u.under (𝓞 E) ∈ under (𝓞 E) '' V ∧ u ∉ V := by
  rw [otherPlacesAbove, Set.mem_sdiff, mem_primesAbove_iff]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An element is integral at the places above the places below `V` and their conjugates exactly
when it is integral at `V` and at `otherPlacesAbove E V`. -/
theorem integralOn_placesAboveConj_image (V : Set (HeightOneSpectrum (𝓞 E'))) :
    integralOn E' ι (placesAboveConj E E' (under (𝓞 E) '' V)) =
      integralOn E' ι V ⊓ integralOn E' ι (otherPlacesAbove E V) := by
  rw [placesAboveConj_eq_union_preimage, integralOn_union_preimage_conjPlace, ← integralOn_union,
    otherPlacesAbove, Set.union_sdiff_self, Set.union_eq_right.2]
  intro u hu
  exact (mem_primesAbove_iff ..).2 ⟨u, hu, rfl⟩

variable {A : Type*} [CommSemiring A]

variable (E ι A) in
/-- The pairs `(F ∘ baseChange, 1_K · F)` with `F` bi-invariant at `V` and `K` the elements
integral at `otherPlacesAbove E V`. -/
def biInvariantPairs (V : Set (HeightOneSpectrum (𝓞 E'))) :
    Set ((finiteAdelicUnitaryGroup E ι → A) × (finiteAdelicUnitaryGroup E' ι → A)) :=
  {x | ∃ F, (integralOn E' ι V).BiInvariant F ∧ x = (F ∘ baseChange E E' ι,
    fun g ↦ (integralOn E' ι (otherPlacesAbove E V) : Set _).indicator 1 g * F g)}

/-- The defining condition of the bi-invariant pairs. -/
theorem mem_biInvariantPairs_iff {V : Set (HeightOneSpectrum (𝓞 E'))}
    {x : (finiteAdelicUnitaryGroup E ι → A) × (finiteAdelicUnitaryGroup E' ι → A)} :
    x ∈ biInvariantPairs E ι A V ↔ ∃ F, (integralOn E' ι V).BiInvariant F ∧
      x = (F ∘ baseChange E E' ι,
        fun g ↦ (integralOn E' ι (otherPlacesAbove E V) : Set _).indicator 1 g * F g) :=
  Iff.rfl

end

section

open Matrix Polynomial

variable {E E' : Type*} [Field E] [NumberField E] [IsCMField E] [Field E'] [NumberField E']
  [IsCMField E'] [Algebra E E'] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The level at the places above `T` and their conjugates is stable under `Gal(E' / E)`. -/
theorem galoisAction_mem_integralOn_placesAboveConj (σ : E' ≃ₐ[E] E')
    {T : Set (HeightOneSpectrum (𝓞 E))} {k : finiteAdelicUnitaryGroup E' ι}
    (hk : k ∈ integralOn E' ι (placesAboveConj E E' T)) :
    galoisAction E ι σ k ∈ integralOn E' ι (placesAboveConj E E' T) := by
  rw [placesAboveConj_eq_union_preimage, integralOn_union_preimage_conjPlace,
    mem_integralOn_iff] at hk ⊢
  intro u hu
  refine (proj_galoisAction_mem_range_iff σ u k).2 (hk _ ?_)
  rw [mem_primesAbove_iff, under_smul]
  exact (mem_primesAbove_iff ..).1 hu

omit [NumberField E] [IsCMField E] [IsCMField E'] in
/-- Transporting `1 + 1_S (X - 1)` by `σ ^ i` gives `1 + 1_{σ ^ i S} (X - 1)`. -/
private theorem iterate_map_one_add_indicatorOne_smul (σ : E' ≃ₐ[E] E')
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

end

section

open Matrix Polynomial

variable {E E' : Type*} [Field E] [NumberField E] [IsCMField E] [Field E'] [NumberField E']
  [IsCMField E'] [Algebra E E'] {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Type*}
  [CommGroup M]

omit [IsCMField E] [IsCMField E'] in
/-- The order of a generator `σ` of `Gal(E' / E)` is the degree `[E' : E]`. -/
private theorem orderOf_eq_finrank_of_forall_mem_zpowers [IsGalois E E'] {σ : E' ≃ₐ[E] E'}
    (hgen : ∀ τ : E' ≃ₐ[E] E', τ ∈ Subgroup.zpowers σ) : orderOf σ = Module.finrank E E' :=
  (orderOf_eq_card_of_forall_mem_zpowers hgen).trans (IsGalois.card_aut_eq_finrank E E')

omit [IsCMField E] [IsCMField E'] in
/-- Let `σ` generate `Gal(E' / E)`, act freely on `V`, and let `V` meet each fibre at most once. At
a place above a place below `V`, the twisted norm of `1 + 1_V (X - 1)` is `X`. -/
private theorem map_proj_twistedNorm_one_add_indicatorOne_smul [IsGalois E E'] {σ : E' ≃ₐ[E] E'}
    (hgen : ∀ τ : E' ≃ₐ[E] E', τ ∈ Subgroup.zpowers σ) {V : Set (HeightOneSpectrum (𝓞 E'))}
    (hV_inj : Set.InjOn (under (𝓞 E)) V)
    (h_free : ∀ v ∈ V, ∀ τ : E' ≃ₐ[E] E', τ • v = v → τ = 1) {u : HeightOneSpectrum (𝓞 E')}
    (hu : u.under (𝓞 E) ∈ under (𝓞 E) '' V) :
    (MonoidHom.twistedNorm (mapRingHom (finiteAdeleEquiv E' E' σ.toRingEquiv :
      𝔸ᶠ[E'] →+* 𝔸ᶠ[E']) : (𝔸ᶠ[E'])[X] →* (𝔸ᶠ[E'])[X]) (Module.finrank E E')
        (1 + FiniteAdeleRing.indicatorOne (K := E') V • (X - 1 : (𝔸ᶠ[E'])[X]))).map
          (FiniteAdeleRing.proj E' u).toRingHom = X := by
  classical
  have : Algebra.IsInvariant (𝓞 E) (𝓞 E') (E' ≃ₐ[E] E') :=
    (inferInstance : IsGaloisGroup (E' ≃ₐ[E] E') (𝓞 E) (𝓞 E')).isInvariant
  rw [MonoidHom.twistedNorm_eq_prod_iterate, Polynomial.map_prod,
    ← orderOf_eq_finrank_of_forall_mem_zpowers hgen]
  simp only [MonoidHom.coe_ofClass, iterate_map_one_add_indicatorOne_smul,
    FiniteAdeleRing.map_proj_one_add_indicatorOne_smul, Set.mem_ofPred_eq]
  -- exactly one factor, the one carrying a place of `V` to `u`, is `X`; the others are `1`
  obtain ⟨i₀, hi₀, hmem⟩ := exists_inv_pow_smul_mem (A := 𝓞 E) hgen hu
  rw [Finset.prod_eq_single_of_mem i₀ (Finset.mem_range.2 hi₀) fun j hj hne ↦ ?_]
  · simp only [hmem, ↓reduceIte]
  · rw [ite_eq_right_iff]
    intro hj
    exact absurd (eq_of_inv_pow_smul_mem (A := 𝓞 E) hV_inj h_free (Finset.mem_range.1 ‹_›) hi₀
      hj hmem) hne

variable {A : Type*} [CommSemiring A]

/-- The functions `1_K · F` of `biInvariantPairs` are invariant under twisted conjugation by the
elements integral at the places above the places below `V` and their conjugates. -/
private theorem indicator_mul_twisted_conj_eq (σ : E' ≃ₐ[E] E') {V : Set (HeightOneSpectrum (𝓞 E'))}
    {F : finiteAdelicUnitaryGroup E' ι → A} (hF : (integralOn E' ι V).BiInvariant F)
    {k : finiteAdelicUnitaryGroup E' ι}
    (hk : k ∈ integralOn E' ι (placesAboveConj E E' (under (𝓞 E) '' V)))
    (δ : finiteAdelicUnitaryGroup E' ι) :
    (integralOn E' ι (otherPlacesAbove E V) : Set _).indicator 1
        (k⁻¹ * δ * galoisAction E ι σ k) * F (k⁻¹ * δ * galoisAction E ι σ k) =
      (integralOn E' ι (otherPlacesAbove E V) : Set _).indicator 1 δ * F δ := by
  classical
  have hσk := galoisAction_mem_integralOn_placesAboveConj σ hk
  rw [integralOn_placesAboveConj_image, Subgroup.mem_inf] at hk hσk
  have hmem : k⁻¹ * δ * galoisAction E ι σ k ∈ integralOn E' ι (otherPlacesAbove E V) ↔
      δ ∈ integralOn E' ι (otherPlacesAbove E V) := by
    rw [Subgroup.mul_mem_cancel_right _ hσk.2, Subgroup.mul_mem_cancel_left _ (inv_mem hk.2)]
  have hF' : F (k⁻¹ * δ * galoisAction E ι σ k) = F δ := by
    rw [hF.mul_right _ hσk.1, hF.mul_left _ (inv_mem hk.1)]
  simp only [Set.indicator_apply, SetLike.mem_coe, hmem, hF', Pi.one_apply]

/-- Let `σ` generate `Gal(E' / E)`, act freely on `V`, and let `V` meet each fibre at most once. If
`a` is integral at `otherPlacesAbove E V`, `γ⁻¹ a` is integral at `V`, and `N δ = γ` with `δ`
integral at `otherPlacesAbove E V`, then `a⁻¹ δ` is integral at the places above the places below
`V` and their conjugates. -/
private theorem inv_mul_mem_integralOn [IsGalois E E'] {σ : E' ≃ₐ[E] E'}
    (hgen : ∀ τ : E' ≃ₐ[E] E', τ ∈ Subgroup.zpowers σ) {V : Set (HeightOneSpectrum (𝓞 E'))}
    (hV_inj : Set.InjOn (under (𝓞 E)) V)
    (h_free : ∀ v ∈ V, ∀ τ : E' ≃ₐ[E] E', τ • v = v → τ = 1)
    {γ a δ : finiteAdelicUnitaryGroup E' ι}
    (ha : a ∈ integralOn E' ι (otherPlacesAbove E V))
    (hγa : γ⁻¹ * a ∈ integralOn E' ι V)
    (hδ : δ ∈ integralOn E' ι (otherPlacesAbove E V))
    (hN : (galoisAction E ι σ).toMonoidHom.twistedNorm (Module.finrank E E') δ = γ) :
    a⁻¹ * δ ∈ integralOn E' ι (placesAboveConj E E' (under (𝓞 E) '' V)) := by
  have hord := orderOf_eq_finrank_of_forall_mem_zpowers hgen
  set τ := (galoisAction E ι σ).toMonoidHom
  -- the conjugates `σ^[i] δ`, `0 < i < [E' : E]`, are integral at `V`
  have h_iter (i : ℕ) (hi₀ : i ≠ 0) (hi : i < Module.finrank E E') :
      (⇑τ)^[i] δ ∈ integralOn E' ι V := by
    rw [mem_integralOn_iff]
    intro u hu
    refine (proj_iterate_galoisAction_mem_range_iff σ i u δ).2 (mem_integralOn_iff.1 hδ _ ?_)
    refine mem_otherPlacesAbove_iff.2 ⟨⟨u, hu, by rw [under_smul]⟩, fun h ↦ hi₀ ?_⟩
    rw [← hord] at hi
    exact eq_of_inv_pow_smul_mem (A := 𝓞 E) hV_inj h_free hi (orderOf_pos σ) h (by simpa using hu)
  obtain ⟨q, hq⟩ := Nat.exists_eq_add_one_of_ne_zero (hord ▸ (orderOf_pos σ).ne')
  have h_tail (m : ℕ) (hm : m ≤ q) : τ (τ.twistedNorm m δ) ∈ integralOn E' ι V := by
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
/-- If at every place `u` above a place below `V` the component of `a` is the value at `γ_u` of the
component of `1 + 1_V (X - 1)`, then `a` is integral at `otherPlacesAbove E V` and `γ⁻¹ a` is
integral at `V`. -/
private theorem mem_integralOn_of_forall_mapMatrix_proj_eq_aeval
    {V : Set (HeightOneSpectrum (𝓞 E'))}
    {γ a : finiteAdelicUnitaryGroup E' ι}
    (h_at : ∀ u : HeightOneSpectrum (𝓞 E'), u.under (𝓞 E) ∈ under (𝓞 E) '' V →
      (FiniteAdeleRing.proj E' u).toRingHom.mapMatrix
          (unitarySubgroupUnitsEquiv a : Matrix ι ι 𝔸ᶠ[E']) =
        aeval ((FiniteAdeleRing.proj E' u).toRingHom.mapMatrix
          (unitarySubgroupUnitsEquiv γ : Matrix ι ι 𝔸ᶠ[E']))
          ((1 + FiniteAdeleRing.indicatorOne (K := E') V • (X - 1 : (𝔸ᶠ[E'])[X])).map
            (FiniteAdeleRing.proj E' u).toRingHom)) :
    a ∈ integralOn E' ι (otherPlacesAbove E V) ∧ γ⁻¹ * a ∈ integralOn E' ι V := by
  classical
  refine ⟨mem_integralOn_iff.2 fun u hu ↦ ?_, mem_integralOn_iff.2 fun u hu ↦ ?_⟩
  · obtain ⟨hu₁, hu₂⟩ := mem_otherPlacesAbove_iff.1 hu
    have h := h_at u hu₁
    simp only [FiniteAdeleRing.map_proj_one_add_indicatorOne_smul, hu₂, ↓reduceIte, aeval_one,
      ← coe_proj_eq_mapMatrix] at h
    rw [show proj E' ι u a = 1 from Units.ext h]
    exact one_mem _
  · have h := h_at u ⟨u, hu, rfl⟩
    simp only [FiniteAdeleRing.map_proj_one_add_indicatorOne_smul, hu, ↓reduceIte, aeval_X,
      ← coe_proj_eq_mapMatrix] at h
    rw [map_mul, map_inv, show proj E' ι u a = proj E' ι u γ from Units.ext h,
      inv_mul_cancel]
    exact one_mem _

/-- **Bi-invariant pairs are matching pairs.** Let `E' / E` be a step for `μ`, `σ ≠ 1`, and `V` a
set of places of `E'` above matched places, with at most one place above each place of `E`, such
that the places below `V` include no place together with its conjugate. Then every pair of
`biInvariantPairs E ι A V` is a matching pair above the places below `V`, at the level of the
elements integral at the places above them and their conjugates. -/
theorem IsStep.isMatchingPairAbove_of_mem_biInvariantPairs (μ : (𝔸ᶠ[E])ˣ →* M)
    [IsStep E E' μ] {σ : E' ≃ₐ[E] E'} (hσ : σ ≠ 1) {V : Set (HeightOneSpectrum (𝓞 E'))}
    (h_matched : ∀ v ∈ V, IsMatchedPlace E' μ (v.under (𝓞 E)))
    (hV_inj : Set.InjOn (under (𝓞 E)) V)
    (hV_side : ∀ w ∈ under (𝓞 E) '' V, w.conjPlace ∉ under (𝓞 E) '' V)
    {x : (finiteAdelicUnitaryGroup E ι → A) × (finiteAdelicUnitaryGroup E' ι → A)}
    (hx : x ∈ biInvariantPairs E ι A V) :
    IsMatchingPairAbove σ μ (under (𝓞 E) '' V)
      (integralOn E' ι (placesAboveConj E E' (under (𝓞 E) '' V))) x.1 x.2 := by
  classical
  obtain ⟨F, hF, rfl⟩ := mem_biInvariantPairs_iff.1 hx
  have h_free (v : HeightOneSpectrum (𝓞 E')) (hv : v ∈ V) (τ : E' ≃ₐ[E] E') (h : τ • v = v) :
      τ = 1 := by_contra fun hne ↦ ((isMatchedPlace_iff.1 (h_matched v hv)).2 v rfl).2 τ hne h
  have : NeZero (Module.finrank E E') := ⟨(IsStep.prime_finrank E' μ).ne_zero⟩
  have hgen := AlgEquiv.mem_zpowers_of_prime_finrank (IsStep.prime_finrank E' μ) hσ
  have hμ_loc :
      ∀ w ∈ under (𝓞 E) '' V, ∀ x, μ (FiniteAdeleRing.unitsOfAdicCompletion E w x) = 1 := by
    rintro _ ⟨v, hv, rfl⟩
    exact (isMatchedPlace_iff.1 (h_matched v hv)).1
  have h_one (u : HeightOneSpectrum (𝓞 E')) (hu : u.under (𝓞 E) ∉ under (𝓞 E) '' V) :
      (1 + FiniteAdeleRing.indicatorOne (K := E') V • (X - 1 : (𝔸ᶠ[E'])[X])).map
        (FiniteAdeleRing.proj E' u).toRingHom = 1 := by
    simp only [FiniteAdeleRing.map_proj_one_add_indicatorOne_smul,
      show u ∉ V from fun h ↦ hu ⟨u, h, rfl⟩,
      ↓reduceIte]
  refine (isMatchingPairAbove_iff.trans Matrix.isMatchingPair_iff).2 ⟨?_, fun P _ _ ↦
    ⟨1 + FiniteAdeleRing.indicatorOne (K := E') V • (X - 1 : (𝔸ᶠ[E'])[X]), ?_⟩⟩
  · rintro _ ⟨k, hk, rfl⟩ δ
    obtain ⟨δ, rfl⟩ := unitarySubgroupUnitsEquiv.surjective δ
    simpa only [MulEquiv.coe_toMonoidHom, Function.comp_apply,
      ← unitarySubgroupUnitsEquiv_galoisAction, ← map_inv, ← map_mul,
      MulEquiv.symm_apply_apply] using indicator_mul_twisted_conj_eq σ hF hk δ
  obtain ⟨h_root, h_at⟩ := IsStep.isNormRoot_of_one_side (n := ι) (P := P) σ hμ_loc hV_side
    h_one fun u hu ↦ by
      rw [map_proj_twistedNorm_one_add_indicatorOne_smul hgen hV_inj h_free hu, sub_self]
      exact dvd_zero _
  refine ⟨h_root, fun γ a _ ha ↦ ?_⟩
  obtain ⟨γ, rfl⟩ := unitarySubgroupUnitsEquiv.surjective γ
  obtain ⟨a, rfl⟩ := unitarySubgroupUnitsEquiv.surjective a
  obtain ⟨haA, hγaV⟩ := mem_integralOn_of_forall_mapMatrix_proj_eq_aeval (h_at _ _ ha)
  refine ⟨fun g hg _ ↦ ?_, fun δ hδN hδ0 ↦ ?_⟩
  · have hg' : baseChange E E' ι g = γ := unitarySubgroupUnitsEquiv.injective hg
    have hFa : F a = F γ := by rw [← mul_inv_cancel_left γ a, hF.mul_right _ hγaV]
    simp only [Function.comp_apply, MulEquiv.symm_apply_apply, hg', Set.indicator_apply,
      SetLike.mem_coe, haA, ↓reduceIte, Pi.one_apply, one_mul, hFa]
  obtain ⟨δ, rfl⟩ := unitarySubgroupUnitsEquiv.surjective δ
  have hN : (galoisAction E ι σ).toMonoidHom.twistedNorm (Module.finrank E E') δ = γ :=
    unitarySubgroupUnitsEquiv.injective <| (MonoidHom.map_twistedNorm
      (unitarySubgroupUnitsEquiv : finiteAdelicUnitaryGroup E' ι ≃* _).toMonoidHom
      (τ := (galoisAction E ι σ).toMonoidHom)
      (fun g ↦ unitarySubgroupUnitsEquiv_galoisAction σ g) _ δ).trans hδN
  have hδA : δ ∈ integralOn E' ι (otherPlacesAbove E V) := by
    by_contra h
    exact hδ0 (by simp only [Function.comp_apply, MulEquiv.symm_apply_apply, Set.indicator_apply,
      SetLike.mem_coe, h, ↓reduceIte, zero_mul])
  exact ⟨a⁻¹ * δ, inv_mul_mem_integralOn hgen hV_inj h_free haA hγaV hδA hN, by simp⟩

end

section

open Representation HeckeRing.GLn

variable {E E' : Type*} [Field E] [NumberField E] [IsCMField E] [Field E'] [NumberField E']
  [IsCMField E'] [Algebra E E'] {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Type*}
  [CommSemiring A]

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
private theorem mem_pair_of_under_mem_pair {V : Set (HeightOneSpectrum (𝓞 E'))}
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
private theorem supportedOn_sdiff_le_integralOn {V : Set (HeightOneSpectrum (𝓞 E'))}
    (hV_inj : Set.InjOn (under (𝓞 E)) V)
    (hV_side : ∀ w ∈ under (𝓞 E) '' V, w.conjPlace ∉ under (𝓞 E) '' V)
    {u : HeightOneSpectrum (𝓞 E')} (hu_conj : u ∈ V ∨ u.conjPlace ∈ V) :
    supportedOn E' ι (primesAbove (𝓞 E) (𝓞 E')
        {u.under (𝓞 E), (u.under (𝓞 E)).conjPlace} \ {u, u.conjPlace}) ≤
      integralOn E' ι V := fun k hk ↦ mem_integralOn_iff.2 fun v hv ↦ by
  have hvS : v ∉ primesAbove (𝓞 E) (𝓞 E') {u.under (𝓞 E), (u.under (𝓞 E)).conjPlace} \
      {u, u.conjPlace} := fun hvS ↦
    hvS.2 (mem_pair_of_under_mem_pair hV_inj hV_side hu_conj hv
      ((mem_primesAbove_iff _ _ _ _).1 hvS.1))
  rw [mem_supportedOn_iff.1 hk v hvS]
  exact one_mem _

/-- With `V` and `u` as in `mem_pair_of_under_mem_pair` and `u` above a split place, the elements
supported at `u` and `conj u` are integral at `otherPlacesAbove E V`. -/
private theorem supportedOn_pair_le_integralOn_otherPlacesAbove {V : Set (HeightOneSpectrum (𝓞 E'))}
    (hV_inj : Set.InjOn (under (𝓞 E)) V)
    (hV_side : ∀ w ∈ under (𝓞 E) '' V, w.conjPlace ∉ under (𝓞 E) '' V)
    {u : HeightOneSpectrum (𝓞 E')} (hu_conj : u ∈ V ∨ u.conjPlace ∈ V)
    (hw : (u.under (𝓞 E)).conjPlace ≠ u.under (𝓞 E)) :
    supportedOn E' ι {u, u.conjPlace} ≤ integralOn E' ι (otherPlacesAbove E V) :=
    fun k hk ↦ mem_integralOn_iff.2 fun v hv ↦ by
  have hconj : u.conjPlace.under (𝓞 E) = (u.under (𝓞 E)).conjPlace :=
    under_conjPlace_eq_conjPlace_under u
  have hvu : v ∉ ({u, u.conjPlace} : Set _) := by
    intro hmem
    obtain ⟨⟨v', hv', hv'v⟩, hvV⟩ := mem_otherPlacesAbove_iff.1 hv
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

/-- A function bi-invariant under the elements integral at `V` is spherical at every split place
`u` for left translation. -/
private theorem mem_splitSphericalVectors_of_biInvariant {V : Set (HeightOneSpectrum (𝓞 E'))}
    {u : HeightOneSpectrum (𝓞 E')} (hu : u.conjPlace ≠ u)
    {F : finiteAdelicUnitaryGroup E' (Fin n) → A}
    (hF : (integralOn E' (Fin n) V).BiInvariant F) :
    F ∈ (funLeft (trivial A (finiteAdelicUnitaryGroup E' (Fin n)) A)
      (finiteAdelicUnitaryGroup E' (Fin n))).splitSphericalVectors u hu := by
  refine (mem_splitSphericalVectors_iff hu).2 fun g hg ↦ funext fun x ↦ ?_
  simp only [funLeft_trivial_apply]
  exact hF.mul_left x (integralAdelicUnitaryGroup_le_integralOn _ <|
    sphericalSubgroup_le_integralAdelicUnitaryGroup hu (inv_mem hg))

/-- With `V` and `u` as in `mem_pair_of_under_mem_pair`, the split Hecke operators at `u` of left
translation preserve the functions bi-invariant under the elements integral at `V`. -/
private theorem biInvariant_splitHeckeOperator {V : Set (HeightOneSpectrum (𝓞 E'))}
    {u : HeightOneSpectrum (𝓞 E')} (hu_conj : u ∈ V ∨ u.conjPlace ∈ V) (hu : u.conjPlace ≠ u)
    {F : finiteAdelicUnitaryGroup E' (Fin n) → A}
    (hF : (integralOn E' (Fin n) V).BiInvariant F) (j : ℕ) :
    (integralOn E' (Fin n) V).BiInvariant
      ((funLeft (trivial A (finiteAdelicUnitaryGroup E' (Fin n)) A)
        (finiteAdelicUnitaryGroup E' (Fin n))).splitHeckeOperator u hu j F) := by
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
  have hF_sph := mem_splitSphericalVectors_of_biInvariant (A := A) hu hF
  -- left invariance: translations integral at `u` commute with the Hecke operator
  have h_left (k : finiteAdelicUnitaryGroup E' (Fin n)) (hk : k ∈ integralOn E' (Fin n) V)
      (g : finiteAdelicUnitaryGroup E' (Fin n)) :
      ρ'.splitHeckeOperator u hu j F (k * g) = ρ'.splitHeckeOperator u hu j F g := by
    have h := splitHeckeOperator_apply_comm_of_proj_mem hu hF_sph (h_at_u (inv_mem hk)) j
    rw [show ρ' k⁻¹ F = F from funext fun x ↦ by
      rw [hL', inv_inv]; exact hF.mul_left x hk] at h
    have := congrFun h g
    rw [hL', inv_inv] at this
    exact this.symm
  -- right invariance: right translation commutes with left translation
  have h_right (k : finiteAdelicUnitaryGroup E' (Fin n)) (hk : k ∈ integralOn E' (Fin n) V)
      (g : finiteAdelicUnitaryGroup E' (Fin n)) :
      ρ'.splitHeckeOperator u hu j F (g * k) = ρ'.splitHeckeOperator u hu j F g := by
    have h := map_splitHeckeOperator_apply (ρ := ρ') (ρ' := ρ') hu
      (LinearMap.funLeft A A (· * k)) (fun x y ↦ by ext; simp [hL', mul_assoc]) j F
    rw [show LinearMap.funLeft A A (· * k) F = F from funext fun x ↦ hF.mul_right x hk] at h
    exact congrFun h g
  exact Subgroup.biInvariant_iff.2 fun a b g ↦ by rw [h_right _ b.property, h_left _ a.property]

/-- **The bi-invariant pairs are Hecke stable.** Let `V` be a set of places of `E'` meeting each
fibre at most once, whose places below include no place together with its conjugate, and let `u`
lie in `V` or be conjugate to a place of `V`, with `E_w → E'_u` bijective for `w` below `u`. Then
`biInvariantPairs E (Fin n) A V` is Hecke stable at `(w, u)`. -/
theorem isHeckeStableAt_biInvariantPairs {V : Set (HeightOneSpectrum (𝓞 E'))}
    (hV_inj : Set.InjOn (under (𝓞 E)) V)
    (hV_side : ∀ w ∈ under (𝓞 E) '' V, w.conjPlace ∉ under (𝓞 E) '' V)
    {u : HeightOneSpectrum (𝓞 E')} (hu_conj : u ∈ V ∨ u.conjPlace ∈ V)
    (hbij : Function.Bijective (adicCompletionExtension E E' (u.under (𝓞 E)) u)) :
    IsHeckeStableAt A (biInvariantPairs E (Fin n) A V) (u.under (𝓞 E)) u := by
  classical
  rintro _ hx hw hu j
  obtain ⟨F, hF, rfl⟩ := mem_biInvariantPairs_iff.1 hx
  set ρ' := funLeft (trivial A (finiteAdelicUnitaryGroup E' (Fin n)) A)
    (finiteAdelicUnitaryGroup E' (Fin n)) with hρ'
  have hL' (k g : finiteAdelicUnitaryGroup E' (Fin n))
      (φ : finiteAdelicUnitaryGroup E' (Fin n) → A) : ρ' k φ g = φ (k⁻¹ * g) := by
    simp [hρ']
  have hF_sph := mem_splitSphericalVectors_of_biInvariant (A := A) hu hF
  set B := integralOn E' (Fin n) (otherPlacesAbove E V)
  refine mem_biInvariantPairs_iff.2 ⟨ρ'.splitHeckeOperator u hu j F,
    biInvariant_splitHeckeOperator hu_conj hu hF j, Prod.ext ?_ ?_⟩
  · dsimp only
    rw [splitHeckeOperator_funLeft_comp, splitHeckeOperator_comp_baseChange_apply hu hw hbij
      hF_sph (fun k hk ↦ funext fun x ↦ by
        rw [hL']
        exact hF.mul_left x
          (inv_mem (supportedOn_sdiff_le_integralOn hV_inj hV_side hu_conj hk))) j]
  · -- multiplication by the indicator of `B` commutes with translations at `u`
    have h := map_splitHeckeOperator_apply (ρ := ρ') (ρ' := ρ') hu
      (LinearMap.mulLeft A ((B : Set _).indicator 1)) (fun x y ↦ by
        ext z
        have := Subgroup.mul_mem_cancel_left B
          (inv_mem (supportedOn_pair_le_integralOn_otherPlacesAbove hV_inj hV_side hu_conj hw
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
private theorem exists_under_eq_and_mem_or_conjPlace_mem {V : Set (HeightOneSpectrum (𝓞 E'))}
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
  have h_ind : (integralOn E' (Fin n) V).BiInvariant ((integralOn E' (Fin n) V :
      Set (finiteAdelicUnitaryGroup E' (Fin n))).indicator
      (1 : finiteAdelicUnitaryGroup E' (Fin n) → A)) := Subgroup.biInvariant_iff.2 fun a b g ↦ by
    simp only [Set.indicator_apply, SetLike.mem_coe, Subgroup.mul_mem_cancel_left _ a.property,
      Subgroup.mul_mem_cancel_right _ b.property, Pi.one_apply]
  -- an element from `E` integral at `V` is integral at the other conjugates
  have h_int (g : finiteAdelicUnitaryGroup E (Fin n))
      (hg : baseChange E E' (Fin n) g ∈ integralOn E' (Fin n) V) :
      baseChange E E' (Fin n) g ∈ integralOn E' (Fin n) (otherPlacesAbove E V) :=
    mem_integralOn_iff.2 fun u hu ↦ by
      obtain ⟨⟨v, hv, hvu⟩, -⟩ := mem_otherPlacesAbove_iff.1 hu
      have h := mem_integralOn_iff.1 hg v hv
      rw [proj_baseChange_mem_range_iff, hvu] at h
      rwa [proj_baseChange_mem_range_iff]
  refine ⟨biInvariantPairs E (Fin n) A V, ⟨?_, fun x hx ↦ ?_, fun w hw ↦ ?_⟩⟩
  · refine mem_biInvariantPairs_iff.2 ⟨_, h_ind, ?_⟩
    rw [hV_conj, integralOn_placesAboveConj_image]
    refine Prod.ext (funext fun g ↦ ?_) (funext fun g ↦ ?_)
    · by_cases hg : baseChange E E' (Fin n) g ∈ integralOn E' (Fin n) V
      · simp only [Function.comp_apply, Set.indicator_apply, SetLike.mem_coe, Subgroup.mem_inf,
          hg, h_int g hg, and_self, ↓reduceIte, Pi.one_apply]
      · simp only [Function.comp_apply, Set.indicator_apply, SetLike.mem_coe, Subgroup.mem_inf,
          hg, false_and, ↓reduceIte]
    · by_cases hg : g ∈ integralOn E' (Fin n) V <;>
        by_cases hg' : g ∈ integralOn E' (Fin n) (otherPlacesAbove E V) <;>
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
