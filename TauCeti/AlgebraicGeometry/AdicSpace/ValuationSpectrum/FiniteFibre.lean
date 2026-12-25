/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.AlgebraicGeometry.AdicSpace.ResidueField.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Instances
import TauCeti.AlgebraicGeometry.AdicSpace.ValuationSpectrum.VerticalGeneralization
import TauCeti.RingTheory.Valuation.AlgebraicExtension
import TauCeti.RingTheory.Valuation.LinearIndependent

/-!
# Fibres of valuation spectra along finite ring maps

Let `A → B` be a ring map making `B` a finite `A`-module, and `v` a point of `Spv A` with support
`𝔭`. This file shows that only finitely many points of `Spv B` pull back to `v`, at most the
dimension of the fibre algebra `κ(𝔭) ⊗[A] B` over the residue field `κ(𝔭)`. When `B` is moreover
flat over `A`, that dimension is the rank of `B` at `𝔭`, so a finite locally free algebra of
rank `n` has at most `n` points of `Spv` over each point of `Spv A`. This is the fibre bound for
the adic spectrum of a finite étale algebra over a Huber pair.

## Method

The question is first moved to the fibre algebra `C = κ(𝔭) ⊗[A] B`, a finite-dimensional algebra
over the field `K = κ(𝔭)`: a point `w` of `Spv B` over `v` is the pullback of the valuation of its
residue field along the canonical map `C → κ(supp w)`, which is a point of `Spv C` over the point
of `K` given by `v`. Let `O ⊆ K` be the valuation subring of that point.

Over `C` the bound is a linear independence statement. Given distinct points `w₁, …, wₙ` of
`Spv C` over the same point of `K`, it suffices to find `e₁, …, eₙ ∈ C` such that each `eᵢ` is
nonzero at `wᵢ` and strictly the largest of them there (`linearIndependent_of_valuation`, an
instance of `Valuation.linearIndependent_of_map_lt`). The supports of
the `wᵢ` are maximal ideals of the artinian ring `C`, so an element in all of them but one picks
out a support. For points with a common support `Q`, the valuation subrings of the field `κ(Q)`
attached to them all lie over `O`, and `κ(Q)` is a finite extension of `K`; those subrings are
separated by `ValuationSubring.exists_valuation_eq_one_and_lt_one`, and the separating elements
lift along the surjection `C → κ(Q)`.

## Main results

* `TauCeti.ValuationSpectrum.linearIndependent_of_valuation`: given points `wᵢ` of `Spv C` over a
  common point of `Spv K`, elements `eᵢ` with `eᵢ` nonzero at `wᵢ` and strictly larger there than
  every other `eⱼ` are linearly independent over the field `K`.
* `TauCeti.ValuationSpectrum.finite_preimage_comap_singleton`: for a finite `A`-algebra `B`, only
  finitely many points of `Spv B` lie over a given point of `Spv A`.
* `TauCeti.ValuationSpectrum.ncard_preimage_comap_singleton_le`: their number is at most the
  dimension of the fibre algebra `κ(𝔭) ⊗[A] B`.
* `TauCeti.ValuationSpectrum.ncard_preimage_comap_singleton_le_finrank`: over a field `K`, the
  number of points of `Spv C` over a point of `Spv K` is at most `dim_K C`.
* `TauCeti.ValuationSpectrum.ncard_preimage_comap_singleton_le_rankAtStalk`: for `B` finite and
  flat, it is at most the rank of `B` at the support `𝔭`.
* `TauCeti.ValuationSpectrum.eq_of_specializes_of_comap_eq`: for `B` integral over `A`, distinct
  points of `Spv B` over the same point of `Spv A` do not specialize to each other.

## References

* A. J. Engler and A. Prestel, *Valued Fields*, Springer Monographs in Mathematics, 2005, §3.2,
  for the bound on the number of extensions of a valuation to a finite field extension, and §3.3,
  where the fundamental inequality `∑ eᵢ fᵢ ≤ [L : K]` gives the same bound.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), §2.4, for the description of a
  point of `Spv A` by its support and a valuation of the residue field.
-/

public section

namespace TauCeti

namespace ValuationSpectrum

section Field

variable {K C : Type*} [Field K] [CommRing C] [Algebra K C]

/-- **Linear independence of separated elements.** If points `wᵢ` of `Spv C` lie over a common
point `vK` of `Spv K`, and each `eᵢ ∈ C` is nonzero at `wᵢ` and strictly larger there than every
other `eⱼ`, then the `eᵢ` are linearly independent over `K`. -/
theorem linearIndependent_of_valuation (vK : Spv K) {ι : Type*} (w : ι → Spv C)
    (hw : ∀ i, comap (algebraMap K C) (w i) = vK) (e : ι → C)
    (he : ∀ i, (w i).valuation (e i) ≠ 0)
    (hlt : ∀ i j, j ≠ i → (w i).valuation (e j) < (w i).valuation (e i)) :
    LinearIndependent K e := by
  refine Valuation.linearIndependent_of_map_lt (O := vK.valuation.valuationSubring)
    (fun i ↦ (w i).valuation) (fun i a ha ↦ ?_) he hlt
  -- the `wᵢ` are at most `1` on the valuation subring of `vK`
  exact (valuation_map_le_one_iff (hw i) a).mpr ((vK.valuation.mem_valuationSubring_iff a).mp ha)

variable [Module.Finite K C]

/-- Comparison of values at a point with support `Q`, read in the valuation subring of `κ(Q)`
through which the point factors. -/
private theorem valuation_le_iff_of_comap_eq {Q : Ideal C} [Q.IsPrime] {w : Spv C}
    {w' : Spv Q.ResidueField} (hw : comap (algebraMap C Q.ResidueField) w' = w) (x y : C) :
    w.valuation x ≤ w.valuation y ↔
      w'.valuation.valuationSubring.valuation (algebraMap C Q.ResidueField x) ≤
        w'.valuation.valuationSubring.valuation (algebraMap C Q.ResidueField y) := by
  rw [← hw, valuation_le_iff, comap_vle, ← valuation_le_iff]
  exact Valuation.isEquiv_valuation_valuationSubring _ _ _

/-- **Separating points with a common support.** For a finite set `s` of points of `Spv C` over a
point `vK` of `Spv K` and an ideal `Q`, there is a family `ε` such that, among the points of `s`
with support `Q`, each `ε w` is nonzero at `w` and strictly larger at `w` than every `ε w'`. -/
private theorem exists_valuation_ne_zero_and_lt (vK : Spv K) (s : Finset (Spv C))
    (hs : ∀ w ∈ s, comap (algebraMap K C) w = vK) (Q : Ideal C) :
    ∃ ε : Spv C → C, ∀ w ∈ s, w.supp = Q → w.valuation (ε w) ≠ 0 ∧
      ∀ w' ∈ s, w'.supp = Q → w' ≠ w → w'.valuation (ε w) < w'.valuation (ε w') := by
  classical
  by_cases hQ : ∃ w ∈ s, w.supp = Q
  swap
  · exact ⟨0, fun w hw hwQ ↦ (hQ ⟨w, hw, hwQ⟩).elim⟩
  obtain ⟨w₀, -, rfl⟩ := hQ
  have : IsArtinianRing C := IsArtinianRing.of_finite K C
  have : w₀.supp.IsMaximal := IsArtinianRing.isMaximal_of_isPrime _
  -- `κ(Q)` is a quotient of `C`, hence a finite extension of `K`
  have hsurj := Ideal.algebraMap_residueField_surjective w₀.supp
  have : Module.Finite K w₀.supp.ResidueField :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom K C w₀.supp.ResidueField).toLinearMap hsurj
  -- each point with support `Q` comes from a point of `Spv κ(Q)`
  have : Nonempty (Spv w₀.supp.ResidueField) := ⟨ofValuation (residueFieldValuation w₀)⟩
  set g := comap (algebraMap C w₀.supp.ResidueField) with hg
  have hlift (w : Spv C) (hw : w.supp = w₀.supp) : g (Function.invFun g w) = w :=
    Function.invFun_eq ((mem_range_comap_algebraMap_residueField_iff _ w).mpr hw)
  set ρ : Spv C → ValuationSubring w₀.supp.ResidueField :=
    fun w ↦ (Function.invFun g w).valuation.valuationSubring
  -- their valuation subrings lie over the valuation subring of `vK`
  have hρ (w : Spv C) (hw : w ∈ s) (hwQ : w.supp = w₀.supp) :
      (ρ w).comap (algebraMap K w₀.supp.ResidueField) = vK.valuation.valuationSubring := by
    rw [← valuationSubring_valuation_comap, IsScalarTower.algebraMap_eq K C, ← comap_comap, ← hg,
      hlift w hwQ, hs w hw]
  have hρinj {w w' : Spv C} (hwQ : w.supp = w₀.supp) (hw'Q : w'.supp = w₀.supp)
      (h : ρ w = ρ w') : w = w' := by
    rw [← hlift w hwQ, ← hlift w' hw'Q,
      ← ofValuation_valuationSubring_valuation (Function.invFun g w),
      ← ofValuation_valuationSubring_valuation (Function.invFun g w')]
    exact congrArg (fun V ↦ g (ofValuation (ValuationSubring.valuation V))) h
  set S := (s.filter (·.supp = w₀.supp)).image ρ
  have hmem {w : Spv C} (hw : w ∈ s) (hwQ : w.supp = w₀.supp) : ρ w ∈ S :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hw, hwQ⟩)
  obtain ⟨e, he⟩ := ValuationSubring.exists_valuation_eq_one_and_lt_one
    vK.valuation.valuationSubring S fun A hA ↦ by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hA
      exact hρ w (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2
  -- lift the separating elements of `κ(Q)` to `C`
  refine ⟨fun w ↦ Function.surjInv hsurj (e (ρ w)), fun w hw hwQ ↦ ⟨?_, fun w' hw' hw'Q hne ↦ ?_⟩⟩
  · rw [ne_eq, ← nonpos_iff_eq_zero, ← map_zero w.valuation,
      valuation_le_iff_of_comap_eq (hlift w hwQ), Function.surjInv_eq hsurj, map_zero,
      map_zero, (he _ (hmem hw hwQ)).1]
    exact not_le.mpr zero_lt_one
  · rw [← not_le, valuation_le_iff_of_comap_eq (hlift w' hw'Q), Function.surjInv_eq hsurj,
      Function.surjInv_eq hsurj, (he _ (hmem hw' hw'Q)).1, not_le]
    exact (he _ (hmem hw hwQ)).2 _ (hmem hw' hw'Q) fun h ↦ hne (hρinj hw'Q hwQ h)

/-- **The fibre bound over a field.** Points of `Spv C` over a common point of `Spv K` number at
most the dimension of `C` over `K`. -/
private theorem card_le_finrank (vK : Spv K) (s : Finset (Spv C))
    (hs : ∀ w ∈ s, comap (algebraMap K C) w = vK) : s.card ≤ Module.finrank K C := by
  classical
  have : IsArtinianRing C := IsArtinianRing.of_finite K C
  -- an element in every support but one picks out that support
  have hδ (Q : Ideal C) : ∃ δ : C, ∀ w ∈ s, w.supp = Q →
      δ ∉ Q ∧ ∀ w' ∈ s, w'.supp ≠ Q → δ ∈ w'.supp := by
    by_cases hQ : ∃ w ∈ s, w.supp = Q
    swap
    · exact ⟨0, fun w hw hwQ ↦ (hQ ⟨w, hw, hwQ⟩).elim⟩
    obtain ⟨w₀, -, rfl⟩ := hQ
    set T := (s.image supp).erase w₀.supp
    have hT : ¬ T.inf id ≤ w₀.supp := by
      rw [Ideal.IsPrime.inf_le' inferInstance]
      rintro ⟨Q', hQ', hle⟩
      obtain ⟨hne, hQ's⟩ := Finset.mem_erase.mp hQ'
      obtain ⟨w', -, rfl⟩ := Finset.mem_image.mp hQ's
      exact hne ((IsArtinianRing.isMaximal_of_isPrime w'.supp).eq_of_le
        Ideal.IsPrime.ne_top' hle)
    obtain ⟨δ, hδT, hδ⟩ := not_le_iff_exists_mem_notMem.mp hT
    refine ⟨δ, fun w _ _ ↦ ⟨hδ, fun w' hw' hne ↦ ?_⟩⟩
    exact Finset.inf_le (f := id) (Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ hw'⟩) hδT
  choose δ hδ using hδ
  choose ε hε using exists_valuation_ne_zero_and_lt vK s hs
  have hδ0 {w : Spv C} (hw : w ∈ s) : w.valuation (δ w.supp) ≠ 0 := by
    rw [ne_eq, ← Valuation.mem_supp_iff, ← supp_eq_valuation_supp]
    exact (hδ w.supp w hw rfl).1
  have hli : LinearIndependent K fun w : s ↦ δ w.val.supp * ε w.val.supp w.val := by
    refine linearIndependent_of_valuation vK (fun w : s ↦ w.val) (fun w ↦ hs w.val w.property) _
      (fun w ↦ ?_) fun w w' hne ↦ ?_
    · rw [map_mul]
      exact mul_ne_zero (hδ0 w.property) (hε _ w.val w.property rfl).1
    · -- `w'` is the element, `w` the valuation
      rw [map_mul, map_mul]
      by_cases hsupp : w'.val.supp = w.val.supp
      · rw [hsupp, mul_lt_mul_iff_right₀ (pos_iff_ne_zero.mpr (hδ0 w.property))]
        exact (hε _ w'.val w'.property hsupp).2 w.val w.property rfl fun h ↦ hne
            (Subtype.ext h).symm
      · have : w.val.valuation (δ w'.val.supp) = 0 := by
          rw [← Valuation.mem_supp_iff, ← supp_eq_valuation_supp]
          exact (hδ w'.val.supp w'.val w'.property rfl).2 w.val w.property (Ne.symm hsupp)
        rw [this, zero_mul, pos_iff_ne_zero]
        exact mul_ne_zero (hδ0 w.property) (hε _ w.val w.property rfl).1
  simpa using hli.fintype_card_le_finrank

/-- **The fibre bound over a field.** For a finite `K`-algebra `C`, the number of points of `Spv C`
over a point of `Spv K` is at most the dimension of `C` over `K`. (These points form a finite set
by `finite_preimage_comap_singleton`.) -/
theorem ncard_preimage_comap_singleton_le_finrank (vK : Spv K) :
    (comap (algebraMap K C) ⁻¹' {vK}).ncard ≤ Module.finrank K C := by
  by_cases hfin : (comap (algebraMap K C) ⁻¹' {vK}).Finite
  · rw [Set.ncard_eq_toFinset_card _ hfin]
    exact card_le_finrank vK _ fun w hw ↦ by simpa using hw
  · simp [Set.Infinite.ncard hfin]

end Field

section Fibre

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- A point `w` of `Spv B` over `v ∈ Spv A` comes from a point of the fibre algebra
`κ(supp v) ⊗[A] B` over the point of `κ(supp v)` given by `v`. -/
private theorem exists_comap_includeRight_eq (v : Spv A) {w : Spv B}
    (hw : comap (algebraMap A B) w = v) :
    ∃ W : Spv (v.supp.Fiber B),
      comap Algebra.TensorProduct.includeRight.toRingHom W = w ∧
        comap (algebraMap v.supp.ResidueField (v.supp.Fiber B)) W =
          ofValuation (residueFieldValuation v) := by
  have hq : v.supp = w.supp.comap (Algebra.ofId A B).toRingHom := by
    rw [← hw, supp_comap, AlgHom.toRingHom_eq_coe, Algebra.toRingHom_ofId]
  set f := Ideal.ResidueField.mapₐ v.supp w.supp (Algebra.ofId A B) hq
  set φ := Algebra.TensorProduct.lift f (IsScalarTower.toAlgHom A B w.supp.ResidueField)
    fun _ _ ↦ .all _ _
  set w' := ofValuation (residueFieldValuation w)
  have hw' : comap (algebraMap B w.supp.ResidueField) w' = w :=
    comap_algebraMap_residueField_ofValuation w
  have hφB : φ.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom =
      algebraMap B w.supp.ResidueField := by
    ext b
    simp [φ]
  have hφA : φ.toRingHom.comp ((algebraMap v.supp.ResidueField (v.supp.Fiber B)).comp
      (algebraMap A v.supp.ResidueField)) = (algebraMap B w.supp.ResidueField).comp
        (algebraMap A B) := by
    ext a
    simp [φ, f, Algebra.TensorProduct.algebraMap_apply,
      IsScalarTower.algebraMap_apply A B w.supp.ResidueField]
  refine ⟨comap φ.toRingHom w', ?_, ?_⟩
  · rw [comap_comap, hφB, hw']
  · -- both sides pull back to `v` along `A → κ(supp v)`
    refine comap_algebraMap_residueField_injective v.supp ?_
    rw [comap_comap, comap_comap, hφA, ← comap_comap, hw', hw,
      comap_algebraMap_residueField_ofValuation]

/-- **Incomparability in the fibres of an integral extension.** If `B` is integral over `A`, a
specialization `w ⤳ w'` between points of `Spv B` with the same pullback to `Spv A` is an
equality. -/
theorem eq_of_specializes_of_comap_eq [Algebra.IsIntegral A B] {w w' : Spv B} (h : w ⤳ w')
    (hcomap : comap (algebraMap A B) w = comap (algebraMap A B) w') : w = w' := by
  have hsupp : w.supp = w'.supp := by
    have hle : w.supp ≤ w'.supp := by
      simpa [← PrimeSpectrum.asIdeal_le_asIdeal] using
        (PrimeSpectrum.le_iff_specializes _ _).mpr (h.map continuous_suppFun)
    refine hle.eq_of_not_lt fun hlt ↦ (Ideal.IsIntegral.under_lt_under (R := A) hlt).ne ?_
    simpa only [supp_comap] using congrArg supp hcomap
  -- both points come from the residue field of their common support
  obtain ⟨u, hu⟩ := (mem_range_comap_algebraMap_residueField_iff w.supp w).mpr rfl
  obtain ⟨u', hu'⟩ := (mem_range_comap_algebraMap_residueField_iff w.supp w').mpr hsupp.symm
  set p := w.supp.under A
  let := Localization.AtPrime.algebraOfLiesOver p w.supp
  have hA : comap (algebraMap p.ResidueField w.supp.ResidueField) u =
      comap (algebraMap p.ResidueField w.supp.ResidueField) u' := by
    refine comap_algebraMap_residueField_injective p ?_
    rw [comap_comap, comap_comap, ← IsScalarTower.algebraMap_eq,
      IsScalarTower.algebraMap_eq A B w.supp.ResidueField, ← comap_comap, ← comap_comap, hu, hu',
      hcomap]
  have hO : u'.valuation.valuationSubring = u.valuation.valuationSubring := by
    refine ValuationSubring.eq_of_le_of_comap_eq (K := p.ResidueField) (fun x hx ↦ ?_) ?_
    · -- write `x` as a fraction `b / s` of elements of `B`
      obtain ⟨b, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := B ⧸ w.supp) x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
      have hs0 : algebraMap (B ⧸ w.supp) w.supp.ResidueField (Ideal.Quotient.mk _ s) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
      rw [Valuation.mem_valuationSubring_iff, map_div₀,
        div_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hs0))] at hx ⊢
      exact (valuation_map_le_iff hu _ _).mpr
        (valuation_le_of_specializes_of_supp_eq h hsupp ((valuation_map_le_iff hu' _ _).mp hx))
    · ext x
      simp only [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff]
      rw [valuation_map_le_one_iff hA, valuation_map_le_one_iff rfl]
  rw [← hu, ← hu', ← ofValuation_valuation u, ← ofValuation_valuation u']
  exact congrArg _ (ofValuation_eq_of_isEquiv
    ((Valuation.isEquiv_iff_valuationSubring _ _).mpr hO.symm))

variable [Module.Finite A B]

/-- Any finite set of points of `Spv B` over `v` has at most `dim κ(𝔭) ⊗[A] B` elements. -/
private theorem card_le_finrank_fiber (v : Spv A) (s : Finset (Spv B))
    (hs : ∀ w ∈ s, comap (algebraMap A B) w = v) :
    s.card ≤ Module.finrank v.supp.ResidueField (v.supp.Fiber B) := by
  classical
  choose W hW using fun w (hw : w ∈ s) ↦ exists_comap_includeRight_eq v (hs w hw)
  have hinj : Function.Injective fun w : s ↦ W w.val w.property := fun w w' h ↦
    Subtype.ext (by rw [← (hW w.val w.property).1, ← (hW w'.val w'.property).1]; exact congrArg _ h)
  rw [← Finset.card_attach, ← Finset.card_image_of_injective _ hinj]
  refine card_le_finrank (ofValuation (residueFieldValuation v)) _ fun W' hW' ↦ ?_
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hW'
  exact (hW w.val w.property).2

/-- **The fibres of `Spv B → Spv A` are finite** for a finite `A`-algebra `B`. -/
theorem finite_preimage_comap_singleton (v : Spv A) :
    (comap (algebraMap A B) ⁻¹' {v}).Finite := by
  by_contra h
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq h
    (Module.finrank v.supp.ResidueField (v.supp.Fiber B) + 1)
  have := card_le_finrank_fiber v s fun w hw ↦ hs hw
  omega

/-- **The fibre bound for valuation spectra.** For a finite `A`-algebra `B`, the number of points
of `Spv B` over a point `v` of `Spv A` with support `𝔭` is at most the dimension of the fibre
algebra `κ(𝔭) ⊗[A] B` over `κ(𝔭)`. -/
theorem ncard_preimage_comap_singleton_le (v : Spv A) :
    (comap (algebraMap A B) ⁻¹' {v}).ncard ≤
      Module.finrank v.supp.ResidueField (v.supp.Fiber B) := by
  have hfin := finite_preimage_comap_singleton (B := B) v
  rw [Set.ncard_eq_toFinset_card _ hfin]
  exact card_le_finrank_fiber v _ fun w hw ↦ by simpa using hw

/-- **The fibre bound for a finite flat algebra.** For a finite flat `A`-algebra `B`, the number of
points of `Spv B` over a point `v` of `Spv A` is at most the rank of `B` at the support of `v`. -/
theorem ncard_preimage_comap_singleton_le_rankAtStalk [Module.Flat A B] (v : Spv A) :
    (comap (algebraMap A B) ⁻¹' {v}).ncard ≤ Module.rankAtStalk (R := A) B (suppFun v) := by
  have hv : suppFun v = ⟨v.supp, inferInstance⟩ := PrimeSpectrum.ext (suppFun_asIdeal v)
  rw [hv, ← Ideal.finrank_fiber_eq_rankAtStalk]
  exact ncard_preimage_comap_singleton_le v

end Fibre

end ValuationSpectrum

end TauCeti
