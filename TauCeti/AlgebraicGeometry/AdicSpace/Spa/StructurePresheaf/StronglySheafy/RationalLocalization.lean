/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StronglySheafy
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.PlusIndependence
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Retract
import TauCeti.RingTheory.Huber.LocalizationTopology.Restriction
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.PowerBounded

/-!
# Strong sheafiness under retracts and rational localisation

A Tate ring `A` is strongly sheafy when all the rings `A⟨X₁, …, Xₙ⟩` are sheafy. Since a retract of
a sheafy ring is sheafy (`TauCeti.Huber.IsSheafyRing.of_leftInverse`) and `A ↦ A⟨X₁, …, Xₙ⟩` is a
functor, a retract of a strongly sheafy ring is strongly sheafy.

Rational localisations `A⟨T/s⟩` of a strongly sheafy Tate ring `A` are strongly sheafy as well. By
the universal properties there are continuous homomorphisms

```text
A⟨T/s⟩⟨X₁, …, Xₙ⟩ → A⟨X₁, …, Xₙ⟩⟨T/s⟩ → A⟨T/s⟩⟨X₁, …, Xₙ⟩
```

over `A` preserving the variables, and their composite is the identity. The middle ring is a
rational localisation of the sheafy ring `A⟨X₁, …, Xₙ⟩`, so it is sheafy.

## Main results

* `TauCeti.Huber.IsStronglySheafy.of_leftInverse`: a Tate ring which is a retract of a strongly
  sheafy Huber ring is strongly sheafy.
* `TauCeti.Huber.PairOfDefinition.isStronglySheafy_completion_locTopology`: completed rational
  localisations of a strongly sheafy Tate ring are strongly sheafy.

## References

* [D. Hansen and K. S. Kedlaya, *Sheafiness criteria for Huber rings*], §4, Lemma 4.3, for the
  localisations at one element, with a proof by Čech cohomology.
-/

public section

open UniformSpace

universe u

namespace TauCeti.Huber

/-- **A retract of a strongly sheafy ring is strongly sheafy**: if `φ : A → B` is a continuous
homomorphism from a Tate ring to a strongly sheafy Huber ring and `φ` has a continuous left inverse,
then `A` is strongly sheafy. -/
theorem IsStronglySheafy.of_leftInverse {A B : Type u} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsTateRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    [IsHuberRing B] (hB : IsStronglySheafy B) {φ : A →+* B} (hφ : Continuous φ) {ψ : B →+* A}
    (hψ : Continuous ψ) (hψφ : Function.LeftInverse ψ φ) : IsStronglySheafy A := by
  refine isStronglySheafy_iff.mpr fun n ↦ ?_
  have hid : ψ.comp φ = RingHom.id A := RingHom.ext hψφ
  refine (isStronglySheafy_iff.mp hB n).of_leftInverse
    (φ := weightedMapCompletion hφ isWeightFamily_one_weight isWeightFamily_one_weight (by simp))
    (continuous_weightedMapCompletion ..)
    (ψ := weightedMapCompletion hψ isWeightFamily_one_weight isWeightFamily_one_weight (by simp))
    (continuous_weightedMapCompletion ..) (DFunLike.congr_fun (?_ : RingHom.comp _ _ = .id _))
  rw [weightedMapCompletion_comp hφ hψ _ _ _ (by simp) (by simp)]
  simp only [hid, weightedMapCompletion_id]

/-- For a homomorphism `g` and units `u` and `g u`, dividing by `u` commutes with `g`. -/
private theorem map_mul_unit_inv {E F : Type*} [CommRing E] [CommRing F] (g : E →+* F) {x y : E}
    (hy : IsUnit y) (hgy : IsUnit (g y)) : g x * ↑hgy.unit⁻¹ = g (x * ↑hy.unit⁻¹) := by
  rw [Units.mul_inv_eq_iff_eq_mul, IsUnit.unit_spec, ← map_mul, mul_assoc, IsUnit.val_inv_mul,
    mul_one]

/-- The map `A⟨X₁, …, Xₙ⟩ → L⟨X₁, …, Xₙ⟩` induced by a continuous homomorphism `A → L`, from the
uncompleted to the completed series. -/
private noncomputable abbrev mapToCompletion {A L : Type*} [CommRing A] [TopologicalSpace A]
    [NonarchimedeanRing A] [CommRing L] [TopologicalSpace L] [NonarchimedeanRing L] {j : A →+* L}
    (hj : Continuous j) (n : ℕ) :
    weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set A)) isWeightFamily_one_weight →+*
      restrictedMvPowerSeriesCompletion n L :=
  Completion.coeRingHom.comp
    (weightedMap hj isWeightFamily_one_weight isWeightFamily_one_weight (by simp))

/-- `mapToCompletion hj n` is `j` on constants. -/
private theorem mapToCompletion_weightedC {A L : Type*} [CommRing A] [TopologicalSpace A]
    [NonarchimedeanRing A] [CommRing L] [TopologicalSpace L] [NonarchimedeanRing L] {j : A →+* L}
    (hj : Continuous j) (n : ℕ) (a : A) :
    mapToCompletion hj n (weightedC _ isWeightFamily_one_weight a) =
      algebraMap L (restrictedMvPowerSeriesCompletion n L) (j a) := by
  simp [algebraMap_completion_weightedRestrictedSubring_apply]

/-- The completed ring `L⟨X₁, …, Xₙ⟩` is Hausdorff. Stated for an abstract ring `L`, where instance
search is fast, and used below for a completed localisation. -/
private theorem t2Space_restrictedMvPowerSeriesCompletion (n : ℕ) (L : Type*) [CommRing L]
    [TopologicalSpace L] [NonarchimedeanRing L] :
    T2Space (restrictedMvPowerSeriesCompletion n L) :=
  inferInstance

/-- The retraction used for rational localisations. Here `j : A → L` is an epimorphism for
continuous homomorphisms, and `L'` is a sheafy ring between `A⟨X₁, …, Xₙ⟩` and `L⟨X₁, …, Xₙ⟩` which
receives a compatible map from `L`. Then `L⟨X₁, …, Xₙ⟩` is a retract of `L'`, so it is sheafy. -/
private theorem isSheafyRing_restrictedMvPowerSeriesCompletion {A L L' : Type u} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A] [CommRing L] [TopologicalSpace L]
    [IsTopologicalRing L] [IsTateRing L] [CommRing L'] [UniformSpace L'] [IsUniformAddGroup L']
    [IsTopologicalRing L'] [IsHuberRing L'] [CompleteSpace L'] [T0Space L'] {n : ℕ} {j : A →+* L}
    (hj : Continuous j)
    {j' : weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set A)) isWeightFamily_one_weight →+*
      L'} (hj' : Continuous j') {g : L →+* L'} (hg : Continuous g)
    (hgj : g.comp j = j'.comp (weightedC _ isWeightFamily_one_weight))
    {ψ : L' →+* restrictedMvPowerSeriesCompletion n L} (hψ : Continuous ψ)
    (hψj : ψ.comp j' = mapToCompletion hj n)
    (hext : ∀ f₁ f₂ : L →+* restrictedMvPowerSeriesCompletion n L, Continuous f₁ → Continuous f₂ →
      f₁.comp j = f₂.comp j → f₁ = f₂) (hL' : IsSheafyRing L') :
    IsSheafyRing (restrictedMvPowerSeriesCompletion n L) := by
  -- extend `g` to `L⟨X⟩`, preserving the variables
  obtain ⟨φ, ⟨hφ, hφC, hφX⟩, -⟩ :=
    existsUnique_continuous_ringHom_completion_weightedRestrictedSubring
      (isWeightFamily_one_weight (k := n)) hg.continuousAt
      ((isWeightBounded_one_weight_iff_forall_isPowerBounded g
        fun i ↦ j' (weightedX _ isWeightFamily_one_weight i)).mpr fun i ↦
          (isPowerBounded_weightedX_one_weight i).map_of_isTateRing hj'.continuousAt)
  refine hL'.of_leftInverse hφ hψ (DFunLike.congr_fun (?_ : ψ.comp φ = .id _))
  have hconst : ψ.comp g = algebraMap L (restrictedMvPowerSeriesCompletion n L) := by
    refine hext _ _ (hψ.comp hg) (continuous_algebraMap_restrictedMvPowerSeriesCompletion n L) ?_
    rw [RingHom.comp_assoc, hgj, ← RingHom.comp_assoc, hψj]
    exact RingHom.ext (mapToCompletion_weightedC hj n)
  refine completion_weightedRestrictedSubring_ringHom_ext_of_continuous isWeightFamily_one_weight
    (hψ.comp hφ) continuous_id (fun a ↦ ?_) fun i ↦ ?_
  · rw [RingHom.comp_apply, hφC, ← RingHom.comp_apply, hconst]
    exact algebraMap_completion_weightedRestrictedSubring_apply ..
  · rw [RingHom.comp_apply, hφX, ← RingHom.comp_apply, hψj]
    simp

/-- **Rational localisation preserves strong sheafiness** of Tate rings: if `A` is a strongly sheafy
Tate ring and `T ∪ {s}` spans an open ideal of `A`, then the completed rational localisation
`A⟨T/s⟩` is strongly sheafy, for every pair of definition `P` used to form its topology. `A` need
not be complete or Hausdorff. -/
theorem PairOfDefinition.isStronglySheafy_completion_locTopology {A : Type u} [CommRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A] (P : PairOfDefinition A)
    (T : Finset A) (s : A) (S : Type u) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : P.HasDenominatorPower T s S)
    (hT : IsOpen (Ideal.span (insert s (T : Set A)) : Set A)) (hA : IsStronglySheafy A) :
    letI := P.locUniformSpace T s S hden
    letI := P.isUniformAddGroup_locUniformSpace T s S hden
    letI := P.isTopologicalRing_locUniformSpace T s S hden
    letI := P.isHuberRing_completion_locTopology T s S hden
    IsStronglySheafy (Completion S) := by
  classical
  let _ := P.locUniformSpace T s S hden
  have _ := P.isUniformAddGroup_locUniformSpace T s S hden
  have _ := P.isTopologicalRing_locUniformSpace T s S hden
  have _ := P.isTateRing_completion_locTopology_of_isTateRing T s S hden
  refine isStronglySheafy_iff.mpr fun n ↦ ?_
  -- `D = A⟨X⟩` is sheafy, and so is its rational localisation `D⟨T/s⟩`
  let D := weightedRestrictedSubring (fun _ : Fin n ↦ ({1} : Set A)) isWeightFamily_one_weight
  let c : A →+* D := weightedC _ isWeightFamily_one_weight
  have hc : Continuous c := continuous_weightedC isWeightFamily_one_weight
  have hD : IsSheafyRing D := isSheafyRing_completion_iff.mp (isStronglySheafy_iff.mp hA n)
  obtain ⟨Q⟩ := IsHuberRing.nonempty_pairOfDefinition (A := D)
  let T' : Finset D := (insert s T).image c
  have hT' : IsOpen (Ideal.span (T' : Set D) : Set D) := by
    rw [Finset.coe_image, ← Ideal.map_span, Finset.coe_insert]
    exact IsTateRing.isOpen_map_of_isOpen c hT
  have hden' := Q.hasDenominatorPower_of_isOpen_span T' (c s) (Localization.Away (c s)) hT'
  let _ := Q.locUniformSpace T' (c s) (Localization.Away (c s)) hden'
  have _ := Q.isUniformAddGroup_locUniformSpace T' (c s) (Localization.Away (c s)) hden'
  have _ := Q.isTopologicalRing_locUniformSpace T' (c s) (Localization.Away (c s)) hden'
  have _ := Q.isTateRing_completion_locTopology_of_isTateRing T' (c s) (Localization.Away (c s))
    hden'
  have hL : IsSheafyRing (Completion (Localization.Away (c s))) :=
    Q.isSheafyRing_completion_locTopology T' (c s) _ hden'
      (Ideal.isOpen_of_isOpen_subideal (Ideal.span_mono (Set.subset_insert _ _)) hT') hD
  let j := P.toCompletionLoc T s S hden
  have hj : Continuous j := P.continuous_toCompletionLoc T s S hden
  have hjs : IsUnit (j s) := P.isUnit_toCompletionLoc_of_dvd T s S hden dvd_rfl
  let j' := Q.toCompletionLoc T' (c s) (Localization.Away (c s)) hden'
  have hj' : Continuous j' := Q.continuous_toCompletionLoc T' (c s) _ hden'
  have hjs' : IsUnit (j' (c s)) := Q.isUnit_toCompletionLoc_of_dvd T' (c s) _ hden' dvd_rfl
  -- the map `A⟨T/s⟩ → D⟨T/s⟩`
  obtain ⟨g, ⟨hg, hgj⟩, -⟩ := P.existsUnique_continuous_ringHom_completion_locTopology T s S hden
    (φ := j'.comp c) (hj'.comp hc).continuousAt hjs' fun t ht ↦
      Q.isPowerBounded_toCompletionLoc_mul_unit_inv T' (c s) _ hden' (mul_one _).symm hjs'
        (by simpa [T'] using Or.inr ⟨t, ht, rfl⟩)
  -- the map `D⟨T/s⟩ → A⟨T/s⟩⟨X⟩` extending the map `A⟨X⟩ → A⟨T/s⟩⟨X⟩`
  let ι := algebraMap (Completion S) (restrictedMvPowerSeriesCompletion n (Completion S))
  have hι : Continuous ι := continuous_algebraMap_restrictedMvPowerSeriesCompletion n _
  let m := mapToCompletion hj n
  have hm : Continuous m := (Completion.continuous_coe _).comp (continuous_weightedMap ..)
  have hmc (a : A) : m (c a) = ι (j a) := mapToCompletion_weightedC hj n a
  have hιs : IsUnit (ι (j s)) := hjs.map ι
  have hms : IsUnit (m (c s)) := hmc s ▸ hιs
  obtain ⟨ψ, ⟨hψ, hψj⟩, -⟩ := Q.existsUnique_continuous_ringHom_completion_locTopology T' (c s)
    (Localization.Away (c s)) hden' (φ := m) hm.continuousAt hms fun t ht ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht
      have hunit : hms.unit = hιs.unit := Units.ext (hmc s)
      rw [hunit, hmc, map_mul_unit_inv ι hjs hιs]
      refine IsPowerBounded.map_of_isTateRing ?_ hι.continuousAt
      obtain rfl | ha := Finset.mem_insert.mp ha
      · rw [IsUnit.mul_val_inv]
        exact isPowerBounded_one
      · exact P.isPowerBounded_toCompletionLoc_mul_unit_inv T s S hden (mul_one _).symm hjs
          (by simpa using ha)
  have _ := t2Space_restrictedMvPowerSeriesCompletion n (Completion S)
  exact isSheafyRing_restrictedMvPowerSeriesCompletion hj hj' hg hgj hψ hψj
    (fun _ _ ↦ P.completion_locTopology_ringHom_ext_of_continuous T s S hden _ _) hL

end TauCeti.Huber

end
