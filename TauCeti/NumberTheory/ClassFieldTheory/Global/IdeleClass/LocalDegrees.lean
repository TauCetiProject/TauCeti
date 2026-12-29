/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.PlacewiseCohomology
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Range
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
import TauCeti.NumberTheory.ClassFieldTheory.Global.ClassFormation
import TauCeti.NumberTheory.ClassFieldTheory.Global.Semilocal.Brauer

/-!
# The image of `H²` of the ideles in `H²` of the idele classes

For a finite Galois extension `K/F` of number fields with group `G`, this file computes the image
of `H²(G, I_K) → H²(G, C_K)`: its order is the least common multiple of the local degrees. This
says which classes of `H²(G, C_K)` lift to the ideles.

## Main results

* `TauCeti.ClassFieldTheory.forall_nsmul_map_idelesToIdeleClass_eq_zero_iff`: the image is killed
  by `n` exactly when every local degree divides `n`.
* `TauCeti.ClassFieldTheory.natCard_range_map_idelesToIdeleClass_dvd_iff`: the order of the image
  divides `n` exactly when every local degree divides `n`.
* `TauCeti.ClassFieldTheory.surjective_map_idelesToIdeleClass_iff`: the map is surjective exactly
  when every common multiple of the local degrees is a multiple of `[K : F]`.
* `IsDedekindDomain.HeightOneSpectrum.eq_zero_of_map_idelesToIdeleClass_eq_zero_of_forall_ne`,
  `NumberField.InfinitePlace.eq_zero_of_map_idelesToIdeleClass_eq_zero_of_forall_ne`: a class
  supported at one finite or infinite place of `F` that vanishes in `H²(G, C_K)` is zero.
* `IsDedekindDomain.HeightOneSpectrum.surjective_map_idelesToIdeleClass_of_stabilizer_eq_top`,
  `NumberField.InfinitePlace.surjective_map_idelesToIdeleClass_of_stabilizer_eq_top`: the map is
  surjective if one decomposition group is all of `G`.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter VII, §§5–8.
* J. Tate, *Global class field theory*, in Cassels–Fröhlich, *Algebraic Number Theory*,
  Ch. VII, §11.
-/

public section

noncomputable section

open CategoryTheory IsDedekindDomain NumberField groupCohomology TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension Pointwise

namespace TauCeti.ClassFieldTheory

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K]

/-- A class of `H²(G, I_K)` whose semi-local components vanish away from one place `v₀` of `F`,
and that vanishes in `H²(G, C_K)`, is zero. -/
private theorem eq_zero_of_forall_sum_ne (v₀ : HeightOneSpectrum (𝓞 F) ⊕ InfinitePlace F)
    {x : groupCohomology (idelesRep F K) 2}
    (h1 : ∀ v, .inl v ≠ v₀ →
      map (MonoidHom.id _) (idelesToSemilocalUnits (K := F) K v) 2 x = 0)
    (h2 : ∀ v, .inr v ≠ v₀ →
      map (MonoidHom.id _) (idelesToInfiniteSemilocalUnits (K := F) K v) 2 x = 0)
    (h0 : map (MonoidHom.id _) (idelesToIdeleClass F K) 2 x = 0) : x = 0 := by
  let σ : K →ₐ[F] SeparableClosure F := IsSepClosed.lift
  obtain ⟨z, rfl⟩ : ∃ z : groupCohomology (Rep.ofMulDistribMulAction (K ≃ₐ[F] K) Kˣ) 2,
      map (MonoidHom.id _) (unitsToIdeles F K) 2 z = x :=
    (ShortComplex.moduleCat_exact_iff _).1
      (mapShortComplex₂_exact (principalIdeleShortComplex_shortExact F K) 2) x h0
  refine (map_unitsToIdeles_eq_zero_iff_brLocalization_eq_zero σ z).2 ?_
  set y := relBrInfl F K σ z
  have hfin (v : HeightOneSpectrum (𝓞 F)) (hv : .inl v ≠ v₀) : finiteInvAt F v y = 0 := by
    rw [finiteInvAt_eq_zero_iff,
      ← map_unitsToIdeles_idelesToSemilocalUnits_eq_zero_iff_brBaseChange_eq_zero σ z,
      map_id_comp, ModuleCat.comp_apply]
    exact h1 v hv
  have hinf (v : InfinitePlace F) (hv : .inr v ≠ v₀) : infiniteInvAt F v y = 0 := by
    rw [infiniteInvAt_eq_zero_iff,
      ← map_unitsToIdeles_idelesToInfiniteSemilocalUnits_eq_zero_iff_brBaseChange_eq_zero σ z,
      map_id_comp, ModuleCat.comp_apply]
    exact h2 v hv
  -- the sum formula gives the remaining invariant
  have hsum := finsum_finiteInvAt_add_sum_infiniteInvAt_eq_zero F y
  have hfin' (v) : finiteInvAt F v y = 0 := by
    by_cases hv : .inl v = v₀
    · subst hv
      rwa [finsum_eq_single _ v fun v' h ↦ hfin v' (Sum.inl_injective.ne h),
        Finset.sum_eq_zero fun w _ ↦ hinf w Sum.inr_ne_inl, add_zero] at hsum
    · exact hfin v hv
  have hinf' (v) : infiniteInvAt F v y = 0 := by
    by_cases hv : .inr v = v₀
    · subst hv
      rwa [finsum_eq_zero_of_forall_eq_zero hfin', zero_add,
        Fintype.sum_eq_single v fun v' h ↦ hinf v' (Sum.inr_injective.ne h)] at hsum
    · exact hinf v hv
  refine Prod.ext (DFinsupp.ext fun v ↦ ?_) (funext fun v ↦ ?_)
  · rw [brLocalization_fst_apply]
    exact (finiteInvAt_eq_zero_iff F v y).1 (hfin' v)
  · rw [brLocalization_snd_apply]
    exact (infiniteInvAt_eq_zero_iff F v y).1 (hinf' v)

/-- If `n` kills the image in `H²(G, C_K)` of every class of `H²(G, I_K)`, then `n` kills every
class of `H²(G, I_K)` whose semi-local components vanish away from one place `v₀` of `F`. -/
private theorem nsmul_eq_zero_of_forall_sum_ne (v₀ : HeightOneSpectrum (𝓞 F) ⊕ InfinitePlace F)
    {n : ℕ} (h : ∀ x : groupCohomology (idelesRep F K) 2,
      n • map (MonoidHom.id _) (idelesToIdeleClass F K) 2 x = 0)
    {x : groupCohomology (idelesRep F K) 2}
    (h1 : ∀ v, .inl v ≠ v₀ →
      map (MonoidHom.id _) (idelesToSemilocalUnits (K := F) K v) 2 x = 0)
    (h2 : ∀ v, .inr v ≠ v₀ →
      map (MonoidHom.id _) (idelesToInfiniteSemilocalUnits (K := F) K v) 2 x = 0) :
    n • x = 0 :=
  eq_zero_of_forall_sum_ne v₀ (fun v hv ↦ by rw [map_nsmul, h1 v hv, smul_zero])
    (fun v hv ↦ by rw [map_nsmul, h2 v hv, smul_zero]) (by rw [map_nsmul]; exact h x)

end TauCeti.ClassFieldTheory

namespace IsDedekindDomain.HeightOneSpectrum

open TauCeti.ClassFieldTheory

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K]

/-- Let `x ∈ H²(Gal(K/F), I_K)` vanish in `H²(Gal(K/F), C_K)`. If `x` has zero semi-local
component at every infinite place of `F` and at every finite place of `F` other than `v₀`, then
`x = 0`. -/
theorem eq_zero_of_map_idelesToIdeleClass_eq_zero_of_forall_ne (v₀ : HeightOneSpectrum (𝓞 F))
    {x : groupCohomology (idelesRep F K) 2}
    (h0 : map (MonoidHom.id _) (idelesToIdeleClass F K) 2 x = 0)
    (h1 : ∀ v ≠ v₀, map (MonoidHom.id _) (idelesToSemilocalUnits (K := F) K v) 2 x = 0)
    (h2 : ∀ v, map (MonoidHom.id _) (idelesToInfiniteSemilocalUnits (K := F) K v) 2 x = 0) :
    x = 0 :=
  eq_zero_of_forall_sum_ne (.inl v₀) (fun v hv ↦ h1 v (ne_of_apply_ne _ hv))
    (fun v _ ↦ h2 v) h0

end IsDedekindDomain.HeightOneSpectrum

namespace NumberField.InfinitePlace

open TauCeti.ClassFieldTheory

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K]

/-- Let `x ∈ H²(Gal(K/F), I_K)` vanish in `H²(Gal(K/F), C_K)`. If `x` has zero semi-local
component at every finite place of `F` and at every infinite place of `F` other than `v₀`, then
`x = 0`. -/
theorem eq_zero_of_map_idelesToIdeleClass_eq_zero_of_forall_ne (v₀ : InfinitePlace F)
    {x : groupCohomology (idelesRep F K) 2}
    (h0 : map (MonoidHom.id _) (idelesToIdeleClass F K) 2 x = 0)
    (h1 : ∀ v, map (MonoidHom.id _) (idelesToSemilocalUnits (K := F) K v) 2 x = 0)
    (h2 : ∀ v ≠ v₀, map (MonoidHom.id _) (idelesToInfiniteSemilocalUnits (K := F) K v) 2 x = 0) :
    x = 0 :=
  eq_zero_of_forall_sum_ne (.inr v₀) (fun v _ ↦ h1 v)
    (fun v hv ↦ h2 v (ne_of_apply_ne _ hv)) h0

end NumberField.InfinitePlace

namespace TauCeti.ClassFieldTheory

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K]

variable (F K)

/-- For a finite Galois extension `K/F` of number fields with group `G`, the image of
`H²(G, I_K) → H²(G, C_K)` is killed by `n` exactly when the order of the decomposition group of
every finite and every infinite place of `K` divides `n`. -/
theorem forall_nsmul_map_idelesToIdeleClass_eq_zero_iff (n : ℕ) :
    (∀ x : groupCohomology (idelesRep F K) 2,
        n • map (MonoidHom.id _) (idelesToIdeleClass F K) 2 x = 0) ↔
      (∀ w : HeightOneSpectrum (𝓞 K),
        Nat.card (MulAction.stabilizer (K ≃ₐ[F] K) w.asIdeal) ∣ n) ∧
      ∀ w : InfinitePlace K, Nat.card (MulAction.stabilizer (K ≃ₐ[F] K) w) ∣ n := by
  constructor
  · intro h
    classical
    refine ⟨fun w ↦ ?_, fun w ↦ ?_⟩
    · let v := w.under (𝓞 F)
      rw [← v.exponent_groupCohomology_two_semilocalUnitsRep w,
        AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero]
      intro a
      obtain ⟨x, hx, hx'⟩ :=
        exists_groupCohomology_map_semilocal_eq (K := F) K 2 (DFinsupp.single v a) 0
      have h0 := nsmul_eq_zero_of_forall_sum_ne (.inl v) h
        (fun v' hv ↦ by rw [hx, DFinsupp.single_eq_of_ne (ne_of_apply_ne Sum.inl hv)])
        (fun v' _ ↦ by rw [hx', Pi.zero_apply])
      simpa [hx] using
        congrArg (fun y ↦ map (MonoidHom.id _) (idelesToSemilocalUnits (K := F) K v) 2 y) h0
    · let v := w.comap (algebraMap F K)
      rw [← v.exponent_groupCohomology_two_infiniteSemilocalUnitsRep w,
        AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero]
      intro a
      obtain ⟨x, hx, hx'⟩ := exists_groupCohomology_map_semilocal_eq (K := F) K 2 0 (Pi.single v a)
      have h0 := nsmul_eq_zero_of_forall_sum_ne (.inr v) h
        (fun v' _ ↦ by rw [hx, DFinsupp.zero_apply])
        (fun v' hv ↦ by rw [hx', Pi.single_eq_of_ne (ne_of_apply_ne Sum.inr hv)])
      simpa [hx'] using
        congrArg (fun y ↦ map (MonoidHom.id _) (idelesToInfiniteSemilocalUnits (K := F) K v) 2 y) h0
  · rintro ⟨hfin, hinf⟩ x
    have h0 : n • x = 0 := by
      refine eq_zero_of_forall_groupCohomology_map_semilocal_eq_zero K 2 (fun v ↦ ?_) (fun v ↦ ?_)
      · obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 K) v
        rw [map_nsmul]
        refine AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.1 ?_ _
        rw [HeightOneSpectrum.exponent_groupCohomology_two_semilocalUnitsRep _ w]
        exact hfin w
      · obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := K) v
        rw [map_nsmul]
        refine AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.1 ?_ _
        rw [InfinitePlace.exponent_groupCohomology_two_infiniteSemilocalUnitsRep _ w]
        exact hinf w
    rw [← map_nsmul, h0, map_zero]

/-- The order of the image of `H²(G, I_K) → H²(G, C_K)` is the additive order of this map, because
`H²(G, C_K)` is cyclic. -/
private theorem natCard_range_map_idelesToIdeleClass_eq_addOrderOf :
    Nat.card (LinearMap.range
        (map (A := idelesRep F K) (MonoidHom.id _) (idelesToIdeleClass F K) 2).hom) =
      addOrderOf (map (A := idelesRep F K) (MonoidHom.id _)
        (idelesToIdeleClass F K) 2).hom.toAddMonoidHom := by
  have := isAddCyclic_groupCohomology_two_ideleClassRep F K
  rw [← AddMonoidHom.card_range_eq_addOrderOf]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x ↦ by
    rw [LinearMap.mem_range, AddMonoidHom.mem_range, LinearMap.toAddMonoidHom_coe])

/-- **The order of the image of `H²(G, I_K) → H²(G, C_K)` is the least common multiple of the
local degrees.** For a finite Galois extension `K/F` of number fields with group `G`, the order of
the image divides `n` exactly when the order of the decomposition group of every finite and every
infinite place of `K` divides `n`. These orders are the local degrees
(`HeightOneSpectrum.card_stabilizer_eq_finrank_adicCompletion`,
`InfinitePlace.card_stabilizer_eq_finrank_completion`). -/
theorem natCard_range_map_idelesToIdeleClass_dvd_iff (n : ℕ) :
    Nat.card (LinearMap.range
        (map (A := idelesRep F K) (MonoidHom.id _) (idelesToIdeleClass F K) 2).hom) ∣ n ↔
      (∀ w : HeightOneSpectrum (𝓞 K),
        Nat.card (MulAction.stabilizer (K ≃ₐ[F] K) w.asIdeal) ∣ n) ∧
      ∀ w : InfinitePlace K, Nat.card (MulAction.stabilizer (K ≃ₐ[F] K) w) ∣ n := by
  rw [← forall_nsmul_map_idelesToIdeleClass_eq_zero_iff,
    natCard_range_map_idelesToIdeleClass_eq_addOrderOf, addOrderOf_dvd_iff_nsmul_eq_zero,
    AddMonoidHom.ext_iff]
  simp

/-- **When every class of `H²(G, C_K)` lifts to the ideles.** For a finite Galois extension `K/F`
of number fields with group `G`, the map `H²(G, I_K) → H²(G, C_K)` is surjective exactly when every
natural number divisible by the orders of the decomposition groups of all finite and all infinite
places of `K` is divisible by `[K : F]`, that is, when the least common multiple of the local
degrees is `[K : F]`. -/
theorem surjective_map_idelesToIdeleClass_iff :
    Function.Surjective
      (map (A := idelesRep F K) (MonoidHom.id _) (idelesToIdeleClass F K) 2) ↔
      ∀ n : ℕ, (∀ w : HeightOneSpectrum (𝓞 K),
          Nat.card (MulAction.stabilizer (K ≃ₐ[F] K) w.asIdeal) ∣ n) →
        (∀ w : InfinitePlace K, Nat.card (MulAction.stabilizer (K ≃ₐ[F] K) w) ∣ n) →
        Module.finrank F K ∣ n := by
  have := isAddCyclic_groupCohomology_two_ideleClassRep F K
  have hc := natCard_groupCohomology_two_ideleClassRep F K
  have : Finite (groupCohomology (ideleClassRep F K) 2) :=
    Nat.finite_of_card_ne_zero (hc ▸ Module.finrank_pos.ne')
  have hA := natCard_range_map_idelesToIdeleClass_dvd_iff F K
  -- a morphism of `ModuleCat` acts as its linear map `.hom`, which acts as its `AddMonoidHom`
  rw [← LinearMap.toAddMonoidHom_coe, AddMonoidHom.surjective_iff_addOrderOf_eq_natCard]
  rw [hc, ← natCard_range_map_idelesToIdeleClass_eq_addOrderOf]
  refine ⟨fun h n hfin hinf ↦ ?_, fun h ↦ ?_⟩
  · rw [← h]
    exact (hA n).2 ⟨hfin, hinf⟩
  · have hG (H : Subgroup (K ≃ₐ[F] K)) : Nat.card H ∣ Module.finrank F K :=
      H.card_subgroup_dvd_card.trans (IsGalois.card_aut_eq_finrank F K).dvd
    exact Nat.dvd_antisymm ((hA _).2 ⟨fun _ ↦ hG _, fun _ ↦ hG _⟩)
      (h _ ((hA _).1 dvd_rfl).1 ((hA _).1 dvd_rfl).2)

end TauCeti.ClassFieldTheory

namespace IsDedekindDomain.HeightOneSpectrum

open TauCeti.ClassFieldTheory

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K]

/-- For a finite Galois extension `K/F` of number fields, if the decomposition group of some finite
place `w` of `K` is all of `Gal(K/F)`, then `H²(Gal(K/F), I_K) → H²(Gal(K/F), C_K)` is
surjective. -/
theorem surjective_map_idelesToIdeleClass_of_stabilizer_eq_top (w : HeightOneSpectrum (𝓞 K))
    (hw : MulAction.stabilizer (K ≃ₐ[F] K) w.asIdeal = ⊤) :
    Function.Surjective
      (map (A := idelesRep F K) (MonoidHom.id _) (idelesToIdeleClass F K) 2) := by
  refine (surjective_map_idelesToIdeleClass_iff F K).2 fun n h _ ↦ ?_
  simpa only [hw, Subgroup.card_top, IsGalois.card_aut_eq_finrank] using h w

end IsDedekindDomain.HeightOneSpectrum

namespace NumberField.InfinitePlace

open TauCeti.ClassFieldTheory

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K]

/-- For a finite Galois extension `K/F` of number fields, if the decomposition group of some
infinite place `w` of `K` is all of `Gal(K/F)`, then `H²(Gal(K/F), I_K) → H²(Gal(K/F), C_K)` is
surjective. -/
theorem surjective_map_idelesToIdeleClass_of_stabilizer_eq_top (w : InfinitePlace K)
    (hw : MulAction.stabilizer (K ≃ₐ[F] K) w = ⊤) :
    Function.Surjective
      (map (A := idelesRep F K) (MonoidHom.id _) (idelesToIdeleClass F K) 2) := by
  refine (surjective_map_idelesToIdeleClass_iff F K).2 fun n _ h ↦ ?_
  simpa only [hw, Subgroup.card_top, IsGalois.card_aut_eq_finrank] using h w

end NumberField.InfinitePlace
