/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.PlacewiseCohomology
import TauCeti.Algebra.AddCircle
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
import TauCeti.NumberTheory.ClassFieldTheory.Global.ClassFormation
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.GaloisModule
import TauCeti.NumberTheory.ClassFieldTheory.Global.RelativeBrauerLocalization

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
* `TauCeti.ClassFieldTheory.eq_zero_of_map_idelesToIdeleClass_eq_zero_of_forall_ne`: a class
  supported at one place of `F` that vanishes in `H²(G, C_K)` is zero.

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

/-- The semi-local `H²` at a finite place is killed by `m` exactly when the local degree, the order
of a decomposition group, divides `m`. -/
private theorem forall_nsmul_semilocal_eq_zero_iff (v : HeightOneSpectrum (𝓞 F))
    (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal] (m : ℕ) :
    (∀ a : groupCohomology (semilocalUnitsRep K v) 2, m • a = 0) ↔
      Nat.card (MulAction.stabilizer (K ≃ₐ[F] K) w.asIdeal) ∣ m := by
  have := HeightOneSpectrum.isGalois_adicCompletion v w
  have := finite_of_valuativeExtension (v.adicCompletion F) (w.adicCompletion K)
  let e : groupCohomology (semilocalUnitsRep K v) 2 ≃+
      groupCohomology (Rep.ofAlgebraAutOnUnits (v.adicCompletion F) (w.adicCompletion K)) 2 :=
    (((_root_.TateCohomology.isoGroupCohomology (R := ℤ) 2).app _).symm ≪≫
      HeightOneSpectrum.semilocalUnitsTateCohomologyIsoPos v w 2 ≪≫
      (_root_.TateCohomology.isoGroupCohomology (R := ℤ) 2).app _).toLinearEquiv.toAddEquiv
  let σ : w.adicCompletion K →ₐ[v.adicCompletion F] SeparableClosure (v.adicCompletion F) :=
    IsSepClosed.lift
  let g := (invMap (v.adicCompletion F)).toAddMonoidHom.comp
    (relBrInfl (v.adicCompletion F) (w.adicCompletion K) σ)
  rw [HeightOneSpectrum.card_stabilizer_eq_finrank_adicCompletion v w]
  refine AddCircle.forall_nsmul_eq_zero_iff_of_injective_of_range_eq_torsionBy 1
    (f := g.comp e.toAddMonoidHom)
    (((invMap (v.adicCompletion F)).injective.comp (relBrInfl_injective _ _ σ)).comp
      e.injective) ?_
  exact (e.surjective.range_comp g).trans (range_invMap_comp_relBrInfl _ _ σ)

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

/-- The semi-local `H²` at an infinite place is killed by `m` exactly when the local degree, the
order of a decomposition group, divides `m`. -/
private theorem forall_nsmul_infiniteSemilocal_eq_zero_iff (v : InfinitePlace F)
    (w : InfinitePlace K) [w.LiesOver v] (m : ℕ) :
    (∀ a : groupCohomology (infiniteSemilocalUnitsRep K v) 2, m • a = 0) ↔
      Nat.card (MulAction.stabilizer (K ≃ₐ[F] K) w) ∣ m := by
  have hc := InfinitePlace.card_stabilizer_eq_finrank_completion v w
  have := InfinitePlace.isGalois_completion v w
  let e : groupCohomology (infiniteSemilocalUnitsRep K v) 2 ≃+
      groupCohomology (Rep.ofAlgebraAutOnUnits v.Completion w.Completion) 2 :=
    (((_root_.TateCohomology.isoGroupCohomology (R := ℤ) 2).app _).symm ≪≫
      InfinitePlace.infiniteSemilocalUnitsTateCohomologyIsoPos v w 2 ≪≫
      (_root_.TateCohomology.isoGroupCohomology (R := ℤ) 2).app _).toLinearEquiv.toAddEquiv
  rw [hc]
  rcases w.isUnramified_or_isRamified F with h | h
  · rw [InfinitePlace.IsUnramified.finrank_eq_one v h] at hc ⊢
    have : Subsingleton (w.Completion ≃ₐ[v.Completion] w.Completion) := by
      have : Subsingleton (MulAction.stabilizer (K ≃ₐ[F] K) w) :=
        (Nat.card_eq_one_iff_unique.1 hc).1
      exact (InfinitePlace.decompositionEquiv v w).symm.injective.subsingleton
    have : Subsingleton
        (groupCohomology (Rep.ofAlgebraAutOnUnits v.Completion w.Completion) 2) :=
      ModuleCat.subsingleton_of_isZero (isZero_groupCohomology_succ_of_subsingleton
        (Rep.ofAlgebraAutOnUnits v.Completion w.Completion) 1)
    have := e.injective.subsingleton
    exact iff_of_true (fun _ ↦ Subsingleton.elim _ _) (one_dvd m)
  · have hf := InfinitePlace.IsRamified.finrank_eq_two v h
    have : FiniteDimensional v.Completion w.Completion := .of_finrank_pos (by rw [hf]; norm_num)
    have hv : v.IsReal := by
      have := h.isReal
      rwa [InfinitePlace.LiesOver.comap_eq w v] at this
    let σ : w.Completion →ₐ[v.Completion] SeparableClosure v.Completion := by
      have : Algebra.IsAlgebraic v.Completion w.Completion := .of_finite _ _
      exact IsSepClosed.lift
    let g := (infiniteInvMap v).comp (relBrInfl v.Completion w.Completion σ)
    have hs : Function.Surjective (relBrInfl v.Completion w.Completion σ) := fun x ↦
      (mem_range_relBrInfl_iff_brBaseChange_eq_zero _ _ σ x).2
        (brCompletion_eq_zero_of_isComplex w h.isComplex _)
    rw [hf]
    refine AddCircle.forall_nsmul_eq_zero_iff_of_injective_of_range_eq_torsionBy 1
      (f := g.comp e.toAddMonoidHom)
      (((infiniteInvMap_injective v).comp (relBrInfl_injective _ _ σ)).comp
        e.injective) ?_
    exact (e.surjective.range_comp g).trans
      ((hs.range_comp _).trans (range_infiniteInvMap_of_isReal v hv))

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

/-- Let `x ∈ H²(Gal(K/F), I_K)` have zero semi-local component at every infinite place of `F` and
at every finite place of `F` other than `v₀`. If `x` vanishes in `H²(Gal(K/F), C_K)`, then
`x = 0`. -/
theorem eq_zero_of_map_idelesToIdeleClass_eq_zero_of_forall_ne (v₀ : HeightOneSpectrum (𝓞 F))
    {x : groupCohomology (idelesRep F K) 2}
    (h1 : ∀ v ≠ v₀, map (MonoidHom.id _) (idelesToSemilocalUnits (K := F) K v) 2 x = 0)
    (h2 : ∀ v, map (MonoidHom.id _) (idelesToInfiniteSemilocalUnits (K := F) K v) 2 x = 0)
    (h0 : map (MonoidHom.id _) (idelesToIdeleClass F K) 2 x = 0) : x = 0 :=
  eq_zero_of_forall_sum_ne (.inl v₀) (fun v hv ↦ h1 v (ne_of_apply_ne _ hv))
    (fun v _ ↦ h2 v) h0

/-- Let `x ∈ H²(Gal(K/F), I_K)` have zero semi-local component at every finite place of `F` and
at every infinite place of `F` other than `v₀`. If `x` vanishes in `H²(Gal(K/F), C_K)`, then
`x = 0`. -/
theorem eq_zero_of_map_idelesToIdeleClass_eq_zero_of_forall_ne_infinitePlace (v₀ : InfinitePlace F)
    {x : groupCohomology (idelesRep F K) 2}
    (h1 : ∀ v, map (MonoidHom.id _) (idelesToSemilocalUnits (K := F) K v) 2 x = 0)
    (h2 : ∀ v ≠ v₀, map (MonoidHom.id _) (idelesToInfiniteSemilocalUnits (K := F) K v) 2 x = 0)
    (h0 : map (MonoidHom.id _) (idelesToIdeleClass F K) 2 x = 0) : x = 0 :=
  eq_zero_of_forall_sum_ne (.inr v₀) (fun v _ ↦ h1 v)
    (fun v hv ↦ h2 v (ne_of_apply_ne _ hv)) h0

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
      have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
      refine (forall_nsmul_semilocal_eq_zero_iff v w n).1 fun a ↦ ?_
      obtain ⟨x, hx, hx'⟩ :=
        exists_groupCohomology_map_semilocal_eq (K := F) K 2 (DFinsupp.single v a) 0
      have h0 : n • x = 0 := eq_zero_of_map_idelesToIdeleClass_eq_zero_of_forall_ne v
        (fun v' hv ↦ by rw [map_nsmul, hx, DFinsupp.single_eq_of_ne hv, smul_zero])
        (fun v' ↦ by rw [map_nsmul, hx', Pi.zero_apply, smul_zero])
        (by rw [map_nsmul]; exact h x)
      rw [← DFinsupp.single_eq_same
          (β := fun v : HeightOneSpectrum (𝓞 F) ↦ groupCohomology (semilocalUnitsRep K v) 2)
          (i := v) (b := a), ← hx, ← map_nsmul, h0, map_zero]
    · let v := w.comap (algebraMap F K)
      have : w.LiesOver v := ⟨rfl⟩
      refine (forall_nsmul_infiniteSemilocal_eq_zero_iff v w n).1 fun a ↦ ?_
      obtain ⟨x, hx, hx'⟩ := exists_groupCohomology_map_semilocal_eq (K := F) K 2 0 (Pi.single v a)
      have h0 : n • x = 0 := eq_zero_of_map_idelesToIdeleClass_eq_zero_of_forall_ne_infinitePlace v
        (fun v' ↦ by rw [map_nsmul, hx, DFinsupp.zero_apply, smul_zero])
        (fun v' hv ↦ by rw [map_nsmul, hx', Pi.single_eq_of_ne hv, smul_zero])
        (by rw [map_nsmul]; exact h x)
      rw [← Pi.single_eq_same (M := fun v ↦ groupCohomology (infiniteSemilocalUnitsRep K v) 2) v a,
        ← hx', ← map_nsmul, h0, map_zero]
  · rintro ⟨hfin, hinf⟩ x
    have h0 : n • x = 0 := by
      refine eq_zero_of_forall_groupCohomology_map_semilocal_eq_zero K 2 (fun v ↦ ?_) (fun v ↦ ?_)
      · obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 K) v
        have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
        rw [map_nsmul]
        exact (forall_nsmul_semilocal_eq_zero_iff _ w n).2 (hfin w) _
      · obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := K) v
        have : w.LiesOver (w.comap (algebraMap F K)) := ⟨rfl⟩
        rw [map_nsmul]
        exact (forall_nsmul_infiniteSemilocal_eq_zero_iff _ w n).2 (hinf w) _
    rw [← map_nsmul, h0, map_zero]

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
  have := isAddCyclic_groupCohomology_two_ideleClassRep F K
  have : IsAddCyclic (LinearMap.range
      (map (A := idelesRep F K) (MonoidHom.id _) (idelesToIdeleClass F K) 2).hom) :=
    isAddCyclic_of_injective (LinearMap.range _).subtype.toAddMonoidHom Subtype.val_injective
  rw [← forall_nsmul_map_idelesToIdeleClass_eq_zero_iff, ← IsAddCyclic.exponent_eq_card,
    AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero]
  exact ⟨fun h x ↦ congrArg Subtype.val (h ⟨_, x, rfl⟩),
    fun h ⟨_, x, hx⟩ ↦ Subtype.ext (hx ▸ h x)⟩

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
  set R := LinearMap.range
    (map (A := idelesRep F K) (MonoidHom.id _) (idelesToIdeleClass F K) 2).hom
  have hc := natCard_groupCohomology_two_ideleClassRep F K
  have : Finite (groupCohomology (ideleClassRep F K) 2) :=
    Nat.finite_of_card_ne_zero (hc ▸ Module.finrank_pos.ne')
  have hA := natCard_range_map_idelesToIdeleClass_dvd_iff F K
  refine ⟨fun hs n hfin hinf ↦ ?_, fun h ↦ ?_⟩
  · have := (hA n).2 ⟨hfin, hinf⟩
    rwa [LinearMap.range_eq_top.2 hs, Nat.card_congr Submodule.topEquiv.toEquiv, hc] at this
  · have hd : Nat.card R.toAddSubgroup ∣ Module.finrank F K :=
      hc ▸ AddSubgroup.card_addSubgroup_dvd_card _
    have htop : R.toAddSubgroup = ⊤ := AddSubgroup.eq_top_of_card_eq _ <|
      (Nat.dvd_antisymm hd (h _ ((hA _).1 dvd_rfl).1 ((hA _).1 dvd_rfl).2)).trans hc.symm
    exact LinearMap.range_eq_top.1 <| Submodule.toAddSubgroup_injective <|
      htop.trans Submodule.top_toAddSubgroup.symm

/-- For a finite Galois extension `K/F` of number fields, if the decomposition group of some finite
place `w` of `K` is all of `Gal(K/F)`, then `H²(Gal(K/F), I_K) → H²(Gal(K/F), C_K)` is
surjective. -/
theorem surjective_map_idelesToIdeleClass_of_stabilizer_eq_top (w : HeightOneSpectrum (𝓞 K))
    (hw : MulAction.stabilizer (K ≃ₐ[F] K) w.asIdeal = ⊤) :
    Function.Surjective
      (map (A := idelesRep F K) (MonoidHom.id _) (idelesToIdeleClass F K) 2) := by
  refine (surjective_map_idelesToIdeleClass_iff F K).2 fun n h _ ↦ ?_
  simpa only [hw, Subgroup.card_top, IsGalois.card_aut_eq_finrank] using h w

/-- For a finite Galois extension `K/F` of number fields, if the decomposition group of some
infinite place `w` of `K` is all of `Gal(K/F)`, then `H²(Gal(K/F), I_K) → H²(Gal(K/F), C_K)` is
surjective. -/
theorem surjective_map_idelesToIdeleClass_of_stabilizer_infinitePlace_eq_top (w : InfinitePlace K)
    (hw : MulAction.stabilizer (K ≃ₐ[F] K) w = ⊤) :
    Function.Surjective
      (map (A := idelesRep F K) (MonoidHom.id _) (idelesToIdeleClass F K) 2) := by
  refine (surjective_map_idelesToIdeleClass_iff F K).2 fun n _ h ↦ ?_
  simpa only [hw, Subgroup.card_top, IsGalois.card_aut_eq_finrank] using h w

end TauCeti.ClassFieldTheory
