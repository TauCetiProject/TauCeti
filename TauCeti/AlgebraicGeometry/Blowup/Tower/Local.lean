/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Tower.ClosedPoint
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum

/-!
# Assembling point blowups from finitely many local rings

Given distinct closed points of a scheme and a tower of point blowups over each of their local
rings, there is one tower over the whole scheme whose base changes are the prescribed towers.
Its centres lie over the selected points, so it changes nothing elsewhere. This lets local
constructions on a surface be performed at all its finitely many singular points at once.

The towers are assembled one at a time. A tower supported over previously treated closed points
is an isomorphism over the local scheme at a different closed point. The next local tower can
therefore be spread out to its top, without changing any of the previous local base changes.

## References

* [Stacks Project, Lemma 54.6.4](https://stacks.math.columbia.edu/tag/0BFY), the construction
  of a global sequence from sequences over finitely many local rings.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits IsLocalRing

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsPointTowerOver

variable {S Y : Scheme.{u}} {n : ℕ}

/-- Let `s` be a closed point of `S` and `f : Y ⟶ S` a morphism that is an isomorphism near `s`.
Every tower of blowups of `Spec 𝒪_{S,s}` in closed points over its closed point is the base change
to `Spec 𝒪_{S,s}` of the composite with `f` of a point tower on `Y` supported on `f ⁻¹' {s}`. -/
theorem exists_isPointTowerOver_preimage_singleton_isPullback {s : S}
    (hs : IsClosed ({s} : Set S)) (f : Y ⟶ S) (hfs : s ∈ f.isoLocus)
    {W : Scheme.{u}} {T : BlowupTower (Spec (S.presheaf.stalk s)) n W}
    (hT : IsPointTowerOver (Spec (S.presheaf.stalk s))
      {closedPoint (S.presheaf.stalk s)} T) :
    ∃ (Y' : Scheme.{u}) (U : BlowupTower Y n Y') (g : W ⟶ Y'),
      IsPointTowerOver Y (f ⁻¹' {s}) U ∧
        IsPullback g T.toBase (U.toBase ≫ f) (S.fromSpecStalk s) := by
  have hr : Set.range (S.fromSpecStalk s) ⊆ f.isoLocus := by
    rw [Scheme.range_fromSpecStalk]
    exact fun _ hz ↦ hz.mem_open f.isoLocus.isOpen hfs
  let j := f.liftOfRangeSubsetIsoLocus (S.fromSpecStalk s) hr
  have hj : j ≫ f = S.fromSpecStalk s := f.liftOfRangeSubsetIsoLocus_comp _ hr
  have H : IsPullback j (𝟙 _) f (S.fromSpecStalk s) :=
    f.isPullback_of_isIso_of_range_subset_isoLocus (by simpa using hj) hr
  have : Flat j := MorphismProperty.of_isPullback H.flip inferInstance
  have : IsPreimmersion j := MorphismProperty.of_isPullback H.flip inferInstance
  have hjs : f (j (closedPoint (S.presheaf.stalk s))) = s :=
    (Scheme.Hom.comp_apply j f (closedPoint (S.presheaf.stalk s))).symm.trans
      ((congrArg (fun k : Spec (S.presheaf.stalk s) ⟶ S ↦
        k (closedPoint (S.presheaf.stalk s))) hj).trans Scheme.fromSpecStalk_closedPoint)
  obtain ⟨Y', U, g, hU, HU⟩ := hT.exists_isPointTowerOver_image_isPullback
    (ι := j) (fun z hz ↦ by
      obtain rfl := Set.mem_singleton_iff.mp hz
      exact f.isClosed_singleton_of_mem_isoLocus (by rwa [hjs]) (by rwa [hjs]))
  refine ⟨Y', U, g, hU.mono ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    simpa only [Set.mem_singleton_iff.mp hz, Set.mem_preimage, Set.mem_singleton_iff] using hjs
  · simpa only [Category.comp_id] using HU.paste_vert H

/-- Extending a tower only above a closed point `s` leaves any prescribed local base change at
a different point unchanged. This is the preservation step in the finite assembly. -/
private theorem exists_isPullback_append_of_ne {s t : S} (hs : IsClosed ({s} : Set S))
    (hst : t ≠ s) {W V : Scheme.{u}} {m k : ℕ} {T : BlowupTower S m Y}
    {U : BlowupTower Y k V} (hU : IsPointTowerOver Y (T.toBase ⁻¹' {s}) U)
    {L : BlowupTower (Spec (S.presheaf.stalk t)) n W} {g : W ⟶ Y}
    (H : IsPullback g L.toBase T.toBase (S.fromSpecStalk t)) :
    ∃ g' : W ⟶ V, IsPullback g' L.toBase (T.append U).toBase (S.fromSpecStalk t) := by
  have hr : Set.range g ⊆ U.toBase.isoLocus := by
    rintro _ ⟨w, rfl⟩
    apply U.toBase.mem_isoLocus_iff_notMem_centre.mpr
    intro hw
    have hws := hU.centre_toBase_subset_closure hw
    rw [(hs.preimage T.toBase.continuous).closure_eq] at hws
    have heq : T.toBase (g w) = S.fromSpecStalk t (L.toBase w) := by
      rw [← Scheme.Hom.comp_apply, H.w, Scheme.Hom.comp_apply]
    have hspec : T.toBase (g w) ⤳ t := by
      rw [heq]
      exact Scheme.range_fromSpecStalk.subset (Set.mem_range_self _)
    exact hst (hspec.mem_closed hs hws)
  let g' := U.toBase.liftOfRangeSubsetIsoLocus g hr
  have H' : IsPullback g' (𝟙 _) U.toBase g :=
    U.toBase.isPullback_of_isIso_of_range_subset_isoLocus
      (by simp only [Scheme.Hom.liftOfRangeSubsetIsoLocus_comp, Category.id_comp, g']) hr
  exact ⟨g', by simpa only [Category.id_comp, toBase_append] using H'.paste_vert H⟩

/-- **Assembling point blowups over finitely many local rings.** At finitely many distinct closed
points `s i` of `S`, prescribe towers of blowups of `Spec 𝒪_{S,s i}` in closed points over its
closed point. There is a tower over `S`, supported over the points `s i`, whose base change to
every `Spec 𝒪_{S,s i}` is the prescribed tower. It is an isomorphism away from these points by
`TauCeti.AlgebraicGeometry.BlowupTower.IsPointTowerOver.isIso_toBase_restrict`. -/
@[stacks 0BFY "the construction from finitely many local sequences to a global sequence"]
theorem exists_isPointTowerOver_range_isPullback_fromSpecStalk {ι : Type*} [Finite ι]
    (s : ι → S) (hs : Function.Injective s) (hc : ∀ i, IsClosed ({s i} : Set S))
    {d : ι → ℕ} {W : ι → Scheme.{u}}
    (T : ∀ i, BlowupTower (Spec (S.presheaf.stalk (s i))) (d i) (W i))
    (hT : ∀ i, IsPointTowerOver (Spec (S.presheaf.stalk (s i)))
      {closedPoint (S.presheaf.stalk (s i))} (T i)) :
    ∃ (m : ℕ) (Y : Scheme.{u}) (U : BlowupTower S m Y),
      IsPointTowerOver S (Set.range s) U ∧
        ∀ i, ∃ g : W i ⟶ Y, IsPullback g (T i).toBase U.toBase (S.fromSpecStalk (s i)) := by
  classical
  let := Fintype.ofFinite ι
  have aux (F : Finset ι) :
      ∃ (m : ℕ) (Y : Scheme.{u}) (U : BlowupTower S m Y),
        IsPointTowerOver S (s '' (F : Set ι)) U ∧
          ∀ i ∈ F, ∃ g : W i ⟶ Y,
            IsPullback g (T i).toBase U.toBase (S.fromSpecStalk (s i)) := by
    induction F using Finset.induction_on with
    | empty => exact ⟨0, S, .nil, .nil, by simp⟩
    | @insert i F hi ih =>
      obtain ⟨m, Y, U, hU, H⟩ := ih
      have hclosed : IsClosed (s '' (F : Set ι)) := by
        simpa only [Set.image_eq_iUnion] using
          F.finite_toSet.isClosed_biUnion (fun j _ ↦ hc j)
      have hiso : s i ∈ U.toBase.isoLocus := by
        apply U.toBase.mem_isoLocus_iff_notMem_centre.mpr
        intro h
        have hz := hU.centre_toBase_subset_closure h
        rw [hclosed.closure_eq] at hz
        obtain ⟨j, hj, heq⟩ := hz
        exact hi (hs heq ▸ hj)
      obtain ⟨Y', V, g, hV, HV⟩ :=
        (hT i).exists_isPointTowerOver_preimage_singleton_isPullback (hc i) U.toBase hiso
      refine ⟨m + d i, Y', U.append V, ?_, ?_⟩
      · rw [Finset.coe_insert, Set.image_insert_eq]
        exact (hU.mono (Set.subset_insert _ _)).append
          (hV.mono (Set.preimage_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ⟨g, by simpa only [toBase_append] using HV⟩
        · obtain ⟨g₀, Hg₀⟩ := H j hj
          exact exists_isPullback_append_of_ne (hc i) (fun h ↦ hi (hs h ▸ hj)) hV Hg₀
  simpa only [Finset.coe_univ, Set.image_univ, Finset.mem_univ, forall_const] using
    aux Finset.univ

end TauCeti.AlgebraicGeometry.BlowupTower.IsPointTowerOver
