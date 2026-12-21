/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Separated
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Functors on rings that are proper over a ring

Let `Z : CommRingCat ⥤ Type*` be a functor on commutative rings with a map
`s : Z ⟶ h_D` to the functor `h_D = Hom(D, -)` corepresented by a ring `D`, so that every point
`z ∈ Z(C)` has a *structure map* `s(z) : D ⟶ C`. Then `Z` is *proper over `D`*
(`CategoryTheory.Functor.IsProperOver`) if

* its diagonal is closed (`CategoryTheory.Functor.IsSeparated` for the rings themselves): for all
  `x, y ∈ Z(C)` there is an ideal `I` of `C` such that a ring map `f : C ⟶ C'` makes the images of
  `x` and `y` in `Z(C')` agree exactly when `I ⊆ ker f`; and
* it satisfies the valuative criterion with one universal point: there are a ring `T` and a point
  `a ∈ Z(T)` such that for every algebraically closed field `K`, every valuation subring `O` of `K`
  and every point `z ∈ Z(K)` whose structure map sends `D` into `O`, some ring map `T ⟶ O` carries
  `a` to `z`, read in `Z(K)` through the inclusion `O ⊆ K`.

The conditions are modelled on the functor of points of a scheme proper over `Spec D`, whose
separatedness gives the closed diagonal; as universal point one can take the point with values in
the product of the rings of a finite affine open cover, the valuative criterion of properness
supplying the factorisation through `O`. That example is not proved here. No finiteness condition
is imposed.

## Main results

* `CategoryTheory.Functor.isProperOver_uliftCoyoneda_of_isIntegral`: for an integral ring map
  `D ⟶ B`, the functor corepresented by `B` is proper over `D`, with the identity of `B` as its
  universal point, because valuation rings are integrally closed.
* `CategoryTheory.Functor.IsProperOver.of_comp`: a functor proper over `E` through a map
  `E ⟶ D` is proper over `D`.
* `CategoryTheory.Functor.IsProperOver.of_isPullback`: the pullback of two morphisms from proper
  functors over a separated target is proper over `D` when their structure maps are compatible
  over `T` via a ring map `ψ : T ⟶ D`.
* `CategoryTheory.Functor.IsProperOver.baseChange`: the pullback of a proper functor over `D`
  along a ring map `D ⟶ T` is proper over `T`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem II.4.7 (the valuative
  criterion of properness).
* `grh-lean`, https://github.com/lsernau/grh-lean (commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
  `src/Lib/Cohomology/ProperBaseChange/PlaceSpace.lean` (`New.Variety.IsProperOver`) and
  `src/Lib/Cohomology/Etale/ProperFunctors.lean` (`New.Variety.IsProperOver.of_isPullback`,
  `New.Variety.IsProperOver.baseChange`), generalized in `of_isPullback` from proper to separated
  target `W` and to arbitrary universes.
* https://github.com/TauCetiProject/TauCeti/pull/46737 (Dharmavati213): the definition, statements
  and proofs of this file are taken from its `Proper.lean`.
-/

public section

open CategoryTheory Opposite

universe w u

namespace CategoryTheory.Functor

/-- A functor `Z` on commutative rings with a map `s : Z ⟶ h_D` to the functor corepresented by `D`
is *proper over `D`* if
(i) its diagonal is closed: for all `x, y ∈ Z(C)` there is an ideal `I` of `C` such that
`f : C ⟶ C'` makes `Z(f)(x) = Z(f)(y)` exactly when `I ⊆ ker f`; and
(ii) it satisfies a valuative criterion with one universal point: there are a ring `T` and
`a ∈ Z(T)` such that for every algebraically closed field `K`, every valuation subring `O` of `K`
and every `z ∈ Z(K)` whose structure map `s(z) : D ⟶ K` sends `D` into `O`, some ring map
`g : T ⟶ O` carries `a` to `z`, read in `Z(K)` through the inclusion `O ⊆ K`. -/
structure IsProperOver (Z : CommRingCat.{u} ⥤ Type (max w u)) {D : CommRingCat.{u}}
    (s : Z ⟶ uliftCoyoneda.{w}.obj (op D)) : Prop where
  /-- The diagonal of `Z` is closed. -/
  isSeparated : Z.IsSeparated (𝟭 CommRingCat.{u})
  /-- The valuative criterion with one universal point `a ∈ Z(T)`. -/
  exists_universal_valuative_lift : ∃ (T : CommRingCat.{u}) (a : Z.obj T),
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (O : ValuationSubring K)
      (z : Z.obj (CommRingCat.of K)),
        (∀ d : D, (ULift.down (s.app _ z) : D ⟶ CommRingCat.of K) d ∈ O) →
        ∃ g : T ⟶ CommRingCat.of O, Z.map (g ≫ CommRingCat.ofHom O.subtype) a = z

namespace IsProperOver

variable {Z : CommRingCat.{u} ⥤ Type (max w u)} {D E : CommRingCat.{u}}
  {s : Z ⟶ uliftCoyoneda.{w}.obj (op D)}

/-- A functor proper over `E` through a ring map `φ : E ⟶ D` is proper over `D`: a structure map
sending `D` into a valuation ring sends `E` into it as well. -/
lemma of_comp (φ : E ⟶ D) (h : Z.IsProperOver (s ≫ uliftCoyoneda.{w}.map φ.op)) :
    Z.IsProperOver s where
  isSeparated := h.isSeparated
  exists_universal_valuative_lift := by
    obtain ⟨T, a, ha⟩ := h.exists_universal_valuative_lift
    exact ⟨T, a, fun K _ _ O z hz ↦ ha K O z fun e ↦ hz (φ e)⟩

end IsProperOver

/-- If `φ : D ⟶ B` is an integral ring map, the functor corepresented by `B`, with the map to `h_D`
induced by `φ`, is proper over `D`. Its universal point is the identity of `B`: a ring map
`ψ : B ⟶ K` to a field sending `D` into a valuation subring `O` sends all of `B` into `O`, since
the elements of `B` are integral over `D` and `O` is integrally closed in `K`. -/
theorem isProperOver_uliftCoyoneda_of_isIntegral {D B : CommRingCat.{u}} (φ : D ⟶ B)
    (hφ : φ.hom.IsIntegral) :
    (uliftCoyoneda.{w}.obj (op B)).IsProperOver (uliftCoyoneda.{w}.map φ.op) where
  isSeparated :=
    ((CorepresentableBy.equivUliftCoyonedaIso _ B).symm (Iso.refl _)).isSeparated
  exists_universal_valuative_lift := by
    refine ⟨B, ⟨𝟙 B⟩, fun K _ _ O z hz ↦ ?_⟩
    obtain ⟨ψ : B ⟶ CommRingCat.of K⟩ := z
    have hB (b : B) : ψ b ∈ O := by
      -- With this algebra structure `IsIntegral D (ψ b)` unfolds to
      -- `(ψ.hom.comp φ.hom).IsIntegralElem (ψ b)` (`RingHom.algebraMap_toAlgebra`).
      let alg := (ψ.hom.comp φ.hom).toAlgebra
      exact ValuationSubring.isIntegral_iff_forall_algebraMap_mem.1 ((hφ b).map ψ.hom) O
        fun d ↦ by simpa [alg, RingHom.algebraMap_toAlgebra] using hz d
    exact ⟨CommRingCat.ofHom (ψ.hom.codRestrict O hB),
      ULift.ext (CommRingCat.hom_ext (RingHom.ext fun b ↦ by simp))⟩

namespace IsProperOver

variable {Z : CommRingCat.{u} ⥤ Type (max w u)} {D : CommRingCat.{u}}
  {s : Z ⟶ uliftCoyoneda.{w}.obj (op D)}

/-- **Pullback of proper functors.** Let `V` be the pullback of `u : Z ⟶ W` and `p : Y ⟶ W`, with
projections `q : V ⟶ Z` and `v : V ⟶ Y`. If `Z` is proper over `D` (through `s`), `W` is
separated, `Y` is proper over `T` (through `t`), and `v ≫ t = (q ≫ s) ≫ uliftCoyoneda.map ψ.op`
for a ring map `ψ : T ⟶ D`, then `V` is proper over `D` (through `q ≫ s`). -/
theorem of_isPullback {V Y W : CommRingCat.{u} ⥤ Type (max w u)} {T : CommRingCat.{u}}
    {t : Y ⟶ uliftCoyoneda.{w}.obj (op T)} {q : V ⟶ Z} {v : V ⟶ Y} {u : Z ⟶ W} {p : Y ⟶ W}
    (hZ : Z.IsProperOver s) (hW : W.IsSeparated (𝟭 CommRingCat.{u}))
    (hY : Y.IsProperOver t) (hpb : IsPullback q v u p)
    (ψ : T ⟶ D) (hψ : v ≫ t = (q ≫ s) ≫ uliftCoyoneda.{w}.map ψ.op) :
    V.IsProperOver (q ≫ s) where
  isSeparated := hZ.isSeparated.of_isPullback hY.isSeparated hpb
  exists_universal_valuative_lift := by
    -- Form `R = (P ⊗_ℤ Q) / I` via the binary coproduct of `P` and `Q` in `CommRingCat`,
    -- where `I` cuts out equality of the images of `a ∈ Z(P)` and `c ∈ Y(Q)` in `W`.
    obtain ⟨P, a, ha⟩ := hZ.exists_universal_valuative_lift
    obtain ⟨Q, c, hc⟩ := hY.exists_universal_valuative_lift
    let cocone := CommRingCat.coproductCocone P Q
    let hcolim := CommRingCat.coproductCoconeIsColimit P Q
    obtain ⟨I, hI⟩ :=
      (isSeparated_iff.1 hW) (W.map cocone.inl (u.app P a)) (W.map cocone.inr (p.app Q c))
    let R : CommRingCat.{u} := CommRingCat.of (cocone.pt ⧸ I)
    let π : cocone.pt ⟶ R := CommRingCat.ofHom (Ideal.Quotient.mk I)
    let φP : P ⟶ R := cocone.inl ≫ π
    let φQ : Q ⟶ R := cocone.inr ≫ π
    have hagree : u.app R (Z.map φP a) = p.app R (Y.map φQ c) := by
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply,
        Functor.map_comp_apply, Functor.map_comp_apply]
      exact (hI π).2 (fun r hr ↦ (Ideal.Quotient.eq_zero_iff_mem).2 hr)
    obtain ⟨x, hqx, hvx⟩ :=
      Limits.Types.exists_of_isPullback (hpb.app R) (Z.map φP a) (Y.map φQ c) hagree
    refine ⟨R, x, fun K _ _ O z hz ↦ ?_⟩
    -- Lift the projections of `z` to `O`-points through `a` and `c`.
    obtain ⟨f, hf⟩ := ha K O (q.app (CommRingCat.of K) z) hz
    have hbase : ∀ r : T, (ULift.down (t.app (CommRingCat.of K)
        (v.app (CommRingCat.of K) z)) : T ⟶ CommRingCat.of K) r ∈ O := fun r ↦ by
      have hcomm : t.app (CommRingCat.of K) (v.app (CommRingCat.of K) z) =
          ((q ≫ s) ≫ uliftCoyoneda.{w}.map ψ.op).app (CommRingCat.of K) z :=
        ConcreteCategory.congr_hom
          (congrArg (fun α ↦ NatTrans.app α (CommRingCat.of K)) hψ) z
      rw [hcomm]
      exact hz (ψ r)
    obtain ⟨l, hl⟩ := hc K O (v.app (CommRingCat.of K) z) hbase
    -- The two `O`-lifts agree in `W` over `K`, hence over `O` by separatedness, so they glue.
    have hW_K : W.map (CommRingCat.ofHom O.subtype) (W.map f (u.app P a)) =
        W.map (CommRingCat.ofHom O.subtype) (W.map l (p.app Q c)) := by
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply,
        ← NatTrans.naturality_apply, ← NatTrans.naturality_apply, hf, hl]
      exact ConcreteCategory.congr_hom
        (congrArg (fun α ↦ NatTrans.app α (CommRingCat.of K)) hpb.w) z
    have hW_O : W.map f (u.app P a) = W.map l (p.app Q c) :=
      hW.map_injective_of_injective (CommRingCat.ofHom O.subtype) Subtype.val_injective hW_K
    let h : cocone.pt ⟶ CommRingCat.of O := Limits.BinaryCofan.IsColimit.desc hcolim f l
    have h_inl : cocone.inl ≫ h = f := Limits.BinaryCofan.IsColimit.inl_desc hcolim f l
    have h_inr : cocone.inr ≫ h = l := Limits.BinaryCofan.IsColimit.inr_desc hcolim f l
    have hI_ker : I ≤ RingHom.ker h.hom := (hI h).1 (by
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, h_inl, h_inr, hW_O])
    let k : R ⟶ CommRingCat.of O := CommRingCat.ofHom (Ideal.Quotient.lift I h.hom hI_ker)
    have hπk : π ≫ k = h := CommRingCat.hom_ext
      ((CommRingCat.hom_comp π k).trans (Ideal.Quotient.lift_comp_mk I h.hom hI_ker))
    have hφP_k : φP ≫ k = f := by rw [Category.assoc, hπk, h_inl]
    have hφQ_k : φQ ≫ k = l := by rw [Category.assoc, hπk, h_inr]
    refine ⟨k, Limits.Types.ext_of_isPullback (hpb.app (CommRingCat.of K)) ?_ ?_⟩
    · rw [NatTrans.naturality_apply, hqx, ← Functor.map_comp_apply, ← Category.assoc, hφP_k, hf]
    · rw [NatTrans.naturality_apply, hvx, ← Functor.map_comp_apply, ← Category.assoc, hφQ_k, hl]

/-- **Base change of a proper functor.** If `Z` is proper over `D` through `s` and `V` is the
pullback of `s : Z ⟶ h_D` along `uliftCoyoneda.map φ.op : h_T ⟶ h_D` for a ring map `φ : D ⟶ T`,
then `V` is proper over `T` through the projection `v : V ⟶ h_T`. -/
theorem baseChange {V : CommRingCat.{u} ⥤ Type (max w u)} {T : CommRingCat.{u}}
    (hZ : Z.IsProperOver s) (φ : D ⟶ T) {q : V ⟶ Z} {v : V ⟶ uliftCoyoneda.{w}.obj (op T)}
    (hpb : IsPullback q v s (uliftCoyoneda.{w}.map φ.op)) :
    V.IsProperOver v := by
  have hT : (uliftCoyoneda.{w}.obj (op T)).IsProperOver (𝟙 _) := by
    simpa using isProperOver_uliftCoyoneda_of_isIntegral.{w} (𝟙 T)
      (RingHom.isIntegral_of_surjective _ Function.surjective_id)
  have hD : (uliftCoyoneda.{w}.obj (op D)).IsSeparated (𝟭 CommRingCat.{u}) :=
    ((CorepresentableBy.equivUliftCoyonedaIso _ D).symm (Iso.refl _)).isSeparated
  simpa using hT.of_isPullback hD hZ hpb.flip φ (by simpa using hpb.w)

end IsProperOver

end CategoryTheory.Functor
