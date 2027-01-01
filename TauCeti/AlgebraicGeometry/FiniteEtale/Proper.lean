/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Henselian
public import TauCeti.AlgebraicGeometry.FiniteEtale.Fiber
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Clopen
import TauCeti.AlgebraicGeometry.FiniteEtale.Clopen
import TauCeti.AlgebraicGeometry.FiniteEtale.FieldExtension
import TauCeti.AlgebraicGeometry.FiniteEtale.GeometricallyConnected
import TauCeti.AlgebraicGeometry.FiniteEtale.SubalgebraModel
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.RingTheory.Henselization.RationalPoint

/-!
# Finite étale covers of proper schemes under extension of a separably closed field

Let `K / k` be an extension of separably closed fields, for instance of algebraically closed ones,
and `X` a proper scheme over `k`. Every finite étale cover of `X_K = X ×_k K` is the base
change of a finite étale cover of `X`
(`TauCeti.FiniteEtaleScheme.essSurj_pullback_of_isProper`), and base change is an equivalence of
categories (`TauCeti.FiniteEtaleScheme.isEquivalence_pullback_of_isProper`). The characteristic is
arbitrary; properness cannot be dropped in positive characteristic.

An algebraic extension of a separably closed field is purely inseparable, and finite étale covers do
not change under such an extension
(`TauCeti.FiniteEtaleScheme.essSurj_pullback_of_isPurelyInseparable`), so one may assume that
`k` is algebraically closed. The proof in that case has three steps.

* **Restriction to the closed fibre.** Let `X` be proper and flat over a Noetherian henselian local
  ring `R`, with closed fibre `X₀`. A finite étale `X`-scheme `Y` is again proper and flat over `R`,
  so its open and closed subsets correspond to those of `Y ×_X X₀`
  (`TauCeti.AlgebraicGeometry.bijOn_isClopen_preimage_of_isPullback`). Hence restriction of finite
  étale schemes from `X` to `X₀` is fully faithful
  (`TauCeti.FiniteEtaleScheme.fullyFaithfulPullbackOfIsProperOfFlat`).
* **Constant families.** Let `R` be moreover a `k`-algebra with residue field `k`, and let `X` be
  proper over `k`. The inclusion `s : X ⟶ X ×_k R` of the closed fibre is a section of the
  projection `q`. For a finite étale cover `Y` of `X ×_k R`, the covers `Y` and `q^* s^* Y` have
  isomorphic restrictions along `s`, so they are isomorphic
  (`TauCeti.FiniteEtaleScheme.essSurj_pullback_of_henselianLocalRing`).
* **Reduction to a henselian base.** A finite étale cover of `X_K` is defined over a finitely
  generated `k`-subalgebra `B` of `K`
  (`TauCeti.FiniteEtaleScheme.exists_subalgebra_fg_nonempty_pullback_iso`), and the inclusion of
  `B` in `K` factors through the henselization `R` of `B` at a `k`-rational point
  (`Subalgebra.exists_henselianLocalRing_factorization`). Over `X ×_k R` the cover comes from `X`.

## Main results

* `TauCeti.FiniteEtaleScheme.fullyFaithfulPullbackOfIsProperOfFlat`: restriction to the closed
  fibre is fully faithful.
* `TauCeti.FiniteEtaleScheme.essSurj_pullback_of_isProper`: finite étale covers of the base change
  of a proper scheme to `K` descend to `k`.
* `TauCeti.FiniteEtaleScheme.isEquivalence_pullback_of_isProper`: base change from `k` to `K` is an
  equivalence on finite étale covers of a proper scheme.

## References

* A. Grothendieck, *SGA 1*, Exposé X, Corollary 1.8.
* The Stacks Project, [Tag 0A48](https://stacks.math.columbia.edu/tag/0A48) and
  [Tag 0A49](https://stacks.math.columbia.edu/tag/0A49).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.FiniteEtaleScheme

variable {X X₀ T : Scheme.{u}}

section Henselian

variable {R : Type u} [CommRing R] [HenselianLocalRing R] [IsNoetherianRing R]

/-- **Finite étale covers and the closed fibre.** Let `X` be proper and flat over a Noetherian
henselian local ring `R`, and `i : X₀ ⟶ X` its base change along a closed immersion `t : T ⟶ Spec R`
whose image is the closed point, for instance the closed fibre. Then restriction of finite étale
schemes along `i` is fully faithful. -/
noncomputable def fullyFaithfulPullbackOfIsProperOfFlat {f : X ⟶ Spec (.of R)} [IsProper f]
    [Flat f] {i : X₀ ⟶ X} {f₀ : X₀ ⟶ T} {t : T ⟶ Spec (.of R)} [IsClosedImmersion t]
    (H : IsPullback i f₀ f t) (ht : Set.range t = {IsLocalRing.closedPoint R}) :
    (pullback i).FullyFaithful :=
  fullyFaithfulPullbackOfBijOnIsClopen i fun Y ↦
    AlgebraicGeometry.bijOn_isClopen_preimage_of_isPullback (f := Y.obj.hom ≫ f)
      ((isPullback_pullbackFst i Y).flip.paste_horiz H.flip).flip ht

/-- **Finite étale covers of a constant proper family.** Let `X₀` be proper over a field `k` and `R`
a Noetherian henselian local `k`-algebra with a `k`-algebra map to `k`, that is, with residue field
`k`. Let `X` be the base change `X₀ ×_k R`, with projection `q : X ⟶ X₀`. Every finite étale
`X`-scheme is the base change along `q` of a finite étale `X₀`-scheme. -/
theorem essSurj_pullback_of_henselianLocalRing {k : Type u} [Field k] [Algebra k R]
    (σ : R →ₐ[k] k) {p : X₀ ⟶ Spec (.of k)} [IsProper p] {q : X ⟶ X₀} {f : X ⟶ Spec (.of R)}
    (H : IsPullback q f p (Spec.algebraMap k R)) : (pullback q).EssSurj := by
  have : IsProper f := MorphismProperty.of_isPullback H inferInstance
  have : Flat f := MorphismProperty.of_isPullback H inferInstance
  -- The point `t` of `Spec R` given by `σ` is the closed point.
  let t : Spec (.of k) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (σ : R →+* k))
  have ht : t ≫ Spec.algebraMap k R = 𝟙 _ := Spec.map_algHom_comp_map_algebraMap_self σ
  have : IsClosedImmersion t := t.isClosedImmersion_of_comp_eq_id ht
  have hrange : Set.range t = {IsLocalRing.closedPoint R} := by
    have hsub : (Set.range t).Subsingleton := Set.subsingleton_range t
    refine hsub.eq_singleton_of_mem ?_
    obtain ⟨x⟩ : Nonempty (Spec (.of k)) := inferInstance
    exact (IsLocalRing.specializes_closedPoint (t x)).mem_closed t.isClosedEmbedding.isClosed_range
      ⟨x, rfl⟩
  -- It gives a section `s` of `q`, which is the inclusion of the closed fibre.
  let s : X₀ ⟶ X := H.lift (𝟙 X₀) (p ≫ t) (by rw [Category.id_comp, Category.assoc, ht,
    Category.comp_id])
  have hsq : s ≫ q = 𝟙 X₀ := H.lift_fst ..
  have Hs : IsPullback s p f t := by
    refine IsPullback.of_right (h₁₂ := q) (h₂₂ := Spec.algebraMap k R) (v₁₃ := p) ?_
      (H.lift_snd ..) H
    rw [hsq, ht]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  -- Restriction along `s` is fully faithful, and `q^*` followed by it is the identity.
  let F := fullyFaithfulPullbackOfIsProperOfFlat Hs hrange
  have := F.full
  have := F.faithful
  have : (pullback q ⋙ pullback s).EssSurj :=
    Functor.essSurj_of_iso (pullbackId.symm ≪≫ eqToIso (by rw [hsq]) ≪≫ pullbackComp s q)
  exact Functor.essSurj_of_comp_fully_faithful _ (pullback s)

end Henselian

/-- The case of an algebraically closed field `k` of
`TauCeti.FiniteEtaleScheme.essSurj_pullback_of_isProper`. -/
private theorem essSurj_pullback_of_isProper_of_isAlgClosed {k K : Type u} [Field k]
    [IsAlgClosed k] [Field K] [IsSepClosed K] [Algebra k K] {X' : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} [IsProper p]
    {p' : X' ⟶ Spec (.of K)} {g : X' ⟶ X} (H : IsPullback g p' p (Spec.algebraMap k K)) :
    (pullback g).EssSurj := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated p
  refine ⟨fun Y ↦ ?_⟩
  obtain ⟨B, hB, Y₀, ⟨e⟩⟩ := exists_subalgebra_fg_nonempty_pullback_iso H Y
  obtain ⟨R, _, _, _, _, φ, ψ, σ, hψφ⟩ := B.exists_henselianLocalRing_factorization hB
  -- The morphism `X' ⟶ X ×_k B` factors as `a ≫ b` through `X ×_k R`.
  let a : X' ⟶ Limits.pullback p (Spec.algebraMap k R) :=
    pullback.lift g (p' ≫ Spec.map (CommRingCat.ofHom (ψ : R →+* K))) (by
      rw [Category.assoc, Spec.map_algHom_comp_map_algebraMap ψ, H.w])
  let b : Limits.pullback p (Spec.algebraMap k R) ⟶ Limits.pullback p (Spec.algebraMap k B) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (φ : B →+* R)))
      (by rw [Category.assoc, Spec.map_algHom_comp_map_algebraMap φ, pullback.condition])
  have hab : a ≫ b = pullback.lift g (p' ≫ Spec.algebraMap B K)
      (by rw [Category.assoc, Spec.algebraMap_comp_algebraMap, H.w]) := by
    apply pullback.hom_ext
    · simp [a, b]
    · simp only [a, b, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, ← Spec.map_comp,
        ← CommRingCat.ofHom_comp]
      have h : (ψ : R →+* K).comp (φ : B →+* R) = algebraMap B K := congrArg AlgHom.toRingHom hψφ
      rw [h]
  -- Over `X ×_k R` the cover comes from `X`.
  have := essSurj_pullback_of_henselianLocalRing σ
    (IsPullback.of_hasPullback p (Spec.algebraMap k R))
  have hY : (pullback a).essImage Y :=
    ⟨(pullback b).obj Y₀, ⟨(pullbackComp a b).symm.app Y₀ ≪≫ eqToIso (by rw [hab]) ≪≫ e⟩⟩
  have hag : a ≫ pullback.fst _ _ = g := pullback.lift_fst ..
  exact .ofNatIso ((pullbackComp a (pullback.fst _ _)).symm ≪≫ eqToIso (by rw [hag]))
    (Functor.essImage_comp_apply_of_essSurj.mpr hY)

/-- **Finite étale covers of a proper scheme descend to a separably closed base field.** Let `K / k`
be an extension of separably closed fields, for instance of algebraically closed ones, `X` a proper
scheme over `k` and `X'` its base change to `K`. Every finite étale `X'`-scheme is the base change
of a finite étale `X`-scheme. The characteristic is arbitrary. -/
theorem essSurj_pullback_of_isProper {k K : Type u} [Field k] [IsSepClosed k] [Field K]
    [IsSepClosed K] [Algebra k K] {X' : Scheme.{u}} {p : X ⟶ Spec (.of k)} [IsProper p]
    {p' : X' ⟶ Spec (.of K)} {g : X' ⟶ X} (H : IsPullback g p' p (Spec.algebraMap k K)) :
    (pullback g).EssSurj := by
  -- Pass to the algebraic closures `k'` and `K'`, over which `X` has the base changes `X₁` and
  -- `X₂`, with projections `q : X₁ ⟶ X` and `r : X₂ ⟶ X'`.
  let k' := AlgebraicClosure k
  let K' := AlgebraicClosure K
  let := (IsAlgClosed.lift : k' →ₐ[k] K').toAlgebra
  have : IsScalarTower k k' K' :=
    .of_algebraMap_eq fun a ↦ ((IsAlgClosed.lift : k' →ₐ[k] K').commutes a).symm
  let q := pullback.fst p (Spec.algebraMap k k')
  let r := pullback.fst p' (Spec.algebraMap K K')
  let m : Limits.pullback p' (Spec.algebraMap K K') ⟶ Limits.pullback p (Spec.algebraMap k k') :=
    pullback.lift (r ≫ g) (pullback.snd _ _ ≫ Spec.algebraMap k' K') (by
      rw [Category.assoc, Category.assoc, Spec.algebraMap_comp_algebraMap, H.w,
        ← Spec.algebraMap_comp_algebraMap k K K', pullback.condition_assoc])
  have hmq : m ≫ q = r ≫ g := pullback.lift_fst ..
  have Hm : IsPullback m (pullback.snd _ _) (pullback.snd _ _) (Spec.algebraMap k' K') := by
    refine IsPullback.of_right (h₁₂ := q) (h₂₂ := Spec.algebraMap k k') (v₁₃ := p) ?_
      (pullback.lift_snd ..) (.of_hasPullback _ _)
    rw [hmq, Spec.algebraMap_comp_algebraMap, ← Spec.algebraMap_comp_algebraMap k K K']
    exact (IsPullback.of_hasPullback p' (Spec.algebraMap K K')).paste_horiz H
  have := essSurj_pullback_of_isProper_of_isAlgClosed Hm
  have : (pullback q).EssSurj := essSurj_pullback_of_isPurelyInseparable
    (IsPullback.of_hasPullback p (Spec.algebraMap k k')).flip
  -- Base change along `r` is fully faithful, and `r^* g^*` is isomorphic to `m^* q^*`.
  let F := fullyFaithfulPullbackOfIsSepClosed
    (IsPullback.of_hasPullback p' (Spec.algebraMap K K'))
  have := F.full
  have := F.faithful
  have : (pullback g ⋙ pullback r).EssSurj := Functor.essSurj_of_iso
    ((pullbackComp m q).symm ≪≫ eqToIso (by rw [hmq]) ≪≫ pullbackComp r g)
  exact Functor.essSurj_of_comp_fully_faithful _ (pullback r)

/-- **Finite étale covers of a proper scheme do not change under extension of a separably
closed base field.** Let `X` be proper over a separably closed field `k` and `X'` its base change to
a separably closed extension field `K`. Base change along `X' ⟶ X` is an equivalence between the
categories of finite étale schemes over `X` and over `X'`. The characteristic is arbitrary. -/
theorem isEquivalence_pullback_of_isProper {k K : Type u} [Field k] [IsSepClosed k] [Field K]
    [IsSepClosed K] [Algebra k K] {X' : Scheme.{u}} {p : X ⟶ Spec (.of k)} [IsProper p]
    {p' : X' ⟶ Spec (.of K)} {g : X' ⟶ X} (H : IsPullback g p' p (Spec.algebraMap k K)) :
    (pullback g).IsEquivalence :=
  have := essSurj_pullback_of_isProper H
  isEquivalence_pullback_of_isSepClosed_of_essSurj H

end TauCeti.FiniteEtaleScheme
