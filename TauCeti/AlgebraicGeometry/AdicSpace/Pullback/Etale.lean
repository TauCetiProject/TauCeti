/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Etale.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.FiniteEtale

/-!
# Base change of étale morphisms of adic spaces

Let `f : X ⟶ S` be an étale morphism of analytic adic spaces and `g : Y ⟶ S` any morphism with `Y`
locally stably sheafy. The fibre product `X ×_S Y` exists and its projection to `Y` is étale. It is
locally stably sheafy by
`TauCeti.AdicSpace.IsLocallyStablySheafy.of_isPullback_of_locallyOfWeaklyFiniteType`, since `f` is
locally of finite type and `g` is adic (`TauCeti.AdicSpace.IsAdic.of_isAnalytic`). Locally `f` is
an open immersion followed by a finite étale morphism and another open immersion, and each of the
three factors is stable under base change.

The map from the points of `X ×_S Y` to the pairs of points of `X` and `Y` with the same image in
`S` is surjective. In particular the image of the projection to `Y` is the preimage under `g` of the
image of `f`, and jointly surjective families of étale morphisms remain jointly surjective after
base change.

## Main results

* `TauCeti.AdicSpace.IsEtaleLocalDescription.hasPullback`: existence of the fibre product.
* `TauCeti.AdicSpace.IsEtaleLocalDescription.of_isPullback`: étale morphisms are stable under base
  change to a locally stably sheafy adic space.
* `TauCeti.AdicSpace.IsEtaleLocalDescription.AffinoidFactorization.exists_of_isStablySheafyRing`:
  the target of the finite étale morphism in a local factorization of an étale morphism can be
  replaced by any smaller stably sheafy open affinoid.
* `TauCeti.AdicSpace.IsEtaleLocalDescription.exists_point_of_isPullback`: compatible points lift to
  the fibre product.
* `TauCeti.AdicSpace.IsEtaleLocalDescription.exists_point_of_isPullback_family`: base change
  preserves jointly surjective families of étale morphisms.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  §8.2, Definition 8.2.16.
* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §7, Lemma 7.3.
-/

public section

open CategoryTheory Limits TopologicalSpace

namespace TauCeti.AdicSpace

open Huber PreAdicSpace

universe u

variable {X Y Z S : AdicSpace.{u}}

variable {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}

/-- **Existence of the base change of an étale morphism.** If `f : X ⟶ S` is étale and `Y` is
locally stably sheafy, then `X ×_S Y` exists for every `g : Y ⟶ S`. -/
theorem IsEtaleLocalDescription.hasPullback (hf : IsEtaleLocalDescription f) (g : Y ⟶ S)
    (hY : Y.IsLocallyStablySheafy) : HasPullback f g :=
  hasPullback_of_locallyOfWeaklyFiniteType_left_of_isAnalytic g
    hf.locallyOfFiniteType.locallyOfWeaklyFiniteType hf.isAnalytic_target hY

/-- **Étale morphisms are stable under base change** to a locally stably sheafy adic space `Y`. -/
theorem IsEtaleLocalDescription.of_isPullback (hs : IsPullback p q f g)
    (hf : IsEtaleLocalDescription f) (hY : Y.IsLocallyStablySheafy) :
    IsEtaleLocalDescription q := by
  have hYan : Y.IsAnalytic := hf.isAnalytic_target.of_hom g
  refine (isEtaleLocalDescription_iff q).mpr ⟨hYan, hYan.of_hom q, fun z ↦ ?_⟩
  obtain ⟨U, V, W, u, i, j, g₀, hu, hz, hi, hj, hg₀, hfac⟩ :=
    ((isEtaleLocalDescription_iff f).mp hf).2.2 (p.hom.base z)
  have hV' : (pullback i g).IsLocallyStablySheafy := hY.of_isOpenImmersion (pullback.snd i g)
  have := hg₀.hasPullback (pullback.fst i g) hV'
  -- the base change of `W ⟶ V ⟶ S` along `g`
  have hW := (IsPullback.of_hasPullback g₀ (pullback.fst i g)).paste_vert
    (IsPullback.of_hasPullback i g)
  -- the base change of `U ⟶ X ⟶ S` along `g`, which is also that of `U ⟶ W ⟶ V ⟶ S`
  have hU := (IsPullback.of_hasPullback u p).paste_vert hs
  rw [hfac] at hU
  have hj' := isOpenImmersion_snd_of_isPullback (hU.of_bot' hW)
  exact ⟨_, _, _, pullback.snd u p, pullback.snd i g, _, pullback.snd g₀ (pullback.fst i g),
    inferInstance, by rwa [range_pullback_snd_of_isOpenImmersion_left], inferInstance, hj',
    hg₀.pullback_snd hV', (hW.lift_snd _ _ _).symm⟩

/-- Étale morphisms are stable under base change on the left leg of a pullback square. -/
theorem IsEtaleLocalDescription.of_isPullback_flip (hs : IsPullback p q f g)
    (hg : IsEtaleLocalDescription g) (hX : X.IsLocallyStablySheafy) : IsEtaleLocalDescription p :=
  .of_isPullback hs.flip hg hX

/-- The second projection of `X ×_S Y` is étale when `X ⟶ S` is and `Y` is locally stably
sheafy. -/
theorem IsEtaleLocalDescription.pullback_snd [HasPullback f g] (hf : IsEtaleLocalDescription f)
    (hY : Y.IsLocallyStablySheafy) : IsEtaleLocalDescription (pullback.snd f g) :=
  .of_isPullback (.of_hasPullback f g) hf hY

/-- The first projection of `X ×_S Y` is étale when `Y ⟶ S` is and `X` is locally stably
sheafy. -/
theorem IsEtaleLocalDescription.pullback_fst [HasPullback f g] (hg : IsEtaleLocalDescription g)
    (hX : X.IsLocallyStablySheafy) : IsEtaleLocalDescription (pullback.fst f g) :=
  .of_isPullback_flip (.of_hasPullback f g) hg hX

/-- **Changing the base of an affinoid factorization of an étale morphism.** Let `F` be a local
factorization of `f : Y ⟶ X` around `y` through a finite étale morphism of affinoids, and let
`k : Spa(R, R⁺) ⟶ X` be an open immersion, with `R` complete, Hausdorff and stably sheafy, whose
image contains `f y` and lies in the open affinoid of `X` used by `F`. Then `f` also factors, around
`y`, through a finite étale morphism of affinoids with target `Spa(R, R⁺)`. -/
theorem IsEtaleLocalDescription.AffinoidFactorization.exists_of_isStablySheafyRing
    {f : Y ⟶ X} {y : Y.obj} (F : AffinoidFactorization f y) {R : Type u} [CommRing R]
    [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [IsHuberRing R] [CompleteSpace R]
    [T2Space R] (hR : IsStablySheafyRing.{u, u} R) {S : Pair R}
    (hS : IsSheafyForEveryPresentation S.plus) (k : ofPair S hS ⟶ X)
    [PreAdicSpace.IsOpenImmersion k.hom] (hk : Set.range k.hom.base ⊆ Set.range F.i.hom.base)
    (hy : f.hom.base y ∈ Set.range k.hom.base) :
    ∃ (E : Type u) (_ : CommRing E) (_ : UniformSpace E) (_ : IsUniformAddGroup E)
      (_ : IsTopologicalRing E) (_ : IsHuberRing E) (_ : CompleteSpace E) (_ : T2Space E)
      (T : Pair E) (hT : IsSheafyForEveryPresentation T.plus) (φ : S.Hom T) (N : AdicSpace.{u})
      (m : N ⟶ Y) (n : N ⟶ ofPair T hT), φ.IsFiniteEtale ∧ PreAdicSpace.IsOpenImmersion m.hom ∧
        PreAdicSpace.IsOpenImmersion n.hom ∧ y ∈ Set.range m.hom.base ∧
          m ≫ f = n ≫ comapOfPair hS hT φ ≫ k := by
  let l := liftOfIsOpenImmersion F.i k hk
  have hl : l ≫ F.i = k := liftOfIsOpenImmersion_fac _ _ _
  have := F.data.isTateRingTarget
  obtain ⟨E, _, _, _, _, _, _, _, T, hT, φ, a, hφ, ha⟩ :=
    exists_isFiniteEtale_isPullback_comapOfPair F.data.isSheafyTarget F.data.isSheafySource hS hR
      F.data.isFiniteEtale (ofPairHomEquiv F.data.isSheafyTarget hS l)
  rw [comapOfPair_ofPairHomEquiv] at ha
  have : PreAdicSpace.IsOpenImmersion a.hom := isOpenImmersion_fst_of_isPullback ha
  refine ⟨E, _, _, ‹_›, _, _, ‹_›, ‹_›, T, hT, φ, pullback a F.j, pullback.snd a F.j ≫ F.u,
    pullback.fst a F.j, hφ, inferInstance, inferInstance, ?_, ?_⟩
  · obtain ⟨q, hqy⟩ := F.mem
    obtain ⟨r, hr⟩ := hy
    have hq : F.j.hom.base q ∈ Set.range a.hom.base := by
      rw [range_fst_of_isPullback ha]
      refine ⟨r, F.isOpenImmersion_i.base_open.injective ?_⟩
      have h := congrArg (fun t : F.U ⟶ X ↦ t.hom.base q) F.fac
      simp only [comp_hom_base_apply] at h
      rw [← comp_hom_base_apply l, hl, hr]
      exact (congrArg (fun a ↦ f.hom.base a) hqy).symm.trans h
    obtain ⟨q', hq'⟩ : q ∈ Set.range (pullback.snd a F.j).hom.base := by
      rw [range_pullback_snd_of_isOpenImmersion_left]
      exact hq
    exact ⟨q', by rw [comp_hom_base_apply, hq', hqy]⟩
  · rw [Category.assoc, F.fac, ← pullback.condition_assoc, ← hl, ← Category.assoc a, ha.w]
    simp only [Category.assoc]

/-! ### Points of the fibre product -/

/-- **Compatible points lift to the base change of an étale morphism** (Scholze, *Perfectoid
spaces*, Lemma 7.3(i)): if `f : X ⟶ S` is étale and `Y` is locally stably sheafy, every pair of
points `x : X` and `y : Y` with the same image in `S` comes from a point of `X ×_S Y`. This is
`TauCeti.AdicSpace.exists_pullback_point`, since `f` is locally of finite type and `g` is adic
over the analytic space `S`. -/
theorem IsEtaleLocalDescription.exists_point_of_isPullback (hs : IsPullback p q f g)
    (hf : IsEtaleLocalDescription f) (hY : Y.IsLocallyStablySheafy) (x : X.obj) (y : Y.obj)
    (hxy : f.hom.base x = g.hom.base y) :
    ∃ z : Z.obj, p.hom.base z = x ∧ q.hom.base z = y :=
  exists_pullback_point hs hf.locallyOfFiniteType.locallyOfWeaklyFiniteType
    (IsAdic.of_isAnalytic g hf.isAnalytic_target) hY x y hxy

/-- The image of the base change of an étale morphism `f` along `g` is the preimage under `g` of the
image of `f`. -/
theorem IsEtaleLocalDescription.range_of_isPullback (hs : IsPullback p q f g)
    (hf : IsEtaleLocalDescription f) (hY : Y.IsLocallyStablySheafy) :
    Set.range q.hom.base = g.hom.base ⁻¹' Set.range f.hom.base :=
  hs.range_snd_hom_base hf.locallyOfFiniteType.locallyOfWeaklyFiniteType
    (IsAdic.of_isAnalytic g hf.isAnalytic_target) hY

/-- **Jointly surjective families of étale morphisms are stable under base change** to a locally
stably sheafy adic space. -/
theorem IsEtaleLocalDescription.exists_point_of_isPullback_family {ι : Type*}
    {X Z : ι → AdicSpace.{u}} {p : ∀ k, Z k ⟶ X k} {q : ∀ k, Z k ⟶ Y} {f : ∀ k, X k ⟶ S}
    (hs : ∀ k, IsPullback (p k) (q k) (f k) g) (hf : ∀ k, IsEtaleLocalDescription (f k))
    (hY : Y.IsLocallyStablySheafy)
    (hsurj : ∀ s : S.obj, ∃ (k : ι) (x : (X k).obj), (f k).hom.base x = s) (y : Y.obj) :
    ∃ (k : ι) (z : (Z k).obj), (q k).hom.base z = y := by
  obtain ⟨k, x, hx⟩ := hsurj (g.hom.base y)
  obtain ⟨z, -, hz⟩ := (hf k).exists_point_of_isPullback (hs k) hY x y hx
  exact ⟨k, z, hz⟩

end TauCeti.AdicSpace
