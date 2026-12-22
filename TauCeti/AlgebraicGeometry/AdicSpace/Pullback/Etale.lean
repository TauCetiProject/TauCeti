/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.FiniteEtale

/-!
# Base change of étale morphisms of adic spaces

Let `f : X ⟶ S` be an étale morphism of analytic adic spaces and `g : Y ⟶ S` any morphism with `Y`
locally stably sheafy. The fibre product `X ×_S Y` exists, it is locally stably sheafy, and its
projection to `Y` is étale. Locally `f` is an open immersion followed by a finite étale morphism and
another open immersion, and each of the three factors is stable under base change.

The map from the points of `X ×_S Y` to the pairs of points of `X` and `Y` with the same image in
`S` is surjective. In particular the image of the projection to `Y` is the preimage under `g` of the
image of `f`, and jointly surjective families of étale morphisms remain jointly surjective after
base change.

## Main results

* `TauCeti.AdicSpace.IsAnalytic.of_hom`: a space with a morphism to an analytic space is analytic.
* `TauCeti.AdicSpace.IsEtaleLocalDescription.hasPullback`: existence of the fibre product.
* `TauCeti.AdicSpace.IsEtaleLocalDescription.of_isPullback`: étale morphisms are stable under base
  change to a locally stably sheafy adic space.
* `TauCeti.AdicSpace.IsLocallyStablySheafy.of_isPullback_of_isEtaleLocalDescription`: the fibre
  product is locally stably sheafy.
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

/-- **An adic space with a morphism to an analytic adic space is analytic**, since points over
analytic points are analytic. -/
theorem IsAnalytic.of_hom (g : Y ⟶ S) (hS : S.IsAnalytic) : Y.IsAnalytic :=
  isAnalytic_iff_analyticPoints_eq_univ.mpr <| Set.eq_univ_of_univ_subset <| by
    simpa [hS.analyticPoints_eq_univ] using preimage_analyticPoints_subset g.hom

variable {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}

/-- **Existence of the base change of an étale morphism.** If `f : X ⟶ S` is étale and `Y` is
locally stably sheafy, then `X ×_S Y` exists for every `g : Y ⟶ S`. -/
theorem IsEtaleLocalDescription.hasPullback (hf : IsEtaleLocalDescription f) (g : Y ⟶ S)
    (hY : Y.IsLocallyStablySheafy) : HasPullback f g :=
  hasPullback_of_locallyOfWeaklyFiniteType_left_of_isAnalytic g
    hf.locallyOfFiniteType.locallyOfWeaklyFiniteType hf.isAnalytic_target hY

/-- **Étale morphisms are stable under base change** to a locally stably sheafy adic space `Y`. If
`f` is locally an open immersion `j : U ⟶ W`, a finite étale `W ⟶ V` and an open immersion
`V ⟶ S`, then `q` is locally the open immersion of the base change of `U` into that of `W`, the
finite étale projection to the base change of `V`, and the open immersion of the latter in `Y`. -/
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

/-- **The base change of an étale morphism to a locally stably sheafy adic space has locally stably
sheafy source.** -/
theorem IsLocallyStablySheafy.of_isPullback_of_isEtaleLocalDescription (hs : IsPullback p q f g)
    (hf : IsEtaleLocalDescription f) (hY : Y.IsLocallyStablySheafy) : Z.IsLocallyStablySheafy :=
  hY.of_locallyOfFiniteType (hf.of_isPullback hs hY).locallyOfFiniteType

/-! ### Points of the fibre product -/

/-- **Compatible points lift to the base change of an étale morphism** (Scholze, *Perfectoid
spaces*, Lemma 7.3(i)): if `f : X ⟶ S` is étale and `Y` is locally stably sheafy, every pair of
points `x : X` and `y : Y` with the same image in `S` comes from a point of `X ×_S Y`. -/
theorem IsEtaleLocalDescription.exists_point_of_isPullback (hs : IsPullback p q f g)
    (hf : IsEtaleLocalDescription f) (hY : Y.IsLocallyStablySheafy) (x : X.obj) (y : Y.obj)
    (hxy : f.hom.base x = g.hom.base y) :
    ∃ z : Z.obj, p.hom.base z = x ∧ q.hom.base z = y := by
  obtain ⟨c⟩ := hf.exists_affinoid_factorization x
  obtain ⟨x₀, hx⟩ := c.mem
  set φ := comapOfPair c.data.isSheafyTarget c.data.isSheafySource c.data.pairHom
  have hx₀ : c.i.hom.base (φ.hom.base (c.j.hom.base x₀)) = g.hom.base y :=
    calc c.i.hom.base (φ.hom.base (c.j.hom.base x₀))
      _ = (c.j ≫ φ ≫ c.i).hom.base x₀ := by simp only [comp_hom_base_apply]
      _ = f.hom.base (c.u.hom.base x₀) := by rw [← c.fac, comp_hom_base_apply]
      _ = g.hom.base y := (congrArg f.hom.base hx).trans hxy
  -- a stably sheafy affinoid neighbourhood of `y` over the affinoid `Spa(A, A⁺)` of `S`
  obtain ⟨C, _, _, _, _, _, _, _, hC, R, hR, k, _, ⟨y₀, rfl⟩, hkU⟩ :=
    hY.exists_ofPair_isOpenImmersion (y := y) (U := (Opens.map g.hom.base).obj
      ⟨_, c.isOpenImmersion_i.base_open.isOpen_range⟩) ⟨_, hx₀⟩
  have hrange : Set.range (k ≫ g).hom.base ⊆ Set.range c.i.hom.base := by
    rintro _ ⟨v, rfl⟩
    rw [comp_hom_base_apply]
    exact hkU ⟨v, rfl⟩
  let l := liftOfIsOpenImmersion c.i (k ≫ g) hrange
  have hl : l ≫ c.i = k ≫ g := liftOfIsOpenImmersion_fac _ _ _
  obtain ⟨E, a, b, hE, -, hpt⟩ := exists_isPullback_comapOfPair_of_isFiniteEtale
    c.data.isSheafyTarget c.data.isSheafySource hR hC c.data.isFiniteEtale
    (ofPairHomEquiv c.data.isSheafyTarget hR l)
  rw [comapOfPair_ofPairHomEquiv] at hE hpt
  obtain ⟨e, hea, heb⟩ := hpt (c.j.hom.base x₀) y₀ <|
    c.isOpenImmersion_i.base_open.injective <| by
      rw [hx₀, ← comp_hom_base_apply, ← comp_hom_base_apply, hl]
  -- the part of the affinoid fibre product `E` lying over the open `U` of `Spa(B, B⁺)`
  obtain ⟨t, ht⟩ : e ∈ Set.range (pullback.snd c.j a).hom.base := by
    rw [range_pullback_snd_of_isOpenImmersion_left]
    exact ⟨x₀, hea.symm⟩
  have ht' : (pullback.fst c.j a).hom.base t = x₀ :=
    c.isOpenImmersion_j.base_open.injective <| by
      rw [← comp_hom_base_apply, pullback.condition, comp_hom_base_apply, ht, hea]
  have hcond : (pullback.fst c.j a ≫ c.u) ≫ f = (pullback.snd c.j a ≫ b ≫ k) ≫ g := by
    simp only [Category.assoc, c.fac, ← hl]
    rw [pullback.condition_assoc, reassoc_of% hE.w]
  refine ⟨(hs.lift _ _ hcond).hom.base t, ?_, ?_⟩
  · rw [← comp_hom_base_apply, hs.lift_fst, comp_hom_base_apply, ht', hx]
  · rw [← comp_hom_base_apply, hs.lift_snd, comp_hom_base_apply, comp_hom_base_apply, ht, heb]

/-- The image of the base change of an étale morphism `f` along `g` is the preimage under `g` of the
image of `f`. -/
theorem IsEtaleLocalDescription.range_of_isPullback (hs : IsPullback p q f g)
    (hf : IsEtaleLocalDescription f) (hY : Y.IsLocallyStablySheafy) :
    Set.range q.hom.base = g.hom.base ⁻¹' Set.range f.hom.base := by
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨p.hom.base z, by rw [← comp_hom_base_apply, ← comp_hom_base_apply, hs.w]⟩
  · rintro ⟨x, hx⟩
    obtain ⟨z, -, hz⟩ := hf.exists_point_of_isPullback hs hY x y hx
    exact ⟨z, hz⟩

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
