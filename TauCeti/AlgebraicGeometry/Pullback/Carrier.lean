/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Diagonal
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.RingHom.Integral
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.GlueMorphisms
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.SplitEpi

/-!
# Underlying sets and residue fields of fibre products

In any cartesian square of schemes, the topological image of either projection is the preimage of
the image of the opposite morphism (`AlgebraicGeometry.Scheme.Pullback.range_fst_of_isPullback`
and `AlgebraicGeometry.Scheme.Pullback.range_snd_of_isPullback`), extending Mathlib's
`range_fst` and `range_snd` from chosen pullbacks to arbitrary cartesian squares. If moreover the
second projection is injective on points, the fibre of the first projection over a point `x` has
the same cardinality as the fibre of the opposite map over the image of `x`
(`AlgebraicGeometry.Scheme.natCard_preimage_fst_singleton_of_isPullback`), as for the inverse
image of a closed subscheme.

Let `t` be a point of `X ×_S Y` lying over `x ∈ X`, `y ∈ Y` and `s ∈ S`. Mathlib's
`AlgebraicGeometry.Scheme.Pullback.ofPointTensor` is the canonical map
`κ(x) ⊗[κ(s)] κ(y) ⟶ κ(t)`. In general `κ(t)` is only the fraction field of the image of this
map. If `κ(x)` is integral over `κ(s)`, for instance if `X → S` is finite, or unramified and
locally of finite type, then the map is surjective. So `κ(t)` is then generated as a ring by the
images of `κ(x)` and `κ(y)`. The proof uses that `κ(x) ⊗[κ(s)] κ(y)` is integral over the field
`κ(y)`, so all of its primes are maximal.

For a base change of a finite étale cover, this shows that each residue field of the base change
is a quotient of a base change of a residue field of the cover, as used in the proof of Stacks,
Lemma 58.31.1 (0EYD).

## Main results

* `CategoryTheory.IsPullback.toLRSHom`: the forgetful functor from schemes to locally ringed
  spaces preserves pullback squares.

* `AlgebraicGeometry.Scheme.Pullback.range_fst_of_isPullback` and
  `AlgebraicGeometry.Scheme.Pullback.range_snd_of_isPullback`: the topological range of a
  projection in a cartesian square of schemes is the preimage of the opposite morphism's range.
* `AlgebraicGeometry.Scheme.Pullback.range_section_of_isPullback`: the points of a base change
  lying over the image of a section form the image of the base-changed section.
* `AlgebraicGeometry.Scheme.Pullback.fst_diagonal_apply` and
  `AlgebraicGeometry.Scheme.Pullback.snd_diagonal_apply`: both projections send the image of a
  point under the diagonal back to that point.
* `AlgebraicGeometry.Scheme.natCard_preimage_fst_singleton_of_isPullback`: if the second
  projection of a pullback square is injective, the fibres of the first projection have the same
  cardinality as the corresponding fibres of the opposite map.
* `AlgebraicGeometry.Scheme.isEmpty_pullback_SpecMap_localizationAway_iff`: the base change of a
  basic open `Spec R[1/r] ⟶ Spec R` along `t` is empty exactly when `r` vanishes at every point
  of the source of `t`.
* `AlgebraicGeometry.Scheme.Pullback.ofPointTensor_surjective`: `κ(x) ⊗[κ(s)] κ(y) ⟶ κ(t)` is
  surjective when `κ(x)` is integral over `κ(s)`.
* `AlgebraicGeometry.Scheme.Pullback.closure_range_residueFieldMap_eq_top`: in that case `κ(t)`
  is generated as a ring by the images of `κ(x)` and `κ(y)`.
* `AlgebraicGeometry.Scheme.Pullback.surjective_liftEquiv_residueFieldMap`: consequently, for
  rings `K ⟶ K'` such that `κ(t)` is a `K'`-algebra containing the image of `κ(y)`, the induced
  map `K' ⊗[K] κ(x) ⟶ κ(t)` is surjective.

The forgetful functor from schemes to locally ringed spaces preserves pullbacks. The proof
uses affine-cover reductions following Mathlib.AlgebraicGeometry.Pullbacks and
`Scheme.Pullback.hasPullback_of_cover`.
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.Pullback

universe u

/-- In a cartesian square of schemes, the range of the first projection is the preimage of the
range of the opposite morphism. -/
theorem range_fst_of_isPullback {P X Y S : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ S} {g : Y ⟶ S} (h : IsPullback fst snd f g) :
    Set.range fst = f ⁻¹' Set.range g := by
  rw [← h.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.mpr h.isoPullback.hom.surjective, Set.image_univ, range_fst]

/-- In a cartesian square of schemes, the range of the second projection is the preimage of the
range of the opposite morphism. -/
theorem range_snd_of_isPullback {P X Y S : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ S} {g : Y ⟶ S} (h : IsPullback fst snd f g) :
    Set.range snd = g ⁻¹' Set.range f :=
  range_fst_of_isPullback h.flip

/-- **The points over a section are the base-changed section.** Let `Y'` be the base change of
`p : Y ⟶ S` along `t : S' ⟶ S`, with projections `πY : Y' ⟶ Y` and `q : Y' ⟶ S'`. If `s` is a
section of `p` and `s'` a section of `q` with `s' ≫ πY = t ≫ s`, then the points of `Y'` lying
over the image of `s` are exactly the image of `s'`. For instance, the base change of a rational
point of a scheme over a field `K` along a field extension `K'/K` is the only point lying over
it. -/
theorem range_section_of_isPullback {S S' Y Y' : Scheme.{u}} {p : Y ⟶ S} {q : Y' ⟶ S'}
    {t : S' ⟶ S} {πY : Y' ⟶ Y} (hY : IsPullback πY q p t) {s : S ⟶ Y} (hs : s ≫ p = 𝟙 S)
    {s' : S' ⟶ Y'} (hs' : s' ≫ q = 𝟙 S') (w : s' ≫ πY = t ≫ s) :
    Set.range s' = πY ⁻¹' Set.range s :=
  range_fst_of_isPullback (hY.of_sections hs hs' w)

/-- The first projection sends the image of a point under the diagonal back to that point. -/
theorem fst_diagonal_apply {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    pullback.fst f f (pullback.diagonal f x) = x := by
  rw [← Scheme.Hom.comp_apply, pullback.diagonal_fst]
  rfl

/-- The second projection sends the image of a point under the diagonal back to that point. -/
theorem snd_diagonal_apply {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) :
    pullback.snd f f (pullback.diagonal f x) = x := by
  rw [← Scheme.Hom.comp_apply, pullback.diagonal_snd]
  rfl

variable {X Y S : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ S}

/-- If `t` is a point of `X ×_S Y` over `x ∈ X` and `κ(x)` is integral over `κ(f x)`, then the
canonical map `κ(x) ⊗[κ(s)] κ(y) ⟶ κ(t)` is surjective. -/
theorem ofPointTensor_surjective (t : ↑(pullback f g))
    (h : (f.residueFieldMap (pullback.fst f g t)).hom.IsIntegral) :
    Function.Surjective (ofPointTensor t) := by
  -- At every point `p` of `Spec (κ(x) ⊗[κ(s)] κ(y))` the residue field `κ(p)` is a quotient of
  -- the tensor product, as `p` is maximal, and it factors through `κ` of the image point.
  have key (T : Triplet f g) (hT : T.tensorInr.hom.IsIntegral) (p : Spec T.tensor) :
      Function.Surjective (ofPointTensor (T.SpecTensorTo p)) := by
    have := p.isPrime
    have hp : p.asIdeal.IsMaximal := by
      refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _ hT p.asIdeal ?_
      rw [Ideal.eq_bot_of_prime (Ideal.comap _ p.asIdeal)]
      exact Ideal.bot_isMaximal
    have e := T.Spec_ofPointTensor_SpecTensorTo p
    rw [← Spec.map_residueFieldIso_inv_eq_fromSpecResidueField, ← Spec.map_comp, ← Spec.map_comp,
      ← Spec.map_comp, Spec.map_inj] at e
    intro z
    obtain ⟨w₀, hw₀⟩ := (ConcreteCategory.bijective_of_isIso
      (Spec.residueFieldIso T.tensor p).inv).2 (T.SpecTensorTo.residueFieldMap p z)
    obtain ⟨w, rfl⟩ := p.asIdeal.algebraMap_residueField_surjective w₀
    refine ⟨(Triplet.tensorCongr (T.ofPoint_SpecTensorTo p).symm).hom w,
      (T.SpecTensorTo.residueFieldMap p).hom.injective ?_⟩
    rw [← hw₀]
    exact congr($e w)
  -- Integrality is stable under cobase change, so `κ(y) ⟶ κ(x) ⊗[κ(s)] κ(y)` is integral.
  have : (RingHom.toMorphismProperty RingHom.IsIntegral).IsStableUnderCobaseChange :=
    RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
      RingHom.isIntegral_isStableUnderBaseChange
  have := key (Triplet.ofPoint t) (MorphismProperty.pushout_inr
    (P := RingHom.toMorphismProperty RingHom.IsIntegral) _ _ (RingHom.IsIntegral.trans _ _
      (RingHom.isIntegral_of_surjective _ fun x ↦ ⟨x, rfl⟩) h)) (SpecOfPoint t)
  rwa [SpecTensorTo_SpecOfPoint] at this

/-- If `t` is a point of `X ×_S Y` over `x ∈ X` and `y ∈ Y`, and `κ(x)` is integral over
`κ(f x)`, then the residue field `κ(t)` is generated as a ring by the images of `κ(x)` and
`κ(y)`. -/
theorem closure_range_residueFieldMap_eq_top (t : ↑(pullback f g))
    (h : (f.residueFieldMap (pullback.fst f g t)).hom.IsIntegral) :
    Subring.closure (Set.range ((pullback.fst f g).residueFieldMap t) ∪
      Set.range ((pullback.snd f g).residueFieldMap t)) = ⊤ := by
  -- `κ(x) ⊗[κ(s)] κ(y)` is generated by the images of `κ(x)` and `κ(y)`, and `ofPointTensor t`
  -- is surjective and maps these images to those of the two residue field maps.
  have H : Subring.closure (Set.range (Triplet.ofPoint t).tensorInl.hom ∪
      Set.range (Triplet.ofPoint t).tensorInr.hom) = ⊤ :=
    CommRingCat.closure_range_union_range_eq_top_of_isPushout (.of_hasPushout _ _)
  have h₁ : (Triplet.ofPoint t).tensorInl ≫ ofPointTensor t =
      (pullback.fst f g).residueFieldMap t :=
    pushout.inl_desc _ _ _
  have h₂ : (Triplet.ofPoint t).tensorInr ≫ ofPointTensor t =
      (pullback.snd f g).residueFieldMap t :=
    pushout.inr_desc _ _ _
  rw [← (RingHom.range_eq_top (f := (ofPointTensor t).hom)).mpr (ofPointTensor_surjective t h),
    RingHom.range_eq_map, ← H, RingHom.map_closure, Set.image_union, ← Set.range_comp,
    ← Set.range_comp, ← RingHom.coe_comp, ← RingHom.coe_comp, ← CommRingCat.hom_comp,
    ← CommRingCat.hom_comp, h₁, h₂]
  -- `ConcreteCategory.hom` and `CommRingCat.Hom.hom` agree definitionally.
  rfl

/-- Let `t` be a point of `X ×_S Y` over `x ∈ X`, with `κ(x)` integral over `κ(f x)`, let `K ⟶ K'`
be rings, and let `ψ : κ(x) → κ(t)` be the residue field map of the first projection, as an
algebra map over `K`. If `κ(t)` is a `K'`-algebra, compatibly with `K`, and every element in the
image of the residue field map of the second projection comes from `K'`, then the induced
`K'`-algebra map `K' ⊗[K] κ(x) → κ(t)` is surjective. -/
theorem surjective_liftEquiv_residueFieldMap (t : ↑(pullback f g))
    (h : (f.residueFieldMap (pullback.fst f g t)).hom.IsIntegral) {K K' : Type*} [CommRing K]
    [CommRing K'] [Algebra K K'] [Algebra K ((pullback f g).residueField t)]
    [Algebra K' ((pullback f g).residueField t)]
    [IsScalarTower K K' ((pullback f g).residueField t)]
    [Algebra K (X.residueField (pullback.fst f g t))]
    (ψ : X.residueField (pullback.fst f g t) →ₐ[K] (pullback f g).residueField t)
    (hψ : ∀ l, ψ l = (pullback.fst f g).residueFieldMap t l)
    (hK' : ∀ z ∈ Set.range ((pullback.snd f g).residueFieldMap t),
      z ∈ Set.range (algebraMap K' ((pullback f g).residueField t))) :
    Function.Surjective (AlgHom.liftEquiv K K' _ _ ψ) := by
  set R := (AlgHom.liftEquiv K K' _ _ ψ).range
  have h₁ (l : X.residueField (pullback.fst f g t)) :
      (pullback.fst f g).residueFieldMap t l ∈ R :=
    (AlgHom.mem_range _).mpr ⟨1 ⊗ₜ l, by rw [AlgHom.liftEquiv_tmul, one_smul, hψ]⟩
  have h₂ (z : Y.residueField (pullback.snd f g t)) :
      (pullback.snd f g).residueFieldMap t z ∈ R := by
    obtain ⟨k, hk⟩ := hK' _ ⟨z, rfl⟩
    refine (AlgHom.mem_range _).mpr ⟨k ⊗ₜ 1, ?_⟩
    exact (AlgHom.liftEquiv_tmul _ _ _).trans <| ((congrArg (k • ·) (map_one ψ)).trans
      (Algebra.algebraMap_eq_smul_one k).symm).trans hk
  have hle := (Subring.closure_le (t := R.toSubring)).mpr
    (Set.union_subset (Set.range_subset_iff.mpr h₁) (Set.range_subset_iff.mpr h₂))
  rw [closure_range_residueFieldMap_eq_top t h] at hle
  exact fun z ↦ (AlgHom.mem_range _).mp (hle (Subring.mem_top z))

/-- For two `T`-points `a` and `b` over the same map to `X'`, the pair lies at `t` in the
range of the diagonal of `pullback.snd f g` iff its projection lies in the range of the
diagonal of `f`. -/
theorem mem_range_diagonal_baseChange_iff {Y X X' T : Scheme.{u}} (f : Y ⟶ X) (g : X' ⟶ X)
    {g₀ : T ⟶ X'}
    (a b : T ⟶ pullback f g) (ha : a ≫ pullback.snd f g = g₀) (hb : b ≫ pullback.snd f g = g₀)
    (t : T) :
    pullback.lift a b (by rw [ha, hb]) t ∈ Set.range (pullback.diagonal (pullback.snd f g)) ↔
      pullback.lift (a ≫ pullback.fst f g) (b ≫ pullback.fst f g)
        (by simp only [Category.assoc, pullback.condition]
            rw [← Category.assoc, ← Category.assoc, ha, hb]) t ∈
          Set.range (pullback.diagonal f) := by
  rw [Scheme.Pullback.range_fst_of_isPullback (isPullback_diagonal_baseChange f g),
    Set.mem_preimage, ← Scheme.Hom.comp_apply]
  apply iff_of_eq
  apply congrArg (fun p : T ⟶ pullback f f ↦ p t ∈ Set.range (pullback.diagonal f))
  apply pullback.hom_ext <;> simp

end AlgebraicGeometry.Scheme.Pullback

namespace AlgebraicGeometry.Scheme

universe u

variable {P X Y S : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}

/-- In a pullback square of schemes whose second projection `snd` is injective, the fibre of `fst`
over `x` has the same cardinality as the fibre of `g` over `f x`: `snd` maps the first injectively
onto the second (Mathlib's `Scheme.image_preimage_eq_of_isPullback`). -/
theorem natCard_preimage_fst_singleton_of_isPullback (H : IsPullback fst snd f g)
    (hsnd : Function.Injective snd) (x : X) :
    Nat.card (fst ⁻¹' {x}) = Nat.card (g ⁻¹' {f x}) := by
  rw [← Nat.card_image_of_injective hsnd, Scheme.image_preimage_eq_of_isPullback H,
    Set.image_singleton]

/-- The base change of the basic open `Spec R[1/r] ⟶ Spec R` along `t : T ⟶ Spec R` is empty
exactly when `r` lies in the image under `t` of every point of `T`. Here `R[1/r]` is any
localization `A` of `R` away from `r`. -/
theorem isEmpty_pullback_SpecMap_localizationAway_iff {R : Type u} [CommRing R] (r : R)
    (A : Type u) [CommRing A] [Algebra R A] [IsLocalization.Away r A]
    {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) :
    IsEmpty ↥(pullback t (Spec.map (CommRingCat.ofHom (algebraMap R A)))) ↔
      ∀ x : T, r ∈ (t x).asIdeal := by
  -- On points, `Spec.map` of the localization map is `PrimeSpectrum.comap` (`Spec.map_apply`,
  -- which holds by `rfl`), whose range is the basic open `D(r)`.
  have h : Set.range (Spec.map (CommRingCat.ofHom (algebraMap R A))) =
      (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) :=
    PrimeSpectrum.localization_away_comap_range A r
  rw [← Set.range_eq_empty_iff (f := ⇑(pullback.fst t _)), Pullback.range_fst, h,
    Set.eq_empty_iff_forall_notMem]
  exact forall_congr' fun x => (not_congr (PrimeSpectrum.mem_basicOpen r (t x))).trans not_not

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme.Pullback

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

private theorem isPullback_toLRSHom_of_openCover
    {W X Y Z : Scheme.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (𝒰 : X.OpenCover) (hw : a ≫ f = b ≫ g)
    (hloc : ∀ i, IsPullback (pullback.snd a (𝒰.f i)).toLRSHom
      (pullback.fst a (𝒰.f i) ≫ b).toLRSHom (𝒰.f i ≫ f).toLRSHom g.toLRSHom) :
    IsPullback a.toLRSHom b.toLRSHom f.toLRSHom g.toLRSHom := by
  let U (i : 𝒰.I₀) : TopologicalSpace.Opens (X.toLocallyRingedSpace) := (𝒰.f i).opensRange
  have hU : ⨆ i, U i = ⊤ := 𝒰.iSup_opensRange
  let D (i : 𝒰.I₀) := (𝒰.X i).toLocallyRingedSpace
  let j (i : 𝒰.I₀) := (𝒰.f i).toLRSHom
  have hj (i : 𝒰.I₀) : Set.range (j i).base = (U i : Set (X.toLocallyRingedSpace)) :=
    (Scheme.Hom.coe_opensRange (𝒰.f i)).symm
  let P (i : 𝒰.I₀) := (pullback a (𝒰.f i)).toLocallyRingedSpace
  let k (i : 𝒰.I₀) := (pullback.fst a (𝒰.f i)).toLRSHom
  let c (i : 𝒰.I₀) := (pullback.snd a (𝒰.f i)).toLRSHom
  let d (i : 𝒰.I₀) := (pullback.fst a (𝒰.f i) ≫ b).toLRSHom
  have hc (i : 𝒰.I₀) : IsPullback (k i) (c i) a.toLRSHom (j i) :=
    (IsPullback.of_hasPullback _ _).map Scheme.forgetToLocallyRingedSpace
  have hd (i : 𝒰.I₀) : IsPullback (c i) (d i) (j i ≫ f.toLRSHom) g.toLRSHom := by
    simpa only [c, d, j, ← Scheme.Hom.comp_toLRSHom] using hloc i
  have hk (i : 𝒰.I₀) : k i ≫ b.toLRSHom = d i := (Scheme.Hom.comp_toLRSHom _ _).symm
  have hw' : a.toLRSHom ≫ f.toLRSHom = b.toLRSHom ≫ g.toLRSHom := by
    simpa only [← Scheme.Hom.comp_toLRSHom] using congrArg Scheme.Hom.toLRSHom hw
  exact LocallyRingedSpace.isPullback_of_openCover U hU a.toLRSHom b.toLRSHom f.toLRSHom g.toLRSHom
    D j hj P k c d hc hd hk hw'


open Opposite
private theorem isPullback_toLRSHom_of_isAffine
    {W X Y Z : Scheme.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    [IsAffine X] [IsAffine Y] [IsAffine Z] (h : IsPullback a b f g) :
    IsPullback a.toLRSHom b.toLRSHom f.toLRSHom g.toLRSHom := by
  have : IsAffine W := .of_isPullback h
  have : Spec.toLocallyRingedSpace.IsRightAdjoint :=
    ΓSpec.locallyRingedSpaceAdjunction.isRightAdjoint
  have hp := isPushout_appTop_of_isPullback h
  have hl := Spec.toLocallyRingedSpace.map_isPullback hp.op.flip
  let E := Scheme.forgetToLocallyRingedSpace
  refine hl.of_iso'
    (E.mapIso W.isoSpec) (E.mapIso X.isoSpec) (E.mapIso Y.isoSpec) (E.mapIso Z.isoSpec)
    ?_ ?_ ?_ ?_
  · exact congrArg Scheme.Hom.toLRSHom (Scheme.isoSpec_hom_naturality a)
  · exact congrArg Scheme.Hom.toLRSHom (Scheme.isoSpec_hom_naturality b)
  · exact congrArg Scheme.Hom.toLRSHom (Scheme.isoSpec_hom_naturality f)
  · exact congrArg Scheme.Hom.toLRSHom (Scheme.isoSpec_hom_naturality g)


private theorem isPullback_restrict
    {W X Y Z X' : Scheme.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) (j : X' ⟶ X) :
    IsPullback (pullback.snd a j) (pullback.fst a j ≫ b) (j ≫ f) g :=
  ((IsPullback.of_hasPullback a j).paste_horiz h.flip).flip

private theorem isPullback_toLRSHom_of_affine_left
    {W X Y Z : Scheme.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    [IsAffine X] [IsAffine Z] (h : IsPullback a b f g) :
    IsPullback a.toLRSHom b.toLRSHom f.toLRSHom g.toLRSHom := by
  apply IsPullback.flip
  apply isPullback_toLRSHom_of_openCover Y.affineCover h.flip.w
  intro i
  have : IsAffine (Y.affineCover.X i) := Y.isAffine_affineCover i
  exact isPullback_toLRSHom_of_isAffine (isPullback_restrict h.flip (Y.affineCover.f i))

private theorem isPullback_toLRSHom_of_affine_base
    {W X Y Z : Scheme.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    [IsAffine Z] (h : IsPullback a b f g) :
    IsPullback a.toLRSHom b.toLRSHom f.toLRSHom g.toLRSHom := by
  apply isPullback_toLRSHom_of_openCover X.affineCover h.w
  intro i
  have : IsAffine (X.affineCover.X i) := X.isAffine_affineCover i
  exact isPullback_toLRSHom_of_affine_left (isPullback_restrict h (X.affineCover.f i))



private theorem isPullback_toLRSHom_of_affine_open
    {W X Y Z Z' : Scheme.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) (j : Z' ⟶ Z) [IsOpenImmersion j] [IsAffine Z'] :
    IsPullback (pullback.snd a (pullback.fst f j)).toLRSHom
      (pullback.fst a (pullback.fst f j) ≫ b).toLRSHom
      (pullback.fst f j ≫ f).toLRSHom g.toLRSHom := by
  let x := pullback.fst f j
  let xz := pullback.snd f j
  let c := pullback.snd a x
  let d := pullback.fst a x ≫ b
  have hl : IsPullback c d (x ≫ f) g := isPullback_restrict h x
  have ho : IsPullback d c g (xz ≫ j) := by
    rw [← pullback.condition]
    exact hl.flip
  have hi := ho.of_right' (IsPullback.of_hasPullback g j)
  have ha := isPullback_toLRSHom_of_affine_base hi.flip
  have hb : IsPullback (pullback.fst g j).toLRSHom (pullback.snd g j).toLRSHom
      g.toLRSHom j.toLRSHom :=
    (IsPullback.of_hasPullback g j).map Scheme.forgetToLocallyRingedSpace
  have hp := (ha.flip.paste_horiz hb).flip
  simpa only [← Scheme.Hom.comp_toLRSHom, IsPullback.lift_fst, pullback.condition,
    x, xz, c, d] using hp

/-- The forgetful functor from schemes to locally ringed spaces preserves pullback squares.
The proof follows the affine-cover reduction in Mathlib.AlgebraicGeometry.Pullbacks,
including `Scheme.Pullback.hasPullback_of_cover`. -/
theorem _root_.CategoryTheory.IsPullback.toLRSHom
    {W X Y Z : Scheme.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) :
    IsPullback a.toLRSHom b.toLRSHom f.toLRSHom g.toLRSHom := by
  apply isPullback_toLRSHom_of_openCover (Z.affineCover.pullback₁ f) h.w
  intro i
  have : IsAffine (Z.affineCover.X i) := Z.isAffine_affineCover i
  have : IsOpenImmersion (Z.affineCover.f i) := Z.affineCover.map_prop i
  exact isPullback_toLRSHom_of_affine_open h (Z.affineCover.f i)

end AlgebraicGeometry.Scheme.Pullback
