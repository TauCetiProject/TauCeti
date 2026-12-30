/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Cube.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Cohomology.Pullback.UnionOfSlices
import TauCeti.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.Geometrically.Integral.Over
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.IdealSheaf.Flat
import TauCeti.AlgebraicGeometry.IdealSheaf.MayerVietoris
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.Slices
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.LineBundle.ConnectedBase
import TauCeti.AlgebraicGeometry.LineBundle.Fiber.ClosedSubscheme
import TauCeti.AlgebraicGeometry.LineBundle.FieldExtension
import TauCeti.AlgebraicGeometry.LineBundle.GeometricPushout
import TauCeti.AlgebraicGeometry.LineBundle.Limit.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Proper.Over
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.Basic
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Section
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Slice

/-!
# The theorem of the cube

Let `X` and `Y` be proper, flat and geometrically integral over a locally Noetherian scheme `S`,
with sections `x₀` and `y₀`, and let `T` be any scheme over `S`. A line bundle on `X × Y × T` whose
restrictions to `{x₀} × Y × T`, to `X × {y₀} × T` and, for every connected component of `T`, to the
fibre over one of its points are trivial is trivial
(`TauCeti.AlgebraicGeometry.LineBundleClass.eq_one_of_isPullback_of_slices`, and
`TauCeti.AlgebraicGeometry.LineBundleClass.eq_one_of_pullback_slices_eq_one` for products in
`Over S`).

On a proper, flat and geometrically integral monoid scheme `G` over `S`, for instance on an abelian
scheme, every line bundle therefore has trivial cube class
(`TauCeti.AlgebraicGeometry.LineBundleClass.cubeClass_eq_one`): on each face one of the three
coordinates is the unit, where the pairing is trivial. Since the cube class contains the correcting
term for the restriction of `c` to the unit section, this is the theorem of the cube for all line
bundles, rigidified or not: on `G ×_S G ×_S G`,
`m₁₂₃^*c · m₁^*c · m₂^*c · m₃^*c = m₁₂^*c · m₁₃^*c · m₂₃^*c · (e ∘ π)^*c`
(`TauCeti.AlgebraicGeometry.LineBundleClass.cubeClass_eq`), where `m_I` multiplies the coordinates
indexed by `I` and `e ∘ π` is the constant map through the unit section. The base `S` need not be
reduced.

## Proof

Over a Noetherian affine base the two faces are glued along a copy of the base, over which units
extend, so the bundle is trivial on their union `V(I)`. The ideal `I` is the inverse image of the
ideal of the union of the two slices of `X × Y`. The slices and their intersection, which is a copy
of `S`, are flat over `S`, so the union of the slices is flat over `S` as well, and restricting `I`
to a fibre of `X × Y × T ⟶ T` gives the ideal of the union of the two slices of the fibre. The first
cohomology of that ideal vanishes. The trivialization on `V(I)` therefore lifts to a section over
the whole scheme, which vanishes nowhere on the closed fibres. A local base is reduced to this case
by descending the bundle to a scheme of finite type over a local ring of `S`, and a general base to
its local schemes, because triviality on fibres is then an open and closed condition.

Lifting the trivialization from `V(I)` in one step replaces the usual argument over Artinian bases,
where a trivialization of the closed fibre is extended along successive small thickenings.

## References

* [The Stacks Project, Tag 0BF4](https://stacks.math.columbia.edu/tag/0BF4).
* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Theorem I.1.3 (the theorem of
  the cube over an arbitrary base).
* J. S. Milne, *Abelian Varieties* (2008), I §5, Theorem 5.1 and Corollary 5.2.
* D. Mumford, *Abelian Varieties*, §10.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {S X B P : Scheme.{u}} {pX : P ⟶ X} {π : P ⟶ B} {f : X ⟶ S} {b : B ⟶ S}
  (H : IsPullback pX π f b) {sX : X ⟶ P} (hsX : sX ≫ pX = 𝟙 X) {b₀ : S ⟶ B} (hsXb : sX ≫ π = f ≫ b₀)
  {sB : B ⟶ P} (hsB : sB ≫ π = 𝟙 B) {x₀ : S ⟶ X} (hsBx : sB ≫ pX = b ≫ x₀)
  (hx₀ : x₀ ≫ f = 𝟙 _)

include H hsX hsXb hsB hsBx hx₀ in
/-- A class trivial on both faces of `P ×_S T` is trivial on their union: the two faces are glued
along `T`, over which units extend. -/
private theorem pullback_subschemeι_comap_ker_inf_ker_eq_one [IsClosedImmersion sX]
    [IsClosedImmersion sB] {T Q : Scheme.{u}} {t : T ⟶ S} {q : Q ⟶ P} {r : Q ⟶ T}
    (HQ : IsPullback q r (pX ≫ f) t) (c : LineBundleClass Q)
    (hcX : pullback (Limits.pullback.fst q sX) c = 1)
    (hcB : pullback (Limits.pullback.fst q sB) c = 1) :
    pullback ((sX.ker ⊓ sB.ker).comap q).subschemeι c = 1 := by
  have hface {Y : Scheme.{u}} (s : Y ⟶ P) [IsClosedImmersion s]
      (hs : pullback (Limits.pullback.fst q s) c = 1) :
      pullback (s.ker.comap q).subschemeι c = 1 := by
    refine pullback_eq_one_of_comp_eq hs (x := Scheme.IdealSheafData.subschemeMap _ _ q
      (s.ker.le_map_comap q) ≫ IsClosedImmersion.lift s _ s.ker.ker_subschemeι.ge) ?_
    rw [Category.assoc, IsClosedImmersion.lift_fac]
    exact (s.ker.isPullback_comap_subschemeι q).w
  have := H.isIso_ker_sup_ker_subschemeι_comp hsX hsXb hsB hsBx hx₀
  have hiso : IsIso ((sX.ker.comap q ⊔ sB.ker.comap q).subschemeι ≫ r) := by
    rw [← Scheme.IdealSheafData.comap_sup]
    exact MorphismProperty.of_isPullback (P := .isomorphisms Scheme)
      ((sX.ker ⊔ sB.ker).isPullback_subschemeMap_comap (pX ≫ f) HQ) this
  have : IsIso (Scheme.IdealSheafData.inclusion
      (le_sup_left : sX.ker.comap q ≤ sX.ker.comap q ⊔ sB.ker.comap q) ≫
        (sX.ker.comap q).subschemeι ≫ r) := by
    rwa [Scheme.IdealSheafData.inclusion_subschemeι_assoc]
  rw [Scheme.IdealSheafData.comap_inf_of_isPullback _ _ HQ]
  refine (Scheme.IdealSheafData.commSq_inclusion _ _).lineBundleClass_eq_of_pullback_eq
    (Scheme.IdealSheafData.isPullback_app_inclusion _ _)
    (Scheme.Hom.units_map_appTop_surjective_of_isIso_comp _ ((sX.ker.comap q).subschemeι ≫ r))
    ?_ ?_
  · rw [pullback_comp, Scheme.IdealSheafData.inclusion_subschemeι, hface sX hcX, pullback_one]
  · rw [pullback_comp, Scheme.IdealSheafData.inclusion_subschemeι, hface sB hcB, pullback_one]

include hsX hx₀ in
/-- The section `(x₀, b₀)` gives a point of the union of the two faces on every fibre. -/
private theorem exists_mem_support_comap_ker_inf_ker {L : Type u} [Field L]
    {l : Spec (.of L) ⟶ S} {Q Z : Scheme.{u}} {q : Q ⟶ P} {g : Z ⟶ Q}
    {z : Z ⟶ Spec (.of L)} (HZ : IsPullback (g ≫ q) z (pX ≫ f) l) :
    ∃ y, g y ∈ ((sX.ker ⊓ sB.ker).comap q).support := by
  let e : Spec (.of L) ⟶ Z := HZ.lift (l ≫ x₀ ≫ sX) (𝟙 _)
    (by simp only [Category.assoc, reassoc_of% hsX, hx₀, Category.comp_id, Category.id_comp])
  have he : (e ≫ g) ≫ q = l ≫ x₀ ≫ sX := by
    rw [Category.assoc]
    exact HZ.lift_fst _ _ _
  refine ⟨e (IsLocalRing.closedPoint L), ?_⟩
  have hle : sX.ker ⊓ sB.ker ≤ (l ≫ x₀ ≫ sX).ker := by
    rw [← Category.assoc]
    exact inf_le_left.trans (Scheme.Hom.le_ker_comp _ _)
  rw [← SetLike.mem_coe, Scheme.IdealSheafData.support_comap]
  have := Scheme.IdealSheafData.support_antitone hle (Scheme.Hom.range_subset_ker_support _
    ⟨IsLocalRing.closedPoint L, rfl⟩)
  rwa [← he] at this

include H hsX hsXb hsB hsBx hx₀ in
/-- **The theorem of the cube over a Noetherian affine base.** Here `P = X ×_S B` and
`Q = P ×_S Spec R`. A class on `Q` that is trivial on the faces `X ×_S {b₀} ×_S Spec R` and
`{x₀} ×_S B ×_S Spec R` and on the fibres over the closed points of `Spec R` is trivial. -/
private theorem eq_one_of_slices_of_isNoetherianRing [IsProper f] [Flat f]
    [GeometricallyIntegral f] [IsProper b] [Flat b] [GeometricallyIntegral b]
    {R : CommRingCat.{u}} [IsNoetherianRing R] {t : Spec R ⟶ S} {Q : Scheme.{u}} {q : Q ⟶ P}
    {r : Q ⟶ Spec R} (HQ : IsPullback q r (pX ≫ f) t) (c : LineBundleClass Q)
    (hcX : pullback (Limits.pullback.fst q sX) c = 1)
    (hcB : pullback (Limits.pullback.fst q sB) c = 1)
    (hc : ∀ s : Spec R, IsClosed {s} → pullback (r.fiberι s) c = 1) : c = 1 := by
  have : IsProper pX := MorphismProperty.of_isPullback H.flip inferInstance
  have : IsProper π := MorphismProperty.of_isPullback H inferInstance
  have : IsClosedImmersion sX := sX.isClosedImmersion_of_comp_eq_id hsX
  have : IsClosedImmersion sB := sB.isClosedImmersion_of_comp_eq_id hsB
  have := GeometricallyIntegral.comp_of_isPullback H
  have : IsProper r := MorphismProperty.of_isPullback HQ inferInstance
  have : GeometricallyIntegral r := MorphismProperty.of_isPullback HQ inferInstance
  have : Flat pX := MorphismProperty.of_isPullback H.flip inferInstance
  have : Flat r := MorphismProperty.of_isPullback HQ inferInstance
  let : Q.Over (Spec (.of R)) := ⟨r⟩
  have : IsProper (Q ↘ Spec (.of R)) := ‹IsProper r›
  have : Flat (Q ↘ Spec (.of R)) := ‹Flat r›
  have : Flat ((sX.ker ⊓ sB.ker).subschemeι ≫ pX ≫ f) :=
    H.flat_ker_inf_ker_subschemeι_comp hsX hsXb hsB hsBx hx₀
  have : Flat (((sX.ker ⊓ sB.ker).comap q).subschemeι ≫ r) :=
    (sX.ker ⊓ sB.ker).flat_comap_subschemeι_comp_of_isPullback HQ
  have : Flat (((sX.ker ⊓ sB.ker).comap q).subschemeι ≫ Q ↘ Spec (.of R)) := this
  obtain ⟨L, rfl⟩ := mk_surjective c
  let φ (m : Ideal R) [m.IsPrime] : Spec (.of m.ResidueField) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R m.ResidueField))
  have Hm (m : Ideal R) [m.IsPrime] :=
    (IsPullback.of_hasPullback r (φ m)).paste_horiz HQ
  refine L.mk_eq_one_of_forall_fiber (R := R) ((sX.ker ⊓ sB.ker).comap q)
    (pullback_subschemeι_comap_ker_inf_ker_eq_one H hsX hsXb hsB hsBx hx₀ HQ _ hcX hcB)
    (fun m _ ↦ ?_) (fun m _ ↦ ?_) (fun m _ ↦ ?_)
    (fun m _ ↦ exists_mem_support_comap_ker_inf_ker hsX hx₀ (Hm m))
  · refine ((mk L).pullback_eq_one_iff_pullback_fiberι_eq_one r
      (IsPullback.of_hasPullback r (φ m))).2 (hc _ ?_)
    have : φ m (IsLocalRing.closedPoint m.ResidueField) = (⟨m, inferInstance⟩ : PrimeSpectrum R) :=
      Spec.map_algebraMap_residueField_closedPoint ⟨m, inferInstance⟩
    rw [this]
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 ‹_›
  · -- Since `V(I)` is flat over `Spec R`, the pullback of `I` to the fibre is an ideal sheaf.
    have := ((sX.ker ⊓ sB.ker).comap q).isIso_pullbackSheafHom_of_isPullback
      (IsPullback.of_hasPullback r (φ m))
    refine (Scheme.Modules.subsingleton_cohomology_congr
      (asIso (((sX.ker ⊓ sB.ker).comap q).pullbackSheafHom (Limits.pullback.fst r (φ m)))) 1).2 ?_
    rw [← Scheme.IdealSheafData.comap_comp]
    exact H.subsingleton_cohomology_one_comap_ker_inf_ker hsX hsXb hsB hsBx hx₀ (Hm m)
  · have : IsIntegral (Limits.pullback r (φ m)) :=
      GeometricallyIntegral.isIntegral_of_subsingleton (Limits.pullback.snd r (φ m))
    -- `Q ↘ Spec R` is `r` by the local `Over` instance above.
    change IsField Γ(Limits.pullback r (φ m), ⊤)
    exact isField_of_universallyClosed m.ResidueField (Limits.pullback.snd r (φ m))

/-! ### Correcting a class along the faces -/

section Correction

variable {T Q : Scheme.{u}} {p : P ⟶ S} {q : Q ⟶ P} {r : Q ⟶ T} {t : T ⟶ S} {e : P ⟶ P}

/-- The endomorphism of `Q = P ×_S T` given by an endomorphism `e` of `P` over `S`. -/
private noncomputable def slide (HQ : IsPullback q r p t) (he : e ≫ p = p) : Q ⟶ Q :=
  HQ.lift (q ≫ e) r (by rw [Category.assoc, he, HQ.w])

private theorem comp_slide (HQ : IsPullback q r p t) (he : e ≫ p = p) {Z : Scheme.{u}}
    {z z' : Z ⟶ Q} (h₁ : z ≫ q ≫ e = z' ≫ q) (h₂ : z ≫ r = z' ≫ r) :
    z ≫ slide HQ he = z' := by
  refine HQ.hom_ext ?_ ?_
  · rw [Category.assoc, slide, HQ.lift_fst, h₁]
  · rw [Category.assoc, slide, HQ.lift_snd, h₂]

include H hsX hsXb hsB hsBx hx₀ in
/-- If the pullback of a class `a` along `P ×_S T ⟶ P ×_S T'` is trivial on both faces, then it is
also the pullback of a class trivial on both faces: with `p₁(x, b) = (x, b₀)`,
`p₂(x, b) = (x₀, b)` and `p₀(x, b) = (x₀, b₀)`, replace `a` by `a / (p₁^* a · p₂^* a) · p₀^* a`. -/
private theorem exists_pullback_eq_and_slices {T' Q' : Scheme.{u}} {q : Q ⟶ P} {q' : Q' ⟶ P}
    {r' : Q' ⟶ T'} {t' : T' ⟶ S} (HQ : IsPullback q r (pX ≫ f) t)
    (HQ' : IsPullback q' r' (pX ≫ f) t') {g : Q ⟶ Q'} {ι : T ⟶ T'} (hι : g ≫ r' = r ≫ ι)
    (hg : g ≫ q' = q) (a : LineBundleClass Q')
    (haX : pullback (Limits.pullback.fst q sX) (pullback g a) = 1)
    (haB : pullback (Limits.pullback.fst q sB) (pullback g a) = 1) :
    ∃ a', pullback g a' = pullback g a ∧ pullback (Limits.pullback.fst q' sX) a' = 1 ∧
      pullback (Limits.pullback.fst q' sB) a' = 1 := by
  have hc := H.comp_slice_eq_comp_slice hsX hsXb hsB hsBx hx₀
  have e₁ : (pX ≫ sX) ≫ pX ≫ f = pX ≫ f := by simp only [Category.assoc, reassoc_of% hsX]
  have e₂ : (π ≫ sB) ≫ pX ≫ f = pX ≫ f := by simp only [Category.assoc, H.w, reassoc_of% hsB]
  have e₀ : (pX ≫ f ≫ x₀ ≫ sX) ≫ pX ≫ f = pX ≫ f := by
    simp only [Category.assoc, reassoc_of% hsX, hx₀, Category.comp_id]
  refine ⟨a / (pullback (slide HQ' e₁) a * pullback (slide HQ' e₂) a) * pullback (slide HQ' e₀) a,
    ?_, ?_, ?_⟩
  · -- Upstairs, each of the three correction terms factors through a face.
    have key {Y : Scheme.{u}} {s : Y ⟶ P} {v : P ⟶ Y} {e : P ⟶ P} (he : e ≫ pX ≫ f = pX ≫ f)
        (hev : v ≫ s = e) (h : pullback (Limits.pullback.fst q s) (pullback g a) = 1) :
        pullback g (pullback (slide HQ' he) a) = 1 := by
      have : g ≫ slide HQ' he = slide HQ he ≫ g := comp_slide HQ' he
        (by rw [reassoc_of% hg, Category.assoc, hg, slide, HQ.lift_fst])
        (by rw [Category.assoc, hι, slide, HQ.lift_snd_assoc])
      rw [pullback_comp, this, ← pullback_comp]
      refine pullback_eq_one_of_comp_eq h (x := q ≫ v) ?_
      rw [slide, HQ.lift_fst, Category.assoc, hev]
    rw [pullback_mul, pullback_div, pullback_mul, key e₁ rfl haX, key e₂ rfl haB,
      key e₀ (v := pX ≫ f ≫ x₀) (by simp only [Category.assoc]) haX, mul_one, mul_one, div_one]
  · have w := Limits.pullback.condition (f := q') (g := sX)
    have h₁ := comp_slide HQ' e₁ (z := Limits.pullback.fst _ sX)
      (z' := Limits.pullback.fst _ sX) (by rw [reassoc_of% w, reassoc_of% hsX, w]) rfl
    have h₂ := comp_slide HQ' e₂ (z := Limits.pullback.fst _ sX)
      (z' := Limits.pullback.fst _ sX ≫ slide HQ' e₀)
      (by rw [Category.assoc, slide, HQ'.lift_fst, reassoc_of% w, reassoc_of% w,
        reassoc_of% hsX, reassoc_of% hsXb, hc])
      (by rw [Category.assoc, slide, HQ'.lift_snd])
    rw [pullback_mul, pullback_div, pullback_mul, pullback_comp, pullback_comp, pullback_comp, h₁,
      h₂, div_mul_eq_mul_div, div_self']
  · have w := Limits.pullback.condition (f := q') (g := sB)
    have h₂ := comp_slide HQ' e₂ (z := Limits.pullback.fst _ sB)
      (z' := Limits.pullback.fst _ sB) (by rw [reassoc_of% w, reassoc_of% hsB, w]) rfl
    have h₁ := comp_slide HQ' e₁ (z := Limits.pullback.fst _ sB)
      (z' := Limits.pullback.fst _ sB ≫ slide HQ' e₀)
      (by rw [Category.assoc, slide, HQ'.lift_fst, reassoc_of% w, reassoc_of% w,
        reassoc_of% hsBx, reassoc_of% hsBx, reassoc_of% hx₀])
      (by rw [Category.assoc, slide, HQ'.lift_snd])
    rw [pullback_mul, pullback_div, pullback_mul, pullback_comp, pullback_comp, pullback_comp, h₁,
      h₂, div_mul_eq_mul_div, div_eq_one]
    exact mul_comm _ _

end Correction

/-! ### Local and connected bases -/

variable [IsProper f] [Flat f] [GeometricallyIntegral f] [IsProper b] [Flat b]
  [GeometricallyIntegral b] {Q : Scheme.{u}} {q : Q ⟶ P}

omit [Flat f] [Flat b] in
include H in
/-- To pass from both faces and the fibre over a point `s` to the local scheme of `T` at `s`, it is
enough to treat that local scheme and the fibre over its closed point. -/
private theorem pullback_fromSpecStalk_eq_one_of_forall {T : Scheme.{u}} {t : T ⟶ S} {r : Q ⟶ T}
    (HQ : IsPullback q r (pX ≫ f) t) (c : LineBundleClass Q)
    (hcX : pullback (Limits.pullback.fst q sX) c = 1)
    (hcB : pullback (Limits.pullback.fst q sB) c = 1) (s : T)
    (hc : pullback (r.fiberι s) c = 1)
    (hloc : ∀ c' : LineBundleClass (Limits.pullback r (T.fromSpecStalk s)),
      pullback (Limits.pullback.fst (Limits.pullback.fst r (T.fromSpecStalk s) ≫ q) sX) c' = 1 →
      pullback (Limits.pullback.fst (Limits.pullback.fst r (T.fromSpecStalk s) ≫ q) sB) c' = 1 →
      pullback ((Limits.pullback.snd r (T.fromSpecStalk s)).fiberι
        (IsLocalRing.closedPoint (T.presheaf.stalk s))) c' = 1 → c' = 1) :
    pullback (Limits.pullback.fst r (T.fromSpecStalk s)) c = 1 := by
  have : IsProper pX := MorphismProperty.of_isPullback H.flip inferInstance
  have := GeometricallyIntegral.comp_of_isPullback H
  have : IsProper r := MorphismProperty.of_isPullback HQ inferInstance
  have : GeometricallyIntegral r := MorphismProperty.of_isPullback HQ inferInstance
  refine hloc _ (pullback_fst_comp_pullback_eq_one hcX _) (pullback_fst_comp_pullback_eq_one hcB _)
    ((pullback_fiberι_pullback_eq_one_iff c r (IsPullback.of_hasPullback _ _) _).2 ?_)
  have : T.fromSpecStalk s (IsLocalRing.closedPoint (T.presheaf.stalk s)) = s :=
    Scheme.fromSpecStalk_closedPoint
  rwa [this]

include H hsX hsXb hsB hsBx hx₀ in
/-- Over a locally Noetherian scheme `T`, triviality on both faces and on the fibre over a point `s`
propagates to the local scheme of `T` at `s`. -/
private theorem pullback_fromSpecStalk_eq_one_of_isLocallyNoetherian {T : Scheme.{u}}
    [IsLocallyNoetherian T] {t : T ⟶ S} {r : Q ⟶ T} (HQ : IsPullback q r (pX ≫ f) t)
    (c : LineBundleClass Q) (hcX : pullback (Limits.pullback.fst q sX) c = 1)
    (hcB : pullback (Limits.pullback.fst q sB) c = 1) (s : T)
    (hc : pullback (r.fiberι s) c = 1) :
    pullback (Limits.pullback.fst r (T.fromSpecStalk s)) c = 1 := by
  refine pullback_fromSpecStalk_eq_one_of_forall H HQ c hcX hcB s hc fun c' h₁ h₂ h₃ ↦
    eq_one_of_slices_of_isNoetherianRing H hsX hsXb hsB hsBx hx₀ (R := T.presheaf.stalk s)
      ((IsPullback.of_hasPullback r (T.fromSpecStalk s)).paste_horiz HQ) c' h₁ h₂ fun s' hs' ↦ ?_
  obtain rfl : s' = IsLocalRing.closedPoint (T.presheaf.stalk s) :=
    ((IsLocalRing.specializes_closedPoint s').mem_closed hs' rfl).symm
  exact h₃

variable [IsLocallyNoetherian S]

include H hsX hsXb hsB hsBx hx₀ in
/-- **The theorem of the cube over a local base**, not assumed Noetherian: the class descends to a
scheme of finite type over a local ring of `S`, where it is corrected to be trivial on both
faces. -/
private theorem eq_one_of_slices_of_isLocalRing {R : CommRingCat.{u}} [IsLocalRing R]
    {t : Spec R ⟶ S} {r : Q ⟶ Spec R}
    (HQ : IsPullback q r (pX ≫ f) t) (c : LineBundleClass Q)
    (hcX : pullback (Limits.pullback.fst q sX) c = 1)
    (hcB : pullback (Limits.pullback.fst q sB) c = 1)
    (hc : pullback (r.fiberι (IsLocalRing.closedPoint R)) c = 1) : c = 1 := by
  have : IsProper pX := MorphismProperty.of_isPullback H.flip inferInstance
  have := GeometricallyIntegral.comp_of_isPullback H
  -- `t` factors through the local scheme of `S` at the image of the closed point.
  let τ := S.fromSpecStalk (t (IsLocalRing.closedPoint R))
  let P' := Limits.pullback (pX ≫ f) τ
  have ht : Spec.map (Scheme.stalkClosedPointTo t) ≫ τ = t :=
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk t
  let q' : Q ⟶ P' := Limits.pullback.lift q (r ≫ Spec.map (Scheme.stalkClosedPointTo t))
    (by rw [Category.assoc, ht, HQ.w])
  have hq' : q' ≫ Limits.pullback.fst _ _ = q := Limits.pullback.lift_fst _ _ _
  have HQ' : IsPullback q' r (Limits.pullback.snd (pX ≫ f) τ)
      (Spec.map (Scheme.stalkClosedPointTo t)) :=
    .of_right (by rwa [hq', ht]) (Limits.pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback (pX ≫ f) τ)
  -- The class comes from a class `a` over an affine scheme `U` of finite type over that local
  -- scheme, which can be corrected to be trivial on both faces.
  obtain ⟨U, _, _, ι, g, a, hcart, hg, -, rfl⟩ :=
    exists_isPullback_lineBundleClass_pullback_finiteType HQ' c
  let r' := Limits.pullback.fst U.hom (Limits.pullback.snd (pX ≫ f) τ)
  have HU : IsPullback (Limits.pullback.snd U.hom (Limits.pullback.snd (pX ≫ f) τ) ≫
      Limits.pullback.fst (pX ≫ f) τ) r' (pX ≫ f) (U.hom ≫ τ) :=
    (IsPullback.of_hasPullback U.hom _).flip.paste_horiz (IsPullback.of_hasPullback (pX ≫ f) τ)
  obtain ⟨a', ha', haX, haB⟩ := exists_pullback_eq_and_slices H hsX hsXb hsB hsBx hx₀ HQ
    HU hcart.w (by rw [reassoc_of% hg, hq']) a hcX hcB
  rw [← ha'] at hc ⊢
  let u : U.left := ι (IsLocalRing.closedPoint R)
  have hu : pullback (r'.fiberι u) a' = 1 :=
    (pullback_fiberι_pullback_eq_one_iff a' r' hcart (IsLocalRing.closedPoint R)).1 hc
  -- By the Noetherian case, `a'` is trivial over the local scheme of `U` at the image `u` of the
  -- closed point, and `Spec R ⟶ U` factors through that local scheme.
  have : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian U.hom
  have hσ := pullback_fromSpecStalk_eq_one_of_isLocallyNoetherian H hsX hsXb hsB hsBx hx₀ HU a'
    haX haB u hu
  have hι : r ≫ ι = (r ≫ Spec.map (Scheme.stalkClosedPointTo ι)) ≫ U.left.fromSpecStalk u := by
    rw [Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  exact pullback_eq_one_of_comp_eq hσ (x := r ≫ Spec.map (Scheme.stalkClosedPointTo ι))
    (hcart.w.trans hι)

include H hsX hsXb hsB hsBx hx₀ in
/-- Over any scheme `T`, triviality on both faces and on the fibre over a point `s` propagates to
the local scheme of `T` at `s`. -/
private theorem pullback_fromSpecStalk_eq_one_of_slices {T : Scheme.{u}} {t : T ⟶ S}
    {r : Q ⟶ T} (HQ : IsPullback q r (pX ≫ f) t) (c : LineBundleClass Q)
    (hcX : pullback (Limits.pullback.fst q sX) c = 1)
    (hcB : pullback (Limits.pullback.fst q sB) c = 1) (s : T)
    (hc : pullback (r.fiberι s) c = 1) :
    pullback (Limits.pullback.fst r (T.fromSpecStalk s)) c = 1 :=
  pullback_fromSpecStalk_eq_one_of_forall H HQ c hcX hcB s hc fun c' h₁ h₂ h₃ ↦
    eq_one_of_slices_of_isLocalRing H hsX hsXb hsB hsBx hx₀ (R := T.presheaf.stalk s)
      ((IsPullback.of_hasPullback r (T.fromSpecStalk s)).paste_horiz HQ) c' h₁ h₂ h₃

include H hsX hsXb hsB hsBx in
/-- **The theorem of the cube** (relative form, over cartesian squares). Let `X` and `B` be proper,
flat and geometrically integral over a locally Noetherian scheme `S`, let `P = X ×_S B`, and let
`sX : x ↦ (x, b₀)` and `sB : b ↦ (x₀, b)` be slices of `P` which are sections of the projections, so
that `x₀` and `b₀` are sections of `X` and `B`. Let `Q` be the base change of `P` along any
`T ⟶ S`. A line-bundle class on `Q` that is trivial on the inverse images of the two slices and,
for every connected component of `T`, on the fibre over one of its points, is trivial. -/
theorem eq_one_of_isPullback_of_slices {T : Scheme.{u}} {t : T ⟶ S} {r : Q ⟶ T}
    (HQ : IsPullback q r (pX ≫ f) t) (c : LineBundleClass Q)
    (hcX : pullback (Limits.pullback.fst q sX) c = 1)
    (hcB : pullback (Limits.pullback.fst q sB) c = 1)
    (hc : ∀ s, ∃ t₀ ∈ connectedComponent s, pullback (r.fiberι t₀) c = 1) : c = 1 := by
  have : IsProper pX := MorphismProperty.of_isPullback H.flip inferInstance
  have : Flat pX := MorphismProperty.of_isPullback H.flip inferInstance
  have := GeometricallyIntegral.comp_of_isPullback H
  -- `b` is flat and surjective, hence an epimorphism, so `x₀` is a section of `f`.
  have : Epi b := Flat.epi_of_flat_of_surjective b
  have hx₀ : x₀ ≫ f = 𝟙 _ := H.flip.section_comp_eq_id_of_slice hsB hsBx
  let e := HQ.lift (t ≫ x₀ ≫ sX) (𝟙 T)
    (by simp only [Category.assoc, reassoc_of% hsX, hx₀, Category.comp_id, Category.id_comp])
  refine eq_one_of_pullback_fiberι_eq_one HQ (e := e) (HQ.lift_snd _ _ _) c
    (pullback_fromSpecStalk_eq_one_of_slices H hsX hsXb hsB hsBx hx₀ HQ c hcX hcB) hc ?_
  apply pullback_eq_one_of_comp_eq hcX (x := t ≫ x₀)
  dsimp only [e]
  rw [HQ.lift_fst, Category.assoc]

/-! ### Products in the category of schemes over `S` -/

section Over

open MonoidalCategory CartesianMonoidalCategory

/-- **The theorem of the cube** for schemes over a locally Noetherian scheme `S`. Let `U` and `V` be
proper, flat and geometrically integral over `S` with sections `u₀` and `v₀`, and let `W` be a
scheme over `S` with a section `w₀` that meets every connected component of `W`, for instance a
connected scheme, or one with connected fibres over `S`. A line-bundle class on `U × V × W` whose
restrictions to `{u₀} × V × W`, `U × {v₀} × W` and `U × V × {w₀}` are trivial is trivial. -/
theorem eq_one_of_pullback_slices_eq_one {U V W : Over S} [IsProper U.hom] [Flat U.hom]
    [GeometricallyIntegral U.hom] [IsProper V.hom] [Flat V.hom] [GeometricallyIntegral V.hom]
    (u₀ : 𝟙_ (Over S) ⟶ U) (v₀ : 𝟙_ (Over S) ⟶ V) (w₀ : 𝟙_ (Over S) ⟶ W)
    (hW : ∀ w, ∃ s, w₀.left s ∈ connectedComponent w)
    (c : LineBundleClass ((U ⊗ V) ⊗ W).left)
    (hu : pullback (CartesianMonoidalCategory.lift (toUnit V ≫ u₀) (𝟙 V) ▷ W).left c = 1)
    (hv : pullback (CartesianMonoidalCategory.lift (𝟙 U) (toUnit U ≫ v₀) ▷ W).left c = 1)
    (hw : pullback (CartesianMonoidalCategory.lift (𝟙 (U ⊗ V)) (toUnit (U ⊗ V) ≫ w₀)).left c = 1) :
    c = 1 := by
  have hface {Y : Over S} (s : Y ⟶ U ⊗ V) (h : pullback (s ▷ W).left c = 1) :
      pullback (Limits.pullback.fst (fst (U ⊗ V) W).left s.left) c = 1 := by
    have Hs : IsPullback (s ▷ W).left (fst Y W).left (fst (U ⊗ V) W).left s.left :=
      (Over.isPullback_whiskerRight s W).flip
    rw [← Hs.isoPullback_inv_fst, ← pullback_comp, h, pullback_one]
  have HQ : IsPullback (fst (U ⊗ V) W).left (snd (U ⊗ V) W).left (U ⊗ V).hom W.hom :=
    .of_hasPullback _ _
  have H : IsPullback (fst U V).left (snd U V).left U.hom V.hom := .of_hasPullback _ _
  -- The slice over `w₀` is the base change of the projection to `W` along `w₀`.
  have Hw : IsPullback
      (CartesianMonoidalCategory.lift (𝟙 (U ⊗ V)) (toUnit (U ⊗ V) ≫ w₀)).left (U ⊗ V).hom
      (snd (U ⊗ V) W).left w₀.left :=
    Over.isPullback_lift_id_toUnit_comp w₀
  -- `pullback_fiberι_pullback_eq_one_iff` below needs `(U ⊗ V) ⊗ W ⟶ W` to be proper and
  -- geometrically integral, which it is as a base change of `U ⊗ V ⟶ S`.
  have : IsProper (snd (U ⊗ V) W).left := MorphismProperty.of_isPullback HQ inferInstance
  have : GeometricallyIntegral (snd (U ⊗ V) W).left :=
    MorphismProperty.of_isPullback HQ inferInstance
  refine eq_one_of_isPullback_of_slices H
    (sX := (CartesianMonoidalCategory.lift (𝟙 U) (toUnit U ≫ v₀)).left)
    (b₀ := v₀.left) (sB := (CartesianMonoidalCategory.lift (toUnit V ≫ u₀) (𝟙 V)).left)
    (x₀ := u₀.left) ?_ ?_ ?_ ?_ (r := (snd (U ⊗ V) W).left)
    (t := W.hom) ?_ c (hface _ hv) (hface _ hu) fun w ↦ (hW w).imp' w₀.left fun s hs ↦ ⟨hs,
      (pullback_fiberι_pullback_eq_one_iff c _ Hw s).1 (by rw [hw, pullback_one])⟩
  · rw [← Over.comp_left, lift_fst, Over.id_left]
  · rw [← Over.comp_left, lift_snd, Over.comp_left, Over.toUnit_left]
  · rw [← Over.comp_left, lift_snd, Over.id_left]
  · rw [← Over.comp_left, lift_fst, Over.comp_left, Over.toUnit_left]
  · rwa [Over.w]

open scoped CategoryTheory.MonObj in
-- Rewrite before `Over.tensorObj_left` unfolds the triple product in the type of `cubeClass`.
/-- **The theorem of the cube.** Let `S` be a locally Noetherian scheme and `G` a monoid object of
`Over S` whose structure morphism is proper, flat and geometrically integral, for instance an
abelian scheme over `S`. The cube class of every line-bundle class on `G` is trivial. -/
@[simp↓]
theorem cubeClass_eq_one {G : Over S} [MonObj G] [IsProper G.hom] [Flat G.hom]
    [GeometricallyIntegral G.hom] (c : LineBundleClass G.left) : cubeClass c = 1 := by
  have hone {T : Over S} : toUnit T ≫ η[G] = 1 := Hom.one_def.symm
  refine eq_one_of_pullback_slices_eq_one η[G] η[G] η[G] (fun g ↦ ⟨G.hom g, ?_⟩) _ ?_ ?_ ?_
  · -- `g` and the unit section over the image of `g` lie in the same fibre, which is connected.
    exact (G.hom.isConnected_preimage_singleton (G.hom g)).isPreconnected.subset_connectedComponent
      rfl congr($(Over.w η[G]) (G.hom g))
  · have : CartesianMonoidalCategory.lift (toUnit G ≫ η[G]) (𝟙 G) ▷ G =
        CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift 1 (fst G G)) (snd G G) := by
      refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
        <;> simp [← hone]
    rw [this, pullback_cubeClass, _root_.one_mul, pairing_one_left, _root_.one_mul, div_self']
  · have : CartesianMonoidalCategory.lift (𝟙 G) (toUnit G ≫ η[G]) ▷ G =
        CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (fst G G) 1) (snd G G) := by
      refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
        <;> simp [← hone]
    rw [this, pullback_cubeClass, _root_.mul_one, pairing_one_left, _root_.mul_one, div_self']
  · have : CartesianMonoidalCategory.lift (𝟙 (G ⊗ G)) (toUnit (G ⊗ G) ≫ η[G]) =
        CartesianMonoidalCategory.lift
          (CartesianMonoidalCategory.lift (fst G G) (snd G G)) 1 := by
      refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
        <;> simp [← hone]
    rw [this, pullback_cubeClass, pairing_one_right, pairing_one_right, pairing_one_right,
      _root_.mul_one, div_self']

end Over

end TauCeti.AlgebraicGeometry.LineBundleClass
