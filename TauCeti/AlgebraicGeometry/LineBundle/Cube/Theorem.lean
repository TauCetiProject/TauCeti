/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Cube.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.Pullback.UnionOfSlices
import TauCeti.AlgebraicGeometry.Geometrically.Integral
import TauCeti.AlgebraicGeometry.IdealSheaf.Flat
import TauCeti.AlgebraicGeometry.IdealSheaf.MayerVietoris
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.LineBundle.ConnectedBase
import TauCeti.AlgebraicGeometry.LineBundle.FieldExtension
import TauCeti.AlgebraicGeometry.LineBundle.Fiber.ClosedSubscheme
import TauCeti.AlgebraicGeometry.LineBundle.GeometricPushout
import TauCeti.AlgebraicGeometry.LineBundle.Limit.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# The theorem of the cube over a field

Let `X` and `Y` be proper and geometrically integral over a field `K`, with rational points `x₀` and
`y₀`, and let `T` be a connected `K`-scheme. A line bundle on `X × Y × T` whose restrictions to
`{x₀} × Y × T`, to `X × {y₀} × T` and to the fibre over one point of `T` are trivial is trivial
(`TauCeti.AlgebraicGeometry.LineBundleClass.eq_one_of_isPullback_of_slices`, and
`TauCeti.AlgebraicGeometry.LineBundleClass.eq_one_of_pullback_slices_eq_one` for products in
`Over (Spec K)`). On a proper geometrically integral monoid scheme `G` over `K` every line bundle
therefore has trivial cube class
(`TauCeti.AlgebraicGeometry.LineBundleClass.cubeClass_eq_one`): on each face one of the three
coordinates is the unit, where the pairing is trivial.

## Proof

Over a Noetherian affine base the two faces are glued along a copy of the base, over which units
extend, so the bundle is trivial on their union `V(I)`. The ideal `I` is the pullback of the ideal
of the union of the two slices of `X × Y`, whose first cohomology vanishes. The trivialization on
`V(I)` therefore lifts to a section over the whole scheme, which vanishes nowhere on the closed
fibres. A local base is reduced to this case by descending the bundle to a scheme of finite type
over `K`, and a connected base to its local schemes, because triviality on fibres is then an open
and closed condition.

## References

* [The Stacks Project, Tag 0BF4](https://stacks.math.columbia.edu/tag/0BF4).
* J. S. Milne, *Abelian Varieties* (2008), I §5, Theorem 5.1 and Corollary 5.2.
* D. Mumford, *Abelian Varieties*, §10.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

/-- A class trivial on the inverse image of `s` is trivial along every morphism lying over `s`. -/
private theorem pullback_eq_one_of_comp_eq {Q P X Z : Scheme.{u}} {q : Q ⟶ P} {s : X ⟶ P}
    {c : LineBundleClass Q} (h : pullback (Limits.pullback.fst q s) c = 1) {z : Z ⟶ Q} {x : Z ⟶ X}
    (w : z ≫ q = x ≫ s) : pullback z c = 1 := by
  rw [← Limits.pullback.lift_fst z x w, ← pullback_comp, h, pullback_one]

/-- Triviality of a class on the inverse image of `s` is preserved by pullback. -/
private theorem pullback_fst_pullback_eq_one {Q Q' P X : Scheme.{u}} {q : Q ⟶ P} {s : X ⟶ P}
    {c : LineBundleClass Q} (h : pullback (Limits.pullback.fst q s) c = 1) (g : Q' ⟶ Q) :
    pullback (Limits.pullback.fst (g ≫ q) s) (pullback g c) = 1 := by
  rw [pullback_comp]
  exact pullback_eq_one_of_comp_eq h (x := Limits.pullback.snd _ s)
    (by rw [Category.assoc, Limits.pullback.condition])

/-- A closed subscheme contained in the image of a closed immersion `s` factors through `s`. -/
private theorem exists_subschemeι_eq_comp {X P : Scheme.{u}} (s : X ⟶ P) [IsClosedImmersion s]
    {I : P.IdealSheafData} (h : s.ker ≤ I) : ∃ u : I.subscheme ⟶ X, I.subschemeι = u ≫ s := by
  refine ⟨Scheme.IdealSheafData.inclusion h ≫ inv s.toImage, ?_⟩
  have hs : s.ker.subschemeι = inv s.toImage ≫ s := (IsIso.eq_inv_comp _).2 s.toImage_imageι
  rw [Category.assoc, ← hs, Scheme.IdealSheafData.inclusion_subschemeι]

/-- If `W ⟶ X` admits a retraction, then every unit on `W` extends to `X`. -/
private theorem surjective_units_map_appTop_of_isIso_comp {W X T : Scheme.{u}} (i : W ⟶ X)
    (r : X ⟶ T) [IsIso (i ≫ r)] :
    Function.Surjective (Units.map i.appTop.hom.toMonoidHom) := fun v ↦ by
  refine ⟨Units.map (r ≫ inv (i ≫ r)).appTop.hom.toMonoidHom v, Units.ext ?_⟩
  have h : i ≫ r ≫ inv (i ≫ r) = 𝟙 W := by rw [← Category.assoc, IsIso.hom_inv_id]
  have := congr((Scheme.Hom.appTop $h).hom v.val)
  rwa [Scheme.Hom.comp_appTop] at this

variable {K : Type u} [Field K] {X B P : Scheme.{u}} {pX : P ⟶ X} {π : P ⟶ B}
  {f : X ⟶ Spec (.of K)} {b : B ⟶ Spec (.of K)} (H : IsPullback pX π f b)
  {sX : X ⟶ P} (hsX : sX ≫ pX = 𝟙 X) {b₀ : Spec (.of K) ⟶ B} (hsXb : sX ≫ π = f ≫ b₀)
  {sB : B ⟶ P} (hsB : sB ≫ π = 𝟙 B) {x₀ : Spec (.of K) ⟶ X} (hsBx : sB ≫ pX = b ≫ x₀)
  (hx₀ : x₀ ≫ f = 𝟙 _) (hb₀ : b₀ ≫ b = 𝟙 _)

include H hsX hsXb hsB hsBx hx₀ hb₀ in
/-- The base point of the product, read on either slice. -/
private theorem comp_eq_comp : x₀ ≫ sX = b₀ ≫ sB := H.hom_ext
  (by rw [Category.assoc, Category.assoc, hsX, hsBx, reassoc_of% hb₀, Category.comp_id])
  (by rw [Category.assoc, Category.assoc, hsXb, hsB, reassoc_of% hx₀, Category.comp_id])

include H hsX hsXb hsB hsBx hx₀ hb₀ in
/-- The two slices through the base points of a product over `K` meet in one rational point. -/
private theorem isIso_ker_sup_ker_subschemeι_comp [IsClosedImmersion sX] [IsClosedImmersion sB] :
    IsIso ((sX.ker ⊔ sB.ker).subschemeι ≫ pX ≫ f) := by
  have hc : x₀ ≫ sX = b₀ ≫ sB := comp_eq_comp H hsX hsXb hsB hsBx hx₀ hb₀
  have hle : sX.ker ⊔ sB.ker ≤ (x₀ ≫ sX).ker :=
    sup_le (Scheme.Hom.le_ker_comp _ _) (hc ▸ Scheme.Hom.le_ker_comp _ _)
  -- The intersection is contained in each of the slices.
  obtain ⟨uX, huX⟩ := exists_subschemeι_eq_comp sX (le_sup_left : sX.ker ≤ sX.ker ⊔ sB.ker)
  obtain ⟨uB, huB⟩ := exists_subschemeι_eq_comp sB (le_sup_right : sB.ker ≤ sX.ker ⊔ sB.ker)
  have h₁ : (sX.ker ⊔ sB.ker).subschemeι ≫ pX =
      ((sX.ker ⊔ sB.ker).subschemeι ≫ pX ≫ f) ≫ x₀ := by
    have : (sX.ker ⊔ sB.ker).subschemeι ≫ pX = (uB ≫ b) ≫ x₀ := by
      rw [huB, Category.assoc, hsBx, Category.assoc]
    rw [reassoc_of% this, this, hx₀, Category.comp_id]
  have h₂ : (sX.ker ⊔ sB.ker).subschemeι ≫ π =
      ((sX.ker ⊔ sB.ker).subschemeι ≫ pX ≫ f) ≫ b₀ := by
    have : (sX.ker ⊔ sB.ker).subschemeι ≫ π = (uX ≫ f) ≫ b₀ := by
      rw [huX, Category.assoc, hsXb, Category.assoc]
    rw [H.w, reassoc_of% this, this, hb₀, Category.comp_id]
  have : Mono ((sX.ker ⊔ sB.ker).subschemeι ≫ pX ≫ f) := ⟨fun g h hgh ↦ by
    rw [← cancel_mono (sX.ker ⊔ sB.ker).subschemeι]
    refine H.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, h₁, ← Category.assoc, hgh, Category.assoc]
    · rw [Category.assoc, Category.assoc, h₂, ← Category.assoc, hgh, Category.assoc]⟩
  have : IsSplitEpi ((sX.ker ⊔ sB.ker).subschemeι ≫ pX ≫ f) :=
    ⟨⟨(x₀ ≫ sX).toImage ≫ Scheme.IdealSheafData.inclusion hle, by
      rw [Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι_assoc]
      refine ((x₀ ≫ sX).toImage_imageι_assoc _).trans ?_
      rw [Category.assoc, reassoc_of% hsX, hx₀]⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

include H in
/-- The product of two proper geometrically integral schemes over `K` is geometrically integral. -/
private theorem geometricallyIntegral_comp [LocallyOfFiniteType f] [GeometricallyIntegral f]
    [GeometricallyIntegral b] : GeometricallyIntegral (pX ≫ f) := by
  rw [← H.isoPullback_hom_fst, Category.assoc]
  exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyIntegral _ _).2
    (GeometricallyIntegral.pullback_fst_comp f b)

include H hsX hsXb hsB hsBx hx₀ hb₀ in
/-- A class trivial on both faces of `P ×_K T` is trivial on their union: the two faces are glued
along `T`, over which units extend. -/
private theorem pullback_subschemeι_comap_ker_inf_ker_eq_one [IsClosedImmersion sX]
    [IsClosedImmersion sB] {T Q : Scheme.{u}} {t : T ⟶ Spec (.of K)} {q : Q ⟶ P} {r : Q ⟶ T}
    [Flat q] (HQ : IsPullback q r (pX ≫ f) t) (c : LineBundleClass Q)
    (hcX : pullback (Limits.pullback.fst q sX) c = 1)
    (hcB : pullback (Limits.pullback.fst q sB) c = 1) :
    pullback ((sX.ker ⊓ sB.ker).comap q).subschemeι c = 1 := by
  have hface {Y : Scheme.{u}} (s : Y ⟶ P) [IsClosedImmersion s]
      (hs : pullback (Limits.pullback.fst q s) c = 1) :
      pullback (s.ker.comap q).subschemeι c = 1 := by
    obtain ⟨v, hv⟩ := exists_subschemeι_eq_comp s le_rfl
    refine pullback_eq_one_of_comp_eq hs (x := Scheme.IdealSheafData.subschemeMap _ _ q
      (s.ker.le_map_comap q) ≫ v) ?_
    rw [Category.assoc, ← hv]
    exact (s.ker.isPullback_comap_subschemeι q).w
  have := isIso_ker_sup_ker_subschemeι_comp H hsX hsXb hsB hsBx hx₀ hb₀
  have hiso : IsIso ((sX.ker.comap q ⊔ sB.ker.comap q).subschemeι ≫ r) := by
    rw [← Scheme.IdealSheafData.comap_sup]
    exact MorphismProperty.of_isPullback (P := .isomorphisms Scheme)
      ((sX.ker ⊔ sB.ker).isPullback_subschemeMap_comap (pX ≫ f) HQ) this
  have : IsIso (Scheme.IdealSheafData.inclusion
      (le_sup_left : sX.ker.comap q ≤ sX.ker.comap q ⊔ sB.ker.comap q) ≫
        (sX.ker.comap q).subschemeι ≫ r) := by
    rwa [Scheme.IdealSheafData.inclusion_subschemeι_assoc]
  rw [Scheme.IdealSheafData.comap_inf_of_flat _ _ q]
  refine (Scheme.IdealSheafData.commSq_inclusion _ _).lineBundleClass_eq_of_pullback_eq
    (Scheme.IdealSheafData.isPullback_app_inclusion _ _)
    (surjective_units_map_appTop_of_isIso_comp _ ((sX.ker.comap q).subschemeι ≫ r)) ?_ ?_
  · rw [pullback_comp, Scheme.IdealSheafData.inclusion_subschemeι, hface sX hcX, pullback_one]
  · rw [pullback_comp, Scheme.IdealSheafData.inclusion_subschemeι, hface sB hcB, pullback_one]

include H hsX hsXb hsB hsBx hx₀ hb₀ in
/-- The first cohomology of the ideal of the union of the two slices vanishes after pullback along
any flat family `q : Q ⟶ P` followed by the inclusion `g` of a fibre over a field `L`. -/
private theorem subsingleton_cohomology_one_pullback_comap [IsProper f] [GeometricallyIntegral f]
    [IsProper b] [GeometricallyIntegral b] {L : Type u} [Field L] {l : Spec (.of L) ⟶ Spec (.of K)}
    {Q Z : Scheme.{u}} {q : Q ⟶ P} [Flat q] {g : Z ⟶ Q} {z : Z ⟶ Spec (.of L)}
    (HZ : IsPullback (g ≫ q) z (pX ≫ f) l) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback g).obj
      ((sX.ker ⊓ sB.ker).comap q).sheaf) 1) := by
  have : IsProper pX := MorphismProperty.of_isPullback H.flip inferInstance
  let : Algebra K L := (Spec.preimage l).hom.toAlgebra
  have hl : Spec.map (CommRingCat.ofHom (algebraMap K L)) = l := by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Spec.map_preimage]
  let : P.Over (Spec (.of K)) := ⟨pX ≫ f⟩
  let : Z.Over (Spec (.of L)) := ⟨z⟩
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace (pX ≫ f)
  have : QuasiSeparatedSpace P := quasiSeparatedSpace_of_quasiSeparated (pX ≫ f)
  rw [← hl] at HZ
  exact (Scheme.Modules.subsingleton_cohomology_congr
    ((sX.ker ⊓ sB.ker).pullbackCompComapSheafIso q g rfl) 1).1
      ((subsingleton_cohomology_pullback_iff_of_isPullback (R := K) (R' := L)
        HZ (sX.ker ⊓ sB.ker).sheaf 1).2
          (H.subsingleton_cohomology_one_ker_inf_ker hsX hsXb hsB hsBx hx₀ hb₀))

include hsX hx₀ in
/-- The rational point `(x₀, b₀)` gives a point of the union of the two faces on every fibre. -/
private theorem exists_mem_support_comap_ker_inf_ker [QuasiCompact sX] {L : Type u} [Field L]
    {l : Spec (.of L) ⟶ Spec (.of K)} {Q Z : Scheme.{u}} {q : Q ⟶ P} {g : Z ⟶ Q}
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

include H hsX hsXb hsB hsBx hx₀ hb₀ in
/-- **The theorem of the cube over a Noetherian affine base.** Here `P = X ×_K B` and
`Q = P ×_K Spec R`. A class on `Q` that is trivial on the faces `X ×_K {b₀} ×_K Spec R` and
`{x₀} ×_K B ×_K Spec R` and on the fibres over the closed points of `Spec R` is trivial. -/
private theorem eq_one_of_slices_of_isNoetherianRing [IsProper f] [GeometricallyIntegral f]
    [IsProper b] [GeometricallyIntegral b] {R : CommRingCat.{u}} [IsNoetherianRing R]
    {t : Spec R ⟶ Spec (.of K)} {Q : Scheme.{u}} {q : Q ⟶ P} {r : Q ⟶ Spec R}
    (HQ : IsPullback q r (pX ≫ f) t) (c : LineBundleClass Q)
    (hcX : pullback (Limits.pullback.fst q sX) c = 1)
    (hcB : pullback (Limits.pullback.fst q sB) c = 1)
    (hc : ∀ s : Spec R, IsClosed {s} → pullback (r.fiberι s) c = 1) : c = 1 := by
  have : IsProper pX := MorphismProperty.of_isPullback H.flip inferInstance
  have : IsProper π := MorphismProperty.of_isPullback H inferInstance
  have : IsClosedImmersion sX := sX.isClosedImmersion_of_comp_eq_id hsX
  have : IsClosedImmersion sB := sB.isClosedImmersion_of_comp_eq_id hsB
  have := geometricallyIntegral_comp H
  have : IsProper r := MorphismProperty.of_isPullback HQ inferInstance
  have : GeometricallyIntegral r := MorphismProperty.of_isPullback HQ inferInstance
  have : Flat r := MorphismProperty.of_isPullback HQ inferInstance
  have : Flat q := MorphismProperty.of_isPullback HQ.flip inferInstance
  let : Q.Over (Spec (.of R)) := ⟨r⟩
  have : IsProper (Q ↘ Spec (.of R)) := ‹IsProper r›
  have : Flat (Q ↘ Spec (.of R)) := ‹Flat r›
  have : Flat (((sX.ker ⊓ sB.ker).comap q).subschemeι ≫ Q ↘ Spec (.of R)) :=
    (sX.ker ⊓ sB.ker).flat_comap_subschemeι_comp_of_isPullback HQ
  obtain ⟨L, rfl⟩ := mk_surjective c
  let φ (m : Ideal R) [m.IsPrime] : Spec (.of m.ResidueField) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R m.ResidueField))
  have Hm (m : Ideal R) [m.IsPrime] :=
    (IsPullback.of_hasPullback r (φ m)).paste_horiz HQ
  refine L.mk_eq_one_of_forall_fiber (R := R) ((sX.ker ⊓ sB.ker).comap q)
    (pullback_subschemeι_comap_ker_inf_ker_eq_one H hsX hsXb hsB hsBx hx₀ hb₀ HQ _ hcX hcB)
    (fun m _ ↦ ?_)
    (fun m _ ↦ subsingleton_cohomology_one_pullback_comap H hsX hsXb hsB hsBx hx₀ hb₀ (Hm m))
    (fun m _ ↦ ?_) (fun m _ ↦ exists_mem_support_comap_ker_inf_ker hsX hx₀ (Hm m))
  · refine ((mk L).pullback_eq_one_iff_pullback_fiberι_eq_one r
      (IsPullback.of_hasPullback r (φ m))).2 (hc _ ?_)
    have : φ m (IsLocalRing.closedPoint m.ResidueField) = (⟨m, inferInstance⟩ : PrimeSpectrum R) :=
      (PrimeSpectrum.residueField_comap ⟨m, inferInstance⟩).le ⟨_, rfl⟩
    rw [this]
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 ‹_›
  · have : IsIntegral (Limits.pullback r (φ m)) :=
      GeometricallyIntegral.isIntegral_of_subsingleton (Limits.pullback.snd r (φ m))
    change IsField Γ(Limits.pullback r (φ m), ⊤)
    exact isField_of_universallyClosed m.ResidueField (Limits.pullback.snd r (φ m))

/-! ### Correcting a class along the faces -/

section Correction

variable {T Q : Scheme.{u}} {p : P ⟶ Spec (.of K)} {q : Q ⟶ P} {r : Q ⟶ T}
  {t : T ⟶ Spec (.of K)} {e : P ⟶ P}

/-- The endomorphism of `Q = P ×_K T` given by an endomorphism `e` of `P` over `K`. -/
private noncomputable def slide (HQ : IsPullback q r p t) (he : e ≫ p = p) : Q ⟶ Q :=
  HQ.lift (q ≫ e) r (by rw [Category.assoc, he, HQ.w])

private theorem comp_slide (HQ : IsPullback q r p t) (he : e ≫ p = p) {Z : Scheme.{u}}
    {z z' : Z ⟶ Q} (h₁ : z ≫ q ≫ e = z' ≫ q) (h₂ : z ≫ r = z' ≫ r) :
    z ≫ slide HQ he = z' := by
  refine HQ.hom_ext ?_ ?_
  · rw [Category.assoc, slide, HQ.lift_fst, h₁]
  · rw [Category.assoc, slide, HQ.lift_snd, h₂]

include H hsX hsXb hsB hsBx hx₀ hb₀ in
/-- If the pullback of a class `a` along `P ×_K T ⟶ P ×_K T'` is trivial on both faces, then it is
also the pullback of a class trivial on both faces: with `p₁(x, b) = (x, b₀)`,
`p₂(x, b) = (x₀, b)` and `p₀(x, b) = (x₀, b₀)`, replace `a` by `a / (p₁^* a · p₂^* a) · p₀^* a`. -/
private theorem exists_pullback_eq_and_slices {T' Q' : Scheme.{u}} {q : Q ⟶ P} {q' : Q' ⟶ P}
    {r' : Q' ⟶ T'} {t' : T' ⟶ Spec (.of K)} (HQ : IsPullback q r (pX ≫ f) t)
    (HQ' : IsPullback q' r' (pX ≫ f) t') {g : Q ⟶ Q'} {ι : T ⟶ T'} (hι : g ≫ r' = r ≫ ι)
    (hg : g ≫ q' = q) (a : LineBundleClass Q')
    (haX : pullback (Limits.pullback.fst q sX) (pullback g a) = 1)
    (haB : pullback (Limits.pullback.fst q sB) (pullback g a) = 1) :
    ∃ a', pullback g a' = pullback g a ∧ pullback (Limits.pullback.fst q' sX) a' = 1 ∧
      pullback (Limits.pullback.fst q' sB) a' = 1 := by
  have hc : x₀ ≫ sX = b₀ ≫ sB := comp_eq_comp H hsX hsXb hsB hsBx hx₀ hb₀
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

variable [IsProper f] [GeometricallyIntegral f] [IsProper b] [GeometricallyIntegral b]
  {Q : Scheme.{u}} {q : Q ⟶ P}

include H hsX hsXb hsB hsBx hx₀ hb₀ in
/-- **The theorem of the cube over a local base**, not assumed Noetherian: the class descends to a
`K`-scheme of finite type, where it is corrected to be trivial on both faces. -/
private theorem eq_one_of_slices_of_isLocalRing {R : CommRingCat.{u}} [IsLocalRing R]
    {t : Spec R ⟶ Spec (.of K)} {r : Q ⟶ Spec R}
    (HQ : IsPullback q r (pX ≫ f) t) (c : LineBundleClass Q)
    (hcX : pullback (Limits.pullback.fst q sX) c = 1)
    (hcB : pullback (Limits.pullback.fst q sB) c = 1)
    (hc : pullback (r.fiberι (IsLocalRing.closedPoint R)) c = 1) : c = 1 := by
  have : IsProper pX := MorphismProperty.of_isPullback H.flip inferInstance
  have := geometricallyIntegral_comp H
  -- The class comes from a class `a` over an affine `K`-scheme `U` of finite type, which can be
  -- corrected to be trivial on both faces.
  let e := HQ.flip.isoPullback
  obtain ⟨U, _, _, ι, a, ha⟩ := exists_lineBundleClass_pullback_finiteType (pX ≫ f) t
    (pullback e.inv c)
  let g : Q ⟶ Limits.pullback U.hom (pX ≫ f) := e.hom ≫ ((Over.pullback (pX ≫ f)).map ι).left
  replace ha : pullback g a = c := by
    rw [← pullback_comp, ha, pullback_comp, e.hom_inv_id, pullback_id]
  have hg₁ : g ≫ Limits.pullback.fst _ _ = r ≫ ι.left := by simp [g, e]
  have hg₂ : g ≫ Limits.pullback.snd _ _ = q := by simp [g, e]
  subst ha
  obtain ⟨a', ha', haX, haB⟩ := exists_pullback_eq_and_slices H hsX hsXb hsB hsBx hx₀ hb₀ HQ
    (IsPullback.of_hasPullback U.hom (pX ≫ f)).flip hg₁ hg₂ a hcX hcB
  rw [← ha'] at hc ⊢
  let r' := Limits.pullback.fst U.hom (pX ≫ f)
  let u : U.left := ι.left (IsLocalRing.closedPoint R)
  have hcart : IsPullback g r r' ι.left := by
    refine .of_right ?_ hg₁ (IsPullback.of_hasPullback U.hom (pX ≫ f)).flip
    rw [hg₂]
    exact (Over.w ι).symm ▸ HQ
  have hu : pullback (r'.fiberι u) a' = 1 :=
    (pullback_fiberι_pullback_eq_one_iff a' r' hcart (IsLocalRing.closedPoint R)).1 hc
  -- By the Noetherian case, `a'` is trivial over the local scheme of `U` at the image `u` of the
  -- closed point, and `Spec R ⟶ U` factors through that local scheme.
  have : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian U.hom
  let σ := U.left.fromSpecStalk u
  have hσ : pullback (Limits.pullback.fst r' σ) a' = 1 := by
    have Hσ := IsPullback.of_hasPullback r' σ
    refine eq_one_of_slices_of_isNoetherianRing H hsX hsXb hsB hsBx hx₀ hb₀
      (R := U.left.presheaf.stalk u) (t := σ ≫ U.hom)
      (Hσ.paste_horiz (IsPullback.of_hasPullback U.hom (pX ≫ f)).flip) _ ?_ ?_ fun s hs ↦ ?_
    · exact pullback_fst_pullback_eq_one haX _
    · exact pullback_fst_pullback_eq_one haB _
    · refine (pullback_fiberι_pullback_eq_one_iff a' r' Hσ s).2 ?_
      have hs' : s = IsLocalRing.closedPoint (U.left.presheaf.stalk u) :=
        PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal
          ((PrimeSpectrum.isClosed_singleton_iff_isMaximal s).1 hs))
      have : σ s = u := by rw [hs']; exact Scheme.fromSpecStalk_closedPoint
      rwa [this]
  have hι : r ≫ ι.left = (r ≫ Spec.map (Scheme.stalkClosedPointTo ι.left)) ≫ σ := by
    rw [Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk]
  exact pullback_eq_one_of_comp_eq hσ (x := r ≫ Spec.map (Scheme.stalkClosedPointTo ι.left))
    (hg₁.trans hι)

include H hsX hsXb hsB hsBx hx₀ hb₀ in
/-- **The theorem of the cube** (relative form, over cartesian squares). Let `X` and `B` be proper
and geometrically integral over a field `K`, with rational points `x₀` and `b₀`, let
`P = X ×_K B`, with slices `sX : x ↦ (x, b₀)` and `sB : b ↦ (x₀, b)`, and let `T` be a connected
`K`-scheme. A line-bundle class on `Q = P ×_K T` that is trivial on the inverse images of the two
slices and on the fibre over one point `t₀` of `T` is trivial. No finiteness is assumed on `T`, and
`t₀` need not be rational. -/
theorem eq_one_of_isPullback_of_slices {T : Scheme.{u}} [PreconnectedSpace T] {t : T ⟶ Spec (.of K)}
    {r : Q ⟶ T} (HQ : IsPullback q r (pX ≫ f) t) (c : LineBundleClass Q)
    (hcX : pullback (Limits.pullback.fst q sX) c = 1)
    (hcB : pullback (Limits.pullback.fst q sB) c = 1) {t₀ : T}
    (hc : pullback (r.fiberι t₀) c = 1) : c = 1 := by
  have : IsProper pX := MorphismProperty.of_isPullback H.flip inferInstance
  have := geometricallyIntegral_comp H
  have : IsProper r := MorphismProperty.of_isPullback HQ inferInstance
  have : GeometricallyIntegral r := MorphismProperty.of_isPullback HQ inferInstance
  have : IsIso (pX ≫ f).appTop :=
    (pX ≫ f).isIso_app_of_universallyClosed_of_geometricallyIntegral ⊤
  refine eq_one_of_pullback_fiberι_eq_one HQ (e := HQ.lift (t ≫ x₀ ≫ sX) (𝟙 T)
    (by simp only [Category.assoc, reassoc_of% hsX, hx₀, Category.comp_id, Category.id_comp]))
    (HQ.lift_snd _ _ _) (fun V ↦ ?_) c (fun s hs ↦ ?_) hc ?_
  · have := isIso_app_of_isPullback_of_isIso_appTop HQ V
    exact (ConcreteCategory.bijective_of_isIso (r.app V)).2
  · have Hσ := IsPullback.of_hasPullback r (T.fromSpecStalk s)
    refine eq_one_of_slices_of_isLocalRing H hsX hsXb hsB hsBx hx₀ hb₀
      (R := T.presheaf.stalk s) (t := T.fromSpecStalk s ≫ t) (Hσ.paste_horiz HQ) _ ?_ ?_ ?_
    · exact pullback_fst_pullback_eq_one hcX _
    · exact pullback_fst_pullback_eq_one hcB _
    · refine (pullback_fiberι_pullback_eq_one_iff c r Hσ _).2 ?_
      have : T.fromSpecStalk s (IsLocalRing.closedPoint (T.presheaf.stalk s)) = s :=
        Scheme.fromSpecStalk_closedPoint
      rwa [this]
  · exact pullback_eq_one_of_comp_eq hcX (x := t ≫ x₀) (by rw [HQ.lift_fst, Category.assoc])


/-! ### Products in the category of schemes over `K` -/

section Over

open MonoidalCategory CartesianMonoidalCategory

/-- **The theorem of the cube** for schemes over a field `K`. Let `U` and `V` be proper and
geometrically integral over `K` with rational points `u₀` and `v₀`, and let `W` be connected with a
rational point `w₀`. A line-bundle class on `U × V × W` whose restrictions to `{u₀} × V × W`,
`U × {v₀} × W` and `U × V × {w₀}` are trivial is trivial. -/
theorem eq_one_of_pullback_slices_eq_one {U V W : Over (Spec (.of K))} [IsProper U.hom]
    [GeometricallyIntegral U.hom] [IsProper V.hom] [GeometricallyIntegral V.hom]
    [PreconnectedSpace W.left] (u₀ : 𝟙_ (Over (Spec (.of K))) ⟶ U)
    (v₀ : 𝟙_ (Over (Spec (.of K))) ⟶ V) (w₀ : 𝟙_ (Over (Spec (.of K))) ⟶ W)
    (c : LineBundleClass ((U ⊗ V) ⊗ W).left)
    (hu : pullback (CartesianMonoidalCategory.lift (toUnit V ≫ u₀) (𝟙 V) ▷ W).left c = 1)
    (hv : pullback (CartesianMonoidalCategory.lift (𝟙 U) (toUnit U ≫ v₀) ▷ W).left c = 1)
    (hw : pullback (CartesianMonoidalCategory.lift (𝟙 (U ⊗ V)) (toUnit (U ⊗ V) ≫ w₀)).left c = 1) :
    c = 1 := by
  have hface {Y : Over (Spec (.of K))} (s : Y ⟶ U ⊗ V) (h : pullback (s ▷ W).left c = 1) :
      pullback (Limits.pullback.fst (fst (U ⊗ V) W).left s.left) c = 1 := by
    have Hs : IsPullback (s ▷ W).left (fst Y W).left (fst (U ⊗ V) W).left s.left :=
      (Over.isPullback_whiskerRight s W).flip
    rw [← Hs.isoPullback_inv_fst, ← pullback_comp, h, pullback_one]
  have HQ : IsPullback (fst (U ⊗ V) W).left (snd (U ⊗ V) W).left (U ⊗ V).hom W.hom :=
    .of_hasPullback _ _
  have H : IsPullback (fst U V).left (snd U V).left U.hom V.hom := .of_hasPullback _ _
  have hpt {Y : Over (Spec (.of K))} (y : 𝟙_ (Over (Spec (.of K))) ⟶ Y) :
      y.left ≫ Y.hom = 𝟙 _ := Over.w y
  -- The slice over `w₀` is the fibre over its image, up to extension of the residue field.
  have Hw : IsPullback
      (CartesianMonoidalCategory.lift (𝟙 (U ⊗ V)) (toUnit (U ⊗ V) ≫ w₀)).left (U ⊗ V).hom
      (snd (U ⊗ V) W).left w₀.left := by
    refine IsPullback.of_right (h₁₂ := (fst (U ⊗ V) W).left) (h₂₂ := W.hom)
      (v₁₃ := (U ⊗ V).hom) ?_ ?_ HQ
    · have : IsIso (𝟙 (𝟙_ (Over (Spec (.of K)))).left) := inferInstanceAs (IsIso (𝟙 (Spec (.of K))))
      rw [← Over.comp_left, lift_fst, hpt w₀]
      exact .of_horiz_isIso ⟨(Category.id_comp _).trans (Category.comp_id (U ⊗ V).hom).symm⟩
    · rw [← Over.comp_left, lift_snd, Over.comp_left, Over.toUnit_left]
  have : IsProper (fst U V).left := MorphismProperty.of_isPullback H.flip inferInstance
  have : IsProper (U ⊗ V).hom := (Over.w (fst U V)) ▸ inferInstance
  have : GeometricallyIntegral (U ⊗ V).hom := (Over.w (fst U V)) ▸ geometricallyIntegral_comp H
  have : IsProper (snd (U ⊗ V) W).left := MorphismProperty.of_isPullback HQ inferInstance
  have : GeometricallyIntegral (snd (U ⊗ V) W).left :=
    MorphismProperty.of_isPullback HQ inferInstance
  refine eq_one_of_isPullback_of_slices H
    (sX := (CartesianMonoidalCategory.lift (𝟙 U) (toUnit U ≫ v₀)).left)
    (b₀ := v₀.left) (sB := (CartesianMonoidalCategory.lift (toUnit V ≫ u₀) (𝟙 V)).left)
    (x₀ := u₀.left) ?_ ?_ ?_ ?_ (hpt u₀) (hpt v₀) (r := (snd (U ⊗ V) W).left)
    (t := W.hom) ?_ c (hface _ hv) (hface _ hu)
    ((pullback_fiberι_pullback_eq_one_iff c _ Hw (IsLocalRing.closedPoint K)).1 ?_)
  · rw [← Over.comp_left, lift_fst, Over.id_left]
  · rw [← Over.comp_left, lift_snd, Over.comp_left, Over.toUnit_left]
  · rw [← Over.comp_left, lift_snd, Over.id_left]
  · rw [← Over.comp_left, lift_fst, Over.comp_left, Over.toUnit_left]
  · rwa [Over.w]
  · rw [hw, pullback_one]

open scoped CategoryTheory.MonObj in
/-- **The cube class of a line bundle is trivial** on every proper geometrically integral monoid
scheme over a field, in particular on every abelian variety. -/
theorem cubeClass_eq_one {G : Over (Spec (.of K))} [MonObj G] [IsProper G.hom]
    [GeometricallyIntegral G.hom] (c : LineBundleClass G.left) : cubeClass c = 1 := by
  have : IsIntegral G.left := GeometricallyIntegral.isIntegral_of_subsingleton G.hom
  have hone {T : Over (Spec (.of K))} : toUnit T ≫ η[G] = 1 := Hom.one_def.symm
  refine eq_one_of_pullback_slices_eq_one η[G] η[G] η[G] _ ?_ ?_ ?_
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
