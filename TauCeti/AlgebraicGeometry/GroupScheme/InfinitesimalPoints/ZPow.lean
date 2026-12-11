/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Monoidal.CommGrp_
public import TauCeti.AlgebraicGeometry.GroupScheme.InfinitesimalPoints
import TauCeti.AlgebraicGeometry.Morphisms.Etale.FormallyEtale
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.AlgebraicGeometry.Scheme.AffinePoints

/-!
# Powers of infinitesimal points for a square-zero reduction

In affine coordinates near the identity of a group scheme over a field, a point that is
infinitesimal for the reduction `B ⟶ B ⧸ I` modulo a square-zero ideal differs from the identity
by a square-zero correction. The product of two such points adds their corrections. Consequently
multiplication by an integer invertible on the test ring acts bijectively on these
infinitesimal points (`TauCeti.GroupScheme.infinitesimalPoints`).

By the infinitesimal lifting criterion, multiplication by an integer invertible in the field is
therefore étale on a smooth commutative group scheme over a field: a lift along a square-zero
thickening can be corrected uniquely by an infinitesimal point at the identity.

## Main results

* `TauCeti.GroupScheme.bijective_zpow_infinitesimalPoints_quotient_of_sq_eq_bot`: for a group
  scheme over a field, an affine test scheme `Spec B` and an ideal `I` of `B` with `I ^ 2 = ⊥`,
  multiplication by an integer that is a unit in `B` is bijective on the points over `Spec B` that
  are infinitesimal for the reduction modulo `I`, that is, that reduce to the identity modulo `I`.
* `TauCeti.GroupScheme.etale_zpow_of_intCast_ne_zero`: on a smooth commutative group scheme over
  a field `K`, multiplication by an integer `n` with `(n : K) ≠ 0` is étale.

## References

* J. S. Milne, *Abelian Varieties* (2008), Chapter I, §7, where the corresponding statement is that
  `[n]` acts as `n` on the tangent space at the identity.
* The Stacks Project, Lemma 37.8.10 (02HM), for the infinitesimal criterion for étaleness.
-/

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace TauCeti.GroupScheme

noncomputable section

universe u

private abbrev squareZeroTriple {B : Type u} [CommRing B] (I : Ideal B) :
    Subring (B × B × B) :=
  let q := Ideal.Quotient.mk I
  let p := RingHom.snd B (B × B)
  let third := q.comp ((RingHom.snd B B).comp p)
  (q.comp (RingHom.fst B (B × B))).eqLocus third ⊓
    (q.comp ((RingHom.fst B B).comp p)).eqLocus third

private abbrev tripleFst {B : Type u} [CommRing B] (I : Ideal B) :
    squareZeroTriple I →+* B :=
  (RingHom.fst B (B × B)).comp (squareZeroTriple I).subtype

private abbrev tripleSnd {B : Type u} [CommRing B] (I : Ideal B) :
    squareZeroTriple I →+* B :=
  ((RingHom.fst B B).comp (RingHom.snd B (B × B))).comp (squareZeroTriple I).subtype

private abbrev tripleTrd {B : Type u} [CommRing B] (I : Ideal B) :
    squareZeroTriple I →+* B :=
  ((RingHom.snd B B).comp (RingHom.snd B (B × B))).comp (squareZeroTriple I).subtype

private def tripleLift {R B : Type u} [CommRing R] [CommRing B] (I : Ideal B)
    (f g h : R →+* B)
    (h₁ : (Ideal.Quotient.mk I).comp f = (Ideal.Quotient.mk I).comp h)
    (h₂ : (Ideal.Quotient.mk I).comp g = (Ideal.Quotient.mk I).comp h) :
    R →+* squareZeroTriple I :=
  (f.prod (g.prod h)).codRestrict (squareZeroTriple I) fun x ↦
    ⟨DFunLike.congr_fun h₁ x, DFunLike.congr_fun h₂ x⟩

@[simp] private lemma tripleLift_apply {R B : Type u} [CommRing R] [CommRing B]
    (I : Ideal B) (f g h : R →+* B)
    (h₁ : (Ideal.Quotient.mk I).comp f = (Ideal.Quotient.mk I).comp h)
    (h₂ : (Ideal.Quotient.mk I).comp g = (Ideal.Quotient.mk I).comp h) (x : R) :
    (↑(tripleLift I f g h h₁ h₂ x) : B × B × B) = (f x, g x, h x) := (rfl)

private lemma triple_coordinate_products_eq_zero {B : Type u} [CommRing B] {I : Ideal B}
    (hI : I ^ 2 = ⊥) (x y : squareZeroTriple I) :
    (x.val.1 - x.val.2.2) * (y.val.1 - y.val.2.2) = 0 ∧
    (x.val.2.1 - x.val.2.2) * (y.val.2.1 - y.val.2.2) = 0 ∧
    (x.val.1 - x.val.2.2) * (y.val.2.1 - y.val.2.2) = 0 ∧
    (x.val.2.1 - x.val.2.2) * (y.val.1 - y.val.2.2) = 0 := by
  have hzero {r s : B} (hr : r ∈ I) (hs : s ∈ I) : r * s = 0 := by
    have hrs := Ideal.mul_mem_mul hr hs
    rwa [← pow_two, hI, Ideal.mem_bot] at hrs
  have hx₁ : x.val.1 - x.val.2.2 ∈ I := Ideal.Quotient.eq.mp x.property.1
  have hx₂ : x.val.2.1 - x.val.2.2 ∈ I := Ideal.Quotient.eq.mp x.property.2
  have hy₁ : y.val.1 - y.val.2.2 ∈ I := Ideal.Quotient.eq.mp y.property.1
  have hy₂ : y.val.2.1 - y.val.2.2 ∈ I := Ideal.Quotient.eq.mp y.property.2
  exact ⟨hzero hx₁ hy₁, hzero hx₂ hy₂, hzero hx₁ hy₂, hzero hx₂ hy₁⟩

private def tripleCombine {B : Type u} [CommRing B] (I : Ideal B) (hI : I ^ 2 = ⊥)
    (a b : B) : squareZeroTriple I →+* B where
  toFun x := x.val.2.2 + a * (x.val.1 - x.val.2.2) + b * (x.val.2.1 - x.val.2.2)
  map_one' := by
    -- The ambient product ring has one in all three coordinates.
    change 1 + a * (1 - 1) + b * (1 - 1) = 1
    simp
  map_zero' := by
    -- The ambient product ring has zero in all three coordinates.
    change 0 + a * (0 - 0) + b * (0 - 0) = 0
    simp
  map_add' x y := by
    -- Arithmetic takes place in the three coordinates of the ambient product ring.
    change (x.val.2.2 + y.val.2.2) + a * (x.val.1 + y.val.1 - (x.val.2.2 + y.val.2.2)) +
      b * (x.val.2.1 + y.val.2.1 - (x.val.2.2 + y.val.2.2)) = _
    ring
  map_mul' x y := by
    obtain ⟨h₁₁, h₂₂, h₁₂, h₂₁⟩ := triple_coordinate_products_eq_zero hI x y
    -- Expand the two coordinate differences and discard products of corrections.
    change x.val.2.2 * y.val.2.2 + a * (x.val.1 * y.val.1 - x.val.2.2 * y.val.2.2) +
      b * (x.val.2.1 * y.val.2.1 - x.val.2.2 * y.val.2.2) = _
    linear_combination (a - a ^ 2) * h₁₁ + (b - b ^ 2) * h₂₂ - (a * b) * h₁₂ - (a * b) * h₂₁

@[simp] private lemma tripleCombine_apply {B : Type u} [CommRing B] (I : Ideal B)
    (hI : I ^ 2 = ⊥) (a b : B) (x : squareZeroTriple I) :
    tripleCombine I hI a b x = tripleTrd I x + a * (tripleFst I x - tripleTrd I x) +
      b * (tripleSnd I x - tripleTrd I x) := (rfl)

private lemma tripleCombine_comp_tripleLift_apply {R B : Type u} [CommRing R] [CommRing B]
    {I : Ideal B} (hI : I ^ 2 = ⊥) (a b : B) (f g h : R →+* B)
    (h₁ : (Ideal.Quotient.mk I).comp f = (Ideal.Quotient.mk I).comp h)
    (h₂ : (Ideal.Quotient.mk I).comp g = (Ideal.Quotient.mk I).comp h) (r : R) :
    (tripleCombine I hI a b).comp (tripleLift I f g h h₁ h₂) r =
      h r + a * (f r - h r) + b * (g r - h r) := by
  simp only [RingHom.comp_apply, tripleCombine_apply, tripleFst, tripleSnd, tripleTrd,
    Subring.subtype_apply, RingHom.coe_fst, RingHom.coe_snd, tripleLift_apply]

private lemma triple_ringHom_ext {R B : Type u} [CommRing R] [CommRing B] {I : Ideal B}
    {f g : R →+* squareZeroTriple I}
    (h₁ : (tripleFst I).comp f = (tripleFst I).comp g)
    (h₂ : (tripleSnd I).comp f = (tripleSnd I).comp g)
    (h₃ : (tripleTrd I).comp f = (tripleTrd I).comp g) : f = g := by
  apply RingHom.ext
  intro x
  exact Subtype.ext (Prod.ext (RingHom.congr_fun h₁ x)
    (Prod.ext (RingHom.congr_fun h₂ x) (RingHom.congr_fun h₃ x)))

private lemma surjective_specMap_tripleTrd {B : Type u} [CommRing B] (I : Ideal B)
    (hI : I ^ 2 = ⊥) :
    Surjective (Spec.map (CommRingCat.ofHom (tripleTrd I))) := by
  let p := CommRingCat.ofHom (tripleTrd I)
  have hsurj : Function.Surjective p :=
    fun b ↦ ⟨⟨(b, b, b), rfl, rfl⟩, rfl⟩
  have : IsFirstOrderThickening (Spec.map p) := (IsFirstOrderThickening.SpecMap_iff p hsurj).2 <| by
    apply le_antisymm _ bot_le
    rw [Ideal.mul_le]
    intro a ha b hb
    simp only [RingHom.mem_ker, p, CommRingCat.hom_ofHom, tripleTrd, RingHom.comp_apply,
      Subring.subtype_apply, RingHom.coe_snd] at ha hb
    obtain ⟨h₁₁, h₂₂, -, -⟩ := triple_coordinate_products_eq_zero hI a b
    simp only [ha, hb, sub_zero] at h₁₁ h₂₂
    exact Ideal.mem_bot.mpr (Subtype.ext (Prod.ext h₁₁ (Prod.ext h₂₂ (mul_eq_zero_of_left ha _))))
  exact inferInstanceAs (Surjective (Spec.map p))

private lemma tripleRing_spec_hom_ext {B R : CommRingCat.{u}} (I : Ideal B)
    {f g : Spec (.of (squareZeroTriple I)) ⟶ Spec R}
    (h₁ : Spec.map (CommRingCat.ofHom (tripleFst I)) ≫ f =
      Spec.map (CommRingCat.ofHom (tripleFst I)) ≫ g)
    (h₂ : Spec.map (CommRingCat.ofHom (tripleSnd I)) ≫ f =
      Spec.map (CommRingCat.ofHom (tripleSnd I)) ≫ g)
    (h₃ : Spec.map (CommRingCat.ofHom (tripleTrd I)) ≫ f =
      Spec.map (CommRingCat.ofHom (tripleTrd I)) ≫ g) : f = g := by
  obtain ⟨f', rfl⟩ := Spec.map_surjective f
  obtain ⟨g', rfl⟩ := Spec.map_surjective g
  simp only [← Spec.map_comp] at h₁ h₂ h₃
  congr 1
  apply CommRingCat.hom_ext
  exact triple_ringHom_ext (congrArg CommRingCat.Hom.hom (Spec.map_injective h₁))
    (congrArg CommRingCat.Hom.hom (Spec.map_injective h₂))
    (congrArg CommRingCat.Hom.hom (Spec.map_injective h₃))

private lemma coordinate_eq_mod {S : Scheme.{u}} (G : Over S) [GrpObj G]
    {B R : CommRingCat.{u}} {t : Spec B ⟶ S} {I : Ideal B}
    {x : infinitesimalPoints G (CommRingCat.ofHom (Ideal.Quotient.mk I)) t}
    (inc : Spec R ⟶ G.left) [Mono inc] {a e : R →+* B}
    (ha : Spec.map (CommRingCat.ofHom a) ≫ inc = (x : Over.mk t ⟶ G).left)
    (he : Spec.map (CommRingCat.ofHom e) ≫ inc = (1 : Over.mk t ⟶ G).left) :
    (Ideal.Quotient.mk I).comp a = (Ideal.Quotient.mk I).comp e := by
  apply inc.eq_of_specMap_comp_eq (B := CommRingCat.of (B ⧸ I))
  simpa only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, ha, he] using
    mem_infinitesimalPoints_iff_left.1 x.property

private lemma chart_coordinates {S : Scheme.{u}} (G : Over S) [GrpObj G]
    {B R : CommRingCat.{u}} {t : Spec B ⟶ S} {I : Ideal B}
    (hI : I ^ 2 = ⊥) (inc : Spec R ⟶ G.left) [IsOpenImmersion inc]
    (hinc : (1 : Over.mk t ⟶ G).left ⁻¹ᵁ inc.opensRange = ⊤)
    (x : infinitesimalPoints G (CommRingCat.ofHom (Ideal.Quotient.mk I)) t) :
    ∃ a : R →+* B, Spec.map (CommRingCat.ofHom a) ≫ inc = (x : Over.mk t ⟶ G).left := by
  have := IsFirstOrderThickening.SpecMap_quotient_mk hI
  have hx := preimage_left_eq_top_of_mem_infinitesimalPoints hinc x.property
  refine inc.exists_specMap_comp_eq_of_range_subset _ ?_
  rintro _ ⟨p, rfl⟩
  have hp : p ∈ (x : Over.mk t ⟶ G).left ⁻¹ᵁ inc.opensRange := hx ▸ trivial
  rw [Scheme.Hom.mem_preimage, Scheme.Hom.mem_opensRange] at hp
  exact Set.mem_range.2 hp

private lemma chart_point_eq_of_coord {S : Scheme.{u}} (G : Over S) [GrpObj G]
    {B R : CommRingCat.{u}} {t : Spec B ⟶ S} {I : Ideal B}
    (inc : Spec R ⟶ G.left)
    (c : infinitesimalPoints G (CommRingCat.ofHom (Ideal.Quotient.mk I)) t → R →+* B)
    (hc : ∀ x, Spec.map (CommRingCat.ofHom (c x)) ≫ inc = (x : Over.mk t ⟶ G).left) :
    Function.Injective c := by
  intro x y h
  apply Subtype.ext
  apply Over.OverMorphism.ext
  rw [← hc x, ← hc y, h]

private abbrev tripleDiagonal {B : Type u} [CommRing B] (I : Ideal B) :
    B →+* squareZeroTriple I :=
  tripleLift I (RingHom.id B) (RingHom.id B) (RingHom.id B) rfl rfl

private abbrev tripleBase {S : Scheme.{u}} {B : CommRingCat.{u}}
    (t : Spec B ⟶ S) (I : Ideal B) : Spec (CommRingCat.of (squareZeroTriple I)) ⟶ S :=
  Spec.map (CommRingCat.ofHom (tripleDiagonal I)) ≫ t

private noncomputable def overTripleMap {S : Scheme.{u}} {B : CommRingCat.{u}}
    (t : Spec B ⟶ S) (I : Ideal B) (p : squareZeroTriple I →+* B)
    (hp : p.comp (tripleDiagonal I) = RingHom.id B) :
    Over.mk t ⟶ Over.mk (tripleBase t I) :=
  Over.homMk (Spec.map (CommRingCat.ofHom p)) (by
    simp only [Over.mk_hom, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      hp, CommRingCat.ofHom_id, Spec.map_id]
    exact Category.id_comp t)

private abbrev triplePointFst {S : Scheme.{u}} {B : CommRingCat.{u}}
    (t : Spec B ⟶ S) (I : Ideal B) : Over.mk t ⟶ Over.mk (tripleBase t I) :=
  overTripleMap t I (tripleFst I) rfl

private abbrev triplePointSnd {S : Scheme.{u}} {B : CommRingCat.{u}}
    (t : Spec B ⟶ S) (I : Ideal B) : Over.mk t ⟶ Over.mk (tripleBase t I) :=
  overTripleMap t I (tripleSnd I) rfl

private abbrev triplePointTrd {S : Scheme.{u}} {B : CommRingCat.{u}}
    (t : Spec B ⟶ S) (I : Ideal B) : Over.mk t ⟶ Over.mk (tripleBase t I) :=
  overTripleMap t I (tripleTrd I) rfl

private lemma overTripleMap_comp_specMap {S X : Scheme.{u}} {B R : CommRingCat.{u}}
    {t : Spec B ⟶ S} {I : Ideal B} (inc : Spec R ⟶ X)
    (a : R →+* squareZeroTriple I) (p : squareZeroTriple I →+* B)
    (hp : p.comp (tripleDiagonal I) = RingHom.id B) :
    (overTripleMap t I p hp).left ≫ Spec.map (CommRingCat.ofHom a) ≫ inc =
      Spec.map (CommRingCat.ofHom (p.comp a)) ≫ inc := by
  simp only [overTripleMap, Over.homMk_left, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]

private lemma exists_triple_point {A B R : CommRingCat.{u}}
    (G : Over (Spec A)) {t : Spec B ⟶ Spec A} (I : Ideal B) (inc : Spec R ⟶ G.left)
    {x y z : Over.mk t ⟶ G} {a b c : R →+* B}
    (ha : Spec.map (CommRingCat.ofHom a) ≫ inc = x.left)
    (hb : Spec.map (CommRingCat.ofHom b) ≫ inc = y.left)
    (hc : Spec.map (CommRingCat.ofHom c) ≫ inc = z.left)
    (h₁ : (Ideal.Quotient.mk I).comp a = (Ideal.Quotient.mk I).comp c)
    (h₂ : (Ideal.Quotient.mk I).comp b = (Ideal.Quotient.mk I).comp c) :
    ∃ p : Over.mk (tripleBase t I) ⟶ G,
      p.left = Spec.map (CommRingCat.ofHom (tripleLift I a b c h₁ h₂)) ≫ inc ∧
      triplePointFst t I ≫ p = x ∧ triplePointSnd t I ≫ p = y ∧
      triplePointTrd t I ≫ p = z := by
  let lift := tripleLift I a b c h₁ h₂
  let f := Spec.map (CommRingCat.ofHom lift) ≫ inc
  have hf₁ : (triplePointFst t I).left ≫ f = x.left :=
    (overTripleMap_comp_specMap (t := t) inc lift (tripleFst I) rfl).trans ha
  have hf₂ : (triplePointSnd t I).left ≫ f = y.left :=
    (overTripleMap_comp_specMap (t := t) inc lift (tripleSnd I) rfl).trans hb
  have hf₃ : (triplePointTrd t I).left ≫ f = z.left :=
    (overTripleMap_comp_specMap (t := t) inc lift (tripleTrd I) rfl).trans hc
  have hbase_of_projection (j : Over.mk t ⟶ Over.mk (tripleBase t I))
      (g : Over.mk t ⟶ G) (hj : j.left ≫ f = g.left) :
      j.left ≫ f ≫ G.hom = j.left ≫ tripleBase t I := by
    rw [← Category.assoc, hj]
    exact (Over.w g).trans (Over.w j).symm
  have hbase : f ≫ G.hom = tripleBase t I :=
    tripleRing_spec_hom_ext I (hbase_of_projection (triplePointFst t I) x hf₁)
      (hbase_of_projection (triplePointSnd t I) y hf₂)
      (hbase_of_projection (triplePointTrd t I) z hf₃)
  exact ⟨Over.homMk f hbase, rfl, Over.OverMorphism.ext hf₁, Over.OverMorphism.ext hf₂,
    Over.OverMorphism.ext hf₃⟩

private lemma comp_chart {S : Scheme.{u}} (G : Over S)
    {B R : CommRingCat.{u}} {t : Spec B ⟶ S} {I : Ideal B}
    (inc : Spec R ⟶ G.left) {p : Over.mk (tripleBase t I) ⟶ G}
    {a : R →+* squareZeroTriple I} (ha : p.left = Spec.map (CommRingCat.ofHom a) ≫ inc)
    (f : squareZeroTriple I →+* B) (hf : f.comp (tripleDiagonal I) = RingHom.id B) :
    (overTripleMap t I f hf ≫ p).left =
      Spec.map (CommRingCat.ofHom (f.comp a)) ≫ inc := by
  rw [Over.comp_left, ha]
  exact overTripleMap_comp_specMap inc a f hf

private lemma tripleCombine_comp_tripleDiagonal {B : Type u} [CommRing B] (I : Ideal B)
    (hI : I ^ 2 = ⊥) (a b : B) :
    (tripleCombine I hI a b).comp (tripleDiagonal I) = RingHom.id B := by
  apply RingHom.ext
  intro x
  simp [tripleDiagonal, tripleCombine_comp_tripleLift_apply]

private lemma chart_coordinates_mul {A B R : CommRingCat.{u}}
    (G : Over (Spec A)) [GrpObj G] {t : Spec B ⟶ Spec A} {I : Ideal B} (hI : I ^ 2 = ⊥)
    (inc : Spec R ⟶ G.left) [IsOpenImmersion inc]
    (c : infinitesimalPoints G (CommRingCat.ofHom (Ideal.Quotient.mk I)) t → R →+* B)
    (hc : ∀ x, Spec.map (CommRingCat.ofHom (c x)) ≫ inc = (x : Over.mk t ⟶ G).left)
    (x y : infinitesimalPoints G (CommRingCat.ofHom (Ideal.Quotient.mk I)) t) (r : R) :
    c (x * y) r - c 1 r = (c x r - c 1 r) + (c y r - c 1 r) := by
  have hx := coordinate_eq_mod G inc (hc x) (hc 1)
  have hy := coordinate_eq_mod G inc (hc y) (hc 1)
  obtain ⟨p, hp, hp₁, hp₂, hp₃⟩ := exists_triple_point G I inc (hc x) (hc 1) (hc 1) hx rfl
  obtain ⟨q, hq, hq₁, hq₂, hq₃⟩ := exists_triple_point G I inc (hc 1) (hc y) (hc 1) rfl hy
  have h₁ : triplePointFst t I ≫ (p * q) = x := by simp [MonObj.comp_mul, hp₁, hq₁]
  have h₂ : triplePointSnd t I ≫ (p * q) = y := by simp [MonObj.comp_mul, hp₂, hq₂]
  have h₃ : triplePointTrd t I ≫ (p * q) = 1 := by simp [MonObj.comp_mul, hp₃, hq₃]
  have : Surjective (triplePointTrd t I).left := surjective_specMap_tripleTrd I hI
  have hrange : Set.range (p * q).left ⊆ Set.range inc := by
    have h : (triplePointTrd t I).left ≫ (p * q).left =
        Spec.map (CommRingCat.ofHom (c 1)) ≫ inc := by
      simpa only [Over.comp_left] using (congrArg Over.Hom.left h₃).trans (hc 1).symm
    rw [← range_eq_range_of_surjective _ _ _ h]
    simp only [Set.range_subset_iff, Scheme.Hom.comp_apply]
    exact fun _ ↦ Set.mem_range_self _
  obtain ⟨d, hd⟩ := inc.exists_specMap_comp_eq_of_range_subset (p * q).left hrange
  have hd_comp (f : squareZeroTriple I →+* B)
      (hf : f.comp (tripleDiagonal I) = RingHom.id B)
      (z : infinitesimalPoints G (CommRingCat.ofHom (Ideal.Quotient.mk I)) t)
      (hz : overTripleMap t I f hf ≫ (p * q) = z) : f (d r) = c z r := by
    simpa only [RingHom.comp_apply] using RingHom.congr_fun
      (inc.eq_of_specMap_comp_eq ((comp_chart G inc hd.symm f hf).symm.trans
        ((congrArg Over.Hom.left hz).trans (hc z).symm))) r
  let f := tripleCombine I hI 1 1
  let j := overTripleMap t I f (tripleCombine_comp_tripleDiagonal I hI 1 1)
  have hpx : j ≫ p = x := Over.OverMorphism.ext (by
    have h : f.comp (tripleLift I (c x) (c 1) (c 1) hx rfl) = c x :=
      RingHom.ext fun r ↦ by simp [f, tripleCombine_comp_tripleLift_apply]
    rw [comp_chart G inc hp, h, hc x])
  have hqy : j ≫ q = y := Over.OverMorphism.ext (by
    have h : f.comp (tripleLift I (c 1) (c y) (c 1) rfl hy) = c y :=
      RingHom.ext fun r ↦ by simp [f, tripleCombine_comp_tripleLift_apply]
    rw [comp_chart G inc hq, h, hc y])
  have heq : f.comp d = c (x * y) := inc.eq_of_specMap_comp_eq (by
    rw [← comp_chart G inc hd.symm f (tripleCombine_comp_tripleDiagonal I hI 1 1),
      MonObj.comp_mul, hpx, hqy, hc, Subgroup.coe_mul])
  simp only [← heq, f, RingHom.comp_apply, tripleCombine_apply,
    hd_comp (tripleFst I) rfl x h₁, hd_comp (tripleSnd I) rfl y h₂,
    hd_comp (tripleTrd I) rfl 1 h₃]
  ring

private lemma exists_scaled_coordinates {A B R : CommRingCat.{u}}
    (G : Over (Spec A)) [GrpObj G] {t : Spec B ⟶ Spec A} {I : Ideal B} (hI : I ^ 2 = ⊥)
    (inc : Spec R ⟶ G.left) [IsOpenImmersion inc]
    (c : infinitesimalPoints G (CommRingCat.ofHom (Ideal.Quotient.mk I)) t → R →+* B)
    (hc : ∀ x, Spec.map (CommRingCat.ofHom (c x)) ≫ inc = (x : Over.mk t ⟶ G).left)
    (a : B) (x : infinitesimalPoints G (CommRingCat.ofHom (Ideal.Quotient.mk I)) t) :
    ∃ y : infinitesimalPoints G (CommRingCat.ofHom (Ideal.Quotient.mk I)) t,
      ∀ r, c y r - c 1 r = a * (c x r - c 1 r) := by
  have hx := coordinate_eq_mod G inc (hc x) (hc 1)
  obtain ⟨p, hp, -, -, -⟩ := exists_triple_point G I inc (hc x) (hc 1) (hc 1) hx rfl
  let f := tripleCombine I hI a 0
  let j := overTripleMap t I f (tripleCombine_comp_tripleDiagonal I hI a 0)
  let d := f.comp (tripleLift I (c x) (c 1) (c 1) hx rfl)
  have hd : (j ≫ p).left = Spec.map (CommRingCat.ofHom d) ≫ inc :=
    comp_chart G inc hp f _
  have hmod : (Ideal.Quotient.mk I).comp d = (Ideal.Quotient.mk I).comp (c 1) := by
    apply RingHom.ext
    intro r
    have he := RingHom.congr_fun hx r
    simp only [RingHom.comp_apply] at he
    rw [RingHom.comp_apply, tripleCombine_comp_tripleLift_apply]
    simp [he]
  have hred : j ≫ p ∈ infinitesimalPoints G (CommRingCat.ofHom (Ideal.Quotient.mk I)) t := by
    have he : Spec.map (CommRingCat.ofHom (c 1)) ≫ inc = (1 : Over.mk t ⟶ G).left := hc 1
    rw [mem_infinitesimalPoints_iff_left, hd, ← he]
    simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hmod]
  let y : infinitesimalPoints G (CommRingCat.ofHom (Ideal.Quotient.mk I)) t := ⟨j ≫ p, hred⟩
  refine ⟨y, fun r ↦ ?_⟩
  have heq : c y = d := inc.eq_of_specMap_comp_eq ((hc y).trans hd)
  simp [heq, d, f, tripleCombine_comp_tripleLift_apply]

/-- If an integer is a unit on an affine test scheme, multiplication by it is bijective on the
kernel of reduction, modulo a square-zero ideal, of points of a group scheme over a field. -/
public theorem bijective_zpow_infinitesimalPoints_quotient_of_sq_eq_bot {K : Type u} [Field K]
    (G : Over (Spec (.of K))) [GrpObj G] {B : CommRingCat.{u}} (t : Spec B ⟶ Spec (.of K))
    (I : Ideal B) (hI : I ^ 2 = ⊥) (n : ℤ) (hn : IsUnit (n : B)) :
    Function.Bijective
      (fun x : infinitesimalPoints G (CommRingCat.ofHom (Ideal.Quotient.mk I)) t ↦ x ^ n) := by
  let e := η[G].left (default : Spec (.of K))
  let cover := G.left.affineOpenCover
  let i := cover.idx e
  let R := cover.X i
  let inc : Spec R ⟶ G.left := cover.f i
  have he : (1 : Over.mk t ⟶ G).left ⁻¹ᵁ inc.opensRange = ⊤ := by
    refine top_le_iff.1 fun w _ ↦ ?_
    rw [Scheme.Hom.mem_preimage, Scheme.Hom.mem_opensRange]
    -- The identity-valued point is the structure map followed by the unit section.
    rw [Hom.one_def, Over.comp_left, Over.toUnit_left, Scheme.Hom.comp_apply,
      Subsingleton.elim ((Over.mk t).hom w) default]
    exact cover.covers e
  choose c hc using chart_coordinates G hI inc he
  let D : infinitesimalPoints G (CommRingCat.ofHom (Ideal.Quotient.mk I)) t →*
      Multiplicative (R → B) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (fun r ↦ c x r - c 1 r)
      map_one' := by ext r; exact sub_self _
      map_mul' := fun x y ↦ by
        ext r
        exact chart_coordinates_mul G hI inc c hc x y r }
  have hpow (x : infinitesimalPoints G (CommRingCat.ofHom (Ideal.Quotient.mk I)) t) (r : R) :
      c (x ^ n) r - c 1 r = (n : B) * (c x r - c 1 r) := by
    have h := congrArg (fun d : Multiplicative (R → B) ↦ d.toAdd r) (D.map_zpow x n)
    simpa only [D, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
      toAdd_zpow, Pi.smul_apply, zsmul_eq_mul] using h
  have hinj := chart_point_eq_of_coord G inc c hc
  refine ⟨?_, ?_⟩
  · intro x y hxy
    apply hinj
    apply RingHom.ext
    intro r
    have he : c x r - c 1 r = c y r - c 1 r := by
      apply hn.mul_right_injective
      exact (hpow x r).symm.trans
        ((congrArg (fun z ↦ c z r - c 1 r) hxy).trans (hpow y r))
    exact sub_left_inj.mp he
  · intro x
    obtain ⟨u, hu⟩ := hn
    obtain ⟨y, hy⟩ := exists_scaled_coordinates G hI inc c hc (↑u⁻¹ : B) x
    refine ⟨y, hinj ?_⟩
    apply RingHom.ext
    intro r
    have he : c (y ^ n) r - c 1 r = c x r - c 1 r := by
      rw [hpow, hy, ← hu, ← _root_.mul_assoc, Units.mul_inv, _root_.one_mul]
    exact sub_left_inj.mp he

section Etale

variable {K : Type u} [Field K]

private theorem existsUnique_mulBy_lift (G : CommGrp (Over (Spec (.of K))))
    (B : CommRingCat.{u}) (t : Spec B ⟶ Spec (.of K))
    (I : Ideal B) (hI : I ^ 2 = ⊥) (n : ℤ) (hn : (n : K) ≠ 0) (x y : Over.mk t ⟶ G.X)
    (h : y / x ^ n ∈ infinitesimalPoints G.X (CommRingCat.ofHom (Ideal.Quotient.mk I)) t) :
    ∃! z : Over.mk t ⟶ G.X,
      z / x ∈ infinitesimalPoints G.X (CommRingCat.ofHom (Ideal.Quotient.mk I)) t ∧ z ^ n = y := by
  have hunit : IsUnit (n : B) := by
    obtain ⟨t', _⟩ := Spec.map_surjective t
    rw [← map_intCast t'.hom]
    exact (isUnit_iff_ne_zero.mpr hn).map t'.hom
  have hb := bijective_zpow_infinitesimalPoints_quotient_of_sq_eq_bot G.X t I hI n hunit
  -- Divide the discrepancy between the desired image and the current image in the kernel.
  let d : infinitesimalPoints G.X (CommRingCat.ofHom (Ideal.Quotient.mk I)) t := ⟨y / x ^ n, h⟩
  obtain ⟨w, hw⟩ : ∃ w, w ^ n = d := hb.2 d
  have hw' : (w : Over.mk t ⟶ G.X) ^ n = y / x ^ n := congrArg Subtype.val hw
  refine ⟨(w : Over.mk t ⟶ G.X) * x, ⟨by simp, ?_⟩, ?_⟩
  · rw [mul_zpow, hw', div_mul_cancel]
  · rintro z ⟨hz, hzy⟩
    let v : infinitesimalPoints G.X (CommRingCat.ofHom (Ideal.Quotient.mk I)) t := ⟨z / x, hz⟩
    have hv : v ^ n = w ^ n := by
      rw [hw]
      exact Subtype.ext (by simp only [Subgroup.coe_zpow, v, div_zpow, hzy, d])
    exact div_eq_iff_eq_mul.mp (congrArg Subtype.val (hb.1 hv))

private theorem formallyEtale_openImmersion_comp_zpow
    (G : CommGrp (Over (Spec (.of K)))) [Smooth G.X.hom]
    {U : Scheme.{u}} [IsAffine U] (u : U ⟶ G.X.left) [IsOpenImmersion u]
    (n : ℤ) (hn : (n : K) ≠ 0) :
    AlgebraicGeometry.FormallyEtale (u ≫ (𝟙 G.X ^ n : G.X ⟶ G.X).left) := by
  rw [AlgebraicGeometry.formallyEtale_iff_existsUnique_lift_quotient]
  intro B I hI a b h
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let f : G.X ⟶ G.X := 𝟙 G.X ^ n
  let t := b ≫ G.X.hom
  let j : Over.mk (i ≫ t) ⟶ Over.mk t := Over.homMk i
  have hπ : a ≫ u ≫ G.X.hom = i ≫ t := by
    rw [← Over.w f, reassoc_of% h]
  -- Lift the original point through the smooth affine chart first.
  obtain ⟨l, hl, hlπ⟩ := (AlgebraicGeometry.formallySmooth_iff_exists_lift_quotient
    (u ≫ G.X.hom)).mp inferInstance B I hI a t hπ
  let x : Over.mk t ⟶ G.X := Over.homMk (l ≫ u) (by
    simpa only [Category.assoc, Over.mk_hom] using hlπ)
  let y : Over.mk t ⟶ G.X := Over.homMk b
  have hpow (w : Over.mk t ⟶ G.X) : w ≫ f = w ^ n := by
    simp only [f, GrpObj.comp_zpow, Category.comp_id]
  have hx : j ≫ x ^ n = j ≫ y := by
    rw [← hpow]
    apply Over.OverMorphism.ext
    simpa only [j, x, y, i, f, Over.comp_left, Over.homMk_left, ← Category.assoc, hl] using h
  obtain ⟨z, ⟨hz, hzb⟩, huniq⟩ :=
    existsUnique_mulBy_lift G B t I hI n hn x y (div_mem_infinitesimalPoints_iff.2 hx.symm)
  have hi : AlgebraicGeometry.IsFirstOrderThickening i :=
    AlgebraicGeometry.IsFirstOrderThickening.SpecMap_quotient_mk hI
  have hza : i ≫ z.left = a ≫ u := by
    simpa only [j, i, x, Over.comp_left, Over.homMk_left, ← Category.assoc, hl]
      using congrArg Over.Hom.left (div_mem_infinitesimalPoints_iff.1 hz)
  -- The correction has the same reduction, so it still lands in the original chart.
  have hzu : Set.range z.left ⊆ Set.range u := by
    rw [← range_eq_range_of_surjective _ _ i rfl, hza, Scheme.Hom.comp_base, TopCat.coe_comp]
    exact Set.range_comp_subset_range _ _
  let z' := IsOpenImmersion.lift u z.left hzu
  have hz'u : z' ≫ u = z.left := IsOpenImmersion.lift_fac _ _ _
  refine ⟨z', ⟨(cancel_mono u).1 ?_, ?_⟩, ?_⟩
  · rwa [Category.assoc, hz'u]
  · rw [← Category.assoc, hz'u, ← Over.comp_left, hpow, hzb]
    simp only [y, Over.homMk_left]
  · rintro z₀ ⟨hz₀, hz₀f⟩
    let z₁ : Over.mk t ⟶ G.X := Over.homMk (z₀ ≫ u) (by
      rw [Category.assoc, ← Over.w f, reassoc_of% hz₀f]
      simp only [Over.mk_hom, t])
    have hz₁ : j ≫ z₁ = j ≫ x := Over.OverMorphism.ext (by
      simp only [z₁, j, i, x, Over.comp_left, Over.homMk_left, ← Category.assoc, hz₀, hl])
    have hz₁f : z₁ ^ n = y := by
      rw [← hpow]
      exact Over.OverMorphism.ext (by
        simpa only [z₁, y, f, Over.comp_left, Over.homMk_left, Category.assoc] using hz₀f)
    exact (cancel_mono u).1 ((congrArg Over.Hom.left
      (huniq z₁ ⟨div_mem_infinitesimalPoints_iff.2 hz₁, hz₁f⟩)).trans hz'u.symm)

/-- The multiplication-by-`n` endomorphism of a smooth commutative group scheme over a field
is étale when `n` is nonzero in the field. -/
public theorem etale_zpow_of_intCast_ne_zero (G : CommGrp (Over (Spec (.of K)))) [Smooth G.X.hom]
    {n : ℤ} (hn : (n : K) ≠ 0) : Etale ((𝟙 G.X ^ n : G.X ⟶ G.X).left) := by
  let f : G.X ⟶ G.X := 𝟙 G.X ^ n
  have : IsZariskiLocalAtSource (@Etale.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  refine IsZariskiLocalAtSource.of_openCover (P := @Etale.{u}) G.X.left.affineCover fun k ↦ ?_
  let u := G.X.left.affineCover.f k
  have hfp : LocallyOfFinitePresentation (f.left ≫ G.X.hom) := by
    rw [Over.w f]
    infer_instance
  have := locallyOfFinitePresentation_of_comp f.left G.X.hom
  have := formallyEtale_openImmersion_comp_zpow G u n hn
  exact AlgebraicGeometry.etale_of_formallyEtale (u ≫ f.left)

end Etale

end

end TauCeti.GroupScheme
