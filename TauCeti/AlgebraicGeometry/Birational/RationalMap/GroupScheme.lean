/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Birational.RationalMap.Hartogs
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.GroupScheme.Separated
import TauCeti.AlgebraicGeometry.Birational.RationalMap.ValuationRing
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Factorial
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Weil's extension theorem for rational maps into group schemes

Let `X` be a smooth, geometrically irreducible scheme over a field `K` and `G` a group scheme over
`K`, which is automatically separated. Weil's extension theorem says that the indeterminacy locus
of a `K`-rational map `f : X ⤏ G` has pure codimension one: if `f` is defined at every
codimension-one point of `X`, then it is defined everywhere. Since the local rings of `X` at
codimension-one points are discrete valuation rings, it follows that every `K`-rational map from
`X` into a proper group scheme, such as an abelian variety, is a morphism.

## Main results

In the namespace `AlgebraicGeometry.Scheme`:

* `RationalMap.mem_domain_of_forall_codimensionOnePoint_of_grpObj`: **Weil's extension theorem**,
  a `K`-rational map `f : X ⤏ G` is defined at a point as soon as it is defined at every
  codimension-one generization of that point;
* `RationalMap.exists_codimensionOnePoint_specializes_notMem_domain_of_grpObj`: equivalently, the
  indeterminacy locus of `f` has pure codimension one;
* `RationalMap.domain_eq_top_of_forall_codimensionOnePoint_of_grpObj`: a rational map defined at
  every codimension-one point is defined everywhere;
* `RationalMap.domain_eq_top_of_grpObj`: a `K`-rational map from `X` into a proper group scheme
  over `K` is defined everywhere.

## Implementation notes

We follow the proof of Artin and of Bosch–Lütkebohmert–Raynaud. Let `f'` be the canonical
representative of `f` on its domain `U`, and consider the difference map
`Φ(y, y') = f'(y) f'(y')⁻¹` on `U ×_K U ⊆ X ×_K X`, built from the group structure on morphisms
into `G` over `Spec K`. Then:

* *descent*: if a partial map equivalent to `Φ` is defined at a diagonal point `(x, x)`, then
  `f` is defined at `x`. The relation `f(y) = Φ(y, y') f(y')` defines `f` on the image of
  `dom Φ ∩ pr₂⁻¹ U` under the first projection; this projection is a smooth surjection onto its
  image, hence an effective epimorphism, along which the right-hand side descends;
* `Φ` maps the diagonal of `U` to the unit of `G`, so near the diagonal it is a rational map into
  an affine open `W` of `G`. By Hartogs' principle on the regular scheme `X ×_K X`, if it is not
  defined at `(x, x)` it is not defined at a codimension-one generization `z` of `(x, x)`;
* `z` does not specialize to the diagonal of the generic point, where `Φ` is defined, so the
  prime divisor `closure {z}` pulls back along the diagonal to a divisor through `x`, whose
  components have codimension one by Krull's principal ideal theorem
  (`Scheme.Hom.exists_codimensionOnePoint_specializes_map_of_specializes`). At such a component
  `w`, `f` is defined by hypothesis, so `Φ` is defined at `(w, w)` and hence at `z`, a
  contradiction.

## References

* J. S. Milne, *Abelian Varieties* (2008), Lemma 3.3 (pure codimension one for rational maps
  into group varieties), and Theorem 3.1 with Lemma 3.2 (rational maps into abelian varieties
  are morphisms).
* M. Artin, *Néron models*, in *Arithmetic Geometry* (G. Cornell, J. H. Silverman, eds.),
  Springer (1986), Proposition 1.3.
* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer (1990), Section 4.4,
  Theorem 1.
-/

public section

noncomputable section

open CategoryTheory Limits MonObj
open TauCeti.AlgebraicGeometry (CodimensionOnePoint IsRegular)

universe u

namespace AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] {X : Scheme.{u}} (sX : X ⟶ Spec (.of K))
  {G : Over (Spec (.of K))} [GrpObj G]

namespace PartialMap

variable (f : X.PartialMap G.left) [f.IsOver sX G.hom]

/-- The open `f.domain ×_K f.domain` of `X ×_K X`. -/
private abbrev divDomain : (pullback sX sX).Opens :=
  pullback.fst sX sX ⁻¹ᵁ f.domain ⊓ pullback.snd sX sX ⁻¹ᵁ f.domain

/-- The two coordinates of `f` on `f.domain ×_K f.domain`, as morphisms over `Spec K`. -/
private abbrev divFst :
    Over.mk ((divDomain sX f).ι ≫ pullback.fst sX sX ≫ sX) ⟶ G :=
  Over.homMk ((pullback.fst sX sX).resLE f.domain (divDomain sX f) inf_le_left ≫ f.hom) <| by
    simp [f.over sX G.hom, Scheme.Hom.resLE_comp_ι_assoc]

private abbrev divSnd :
    Over.mk ((divDomain sX f).ι ≫ pullback.fst sX sX ≫ sX) ⟶ G :=
  Over.homMk ((pullback.snd sX sX).resLE f.domain (divDomain sX f) inf_le_right ≫ f.hom) <| by
    simp [f.over sX G.hom, Scheme.Hom.resLE_comp_ι_assoc, pullback.condition]

private lemma fst_diagonal_apply (x : X) : pullback.fst sX sX (pullback.diagonal sX x) = x := by
  rw [← Scheme.Hom.comp_apply, pullback.diagonal_fst]; rfl

private lemma snd_diagonal_apply (x : X) : pullback.snd sX sX (pullback.diagonal sX x) = x := by
  rw [← Scheme.Hom.comp_apply, pullback.diagonal_snd]; rfl

/-- The difference `(x, y) ↦ f(x) f(y)⁻¹` on `f.domain ×_K f.domain`, over `Spec K`. -/
private abbrev divOver :
    Over.mk ((divDomain sX f).ι ≫ pullback.fst sX sX ≫ sX) ⟶ G :=
  divFst sX f / divSnd sX f

omit [GrpObj G] [f.IsOver sX G.hom] in
private lemma diagonal_mem_divDomain {x : X} (hx : x ∈ f.domain) :
    pullback.diagonal sX x ∈ divDomain sX f :=
  ⟨by simpa [fst_diagonal_apply] using hx, by simpa [snd_diagonal_apply] using hx⟩

/-- The difference partial map `(x, y) ↦ f(x) f(y)⁻¹` on `X ×_K X`. -/
private def divPartialMap [IrreducibleSpace ↥(pullback sX sX)] :
    (pullback sX sX).PartialMap G.left where
  domain := divDomain sX f
  dense_domain := by
    have : Nonempty X := ⟨pullback.fst sX sX (Nonempty.some inferInstance)⟩
    exact (divDomain sX f).isOpen.dense
      ⟨_, diagonal_mem_divDomain sX f (f.dense_domain.nonempty.choose_spec)⟩
  hom := (divOver sX f).left

private instance [IrreducibleSpace ↥(pullback sX sX)] :
    (divPartialMap sX f).IsOver (pullback.fst sX sX ≫ sX) G.hom :=
  ⟨Over.w (divOver sX f)⟩

/-- The restriction of the diagonal `X ⟶ X ×_K X` to `f.domain ⟶ f.domain ×_K f.domain`. -/
private abbrev diagonalRes : f.domain.toScheme ⟶ (divDomain sX f).toScheme :=
  (pullback.diagonal sX).resLE (divDomain sX f) f.domain fun _ hx ↦ diagonal_mem_divDomain sX f hx

omit [GrpObj G] [f.IsOver sX G.hom] in
@[reassoc]
private lemma diagonalRes_ι :
    diagonalRes sX f ≫ (divDomain sX f).ι = f.domain.ι ≫ pullback.diagonal sX :=
  Scheme.Hom.resLE_comp_ι _ _

omit [GrpObj G] [f.IsOver sX G.hom] in
private lemma diagonalRes_resLE_fst :
    diagonalRes sX f ≫ (pullback.fst sX sX).resLE f.domain (divDomain sX f) inf_le_left = 𝟙 _ := by
  rw [← cancel_mono f.domain.ι]
  simp [Scheme.Hom.resLE_comp_ι, diagonalRes_ι_assoc]

omit [GrpObj G] [f.IsOver sX G.hom] in
private lemma diagonalRes_resLE_snd :
    diagonalRes sX f ≫ (pullback.snd sX sX).resLE f.domain (divDomain sX f) inf_le_right =
      𝟙 _ := by
  rw [← cancel_mono f.domain.ι]
  simp [Scheme.Hom.resLE_comp_ι, diagonalRes_ι_assoc]

/-- On the diagonal, the difference `f(x) f(x)⁻¹` is the unit section. -/
private lemma diagonalRes_divOver_left :
    diagonalRes sX f ≫ (divOver sX f).left = f.domain.ι ≫ sX ≫ η[G].left := by
  let Δ : Over.mk (f.domain.ι ≫ sX) ⟶ Over.mk ((divDomain sX f).ι ≫ pullback.fst sX sX ≫ sX) :=
    Over.homMk (diagonalRes sX f) (by simp [diagonalRes_ι_assoc])
  have h : Δ ≫ divFst sX f = Δ ≫ divSnd sX f := by
    ext1
    simp only [Δ, Over.comp_left, Over.homMk_left, ← Category.assoc, diagonalRes_resLE_fst,
      diagonalRes_resLE_snd]
  have h1 : Δ ≫ divOver sX f = 1 := by
    rw [divOver, GrpObj.comp_div, h, div_self']
  have := congrArg CommaMorphism.left h1
  simpa [Δ, Hom.one_def] using this

private lemma divPartialMap_hom [IrreducibleSpace ↥(pullback sX sX)] :
    (divPartialMap sX f).hom = (divOver sX f).left := rfl

private lemma divPartialMap_domain [IrreducibleSpace ↥(pullback sX sX)] :
    (divPartialMap sX f).domain = divDomain sX f := rfl

/-- The difference map sends every diagonal point `(u, u)` to the unit of `G`, the image of the
point of `Spec K` under the unit section. -/
private lemma divPartialMap_hom_diagonalRes [IrreducibleSpace ↥(pullback sX sX)]
    (u : f.domain.toScheme) (x : X) :
    (divPartialMap sX f).hom (diagonalRes sX f u) = (η[G]).left (sX x) := by
  have h : (diagonalRes sX f ≫ (divOver sX f).left) u = (f.domain.ι ≫ sX ≫ (η[G]).left) u := by
    rw [diagonalRes_divOver_left]
  rwa [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
    Subsingleton.elim (sX _) (sX x)] at h

section Corestrict

variable {P Y : Scheme.{u}} [IrreducibleSpace P] (Φ : P.PartialMap Y) (W : Y.Opens)

/-- The corestriction of a partial map `Φ` to an open `W` of the target, defined on the inverse
image of `W`; the point `p` witnesses that this inverse image is nonempty. -/
private def corestrict {p : Φ.domain.toScheme} (hp : Φ.hom p ∈ W) : P.PartialMap W where
  domain := Φ.domain.ι ''ᵁ (Φ.hom ⁻¹ᵁ W)
  dense_domain := (Φ.domain.ι ''ᵁ (Φ.hom ⁻¹ᵁ W)).isOpen.dense
    ⟨Φ.domain.ι p, Φ.domain.ι.apply_mem_image_iff.mpr hp⟩
  hom := (Φ.domain.ι.isoImage _).inv ≫ Φ.hom ∣_ W

private lemma mem_corestrict_domain {p : Φ.domain.toScheme} (hp : Φ.hom p ∈ W)
    {q : Φ.domain.toScheme} (hq : Φ.hom q ∈ W) : Φ.domain.ι q ∈ (corestrict Φ W hp).domain :=
  Φ.domain.ι.apply_mem_image_iff.mpr hq

private lemma toRationalMap_corestrict_compHom {p : Φ.domain.toScheme} (hp : Φ.hom p ∈ W) :
    (corestrict Φ W hp).toRationalMap.compHom W.ι = Φ.toRationalMap := by
  rw [← RationalMap.compHom_toRationalMap, toRationalMap_eq_iff]
  refine ⟨(corestrict Φ W hp).domain, (corestrict Φ W hp).dense_domain, le_rfl,
    Scheme.Opens.ι_image_le _ _, ?_⟩
  change P.homOfLE le_rfl ≫ ((Φ.domain.ι.isoImage _).inv ≫ Φ.hom ∣_ W) ≫ W.ι =
    P.homOfLE _ ≫ Φ.hom
  rw [Scheme.homOfLE_rfl, Category.id_comp, Category.assoc, morphismRestrict_ι,
    Scheme.Opens.isoImage_ι_inv_ι_assoc]

/-- The corestriction of the difference map to an open `W` of `G` is defined at every diagonal
point `(u, u)` that the difference map sends into `W`. -/
private lemma diagonal_mem_corestrict_domain [IrreducibleSpace ↥(pullback sX sX)] {W : G.left.Opens}
    {p : (divPartialMap sX f).domain.toScheme} (hp : (divPartialMap sX f).hom p ∈ W)
    (u : f.domain.toScheme) (hu : (divPartialMap sX f).hom (diagonalRes sX f u) ∈ W) :
    pullback.diagonal sX (f.domain.ι u) ∈ (corestrict (divPartialMap sX f) W hp).domain := by
  have h : (diagonalRes sX f ≫ (divDomain sX f).ι) u = (f.domain.ι ≫ pullback.diagonal sX) u := by
    rw [diagonalRes_ι]
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
  exact h ▸ mem_corestrict_domain _ W hp hu

end Corestrict

section Descent

variable [IsReduced (pullback sX sX)] [IrreducibleSpace ↥(pullback sX sX)]
  (g : (pullback sX sX).PartialMap G.left) [g.IsOver (pullback.fst sX sX ≫ sX) G.hom]

/-- The open `dom g ∩ pr₂⁻¹(dom f)` of `X ×_K X`, on which `(x, y) ↦ g(x, y) f(y)` is defined. -/
private abbrev descDomain : (pullback sX sX).Opens :=
  g.domain ⊓ pullback.snd sX sX ⁻¹ᵁ f.domain

/-- The morphism `(x, y) ↦ g(x, y) f(y)` on `dom g ∩ pr₂⁻¹(dom f)`. When `g` is the difference
map of `f`, this is `(x, y) ↦ f(x)` wherever both sides are defined. -/
private abbrev descHom : Over.mk ((descDomain sX f g).ι ≫ pullback.fst sX sX ≫ sX) ⟶ G :=
  Over.homMk ((pullback sX sX).homOfLE inf_le_left ≫ g.hom)
      (by simp [g.over (pullback.fst sX sX ≫ sX) G.hom]) *
    Over.homMk ((pullback.snd sX sX).resLE f.domain (descDomain sX f g) inf_le_right ≫ f.hom)
      (by simp [f.over sX G.hom, Scheme.Hom.resLE_comp_ι_assoc, pullback.condition])

/-- A partial map `g` equivalent to the difference map of `f` agrees with it on
`dom g ∩ (dom f ×_K dom f)`. -/
private lemma homOfLE_comp_eq_of_equiv (hg : g.equiv (divPartialMap sX f)) :
    (pullback sX sX).homOfLE (inf_le_left : g.domain ⊓ divDomain sX f ≤ _) ≫ g.hom =
      (pullback sX sX).homOfLE inf_le_right ≫ (divOver sX f).left := by
  have := (equiv_iff_of_isSeparated_of_le (pullback.fst sX sX ≫ sX) G.hom
    (W := g.domain ⊓ divDomain sX f)
    (g.dense_domain.inter_of_isOpen_left (divPartialMap sX f).dense_domain g.domain.isOpen)
    inf_le_left inf_le_right).mp hg
  exact this

/-- If `g` agrees with the difference map of `f`, then `(x, y) ↦ g(x, y) f(y)` is `f(x)` at every
point where `f(x)` is defined. -/
private lemma comp_descHom_left (hg : g.equiv (divPartialMap sX f)) {Z : Scheme.{u}}
    (h : Z ⟶ (descDomain sX f g).toScheme) (v : Z ⟶ f.domain.toScheme)
    (hv : v ≫ f.domain.ι = h ≫ (descDomain sX f g).ι ≫ pullback.fst sX sX) :
    h ≫ (descHom sX f g).left = v ≫ f.hom := by
  have hgΦ := homOfLE_comp_eq_of_equiv sX f g hg
  -- The morphism `h` lands in `dom g ∩ (dom f ×_K dom f)`.
  have hrange : Set.range (h ≫ (descDomain sX f g).ι) ⊆
      Set.range (g.domain ⊓ divDomain sX f).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    have hz := (h z).property
    refine ⟨hz.1, ?_, hz.2⟩
    have := congrArg (fun φ ↦ φ z) hv
    simp only [Scheme.Hom.comp_apply] at this
    rw [Scheme.Hom.comp_apply, SetLike.mem_coe, Scheme.Hom.mem_preimage, ← this]
    exact (v z).property
  set h' := IsOpenImmersion.lift _ _ hrange
  have hh' : h' ≫ (g.domain ⊓ divDomain sX f).ι = h ≫ (descDomain sX f g).ι :=
    IsOpenImmersion.lift_fac _ _ _
  -- Compute in the group of morphisms `Z ⟶ G` over `Spec K`.
  let T := Over.mk (h ≫ (descDomain sX f g).ι ≫ pullback.fst sX sX ≫ sX)
  let H : T ⟶ Over.mk ((descDomain sX f g).ι ≫ pullback.fst sX sX ≫ sX) := Over.homMk h rfl
  let H' : T ⟶ Over.mk ((divDomain sX f).ι ≫ pullback.fst sX sX ≫ sX) :=
    Over.homMk (h' ≫ (pullback sX sX).homOfLE inf_le_right) (by simp [T, reassoc_of% hh'])
  let A : T ⟶ G := Over.homMk (v ≫ f.hom) (by simp [T, f.over sX G.hom, reassoc_of% hv])
  have h₁ : H' ≫ divFst sX f = A := by
    ext1
    simp only [H', A, Over.comp_left, Over.homMk_left, ← Category.assoc]
    congr 1
    rw [← cancel_mono f.domain.ι]
    simp [Scheme.Hom.resLE_comp_ι, reassoc_of% hh', hv]
  have h₂ : H' ≫ divSnd sX f = H ≫ Over.homMk
      ((pullback.snd sX sX).resLE f.domain (descDomain sX f g) inf_le_right ≫ f.hom)
      (by simp [f.over sX G.hom, Scheme.Hom.resLE_comp_ι_assoc, pullback.condition]) := by
    ext1
    simp only [H', H, Over.comp_left, Over.homMk_left, ← Category.assoc]
    congr 1
    rw [← cancel_mono f.domain.ι]
    simp [Scheme.Hom.resLE_comp_ι, reassoc_of% hh']
  have h₃ : H ≫ Over.homMk ((pullback sX sX).homOfLE inf_le_left ≫ g.hom)
      (by simp [g.over (pullback.fst sX sX ≫ sX) G.hom]) = H' ≫ divOver sX f := by
    ext1
    have : h ≫ (pullback sX sX).homOfLE (inf_le_left : descDomain sX f g ≤ g.domain) =
        h' ≫ (pullback sX sX).homOfLE inf_le_left := by
      rw [← cancel_mono g.domain.ι]
      simp [hh']
    simp only [H', H, Over.comp_left, Over.homMk_left, Category.assoc, reassoc_of% this, hgΦ]
  have key : H ≫ descHom sX f g = A := by
    rw [MonObj.comp_mul, h₃, divOver, GrpObj.comp_div, h₁, h₂, div_mul_cancel]
  simpa [H, A] using congrArg CommaMorphism.left key

variable [Smooth sX]

/-- The image of `dom g ∩ pr₂⁻¹(dom f)` under the first projection, an open of `X`. -/
private def descImage : X.Opens :=
  ⟨Set.range ((descDomain sX f g).ι ≫ pullback.fst sX sX),
    ((descDomain sX f g).ι ≫ pullback.fst sX sX).isOpenMap.isOpen_range⟩

omit [GrpObj G] [f.IsOver sX G.hom] [IsReduced (pullback sX sX)]
  [IrreducibleSpace ↥(pullback sX sX)] [g.IsOver (pullback.fst sX sX ≫ sX) G.hom] [Smooth sX] in
private lemma top_le_preimage_descImage :
    ⊤ ≤ ((descDomain sX f g).ι ≫ pullback.fst sX sX) ⁻¹ᵁ descImage sX f g :=
  fun d _ ↦ ⟨d, rfl⟩

/-- The first projection `dom g ∩ pr₂⁻¹(dom f) ⟶ descImage`, a smooth surjection. -/
private def descMap : (descDomain sX f g).toScheme ⟶ (descImage sX f g).toScheme :=
  (descDomain sX f g).toScheme.topIso.inv ≫
    ((descDomain sX f g).ι ≫ pullback.fst sX sX).resLE (descImage sX f g) ⊤
      (top_le_preimage_descImage sX f g)

omit [GrpObj G] [f.IsOver sX G.hom] [IsReduced (pullback sX sX)]
  [IrreducibleSpace ↥(pullback sX sX)] [g.IsOver (pullback.fst sX sX ≫ sX) G.hom] [Smooth sX] in
@[reassoc]
private lemma descMap_ι :
    descMap sX f g ≫ (descImage sX f g).ι = (descDomain sX f g).ι ≫ pullback.fst sX sX := by
  rw [descMap, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc, ← Scheme.topIso_hom,
    Iso.inv_hom_id, Category.id_comp]

private instance : Smooth (descMap sX f g) := by
  rw [descMap]
  infer_instance

private instance : Surjective (descMap sX f g) := by
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨d, hd⟩ := y.property
  refine ⟨d, (descImage sX f g).ι.isOpenEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, descMap_ι, hd]
  rfl

/-- The morphism `descHom` is constant on the fibres of `descMap`: its two pullbacks to the kernel
pair of `descMap` agree. -/
private lemma descHom_kernelPair (hg : g.equiv (divPartialMap sX f)) :
    pullback.fst (descMap sX f g) (descMap sX f g) ≫ (descHom sX f g).left =
      pullback.snd (descMap sX f g) (descMap sX f g) ≫ (descHom sX f g).left := by
  set q := descMap sX f g
  have : IsRegular (pullback q q) :=
    IsRegular.of_smooth (pullback.fst q q ≫ q ≫ (descImage sX f g).ι ≫ sX)
  -- The dense open of the kernel pair lying over `dom f`.
  let O : (pullback q q).Opens := (pullback.fst q q ≫ q) ⁻¹ᵁ ((descImage sX f g).ι ⁻¹ᵁ f.domain)
  have : IsDominant O.ι := AlgebraicGeometry.Opens.isDominant_ι <|
    (f.dense_domain.preimage (descImage sX f g).ι.isOpenMap).preimage
      (pullback.fst q q ≫ q).isOpenMap
  let v : O.toScheme ⟶ f.domain.toScheme :=
    (pullback.fst q q ≫ q ≫ (descImage sX f g).ι).resLE f.domain O fun _ h ↦ h
  have hv : v ≫ f.domain.ι = O.ι ≫ pullback.fst q q ≫ q ≫ (descImage sX f g).ι :=
    Scheme.Hom.resLE_comp_ι _ _
  refine ext_of_isDominant_of_isSeparated G.hom ?_ O.ι ?_
  · have hw : (descHom sX f g).left ≫ G.hom = (descDomain sX f g).ι ≫ pullback.fst sX sX ≫ sX :=
      Over.w (descHom sX f g)
    simp only [Category.assoc, hw, ← descMap_ι_assoc, q, pullback.condition_assoc]
  · rw [← Category.assoc, comp_descHom_left sX f g hg _ v (by rw [hv, descMap_ι]; simp),
      ← Category.assoc, comp_descHom_left sX f g hg _ v
        (by rw [hv, pullback.condition_assoc, descMap_ι]; simp)]

private lemma descHom_eq_of_descMap_eq (hg : g.equiv (divPartialMap sX f)) {Z : Scheme.{u}}
    (g₁ g₂ : Z ⟶ (descDomain sX f g).toScheme) (h : g₁ ≫ descMap sX f g = g₂ ≫ descMap sX f g) :
    g₁ ≫ (descHom sX f g).left = g₂ ≫ (descHom sX f g).left := by
  rw [← pullback.lift_fst g₁ g₂ h, Category.assoc, descHom_kernelPair sX f g hg,
    pullback.lift_snd_assoc]

/-- The descent of `descHom` along the effective epimorphism `descMap`. -/
private def descExt (hg : g.equiv (divPartialMap sX f)) :
    (descImage sX f g).toScheme ⟶ G.left :=
  EffectiveEpi.desc (descMap sX f g) (descHom sX f g).left (descHom_eq_of_descMap_eq sX f g hg)

@[reassoc]
private lemma descMap_descExt (hg : g.equiv (divPartialMap sX f)) :
    descMap sX f g ≫ descExt sX f g hg = (descHom sX f g).left :=
  EffectiveEpi.fac _ _ (descHom_eq_of_descMap_eq sX f g hg)

variable [GeometricallyIrreducible sX]

omit [GrpObj G] [f.IsOver sX G.hom] [IsReduced (pullback sX sX)]
  [IrreducibleSpace ↥(pullback sX sX)] [g.IsOver (pullback.fst sX sX ≫ sX) G.hom] [Smooth sX] in
/-- If `g` is defined at `(x, x)`, then `x` lies in the image `descImage`: the fibre of the first
projection over `x` is irreducible, and it meets both `dom g` and `pr₂⁻¹(dom f)`. -/
private lemma mem_descImage {x : X} (hx : pullback.diagonal sX x ∈ g.domain) :
    x ∈ descImage sX f g := by
  have : Nonempty X := ⟨x⟩
  have hirr := (pullback.fst sX sX).isIrreducible_preimage (pullback.fst sX sX).isOpenMap
    (isIrreducible_singleton (x := x))
  obtain ⟨y, hy⟩ := f.dense_domain.nonempty
  obtain ⟨p, hp₁, hp₂⟩ :=
    Scheme.Pullback.exists_preimage_pullback x y (Subsingleton.elim (sX x) (sX y))
  obtain ⟨d, hd, hdg, hdf⟩ := hirr.2 g.domain (pullback.snd sX sX ⁻¹ᵁ f.domain) g.domain.isOpen
    (pullback.snd sX sX ⁻¹ᵁ f.domain).isOpen ⟨_, fst_diagonal_apply sX x, hx⟩
    ⟨p, hp₁, by rwa [SetLike.mem_coe, Scheme.Hom.mem_preimage, hp₂]⟩
  exact ⟨⟨d, hdg, hdf⟩, hd⟩

/-- **Descent.** If a partial map equivalent to the difference map `f(x) f(y)⁻¹` is defined at
`(x, x)`, then the rational map of `f` is defined at `x`. -/
private lemma mem_domain_of_diagonal_mem (hg : g.equiv (divPartialMap sX f)) {x : X}
    (hx : pullback.diagonal sX x ∈ g.domain) : x ∈ f.toRationalMap.domain := by
  have : IrreducibleSpace X := GeometricallyIrreducible.irreducibleSpace_of_subsingleton sX
  have : IsRegular X := IsRegular.of_smooth sX
  have hxD := mem_descImage sX f g hx
  let f₁ : X.PartialMap G.left :=
    ⟨descImage sX f g, (descImage sX f g).isOpen.dense ⟨x, hxD⟩, descExt sX f g hg⟩
  have : f₁.IsOver sX G.hom := by
    refine ⟨?_⟩
    rw [← cancel_epi (descMap sX f g)]
    have hw : (descHom sX f g).left ≫ G.hom =
        (descDomain sX f g).ι ≫ pullback.fst sX sX ≫ sX := Over.w (descHom sX f g)
    simp [f₁, descMap_descExt_assoc, descMap_ι_assoc, hw]
  refine RationalMap.mem_domain.mpr ⟨f₁, hxD, toRationalMap_eq_iff.mpr ?_⟩
  -- Compare `f₁` and `f` on `W = descImage ∩ dom f`, after pulling back along `descMap`.
  let W := descImage sX f g ⊓ f.domain
  have hW : Dense (W : Set X) :=
    f₁.dense_domain.inter_of_isOpen_left f.dense_domain (descImage sX f g).isOpen
  refine (equiv_iff_of_isSeparated_of_le sX G.hom (f := f₁) hW inf_le_left inf_le_right).mpr ?_
  simp only [restrict_hom]
  let Q : (descDomain sX f g).toScheme.Opens := ((descDomain sX f g).ι ≫ pullback.fst sX sX) ⁻¹ᵁ W
  let ρ : Q.toScheme ⟶ W.toScheme := ((descDomain sX f g).ι ≫ pullback.fst sX sX).resLE W Q le_rfl
  have hρ : ρ ≫ W.ι = Q.ι ≫ (descDomain sX f g).ι ≫ pullback.fst sX sX :=
    Scheme.Hom.resLE_comp_ι _ _
  have : Surjective ρ := by
    refine ⟨fun w ↦ ?_⟩
    have hw : W.ι w ∈ W := w.property
    obtain ⟨d, hd⟩ := hw.1
    have hdQ : d ∈ Q := show _ ∈ W from hd ▸ hw
    refine ⟨⟨d, hdQ⟩, W.ι.isOpenEmbedding.injective ?_⟩
    have := congrArg (fun φ : Q.toScheme ⟶ X ↦ φ ⟨d, hdQ⟩) hρ
    exact this.trans hd
  refine ext_of_isDominant_of_isSeparated G.hom ?_ ρ ?_
  · simp only [Category.assoc, f.over sX G.hom, f₁.over sX G.hom]
    simp [f₁]
  · have h₁ : ρ ≫ X.homOfLE (inf_le_left : W ≤ descImage sX f g) = Q.ι ≫ descMap sX f g := by
      rw [← cancel_mono (descImage sX f g).ι]
      simp [hρ, descMap_ι]
    have h₂ := comp_descHom_left sX f g hg Q.ι (ρ ≫ X.homOfLE (inf_le_right : W ≤ f.domain))
      (by simp [hρ])
    simp only [f₁, ← Category.assoc] at h₂ ⊢
    rw [h₁, Category.assoc, descMap_descExt, h₂]

end Descent

end PartialMap

section Weil

/-- A group scheme over a field is separated. -/
private lemma isSeparated_left : G.left.IsSeparated :=
  ⟨by rw [show terminal.from G.left = G.hom ≫ terminal.from _ from terminal.hom_ext _ _]
      infer_instance⟩

variable [Smooth sX] [GeometricallyIrreducible sX]

/-- **Weil's extension theorem.** Let `X` be smooth and geometrically irreducible over a field `K`
and `G` a group scheme over `K`. A `K`-rational map `f : X ⤏ G` is defined at a point
`x` as soon as it is defined at every codimension-one generization of `x`.

Following Artin, the difference map `Φ(y, y') = f(y) f(y')⁻¹` on `X ×_K X` is defined at
`(x, x)` exactly when `f` is defined at `x`; near the unit of `G` it is a rational map into an
affine scheme, whose indeterminacy locus on the regular scheme `X ×_K X` has pure codimension one
by Hartogs' principle, and a codimension-one component of it through `(x, x)` meets the diagonal
in a codimension-one point of `X` by Krull's principal ideal theorem. -/
theorem RationalMap.mem_domain_of_forall_codimensionOnePoint_of_grpObj (f : X ⤏ G.left)
    [f.IsOver sX G.hom] {x : X}
    (hf : ∀ y : CodimensionOnePoint X, (y : X) ⤳ x → (y : X) ∈ f.domain) : x ∈ f.domain := by
  by_contra hx
  have : IrreducibleSpace X := GeometricallyIrreducible.irreducibleSpace_of_subsingleton sX
  have : IsRegular X := IsRegular.of_smooth sX
  have : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  have : IsRegular (pullback sX sX) := IsRegular.of_smooth (pullback.fst sX sX ≫ sX)
  have : IsIntegral (pullback sX sX) := isIntegral_of_irreducibleSpace_of_isReduced _
  have := isSeparated_left (G := G)
  -- The difference map `Φ` of the canonical representative `f'` of `f`.
  let f' := f.toPartialMap
  let Φ := PartialMap.divPartialMap sX f'
  -- An affine open `W` of `G` around the unit; `Φ` maps the diagonal of `dom f` to the unit.
  obtain ⟨_, ⟨W, hW, rfl⟩, heW, -⟩ := G.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ ((η[G]).left (sX x))) isOpen_univ
  have : IsAffine W := hW
  have hΔW (u : f'.domain.toScheme) : Φ.hom (PartialMap.diagonalRes sX f' u) ∈ W :=
    (PartialMap.divPartialMap_hom_diagonalRes sX f' u x) ▸ heW
  obtain ⟨u₀, hu₀⟩ : genericPoint X ∈ Set.range f'.domain.ι := by
    rw [Scheme.Opens.range_ι]
    exact f'.genericPoint_mem_domain
  -- The corestriction `Ψ` of `Φ` to `W` is defined on the diagonal of `dom f`.
  let Ψ := PartialMap.corestrict Φ W (hΔW u₀)
  have hΨ (u : f'.domain.toScheme) :
      pullback.diagonal sX (f'.domain.ι u) ∈ Ψ.toRationalMap.domain :=
    Ψ.le_domain_toRationalMap (PartialMap.diagonal_mem_corestrict_domain sX f' _ u (hΔW u))
  -- By descent, `Ψ` is not defined at `(x, x)`.
  have hxΨ : pullback.diagonal sX x ∉ Ψ.toRationalMap.domain := by
    intro h
    obtain ⟨ψ, hψ, hψΨ⟩ := RationalMap.mem_domain.mp h
    have hg : (ψ.compHom (Scheme.Opens.ι W)).toRationalMap = Φ.toRationalMap := by
      rw [RationalMap.compHom_toRationalMap, hψΨ]
      exact PartialMap.toRationalMap_corestrict_compHom Φ W _
    have : (ψ.compHom (Scheme.Opens.ι W)).IsOver (pullback.fst sX sX ≫ sX) G.hom :=
      PartialMap.isOver_toRationalMap_iff_of_isSeparated.mp (by rw [hg]; infer_instance)
    refine hx ?_
    simpa [f'] using PartialMap.mem_domain_of_diagonal_mem sX f' (ψ.compHom (Scheme.Opens.ι W))
      (PartialMap.toRationalMap_eq_iff.mp hg) hψ
  -- Hartogs: `Ψ` is undefined at a codimension-one generization `z` of `(x, x)`.
  obtain ⟨z, hzx, hzΨ⟩ := Ψ.toRationalMap.exists_codimensionOnePoint_specializes_notMem_domain
    (U := ⊤) trivial (fun _ _ ↦ inferInstance) hxΨ
  have hzgen : ¬ z.val ⤳ pullback.diagonal sX (genericPoint X) := fun h ↦
    hzΨ (h.mem_open Ψ.toRationalMap.domain.isOpen (hu₀ ▸ hΨ u₀))
  -- Krull: `closure {z}` meets the diagonal in a codimension-one point `w` of `X`.
  obtain ⟨w, hwx, hzw⟩ :=
    (pullback.diagonal sX).exists_codimensionOnePoint_specializes_map_of_specializes z hzx hzgen
  obtain ⟨u, hu⟩ : w.val ∈ Set.range f'.domain.ι := by
    rw [Scheme.Opens.range_ι, SetLike.mem_coe, f.toPartialMap_domain]
    exact hf w hwx
  exact hzΨ (hzw.mem_open Ψ.toRationalMap.domain.isOpen (hu ▸ hΨ u))

/-- **The indeterminacy locus of a rational map into a group scheme has pure codimension one.**
Let `X` be smooth and geometrically irreducible over a field `K` and `G` a group scheme over `K`.
If a `K`-rational map `f : X ⤏ G` is not defined at `x`, then it is not defined at some
codimension-one generization of `x`. -/
theorem RationalMap.exists_codimensionOnePoint_specializes_notMem_domain_of_grpObj
    (f : X ⤏ G.left) [f.IsOver sX G.hom] {x : X} (hx : x ∉ f.domain) :
    ∃ y : CodimensionOnePoint X, (y : X) ⤳ x ∧ (y : X) ∉ f.domain := by
  by_contra! h
  exact hx (mem_domain_of_forall_codimensionOnePoint_of_grpObj sX f h)

/-- A `K`-rational map from a smooth geometrically irreducible `K`-scheme into a group scheme over
`K` which is defined at every codimension-one point is defined everywhere. -/
theorem RationalMap.domain_eq_top_of_forall_codimensionOnePoint_of_grpObj (f : X ⤏ G.left)
    [f.IsOver sX G.hom] (hf : ∀ y : CodimensionOnePoint X, (y : X) ∈ f.domain) : f.domain = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ mem_domain_of_forall_codimensionOnePoint_of_grpObj sX f fun y _ ↦ hf y

/-- **Rational maps into proper group schemes are morphisms.** Let `X` be smooth and geometrically
irreducible over a field `K` and `G` a proper group scheme over `K`, for instance an abelian
variety. Then every `K`-rational map `f : X ⤏ G` is defined everywhere: by the valuative criterion
it is defined at the codimension-one points of `X`, whose local rings are discrete valuation
rings. -/
theorem RationalMap.domain_eq_top_of_grpObj [UniversallyClosed G.hom] [LocallyOfFiniteType G.hom]
    (f : X ⤏ G.left) [f.IsOver sX G.hom] : f.domain = ⊤ := by
  have : IrreducibleSpace X := GeometricallyIrreducible.irreducibleSpace_of_subsingleton sX
  have : IsRegular X := IsRegular.of_smooth sX
  have : IsIntegral X := isIntegral_of_irreducibleSpace_of_isReduced X
  refine domain_eq_top_of_forall_codimensionOnePoint_of_grpObj sX f fun y ↦ ?_
  obtain ⟨g, hg, rfl⟩ := f.exists_partialMap_over sX G.hom
  have hφ : g.fromFunctionField ≫ G.hom = X.fromSpecStalk _ ≫ sX := by
    rw [PartialMap.fromFunctionField, PartialMap.fromSpecStalkOfMem, Category.assoc,
      g.over sX G.hom, Opens.fromSpecStalkOfMem_ι_assoc]
  obtain ⟨g', hy, -, hff⟩ := exists_partialMap_of_valuationRing sX G.hom _ hφ (y : X)
  exact RationalMap.mem_domain.mpr ⟨g', hy, RationalMap.eq_of_fromFunctionField_eq _ _ <| by
    rw [fromFunctionField_toRationalMap, fromFunctionField_toRationalMap, hff]⟩

end Weil

end AlgebraicGeometry.Scheme
