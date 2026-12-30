/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.Twisted.Sections
import TauCeti.AlgebraicGeometry.Morphisms.Affine.TargetLocal
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Relatively ample line bundles

Let `f : X ⟶ S` be a morphism of schemes. A line-bundle class `a` on `X` is *relatively ample*
for `f`, or `f`-ample, if for every affine open `V` of `S` its restriction to the open subscheme
`f⁻¹ V` of `X` is ample. This is the positivity notion for families: a prestable family of
marked nodal curves, with its sections disjoint and in the smooth locus, is stable exactly when its
log-dualizing sheaf `ω(Σsᵢ)` is relatively ample; and a relatively ample line bundle gives an open
immersion of `X` into the relative `Proj` over `S` of its section algebra.

Ampleness of the restrictions forces the preimages of affine opens to be quasi-compact and
separated, so a morphism with a relatively ample line bundle is quasi-compact
(`LineBundleClass.IsRelativelyAmple.quasiCompact`) and separated
(`LineBundleClass.IsRelativelyAmple.isSeparated`), in particular quasi-separated
(`LineBundleClass.IsRelativelyAmple.quasiSeparated`). For this reason the quasi-compactness of
`f`, which is part of the usual statement of the definition, is not imposed separately.

The preimage of an affine open under an affine morphism is affine, and every line bundle on an
affine scheme is ample, so every line-bundle class is relatively ample for an affine morphism
(`LineBundleClass.isRelativelyAmple_of_isAffineHom`). The trivial class is relatively ample
exactly when the preimages of affine opens are quasi-affine, that is, when `f` is quasi-affine
(`LineBundleClass.isRelativelyAmple_one_iff`). More generally, relative ampleness is preserved by
pullback along an affine morphism `X' ⟶ X`, for instance a closed immersion
(`LineBundleClass.IsRelativelyAmple.pullback`): over an affine open `V` of the base, the preimage
of `V` in `X'` maps to the preimage of `V` in `X` by an affine morphism, and ampleness is preserved
by affine pullback. Over a base with affine diagonal, such as a separated
one, the inclusions of preimages of affine opens are affine morphisms, so an ample class is
relatively ample; over a quasi-affine base, for instance an affine one, the two notions agree
(`LineBundleClass.isRelativelyAmple_iff_isAmple`), since the affine basic opens of global functions
cover such a base.

Although the definition quantifies over all affine opens of the base, relative ampleness may be
tested on a single affine open cover
(`LineBundleClass.isRelativelyAmple_iff_of_iSup_eq_top_of_isAffineOpen`): an affine open `W` of `S`
is covered by finitely many of its basic opens that are also basic opens of members of the cover,
so `f⁻¹ W` is covered by the basic opens of finitely many pulled-back functions on each of which the
class is ample, and ampleness glues along such covers
(`LineBundleClass.IsAmple.of_iSup_basicOpen_eq_top`). Hence relative ampleness is local on the base
(`LineBundleClass.isRelativelyAmple_iff_of_iSup_eq_top`), and it is stable under arbitrary base
change (`LineBundleClass.IsRelativelyAmple.of_isPullback`): over affine opens `W ⊆ g⁻¹ V` the
preimage of `W` is the base change of `f⁻¹ V ⟶ V` along a morphism of affine schemes, which maps to
`f⁻¹ V` by an affine morphism.

Relative ampleness behaves well under composition of morphisms. If `g : S ⟶ T` is quasi-affine,
for instance affine, then a class relatively ample for `f` is relatively ample for `f ≫ g`
(`LineBundleClass.IsRelativelyAmple.comp_of_isQuasiAffine`): over an affine open of `T` the base
of the restriction of `f` is quasi-affine. Conversely, relative ampleness for `f ≫ g` descends to
`f` when `g` has affine diagonal, for instance when it is separated
(`LineBundleClass.IsRelativelyAmple.of_comp`). For two relatively ample
classes, `a` for `f : X ⟶ S` and `b` for `g : S ⟶ T` with `T` quasi-compact, the class
`a * f^*b ^ n` is relatively ample for `f ≫ g` for all large `n`
(`LineBundleClass.IsRelativelyAmple.eventually_isRelativelyAmple_comp_mul_pullback_pow`, Stacks
Tag 0C4K): over each of finitely many affine opens of `T` this is the absolute statement
`LineBundleClass.IsRelativelyAmple.eventually_isAmple_mul_pullback_pow`.

## Main definitions

* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple f a`: the line-bundle class `a` on
  `X` is relatively ample for `f : X ⟶ S`.

## Main results

* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.quasiCompact` and
  `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.quasiSeparated`: a morphism with a
  relatively ample line bundle is quasi-compact and quasi-separated.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.isSeparated`: a morphism with a
  relatively ample line bundle is separated.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.of_pow`: if a positive power `aⁿ`
  is relatively ample, then so is `a`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.pow`: positive powers of a
  relatively ample class are relatively ample.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.mul` and
  `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.mul_pullback`: products of
  relatively ample classes, and the product of a class relatively ample for `f ≫ g` with the
  pullback of a class relatively ample for `g`, are relatively ample.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.pullback`: the pullback of a
  `g`-ample class along an affine morphism `f` is `f ≫ g`-ample.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isRelativelyAmple_of_isAffineHom`: every line-bundle
  class is relatively ample for an affine morphism.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.isRelativelyAmple`: an ample class is
  relatively ample for every morphism to a scheme with affine diagonal.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isRelativelyAmple_iff_isAmple`: over a quasi-affine
  base, for instance an affine one, relative ampleness is ampleness.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isRelativelyAmple_one_iff`: the trivial class is
  relatively ample exactly when the preimage of every affine open is quasi-affine.
* `LineBundleClass.IsRelativelyAmple.isRelativelyAmple_one_nonvanishingLocus`: the nonvanishing
  locus of a global section of a positive power of a relatively ample class is
  quasi-affine over the base.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.eventually_isAmple_mul_pullback_pow`:
  if `a` is relatively ample for `f : X ⟶ S` and `b` is ample on `S`, then `a * f^*b ^ n` is
  ample for all sufficiently large `n`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isRelativelyAmple_iff_of_iSup_eq_top_of_isAffineOpen`:
  relative ampleness is ampleness over the members of any one affine open cover of the base.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.morphismRestrict` and
  `TauCeti.AlgebraicGeometry.LineBundleClass.isRelativelyAmple_iff_of_iSup_eq_top`: relative
  ampleness restricts to open subschemes of the base, and is local on the base.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.of_isPullback`: relative ampleness
  is stable under base change.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.of_isPullback_comp`: relative
  ampleness of a class pulled back along one base change of `p` passes to every base change of `p`
  along a morphism factoring through the base of the first; in particular it does not depend on the
  chosen pullback square.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.comp_of_isQuasiAffine` and
  `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.comp_of_isAffineHom`: relative
  ampleness is preserved by composition with a quasi-affine, in particular an affine, morphism.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsRelativelyAmple.of_comp`: relative ampleness for
  `f ≫ g` implies relative ampleness for `f` when `g` has affine diagonal, for instance when it is
  separated; for affine `g` the two are
  equivalent (`LineBundleClass.isRelativelyAmple_comp_iff`).
* `LineBundleClass.IsRelativelyAmple.eventually_isRelativelyAmple_comp_mul_pullback_pow`:
  over a quasi-compact base, if `a` is relatively ample for `f` and `b` for `g`, then
  `a * f^*b ^ n` is relatively ample for `f ≫ g` for all large `n` (Stacks, Tag 0C4K).

## References

* The Stacks Project, *Morphisms of Schemes*, Section *Relatively ample sheaves*: the definition
  of a relatively ample invertible sheaf and its first properties.
* A. Grothendieck, *EGA II*, Section 4.6.
* The statements and proof plans of the composition lemmas and of Stacks Tag 0C4K are adapted
  from the lookahead branch lookahead/StableReduction/relative-ampleness of
  roed-math/TauCeti-w2-fresh (commit efa6fc8f3735), rewritten for this file's definition of
  `IsRelativelyAmple`.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory TopologicalSpace

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {X S : Scheme.{u}}

/-- A line-bundle class `a` on `X` is **relatively ample** for a morphism `f : X ⟶ S`, or
`f`-ample, if for every affine open `V` of `S` the restriction of `a` to the open subscheme `f⁻¹ V`
of `X` is ample. Such an `f` is automatically quasi-compact
(`LineBundleClass.IsRelativelyAmple.quasiCompact`). -/
structure IsRelativelyAmple (f : X ⟶ S) (a : LineBundleClass X) : Prop where
  /-- The restriction of `a` to the preimage of every affine open of the base is ample. -/
  isAmple_pullback (V : S.Opens) (hV : IsAffineOpen V) : (pullback (f ⁻¹ᵁ V).ι a).IsAmple

/-- Relative ampleness is ampleness over every affine open of the base. -/
theorem isRelativelyAmple_iff {f : X ⟶ S} {a : LineBundleClass X} :
    a.IsRelativelyAmple f ↔
      ∀ V : S.Opens, IsAffineOpen V → (pullback (f ⁻¹ᵁ V).ι a).IsAmple :=
  ⟨fun h ↦ h.isAmple_pullback, fun h ↦ ⟨h⟩⟩

/-- A morphism with a relatively ample line-bundle class is quasi-compact: the preimage of every
affine open carries an ample line bundle, so it is quasi-compact. -/
theorem IsRelativelyAmple.quasiCompact {f : X ⟶ S} {a : LineBundleClass X}
    (h : a.IsRelativelyAmple f) : QuasiCompact f :=
  quasiCompact_iff_forall_isAffineOpen.mpr fun V hV ↦
    isCompact_iff_compactSpace.mpr (h.isAmple_pullback V hV).compactSpace

/-- **A morphism with a relatively ample line-bundle class is separated**: the preimage of every
affine open of the base carries an ample line bundle, so it is a separated scheme
(`LineBundleClass.IsAmple.isSeparated`), and separatedness is local on the base. -/
theorem IsRelativelyAmple.isSeparated {f : X ⟶ S} {a : LineBundleClass X}
    (h : a.IsRelativelyAmple f) : IsSeparated f :=
  IsZariskiLocalAtTarget.of_iSup_eq_top (fun V : S.affineOpens ↦ (V : S.Opens))
    (iSup_affineOpens_eq_top S) fun V ↦
      have := (h.isAmple_pullback V V.property).isSeparated
      inferInstance

/-- A morphism with a relatively ample line-bundle class is quasi-separated, since it is even
separated (`LineBundleClass.IsRelativelyAmple.isSeparated`). -/
theorem IsRelativelyAmple.quasiSeparated {f : X ⟶ S} {a : LineBundleClass X}
    (h : a.IsRelativelyAmple f) : QuasiSeparated f :=
  have := h.isSeparated
  inferInstance

/-- If a positive power `aⁿ` of a line-bundle class is relatively ample, then so is `a`. -/
theorem IsRelativelyAmple.of_pow {f : X ⟶ S} {a : LineBundleClass X} {n : ℕ} (hn : 0 < n)
    (h : (a ^ n).IsRelativelyAmple f) : a.IsRelativelyAmple f where
  isAmple_pullback V hV := IsAmple.of_pow hn (pullback_pow _ a n ▸ h.isAmple_pullback V hV)

/-- Positive powers of a relatively ample class are relatively ample. -/
theorem IsRelativelyAmple.pow {f : X ⟶ S} {a : LineBundleClass X} (h : a.IsRelativelyAmple f)
    {n : ℕ} (hn : 0 < n) : (a ^ n).IsRelativelyAmple f where
  isAmple_pullback V hV := by
    rw [pullback_pow]
    exact (h.isAmple_pullback V hV).pow hn

/-- **Products of relatively ample classes are relatively ample.** -/
theorem IsRelativelyAmple.mul {f : X ⟶ S} {a b : LineBundleClass X} (ha : a.IsRelativelyAmple f)
    (hb : b.IsRelativelyAmple f) : (a * b).IsRelativelyAmple f where
  isAmple_pullback V hV := by
    rw [pullback_mul]
    exact (ha.isAmple_pullback V hV).mul (hb.isAmple_pullback V hV)

/-- If `a` is relatively ample for `f ≫ g` and `b` is relatively ample for `g`, then `a * f^*b` is
relatively ample for `f ≫ g`. -/
theorem IsRelativelyAmple.mul_pullback {T : Scheme.{u}} {f : X ⟶ S} {g : S ⟶ T}
    {a : LineBundleClass X} {b : LineBundleClass S} (ha : a.IsRelativelyAmple (f ≫ g))
    (hb : b.IsRelativelyAmple g) :
    (a * LineBundleClass.pullback f b).IsRelativelyAmple (f ≫ g) where
  isAmple_pullback V hV := by
    rw [Scheme.Hom.comp_preimage]
    have ha' := ha.isAmple_pullback V hV
    rw [Scheme.Hom.comp_preimage] at ha'
    have h := ha'.mul_pullback (f := f ∣_ g ⁻¹ᵁ V) (hb.isAmple_pullback V hV)
    rwa [pullback_comp, morphismRestrict_ι, ← pullback_comp, ← pullback_mul] at h

/-- **Relative ampleness is preserved by affine pullback.** If `a` is relatively ample for
`g : Y ⟶ S` and `f : X ⟶ Y` is an affine morphism, for instance a closed immersion, then the
pullback of `a` to `X` is relatively ample for `f ≫ g`. -/
theorem IsRelativelyAmple.pullback {Y : Scheme.{u}} {g : Y ⟶ S} {a : LineBundleClass Y}
    (h : a.IsRelativelyAmple g) (f : X ⟶ Y) [IsAffineHom f] :
    (pullback f a).IsRelativelyAmple (f ≫ g) where
  isAmple_pullback V hV := by
    have : IsAffineHom (f ∣_ (g ⁻¹ᵁ V)) := IsZariskiLocalAtTarget.restrict ‹_› _
    have h' := (h.isAmple_pullback V hV).pullback (f ∣_ (g ⁻¹ᵁ V))
    rw [pullback_comp, morphismRestrict_ι, ← pullback_comp] at h'
    -- `(f ≫ g) ⁻¹ᵁ V` is `f ⁻¹ᵁ g ⁻¹ᵁ V` by definition (`Scheme.Hom.comp_preimage`)
    exact h'

/-- **Every line bundle is relatively ample for an affine morphism.** The preimage of an affine
open under an affine morphism is affine, and every line bundle on an affine scheme is ample. -/
theorem isRelativelyAmple_of_isAffineHom (f : X ⟶ S) [IsAffineHom f] (a : LineBundleClass X) :
    a.IsRelativelyAmple f where
  isAmple_pullback V hV :=
    have : IsAffine (f ⁻¹ᵁ V) := hV.preimage f
    isAmple_of_isAffine _

/-- An ample line-bundle class is relatively ample for every morphism to a base with affine
diagonal, for instance a separated base. -/
theorem IsAmple.isRelativelyAmple
    [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from S))] {a : LineBundleClass X}
    (h : a.IsAmple) (f : X ⟶ S) : a.IsRelativelyAmple f where
  isAmple_pullback V hV :=
    have : IsAffineHom V.ι := hV.isAffineHom_ι
    have : IsAffineHom (f ⁻¹ᵁ V).ι :=
      MorphismProperty.of_isPullback (isPullback_morphismRestrict f V) inferInstance
    h.pullback _

/-- **Over a quasi-affine base, relative ampleness implies ampleness.** If `S` is quasi-affine,
for instance affine, then every line-bundle class relatively ample for `f : X ⟶ S` is ample. -/
theorem IsRelativelyAmple.isAmple [S.IsQuasiAffine] {f : X ⟶ S} {a : LineBundleClass X}
    (h : a.IsRelativelyAmple f) : a.IsAmple := by
  -- The affine basic opens `S_r` of global functions `r` form a basis of `S`, so finitely many of
  -- them cover the quasi-compact scheme `S`. Their preimages are the basic opens `X_{f^* r}`, on
  -- which `a` is ample, and ampleness can be checked on such a finite cover.
  let R := {r : Γ(S, ⊤) // IsAffineOpen (S.basicOpen r)}
  have hcov : (Set.univ : Set S) ⊆ ⋃ r : R, (S.basicOpen r.val : Set S) := fun s _ ↦ by
    obtain ⟨_, ⟨r, hr, rfl⟩, hs, -⟩ :=
      Opens.isBasis_iff_nbhd.mp (Scheme.IsQuasiAffine.isBasis_basicOpen S) (Opens.mem_top s)
    exact Set.mem_iUnion.mpr ⟨⟨r, hr⟩, hs⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ (fun r : R ↦ (S.basicOpen r.val).isOpen)
    hcov
  refine IsAmple.of_iSup_basicOpen_eq_top (fun r : t ↦ f.appTop r.val.val)
    (eq_top_iff.mpr fun x _ ↦ ?_) fun r ↦ ?_
  · obtain ⟨r, hr, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (f x)))
    exact Opens.mem_iSup.mpr ⟨⟨r, hr⟩, by rwa [← Scheme.preimage_basicOpen_top]⟩
  · rw [← Scheme.preimage_basicOpen_top]
    exact h.isAmple_pullback _ r.val.property

/-- **Over a quasi-affine base, for instance an affine one, relative ampleness is ampleness.** -/
theorem isRelativelyAmple_iff_isAmple [S.IsQuasiAffine] (f : X ⟶ S) (a : LineBundleClass X) :
    a.IsRelativelyAmple f ↔ a.IsAmple :=
  ⟨IsRelativelyAmple.isAmple, fun h ↦ h.isRelativelyAmple f⟩

/-- **The structure sheaf is relatively ample exactly for quasi-affine morphisms**: the trivial
class is relatively ample for `f` if and only if the preimage of every affine open of the base is
quasi-affine. -/
@[simp]
theorem isRelativelyAmple_one_iff {f : X ⟶ S} :
    (1 : LineBundleClass X).IsRelativelyAmple f ↔
      ∀ V : S.Opens, IsAffineOpen V → (f ⁻¹ᵁ V).toScheme.IsQuasiAffine := by
  simp only [isRelativelyAmple_iff, pullback_one, isAmple_one_iff]

/-- **Nonvanishing loci of a relatively ample class are quasi-affine over the base.** If `a` is
relatively ample for `f : X ⟶ S`, `n > 0` and `s` is a global section of a line bundle `L` of
class `aⁿ`, then the trivial class is relatively ample for the restriction `X_s ⟶ S` of `f` to the
nonvanishing locus `X_s`: the part of `X_s` over every affine open of `S` is quasi-affine
(`LineBundleClass.isRelativelyAmple_one_iff`). The inclusion of `X_s` is affine, so the
restriction of `a` to `X_s` is relatively ample, and its `n`-th power is trivial. -/
theorem IsRelativelyAmple.isRelativelyAmple_one_nonvanishingLocus {f : X ⟶ S}
    {a : LineBundleClass X} (ha : a.IsRelativelyAmple f) {n : ℕ} (hn : 0 < n)
    {L : InvertibleSheaf X} (hL : LineBundleClass.mk L = a ^ n) (s : Γ(L.obj, ⊤)) :
    (1 : LineBundleClass (L.obj.nonvanishingLocus s)).IsRelativelyAmple
      ((L.obj.nonvanishingLocus s).ι ≫ f) := by
  rw [← pullback_nonvanishingLocus_ι_pow_eq_one hL s]
  exact (ha.pullback _).pow hn

/-- **Affine charts from a relatively ample class.** Let `c : X ⟶ Q` and `q : Q ⟶ S` be morphisms,
`b` a class on `Q` relatively ample for `q`, and `L` an invertible sheaf on `X` of class `c^* b`.
Every point of `Q` has an affine open neighbourhood `U`, lying over an affine open `W` of `S`, such
that `c⁻¹ U` is the nonvanishing locus of a section over `(c ≫ q)⁻¹ W` of a positive power of
`L`. -/
theorem IsRelativelyAmple.exists_preimage_eq_nonvanishingLocus {Q : Scheme.{u}} {c : X ⟶ Q}
    {q : Q ⟶ S} {b : LineBundleClass Q} (hb : b.IsRelativelyAmple q) (L : InvertibleSheaf X)
    (hL : LineBundleClass.pullback c b = LineBundleClass.mk L) (y : Q) :
    ∃ (d : ℕ) (W : S.Opens) (s : Γ((TauCeti.tensorPow L d).obj, (c ≫ q) ⁻¹ᵁ W)) (U : Q.Opens),
      0 < d ∧ IsAffineOpen W ∧ IsAffineOpen U ∧ U ≤ q ⁻¹ᵁ W ∧ y ∈ U ∧
        c ⁻¹ᵁ U = (TauCeti.tensorPow L d).obj.nonvanishingLocus s := by
  obtain ⟨B, rfl⟩ := mk_surjective b
  obtain ⟨W, hW, hyW, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top (q y))
  -- Near `y` there is an affine nonvanishing locus of a section `t` of a power `Bᵈ` over `q⁻¹ W`.
  obtain ⟨d, hd, I, -, U, hU, hUW, ht⟩ :=
    B.exists_nonvanishingLocus_eq_of_dvd_of_isAmple_pullback_ι (q ⁻¹ᵁ W) (hb.isAmple_pullback W hW)
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hUW.ge hyW)
  obtain ⟨t, ht⟩ := ht d dvd_rfl hd i
  -- It pulls back to a section of `Lᵈ`.
  obtain ⟨α⟩ : Nonempty ((Scheme.Modules.pullback c).obj (TauCeti.tensorPow B.obj d) ≅
      (TauCeti.tensorPow L d).obj) := by
    rw [pullback_mk] at hL
    obtain ⟨β⟩ := mk_eq_mk_iff.mp hL
    rw [InvertibleSheaf.tensorPow_obj]
    exact ⟨pullbackTensorPowIsoOfIso c (ObjectProperty.isoMk _ β) d⟩
  have hs : c ⁻¹ᵁ U i = (TauCeti.tensorPow L d).obj.nonvanishingLocus
      (α.hom.app (c ⁻¹ᵁ q ⁻¹ᵁ W) (c.pullbackSections _ _ t)) := by
    rw [Scheme.Modules.nonvanishingLocus_hom_app, c.nonvanishingLocus_pullbackSections, ht]
  -- `(c ≫ q) ⁻¹ᵁ W` is `c ⁻¹ᵁ q ⁻¹ᵁ W` by definition (`Scheme.Hom.comp_preimage`).
  exact ⟨d, W, _, U i, hd, hW, hU i, (le_iSup U i).trans_eq hUW, hi, hs⟩

private theorem exists_common_power_section_on_preimage {f : X ⟶ S} (A : InvertibleSheaf X)
    (ha : (mk A).IsRelativelyAmple f) {V : S.Opens} (hV : IsAffineOpen V) :
    ∃ (d : ℕ) (_ : 0 < d) (U : Finset X.Opens),
      (∀ W ∈ U, IsAffineOpen W ∧ W ≤ f ⁻¹ᵁ V) ∧ f ⁻¹ᵁ V ≤ sSup (U : Set X.Opens) ∧
      ∀ P : ℕ, d ∣ P → 0 < P → ∀ W ∈ U,
        ∃ t : Γ(TauCeti.tensorPow A.obj P, f ⁻¹ᵁ V),
          (TauCeti.tensorPow A.obj P).nonvanishingLocus t = W := by
  -- The ample restriction of `A` to `f⁻¹ V` gives a finite family of affine opens covering
  -- `f⁻¹ V`, each cut out by a section of `A^{⊗P}` over `f⁻¹ V`; collect them in a finset.
  obtain ⟨d, hd, I, _, U, haff, hU, hsec⟩ :=
    A.exists_nonvanishingLocus_eq_of_dvd_of_isAmple_pullback_ι (f ⁻¹ᵁ V)
      (ha.isAmple_pullback V hV)
  refine ⟨d, hd, (Set.finite_range U).toFinset, fun W hW ↦ ?_, ?_, fun P hdP hP W hW ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := (Set.finite_range U).mem_toFinset.mp hW
    exact ⟨haff i, hU ▸ le_iSup U i⟩
  · rw [Set.Finite.coe_toFinset, sSup_range, hU]
  · obtain ⟨i, rfl⟩ := (Set.finite_range U).mem_toFinset.mp hW
    exact hsec P hdP hP i

private theorem exists_isAmple_twist_of_openCover [CompactSpace X] [QuasiSeparatedSpace X]
    (A N : InvertibleSheaf X) (P : ℕ) {T : Type*} [Finite T] (u : T → Γ(N.obj, ⊤))
    (U : T → Finset X.Opens)
    (hU : ∀ i W, W ∈ U i → IsAffineOpen W ∧ W ≤ N.obj.nonvanishingLocus (u i))
    (hcov : ∀ x : X, ∃ i, ∃ W ∈ U i, x ∈ W)
    (ht : ∀ p : Σ i, U i,
      ∃ t : Γ(TauCeti.tensorPow A.obj P, N.obj.nonvanishingLocus (u p.1)),
        (TauCeti.tensorPow A.obj P).nonvanishingLocus t = p.2.val) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, 0 < m →
      (mk ((A.objTensorPow P ⊗ N.objTensorPow m) ⊗ N)).IsAmple := by
  classical
  choose t htloc using ht
  have : (TauCeti.tensorPow A.obj P).IsQuasicoherent :=
    InvertibleSheaf.isQuasicoherent_obj (A.objTensorPow P)
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.mpr fun p : Σ i, U i ↦
    Scheme.Modules.eventually_exists_map_eq_tmulRight_tensorPowSection (TauCeti.tensorPow A.obj P)
      (U := ⊤) (by simpa using isCompact_univ) (by simpa using isQuasiSeparated_univ)
      (u p.1) (t p))
  refine ⟨m₀, fun m hm hmpos ↦ ⟨inferInstance, fun x ↦ ?_⟩⟩
  obtain ⟨i, W, hW, hxW⟩ := hcov x
  obtain ⟨g, hg⟩ := hm₀ m hm ⟨i, W, hW⟩
  let L := (A.objTensorPow P ⊗ N.objTensorPow m) ⊗ N
  let v : Γ(L.obj, ⊤) := Scheme.Modules.tmulRight _ (u i) g
  have hv : L.obj.nonvanishingLocus v = W :=
    (Scheme.Modules.nonvanishingLocus_tmulRight_of_map_eq _ hmpos (u i) (t ⟨i, W, hW⟩) g hg).trans
      (htloc ⟨i, W, hW⟩)
  exact ⟨1, Nat.one_pos, L, (pow_one _).symm, v, hv ▸ hxW, hv ▸ (hU i W hW).1⟩

private theorem isAmple_mul_pullback_pow_of_le {f : X ⟶ S} {a : LineBundleClass X}
    {b : LineBundleClass S} (hb : b.IsAmple) {n₀ n : ℕ} (hn₀ : (a * pullback f b ^ n₀).IsAmple)
    (hn : n₀ ≤ n) : (a * pullback f b ^ n).IsAmple := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simpa using hn₀
  | succ k ih =>
    simpa [pow_add, pow_one, mul_assoc] using (ih (Nat.le_add_right _ _)).mul_pullback hb

private theorem exists_finite_common_power_cover (B : InvertibleSheaf S)
    (hb : (mk B).IsAmple) :
    ∃ (D : ℕ) (T : Finset S) (s : S → Γ((B.objTensorPow D).obj, ⊤)),
      (∀ i : T, IsAffineOpen ((B.objTensorPow D).obj.nonvanishingLocus (s i))) ∧
        (Set.univ : Set S) ⊆ ⋃ i ∈ T, ((B.objTensorPow D).obj.nonvanishingLocus (s i) : Set S) := by
  have : CompactSpace S := hb.compactSpace
  obtain ⟨D, -, ht⟩ := B.exists_common_power_nonvanishing_cover hb
  choose s hxs hs using ht
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun y : S ↦ ((B.objTensorPow D).obj.nonvanishingLocus (s y) : Set S))
    (fun y ↦ ((B.objTensorPow D).obj.nonvanishingLocus (s y)).isOpen)
    (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hxs y⟩)
  exact ⟨D, T, s, fun i ↦ hs i, hT⟩

/-- **Stacks Tag 01PR**: If `a` is relatively ample for `f : X ⟶ S` and `b` is ample on `S`,
then `a * f^*b ^ n` is ample on `X` for all sufficiently large `n`. -/
@[stacks 01PR]
theorem IsRelativelyAmple.eventually_isAmple_mul_pullback_pow {f : X ⟶ S}
    {a : LineBundleClass X} {b : LineBundleClass S}
    (ha : a.IsRelativelyAmple f) (hb : b.IsAmple) :
    ∀ᶠ n in Filter.atTop, (a * LineBundleClass.pullback f b ^ n).IsAmple := by
  classical
  have : CompactSpace S := hb.compactSpace
  have : QuasiSeparatedSpace S := hb.quasiSeparatedSpace
  have : CompactSpace X := have := ha.quasiCompact; QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := have := ha.quasiSeparated; quasiSeparatedSpace_of_quasiSeparated f
  obtain ⟨A, rfl⟩ := LineBundleClass.mk_surjective a
  obtain ⟨B, rfl⟩ := LineBundleClass.mk_surjective b
  obtain ⟨D, T, s, hs, hT⟩ := exists_finite_common_power_cover B hb
  let N := (InvertibleSheaf.pullback f).obj (B.objTensorPow D)
  let u (i : T) : Γ(N.obj, ⊤) := f.pullbackSectionsLE (B.objTensorPow D).obj ⊤ ⊤ (by simp) (s i)
  have hu (i : T) : N.obj.nonvanishingLocus (u i) =
      f ⁻¹ᵁ (B.objTensorPow D).obj.nonvanishingLocus (s i) :=
    (Scheme.Hom.nonvanishingLocus_pullbackSectionsLE f (U := ⊤) (V := ⊤) (by simp)
      (s i)).trans (inf_eq_right.mpr le_top)
  choose d hd U hU hUcov hUsec using fun i : T ↦ exists_common_power_section_on_preimage A ha (hs i)
  let P : ℕ := ∏ i : T, d i
  have hP : 0 < P := Finset.prod_pos fun i _ ↦ hd i
  obtain ⟨m₀, hm₀⟩ := exists_isAmple_twist_of_openCover A N P u U
    (fun i W hW ↦ ⟨(hU i W hW).1, (hu i).symm ▸ (hU i W hW).2⟩)
    (fun x ↦ let ⟨y, hy, hyx⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ (f x)))
      let ⟨W, hW, hxW⟩ := TopologicalSpace.Opens.mem_sSup.mp (hUcov ⟨y, hy⟩ hyx)
      ⟨⟨y, hy⟩, W, hW, hxW⟩)
    (fun p ↦ by
      obtain ⟨t, ht⟩ := hUsec p.1 P (Finset.dvd_prod_of_mem d (Finset.mem_univ p.1)) hP
        p.2.val p.2.property
      refine ⟨(TauCeti.tensorPow A.obj P).presheaf.map (eqToHom (hu p.1)).op t, ?_⟩
      rw [Scheme.Modules.nonvanishingLocus_map, ht, hu, inf_eq_right.mpr (hU p.1 _ p.2.property).2])
  let m : ℕ := P * (m₀ + 2) - 1
  have hPmul : m₀ + 2 ≤ P * (m₀ + 2) := Nat.le_mul_of_pos_left _ hP
  have hLmk : LineBundleClass.mk ((A.objTensorPow P ⊗ N.objTensorPow m) ⊗ N) =
      (LineBundleClass.mk A *
        LineBundleClass.pullback f (LineBundleClass.mk B) ^ (D * (m₀ + 2))) ^ P := by
    simp only [N, mk_tensorObj, mk_objTensorPow, mul_assoc, ← LineBundleClass.pullback_mk]
    rw [← pow_succ, show m + 1 = P * (m₀ + 2) by omega, pullback_pow, ← pow_mul,
      show D * (P * (m₀ + 2)) = D * (m₀ + 2) * P by ring, pow_mul, mul_pow]
  exact Filter.eventually_atTop.mpr ⟨D * (m₀ + 2), fun n hn ↦ isAmple_mul_pullback_pow_of_le hb
    (IsAmple.of_pow hP (hLmk ▸ hm₀ m (by omega) (by omega))) hn⟩

/-- Over an open `U` of the base, the preimage under `f ∣_ U` of an open `V` of `U` is the preimage
under `f` of the image of `V`; so the restriction of `a` to `f⁻¹ U`, further restricted to
`(f ∣_ U)⁻¹ V`, is ample exactly when `a` is ample on `f⁻¹ (U.ι V)`. -/
private theorem isAmple_pullback_morphismRestrict_preimage_ι_iff {f : X ⟶ S}
    {a : LineBundleClass X} (U : S.Opens) (V : U.toScheme.Opens) :
    (LineBundleClass.pullback ((f ∣_ U) ⁻¹ᵁ V).ι
        (LineBundleClass.pullback (f ⁻¹ᵁ U).ι a)).IsAmple ↔
      (LineBundleClass.pullback (f ⁻¹ᵁ (U.ι ''ᵁ V)).ι a).IsAmple := by
  rw [isAmple_pullback_ι_pullback_ι_iff, image_morphismRestrict_preimage]

/-- **Relative ampleness can be checked on one affine open cover of the base.** If the affine opens
`V i` cover `S`, then `a` is relatively ample for `f` exactly when its restriction to every
`f⁻¹ (V i)` is ample. -/
theorem isRelativelyAmple_iff_of_iSup_eq_top_of_isAffineOpen {f : X ⟶ S} {a : LineBundleClass X}
    {ι : Type*} (V : ι → S.Opens) (hV : ⨆ i, V i = ⊤) (hVa : ∀ i, IsAffineOpen (V i)) :
    a.IsRelativelyAmple f ↔ ∀ i, (pullback (f ⁻¹ᵁ V i).ι a).IsAmple := by
  refine ⟨fun h i ↦ h.isAmple_pullback (V i) (hVa i), fun h ↦ ⟨fun W hW ↦ ?_⟩⟩
  refine of_affine_open_cover (P := fun W ↦ (pullback (f ⁻¹ᵁ W.val).ι a).IsAmple)
    (fun i ↦ ⟨V i, hVa i⟩) hV ⟨W, hW⟩ ?_ ?_ h
  · intro U r hU
    rw [Scheme.affineBasicOpen_coe, Scheme.preimage_basicOpen]
    exact hU.pullback_basicOpen_ι (f.app U r)
  · intro U s hs h
    let G : s → Γ(f ⁻¹ᵁ U.val, ⊤) := fun r ↦ (f ⁻¹ᵁ U.val).topIso.inv (f.app U r)
    have himage (r : s) : (f ⁻¹ᵁ U.val).ι ''ᵁ (f ⁻¹ᵁ U.val).toScheme.basicOpen (G r) =
        f ⁻¹ᵁ S.basicOpen r.val := by
      rw [Scheme.Opens.ι_image_basicOpen_topIso_inv, Scheme.preimage_basicOpen]
    refine IsAmple.of_iSup_basicOpen_eq_top G ?_ fun r ↦ ?_
    · apply (f ⁻¹ᵁ U.val).ι.image_injective
      dsimp only
      rw [Scheme.Hom.image_iSup, Scheme.Opens.ι_image_top]
      simp_rw [himage]
      rw [← Scheme.Hom.preimage_iSup]
      exact congrArg (f ⁻¹ᵁ ·) (U.property.iSup_basicOpen_eq_self_iff.mpr hs)
    · rw [isAmple_pullback_ι_pullback_ι_iff, himage]
      exact h r

/-- **Relative ampleness restricts to open subschemes of the base.** If `a` is relatively ample
for `f`, then for every open `U` of `S` the restriction of `a` to `f⁻¹ U` is relatively ample for
the restriction `f ∣_ U : f⁻¹ U ⟶ U`. -/
theorem IsRelativelyAmple.morphismRestrict {f : X ⟶ S} {a : LineBundleClass X}
    (h : a.IsRelativelyAmple f) (U : S.Opens) :
    (LineBundleClass.pullback (f ⁻¹ᵁ U).ι a).IsRelativelyAmple (f ∣_ U) where
  isAmple_pullback V hV := isAmple_pullback_morphismRestrict_preimage_ι_iff U V |>.mpr
    (h.isAmple_pullback _ (hV.image_of_isOpenImmersion U.ι))

/-- **Relative ampleness is local on the base.** If the opens `U i` cover `S`, then `a` is
relatively ample for `f` exactly when, for every `i`, its restriction to `f⁻¹ (U i)` is relatively
ample for the restriction `f ∣_ U i : f⁻¹ (U i) ⟶ U i`. -/
theorem isRelativelyAmple_iff_of_iSup_eq_top {f : X ⟶ S} {a : LineBundleClass X} {ι : Type*}
    (U : ι → S.Opens) (hU : ⨆ i, U i = ⊤) :
    a.IsRelativelyAmple f ↔ ∀ i, (pullback (f ⁻¹ᵁ U i).ι a).IsRelativelyAmple (f ∣_ U i) := by
  refine ⟨fun h i ↦ h.morphismRestrict (U i), fun h ↦ ?_⟩
  -- The images in `S` of the affine opens of the `U i` form an affine open cover of `S`.
  let V : (Σ i, (U i).toScheme.affineOpens) → S.Opens := fun p ↦ (U p.1).ι ''ᵁ p.2
  have hV : ⨆ p, V p = ⊤ := by
    simp only [V, iSup_sigma]
    calc
      _ = ⨆ i, U i := iSup_congr fun i ↦ by
        rw [← (U i).ι.image_iSup (fun W : (U i).toScheme.affineOpens ↦ W.val),
          iSup_affineOpens_eq_top, Scheme.Opens.ι_image_top]
      _ = ⊤ := hU
  exact (isRelativelyAmple_iff_of_iSup_eq_top_of_isAffineOpen V hV
    fun p ↦ p.2.property.image_of_isOpenImmersion _).mpr fun p ↦
      isAmple_pullback_morphismRestrict_preimage_ι_iff _ _ |>.mp
        ((h p.1).isAmple_pullback p.2 p.2.property)

/-- **Relative ampleness is stable under base change.** Given a pullback square of schemes with
`f' : X' ⟶ S'` the base change of `f : X ⟶ S` along `g : S' ⟶ S` and `g' : X' ⟶ X` the projection,
if `a` is relatively ample for `f`, then its pullback along `g'` is relatively ample for `f'`. -/
theorem IsRelativelyAmple.of_isPullback {X' S' : Scheme.{u}} {f : X ⟶ S} {g : S' ⟶ S}
    {f' : X' ⟶ S'} {g' : X' ⟶ X} (H : IsPullback g' f' f g) {a : LineBundleClass X}
    (h : a.IsRelativelyAmple f) : (LineBundleClass.pullback g' a).IsRelativelyAmple f' := by
  -- The affine opens `W` of `S'` mapping into an affine open `V` of `S` cover `S'`.
  let I := Σ V : S.affineOpens, {W : S'.affineOpens // (W : S'.Opens) ≤ g ⁻¹ᵁ V}
  refine (isRelativelyAmple_iff_of_iSup_eq_top_of_isAffineOpen (fun p : I ↦ (p.2.val : S'.Opens))
    (top_unique fun s _ ↦ ?_) fun p ↦ (p.2.val.property : IsAffineOpen (p.2.val : S'.Opens))).mpr
      fun ⟨V, W, hWV⟩ ↦ ?_
  · obtain ⟨V, hV, hsV, -⟩ := Opens.isBasis_iff_nbhd.mp S.isBasis_affineOpens (Opens.mem_top (g s))
    obtain ⟨W, hW, hsW, hWV⟩ := Opens.isBasis_iff_nbhd.mp S'.isBasis_affineOpens
      (g.mem_preimage.mpr hsV)
    exact Opens.mem_iSup.mpr ⟨⟨⟨V, hV⟩, ⟨W, hW⟩, hWV⟩, hsW⟩
  -- The preimage of `W` in `X'` maps to the preimage of `V` in `X` by the base change of the
  -- morphism `W ⟶ V` of affine schemes, an affine morphism, along which ampleness pulls back.
  let φ := g'.resLE (f ⁻¹ᵁ (V : S.Opens)) (f' ⁻¹ᵁ (W : S'.Opens))
    (H.toCommSq.preimage_le_preimage_of_le hWV)
  let gW := g.resLE (V : S.Opens) (W : S'.Opens) hWV
  -- Restrict the given pullback square to the chosen opens.
  have hsq : IsPullback φ (f' ∣_ (W : S'.Opens)) (f ∣_ (V : S.Opens)) gW := H.restrictTarget hWV
  have : IsAffine (V : S.Opens) := V.property
  have : IsAffine (W : S'.Opens) := W.property
  have : IsAffineHom φ := MorphismProperty.of_isPullback hsq.flip inferInstance
  have hφ := (h.isAmple_pullback V V.property).pullback φ
  rwa [pullback_comp, Scheme.Hom.resLE_comp_ι, ← pullback_comp] at hφ

/-- **Relative ampleness along two base changes.** Let `X₁` and `X₂` be base changes of
`p : X ⟶ Y` along `s₁ : S₁ ⟶ Y` and along `t ≫ s₁` for some `t : S₂ ⟶ S₁`. If the pullback of `a`
to `X₁` is relatively ample over `S₁`, then its pullback to `X₂` is relatively ample over `S₂`. With
`t = 𝟙 S₁`, relative ampleness of a pulled-back class does not depend on the chosen pullback
square. -/
theorem IsRelativelyAmple.of_isPullback_comp {Y S₁ S₂ X₁ X₂ : Scheme.{u}} {p : X ⟶ Y}
    {s₁ : S₁ ⟶ Y} {t : S₂ ⟶ S₁} {g₁ : X₁ ⟶ X} {q₁ : X₁ ⟶ S₁} {g₂ : X₂ ⟶ X} {q₂ : X₂ ⟶ S₂}
    (h₁ : IsPullback g₁ q₁ p s₁) (h₂ : IsPullback g₂ q₂ p (t ≫ s₁)) {a : LineBundleClass X}
    (ha : (LineBundleClass.pullback g₁ a).IsRelativelyAmple q₁) :
    (LineBundleClass.pullback g₂ a).IsRelativelyAmple q₂ := by
  -- `X₂` is the base change of `X₁` along `t`, through the morphism `X₂ ⟶ X₁` induced by `h₁`.
  simpa only [pullback_comp, IsPullback.lift_fst] using ha.of_isPullback (h₂.of_right' h₁)

/-- **Relative ampleness is preserved by composition with a quasi-affine morphism.** If `a` is
relatively ample for `f : X ⟶ S` and the preimage under `g : S ⟶ T` of every affine open of `T`
is quasi-affine, then `a` is relatively ample for `f ≫ g`. -/
theorem IsRelativelyAmple.comp_of_isQuasiAffine {T : Scheme.{u}} {f : X ⟶ S}
    {a : LineBundleClass X} (h : a.IsRelativelyAmple f) (g : S ⟶ T)
    (hg : ∀ W : T.Opens, IsAffineOpen W → (g ⁻¹ᵁ W).toScheme.IsQuasiAffine) :
    a.IsRelativelyAmple (f ≫ g) where
  -- `(f ≫ g) ⁻¹ᵁ W` is `f ⁻¹ᵁ g ⁻¹ᵁ W` by definition (`Scheme.Hom.comp_preimage`), and the
  -- restriction of `a` to it is relatively ample over the quasi-affine scheme `g ⁻¹ᵁ W`.
  isAmple_pullback W hW :=
    have := hg W hW
    (h.morphismRestrict (g ⁻¹ᵁ W)).isAmple

/-- **Relative ampleness is preserved by composition with an affine morphism.** -/
theorem IsRelativelyAmple.comp_of_isAffineHom {T : Scheme.{u}} {f : X ⟶ S} {a : LineBundleClass X}
    (h : a.IsRelativelyAmple f) (g : S ⟶ T) [IsAffineHom g] : a.IsRelativelyAmple (f ≫ g) :=
  h.comp_of_isQuasiAffine g fun W hW ↦
    have : IsAffine (g ⁻¹ᵁ W) := hW.preimage g
    inferInstance

/-- **Relative ampleness descends along a morphism with affine diagonal.** If `a` is relatively
ample for `f ≫ g` and `g : S ⟶ T` has affine diagonal, for instance if `g` is separated, then `a`
is relatively ample for `f`. -/
theorem IsRelativelyAmple.of_comp {T : Scheme.{u}} {f : X ⟶ S} {g : S ⟶ T}
    [IsAffineHom (Limits.pullback.diagonal g)] {a : LineBundleClass X}
    (h : a.IsRelativelyAmple (f ≫ g)) : a.IsRelativelyAmple f := by
  -- Over an affine open `W` of `T`, the class `a` is ample on `(f ≫ g)⁻¹ W = f⁻¹ (g⁻¹ W)`, and
  -- `g⁻¹ W` has affine diagonal, so `a` is relatively ample for `f ∣_ g⁻¹ W`. These opens `g⁻¹ W`
  -- cover `S`, and relative ampleness is local on the base.
  refine (isRelativelyAmple_iff_of_iSup_eq_top (fun W : T.affineOpens ↦ g ⁻¹ᵁ W) ?_).mpr
    fun W ↦ ?_
  · rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]
  have : IsAffine W := W.property
  -- The restriction `g ∣_ W` is a base change of `g`, so it has affine diagonal, and `W` is affine.
  have := IsAffineHom.diagonal_of_isPullback (isPullback_morphismRestrict g W).flip
  have := (g ∣_ W).isAffineHom_diagonal_terminal_from
  -- `(f ≫ g) ⁻¹ᵁ W` is `f ⁻¹ᵁ g ⁻¹ᵁ W` by definition (`Scheme.Hom.comp_preimage`).
  exact IsAmple.isRelativelyAmple (h.isAmple_pullback W W.property) (f ∣_ g ⁻¹ᵁ W)

/-- For an affine morphism `g`, a line-bundle class is relatively ample for `f ≫ g` exactly when
it is relatively ample for `f`. -/
theorem isRelativelyAmple_comp_iff {T : Scheme.{u}} {f : X ⟶ S} {a : LineBundleClass X}
    (g : S ⟶ T) [IsAffineHom g] : a.IsRelativelyAmple (f ≫ g) ↔ a.IsRelativelyAmple f :=
  ⟨IsRelativelyAmple.of_comp, fun h ↦ h.comp_of_isAffineHom g⟩

/-- **Relative ampleness composes after twisting by a large power** (Stacks, Tag 0C4K). Let
`f : X ⟶ S` and `g : S ⟶ T` be morphisms with `T` quasi-compact, `a` relatively ample for `f`
and `b` relatively ample for `g`. Then `a * f^*b ^ n` is relatively ample for `f ≫ g` for all
sufficiently large `n`. -/
@[stacks 0C4K]
theorem IsRelativelyAmple.eventually_isRelativelyAmple_comp_mul_pullback_pow {T : Scheme.{u}}
    [CompactSpace T] {f : X ⟶ S} {g : S ⟶ T} {a : LineBundleClass X} {b : LineBundleClass S}
    (ha : a.IsRelativelyAmple f) (hb : b.IsRelativelyAmple g) :
    ∀ᶠ n in Filter.atTop, (a * LineBundleClass.pullback f b ^ n).IsRelativelyAmple (f ≫ g) := by
  -- Over every affine open `W` of `T`, the twisted class is eventually ample on `(f ≫ g)⁻¹ W`.
  have key (W : T.affineOpens) : ∀ᶠ n in Filter.atTop,
      (LineBundleClass.pullback ((f ≫ g) ⁻¹ᵁ W).ι
        (a * LineBundleClass.pullback f b ^ n)).IsAmple := by
    filter_upwards [(ha.morphismRestrict (g ⁻¹ᵁ W)).eventually_isAmple_mul_pullback_pow
      (hb.isAmple_pullback W W.property)] with n hn
    -- `(f ≫ g) ⁻¹ᵁ W` is `f ⁻¹ᵁ g ⁻¹ᵁ W` by definition (`Scheme.Hom.comp_preimage`).
    change (LineBundleClass.pullback (f ⁻¹ᵁ g ⁻¹ᵁ W).ι
      (a * LineBundleClass.pullback f b ^ n)).IsAmple
    rw [pullback_comp, morphismRestrict_ι] at hn
    rwa [pullback_mul, pullback_pow, pullback_comp]
  -- Finitely many affine opens cover the quasi-compact base, and relative ampleness can be
  -- tested on one affine open cover.
  obtain ⟨s, hs, hsT⟩ :=
    isCompact_iff_finite_and_eq_biUnion_affineOpens (X := T) (U := ⊤).mp isCompact_univ
  have := hs.to_subtype
  filter_upwards [Filter.eventually_all.mpr fun W : s ↦ key W.val] with n hn
  exact (isRelativelyAmple_iff_of_iSup_eq_top_of_isAffineOpen (fun W : s ↦ (W.val : T.Opens))
    (by rw [hsT, iSup_subtype']) fun W ↦ W.val.property).mpr hn

end TauCeti.AlgebraicGeometry.LineBundleClass
