/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.QuasiAffine
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import Mathlib.Topology.Separation.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Twisted.Sections
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus.QuasiCompact
import TauCeti.AlgebraicGeometry.LineBundle.Power.Sections

/-!
# Ample line bundles

An invertible sheaf `L` on a scheme `X` is *ample* if `X` is quasi-compact and every point `x` of
`X` lies in the nonvanishing locus `X_s` of a global section `s` of some positive tensor power
`L^⊗n` such that `X_s` is affine. This is the positivity notion through which projective
morphisms, relative `Proj` and the stability of curves are expressed: a stable curve is one whose
(log-)dualizing sheaf is ample on every fibre.

Ampleness depends only on the isomorphism class of `L`, and tensor powers are available on
isomorphism classes, where they are powers in the Picard group. So ampleness is defined here as a
predicate `LineBundleClass.IsAmple` on line-bundle classes; for a line bundle `L` it reads
`(LineBundleClass.mk L).IsAmple`. The nonvanishing loci of the global sections of a line bundle
depend only on its isomorphism class (`Scheme.Modules.range_nonvanishingLocus_eq_of_iso`), so in the
definition any representative of the class of `L^⊗n` may be used
(`LineBundleClass.IsAmple.exists_pos_forall_mk_eq`).

For the trivial class the definition recovers quasi-affineness: the global sections of `𝒪_X` are
the regular functions `r` on `X`, whose nonvanishing loci are the basic open sets `X_r`, so `𝒪_X` is
ample exactly when `X` is quasi-compact and covered by affine basic open sets of global functions,
that is, when `X` is quasi-affine (`LineBundleClass.isAmple_one_iff`). In particular `𝒪_X` is ample
on every affine scheme, and so is every torsion class there
(`LineBundleClass.isAmple_of_pow_eq_one`). More generally, every line-bundle class on an affine
scheme is ample (`LineBundleClass.isAmple_of_isAffine`): the global sections of a line bundle
generate its stalks, and their nonvanishing loci are affine.

A scheme carrying an ample line bundle is quasi-separated
(`LineBundleClass.IsAmple.quasiSeparatedSpace`): it is covered by affine nonvanishing loci `X_s`,
and `X_s ∩ X_t` is the nonvanishing locus of the restriction of `t` to the affine scheme `X_s`,
hence affine. It is even separated (`LineBundleClass.IsAmple.isSeparated`): taking `s` and `t` to
be sections of one common power `L^{⊗D}`, the functions on `X_s ∩ X_t` are products of functions
on `X_s` and on `X_t`, since `X_s ∩ X_t` is the basic open set of `t / s` in `X_s` and `s / t` is
a function on `X_t`.

Ampleness restricts to the nonvanishing locus `X_s` of a global section `s` of any line bundle
by `LineBundleClass.IsAmple.pullback`, since the inclusion `X_s ⟶ X` is affine. If `s` is a section
of a positive power of an ample class, its restriction trivializes that power on `X_s`, so the
restricted class is torsion and `X_s` is quasi-affine
(`LineBundleClass.IsAmple.isQuasiAffine_nonvanishingLocus`). These quasi-affine opens are the
pieces from which schemes with an ample line bundle are descended along flat coverings.
Shrinking inside these quasi-affine opens, the affine loci `X_s` for positive powers of an ample
class form a basis of the topology
(`LineBundleClass.IsAmple.exists_isAffineOpen_nonvanishingLocus_le`).
Conversely, on a quasi-compact scheme it suffices for ampleness that the defining nonvanishing loci
be quasi-affine (`LineBundleClass.isAmple_iff_forall_exists_isQuasiAffine_nonvanishingLocus`). Such
a scheme is quasi-separated, being covered by the quasi-separated retrocompact opens `X_s`; an
affine basic open `D(r)` of a quasi-affine `X_s` is then the nonvanishing locus of `s ⊗ t`, where
`t` is a global section of a positive power extending `r ⊗ sᵐ`.

On a quasi-compact scheme, the affine nonvanishing neighbourhoods need only be
constructed at closed points (`LineBundleClass.isAmple_iff_forall_isClosed_singleton`).
No common tensor
power is required. Every ample class also admits a finite affine cover by such nonvanishing
loci (`LineBundleClass.IsAmple.exists_finset_isAffineOpen_nonvanishingLocus`).

Ampleness is preserved by positive tensor powers, tensoring with a globally generated line
bundle, products of ample classes, and pullback along affine morphisms. In particular it is
invariant under isomorphisms of schemes. These closure properties are the inputs to transporting
relative ampleness over affine opens of the base.

These closure properties are ported from `roed-math/TauCeti-w2-fresh`, branch
`lookahead/StableReduction/relative-ampleness`, commit `efa6fc8f3735`.

Ampleness on an open subscheme depends only on the underlying open
(`LineBundleClass.isAmple_pullback_iff_of_isOpenImmersion`), and passes to its basic opens
(`LineBundleClass.IsAmple.pullback_basicOpen_ι`). Conversely, it can be checked on a finite cover
of `X` by basic opens `X_g` of global functions
(`LineBundleClass.IsAmple.of_iSup_basicOpen_eq_top`): such a cover makes `X` quasi-compact and
quasi-separated, so a section over `X_g` extends to `X` after multiplication by a power of `g`.
This is the gluing step showing that relative ampleness may be tested on one affine open cover of
the base.

## Main definitions

* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple a`: the line-bundle class `a` is ample.

## Main results

* `LineBundleClass.isAmple_pow_iff`: a positive power is ample exactly when the class is.
* `LineBundleClass.IsAmple.mul_mk_of_isGloballyGenerated` and `LineBundleClass.IsAmple.mul`:
  tensoring with a globally generated line bundle, or another ample class, preserves ampleness.
* `LineBundleClass.IsAmple.pow_mul_pow`: a product `aᵐ bⁿ` of powers of two ample classes, not
  both exponents zero, is ample.
* `LineBundleClass.IsAmple.mul_pullback`: an ample class tensored with the pullback of an ample
  class along any morphism is ample.
* `LineBundleClass.IsAmple.pullback` and `LineBundleClass.isAmple_pullback_iff_of_isIso`:
  affine pullback preserves ampleness, and isomorphic schemes have corresponding ample classes.
  `AlgebraicGeometry.Scheme.Hom.isAmple_pullback_of_forall_exists_isAffineOpen` is the form of the
  first in which the source is quasi-compact and the target need not be.

* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.exists_pos_forall_mk_eq`: the defining
  sections can be taken in any line bundle representing the relevant power.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.of_pow`: if a positive power `aⁿ` is ample,
  then so is `a`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_one_iff`: the structure sheaf is ample
  exactly when `X` is quasi-affine.
* `LineBundleClass.isAmple_iff_forall_isClosed_singleton`: on a quasi-compact
  scheme, the defining affine nonvanishing neighbourhoods need only cover the closed points.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.exists_finset_isAffineOpen_nonvanishingLocus`:
  finitely many such nonvanishing loci cover a scheme carrying an ample class.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_finset_nonvanishingLocus_eq_of_dvd`:
  a finite affine open cover of `X` and a positive exponent `D` such that every member of the
  cover is the nonvanishing locus of a global section of `L^{⊗P}`, for every positive multiple
  `P` of `D`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_common_power_nonvanishing_cover`:
  some positive tensor power `L^{⊗D}` admits global sections with affine nonvanishing loci
  covering `X`.
* `InvertibleSheaf.exists_nonvanishingLocus_eq_of_dvd_of_isAmple_pullback_ι`: the same for an
  open `W` on which `L` is ample, with sections of `L^{⊗P}` over `W` cutting out a finite affine
  cover of `W`. Applied to the preimages of affine opens of the base, this produces the charts of a
  projective embedding defined by a relatively ample line bundle.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_of_isAffine`: on an affine scheme every
  line-bundle class is ample.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.quasiSeparatedSpace`: a scheme with an ample
  line-bundle class is quasi-separated.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.isSeparated`: a scheme with an ample
  line-bundle class is separated.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.isQuasiAffine_nonvanishingLocus`: the
  nonvanishing locus of a global section of a positive power of an ample class is quasi-affine.
* `LineBundleClass.isAmple_of_isBasis_nonvanishingLocus`: on a quasi-compact scheme, a line bundle
  is ample if the nonvanishing loci of its own global sections form a basis of the topology.
* `LineBundleClass.isAmple_iff_forall_exists_isQuasiAffine_nonvanishingLocus`: on a
  quasi-compact scheme, quasi-affine nonvanishing loci suffice for ampleness.
* `TauCeti.AlgebraicGeometry.LineBundleClass.isAmple_pullback_iff_of_isOpenImmersion`: ampleness
  on an open subscheme depends only on the open.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.pullback_basicOpen_ι`: ampleness on an open
  passes to the basic opens of its regular functions.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.of_iSup_basicOpen_eq_top`: ampleness on the
  members of a finite cover by basic opens of global functions implies ampleness.

## References

* [The Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS), the definition of an
  ample invertible sheaf, and the section of the same chapter on affine and quasi-affine schemes,
  where quasi-affineness is characterized by ampleness of `𝒪_X`.
* The Stacks Project, *Properties of Schemes*, Section *Ample invertible sheaves*, where a scheme
  with an ample invertible sheaf is shown to be separated.
* R. Hartshorne, *Algebraic Geometry*, Chapter II, Section 7.
-/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory TopologicalSpace

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {X : Scheme.{u}}

/-- A line-bundle class `a` on `X` is **ample** if `X` is quasi-compact and every point `x` lies in
the nonvanishing locus `X_s` of a global section `s` of a line bundle of class `aⁿ`, for some
`n > 0`, such that `X_s` is affine. For a line bundle `L`, this says that `L` is ample, with
`L^⊗n` represented by any line bundle of class `(mk L)ⁿ`. -/
structure IsAmple (a : LineBundleClass X) : Prop where
  /-- A scheme carrying an ample line bundle is quasi-compact. -/
  compactSpace : CompactSpace X
  /-- Every point lies in an affine nonvanishing locus of a global section of a positive power. -/
  exists_isAffineOpen_nonvanishingLocus (x : X) :
    ∃ n : ℕ, 0 < n ∧ ∃ (L : InvertibleSheaf X) (_ : mk L = a ^ n) (s : Γ(L.obj, ⊤)),
      x ∈ L.obj.nonvanishingLocus s ∧ IsAffineOpen (L.obj.nonvanishingLocus s)

/-- The sections defining ampleness can be found in every line bundle of the relevant class: if `a`
is ample, then each point `x` has some `n > 0` such that every line bundle `L` of class `aⁿ` has a
global section `s` with `x ∈ X_s` and `X_s` affine. -/
theorem IsAmple.exists_pos_forall_mk_eq {a : LineBundleClass X} (h : a.IsAmple) (x : X) :
    ∃ n : ℕ, 0 < n ∧ ∀ L : InvertibleSheaf X, LineBundleClass.mk L = a ^ n →
      ∃ s : Γ(L.obj, ⊤),
        x ∈ L.obj.nonvanishingLocus s ∧ IsAffineOpen (L.obj.nonvanishingLocus s) := by
  obtain ⟨n, hn, L₀, hL₀, s₀, hx, hs₀⟩ := h.exists_isAffineOpen_nonvanishingLocus x
  refine ⟨n, hn, fun L hL ↦ ?_⟩
  obtain ⟨e⟩ := mk_eq_mk_iff.mp (hL₀.trans hL.symm)
  obtain ⟨s, hs⟩ : L₀.obj.nonvanishingLocus s₀ ∈
      Set.range (L.obj.nonvanishingLocus (U := ⊤)) := by
    rw [← Scheme.Modules.range_nonvanishingLocus_eq_of_iso e ⊤]
    exact ⟨s₀, rfl⟩
  exact ⟨s, hs ▸ hx, hs ▸ hs₀⟩

/-- If a positive power `aⁿ` of a line-bundle class is ample, then so is `a`. -/
theorem IsAmple.of_pow {a : LineBundleClass X} {n : ℕ} (hn : 0 < n) (h : (a ^ n).IsAmple) :
    a.IsAmple where
  compactSpace := h.compactSpace
  exists_isAffineOpen_nonvanishingLocus x := by
    obtain ⟨m, hm, L, hL, s, hx, hs⟩ := h.exists_isAffineOpen_nonvanishingLocus x
    exact ⟨n * m, Nat.mul_pos hn hm, L, hL.trans (pow_mul a n m).symm, s, hx, hs⟩

/-- **Positive powers of an ample class are ample.** If `a` is ample and `k > 0`, then `aᵏ` is
ample. -/
theorem IsAmple.pow {a : LineBundleClass X} (h : a.IsAmple) {k : ℕ} (hk : 0 < k) :
    (a ^ k).IsAmple where
  compactSpace := h.compactSpace
  exists_isAffineOpen_nonvanishingLocus x := by
    -- For a global section `s` of a line bundle of class `aⁿ`, the `k`-fold tensor product
    -- `s ⊗ ⋯ ⊗ s` is a global section of a line bundle of class `(aᵏ)ⁿ` with the same locus `X_s`.
    obtain ⟨n, hn, L, hL, s, hx, hs⟩ := h.exists_isAffineOpen_nonvanishingLocus x
    obtain ⟨L', hL'⟩ := mk_surjective ((a ^ k) ^ n)
    obtain ⟨s', hs'⟩ := InvertibleSheaf.exists_nonvanishingLocus_eq_of_mk_eq_pow hk
      (by rw [hL', hL, ← pow_mul, ← pow_mul, mul_comm]) s
    exact ⟨n, hn, L', hL', s', hs' ▸ hx, hs' ▸ hs⟩

/-- For `k > 0`, the power `aᵏ` of a line-bundle class is ample exactly when `a` is. -/
@[simp]
theorem isAmple_pow_iff {a : LineBundleClass X} {k : ℕ} (hk : 0 < k) :
    (a ^ k).IsAmple ↔ a.IsAmple :=
  ⟨IsAmple.of_pow hk, fun h ↦ h.pow hk⟩

/-- An ample class remains ample after a twist if, at every point, some positive power of
the twisting class has a global section nonvanishing there. -/
theorem IsAmple.mul_of_forall_exists_nonvanishingLocus {a b : LineBundleClass X}
    (ha : a.IsAmple)
    (hb : ∀ x : X, ∃ m : ℕ, 0 < m ∧ ∃ (M : InvertibleSheaf X) (_ : LineBundleClass.mk M = b ^ m)
      (t : Γ(M.obj, ⊤)), x ∈ M.obj.nonvanishingLocus t) : (a * b).IsAmple where
  compactSpace := ha.compactSpace
  exists_isAffineOpen_nonvanishingLocus x := by
    -- Take global sections `s` and `t` of line bundles of classes `aⁿ` and `bᵐ` that do not vanish
    -- at `x`, with `X_s` affine. The product of their powers, a section of a line bundle of class
    -- `(a * b)ⁿᵐ`, vanishes nowhere exactly on the affine open `X_s ∩ X_t`.
    obtain ⟨n, hn, L, hL, s, hxs, hs⟩ := ha.exists_isAffineOpen_nonvanishingLocus x
    obtain ⟨m, hm, M, hM, t, hxt⟩ := hb x
    obtain ⟨K, hK, u, hu⟩ :=
      InvertibleSheaf.exists_nonvanishingLocus_eq_inf_of_mk_eq_pow hn hm hL hM s t
    exact ⟨n * m, Nat.mul_pos hn hm, K, hK, u, hu ▸ ⟨hxs, hxt⟩,
      hu ▸ hs.inf_nonvanishingLocus le_top t⟩

/-- **An ample class times a globally generated line bundle is ample.** If `a` is ample and the
line bundle `K` is globally generated, then `a · [K]` is ample. -/
theorem IsAmple.mul_mk_of_isGloballyGenerated {a : LineBundleClass X} (h : a.IsAmple)
    {K : InvertibleSheaf X} (hK : K.IsGloballyGenerated) : (a * LineBundleClass.mk K).IsAmple :=
  h.mul_of_forall_exists_nonvanishingLocus fun x ↦ by
    obtain ⟨t, hxt⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hK x
    exact ⟨1, Nat.one_pos, K, (pow_one _).symm, t, hxt⟩

/-- **Products of ample classes are ample.** If `a` and `b` are ample, then so is `a * b`. -/
theorem IsAmple.mul {a b : LineBundleClass X} (ha : a.IsAmple) (hb : b.IsAmple) :
    (a * b).IsAmple :=
  ha.mul_of_forall_exists_nonvanishingLocus fun x ↦ by
    obtain ⟨m, hm, M, hM, t, hxt, -⟩ := hb.exists_isAffineOpen_nonvanishingLocus x
    exact ⟨m, hm, M, hM, t, hxt⟩

/-- A product `aᵐ bⁿ` of powers of two ample classes is ample unless both exponents vanish. -/
theorem IsAmple.pow_mul_pow {a b : LineBundleClass X} (ha : a.IsAmple) (hb : b.IsAmple)
    {m n : ℕ} (hmn : 0 < m + n) : (a ^ m * b ^ n).IsAmple := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using hb.pow (k := n) (by omega)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using ha.pow hm
  exact (ha.pow hm).mul (hb.pow hn)

/-- **An ample class times the pullback of an ample class is ample.** -/
theorem IsAmple.mul_pullback {Y : Scheme.{u}} {f : X ⟶ Y} {a : LineBundleClass X}
    {b : LineBundleClass Y} (ha : a.IsAmple) (hb : b.IsAmple) :
    (a * LineBundleClass.pullback f b).IsAmple :=
  ha.mul_of_forall_exists_nonvanishingLocus fun x ↦ by
    obtain ⟨m, hm, M, hM, t, hxt, -⟩ := hb.exists_isAffineOpen_nonvanishingLocus (f x)
    refine ⟨m, hm, (InvertibleSheaf.pullback f).obj M,
      by rw [← LineBundleClass.pullback_mk, hM, pullback_pow],
      f.pullbackSectionsLE M.obj ⊤ ⊤ (by simp) t, ?_⟩
    -- The section is a section of the module pullback, whose type is that of the line-bundle
    -- pullback only up to `InvertibleSheaf.pullback_obj_obj` (proved by `rfl`). Neither `rw` nor
    -- `dsimp` can rewrite it, since the goal is not type-correct without that conversion.
    change x ∈ ((Scheme.Modules.pullback f).obj M.obj).nonvanishingLocus
      (f.pullbackSectionsLE M.obj ⊤ ⊤ (by simp) t)
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE f (U := ⊤) (V := ⊤) (by simp) t]
    exact ⟨TopologicalSpace.Opens.mem_top x, hxt⟩

/-- **Pullbacks along affine morphisms from a quasi-compact scheme.** Let `e : X ⟶ Y` be an affine
morphism with `X` quasi-compact and `a` a class on `Y`. If every point of the image of `e` lies in
an affine nonvanishing locus of a global section of a positive power of `a`, then the pullback of
`a` to `X` is ample. The scheme `Y` need not be quasi-compact. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.isAmple_pullback_of_forall_exists_isAffineOpen
    {Y : Scheme.{u}} {a : LineBundleClass Y} (e : X ⟶ Y) [IsAffineHom e] [CompactSpace X]
    (h : ∀ x : X, ∃ n : ℕ, 0 < n ∧ ∃ (L : InvertibleSheaf Y) (_ : mk L = a ^ n) (s : Γ(L.obj, ⊤)),
      e x ∈ L.obj.nonvanishingLocus s ∧ IsAffineOpen (L.obj.nonvanishingLocus s)) :
    (pullback e a).IsAmple where
  compactSpace := inferInstance
  exists_isAffineOpen_nonvanishingLocus x := by
    -- The nonvanishing locus of a pulled-back global section is the preimage of the original one,
    -- which is affine when the original one is, since `e` is affine.
    obtain ⟨n, hn, L, hL, s, hx, hs⟩ := h x
    -- `InvertibleSheaf.pullback_obj_obj` identifies the underlying sheaves definitionally;
    -- `Scheme.Hom.preimage_top` identifies the domain of the pulled-back global section.
    let s' : Γ(((InvertibleSheaf.pullback e).obj L).obj, ⊤) := e.pullbackSections L.obj ⊤ s
    have hs' : ((InvertibleSheaf.pullback e).obj L).obj.nonvanishingLocus s' =
        e ⁻¹ᵁ L.obj.nonvanishingLocus s :=
      e.nonvanishingLocus_pullbackSections s
    refine ⟨n, hn, (InvertibleSheaf.pullback e).obj L, ?_, s', hs' ▸ hx, hs' ▸ hs.preimage e⟩
    rw [← pullback_mk, hL, pullback_pow]

/-- **Ampleness is preserved by pullback along an affine morphism.** If `a` is ample on `Y` and
`e : X ⟶ Y` is an affine morphism, for instance a closed immersion or an isomorphism, then the
pullback of `a` to `X` is ample. -/
theorem IsAmple.pullback {Y : Scheme.{u}} {a : LineBundleClass Y} (h : a.IsAmple) (e : X ⟶ Y)
    [IsAffineHom e] : (pullback e a).IsAmple :=
  have := h.compactSpace
  have := QuasiCompact.compactSpace_of_compactSpace e
  e.isAmple_pullback_of_forall_exists_isAffineOpen fun x ↦
    h.exists_isAffineOpen_nonvanishingLocus (e x)

/-- **Ampleness is invariant under isomorphisms of schemes**: for an isomorphism `e : X ⟶ Y`, the
pullback of `a` to `X` is ample exactly when `a` is ample. -/
@[simp]
theorem isAmple_pullback_iff_of_isIso {Y : Scheme.{u}} (e : X ⟶ Y) [IsIso e]
    (a : LineBundleClass Y) : (pullback e a).IsAmple ↔ a.IsAmple := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pullback e⟩
  simpa using h.pullback (inv e)

/-- The structure sheaf `𝒪_X` is ample exactly when `X` is quasi-affine: the nonvanishing loci of
global sections of a line bundle isomorphic to `𝒪_X` are the basic open sets of global regular
functions. -/
@[simp]
theorem isAmple_one_iff : (1 : LineBundleClass X).IsAmple ↔ X.IsQuasiAffine := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨inferInstance, fun x ↦ ?_⟩⟩
  · have := h.compactSpace
    refine Scheme.IsQuasiAffine.of_forall_exists_mem_basicOpen X fun x ↦ ?_
    obtain ⟨n, -, L, hL, s, hx, hs⟩ := h.exists_isAffineOpen_nonvanishingLocus x
    obtain ⟨r, hr⟩ : L.obj.nonvanishingLocus s ∈ Set.range (X.basicOpen (U := ⊤)) := by
      rw [← InvertibleSheaf.range_nonvanishingLocus_eq_range_basicOpen_of_mk_eq_one
        (hL.trans (one_pow n)) ⊤]
      exact ⟨s, rfl⟩
    exact ⟨r, hr ▸ hs, hr ▸ hx⟩
  · obtain ⟨_, ⟨r, hr, rfl⟩, hx, -⟩ :=
      Opens.isBasis_iff_nbhd.mp (Scheme.IsQuasiAffine.isBasis_basicOpen X) (Opens.mem_top x)
    obtain ⟨s, hs⟩ :
        X.basicOpen r ∈ Set.range ((InvertibleSheaf.trivial X).obj.nonvanishingLocus (U := ⊤)) := by
      rw [InvertibleSheaf.range_nonvanishingLocus_eq_range_basicOpen_of_mk_eq_one mk_trivial ⊤]
      exact ⟨r, rfl⟩
    exact ⟨1, Nat.one_pos, InvertibleSheaf.trivial X, mk_trivial.trans (one_pow 1).symm, s,
      hs ▸ hx, hs ▸ hr⟩

/-- On a quasi-affine scheme, in particular on an affine scheme, the structure sheaf is ample. -/
theorem isAmple_one [X.IsQuasiAffine] : (1 : LineBundleClass X).IsAmple :=
  isAmple_one_iff.mpr inferInstance

/-- On a quasi-affine scheme, in particular on an affine scheme, every torsion line-bundle class is
ample. -/
theorem isAmple_of_pow_eq_one [X.IsQuasiAffine] {a : LineBundleClass X} {n : ℕ} (hn : 0 < n)
    (h : a ^ n = 1) : a.IsAmple :=
  IsAmple.of_pow hn (h ▸ isAmple_one)

/-- On a quasi-compact scheme, a line-bundle class is ample exactly when every closed
point has an affine nonvanishing neighbourhood from a section of a positive tensor power. -/
theorem isAmple_iff_forall_isClosed_singleton [CompactSpace X]
    (a : LineBundleClass X) :
    a.IsAmple ↔ ∀ x : X, IsClosed {x} →
      ∃ n : ℕ, 0 < n ∧ ∃ (L : InvertibleSheaf X) (_ : mk L = a ^ n) (s : Γ(L.obj, ⊤)),
        x ∈ L.obj.nonvanishingLocus s ∧ IsAffineOpen (L.obj.nonvanishingLocus s) := by
  classical
  refine ⟨fun h x _ ↦ h.exists_isAffineOpen_nonvanishingLocus x, fun h ↦ ?_⟩
  choose n hn L hL s hx hs using fun x : {x : X // IsClosed {x}} ↦ h x x.property
  let U : X.Opens := ⨆ x : {x : X // IsClosed {x}}, (L x).obj.nonvanishingLocus (s x)
  have hU : U = ⊤ := by
    apply top_unique
    intro x _
    by_contra hxU
    obtain ⟨y, hy, hyc⟩ := U.isOpen.isClosed_compl.exists_closed_singleton ⟨x, hxU⟩
    exact hy (Opens.mem_iSup.mpr ⟨⟨y, hyc⟩, hx ⟨y, hyc⟩⟩)
  refine ⟨inferInstance, fun x ↦ ?_⟩
  have hxU : x ∈ U := by rw [hU]; exact Opens.mem_top x
  obtain ⟨y, hy⟩ := Opens.mem_iSup.mp hxU
  exact ⟨n y, hn y, L y, hL y, s y, hy, hs y⟩

/-- An ample class admits a finite affine open cover by nonvanishing loci of sections of
positive tensor powers. The exponent and representative may vary between members of the cover. -/
theorem IsAmple.exists_finset_isAffineOpen_nonvanishingLocus {a : LineBundleClass X}
    (ha : a.IsAmple) :
    ∃ S : Finset X.Opens, sSup (S : Set X.Opens) = ⊤ ∧ ∀ U ∈ S,
      IsAffineOpen U ∧ ∃ n : ℕ, 0 < n ∧
        ∃ (L : InvertibleSheaf X) (_ : LineBundleClass.mk L = a ^ n) (s : Γ(L.obj, ⊤)),
          L.obj.nonvanishingLocus s = U := by
  classical
  have : CompactSpace X := ha.compactSpace
  choose n hn L hL s hx hs using ha.exists_isAffineOpen_nonvanishingLocus
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun x ↦ ((L x).obj.nonvanishingLocus (s x) : Set X))
    (fun x ↦ ((L x).obj.nonvanishingLocus (s x)).isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hx x⟩)
  refine ⟨T.image (fun x ↦ (L x).obj.nonvanishingLocus (s x)), ?_, ?_⟩
  · apply top_unique
    intro x _
    obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ x))
    exact Opens.mem_sSup.mpr ⟨_, Finset.mem_image.mpr ⟨y, hy, rfl⟩, hxy⟩
  · intro U hU
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hU
    exact ⟨hs x, n x, hn x, L x, hL x, s x, rfl⟩

/-- **Every line bundle on an affine scheme is ample.** The global sections of a line bundle `L` on
an affine scheme generate every stalk, and their nonvanishing loci are affine. -/
theorem isAmple_of_isAffine [IsAffine X] (a : LineBundleClass X) : a.IsAmple where
  compactSpace := inferInstance
  exists_isAffineOpen_nonvanishingLocus x := by
    obtain ⟨L, rfl⟩ := mk_surjective a
    obtain ⟨s, hs⟩ := Scheme.Modules.exists_mem_nonvanishingLocus_of_isAffineOpen L.obj
      (isAffineOpen_top X) (Opens.mem_top x)
    exact ⟨1, Nat.one_pos, L, (pow_one _).symm, s, hs, (isAffineOpen_top X).nonvanishingLocus s⟩

end TauCeti.AlgebraicGeometry.LineBundleClass

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u

variable {X : Scheme.{u}}

/-- For an ample line bundle `L`, there are a positive exponent `D` and a finite cover of `X` by
affine opens such that, for every positive multiple `P` of `D`, each member of the cover is the
nonvanishing locus of a global section of `L^{⊗P}`. -/
theorem exists_finset_nonvanishingLocus_eq_of_dvd (L : InvertibleSheaf X)
    (hL : (LineBundleClass.mk L).IsAmple) :
    ∃ (D : ℕ) (_ : 0 < D) (S : Finset X.Opens), (∀ U ∈ S, IsAffineOpen U) ∧
      sSup (S : Set X.Opens) = ⊤ ∧ ∀ P : ℕ, D ∣ P → 0 < P → ∀ U ∈ S,
        ∃ t : Γ(TauCeti.tensorPow L.obj P, ⊤),
          (TauCeti.tensorPow L.obj P).nonvanishingLocus t = U := by
  classical
  obtain ⟨S, hS, hmem⟩ := hL.exists_finset_isAffineOpen_nonvanishingLocus
  choose haff n hn L₀ hL₀ s hs using fun U : S ↦ hmem U.val U.property
  refine ⟨∏ U : S, n U, Finset.prod_pos fun U _ ↦ hn U, S, fun U hU ↦ haff ⟨U, hU⟩, hS,
    fun P hDP hP U hU ↦ ?_⟩
  obtain ⟨q, hq⟩ := (Finset.dvd_prod_of_mem n (Finset.mem_univ ⟨U, hU⟩)).trans hDP
  have hqpos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ hP.ne' (by simp [hq, hq0])
  have hmk : LineBundleClass.mk (TauCeti.tensorPow L P) =
      LineBundleClass.mk (L₀ ⟨U, hU⟩) ^ q := by
    rw [LineBundleClass.mk_tensorPow, hL₀, ← pow_mul, hq]
  obtain ⟨t, ht⟩ := exists_nonvanishingLocus_eq_of_mk_eq_pow hqpos hmk (s ⟨U, hU⟩)
  refine ⟨(eqToIso (tensorPow_obj L P)).hom.app ⊤ t, ?_⟩
  rw [Scheme.Modules.nonvanishingLocus_hom_app, ht, hs]

/-- For an ample line bundle `L`, some positive power `L^{⊗D}` admits global sections whose
affine nonvanishing loci cover `X`. -/
theorem exists_common_power_nonvanishing_cover (L : InvertibleSheaf X)
    (hL : (LineBundleClass.mk L).IsAmple) :
    ∃ (D : ℕ) (_ : 0 < D), ∀ x : X, ∃ t : Γ(TauCeti.tensorPow L.obj D, ⊤),
      x ∈ (TauCeti.tensorPow L.obj D).nonvanishingLocus t ∧
        IsAffineOpen ((TauCeti.tensorPow L.obj D).nonvanishingLocus t) := by
  obtain ⟨D, hD, S, haff, hS, hsec⟩ := L.exists_finset_nonvanishingLocus_eq_of_dvd hL
  refine ⟨D, hD, fun x ↦ ?_⟩
  obtain ⟨U, hUS, hxU⟩ := Opens.mem_sSup.mp (hS.symm ▸ Opens.mem_top x)
  obtain ⟨t, ht⟩ := hsec D dvd_rfl hD U hUS
  exact ⟨t, ht ▸ hxU, ht ▸ haff U hUS⟩

/-- **Affine nonvanishing loci over an open on which a line bundle is ample.** If the restriction
of `L` to an open `W` of `X` is ample, there are a positive exponent `D` and finitely many affine
opens of `X` covering `W` such that, for every positive multiple `P` of `D`, each of them is the
nonvanishing locus of a section of `L^{⊗P}` over `W`. -/
theorem exists_nonvanishingLocus_eq_of_dvd_of_isAmple_pullback_ι (L : InvertibleSheaf X)
    (W : X.Opens) (hL : (LineBundleClass.pullback W.ι (LineBundleClass.mk L)).IsAmple) :
    ∃ (D : ℕ) (_ : 0 < D) (I : Type u) (_ : Finite I) (U : I → X.Opens),
      (∀ i, IsAffineOpen (U i)) ∧ ⨆ i, U i = W ∧ ∀ P : ℕ, D ∣ P → 0 < P → ∀ i,
        ∃ t : Γ(TauCeti.tensorPow L.obj P, W),
          (TauCeti.tensorPow L.obj P).nonvanishingLocus t = U i := by
  let K := (InvertibleSheaf.pullback W.ι).obj L
  have hK : (LineBundleClass.mk K).IsAmple := by
    rwa [LineBundleClass.pullback_mk] at hL
  obtain ⟨D, hD, T, haff, hT, hsec⟩ := K.exists_finset_nonvanishingLocus_eq_of_dvd hK
  refine ⟨D, hD, (T : Set W.toScheme.Opens), T.finite_toSet.to_subtype,
    fun V ↦ W.ι ''ᵁ V.val, fun V ↦ (haff V.val V.property).image_of_isOpenImmersion W.ι, ?_,
    fun P hDP hP V ↦ ?_⟩
  · rw [← Scheme.Hom.image_iSup, ← sSup_eq_iSup', hT, Scheme.Opens.ι_image_top]
  -- A section of `K^{⊗P}` cutting out `V` gives one of `(W.ι^* L^{⊗P})`, which is the pullback of
  -- a section of `L^{⊗P}` over `W`.
  obtain ⟨t', ht'⟩ := hsec P hDP hP V.val V.property
  have hmk : LineBundleClass.mk ((InvertibleSheaf.pullback W.ι).obj (L.objTensorPow P)) =
      LineBundleClass.mk (K.objTensorPow P) ^ 1 := by
    rw [pow_one, ← LineBundleClass.pullback_mk, LineBundleClass.mk_objTensorPow,
      LineBundleClass.mk_objTensorPow, LineBundleClass.pullback_pow, LineBundleClass.pullback_mk]
  obtain ⟨s, hs⟩ := exists_nonvanishingLocus_eq_of_mk_eq_pow one_pos hmk t'
  obtain ⟨t, rfl⟩ :=
    ((TauCeti.tensorPow L.obj P).bijective_pullbackSectionsLE_ι W ⊤ rfl).surjective s
  refine ⟨t, ?_⟩
  have hpre : W.ι ⁻¹ᵁ (TauCeti.tensorPow L.obj P).nonvanishingLocus t = V.val := by
    rw [← top_inf_eq (W.ι ⁻¹ᵁ _), ← Scheme.Hom.nonvanishingLocus_pullbackSectionsLE]
    exact hs.trans ht'
  dsimp only
  rw [← hpre, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    inf_eq_right.mpr (Scheme.Modules.nonvanishingLocus_le t)]

end TauCeti.AlgebraicGeometry.InvertibleSheaf

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

variable {X : Scheme.{u}}

/-- **A scheme carrying an ample line bundle is separated.** Some positive power `L^{⊗D}` of a line
bundle `L` of the ample class has global sections whose affine nonvanishing loci cover `X`
(`InvertibleSheaf.exists_common_power_nonvanishing_cover`), and a scheme covered by affine
nonvanishing loci of global sections of one invertible sheaf is separated
(`Scheme.Modules.isSeparated_of_forall_isAffineOpen_nonvanishingLocus`). -/
theorem IsAmple.isSeparated {a : LineBundleClass X} (h : a.IsAmple) : X.IsSeparated := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  obtain ⟨D, -, hD⟩ := L.exists_common_power_nonvanishing_cover h
  exact Scheme.Modules.isSeparated_of_forall_isAffineOpen_nonvanishingLocus hD

/-- **A scheme carrying an ample line bundle is quasi-separated**, since it is even separated
(`LineBundleClass.IsAmple.isSeparated`). -/
theorem IsAmple.quasiSeparatedSpace {a : LineBundleClass X} (h : a.IsAmple) :
    QuasiSeparatedSpace X :=
  have := h.isSeparated
  inferInstance

/-- **Nonvanishing loci of sections of positive powers of an ample class are quasi-affine.** If `a`
is ample, `n > 0` and `s` is a global section of a line bundle `L` of class `aⁿ`, then the open
subscheme `X_s` is quasi-affine. The restriction of `a` to `X_s` is ample, and its `n`-th power is
trivial there, since `s` vanishes nowhere on `X_s`; so the trivial class is ample on `X_s`. -/
theorem IsAmple.isQuasiAffine_nonvanishingLocus {a : LineBundleClass X} (ha : a.IsAmple)
    {n : ℕ} (hn : 0 < n) {L : InvertibleSheaf X} (hL : LineBundleClass.mk L = a ^ n)
    (s : Γ(L.obj, ⊤)) : (L.obj.nonvanishingLocus s).toScheme.IsQuasiAffine := by
  rw [← isAmple_one_iff, ← pullback_nonvanishingLocus_ι_pow_eq_one hL s]
  exact (ha.pullback _).pow hn

/-- A point of a quasi-affine nonvanishing locus `X_s` of a global section `s` of a line bundle `L`
lies in an affine nonvanishing locus `X_u` of a global section `u` of a positive tensor power of
`L`, contained in a given open neighbourhood `U` of the point. The point has an affine
neighbourhood in `X_s ∩ U` cut out by a function `r` on `X_s`; some
`r ⊗ sᵐ` with `m > 0` extends to a global section `t` of `L^{⊗m}`, and `u = s ⊗ t` vanishes nowhere
exactly on that neighbourhood. -/
private theorem exists_isAffineOpen_nonvanishingLocus_of_isQuasiAffine [CompactSpace X]
    [QuasiSeparatedSpace X] (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤))
    [(L.obj.nonvanishingLocus s).toScheme.IsQuasiAffine] {x : X}
    (hx : x ∈ L.obj.nonvanishingLocus s) {U : X.Opens} (hxU : x ∈ U) :
    ∃ m : ℕ, 0 < m ∧ ∃ u : Γ((L.objTensorPow m).obj, ⊤),
      x ∈ (L.objTensorPow m).obj.nonvanishingLocus u ∧
        (L.objTensorPow m).obj.nonvanishingLocus u ≤ U ∧
        IsAffineOpen ((L.objTensorPow m).obj.nonvanishingLocus u) := by
  set V := L.obj.nonvanishingLocus s
  -- An affine basic open `D(r)` of the quasi-affine scheme `X_s` containing `x` and inside `U`.
  have hxU' : (⟨x, hx⟩ : V) ∈ V.ι ⁻¹ᵁ U :=
    (Scheme.Hom.mem_preimage V.ι).mpr (by rwa [Scheme.Opens.ι_apply])
  obtain ⟨_, ⟨r, hr, rfl⟩, hxr, hrU⟩ :=
    Opens.isBasis_iff_nbhd.mp (Scheme.IsQuasiAffine.isBasis_basicOpen V) hxU'
  let r₀ : Γ(X, V) := V.topIso.hom r
  have himage : V.ι ''ᵁ V.toScheme.basicOpen r = X.basicOpen r₀ := by
    simpa only [r₀, Iso.hom_inv_id_apply] using
      Scheme.Opens.ι_image_basicOpen_topIso_inv (U := V) r₀
  have hxr₀ : x ∈ X.basicOpen r₀ := himage ▸ ⟨⟨x, hx⟩, hxr, rfl⟩
  have hr₀U : X.basicOpen r₀ ≤ U := himage ▸ (V.ι.image_mono hrU).trans (V.ι.image_preimage_le U)
  have haff : IsAffineOpen (X.basicOpen r₀) := himage ▸ hr.image_of_isOpenImmersion V.ι
  -- Some `r₀ ⊗ sᵐ` with `m > 0` extends to a global section `t` of `L^{⊗m}`.
  obtain ⟨m, ⟨t, ht⟩, hm⟩ := ((Scheme.Modules.eventually_exists_map_eq_smul_tensorPowSection
    (U := ⊤) (by simpa using isCompact_univ) (by simpa using isQuasiSeparated_univ) s r₀).and
      (Filter.eventually_gt_atTop 0)).exists
  -- On `X_s`, the section `t` vanishes nowhere exactly on `D(r₀)`.
  have hVt : V ⊓ (TauCeti.tensorPow L.obj m).nonvanishingLocus t = X.basicOpen r₀ := by
    rw [← Scheme.Modules.nonvanishingLocus_map, ht, Scheme.Modules.nonvanishingLocus_smul,
      Scheme.Modules.nonvanishingLocus_tensorPowSection _ hm,
      Scheme.Modules.nonvanishingLocus_map, inf_idem]
    exact inf_eq_left.mpr (X.basicOpen_le r₀)
  -- `s ⊗ t` is a global section of `L^{⊗(m + 1)}` vanishing nowhere exactly on `D(r₀)`.
  have hu : (L.objTensorPow (m + 1)).obj.nonvanishingLocus
      (Scheme.Modules.tmulRight L.obj t s) = X.basicOpen r₀ :=
    (Scheme.Modules.nonvanishingLocus_tmulRight s t).trans hVt
  exact ⟨m + 1, m.succ_pos, _, hu ▸ hxr₀, hu.trans_le hr₀U, hu ▸ haff⟩

/-- **The affine nonvanishing loci of sections of powers of an ample class form a basis.** If `a` is
ample, every open neighbourhood `U` of a point `x` contains an affine nonvanishing locus around `x`
of a global section of a line bundle of class `aⁿ`, for some `n > 0`. -/
theorem IsAmple.exists_isAffineOpen_nonvanishingLocus_le {a : LineBundleClass X} (ha : a.IsAmple)
    {x : X} {U : X.Opens} (hxU : x ∈ U) :
    ∃ n : ℕ, 0 < n ∧ ∃ (L : InvertibleSheaf X) (_ : LineBundleClass.mk L = a ^ n)
      (s : Γ(L.obj, ⊤)), x ∈ L.obj.nonvanishingLocus s ∧ L.obj.nonvanishingLocus s ≤ U ∧
        IsAffineOpen (L.obj.nonvanishingLocus s) := by
  have := ha.compactSpace
  have := ha.quasiSeparatedSpace
  obtain ⟨n, hn, L, hL, s, hx, -⟩ := ha.exists_isAffineOpen_nonvanishingLocus x
  have := ha.isQuasiAffine_nonvanishingLocus hn hL s
  obtain ⟨m, hm, u, hxu, huU, hu⟩ :=
    exists_isAffineOpen_nonvanishingLocus_of_isQuasiAffine L s hx hxU
  refine ⟨n * m, Nat.mul_pos hn hm, L.objTensorPow m, ?_, u, hxu, huU, hu⟩
  rw [mk_objTensorPow, hL, pow_mul]

/-- **Ampleness from a basis of nonvanishing loci.** On a quasi-compact scheme, a line bundle is
ample if the nonvanishing loci of its own global sections form a basis of the topology. -/
theorem isAmple_of_isBasis_nonvanishingLocus [CompactSpace X] {L : InvertibleSheaf X}
    (h : Opens.IsBasis (Set.range fun s : Γ(L.obj, ⊤) ↦ L.obj.nonvanishingLocus s)) :
    (mk L).IsAmple := by
  refine ⟨inferInstance, fun x ↦ ?_⟩
  obtain ⟨U, hU, hxU, -⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (Opens.mem_top x)
  obtain ⟨_, ⟨s, rfl⟩, hxs, hsU⟩ := Opens.isBasis_iff_nbhd.mp h hxU
  refine ⟨1, one_pos, L, (pow_one _).symm, s, hxs, ?_⟩
  rw [← show U ⊓ L.obj.nonvanishingLocus s = _ from inf_eq_right.mpr hsU]
  exact hU.inf_nonvanishingLocus le_top s

/-- **Ampleness from quasi-affine nonvanishing loci.** On a quasi-compact scheme, a line-bundle
class `a` is ample exactly when every point lies in the nonvanishing locus `X_s` of a global
section `s` of a line bundle of class `aⁿ`, for some `n > 0`, such that `X_s` is quasi-affine.
This weakens the defining condition, which asks for `X_s` to be affine. -/
theorem isAmple_iff_forall_exists_isQuasiAffine_nonvanishingLocus [CompactSpace X]
    {a : LineBundleClass X} :
    a.IsAmple ↔ ∀ x : X, ∃ n : ℕ, 0 < n ∧ ∃ (L : InvertibleSheaf X) (_ : mk L = a ^ n)
      (s : Γ(L.obj, ⊤)), x ∈ L.obj.nonvanishingLocus s ∧
        (L.obj.nonvanishingLocus s).toScheme.IsQuasiAffine := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨n, hn, L, hL, s, hx, hs⟩ := h.exists_isAffineOpen_nonvanishingLocus x
    have : IsAffine (L.obj.nonvanishingLocus s) := hs
    exact ⟨n, hn, L, hL, s, hx, inferInstance⟩
  -- `X` is covered by the quasi-affine loci `X_s`, which are quasi-separated and retrocompact, so
  -- `X` is quasi-separated.
  have : QuasiSeparatedSpace X := by
    choose _ _ L _ s hx hs using h
    refine .of_isOpenCover (U := fun x ↦ (L x).obj.nonvanishingLocus (s x))
      (IsOpenCover.mk (top_unique fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hx x⟩))
      (fun x V hV hV' ↦ ?_) fun x ↦ ?_
    · rw [Set.inter_comm]
      exact Scheme.Modules.isCompact_inter_nonvanishingLocus (V := ⟨V, hV'⟩) hV (s x)
    · have := hs x
      exact (isQuasiSeparated_iff_quasiSeparatedSpace _ (Opens.isOpen _)).mpr
        (inferInstanceAs (QuasiSeparatedSpace ((L x).obj.nonvanishingLocus (s x)).toScheme))
  refine ⟨inferInstance, fun x ↦ ?_⟩
  obtain ⟨n, hn, L, hL, s, hx, hs⟩ := h x
  obtain ⟨m, hm, u, hxu, -, hu⟩ :=
    exists_isAffineOpen_nonvanishingLocus_of_isQuasiAffine L s hx (Opens.mem_top x)
  refine ⟨n * m, Nat.mul_pos hn hm, L.objTensorPow m, ?_, u, hxu, hu⟩
  rw [mk_objTensorPow, hL, pow_mul]

/-- **Ampleness on an open subscheme depends only on the open.** For an open immersion
`j : Y ⟶ X`, the pullback of `a` to `Y` is ample exactly when the restriction of `a` to the open
subscheme `j(Y)` of `X` is ample. -/
theorem isAmple_pullback_iff_of_isOpenImmersion {Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (a : LineBundleClass X) :
    (pullback j a).IsAmple ↔ (pullback j.opensRange.ι a).IsAmple := by
  have e : Set.range j = Set.range j.opensRange.ι := by simp
  rw [← isAmple_pullback_iff_of_isIso (IsOpenImmersion.isoOfRangeEq j _ e).hom
    (pullback j.opensRange.ι a), pullback_comp, IsOpenImmersion.isoOfRangeEq_hom_fac]

/-- Restricting a line-bundle class to an open `U` and then to an open `V` of `U` is ample
exactly when its restriction to the image of `V` in the ambient scheme is ample. -/
theorem isAmple_pullback_ι_pullback_ι_iff {a : LineBundleClass X}
    (U : X.Opens) (V : U.toScheme.Opens) :
    (pullback V.ι (pullback U.ι a)).IsAmple ↔
      (pullback (U.ι ''ᵁ V).ι a).IsAmple := by
  rw [pullback_comp, isAmple_pullback_iff_of_isOpenImmersion, Scheme.Hom.opensRange_comp,
    Scheme.Opens.opensRange_ι]

/-- **Ampleness restricts to basic opens.** If `a` is ample on an open subscheme `U` of `X`, then
it is ample on the basic open `X_r` of every regular function `r` on `U`. -/
theorem IsAmple.pullback_basicOpen_ι {U : X.Opens} {a : LineBundleClass X}
    (h : (LineBundleClass.pullback U.ι a).IsAmple) (r : Γ(X, U)) :
    (LineBundleClass.pullback (X.basicOpen r).ι a).IsAmple := by
  have h' := h.pullback (U.toScheme.basicOpen (U.topIso.inv r)).ι
  rwa [isAmple_pullback_ι_pullback_ι_iff, Scheme.Opens.ι_image_basicOpen_topIso_inv] at h'

/-- On a quasi-compact quasi-separated scheme `X`, if `a` is ample on the basic open `X_g` of a
global function `g`, then every point of `X_g` lies in an affine nonvanishing locus of a global
section of a line bundle of class `aⁿ` for some `n > 0`. -/
private theorem exists_isAffineOpen_nonvanishingLocus_of_mem_basicOpen [CompactSpace X]
    [QuasiSeparatedSpace X] {a : LineBundleClass X} {g : Γ(X, ⊤)}
    (h : (LineBundleClass.pullback (X.basicOpen g).ι a).IsAmple) {x : X} (hi : x ∈ X.basicOpen g) :
    ∃ n : ℕ, 0 < n ∧ ∃ (L : InvertibleSheaf X) (_ : mk L = a ^ n) (s : Γ(L.obj, ⊤)),
      x ∈ L.obj.nonvanishingLocus s ∧ IsAffineOpen (L.obj.nonvanishingLocus s) := by
  set D := X.basicOpen g
  -- A section over `X_g` of a line bundle of class `aⁿ` with affine nonvanishing locus at `x`.
  obtain ⟨n, hn, hL⟩ := h.exists_pos_forall_mk_eq ⟨x, hi⟩
  obtain ⟨L, hLa⟩ := mk_surjective (a ^ n)
  obtain ⟨s', hxs', hs'⟩ := hL ((InvertibleSheaf.pullback D.ι).obj L)
    (by rw [← pullback_mk, hLa, pullback_pow])
  obtain ⟨s, rfl⟩ := (L.obj.bijective_pullbackSectionsLE_ι D ⊤ rfl).surjective s'
  have hpre : ((Scheme.Modules.pullback D.ι).obj L.obj).nonvanishingLocus
      (D.ι.pullbackSectionsLE L.obj D ⊤ (by simp) s) = D.ι ⁻¹ᵁ L.obj.nonvanishingLocus s := by
    rw [Scheme.Hom.nonvanishingLocus_pullbackSectionsLE, top_inf_eq]
  replace hxs' : ⟨x, hi⟩ ∈ D.ι ⁻¹ᵁ L.obj.nonvanishingLocus s := by rw [← hpre]; exact hxs'
  replace hs' : IsAffineOpen (D.ι ⁻¹ᵁ L.obj.nonvanishingLocus s) := by rw [← hpre]; exact hs'
  have hsD : L.obj.nonvanishingLocus s ≤ D := Scheme.Modules.nonvanishingLocus_le s
  have himage : D.ι ''ᵁ (D.ι ⁻¹ᵁ L.obj.nonvanishingLocus s) = L.obj.nonvanishingLocus s := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hsD]
  -- As `X` is quasi-compact and quasi-separated, a power of `g` times `s` extends to a global
  -- section `t`; then `g • t` vanishes nowhere exactly on `X_s`.
  obtain ⟨t, hts⟩ := L.obj.exists_basicOpen_inf_nonvanishingLocus_eq (U := ⊤)
    (by simpa using isCompact_univ) (by simpa using isQuasiSeparated_univ) g s
  refine ⟨n, hn, L, hLa, g • t, ?_, ?_⟩
  · rw [Scheme.Modules.nonvanishingLocus_smul, hts, ← himage]
    exact ⟨⟨x, hi⟩, hxs', rfl⟩
  · rw [Scheme.Modules.nonvanishingLocus_smul, hts, ← himage]
    exact hs'.image_of_isOpenImmersion D.ι

/-- **Ampleness can be checked on a finite cover by basic opens.** Let `g i` be finitely many
regular functions on `X` whose basic opens `X_{g i}` cover `X`. If `a` is ample on every `X_{g i}`,
then `a` is ample on `X`. -/
theorem IsAmple.of_iSup_basicOpen_eq_top {ι : Type*} [Finite ι] (g : ι → Γ(X, ⊤))
    (hg : ⨆ i, X.basicOpen (g i) = ⊤) {a : LineBundleClass X}
    (h : ∀ i, (LineBundleClass.pullback (X.basicOpen (g i)).ι a).IsAmple) : a.IsAmple := by
  have hqc (i : ι) : IsCompact (X.basicOpen (g i) : Set X) :=
    isCompact_iff_compactSpace.mpr (h i).compactSpace
  have hqs (i : ι) : IsQuasiSeparated (X.basicOpen (g i) : Set X) :=
    (isQuasiSeparated_iff_quasiSeparatedSpace _ (X.basicOpen (g i)).isOpen).mpr
      (h i).quasiSeparatedSpace
  have hcov (x : X) : ∃ i, x ∈ X.basicOpen (g i) :=
    Opens.mem_iSup.mp (hg.symm ▸ Opens.mem_top x : x ∈ ⨆ i, X.basicOpen (g i))
  have hX : CompactSpace X := ⟨by
    convert isCompact_iUnion hqc
    exact (Set.iUnion_eq_univ_iff.mpr hcov).symm⟩
  -- The basic opens `X_{g i}` are retrocompact and quasi-separated, so `X` is quasi-separated.
  have hXqs : QuasiSeparatedSpace X := .of_isOpenCover (U := fun i ↦ X.basicOpen (g i))
    (IsOpenCover.mk hg) (fun i ↦ isRetrocompact_basicOpen (g i)) hqs
  refine ⟨hX, fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := hcov x
  exact exists_isAffineOpen_nonvanishingLocus_of_mem_basicOpen (h i) hi

end TauCeti.AlgebraicGeometry.LineBundleClass
