/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Ample
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Power
import TauCeti.AlgebraicGeometry.LineBundle.Power.Sections
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.GlobalGeneration
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree

/-!
# Semiample line-bundle classes

A line-bundle class `a` on a scheme `X` is *semiample* if some positive power `aⁿ` is globally
generated (`LineBundleClass.IsSemiample`). Over a field `k`, for a line bundle `L` on a scheme
proper over `k`, this agrees with Lazarsfeld's definition of semiampleness (Definition 2.1.26).
A finite set of global sections generating such a tensor power defines a morphism to projective
space. This morphism is the starting point for the contraction associated to `L`.

The exponent may be replaced by any positive multiple of it
(`LineBundleClass.IsSemiample.exists_pos_isGloballyGenerated_pow_mul`), and a class is semiample
exactly when one of its positive powers is (`LineBundleClass.isSemiample_pow_iff`). On a
quasi-compact scheme it is enough that every point has a section of some positive power of `a` not
vanishing there (`LineBundleClass.isSemiample_iff_forall_exists_nonvanishingLocus`); in general the
exponents must be bounded
(`LineBundleClass.isSemiample_iff_exists_finset_forall_exists_nonvanishingLocus`). Semiample
classes form a submonoid of the Picard group containing every torsion class and every globally
generated class, and they are preserved by pullback along every morphism of schemes. Every ample
class is semiample (`LineBundleClass.IsAmple.isSemiample`), by Serre's global generation theorem.

On a quasi-compact quasi-separated scheme `X` over a ring `R`, global generation descends along
the base change `X ×_R S ⟶ X` for a faithfully flat `R → S`
(`LineBundleClass.isGloballyGenerated_pullback_iff_of_isPullback`), so a class is semiample
exactly when its pullback to `X ×_R S` is
(`LineBundleClass.isSemiample_pullback_iff_of_isPullback`).
For a quasi-compact quasi-separated scheme over a field `k` and an extension `K / k`, a line
bundle `L` is thus semiample exactly when `L_K` is.

**Semiample classes are nef.** A globally generated line bundle `L` has nonnegative degree on
every integral curve `C` proper over `k` mapping to `X` by a closed immersion: the restriction of
`L` to `C` is again globally generated, so it has a global section that does not vanish at the
generic point of `C`, and a line bundle with a nonzero section on a proper integral curve has
nonnegative degree. Hence globally generated classes are nef
(`LineBundleClass.IsGloballyGenerated.isNef`), and so are semiample classes, whose positive power
is nef (`LineBundleClass.IsSemiample.isNef`). No properness of `X` is needed, as nefness only tests
proper curves.

On the projective line `ℙ¹_k`, the class of `𝒪(n)` is semiample exactly when `n ≥ 0`
(`projectiveLine.isSemiample_picardDegreeEquiv_symm_iff`). In particular `𝒪(-1)` is not
semiample, although its zeroth power `𝒪` is globally generated: the exponent in the definition
must be positive.

## Main declarations

* `LineBundleClass.IsSemiample a`: some positive power of `a` is globally generated.
* `LineBundleClass.semiampleClasses X`: the submonoid of semiample classes.
* `LineBundleClass.semiampleClassesAt x`: the submonoid of classes which have a positive power with
  a global section not vanishing at `x`. On a quasi-compact scheme a class is semiample exactly
  when it lies in all of them (`LineBundleClass.semiampleClasses_eq_iInf`).
* `LineBundleClass.IsSemiample.pullback`: semiampleness is preserved by pullback.
* `LineBundleClass.isSemiample_pullback_iff_of_isPullback`: semiampleness is tested after a
  faithfully flat base change, for instance an extension of the ground field.
* `LineBundleClass.IsAmple.isSemiample`: ample classes are semiample, and more generally
  `LineBundleClass.IsAmple.eventually_isGloballyGenerated_mul_pow`: twists `b * aⁿ` of any class by
  high powers of an ample class `a` are globally generated, hence nef
  (`LineBundleClass.IsAmple.eventually_isNef_mul_pow`).
* `LineBundleClass.IsAmple.mul_of_isSemiample`: an ample class times a semiample class is ample.
* `LineBundleClass.IsGloballyGenerated.isNef` and `LineBundleClass.IsSemiample.isNef`: globally
  generated and semiample classes are nef, so `semiampleClasses X ≤ nefClasses k x`.
* `projectiveLine.isSemiample_picardDegreeEquiv_symm_iff`: `𝒪(n)` on `ℙ¹_k` is semiample exactly
  when `n ≥ 0`.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Section 5 for global generation and Section 7
  for morphisms to projective space.
* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Ergebnisse der Mathematik 48, Springer,
  2004, Definition 2.1.26 and Example 1.4.5.
* The nefness of globally generated line bundles and of high ample twists is adapted from
  `InvertibleSheaf.IsGloballyGenerated.isNef` and `LineBundleClass.IsAmple.eventually_isNef_mul_pow`
  in
  [QPainleve's nefness of globally generated line bundles](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IntersectionNumber/GlobalGeneration.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

namespace LineBundleClass

variable {X Y : Scheme.{u}}

/-! ### Semiample classes -/

/-- A line-bundle class `a` on `X` is **semiample** if some positive power `aⁿ`, `n > 0`, is
globally generated, that is, represented by a line bundle generated by its global sections. -/
def IsSemiample (a : LineBundleClass X) : Prop :=
  ∃ n : ℕ, 0 < n ∧ (a ^ n).IsGloballyGenerated

/-- Semiampleness unfolded: some positive power is globally generated. -/
theorem isSemiample_iff {a : LineBundleClass X} :
    a.IsSemiample ↔ ∃ n : ℕ, 0 < n ∧ (a ^ n).IsGloballyGenerated :=
  Iff.rfl

/-- A globally generated class is semiample, with exponent one. -/
theorem IsGloballyGenerated.isSemiample {a : LineBundleClass X} (h : a.IsGloballyGenerated) :
    a.IsSemiample :=
  ⟨1, Nat.one_pos, by rwa [pow_one]⟩

/-- The trivial class is semiample. -/
@[simp]
theorem isSemiample_one : (1 : LineBundleClass X).IsSemiample :=
  isGloballyGenerated_one.isSemiample

/-- A torsion class is semiample: if `aⁿ = 1` with `n > 0`, then `aⁿ` is globally generated. -/
theorem isSemiample_of_pow_eq_one {a : LineBundleClass X} {n : ℕ} (hn : 0 < n) (h : a ^ n = 1) :
    a.IsSemiample :=
  ⟨n, hn, h ▸ isGloballyGenerated_one⟩

/-- The exponent witnessing semiampleness can be replaced by any multiple of it: if `a` is
semiample, then there is `m > 0` with `a^(m * n)` globally generated for every `n`. -/
theorem IsSemiample.exists_pos_isGloballyGenerated_pow_mul {a : LineBundleClass X}
    (h : a.IsSemiample) : ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, (a ^ (m * n)).IsGloballyGenerated := by
  obtain ⟨m, hm, hgen⟩ := h
  exact ⟨m, hm, fun n ↦ by simpa only [pow_mul] using hgen.pow n⟩

/-- Every natural power of a semiample class is semiample. -/
theorem IsSemiample.pow {a : LineBundleClass X} (h : a.IsSemiample) (n : ℕ) :
    (a ^ n).IsSemiample := by
  obtain ⟨m, hm, hgen⟩ := h.exists_pos_isGloballyGenerated_pow_mul
  exact ⟨m, hm, by simpa only [← pow_mul, mul_comm n m] using hgen n⟩

/-- If a positive power of `a` is semiample, then so is `a`. -/
theorem IsSemiample.of_pow {a : LineBundleClass X} {n : ℕ} (hn : 0 < n) (h : (a ^ n).IsSemiample) :
    a.IsSemiample := by
  obtain ⟨m, hm, hgen⟩ := h
  exact ⟨n * m, Nat.mul_pos hn hm, by rwa [pow_mul]⟩

/-- A positive power `aⁿ` is semiample exactly when `a` is. -/
@[simp]
theorem isSemiample_pow_iff {a : LineBundleClass X} {n : ℕ} (hn : 0 < n) :
    (a ^ n).IsSemiample ↔ a.IsSemiample :=
  ⟨IsSemiample.of_pow hn, fun h ↦ h.pow n⟩

/-- The product of two semiample classes is semiample. -/
theorem IsSemiample.mul {a b : LineBundleClass X} (ha : a.IsSemiample) (hb : b.IsSemiample) :
    (a * b).IsSemiample := by
  obtain ⟨m, hm, hma⟩ := ha.exists_pos_isGloballyGenerated_pow_mul
  obtain ⟨n, hn, hnb⟩ := hb.exists_pos_isGloballyGenerated_pow_mul
  refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  rw [mul_pow]
  exact (hma n).mul (by simpa only [mul_comm n m] using hnb m)

/-- The pullback of a semiample class along any morphism of schemes is semiample. -/
theorem IsSemiample.pullback {a : LineBundleClass Y} (h : a.IsSemiample) (f : X ⟶ Y) :
    (LineBundleClass.pullback f a).IsSemiample := by
  obtain ⟨n, hn, hgen⟩ := h
  exact ⟨n, hn, by simpa only [pullback_pow] using hgen.pullback f⟩

/-- Along an isomorphism of schemes, the pullback of a class is semiample exactly when the class
is. -/
@[simp]
theorem isSemiample_pullback_iff_of_isIso (f : X ⟶ Y) [IsIso f] {a : LineBundleClass Y} :
    (LineBundleClass.pullback f a).IsSemiample ↔ a.IsSemiample := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pullback f⟩
  simpa only [pullback_comp, IsIso.inv_hom_id, pullback_id] using h.pullback (inv f)

/-- **Semiampleness is tested at points, with finitely many exponents.** A class `a` is semiample as
soon as every point lies in the nonvanishing locus of a global section of `aⁿ`, for a positive
exponent `n` which may depend on the point but takes only finitely many values. -/
theorem isSemiample_iff_exists_finset_forall_exists_nonvanishingLocus {a : LineBundleClass X} :
    a.IsSemiample ↔ ∃ t : Finset ℕ, (∀ n ∈ t, 0 < n) ∧ ∀ x : X, ∃ n ∈ t,
      ∃ (L : InvertibleSheaf X) (_ : mk L = a ^ n) (s : Γ(L.obj, ⊤)),
        x ∈ L.obj.nonvanishingLocus s := by
  refine ⟨fun ⟨n, hn, hgen⟩ ↦ ⟨{n}, by simpa using hn, fun x ↦ ?_⟩, fun ⟨t, ht, h⟩ ↦ ?_⟩
  · obtain ⟨L, hL, hgen⟩ := isGloballyGenerated_iff.mp hgen
    exact ⟨n, Finset.mem_singleton_self n, L, hL, InvertibleSheaf.isGloballyGenerated_iff.mp hgen x⟩
  -- Move the sections to the product of the exponents.
  obtain ⟨M, hM⟩ := mk_surjective (a ^ ∏ n ∈ t, n)
  have ht₀ : 0 < ∏ n ∈ t, n := Finset.prod_pos ht
  refine ⟨∏ n ∈ t, n, ht₀, isGloballyGenerated_iff.mpr
    ⟨M, hM, InvertibleSheaf.isGloballyGenerated_iff.mpr fun x ↦ ?_⟩⟩
  obtain ⟨n, hn, L, hL, s, hs⟩ := h x
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun n ↦ n) hn
  obtain ⟨s', hs'⟩ := InvertibleSheaf.exists_nonvanishingLocus_eq_of_mk_eq_pow
    (Nat.pos_of_mul_pos_left (hm ▸ ht₀)) (by rw [hM, hL, ← pow_mul, hm]) s
  exact ⟨s', hs' ▸ hs⟩

/-- **Semiampleness is tested at points.** On a quasi-compact scheme a class `a` is semiample as
soon as every point lies in the nonvanishing locus of a global section of some positive power of
`a`, which may depend on the point. -/
theorem isSemiample_iff_forall_exists_nonvanishingLocus [CompactSpace X] {a : LineBundleClass X} :
    a.IsSemiample ↔ ∀ x : X, ∃ n : ℕ, 0 < n ∧ ∃ (L : InvertibleSheaf X) (_ : mk L = a ^ n)
      (s : Γ(L.obj, ⊤)), x ∈ L.obj.nonvanishingLocus s := by
  classical
  rw [isSemiample_iff_exists_finset_forall_exists_nonvanishingLocus]
  refine ⟨fun ⟨t, ht, h⟩ x ↦ (h x).imp fun n hn ↦ ⟨ht n hn.1, hn.2⟩, fun h ↦ ?_⟩
  choose n hn L hL s hs using h
  -- Finitely many of the loci cover `X`.
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover
    (fun x ↦ ((L x).obj.nonvanishingLocus (s x) : Set X))
    fun x ↦ ((L x).obj.nonvanishingLocus (s x)).isOpen.mem_nhds (hs x)
  refine ⟨t.image n, by simpa using fun x _ ↦ hn x, fun x ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht.ge (Set.mem_univ x))
  exact ⟨n y, Finset.mem_image_of_mem n hy, L y, hL y, s y, hxy⟩

variable (X) in
/-- The **semiample classes** of `X`, a submonoid of the Picard group. -/
def semiampleClasses : Submonoid (LineBundleClass X) where
  carrier := {a | a.IsSemiample}
  one_mem' := isSemiample_one
  mul_mem' ha hb := IsSemiample.mul ha hb

/-- Membership in the submonoid of semiample classes is semiampleness. -/
@[simp]
theorem mem_semiampleClasses {a : LineBundleClass X} :
    a ∈ semiampleClasses X ↔ a.IsSemiample :=
  Iff.rfl

/-- The classes **semiample at a point** `x` of `X`: the submonoid of the Picard group of the
classes `a` such that a line bundle of class `aⁿ`, for some `n > 0`, has a global section that does
not vanish at `x`. In other words `x` does not lie in the stable base locus of `a`. -/
def semiampleClassesAt (x : X) : Submonoid (LineBundleClass X) where
  carrier := {a | ∃ n : ℕ, 0 < n ∧ ∃ (L : InvertibleSheaf X) (_ : mk L = a ^ n) (s : Γ(L.obj, ⊤)),
    x ∈ L.obj.nonvanishingLocus s}
  one_mem' := by
    obtain ⟨L, hL, hgen⟩ := isGloballyGenerated_iff.mp (isGloballyGenerated_one (X := X))
    obtain ⟨s, hs⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp hgen x
    exact ⟨1, Nat.one_pos, L, by rw [hL, pow_one], s, hs⟩
  mul_mem' := by
    rintro a b ⟨n, hn, L, hL, s, hs⟩ ⟨m, hm, M, hM, t, ht⟩
    obtain ⟨K, hK, u, hu⟩ :=
      InvertibleSheaf.exists_nonvanishingLocus_eq_inf_of_mk_eq_pow hn hm hL hM s t
    exact ⟨n * m, Nat.mul_pos hn hm, K, hK, u, hu ▸ ⟨hs, ht⟩⟩

/-- A class is semiample at `x` when a line bundle representing one of its positive powers has a
global section that does not vanish at `x`. -/
theorem mem_semiampleClassesAt {a : LineBundleClass X} {x : X} :
    a ∈ semiampleClassesAt x ↔ ∃ n : ℕ, 0 < n ∧ ∃ (L : InvertibleSheaf X) (_ : mk L = a ^ n)
      (s : Γ(L.obj, ⊤)), x ∈ L.obj.nonvanishingLocus s :=
  Iff.rfl

/-- A section of a line bundle `L` that does not vanish at `x` shows that `L` is semiample
at `x`. -/
theorem mk_mem_semiampleClassesAt {L : InvertibleSheaf X} {s : Γ(L.obj, ⊤)} {x : X}
    (hs : x ∈ L.obj.nonvanishingLocus s) : mk L ∈ semiampleClassesAt x :=
  ⟨1, Nat.one_pos, L, (pow_one _).symm, s, hs⟩

/-- A positive power `aⁿ` is semiample at `x` exactly when `a` is. -/
@[simp]
theorem pow_mem_semiampleClassesAt_iff {a : LineBundleClass X} {x : X} {n : ℕ} (hn : 0 < n) :
    a ^ n ∈ semiampleClassesAt x ↔ a ∈ semiampleClassesAt x :=
  ⟨fun ⟨m, hm, L, hL, h⟩ ↦ ⟨n * m, Nat.mul_pos hn hm, L, by rwa [pow_mul], h⟩, fun h ↦ pow_mem h n⟩

/-- If `a` is semiample at `f x`, then its pullback along `f` is semiample at `x`. -/
theorem pullback_mem_semiampleClassesAt {f : X ⟶ Y} {a : LineBundleClass Y} {x : X}
    (h : a ∈ semiampleClassesAt (f x)) : LineBundleClass.pullback f a ∈ semiampleClassesAt x := by
  obtain ⟨n, hn, L, hL, s, hs⟩ := h
  exact ⟨n, hn, (InvertibleSheaf.pullback f).obj L, by rw [← pullback_mk, hL, pullback_pow],
    f.pullbackSections L.obj ⊤ s, (Scheme.Hom.nonvanishingLocus_pullbackSections f s).ge hs⟩

/-- Along an isomorphism of schemes `f`, the pullback of a class is semiample at `x` exactly when
the class is semiample at `f x`. -/
@[simp]
theorem pullback_mem_semiampleClassesAt_iff_of_isIso (f : X ⟶ Y) [IsIso f] {a : LineBundleClass Y}
    {x : X} : LineBundleClass.pullback f a ∈ semiampleClassesAt x ↔
      a ∈ semiampleClassesAt (f x) := by
  refine ⟨fun h ↦ ?_, pullback_mem_semiampleClassesAt⟩
  have h' : LineBundleClass.pullback f a ∈ semiampleClassesAt (inv f (f x)) := by
    simpa [← Scheme.Hom.comp_apply] using h
  simpa only [pullback_comp, IsIso.inv_hom_id, pullback_id] using
    pullback_mem_semiampleClassesAt h'

/-- A semiample class is semiample at every point. -/
theorem IsSemiample.mem_semiampleClassesAt {a : LineBundleClass X} (h : a.IsSemiample) (x : X) :
    a ∈ semiampleClassesAt x := by
  obtain ⟨t, ht, h⟩ := isSemiample_iff_exists_finset_forall_exists_nonvanishingLocus.mp h
  exact (h x).imp fun n hn ↦ ⟨ht n hn.1, hn.2⟩

variable (X) in
/-- On a quasi-compact scheme a class is semiample exactly when it is semiample at every point. -/
theorem semiampleClasses_eq_iInf [CompactSpace X] :
    semiampleClasses X = ⨅ x : X, semiampleClassesAt x := by
  ext a
  simp only [mem_semiampleClasses, Submonoid.mem_iInf, mem_semiampleClassesAt,
    isSemiample_iff_forall_exists_nonvanishingLocus]

/-- Let the classes `a i`, for `i` in a finite set `s`, be semiample at `x`. Then some positive
power of a product `∏ aᵢ ^ vᵢ` with positive exponents is the product of any other `∏ aᵢ ^ wᵢ` and a
class semiample at `x`. -/
theorem exists_mem_semiampleClassesAt_prod_pow_pow_eq_mul {ι : Type*} {s : Finset ι}
    {a : ι → LineBundleClass X} {v : ι → ℕ} (w : ι → ℕ) (hv : ∀ i ∈ s, 0 < v i) {x : X}
    (ha : ∀ i ∈ s, a i ∈ semiampleClassesAt x) :
    ∃ n : ℕ, 0 < n ∧ ∃ b ∈ semiampleClassesAt x,
      (∏ i ∈ s, a i ^ v i) ^ n = (∏ i ∈ s, a i ^ w i) * b := by
  refine ⟨s.sup w + 1, Nat.succ_pos _, ∏ i ∈ s, a i ^ (v i * (s.sup w + 1) - w i),
    prod_mem fun i hi ↦ pow_mem (ha i hi) _, ?_⟩
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [← pow_mul, ← pow_add, Nat.add_sub_cancel']
  exact ((Finset.le_sup hi).trans (Nat.le_succ _)).trans (Nat.le_mul_of_pos_left _ (hv i hi))

variable (X) in
/-- Globally generated classes are semiample. -/
theorem globallyGeneratedClasses_le_semiampleClasses :
    globallyGeneratedClasses X ≤ semiampleClasses X :=
  fun _ ha ↦ (mem_globallyGeneratedClasses.mp ha).isSemiample

/-- **Serre's global generation theorem on classes.** If `a` is ample, then for every class `b`
the twist `b * aⁿ` is globally generated for all sufficiently large `n`. -/
theorem IsAmple.eventually_isGloballyGenerated_mul_pow {a : LineBundleClass X} (h : a.IsAmple)
    (b : LineBundleClass X) : ∀ᶠ n : ℕ in Filter.atTop, (b * a ^ n).IsGloballyGenerated := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  obtain ⟨K, rfl⟩ := mk_surjective b
  obtain ⟨n₀, hn₀⟩ := L.exists_isGloballyGenerated_tensorProduct_tensorPow h K
  refine Filter.eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩
  rw [← mk_tensorPow, ← mk_tensorProduct, isGloballyGenerated_mk_iff]
  exact hn₀ n hn

/-- **Ample classes are semiample.** By Serre's global generation theorem, high powers of an ample
line bundle are globally generated. -/
theorem IsAmple.isSemiample {a : LineBundleClass X} (h : a.IsAmple) : a.IsSemiample := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  obtain ⟨n₀, hn₀⟩ := L.exists_isGloballyGenerated_tensorPow h
  refine ⟨n₀ + 1, n₀.succ_pos, ?_⟩
  rw [← mk_tensorPow, isGloballyGenerated_mk_iff]
  exact hn₀ (n₀ + 1) n₀.le_succ

/-- An ample class times a semiample class is ample. -/
theorem IsAmple.mul_of_isSemiample {a b : LineBundleClass X} (ha : a.IsAmple)
    (hb : b.IsSemiample) : (a * b).IsAmple := by
  have := ha.compactSpace
  exact ha.mul_of_forall_exists_nonvanishingLocus
    (isSemiample_iff_forall_exists_nonvanishingLocus.mp hb)

/-! ### Flat base change -/

section BaseChange

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))] [CompactSpace X] [QuasiSeparatedSpace X]
  {g : Y ⟶ X} (H : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R S))))

include H in
/-- **Semiampleness descends along flat surjective base change.** Let `X` be a quasi-compact
quasi-separated scheme over `R`, let `R → S` be flat and let `g : Y = X ×_R S ⟶ X` be the base
change, assumed surjective. If the pullback of a class `a` on `X` is semiample, then so is `a`. -/
theorem IsSemiample.of_pullback [Module.Flat R S] [Surjective g] {a : LineBundleClass X}
    (h : (LineBundleClass.pullback g a).IsSemiample) : a.IsSemiample := by
  -- A globally generated positive power of the pullback is the pullback of the same power of `a`.
  obtain ⟨n, hn, hgen⟩ := h
  rw [← pullback_pow] at hgen
  exact ⟨n, hn, hgen.of_pullback H⟩

include H in
/-- **Semiampleness is tested after faithfully flat base change.** Let `X` be a quasi-compact
quasi-separated scheme over `R`, let `R → S` be faithfully flat and let `g : Y = X ×_R S ⟶ X` be
the base change. A class `a` on `X` is semiample exactly when its pullback to `Y` is. In
particular, for a quasi-compact quasi-separated scheme `X` over a field `k` and any field extension
`K / k`, a line bundle `L` on `X` is semiample exactly when its base change `L_K` to `X_K` is. -/
theorem isSemiample_pullback_iff_of_isPullback [Module.FaithfullyFlat R S]
    {a : LineBundleClass X} :
    (LineBundleClass.pullback g a).IsSemiample ↔ a.IsSemiample := by
  refine ⟨fun ⟨n, hn, hgen⟩ ↦ ⟨n, hn, ?_⟩, fun h ↦ h.pullback g⟩
  rwa [← pullback_pow, isGloballyGenerated_pullback_iff_of_isPullback H] at hgen

end BaseChange

/-! ### Nefness -/

section Nef

variable (k : Type u) [Field k] (x : X ⟶ Spec (.of k))

/-- **Globally generated classes are nef.** Over `x`, a globally generated class has nonnegative
intersection number with every integral closed curve in `X` proper over `k`. -/
theorem IsGloballyGenerated.isNef {a : LineBundleClass X} (h : a.IsGloballyGenerated) :
    a.IsNef k x := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  have hL := isGloballyGenerated_mk_iff.mp h
  refine (isNef_iff k x _).mpr fun C _ _ _ i _ _ hdim ↦ ?_
  have : RelativeDimensionLE 1 (C ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hdim.le
  obtain ⟨s, hs⟩ := InvertibleSheaf.isGloballyGenerated_iff.mp (hL.pullback i) (genericPoint C)
  have hs₀ : s ≠ 0 := by
    rintro rfl
    simp [Scheme.Modules.nonvanishingLocus_zero] at hs
  rw [intersectionNumber_def, pullback_mk, eulerDegree_mk]
  exact InvertibleSheaf.eulerDegree_nonneg_of_ne_zero k _ s hs₀

/-- **Semiample classes are nef**: a positive power is globally generated, hence nef. -/
theorem IsSemiample.isNef {a : LineBundleClass X} (h : a.IsSemiample) : a.IsNef k x := by
  obtain ⟨n, hn, hgen⟩ := h
  exact (isNef_pow_iff hn.ne').mp (hgen.isNef k x)

/-- Ample classes are nef. -/
theorem IsAmple.isNef {a : LineBundleClass X} (h : a.IsAmple) : a.IsNef k x :=
  h.isSemiample.isNef k x

/-- Twisting any class by a sufficiently high power of an ample class makes it nef. -/
theorem IsAmple.eventually_isNef_mul_pow {a : LineBundleClass X} (h : a.IsAmple)
    (b : LineBundleClass X) : ∀ᶠ n : ℕ in Filter.atTop, (b * a ^ n).IsNef k x :=
  (h.eventually_isGloballyGenerated_mul_pow b).mono fun _ hn ↦ hn.isNef k x

/-- The semiample classes are contained in the nef classes. -/
theorem semiampleClasses_le_nefClasses : semiampleClasses X ≤ nefClasses k x :=
  fun _ ha ↦ mem_nefClasses.mpr (IsSemiample.isNef k x ha)

end Nef

end LineBundleClass

namespace projectiveLine

variable (k : Type u) [Field k]

/-- **Semiampleness on the projective line.** The class of the twisting sheaf `𝒪(n)` on `ℙ¹_k`,
which is `(picardDegreeEquiv k).symm n`, is semiample exactly when `n ≥ 0`. For `n ≥ 0` it is
globally generated; for `n < 0` it is not even nef. -/
theorem isSemiample_picardDegreeEquiv_symm_iff (n : ℤ) :
    ((picardDegreeEquiv k).symm n).toMul.IsSemiample ↔ 0 ≤ n := by
  refine ⟨fun h ↦ (isNef_picardDegreeEquiv_symm_iff k n).mp
    (h.isNef k (projectiveLine k ↘ Spec (.of k))), fun hn ↦ ?_⟩
  obtain ⟨L, hL⟩ := LineBundleClass.mk_surjective ((picardDegreeEquiv k).symm n).toMul
  have hdeg : L.eulerDegree k = n := by
    rw [← LineBundleClass.eulerDegree_mk, hL, ← picardDegreeEquiv_apply,
      AddEquiv.apply_symm_apply]
  rw [← hL]
  exact (LineBundleClass.isGloballyGenerated_mk_iff.mpr
    (isGloballyGenerated_of_nonneg_eulerDegree k L (hdeg ▸ hn))).isSemiample

end projectiveLine

end TauCeti.AlgebraicGeometry
