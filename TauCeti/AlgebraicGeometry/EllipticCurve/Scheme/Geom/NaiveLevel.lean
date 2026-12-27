/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.Algebra.Group.NodupMultiples
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion.Equalizer
import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.Torsion.Etale.Locus
import TauCeti.AlgebraicGeometry.EqualizerCarrier
import TauCeti.AlgebraicGeometry.GroupScheme.Constant.Sections
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.Data.ZMod.MonoidHomEquiv

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.FieldPoints.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.BaseChange.Points
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.PointsDivisor
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ZModProdAut
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic

/-!
# Naive level structures on an elliptic curve

Let `E` be an elliptic curve over a scheme `S` and `A` a group. A homomorphism `φ : A →* E(S)` to
the group of `S`-points of `E` is **injective on every fibre**
(`EllipticCurveGeom.IsFiberwiseInjective`) when for every `a ≠ 1` in `A` the section `φ a` misses
the zero section at every point of `S`. Equivalently, for every point `s` of `S`, the composite of
`φ` with restriction to the fibre of `E` over the residue field `κ(s)` is injective
(`EllipticCurveGeom.isFiberwiseInjective_iff_forall_residueField`), and then so is its composite
with restriction to the fibre over any field-valued point of `S`, in particular over every geometric
point (`EllipticCurveGeom.IsFiberwiseInjective.injective_pointsPullback`).

For `A = ℤ/Nℤ` with `N ≠ 0` such a homomorphism is an `S`-point `P` of `E[N]` that has exact order
`N` in every geometric fibre: none of `P, 2P, …, (N - 1)P` meets the zero section
(`EllipticCurveGeom.isFiberwiseInjective_zmod_iff`). For `A = (ℤ/Nℤ)²` it is a pair `(P, Q)` of
`S`-points of `E[N]` none of whose combinations `aP + bQ` with `(a, b) ≠ 0` meets the zero section
(`EllipticCurveGeom.isFiberwiseInjective_zmod_prod_iff`), that is, a basis of the `N`-torsion in
every geometric fibre in which `N` is invertible. For `N ≠ 0`, such a pair exists only where `N` is
invertible: if `φ : (ℤ/Nℤ)² →* E(S)` is injective on every fibre, then `N` is nonzero in every
residue field of `S`
(`EllipticCurveGeom.IsFiberwiseInjective.natCast_residueField_ne_zero`), because over a field in
which `N` vanishes `E[N]` has fewer than `N²` points
(`EllipticCurveGeom.natCast_ne_zero_of_injective`). Over a separably closed field in which `N` is
invertible, the injective homomorphisms `(ℤ/Nℤ)² →* E(K)` are exactly those with image `E[N](K)`
(`EllipticCurveGeom.isFiberwiseInjective_iff_range_eq_ker`), every elliptic curve there has
one (`EllipticCurveGeom.exists_isFiberwiseInjective`), and any two differ by a unique matrix in
`GL₂(ℤ/Nℤ)` acting on `(ℤ/Nℤ)²` (`EllipticCurveGeom.IsFiberwiseInjective.existsUnique_eq_comp`).
Over a base on which `N` is invertible these are the naive `[Γ₁(N)]`- and `[Γ(N)]`-structures,
which are compared with Drinfeld level structures in Katz–Mazur §3.7.

The condition is pointwise, so it is stable under arbitrary base change
(`EllipticCurveGeom.IsFiberwiseInjective.pointsPullback`), and it descends along surjective base
changes (`EllipticCurveGeom.isFiberwiseInjective_pointsPullback_iff`). The key input is that a base
changed point meets the zero section exactly over the points where the original point does
(`EllipticCurveGeom.pointsPullback_left_apply_eq_zero_iff`), and over a field a point is zero
exactly when it meets the zero section (`EllipticCurveGeom.eq_one_iff_left_apply_eq_zero`).

For a finite group `A` and a homomorphism `u : A →* E(H)` to the points of `E` with values in a
scheme `H` over `S`, the points of `H` at which `u` is injective on the fibre form an open subset,
the **naive locus** of `u` (`EllipticCurveGeom.naiveLocus`), since the zero section has closed
image. When `u` is universal among homomorphisms from `A`, as the universal pair of points of
`E[N]` is for `A = (ℤ/Nℤ)²`, the naive locus represents the naive `A`-structures. If `N` is
invertible on `S` and every point `u a` is killed by `N`, the naive locus is also closed
(`EllipticCurveGeom.isClopen_naiveLocus`), because two points killed by `N` agree on an open and
closed set; so it is finite over `S` when `H` is (`EllipticCurveGeom.isFinite_naiveLocusOver_hom`).

The group law on points of `E` is written multiplicatively, following `EllipticCurveGeom.mulBy`.

## Main definitions

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsFiberwiseInjective E φ`: the homomorphism
  `φ : A →* E(S)` is injective on every fibre of `E` over `S`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.naiveLocus u`: the points of `H` at which
  `u : A →* E(H)` is injective on the fibre; `naiveLocusOpens u` and `naiveLocusOver u` are the
  corresponding open subscheme of `H` and scheme over `S`, for finite `A`.

## Main results

* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isFiberwiseInjective_iff_injective`: over a field,
  injectivity on fibres is injectivity.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsFiberwiseInjective.pointsPullback`: injectivity
  on fibres is stable under base change.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsFiberwiseInjective.eq_of_comp_left_eq`: points
  in the image of a homomorphism injective on every fibre are distinguished by every field-valued
  point of the base.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsFiberwiseInjective.left_apply_injective` and
  `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsFiberwiseInjective.disjoint_range`: distinct
  indices give distinct points in each fibre and disjoint section images.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isFiberwiseInjective_iff_forall_residueField`:
  injectivity on fibres is injectivity on the fibre over every residue field.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.nodup_left_apply_iff`: the five sections
  `0, P, -P, nP, -nP` are pairwise distinct at a point exactly when none of `2nP`, `(n - 1)P` and
  `(n + 1)P` meets the zero section there.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isOpen_naiveLocus`: for finite `A`, the naive locus
  is open, and `range_left_subset_naiveLocus_iff` characterises the points landing in it.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isClopen_naiveLocus` and
  `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isFinite_naiveLocusOver_hom`: where `N` is
  invertible and `u` takes values killed by `N`, the naive locus is open and closed, and finite
  over `S` when `H` is.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isFiberwiseInjective_zmod_iff`: the naive
  `[Γ₁(N)]` condition, as `kP` missing the zero section for `0 < k < N`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isFiberwiseInjective_zmod_prod_iff`: the naive
  `[Γ(N)]` condition, as `aP + bQ` missing the zero section for `(a, b) ≠ 0`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isFiberwiseInjective_zmod_three_prod_iff`: the naive
  `[Γ(3)]` condition, as `P` and `Q` missing the zero section and `Q` differing from `±P` at every
  point.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.natCast_ne_zero_of_injective` and
  `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsFiberwiseInjective.natCast_residueField_ne_zero`:
  for `N ≠ 0`, a naive `[Γ(N)]`-structure over a field forces `N` to be nonzero in that field, so
  one over a scheme `S` forces `N` to be nonzero in every residue field of `S`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.isFiberwiseInjective_iff_range_eq_ker`: over a
  separably closed field in which `N` is invertible, the naive `[Γ(N)]`-structures are the bases of
  `E[N](K)`.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsFiberwiseInjective.existsUnique_eq_comp`:
  there, `GL₂(ℤ/Nℤ)` acts simply transitively on the naive `[Γ(N)]`-structures.
* `TauCeti.AlgebraicGeometry.EllipticCurveGeom.IsFiberwiseInjective.exists_opens_ι_comp_eq`: over
  any base and for `N ≠ 0`, a homomorphism from a finite group with values killed by `N` is locally
  a combination of a naive `[Γ(N)]`-structure.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §3.7 (naive level structures
  where `N` is invertible) and 2.3.1.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj

universe u

namespace TauCeti.AlgebraicGeometry.EllipticCurveGeom

/-! ### Homomorphisms injective on every fibre -/

variable {S : Scheme.{u}} (E : EllipticCurveGeom S) {A : Type*} [Group A]

/-- A homomorphism `φ : A →* E(S)` from a group `A` to the group of `S`-points of an elliptic curve
`E` over `S` is **injective on every fibre** when, for every `a ≠ 1`, the section `φ a` of `E`
misses the zero section at every point of `S`: equivalently, `φ` followed by restriction to the
fibre of `E` over every field-valued point of `S` is injective
(`isFiberwiseInjective_iff_forall_residueField`, `IsFiberwiseInjective.injective_pointsPullback`).

For `A = ℤ/Nℤ` and `A = (ℤ/Nℤ)²`, over a base on which `N` is invertible, these are the naive
`[Γ₁(N)]`- and `[Γ(N)]`-structures on `E`. -/
def IsFiberwiseInjective (φ : A →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) : Prop :=
  ∀ (a : A) (s : S), (φ a).left s = E.zero s → a = 1

variable {E} {φ : A →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)}

/-- A homomorphism is injective on every fibre exactly when the image of every `a ≠ 1` misses the
zero section everywhere. -/
theorem isFiberwiseInjective_iff :
    E.IsFiberwiseInjective φ ↔ ∀ a, a ≠ 1 → ∀ s : S, (φ a).left s ≠ E.zero s :=
  ⟨fun h a ha s hs ↦ ha (h a s hs), fun h a s hs ↦ by_contra fun ha ↦ h a ha s hs⟩

/-- **Injectivity on fibres is stable under base change.** -/
theorem IsFiberwiseInjective.pointsPullback {S' : Scheme.{u}} {E' : EllipticCurveGeom S'}
    {g : E'.carrier ⟶ E.carrier} {f : S' ⟶ S}
    (hg : IsPullback g E'.structureMap E.structureMap f) (h0 : E'.zero ≫ g = f ≫ E.zero)
    (h : E.IsFiberwiseInjective φ) : E'.IsFiberwiseInjective ((pointsPullback hg h0).comp φ) :=
  fun a s' ha ↦ h a (f s') ((pointsPullback_left_apply_eq_zero_iff hg h0 _ s').mp ha)

/-- **Injectivity on fibres descends along surjective base changes.** -/
theorem isFiberwiseInjective_pointsPullback_iff {S' : Scheme.{u}} {E' : EllipticCurveGeom S'}
    {g : E'.carrier ⟶ E.carrier} {f : S' ⟶ S}
    (hg : IsPullback g E'.structureMap E.structureMap f) (h0 : E'.zero ≫ g = f ≫ E.zero)
    (hf : Function.Surjective f) :
    E'.IsFiberwiseInjective ((pointsPullback hg h0).comp φ) ↔ E.IsFiberwiseInjective φ := by
  refine ⟨fun h a s hs ↦ ?_, fun h ↦ h.pointsPullback hg h0⟩
  obtain ⟨s', rfl⟩ := hf s
  exact h a s' ((pointsPullback_left_apply_eq_zero_iff hg h0 _ s').mpr hs)

/-- Restricting a homomorphism injective on every fibre along an injective homomorphism gives a
homomorphism injective on every fibre. -/
theorem IsFiberwiseInjective.comp {A' : Type*} [Group A'] (h : E.IsFiberwiseInjective φ)
    {ψ : A' →* A} (hψ : Function.Injective ψ) : E.IsFiberwiseInjective (φ.comp ψ) :=
  fun a s ha ↦ hψ ((h (ψ a) s ha).trans (map_one ψ).symm)

/-- Over a nonempty base, a homomorphism injective on every fibre is injective. -/
theorem IsFiberwiseInjective.injective [Nonempty S] (h : E.IsFiberwiseInjective φ) :
    Function.Injective φ := by
  obtain ⟨s⟩ := ‹Nonempty S›
  refine (injective_iff_map_eq_one φ).mpr fun a ha ↦ h a s ?_
  simp [ha]

/-! ### The naive locus -/

section NaiveLocus

variable {H : Over S} (u : A →* (H ⟶ Over.mk E.structureMap))

/-- **The naive locus of a family of homomorphisms.** For an elliptic curve `E` over a scheme `S`, a
scheme `H` over `S` and a homomorphism `u : A →* E(H)` to the group of points of `E` with values in
`H`, the set of points `h` of `H` at which `u` is injective on the fibre: for every `a ≠ 1`, the
point `u a` misses the zero section of `E` at `h`. -/
def naiveLocus : Set H.left :=
  {h | ∀ a, a ≠ 1 → (u a).left h ≠ E.zero (H.hom h)}

/-- The defining condition of the naive locus. -/
@[simp]
theorem mem_naiveLocus_iff {h : H.left} :
    h ∈ naiveLocus u ↔ ∀ a, a ≠ 1 → (u a).left h ≠ E.zero (H.hom h) :=
  Iff.rfl

/-- For a finite group `A`, the naive locus is open: it is the complement of the finitely many
closed sets where some `u a` with `a ≠ 1` meets the closed image of the zero section. -/
theorem isOpen_naiveLocus [Finite A] : IsOpen (naiveLocus u) := by
  have h : naiveLocus u = ⋂ a ∈ {a : A | a ≠ 1}, ((u a).left ⁻¹' Set.range E.zero)ᶜ := by
    ext h
    simp only [naiveLocus, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, Set.mem_preimage]
    exact forall₂_congr fun a _ ↦ (left_apply_mem_range_zero_iff (u a) h).not.symm
  rw [h]
  exact (Set.toFinite _).isOpen_biInter fun a _ ↦
    (E.zero.isClosedEmbedding.isClosed_range.preimage (u a).left.continuous).isOpen_compl

/-- A point `x` of `H` with values in a scheme `T` over `S` lands in the naive locus of `u` exactly
when, for every `a ≠ 1`, the point `x ≫ u a` of `E` misses the zero section at every point
of `T`. -/
theorem range_left_subset_naiveLocus_iff {T : Over S} (x : T ⟶ H) :
    Set.range x.left ⊆ naiveLocus u ↔
      ∀ a, a ≠ 1 → ∀ t, (x ≫ u a).left t ≠ E.zero (T.hom t) := by
  have hx (t : T.left) : H.hom (x.left t) = T.hom t := by
    rw [← Scheme.Hom.comp_apply, Over.w x]
  simp only [Set.range_subset_iff, mem_naiveLocus_iff, Over.comp_left, Scheme.Hom.comp_apply, hx]
  exact ⟨fun h a ha t ↦ h t a ha, fun h t a ha ↦ h a ha t⟩

/-- The naive locus of `u`, for a finite group `A`, as an open subscheme of `H`. -/
def naiveLocusOpens [Finite A] : H.left.Opens :=
  ⟨naiveLocus u, isOpen_naiveLocus u⟩

@[simp]
theorem coe_naiveLocusOpens [Finite A] : (naiveLocusOpens u : Set H.left) = naiveLocus u :=
  (rfl)

/-- The naive locus of `u`, for a finite group `A`, as a scheme over `S`. -/
noncomputable abbrev naiveLocusOver [Finite A] : Over S :=
  Over.mk ((naiveLocusOpens u).ι ≫ H.hom)

/-- The inclusion of the naive locus of `u` into `H`, an open immersion. -/
noncomputable def naiveLocusι [Finite A] : naiveLocusOver u ⟶ H :=
  Over.homMk (naiveLocusOpens u).ι rfl

@[simp]
theorem naiveLocusι_left [Finite A] : (naiveLocusι u).left = (naiveLocusOpens u).ι :=
  (rfl)

instance [Finite A] : IsOpenImmersion (naiveLocusι u).left :=
  inferInstanceAs (IsOpenImmersion (naiveLocusOpens u).ι)

instance [Finite A] : Mono (naiveLocusι u) :=
  (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono (naiveLocusOpens u).ι))

/-- The naive locus of `u` has, over `S`, every property of morphisms of schemes which is stable
under composition, holds for open immersions and holds for `H`. -/
theorem naiveLocusOver_hom_mem [Finite A] {W : MorphismProperty Scheme.{u}}
    [W.IsStableUnderComposition] (hW : @IsOpenImmersion ≤ W) (h : W H.hom) :
    W (naiveLocusOver u).hom :=
  W.comp_mem _ _ (hW _ inferInstance) h

/-- **The naive locus is closed where `N` is invertible.** If the natural number `N` is invertible
in every residue field of `S` and every point `u a` is killed by `N`, then the naive locus of `u` is
open and closed in `H`, for a finite group `A`. Each point `u a` with `a ≠ 1` meets the zero section
on the set where it agrees with the zero point, and two points killed by `N` agree on an open and
closed set (`EllipticCurveGeom.isClopen_range_equalizer_ι_left_of_mulBy_eq_one`). -/
theorem isClopen_naiveLocus [Finite A] {N : ℕ} (hN : ∀ s : S, (N : S.residueField s) ≠ 0)
    (hu : ∀ a, u a ^ N = 1) : IsClopen (naiveLocus u) := by
  have h : naiveLocus u = ⋂ (a : A) (_ : a ≠ 1), (Set.range (equalizer.ι (u a) 1).left)ᶜ := by
    ext h
    simp [range_equalizer_ι_left_one]
  rw [h]
  refine isClopen_iInter_of_finite fun a ↦ isClopen_iInter_of_finite fun _ ↦
    (E.isClopen_range_equalizer_ι_left_of_mulBy_eq_one (n := N) (fun s ↦ ?_) ?_ (by simp)).compl
  · exact_mod_cast hN s
  · rw [comp_mulBy, zpow_natCast, hu a]

/-- Where `N` is invertible and every point `u a` is killed by `N`, the inclusion of the naive locus
of `u` into `H` is a closed immersion as well as an open immersion. -/
theorem isClosedImmersion_naiveLocusι_left [Finite A] {N : ℕ}
    (hN : ∀ s : S, (N : S.residueField s) ≠ 0) (hu : ∀ a, u a ^ N = 1) :
    IsClosedImmersion (naiveLocusι u).left := by
  rw [naiveLocusι_left]
  exact (Scheme.Opens.isClosedImmersion_ι_iff _).mpr
    (by rw [coe_naiveLocusOpens]; exact (isClopen_naiveLocus u hN hu).isClosed)

/-- **The naive locus is finite where `N` is invertible.** If `H` is finite over `S`, the natural
number `N` is invertible in every residue field of `S` and every point `u a` is killed by `N`, then
the naive locus of `u` is finite over `S`, for a finite group `A`: it is a closed subscheme of
`H`. -/
theorem isFinite_naiveLocusOver_hom [Finite A] {N : ℕ} (hN : ∀ s : S, (N : S.residueField s) ≠ 0)
    (hu : ∀ a, u a ^ N = 1) [IsFinite H.hom] : IsFinite (naiveLocusOver u).hom := by
  have := isClosedImmersion_naiveLocusι_left u hN hu
  rw [naiveLocusι_left] at this
  dsimp only [naiveLocusOver, Over.mk_hom]
  infer_instance

end NaiveLocus

/-! ### Over a field -/

section Field

variable {K : Type u} [Field K] (E : EllipticCurveGeom (Spec (.of K)))

/-- **Over a field, injectivity on fibres is injectivity.** -/
theorem isFiberwiseInjective_iff_injective
    (φ : A →* (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap)) :
    E.IsFiberwiseInjective φ ↔ Function.Injective φ := by
  obtain ⟨p⟩ : Nonempty (Spec (.of K)) := inferInstance
  rw [injective_iff_map_eq_one]
  exact ⟨fun h a ha ↦ h a p ((E.eq_one_iff_left_apply_eq_zero _ p).mp ha),
    fun h a s hs ↦ h a ((E.eq_one_iff_left_apply_eq_zero _ s).mpr hs)⟩

end Field

/-- **Injectivity on the fibre over a field-valued point.** If `φ : A →* E(S)` is injective on
every fibre, then for every point `t` of `S` with values in a field `K`, in particular every
geometric point, `φ` followed by restriction to the fibre of `E` over `t` is injective. -/
theorem IsFiberwiseInjective.injective_pointsPullback (h : E.IsFiberwiseInjective φ)
    {K : Type u} [Field K] {E' : EllipticCurveGeom (Spec (.of K))} {g : E'.carrier ⟶ E.carrier}
    {t : Spec (.of K) ⟶ S} (hg : IsPullback g E'.structureMap E.structureMap t)
    (h0 : E'.zero ≫ g = t ≫ E.zero) :
    Function.Injective ((EllipticCurveGeom.pointsPullback hg h0).comp φ) :=
  (E'.isFiberwiseInjective_iff_injective _).mp (h.pointsPullback hg h0)

/-- **Groups killed by a nonzero integer which embed fibrewise are finite.** If `φ : A →* E(S)` is
injective on every fibre, `S` is nonempty and `A` is killed by `n ≠ 0`, then `A` is finite: it
embeds in the `n`-torsion of a fibre. -/
theorem IsFiberwiseInjective.finite_of_forall_pow_eq_one [Nonempty S]
    (h : E.IsFiberwiseInjective φ) {n : ℕ} (hn : n ≠ 0) (hA : ∀ a : A, a ^ n = 1) : Finite A := by
  obtain ⟨s⟩ := ‹Nonempty S›
  let t : Spec (.of (AlgebraicClosure (S.residueField s))) ⟶ S := S.fromSpecAlgebraicClosure s
  let E' := E.baseChange t
  let π := EllipticCurveGeom.pointsPullback (E.isPullback_baseChange t) (by simp)
  have hinj : Function.Injective (π.comp φ) :=
    h.injective_pointsPullback (E.isPullback_baseChange t) (by simp)
  have := E'.finite_comp_mulBy_eq_one (n := n) (by exact_mod_cast hn)
  refine .of_injective (fun a ↦ (⟨π.comp φ a, ?_⟩ : {x // x ≫ E'.mulBy n = 1}))
    fun a b hab ↦ hinj (congrArg Subtype.val hab)
  rw [comp_mulBy, zpow_natCast, ← map_pow, hA, map_one]

/-- **Points of a fibrewise injective homomorphism are distinguished on field points.** If
`φ : A →* E(S)` is injective on every fibre and `φ c₁`, `φ c₂` agree after composition with a
point `t : Spec K ⟶ S` with values in a field, then `c₁ = c₂`. -/
theorem IsFiberwiseInjective.eq_of_comp_left_eq (hφ : E.IsFiberwiseInjective φ) {K : Type u}
    [Field K] (t : Spec (.of K) ⟶ S) {c₁ c₂ : A}
    (h : t ≫ (φ c₁).left = t ≫ (φ c₂).left) : c₁ = c₂ :=
  hφ.injective_pointsPullback (E.isPullback_baseChange t) (by simp)
    ((eq_pointsPullback_iff _ _).mpr (by rw [MonoidHom.comp_apply, pointsPullback_left_comp, h]))

/-- The underlying points of a fibrewise injective family of sections are distinct over each
point of the base. -/
theorem IsFiberwiseInjective.left_apply_injective (h : E.IsFiberwiseInjective φ) (s : S) :
    Function.Injective (fun a ↦ (φ a).left s) := by
  refine GroupScheme.left_apply_injective_of_forall_eq_one (fun a s hs ↦ h a s ?_) s
  simpa [hom_one_left] using hs

/-- Distinct sections of a fibrewise injective family have disjoint images. -/
theorem IsFiberwiseInjective.disjoint_range (h : E.IsFiberwiseInjective φ) {a b : A}
    (hab : a ≠ b) : Disjoint (Set.range (φ a).left) (Set.range (φ b).left) :=
  (disjoint_range_left_iff _ _).mpr fun s hs ↦ hab (h.left_apply_injective s hs)

/-- The divisor of a fibrewise injective finite family is the scheme-theoretic union of its
disjoint sections. -/
theorem IsFiberwiseInjective.pointsDivisor_eq_iInf_ker [Fintype A]
    (hφ : E.IsFiberwiseInjective φ) : E.pointsDivisor φ = ⨅ a, (φ a).left.ker := by
  rw [pointsDivisor_def]
  refine (Scheme.IdealSheafData.prod_eq_iInf_of_pairwise_disjoint_support
    fun a _ b _ hab ↦ ?_).trans (by simp)
  apply disjoint_iff.mpr
  apply SetLike.coe_injective
  simpa only [Set.bot_eq_empty, TopologicalSpace.Closeds.coe_inf,
    TopologicalSpace.Closeds.coe_bot, coe_support_ker_left] using
    (hφ.disjoint_range hab).eq_bot

/-- The divisor of a fibrewise injective finite family killed by `N` is contained in `E[N]`,
expressed as the reverse inclusion of ideal sheaves. -/
theorem IsFiberwiseInjective.ker_torsionι_left_le_pointsDivisor [Fintype A]
    (hφ : E.IsFiberwiseInjective φ) {N : ℕ} (hkill : ∀ a, φ a ^ N = 1) :
    (E.torsionι N).left.ker ≤ E.pointsDivisor φ := by
  rw [hφ.pointsDivisor_eq_iInf_ker]
  refine le_iInf fun a ↦ ?_
  have hx : φ a ≫ E.mulBy N = 1 := by rw [comp_mulBy, zpow_natCast, hkill]
  simpa [← Over.comp_left, E.torsionLift_torsionι (φ a) hx] using
    Scheme.Hom.le_ker_comp (E.torsionLift (φ a) hx).left (E.torsionι N).left

/-- **Points agree on the fibre over a point exactly when they agree there.** Two `S`-points `P`
and `Q` of `E` have the same base change to the fibre `E_{κ(s)}` of `E` over the residue field
`κ(s)` of a point `s` of `S` exactly when `P` and `Q` take the same value at `s`. -/
theorem pointsPullback_fromSpecResidueField_eq_iff (P Q : 𝟙_ (Over S) ⟶ Over.mk E.structureMap)
    (s : S) :
    pointsPullback (E.isPullback_baseChange (S.fromSpecResidueField s)) (by simp) P =
        pointsPullback (E.isPullback_baseChange (S.fromSpecResidueField s)) (by simp) Q ↔
      P.left s = Q.left s := by
  rw [eq_comm, eq_pointsPullback_iff, pointsPullback_left_comp, eq_comm]
  exact ((left_apply_eq_iff_comp_eq P Q s).trans Over.OverMorphism.ext_iff).symm

/-- **When the five sections `0, P, -P, nP, -nP` are pairwise distinct at a point**: for an
`S`-point `P` of `E` and a point `s` of `S`, the values at `s` of the zero section and of `P`, `-P`,
`nP` and `-nP` are pairwise distinct exactly when none of `2nP`, `(n - 1)P` and `(n + 1)P` meets the
zero section at `s`. -/
theorem nodup_left_apply_iff (P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) (n : ℕ) (s : S) :
    [E.zero s, P.left s, P⁻¹.left s, (P ^ n).left s, (P ^ n)⁻¹.left s].Nodup ↔
      (P ^ (2 * n)).left s ≠ E.zero s ∧ (P ^ (n - 1)).left s ≠ E.zero s ∧
        (P ^ (n + 1)).left s ≠ E.zero s := by
  -- compare in the group of points of the fibre over `κ(s)`
  let ψ := pointsPullback (E.isPullback_baseChange (S.fromSpecResidueField s)) (by simp)
  have hψ (Q Q' : 𝟙_ (Over S) ⟶ Over.mk E.structureMap) : ψ Q = ψ Q' ↔ Q.left s = Q'.left s :=
    pointsPullback_fromSpecResidueField_eq_iff Q Q' s
  have h0 : (1 : 𝟙_ (Over S) ⟶ Over.mk E.structureMap).left s = E.zero s := by simp [hom_one_left]
  have hlist (l : List (𝟙_ (Over S) ⟶ Over.mk E.structureMap)) :
      (l.map (·.left s)).Nodup ↔ (l.map ψ).Nodup := by
    simp only [List.Nodup, List.pairwise_map, ne_eq, hψ]
  have h := hlist [1, P, P⁻¹, P ^ n, (P ^ n)⁻¹]
  simp only [List.map_cons, List.map_nil, map_one, map_inv, map_pow, h0] at h
  rw [h, nodup_one_self_inv_pow_inv_pow_iff]
  simp only [← h0, ne_eq, ← hψ, map_pow, map_one]

/-- **Injectivity on fibres is checked on residue fields.** A homomorphism `φ : A →* E(S)` is
injective on every fibre exactly when, for every point `s` of `S`, `φ` followed by restriction to
the fibre `E_{κ(s)}` of `E` over the residue field `κ(s)` is injective. -/
theorem isFiberwiseInjective_iff_forall_residueField :
    E.IsFiberwiseInjective φ ↔ ∀ s : S, Function.Injective
      ((pointsPullback (E.isPullback_baseChange (S.fromSpecResidueField s)) (by simp)).comp φ) := by
  refine ⟨fun h s ↦ h.injective_pointsPullback _ _, fun h a s hs ↦ ?_⟩
  obtain ⟨p⟩ : Nonempty (Spec (S.residueField s)) := inferInstance
  rw [← Scheme.fromSpecResidueField_apply s p] at hs
  exact (injective_iff_map_eq_one _).mp (h s) a ((eq_one_iff_left_apply_eq_zero _ _ p).mpr
    ((pointsPullback_left_apply_eq_zero_iff _ _ _ p).mpr hs))

/-! ### Naive `[Γ₁(N)]`-structures -/

/-- **The naive `[Γ₁(N)]` condition.** A homomorphism `φ : ℤ/Nℤ →* E(S)`, given by the `S`-point
`P = φ 1` of `E[N]`, is injective on every fibre exactly when none of `P, 2P, …, (N - 1)P` meets
the zero section: `P` has exact order `N` in every fibre. -/
theorem isFiberwiseInjective_zmod_iff {N : ℕ} [NeZero N]
    {φ : Multiplicative (ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)} :
    E.IsFiberwiseInjective φ ↔
      ∀ k : ℕ, 0 < k → k < N → ∀ s, (φ (.ofAdd 1) ^ k).left s ≠ E.zero s := by
  -- every element of `ℤ/Nℤ` is `k • 1` for a unique `k < N`
  have hφ (k : ℕ) : φ (.ofAdd 1) ^ k = φ (.ofAdd (k : ZMod N)) := by
    rw [← map_pow, ← ofAdd_nsmul, nsmul_one]
  rw [isFiberwiseInjective_iff]
  refine ⟨fun h k hk hkN ↦ hφ k ▸ h _ fun h1 ↦ ?_, fun h a ha ↦ ?_⟩
  · rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, ZMod.natCast_eq_zero_iff] at h1
    exact (Nat.not_dvd_of_pos_of_lt hk hkN) h1
  · have hval : a.toAdd.val ≠ 0 := by
      rwa [Ne, ZMod.val_eq_zero, ← ofAdd_eq_one, ofAdd_toAdd]
    have := h a.toAdd.val (Nat.pos_of_ne_zero hval) (ZMod.val_lt _)
    rwa [hφ, ZMod.natCast_zmod_val, ofAdd_toAdd] at this

/-! ### Naive `[Γ(N)]`-structures -/

/-- **The naive `[Γ(N)]` condition.** A homomorphism `φ : (ℤ/Nℤ)² →* E(S)`, given by the pair of
`S`-points `P = φ (1, 0)` and `Q = φ (0, 1)` of `E[N]`, is injective on every fibre exactly when no
combination `aP + bQ` with `(a, b) ≠ 0` in `(ℤ/Nℤ)²` meets the zero section. -/
theorem isFiberwiseInjective_zmod_prod_iff {N : ℕ} [NeZero N]
    {φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)} :
    E.IsFiberwiseInjective φ ↔ ∀ a b : ZMod N, (a, b) ≠ 0 → ∀ s,
      (φ (.ofAdd (1, 0)) ^ a.val * φ (.ofAdd (0, 1)) ^ b.val).left s ≠ E.zero s := by
  -- `(a, b)` is `a.val • (1, 0) + b.val • (0, 1)`
  have hφ (a b : ZMod N) :
      φ (.ofAdd (1, 0)) ^ a.val * φ (.ofAdd (0, 1)) ^ b.val = φ (.ofAdd (a, b)) := by
    rw [← map_pow φ, ← map_pow φ, ← map_mul φ, ← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add]
    simp
  simp only [hφ, isFiberwiseInjective_iff, ne_eq, ← ofAdd_eq_one]
  exact ⟨fun h a b ↦ h _, fun h z ↦ h z.toAdd.1 z.toAdd.2⟩

/-- **The naive `[Γ(3)]` condition.** A homomorphism `φ : (ℤ/3ℤ)² →* E(S)`, given by the pair of
`S`-points `P = φ (1, 0)` and `Q = φ (0, 1)` of `E[3]`, is injective on every fibre exactly when
`P` and `Q` miss the zero section and `Q` is neither `P` nor `-P` over every point of `S`: every
nonzero element of `(ℤ/3ℤ)²` is, up to sign, one of `(1, 0)`, `(0, 1)`, `(1, 1)` and `(-1, 1)`. -/
theorem isFiberwiseInjective_zmod_three_prod_iff
    {φ : Multiplicative (ZMod 3 × ZMod 3) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)} :
    E.IsFiberwiseInjective φ ↔
      (∀ s, (φ (.ofAdd (1, 0))).left s ≠ E.zero s) ∧ (∀ s, (φ (.ofAdd (0, 1))).left s ≠ E.zero s) ∧
        ∀ s, (φ (.ofAdd (0, 1))).left s ≠ (φ (.ofAdd (1, 0))).left s ∧
          (φ (.ofAdd (0, 1))).left s ≠ ((φ (.ofAdd (1, 0))).left ≫ E.neg) s := by
  rw [isFiberwiseInjective_iff_forall_residueField]
  simp only [← forall_and]
  refine forall_congr' fun s ↦ ?_
  set ψ := (pointsPullback (E.isPullback_baseChange (S.fromSpecResidueField s)) (by simp)).comp φ
  -- `(1, 1)` and `(-1, 1)` are `(0, 1) - (-1, 0)` and `(0, 1) - (1, 0)`
  have hadd : (.ofAdd (1, 1) : Multiplicative (ZMod 3 × ZMod 3)) =
      .ofAdd (0, 1) / (.ofAdd (1, 0))⁻¹ := by
    decide
  have hsub : (.ofAdd (-1, 1) : Multiplicative (ZMod 3 × ZMod 3)) =
      .ofAdd (0, 1) / .ofAdd (1, 0) := by
    decide
  have hψ (a b) : ψ a = ψ b ↔ (φ a).left s = (φ b).left s :=
    pointsPullback_fromSpecResidueField_eq_iff _ _ s
  rw [injective_zmod_three_prod_iff, hadd, hsub, map_div, map_div, ne_eq, ne_eq, ne_eq, ne_eq,
    div_eq_one, div_eq_one, ← map_one ψ, hψ, hψ, hψ, hψ]
  simp only [map_one, map_inv, hom_inv_left]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_comm

/-! ### For `N ≠ 0`, naive `[Γ(N)]`-structures exist only where `N` is invertible -/

section NatCast

variable {N : ℕ} [NeZero N]

/-- **A naive `[Γ(N)]`-structure over a field forces `N` to be nonzero in that field.** For
`N ≠ 0`, if an elliptic curve `E` over a field `K` has an injective homomorphism
`φ : (ℤ/Nℤ)² →* E(K)`, then `N` is nonzero in `K`:
`φ` takes values in the `N`-torsion `E[N](K)` (`range_le_ker_mulBy`), which has fewer than `N²`
points when `N` vanishes in `K` (`natCard_torsion_lt`). -/
theorem natCast_ne_zero_of_injective {K : Type u} [Field K] (E : EllipticCurveGeom (Spec (.of K)))
    {φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap)}
    (hφ : Function.Injective φ) : (N : K) ≠ 0 := by
  intro hNK
  have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have := E.finite_comp_mulBy_eq_one hN
  have : Finite (IsMonHom.monoidHom (E.mulBy N) (𝟙_ (Over (Spec (.of K))))).ker :=
    .of_equiv _ (Equiv.subtypeEquivRight fun x ↦ by
      rw [MonoidHom.mem_ker, IsMonHom.monoidHom_apply])
  have hlt := E.natCard_torsion_lt hN (by exact_mod_cast hNK)
  rw [Nat.card_congr (E.torsionPointsMulEquiv N _).toEquiv, Int.natAbs_natCast] at hlt
  have hle := Subgroup.card_le_of_le (range_le_ker_mulBy φ)
  rw [← Nat.card_congr (MonoidHom.ofInjective hφ).toEquiv] at hle
  have hA : Nat.card (Multiplicative (ZMod N × ZMod N)) = N ^ 2 := by
    simp [sq]
  exact hlt.not_ge (hA ▸ hle)

/-- **For `N ≠ 0`, naive `[Γ(N)]`-structures exist only where `N` is invertible.** If a
homomorphism `φ : (ℤ/Nℤ)² →* E(S)` is injective on every fibre of an elliptic curve `E` over a
scheme `S`, then `N` is nonzero in the residue field of every point `s` of `S`: on the fibre of `E`
over `κ(s)` the homomorphism stays injective (`isFiberwiseInjective_iff_forall_residueField`), so
`natCast_ne_zero_of_injective` applies. -/
theorem IsFiberwiseInjective.natCast_residueField_ne_zero
    {φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)}
    (hφ : E.IsFiberwiseInjective φ) (s : S) : (N : S.residueField s) ≠ 0 :=
  natCast_ne_zero_of_injective _ (isFiberwiseInjective_iff_forall_residueField.mp hφ s)

end NatCast

/-! ### Naive `[Γ(N)]`-structures over a separably closed field -/

section SepClosed

variable {K : Type u} [Field K] [IsSepClosed K] (E : EllipticCurveGeom (Spec (.of K))) {N : ℕ}

/-- **Naive `[Γ(N)]`-structures over a separably closed field are bases of `E[N]`.** Over a
separably closed field `K` in which `N` is invertible, a homomorphism `φ : (ℤ/Nℤ)² →* E(K)` is
injective on fibres exactly when its image is the `N`-torsion `E[N](K)`, that is, when it
identifies `(ℤ/Nℤ)²` with `E[N](K)`. -/
theorem isFiberwiseInjective_iff_range_eq_ker (hN : (N : K) ≠ 0)
    (φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap)) :
    E.IsFiberwiseInjective φ ↔ φ.range = (IsMonHom.monoidHom (E.mulBy N) _).ker := by
  have : NeZero N := ⟨by rintro rfl; exact hN Nat.cast_zero⟩
  -- `φ` takes values in `E[N](K)`, which has `N²` elements, as many as `(ℤ/Nℤ)²`
  have hle := range_le_ker_mulBy φ
  have hker : Nat.card (IsMonHom.monoidHom (E.mulBy N) (𝟙_ (Over (Spec (.of K))))).ker = N ^ 2 := by
    rw [← Nat.card_congr (E.torsionPointsMulEquiv N _).toEquiv,
      E.natCard_torsion (n := N) (by exact_mod_cast hN), Int.natAbs_natCast]
  have hA : Nat.card (Multiplicative (ZMod N × ZMod N)) = N ^ 2 := by
    simp [sq]
  have hcard := Subgroup.card_ker_mul_card_range φ
  rw [hA] at hcard
  have : Finite (IsMonHom.monoidHom (E.mulBy N) (𝟙_ (Over (Spec (.of K))))).ker :=
    Nat.finite_of_card_ne_zero (by rw [hker]; exact pow_ne_zero 2 (NeZero.ne N))
  rw [isFiberwiseInjective_iff_injective, ← MonoidHom.ker_eq_bot_iff, ← Subgroup.card_eq_one]
  refine ⟨fun h ↦ Subgroup.eq_of_le_of_card_ge hle ?_, fun h ↦ ?_⟩
  · rw [h, Nat.one_mul] at hcard
    rw [hker, hcard]
  · rw [h, hker] at hcard
    exact (Nat.mul_eq_right (pow_ne_zero 2 (NeZero.ne N))).mp hcard

/-- **Every elliptic curve over a separably closed field has a naive `[Γ(N)]`-structure** when
`N` is invertible in the field: there is a homomorphism `(ℤ/Nℤ)² →* E(K)` injective on fibres. -/
theorem exists_isFiberwiseInjective (hN : (N : K) ≠ 0) :
    ∃ φ : Multiplicative (ZMod N × ZMod N) →*
      (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap), E.IsFiberwiseInjective φ := by
  have : NeZero N := ⟨by rintro rfl; exact hN Nat.cast_zero⟩
  -- `E` is the curve of a Weierstrass equation `W`, whose `N`-torsion points form `(ℤ/Nℤ)²`
  obtain ⟨W, _, e, he, h0⟩ := E.exists_iso_toEllipticCurveGeom
  obtain ⟨eW⟩ := W.nonempty_toEllipticCurveGeom_torsion_mulEquiv_prod N hN
  let φW := (Subgroup.subtype _).comp
    ((W.toEllipticCurveGeom.torsionPointsMulEquiv N _).toMonoidHom.comp eW.symm.toMonoidHom)
  have hφW : W.toEllipticCurveGeom.IsFiberwiseInjective φW :=
    (isFiberwiseInjective_iff_injective _ _).mpr <|
      Subtype.val_injective.comp ((MulEquiv.injective _).comp eW.symm.injective)
  -- transport along the isomorphism `e`, a pullback square over the identity of `Spec K`
  have hg : IsPullback e.inv E.structureMap W.toEllipticCurveGeom.structureMap (𝟙 _) :=
    .of_horiz_isIso ⟨by simp [Iso.inv_comp_eq, he]⟩
  exact ⟨_, hφW.pointsPullback hg (by simp [← h0])⟩

/-- **`GL₂(ℤ/Nℤ)` acts simply transitively on the naive `[Γ(N)]`-structures over a separably
closed field.** If `N` is invertible in `K`, then any two homomorphisms
`φ ψ : (ℤ/Nℤ)² →* E(K)` injective on fibres differ by a unique invertible matrix `g` acting on
`(ℤ/Nℤ)²` by multiplication of column vectors: `ψ = φ ∘ g`. Both are isomorphisms onto `E[N](K)`,
and `g` is the matrix of `φ⁻¹ ∘ ψ`. This is the source action by precomposition; the adjugate
right action of `GL₂(ℤ/Nℤ)` on the moduli problem of naive `[Γ(N)]`-structures precomposes with the
adjugate transpose `adj(g)ᵀ` instead, a bijection of `GL₂(ℤ/Nℤ)`. -/
theorem IsFiberwiseInjective.existsUnique_eq_comp (hN : (N : K) ≠ 0)
    {φ ψ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over (Spec (.of K))) ⟶ Over.mk E.structureMap)}
    (hφ : E.IsFiberwiseInjective φ) (hψ : E.IsFiberwiseInjective ψ) :
    ∃! g : GL (Fin 2) (ZMod N), ψ = φ.comp (zmodProdMulAutEquiv N g).toMonoidHom := by
  have hφi := (isFiberwiseInjective_iff_injective E φ).mp hφ
  have hψi := (isFiberwiseInjective_iff_injective E ψ).mp hψ
  -- `φ` and `ψ` are isomorphisms onto the same subgroup `E[N](K)`
  have hrange : ψ.range = φ.range := by
    rw [(isFiberwiseInjective_iff_range_eq_ker E hN ψ).mp hψ,
      (isFiberwiseInjective_iff_range_eq_ker E hN φ).mp hφ]
  let σ := (MonoidHom.ofInjective hψi).trans
    ((MulEquiv.subgroupCongr hrange).trans (MonoidHom.ofInjective hφi).symm)
  have hσ : ψ = φ.comp σ.toMonoidHom := MonoidHom.ext fun a ↦ by
    simp [σ, MonoidHom.apply_ofInjective_symm, MonoidHom.ofInjective_apply]
  refine ⟨(zmodProdMulAutEquiv N).symm σ, by simpa using hσ, fun g hg ↦ ?_⟩
  rw [MulEquiv.eq_symm_apply]
  refine MulEquiv.ext fun a ↦ hφi ?_
  simpa using (DFunLike.congr_fun hg a).symm.trans (DFunLike.congr_fun hσ a)

end SepClosed

/-- **A naive `[Γ(N)]`-structure is locally a basis of the points killed by `N`.** Let
`φ : (ℤ/Nℤ)² →* E(S)` be injective on every fibre, for `N ≠ 0`, and let `ψ : A →* E(S)` be a
homomorphism from a finite group with values killed by `N`. Near every point of `S`, the points
`ψ a` are combinations of the basis `φ` with constant coefficients: `ψ = φ ∘ χ` for a homomorphism
`χ : A →* (ℤ/Nℤ)²`. For `N = 0` this fails: over a field, two independent points of infinite order
define `φ : ℤ² →* E(S)`, and a point of order `2` is not a combination of them. -/
theorem IsFiberwiseInjective.exists_opens_ι_comp_eq {N : ℕ} [NeZero N]
    {φ : Multiplicative (ZMod N × ZMod N) →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)}
    (hφ : E.IsFiberwiseInjective φ) {A : Type*} [Group A] [Finite A]
    {ψ : A →* (𝟙_ (Over S) ⟶ Over.mk E.structureMap)} (hψ : ∀ a, ψ a ^ N = 1) (s : S) :
    ∃ (U : S.Opens) (χ : A →* Multiplicative (ZMod N × ZMod N)), s ∈ U ∧
      ∀ a, U.ι ≫ (ψ a).left = U.ι ≫ (φ (χ a)).left := by
  have hN := hφ.natCast_residueField_ne_zero
  -- over a geometric point above `s`, the image of `φ` is the whole `N`-torsion
  let L := AlgebraicClosure (S.residueField s)
  let t : Spec (.of L) ⟶ S := S.fromSpecAlgebraicClosure s
  have hNL : (N : L) ≠ 0 := (hN s).isUnit.natCast_ne_zero_of_algebra
  let π : (𝟙_ (Over S) ⟶ Over.mk E.structureMap) →*
      (𝟙_ (Over (Spec (.of L))) ⟶ Over.mk (E.baseChange t).structureMap) :=
    EllipticCurveGeom.pointsPullback (E.isPullback_baseChange t) (by simp)
  have hφt := hφ.pointsPullback (E.isPullback_baseChange t) (by simp)
  have hφi : Function.Injective (π.comp φ) := (isFiberwiseInjective_iff_injective _ _).mp hφt
  have hmem (a : A) : (π.comp ψ) a ∈ Set.range (π.comp φ) := by
    rw [← MonoidHom.coe_range, SetLike.mem_coe,
      (isFiberwiseInjective_iff_range_eq_ker _ hNL _).mp hφt, MonoidHom.mem_ker,
      IsMonHom.monoidHom_apply, comp_mulBy, zpow_natCast, MonoidHom.comp_apply, ← map_pow, hψ,
      map_one]
  let χ : A →* Multiplicative (ZMod N × ZMod N) := (π.comp ψ).codLift (π.comp φ) hφi hmem
  have hχ (a : A) : π (φ (χ a)) = π (ψ a) := by
    simpa only [MonoidHom.comp_apply] using MonoidHom.comp_codLift_apply _ _ hφi hmem a
  -- so `ψ a` and `φ (χ a)`, which are killed by `N`, agree near `s`
  have hU (a : A) : ∃ U : S.Opens, s ∈ U ∧ U.ι ≫ (ψ a).left = U.ι ≫ (φ (χ a)).left := by
    have := E.isOpenImmersion_equalizer_ι_left_of_mulBy_eq_one (n := N)
      (x := ψ a) (y := φ (χ a)) (by exact_mod_cast hN)
      (by rw [comp_mulBy, zpow_natCast, hψ])
      (by simpa [MonoidHom.mem_ker] using range_le_ker_mulBy φ ⟨χ a, rfl⟩)
    refine exists_opens_ι_comp_left_eq _ _ ((range_equalizer_ι_left_of_section _ _).ge ?_)
    obtain ⟨p⟩ : Nonempty (Spec (.of L)) := inferInstance
    have h := congr($((eq_pointsPullback_iff _ _).mp (hχ a)) p)
    rw [pointsPullback_left_comp] at h
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.fromSpecAlgebraicClosure_apply] at h
    exact h.symm
  choose U hs hU using hU
  refine ⟨⨅ a, U a, χ, by
    rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf]
    simpa using hs, fun a ↦ ?_⟩
  rw [← Scheme.homOfLE_ι _ (iInf_le U a), Category.assoc, Category.assoc, hU]

end TauCeti.AlgebraicGeometry.EllipticCurveGeom
