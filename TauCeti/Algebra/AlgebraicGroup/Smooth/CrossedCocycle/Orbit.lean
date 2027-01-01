/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Smooth.CrossedCocycle.Basic
public import TauCeti.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
import TauCeti.AlgebraicGeometry.AugmentationPoint.ClosedPoints
import TauCeti.GroupTheory.CrossedCocycle.Corepresentable
import TauCeti.RingTheory.FiniteType.FaithfullyFlatPoints
import TauCeti.RingTheory.Idempotents.Clopen.Basic
import TauCeti.Topology.JacobsonSpace
import TauCeti.Topology.Sets.Opens

/-!
# Orbits on the scheme of crossed cocycles of a finite group

Let `G = Spec H` be a smooth affine group over a field `k`, and let a finite group `Γ` act on `G` by
automorphisms. Assume that the order of `Γ` is invertible in `k`. Let `A` be the coordinate ring of
the scheme `Z¹(Γ, G)` of crossed cocycles.

The orbit maps `G → Z¹(Γ, G)` of the crossed cocycles with values in `G(k)` are smooth, so that the
orbits are open. Assume that `k` is algebraically closed. Each closed point of `Z¹(Γ, G)` is a
crossed cocycle with values in `G(k)`, so that the orbits cover `Z¹(Γ, G)`. Two orbits are equal or
disjoint. Hence each orbit is open and closed, and there are finitely many. For the trivial action,
the finiteness says that `Γ` has finitely many homomorphisms to `G(k)` up to conjugation.

The theorems do not assume that `Γ` is finite, because `Nat.card Γ` is zero for an infinite group.
The disjointness of the orbits holds for each monoid `Γ` and each `G` of finite type.

For Langlands parameters `Γ` is a finite quotient of wild inertia, a `p`-group, and `p` is
invertible in `k`.

## Main results

The names without a namespace are in `CategoryTheory.Functor.CorepresentableBy`.

* `smooth_crossedCocycleOrbitHom`: the orbit maps are smooth.
* `isOpen_range_comap_crossedCocycleOrbitHom` and
  `isClopen_range_comap_crossedCocycleOrbitHom`: the orbits are open and closed.
* `iUnion_range_comap_crossedCocycleOrbitHom`: the orbits cover the scheme of crossed cocycles.
* `disjoint_range_comap_crossedCocycleOrbitHom`: two orbits that are not equal are disjoint.
* `TauCeti.CrossedCocycle.finite_gaugeClass_pointsAction`: there are finitely many orbits.
* `exists_completeOrthogonalIdempotents_crossedCocycle`: the orbits are the open sets of a
  complete family of orthogonal idempotents.
* `faithfullyFlat_lift_crossedCocycleOrbitHom`: the orbit map is faithfully flat over its orbit.
* `faithfullyFlat_range_crossedCocycleOrbitHom`: over an algebraically closed field, the
  coordinate ring of the group is faithfully flat over the image of the orbit map on rings.
* `TauCeti.CrossedCocycle.exists_forall_exists_smul_mapCocycle_eq_map`: for smooth `G` over an
  algebraically closed field `k` and `Γ` of order invertible in `k`, all members of a family of
  crossed cocycles with a connected base, at points of the base with values in an algebraically
  closed field, are gauge equivalent to one crossed cocycle over `k`.

## References

* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*, §2 and §3.
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.
-/

public section

open CategoryTheory PrimeSpectrum

namespace CategoryTheory.Functor.CorepresentableBy

open TauCeti TauCeti.HopfAlgebra TauCeti.CommHopfAlgCat WithConv

universe u v

section CommRing

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{v} k} {Γ : Type*} [Group Γ]
  {ρ : Γ →* Aut H} {A : CommAlgCat.{v} k}
  (e : (cocycleFunctor ρ).CorepresentableBy A)
  [Algebra.Smooth k H] (hΓ : IsUnit (Nat.card Γ : k)) (c : CrossedCocycle (pointsAction ρ k))

include hΓ

/-- **The orbit maps of crossed cocycles of a finite group are smooth.** Let `G` be a smooth affine
group over `k` with an action of a group `Γ` whose order `Nat.card Γ` is a unit in `k`. Then the
orbit map of each crossed cocycle with values in `G(k)` is smooth. -/
theorem smooth_crossedCocycleOrbitHom : (e.crossedCocycleOrbitHom c : A →+* H).Smooth := by
  rcases subsingleton_or_nontrivial k
  · have : Subsingleton A := Module.subsingleton k A
    have : Subsingleton H := Module.subsingleton k H
    exact .of_bijective
      ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩
  have : Finite Γ := Nat.finite_of_card_ne_zero fun h ↦ hΓ.ne_zero (by rw [h, Nat.cast_zero])
  have := finiteType_of_crossedCocycle e
  refine RingHom.smooth_def.2 ⟨e.formallySmooth_crossedCocycleOrbitHom hΓ c, ?_⟩
  algebraize [(e.crossedCocycleOrbitHom c : A →+* H)]
  have : IsScalarTower k A H := .of_algHom (e.crossedCocycleOrbitHom c)
  exact Algebra.FinitePresentation.of_restrict_scalars_finitePresentation k A H

/-- The orbit of a crossed cocycle with values in `G(k)` is open in the scheme of crossed
cocycles. -/
theorem isOpen_range_comap_crossedCocycleOrbitHom :
    IsOpen (Set.range (comap (e.crossedCocycleOrbitHom c : A →+* H))) := by
  have := smooth_crossedCocycleOrbitHom e hΓ c
  algebraize [(e.crossedCocycleOrbitHom c : A →+* H)]
  exact isOpenMap_comap_of_hasGoingDown_of_finitePresentation.isOpen_range

/-- **The orbit map is faithfully flat over its orbit.** Let the orbit of `c` be the open set of
`a : A`, and let `B` be the localization of `A` at `a`. Then the homomorphism `B → H` of the orbit
map is faithfully flat. -/
theorem faithfullyFlat_lift_crossedCocycleOrbitHom {a : A}
    (ha : Set.range (comap (e.crossedCocycleOrbitHom c : A →+* H)) = basicOpen a)
    (B : Type*) [CommRing B] [Algebra A B] [IsLocalization.Away a B] :
    (IsLocalization.Away.lift (S := B) a
      ((range_comap_subset_basicOpen_iff _ a).1 ha.subset)).FaithfullyFlat :=
  .isLocalizationAway_lift (smooth_crossedCocycleOrbitHom e hΓ c).flat ha B

end CommRing

section ClosedPoints

variable {k : Type u} [Field k] [IsAlgClosed k] {H : _root_.CommHopfAlgCat.{u} k} {Γ : Type*}
  [Monoid Γ] {ρ : Γ →* Aut H} {A : CommAlgCat.{u} k}
  (e : (cocycleFunctor ρ).CorepresentableBy A)

omit [IsAlgClosed k] in
/-- The orbit map of `c` sends the point `g` of `G(k)` to the point of `g • c`. -/
private theorem comp_crossedCocycleOrbitHom_self (c : CrossedCocycle (pointsAction ρ k))
    (g : H →ₐ[k] k) : g.comp (e.crossedCocycleOrbitHom c) =
      ((e.homEquiv (Y := .of k k)).symm (toConv g • c)).hom :=
  (e.comp_crossedCocycleOrbitHom c g).trans <| congrArg (fun d : CrossedCocycle (pointsAction ρ k) ↦
    ((e.homEquiv (Y := .of k k)).symm (toConv g • d)).hom) (mapCocycle_self c)

/-- **The closed points of an orbit.** Let `k` be algebraically closed and let `G` be of finite
type. The closed point of the scheme of crossed cocycles that belongs to `c'` lies in the orbit of
`c` if and only if `c'` is a gauge transform of `c` by a point of `G(k)`. -/
theorem kernelPoint_mem_range_comap_crossedCocycleOrbitHom_iff [Algebra.FiniteType k H]
    {c c' : CrossedCocycle (pointsAction ρ k)} :
    AlgHom.kernelPoint ((e.homEquiv (Y := .of k k)).symm c').hom ∈
        Set.range (comap (e.crossedCocycleOrbitHom c : A →+* H)) ↔
      c' ∈ MulAction.orbit (WithConv (H →ₐ[k] k)) c := by
  constructor
  · intro hx
    have : JacobsonSpace (PrimeSpectrum H) :=
      isJacobsonRing_iff_jacobsonSpace.1 (isJacobsonRing_of_finiteType (A := k))
    let f : A →ₐ[k] k := ((e.homEquiv (Y := .of k k)).symm c').hom
    obtain ⟨y, hy', hy⟩ := (continuous_comap _).exists_isClosed_singleton_of_mem_range
      (AlgHom.isClosed_singleton_kernelPoint f).isLocallyClosed hx
    obtain ⟨g, rfl⟩ := exists_kernelPoint_eq_of_isClosed (k := k) y hy'
    have h : AlgHom.kernelPoint (g.comp (e.crossedCocycleOrbitHom c)) = AlgHom.kernelPoint f :=
      (AlgHom.comap_kernelPoint g (e.crossedCocycleOrbitHom c)).symm.trans hy
    refine ⟨toConv g, (e.homEquiv (Y := .of k k)).symm.injective (CommAlgCat.hom_ext ?_)⟩
    exact (comp_crossedCocycleOrbitHom_self e c g).symm.trans (AlgHom.kernelPoint_injective h)
  · rintro ⟨g, rfl⟩
    refine ⟨AlgHom.kernelPoint g.ofConv,
      (AlgHom.comap_kernelPoint g.ofConv (e.crossedCocycleOrbitHom c)).trans ?_⟩
    exact congrArg AlgHom.kernelPoint (comp_crossedCocycleOrbitHom_self e c g.ofConv)

/-- The orbits of two crossed cocycles that are not gauge equivalent are disjoint in the scheme of
crossed cocycles. Here `Γ` can be an infinite monoid. -/
theorem disjoint_range_comap_crossedCocycleOrbitHom [Algebra.FiniteType k H]
    {c c' : CrossedCocycle (pointsAction ρ k)}
    (h : c' ∉ MulAction.orbit (WithConv (H →ₐ[k] k)) c) :
    Disjoint (Set.range (comap (e.crossedCocycleOrbitHom c : A →+* H)))
      (Set.range (comap (e.crossedCocycleOrbitHom c' : A →+* H))) := by
  refine (PrimeSpectrum.disjoint_range_comap_iff_forall_comp_ne _ _).2 fun g g' hg ↦ h ?_
  have h₁ : toConv g • c = toConv g' • c' :=
    (e.homEquiv (Y := .of k k)).symm.injective <| CommAlgCat.hom_ext <|
      (comp_crossedCocycleOrbitHom_self e c g).symm.trans
        (hg.trans (comp_crossedCocycleOrbitHom_self e c' g'))
  exact MulAction.orbit_eq_iff.1 <| (MulAction.orbit_smul (toConv g') c').symm.trans <|
    (congrArg (MulAction.orbit _) h₁.symm).trans (MulAction.orbit_smul (toConv g) c)

end ClosedPoints

section IsAlgClosed

variable {k : Type u} [Field k] [IsAlgClosed k] {H : _root_.CommHopfAlgCat.{u} k} {Γ : Type*}
  [Group Γ] {ρ : Γ →* Aut H} {A : CommAlgCat.{u} k}
  (e : (cocycleFunctor ρ).CorepresentableBy A)
  [Algebra.Smooth k H] (hΓ : (Nat.card Γ : k) ≠ 0)

include hΓ

/-- **The orbits cover the scheme of crossed cocycles of a finite group.** The order of `Γ` is
invertible in `k`, so that `Γ` is finite. -/
theorem iUnion_range_comap_crossedCocycleOrbitHom :
    ⋃ c : CrossedCocycle (pointsAction ρ k),
      Set.range (comap (e.crossedCocycleOrbitHom c : A →+* H)) =
      Set.univ := by
  have : Finite Γ := Nat.finite_of_card_ne_zero fun h ↦ hΓ (by rw [h, Nat.cast_zero])
  have := finiteType_of_crossedCocycle e
  have : JacobsonSpace (PrimeSpectrum A) :=
    isJacobsonRing_iff_jacobsonSpace.1 (isJacobsonRing_of_finiteType (A := k))
  refine Set.univ_subset_iff.1 ((isClosed_univ.isLocallyClosed.subset_iff_inter_closedPoints_subset
    (isOpen_iUnion fun c ↦ isOpen_range_comap_crossedCocycleOrbitHom e hΓ.isUnit c)).2
    fun x hx ↦ ?_)
  obtain ⟨f, rfl⟩ := exists_kernelPoint_eq_of_isClosed (k := k) x hx.2
  obtain ⟨c, hc⟩ : ∃ c : CrossedCocycle (pointsAction ρ k),
      (e.homEquiv (Y := .of k k)).symm c = CommAlgCat.ofHom f :=
    (e.homEquiv (Y := .of k k)).symm.surjective _
  obtain rfl : ((e.homEquiv (Y := .of k k)).symm c).hom = f := congrArg CommAlgCat.Hom.hom hc
  exact Set.mem_iUnion.2 ⟨c,
    (kernelPoint_mem_range_comap_crossedCocycleOrbitHom_iff e).2 (MulAction.mem_orbit_self c)⟩

omit hΓ [IsAlgClosed k] [Algebra.Smooth k H] in
/-- The orbit of the representative of the gauge class of `c` is the orbit of `c`. -/
private theorem range_comap_crossedCocycleOrbitHom_out (c : CrossedCocycle (pointsAction ρ k)) :
    Set.range (comap (e.crossedCocycleOrbitHom
      (Quotient.mk'' c : CrossedCocycle.GaugeClass (pointsAction ρ k)).out : A →+* H)) =
      Set.range (comap (e.crossedCocycleOrbitHom c : A →+* H)) := by
  have h : MulAction.orbitRel (WithConv (H →ₐ[k] k)) (CrossedCocycle (pointsAction ρ k))
      (Quotient.mk'' c : CrossedCocycle.GaugeClass (pointsAction ρ k)).out c :=
    Quotient.exact' (Quotient.out_eq' _)
  exact range_comap_crossedCocycleOrbitHom_eq_of_mem_orbit e (MulAction.orbitRel_apply.1 h)

omit hΓ in
/-- The orbits of the representatives of two gauge classes are disjoint. -/
private theorem disjoint_range_comap_crossedCocycleOrbitHom_out
    {q q' : CrossedCocycle.GaugeClass (pointsAction ρ k)} (h : q ≠ q') :
    Disjoint (Set.range (comap (e.crossedCocycleOrbitHom q.out : A →+* H)))
      (Set.range (comap (e.crossedCocycleOrbitHom q'.out : A →+* H))) := by
  refine disjoint_range_comap_crossedCocycleOrbitHom e fun hq ↦ h ?_
  rw [← Quotient.out_eq' q, ← Quotient.out_eq' q']
  exact Quotient.sound' (MulAction.mem_orbit_symm.1 hq)

/-- The orbits of the representatives of the gauge classes cover the scheme. -/
private theorem iUnion_range_comap_crossedCocycleOrbitHom_out :
    ⋃ q : CrossedCocycle.GaugeClass (pointsAction ρ k),
      Set.range (comap (e.crossedCocycleOrbitHom q.out : A →+* H)) = Set.univ := by
  refine Set.univ_subset_iff.1 ((iUnion_range_comap_crossedCocycleOrbitHom e hΓ).symm.subset.trans
    (Set.iUnion_subset fun c ↦ ?_))
  rw [← range_comap_crossedCocycleOrbitHom_out e c]
  exact Set.subset_iUnion (fun q : CrossedCocycle.GaugeClass (pointsAction ρ k) ↦
    Set.range (comap (e.crossedCocycleOrbitHom q.out : A →+* H))) (Quotient.mk'' c)

/-- **The orbits of crossed cocycles of a finite group are open and closed.** Let `G` be a smooth
affine group over an algebraically closed field `k` with an action of a finite group `Γ` whose order
is invertible in `k`. Then the orbit of each crossed cocycle with values in `G(k)` is open and
closed in the scheme of crossed cocycles. -/
theorem isClopen_range_comap_crossedCocycleOrbitHom (c : CrossedCocycle (pointsAction ρ k)) :
    IsClopen (Set.range (comap (e.crossedCocycleOrbitHom c : A →+* H))) := by
  -- The orbits, indexed by the gauge classes, are a pairwise disjoint open cover.
  let U (q : CrossedCocycle.GaugeClass (pointsAction ρ k)) :
      TopologicalSpace.Opens (PrimeSpectrum A) :=
    ⟨Set.range (comap (e.crossedCocycleOrbitHom q.out : A →+* H)),
      isOpen_range_comap_crossedCocycleOrbitHom e hΓ.isUnit q.out⟩
  have hU : ⨆ q, U q = ⊤ := TopologicalSpace.Opens.ext <|
    (TopologicalSpace.Opens.coe_iSup U).trans (iUnion_range_comap_crossedCocycleOrbitHom_out e hΓ)
  rw [← range_comap_crossedCocycleOrbitHom_out e c]
  exact TauCeti.TopologicalSpace.Opens.isClopen_of_pairwiseDisjoint_iSup_eq_top U hU
    (fun _ _ h ↦ TopologicalSpace.Opens.coe_disjoint.1
      (disjoint_range_comap_crossedCocycleOrbitHom_out e h)) (Quotient.mk'' c)

/-- **A family of crossed cocycles with a connected base stays in one orbit.** Let `G` be a smooth
affine group over an algebraically closed field `k` with an action of a finite group `Γ` whose order
is invertible in `k`, and let `A` represent the crossed cocycles of `Γ` with values in `G`. Let `R`
be a `k`-algebra with connected spectrum, and let `f : A → R` be a family of crossed cocycles with
base `Spec R`. Then one orbit map `G → Z¹(Γ, G)` lifts the member of the family at each point of
`Spec R` with values in an algebraically closed field. -/
theorem exists_forall_exists_comp_crossedCocycleOrbitHom_eq {R : Type*} [CommRing R] [Algebra k R]
    [ConnectedSpace (PrimeSpectrum R)] (f : A →ₐ[k] R) :
    ∃ c : CrossedCocycle (pointsAction ρ k), ∀ {K : Type*} [Field K] [IsAlgClosed K] [Algebra k K]
      (s : R →ₐ[k] K), ∃ g : H →ₐ[k] K, g.comp (e.crossedCocycleOrbitHom c) = s.comp f := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  obtain ⟨c, hc⟩ := Set.mem_iUnion.1 <|
    (iUnion_range_comap_crossedCocycleOrbitHom e hΓ).ge (Set.mem_univ (comap (f : A →+* R) x))
  refine ⟨c, fun {K} _ _ _ s ↦ ?_⟩
  -- The preimage of the orbit in `Spec R` is open, closed and nonempty.
  have hU := (isClopen_range_comap_crossedCocycleOrbitHom e hΓ c).preimage
    (continuous_comap (f : A →+* R))
  obtain ⟨P, hP⟩ := (hU.eq_univ ⟨x, Set.mem_preimage.2 hc⟩).ge
    (Set.mem_univ ⟨RingHom.ker (s : R →+* K), RingHom.ker_isPrime _⟩)
  refine AlgHom.exists_comp_eq_of_comap_eq_ker _
    (RingHom.FiniteType.of_comp_finiteType (f := algebraMap k A) ?_) (s.comp f) P hP
  exact (AlgHom.comp_algebraMap (e.crossedCocycleOrbitHom c)).symm ▸
    RingHom.finiteType_algebraMap.2 inferInstance

/-- **The orbit decomposition by idempotents.** Let `G` be a smooth affine group over an
algebraically closed field `k` with an action of a finite group `Γ` whose order is invertible in
`k`, and let `A` represent the crossed cocycles of `Γ` with values in `G`. Then `A` has a complete
family of orthogonal idempotents, indexed by the gauge classes, such that the orbit of `c` is the
open set of the idempotent of its class. -/
theorem exists_completeOrthogonalIdempotents_crossedCocycle
    [Fintype (CrossedCocycle.GaugeClass (pointsAction ρ k))] :
    ∃ ε : CrossedCocycle.GaugeClass (pointsAction ρ k) → A, CompleteOrthogonalIdempotents ε ∧
      ∀ c : CrossedCocycle (pointsAction ρ k),
        Set.range (comap (e.crossedCocycleOrbitHom c : A →+* H)) =
          basicOpen (ε (Quotient.mk'' c)) := by
  let U (q : CrossedCocycle.GaugeClass (pointsAction ρ k)) :
      TopologicalSpace.Clopens (PrimeSpectrum A) :=
    ⟨Set.range (comap (e.crossedCocycleOrbitHom q.out : A →+* H)),
      isClopen_range_comap_crossedCocycleOrbitHom e hΓ q.out⟩
  refine ⟨fun q ↦ (isIdempotentElemEquivClopens.symm (U q)).val,
    completeOrthogonalIdempotents_isIdempotentElemEquivClopens_symm U
      (fun _ _ h ↦ TopologicalSpace.Clopens.coe_disjoint.1
        (disjoint_range_comap_crossedCocycleOrbitHom_out e h))
      (top_unique fun x _ ↦ ?_), fun c ↦ ?_⟩
  · obtain ⟨q, hq⟩ := Set.mem_iUnion.1
      ((iUnion_range_comap_crossedCocycleOrbitHom_out e hΓ).symm.subset (Set.mem_univ x))
    exact Finset.le_sup (f := U) (Finset.mem_univ q) hq
  · rw [basicOpen_isIdempotentElemEquivClopens_symm]
    exact (range_comap_crossedCocycleOrbitHom_out e c).symm

omit hΓ in
/-- Over an algebraically closed field the orbit map of a smooth affine group
is faithfully flat onto its image when the acting group has invertible order. -/
theorem faithfullyFlat_range_crossedCocycleOrbitHom
    (h : IsUnit (Nat.card Γ : k)) (c : CrossedCocycle (pointsAction ρ k)) :
    (crossedCocycleOrbitHom e c).range.val.toRingHom.FaithfullyFlat := by
  exact RingHom.faithfullyFlat_algebraMap_iff.mpr
    ((crossedCocycleOrbitHom e c).faithfullyFlat_range_of_flat_of_isClosed
      (e.smooth_crossedCocycleOrbitHom h c).flat
      (e.isClopen_range_comap_crossedCocycleOrbitHom h.ne_zero c).isClosed)

end IsAlgClosed

end CategoryTheory.Functor.CorepresentableBy

namespace TauCeti.CrossedCocycle

open CategoryTheory CategoryTheory.Functor.CorepresentableBy PrimeSpectrum TauCeti.HopfAlgebra
  TauCeti.CommHopfAlgCat WithConv

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {H : _root_.CommHopfAlgCat.{u} k} {Γ : Type*}
  [Group Γ] [Algebra.Smooth k H] (hΓ : (Nat.card Γ : k) ≠ 0)

include hΓ

/-- **Finiteness of the gauge classes of a finite group.** Let `G` be a smooth affine group over an
algebraically closed field `k` with an action of a finite group `Γ` whose order is invertible in
`k`. Then there are finitely many crossed cocycles of `Γ` with values in `G(k)` up to the gauge
action of `G(k)`. For the trivial action, these are the homomorphisms `Γ → G(k)` up to
conjugation. -/
theorem finite_gaugeClass_pointsAction (ρ : Γ →* Aut H) :
    Finite (CrossedCocycle.GaugeClass (pointsAction ρ k)) := by
  have : Finite Γ := Nat.finite_of_card_ne_zero fun h ↦ hΓ (by rw [h, Nat.cast_zero])
  let e := crossedCocycleFunctor.corepresentableByCoequalizer (pointsFunctor (R := k) (H := H))
    (fun S ↦ pointsAction ρ S) (fun _ _ f γ x ↦ mapValue_pointsAction ρ f.hom γ x)
    (pointsCorepresentableBy (R := k) H)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _
    (fun c ↦ isOpen_range_comap_crossedCocycleOrbitHom e hΓ.isUnit c)
      (iUnion_range_comap_crossedCocycleOrbitHom e hΓ).ge
  refine Finite.of_surjective
    (fun c : t ↦ (Quotient.mk'' c.val : CrossedCocycle.GaugeClass (pointsAction ρ k)))
    fun q ↦ ?_
  obtain ⟨c', rfl⟩ := Quotient.mk''_surjective q
  obtain ⟨c, hc, hc'⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ
    (AlgHom.kernelPoint ((e.homEquiv (Y := .of k k)).symm c').hom)))
  exact ⟨⟨c, hc⟩, Quotient.sound'
    (MulAction.mem_orbit_symm.1 ((kernelPoint_mem_range_comap_crossedCocycleOrbitHom_iff e).1 hc'))⟩

/-- **Rigidity of crossed cocycles of a finite group.** Let `G` be a smooth affine group over an
algebraically closed field `k` with an action of a finite group `Γ` whose order is invertible in
`k`. Let `R` be a `k`-algebra with connected spectrum, and let `c` be a crossed cocycle of `Γ` with
values in `G(R)`. Then there is a crossed cocycle `c₀` with values in `G(k)` such that, for each
point `s : R → K` with values in an algebraically closed field, the image of `c` in `G(K)` is a
gauge transform of `c₀`. -/
theorem exists_forall_exists_smul_mapCocycle_eq_map {ρ : Γ →* Aut H} {R : Type u} [CommRing R]
    [Algebra k R] [ConnectedSpace (PrimeSpectrum R)] (c : CrossedCocycle (pointsAction ρ R)) :
    ∃ c₀ : CrossedCocycle (pointsAction ρ k), ∀ {K : Type u} [Field K] [IsAlgClosed K]
      [Algebra k K] (s : R →ₐ[k] K), ∃ g : WithConv (H →ₐ[k] K),
        g • mapCocycle c₀ K = c.map (AlgHom.mapValue s) (mapValue_pointsAction ρ s) := by
  have : Finite Γ := Nat.finite_of_card_ne_zero fun h ↦ hΓ (by rw [h, Nat.cast_zero])
  let e := crossedCocycleFunctor.corepresentableByCoequalizer (pointsFunctor (R := k) (H := H))
    (fun S ↦ pointsAction ρ S) (fun _ _ f γ x ↦ mapValue_pointsAction ρ f.hom γ x)
    (pointsCorepresentableBy (R := k) H)
  obtain ⟨c₀, hc₀⟩ := e.exists_forall_exists_comp_crossedCocycleOrbitHom_eq hΓ
    ((e.homEquiv (Y := .of k R)).symm c).hom
  refine ⟨c₀, fun {K} _ _ _ s ↦ ?_⟩
  obtain ⟨g, hg⟩ := hc₀ s
  have hs := e.homEquiv_symm_comp (Y := .of k R) (Y' := .of k K) c (CommAlgCat.ofHom s)
  -- The functor of crossed cocycles sends `s` to the change of coefficients along `s`.
  have hmap : (cocycleFunctor ρ).map (CommAlgCat.ofHom s) c =
      c.map (AlgHom.mapValue s) (mapValue_pointsAction ρ s) :=
    crossedCocycleFunctor_map_eq_map (pointsFunctor (R := k) (H := H)) (fun S ↦ pointsAction ρ S)
      (fun _ _ f γ x ↦ mapValue_pointsAction ρ f.hom γ x) (CommAlgCat.ofHom s) c
  exact ⟨toConv g, (e.homEquiv (Y := .of k K)).symm.injective <| CommAlgCat.hom_ext <|
    (e.comp_crossedCocycleOrbitHom c₀ g).symm.trans <| hg.trans <|
      congrArg CommAlgCat.Hom.hom (hs.trans (congrArg _ hmap))⟩

end TauCeti.CrossedCocycle
