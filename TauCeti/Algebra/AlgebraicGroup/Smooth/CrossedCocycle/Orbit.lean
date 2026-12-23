/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import TauCeti.Algebra.AlgebraicGroup.Smooth.CrossedCocycle
public import TauCeti.AlgebraicGeometry.AugmentationPoint.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.Jacobson
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
import TauCeti.AlgebraicGeometry.AugmentationPoint.ClosedPoints
import TauCeti.GroupTheory.CrossedCocycle.Corepresentable
import TauCeti.RingTheory.Idempotents.Clopen.Basic
import TauCeti.Topology.JacobsonSpace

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

For Langlands parameters `Γ` is a finite quotient of wild inertia, a `p`-group, and `p` is
invertible in `k`.

## Main results

The names without a namespace are in `CategoryTheory.Functor.CorepresentableBy`.

* `finiteType_of_crossedCocycle`: the scheme of crossed cocycles of a
  finite group with values in a group of finite type is of finite type.
* `smooth_crossedCocycleOrbitHom`: the orbit maps are
  smooth.
* `isOpen_range_comap_crossedCocycleOrbitHom` and
  `isClopen_range_comap_crossedCocycleOrbitHom`: the orbits are open
  and closed.
* `iUnion_range_comap_crossedCocycleOrbitHom`: the orbits cover the
  scheme of crossed cocycles.
* `TauCeti.CrossedCocycle.finite_gaugeClass_pointsAction`: there are finitely many orbits.
* `exists_completeOrthogonalIdempotents_crossedCocycle`: the
  orbits are the open sets of a complete family of orthogonal idempotents.
* `faithfullyFlat_lift_crossedCocycleOrbitHom`: the orbit map
  is faithfully flat over its orbit.

## References

* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*, §2 and §3.
* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.1.
-/

public section

open CategoryTheory PrimeSpectrum

namespace CategoryTheory.Functor.CorepresentableBy

open TauCeti TauCeti.HopfAlgebra TauCeti.CommHopfAlgCat WithConv

universe u

section CommRing

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {Γ : Type*} [Group Γ]
  {ρ : Γ →* Aut H} {A : CommAlgCat.{u} k}
  (e : (crossedCocycleFunctor (pointsFunctor (R := k) (H := H)) (fun S ↦ pointsAction ρ S)
    fun _ _ f γ x ↦ mapValue_pointsAction ρ f.hom γ x).CorepresentableBy A)

/-- The orbit map of a gauge transform `g • c` is the orbit map of `c` after the right translation
of `G` by `g`. -/
theorem crossedCocycleOrbitHom_smul (g : WithConv (H →ₐ[k] k))
    (c : CrossedCocycle (pointsAction ρ k)) :
    e.crossedCocycleOrbitHom (g • c) =
      (toConv (AlgHom.id k H) * AlgHom.mapValue (Algebra.ofId k H) g).ofConv.comp
        (e.crossedCocycleOrbitHom c) := by
  have h₁ := e.homEquiv_ofHom_crossedCocycleOrbitHom_comp (g • c)
    (S := .of k H) (CommAlgCat.ofHom (AlgHom.id k H))
  have h₂ := e.homEquiv_ofHom_crossedCocycleOrbitHom_comp c (S := .of k H)
    (CommAlgCat.ofHom (toConv (AlgHom.id k H) * AlgHom.mapValue (Algebra.ofId k H) g).ofConv)
  have h₃ : toConv (AlgHom.id k H) • mapCocycle (g • c) H =
      (toConv (AlgHom.id k H) * AlgHom.mapValue (Algebra.ofId k H) g) • mapCocycle c H := by
    rw [mapCocycle_smul, smul_smul]
  exact congrArg CommAlgCat.Hom.hom (e.homEquiv.injective (h₁.trans (h₃.trans h₂.symm)))

/-- The orbits of two gauge equivalent crossed cocycles are the same subset of the scheme of
crossed cocycles. -/
theorem range_comap_crossedCocycleOrbitHom_eq_of_mem_orbit
    {c c' : CrossedCocycle (pointsAction ρ k)}
    (h : c' ∈ MulAction.orbit (WithConv (H →ₐ[k] k)) c) :
    Set.range (comap (e.crossedCocycleOrbitHom c' : A →+* H)) =
      Set.range (comap (e.crossedCocycleOrbitHom c : A →+* H)) := by
  have hsub (g : WithConv (H →ₐ[k] k)) (c : CrossedCocycle (pointsAction ρ k)) :
      Set.range (comap (e.crossedCocycleOrbitHom (g • c) : A →+* H)) ⊆
        Set.range (comap (e.crossedCocycleOrbitHom c : A →+* H)) := by
    rintro _ ⟨x, rfl⟩
    rw [crossedCocycleOrbitHom_smul]
    exact ⟨_, (comap_comp_apply (e.crossedCocycleOrbitHom c : A →+* H)
      ((toConv (AlgHom.id k H) * AlgHom.mapValue (Algebra.ofId k H) g).ofConv : H →+* H) x).symm⟩
  obtain ⟨g, rfl⟩ := h
  refine (hsub g c).antisymm ?_
  have h := hsub g⁻¹ (g • c)
  rwa [inv_smul_smul] at h

variable [Finite Γ]

include e in
/-- **The scheme of crossed cocycles of a finite group is of finite type.** If `H` is of finite type
over `k` and `A` represents the crossed cocycles of a finite group `Γ` with values in `Spec H`, then
`A` is of finite type over `k`. The values of the universal crossed cocycle on generators of `H`
generate `A`. -/
theorem finiteType_of_crossedCocycle [Algebra.FiniteType k H] : Algebra.FiniteType k A := by
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := k) (A := H)
  let c : CrossedCocycle (pointsAction ρ A) := e.homEquiv (𝟙 A)
  let U : Set A := ⋃ γ, (c γ).ofConv '' T
  let B := Algebra.adjoin k U
  have hB (γ : Γ) (h : H) : (c γ).ofConv h ∈ B := by
    have h₁ : (⊤ : Subalgebra k H).map (c γ).ofConv ≤ B := by
      rw [← hT, AlgHom.map_adjoin]
      exact Algebra.adjoin_mono (Set.subset_iUnion (fun γ ↦ (c γ).ofConv '' (T : Set H)) γ)
    exact h₁ ⟨h, trivial, rfl⟩
  let x (γ : Γ) : WithConv (H →ₐ[k] B) := toConv ((c γ).ofConv.codRestrict B (hB γ))
  have hx (γ : Γ) : AlgHom.mapValue B.val (x γ) = c γ := by
    rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.val_comp_codRestrict, toConv_ofConv]
  -- The universal crossed cocycle has values in `B`.
  let c' : CrossedCocycle (pointsAction ρ B) := ⟨x, fun γ δ ↦
    AlgHom.mapValue_injective (φ := B.val) Subtype.val_injective <| by
      rw [map_mul, mapValue_pointsAction, hx, hx, hx, c.apply_mul]⟩
  let f : A ⟶ .of k B := (e.homEquiv (Y := .of k B)).symm c'
  have hf : f ≫ CommAlgCat.ofHom B.val = 𝟙 A := by
    apply e.homEquiv.injective
    refine (e.homEquiv_comp (CommAlgCat.ofHom B.val) f).trans ?_
    refine (congrArg (fun d : CrossedCocycle (pointsAction ρ B) ↦
      d.map (α := pointsAction ρ B) (α' := pointsAction ρ A) (AlgHom.mapValue B.val)
        (mapValue_pointsAction ρ B.val))
        ((e.homEquiv (Y := .of k B)).apply_symm_apply c')).trans ?_
    exact CrossedCocycle.ext fun γ ↦ (CrossedCocycle.map_apply _ _ c' γ).trans (hx γ)
  refine ⟨Subalgebra.fg_def.2 ⟨U, Set.finite_iUnion fun γ ↦ T.finite_toSet.image _,
    top_unique fun a _ ↦ ?_⟩⟩
  have ha : (f.hom a : A) = a := congrArg (fun g : A ⟶ A ↦ g.hom a) hf
  exact ha ▸ (f.hom a).property

variable [Algebra.Smooth k H] (hΓ : IsUnit (Nat.card Γ : k)) (c : CrossedCocycle (pointsAction ρ k))

include hΓ

/-- **The orbit maps of crossed cocycles of a finite group are smooth.** Let `G` be a smooth affine
group over `k` with an action of a finite group `Γ`, and let the order of `Γ` be a unit in `k`. Then
the orbit map of each crossed cocycle with values in `G(k)` is smooth. -/
theorem smooth_crossedCocycleOrbitHom : (e.crossedCocycleOrbitHom c : A →+* H).Smooth := by
  have := finiteType_of_crossedCocycle e
  refine RingHom.smooth_def.2 ⟨e.formallySmooth_crossedCocycleOrbitHom hΓ c, ?_⟩
  algebraize [(e.crossedCocycleOrbitHom c : A →+* H)]
  have : IsScalarTower k A H := .of_algebraMap_eq fun r ↦
    ((e.crossedCocycleOrbitHom c).commutes r).symm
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
    (B : Type*) [CommRing B]
    [Algebra A B] [IsLocalization.Away a B]
    (hu : IsUnit ((e.crossedCocycleOrbitHom c : A →+* H) a)) :
    (IsLocalization.Away.lift (S := B) a hu).FaithfullyFlat := by
  have := smooth_crossedCocycleOrbitHom e hΓ c
  algebraize [(e.crossedCocycleOrbitHom c : A →+* H), IsLocalization.Away.lift (S := B) a hu]
  have hc : (algebraMap B H).comp (algebraMap A B) = algebraMap A H :=
    IsLocalization.Away.lift_comp a hu
  have : IsScalarTower A B H := .of_algebraMap_eq' hc.symm
  have : Module.Flat B H := (Module.flat_iff_of_isLocalization B (.powers a) H).2 inferInstance
  refine RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.2
    ⟨RingHom.flat_algebraMap_iff.2 this, fun p ↦ ?_⟩
  have hp : comap (algebraMap A B) p ∈ Set.range (comap (algebraMap A H)) := by
    refine ha.symm.subset ?_
    rw [← localization_away_comap_range B a]
    exact ⟨p, rfl⟩
  obtain ⟨q, hq⟩ := hp
  refine ⟨q, localization_comap_injective B (.powers a) ?_⟩
  exact (comap_comp_apply _ _ q).symm.trans ((congrArg (fun f : A →+* H ↦ comap f q) hc).trans hq)

end CommRing

section IsAlgClosed

variable {k : Type u} [Field k] [IsAlgClosed k] {H : _root_.CommHopfAlgCat.{u} k} {Γ : Type*}
  [Group Γ] {ρ : Γ →* Aut H} {A : CommAlgCat.{u} k}
  (e : (crossedCocycleFunctor (pointsFunctor (R := k) (H := H)) (fun S ↦ pointsAction ρ S)
    fun _ _ f γ x ↦ mapValue_pointsAction ρ f.hom γ x).CorepresentableBy A)

/-- **The closed points of an orbit.** Let `k` be algebraically closed and let `G` be of finite
type. The closed point of the scheme of crossed cocycles that belongs to `c'` lies in the orbit of
`c` if and only if `c'` is a gauge transform of `c` by a point of `G(k)`. -/
theorem kernelPoint_mem_range_comap_crossedCocycleOrbitHom_iff [Algebra.FiniteType k H]
    {c c' : CrossedCocycle (pointsAction ρ k)} :
    AlgHom.kernelPoint ((e.homEquiv (Y := .of k k)).symm c').hom ∈
        Set.range (comap (e.crossedCocycleOrbitHom c : A →+* H)) ↔
      c' ∈ MulAction.orbit (WithConv (H →ₐ[k] k)) c := by
  -- The orbit map sends the point `g` of `G(k)` to the point of `g • c`.
  have hg (g : H →ₐ[k] k) :
      g.comp (e.crossedCocycleOrbitHom c) =
      ((e.homEquiv (Y := .of k k)).symm (toConv g • c)).hom := by
    have h := (e.homEquiv_ofHom_crossedCocycleOrbitHom_comp c (S := .of k k)
      (CommAlgCat.ofHom g)).trans
      (congrArg (fun d : CrossedCocycle (pointsAction ρ k) ↦ toConv g • d) (mapCocycle_self c))
    exact congrArg CommAlgCat.Hom.hom ((Equiv.eq_symm_apply _).2 h)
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
    have h₁ : g.comp (e.crossedCocycleOrbitHom c) = f := by
      refine AlgHom.ext fun a ↦ ?_
      have h₂ : a - algebraMap k A (f a) ∈ RingHom.ker (f : A →+* k) := by
        simp [RingHom.mem_ker]
      rw [← AlgHom.kernelPoint_asIdeal, ← h, AlgHom.kernelPoint_asIdeal, RingHom.mem_ker] at h₂
      simpa [sub_eq_zero] using h₂
    refine ⟨toConv g, (e.homEquiv (Y := .of k k)).symm.injective ?_⟩
    exact CommAlgCat.hom_ext ((hg g).symm.trans h₁)
  · rintro ⟨g, rfl⟩
    refine ⟨AlgHom.kernelPoint g.ofConv,
      (AlgHom.comap_kernelPoint g.ofConv (e.crossedCocycleOrbitHom c)).trans ?_⟩
    exact congrArg AlgHom.kernelPoint (hg g.ofConv)

variable [Finite Γ]

/-- Each nonempty locally closed subset of the scheme of crossed cocycles contains the closed point
of a crossed cocycle with values in `G(k)`. -/
private theorem exists_kernelPoint_mem [Algebra.FiniteType k H] {Z : Set (PrimeSpectrum A)}
    (hZ : Z.Nonempty) (hZ' : IsLocallyClosed Z) : ∃ c : CrossedCocycle (pointsAction ρ k),
      AlgHom.kernelPoint ((e.homEquiv (Y := .of k k)).symm c).hom ∈ Z := by
  have := finiteType_of_crossedCocycle e
  have : JacobsonSpace (PrimeSpectrum A) :=
    isJacobsonRing_iff_jacobsonSpace.1 (isJacobsonRing_of_finiteType (A := k))
  obtain ⟨x, hx, hx'⟩ := nonempty_inter_closedPoints hZ hZ'
  obtain ⟨f, rfl⟩ := exists_kernelPoint_eq_of_isClosed (k := k) x hx'
  refine ⟨e.homEquiv (Y := .of k k) (CommAlgCat.ofHom f), ?_⟩
  exact (congrArg (fun g : A ⟶ .of k k ↦ AlgHom.kernelPoint g.hom ∈ Z)
    ((e.homEquiv (Y := .of k k)).symm_apply_apply (CommAlgCat.ofHom f))).mpr hx

variable [Algebra.Smooth k H] (hΓ : (Nat.card Γ : k) ≠ 0)

include hΓ

/-- **The orbits cover the scheme of crossed cocycles of a finite group.** -/
theorem iUnion_range_comap_crossedCocycleOrbitHom :
    ⋃ c : CrossedCocycle (pointsAction ρ k),
      Set.range (comap (e.crossedCocycleOrbitHom c : A →+* H)) =
      Set.univ := by
  by_contra h
  obtain ⟨c, hc⟩ := exists_kernelPoint_mem e (Set.nonempty_compl.2 h)
    (isOpen_iUnion fun c ↦
      isOpen_range_comap_crossedCocycleOrbitHom e hΓ.isUnit c).isClosed_compl.isLocallyClosed
  exact hc (Set.mem_iUnion.2 ⟨c,
    (kernelPoint_mem_range_comap_crossedCocycleOrbitHom_iff e).2 (MulAction.mem_orbit_self c)⟩)

/-- The orbits of two crossed cocycles that are not gauge equivalent are disjoint in the scheme of
crossed cocycles. -/
theorem disjoint_range_comap_crossedCocycleOrbitHom {c c' : CrossedCocycle (pointsAction ρ k)}
    (h : c' ∉ MulAction.orbit (WithConv (H →ₐ[k] k)) c) :
    Disjoint (Set.range (comap (e.crossedCocycleOrbitHom c : A →+* H)))
      (Set.range (comap (e.crossedCocycleOrbitHom c' : A →+* H))) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  intro hn
  obtain ⟨d, hd, hd'⟩ := exists_kernelPoint_mem e hn
    ((isOpen_range_comap_crossedCocycleOrbitHom e hΓ.isUnit c).inter
      (isOpen_range_comap_crossedCocycleOrbitHom e hΓ.isUnit c')).isLocallyClosed
  have h₁ := (kernelPoint_mem_range_comap_crossedCocycleOrbitHom_iff e).1 hd
  have h₂ := (kernelPoint_mem_range_comap_crossedCocycleOrbitHom_iff e).1 hd'
  exact h (MulAction.orbit_eq_iff.1
    ((MulAction.orbit_eq_iff.2 h₂).symm.trans (MulAction.orbit_eq_iff.2 h₁)))

/-- **The orbits of crossed cocycles of a finite group are open and closed.** Let `G` be a smooth
affine group over an algebraically closed field `k` with an action of a finite group `Γ` whose order
is invertible in `k`. Then the orbit of each crossed cocycle with values in `G(k)` is open and
closed in the scheme of crossed cocycles. -/
theorem isClopen_range_comap_crossedCocycleOrbitHom (c : CrossedCocycle (pointsAction ρ k)) :
    IsClopen (Set.range (comap (e.crossedCocycleOrbitHom c : A →+* H))) := by
  refine ⟨⟨?_⟩, isOpen_range_comap_crossedCocycleOrbitHom e hΓ.isUnit c⟩
  -- The complement is the union of the other orbits.
  have h : (Set.range (comap (e.crossedCocycleOrbitHom c : A →+* H)))ᶜ =
      ⋃ (c' : CrossedCocycle (pointsAction ρ k))
        (_ : c' ∉ MulAction.orbit (WithConv (H →ₐ[k] k)) c),
          Set.range (comap (e.crossedCocycleOrbitHom c' : A →+* H)) := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_)
      (Set.iUnion₂_subset fun c' hc' ↦
        (disjoint_range_comap_crossedCocycleOrbitHom e hΓ hc').subset_compl_left)
    obtain ⟨c', hc'⟩ := Set.mem_iUnion.1
      ((iUnion_range_comap_crossedCocycleOrbitHom e hΓ).symm.subset (Set.mem_univ x))
    exact Set.mem_iUnion₂.2 ⟨c', fun h ↦
      hx ((range_comap_crossedCocycleOrbitHom_eq_of_mem_orbit e h).subset hc'), hc'⟩
  rw [h]
  exact isOpen_iUnion fun c' ↦ isOpen_iUnion fun _ ↦
    isOpen_range_comap_crossedCocycleOrbitHom e hΓ.isUnit c'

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
  have hU (c : CrossedCocycle (pointsAction ρ k)) :
      (U (Quotient.mk'' c) : Set (PrimeSpectrum A)) =
        Set.range (comap (e.crossedCocycleOrbitHom c : A →+* H)) := by
    have h : MulAction.orbitRel (WithConv (H →ₐ[k] k)) (CrossedCocycle (pointsAction ρ k))
        (Quotient.mk'' c : CrossedCocycle.GaugeClass (pointsAction ρ k)).out c :=
      Quotient.exact' (Quotient.out_eq' _)
    exact range_comap_crossedCocycleOrbitHom_eq_of_mem_orbit e (MulAction.orbitRel_apply.1 h)
  refine ⟨fun q ↦ (isIdempotentElemEquivClopens.symm (U q)).val,
    completeOrthogonalIdempotents_isIdempotentElemEquivClopens_symm U (fun q q' h ↦ ?_)
      (top_unique fun x _ ↦ ?_), fun c ↦ ?_⟩
  · refine TopologicalSpace.Clopens.coe_disjoint.1
      (disjoint_range_comap_crossedCocycleOrbitHom e hΓ fun hq ↦ h ?_)
    rw [← Quotient.out_eq' q, ← Quotient.out_eq' q']
    exact Quotient.sound' (MulAction.mem_orbit_symm.1 hq)
  · obtain ⟨c, hc⟩ := Set.mem_iUnion.1
      ((iUnion_range_comap_crossedCocycleOrbitHom e hΓ).symm.subset (Set.mem_univ x))
    exact Finset.le_sup (f := U) (Finset.mem_univ (Quotient.mk'' c)) ((hU c).symm.subset hc)
  · rw [basicOpen_isIdempotentElemEquivClopens_symm]
    exact (hU c).symm

end IsAlgClosed

end CategoryTheory.Functor.CorepresentableBy

namespace TauCeti.CrossedCocycle

open CategoryTheory CategoryTheory.Functor.CorepresentableBy PrimeSpectrum TauCeti.HopfAlgebra
  TauCeti.CommHopfAlgCat WithConv

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {H : _root_.CommHopfAlgCat.{u} k} {Γ : Type*}
  [Group Γ] [Finite Γ] [Algebra.Smooth k H] (hΓ : (Nat.card Γ : k) ≠ 0)

include hΓ

/-- **Finiteness of the gauge classes of a finite group.** Let `G` be a smooth affine group over an
algebraically closed field `k` with an action of a finite group `Γ` whose order is invertible in
`k`. Then there are finitely many crossed cocycles of `Γ` with values in `G(k)` up to the gauge
action of `G(k)`. For the trivial action, these are the homomorphisms `Γ → G(k)` up to
conjugation. -/
theorem finite_gaugeClass_pointsAction (ρ : Γ →* Aut H) :
    Finite (CrossedCocycle.GaugeClass (pointsAction ρ k)) := by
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

end TauCeti.CrossedCocycle
