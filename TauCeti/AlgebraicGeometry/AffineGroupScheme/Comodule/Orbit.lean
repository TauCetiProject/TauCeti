/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Orbit
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Action
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Points
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Basic
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.RingTheory.Smooth.Basic
import TauCeti.Algebra.AlgebraicGroup.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.AffineGroupScheme.FiniteType
import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Flat
import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Proper
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.SourceDescent

/-!
# Orbits of sections for an affine group scheme

Let `G = Spec H` act on an affine scheme `X = Spec A` over `Spec R`, by the action
`TauCeti.ComoduleAlgebra.specModObj` of a coaction of `H` on `A`. A section `x` of `X` is given by
an algebra map `q : A → R`. This file describes the orbit of `x` by the orbit map
`TauCeti.ComoduleAlgebra.orbitAlgHom : A → H` of `q`. The action is the left action
`g • x = x · g⁻¹`, so the orbit morphism `G ⟶ X` contains the antipode of `H`.

The section of `q` is `AlgHom.toSection q`.

## Main definitions

* `TauCeti.ComoduleAlgebra.HasClosedOrbit`: the orbit of the rational point of `q : A → R` is
  closed.

## Main results

* `WithConv.toGroupSection_smul_toSection`: the translate of the section of `q` by the
  section of `g` is the section of the translate of `q` by `g⁻¹`.
* `WithConv.hasClosedOrbit_pointAct_iff`: the orbit of a translate is closed exactly
  when the orbit is closed.
* `TauCeti.ComoduleAlgebra.orbitMap_eq_map_antipodeAlgHom_comp_orbitAlgHom`: the orbit morphism of a
  section is the spectrum of its orbit map, composed with the antipode.
* `TauCeti.ComoduleAlgebra.orbit_eq_range_comap_orbitAlgHom`: the orbit of a section is the image of
  its orbit map on prime spectra.
* `TauCeti.ComoduleAlgebra.hasClosedOrbit_iff_isClosed_range_comap_orbitAlgHom`: an orbit is closed
  exactly when its orbit map has closed image on prime spectra.
* `TauCeti.ComoduleAlgebra.orbitClosure_eq_zeroLocus_ker_orbitAlgHom`: the orbit closure of a
  section is the zero locus of the kernel of its orbit map.
* `TauCeti.ComoduleAlgebra.left_apply_mem_orbitClosure_iff_ker_le`: over a field, the rational
  points in the orbit closure of a rational point.
* `Set.Nonempty.orbit_subset_zeroLocus`: over a field, an orbit meeting the zero locus of a
  stable ideal lies in that zero locus. In particular, an orbit meeting the closure of a second
  orbit lies in that closure (`Set.Nonempty.orbit_subset_orbitClosure`).
* `TauCeti.ComoduleAlgebra.faithfullyFlat_range_orbitAlgHom`: over a field, if the orbit is closed,
  `H` and `A` are of finite type, and `H` is geometrically reduced, then `H` is faithfully flat over
  the image of the orbit map.
* `TauCeti.ComoduleAlgebra.smooth_range_orbitAlgHom`: in this situation the image of the orbit map
  is smooth over the field.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Chapter 0, §1.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open WithConv
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace TauCeti.ComoduleAlgebra

universe u

/-- The affine group scheme `G = Spec H` over `Spec R`. -/
local notation "𝐆[" R ", " H "]" =>
  Grp.X (Functor.obj (hopfSpec (CommRingCat.of R)) (op (CommHopfAlgCat.of R H)))

/-- The affine scheme `X = Spec A` over `Spec R`. -/
local notation "𝐗[" R ", " A "]" =>
  Functor.obj (algSpec (CommRingCat.of R)) (op (CommAlgCat.of R A))

attribute [local instance] specModObj

variable {R H A : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]

/-- The orbit morphism `g ↦ g • x` is the spectrum of the orbit map `A → H`, composed with the
antipode, for the section `x` of `X = Spec A` that is given by `q : A → R`. -/
theorem orbitMap_eq_map_antipodeAlgHom_comp_orbitAlgHom
    {x : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ 𝐗[R, A]} {q : A →ₐ[R] R}
    (hq : toUnit 𝐗[R, R] ≫ x = (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom q).op) :
    orbitMap 𝐆[R, H] x = (algSpec (CommRingCat.of R)).map
      (CommAlgCat.ofHom ((HopfAlgebra.antipodeAlgHom R H).comp (orbitAlgHom H q))).op := by
  have h₁ : toUnit 𝐆[R, H] ≫ x = (algSpec (CommRingCat.of R)).map
      (CommAlgCat.ofHom ((Algebra.ofId R H).comp q)).op := by
    rw [CommAlgCat.ofHom_comp, op_comp, Functor.map_comp, ← hq, ← Category.assoc]
    exact congrArg (· ≫ x) (toUnit_unique _ _)
  have h₂ := comp_orbitAlgHom (HopfAlgebra.antipodeAlgHom R H) q
  rw [h₂, ← Category.id_comp (orbitMap 𝐆[R, H] x), comp_orbitMap, h₁]
  have h := specModObj_smul_map R H A H (AlgHom.id R H) ((Algebra.ofId R H).comp q)
  have hid : (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom (AlgHom.id R H)).op = 𝟙 𝐆[R, H] :=
    (algSpec (CommRingCat.of R)).map_id _
  rw [hid, AlgHom.id_comp] at h
  rwa [AlgHom.pointAct_def, ofConv_toConv]

/-- **The orbit is the image of the orbit map** `A → H` on prime spectra, for the section `x` of
`X = Spec A` that is given by `q : A → R`. The antipode in the orbit morphism `g ↦ g • x` only
permutes the points of `Spec H`. -/
theorem orbit_eq_range_comap_orbitAlgHom
    {x : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ 𝐗[R, A]} {q : A →ₐ[R] R}
    (hq : toUnit 𝐗[R, R] ≫ x = (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom q).op) :
    SchemeAction.orbit 𝐆[R, H] x =
      Set.range (PrimeSpectrum.comap (orbitAlgHom H q : A →+* H)) := by
  have hsurj : Function.Surjective
      (PrimeSpectrum.comap (HopfAlgebra.antipodeAlgHom R H : H →+* H)) := by
    rw [← HopfAlgebra.antipodeAlgEquiv_toRingHom]
    exact (PrimeSpectrum.isHomeomorph_comap_of_bijective
      (HopfAlgebra.antipodeAlgEquiv (R := R) (A := H)).bijective).surjective
  rw [SchemeAction.orbit_def, orbitMap_eq_map_antipodeAlgHom_comp_orbitAlgHom hq,
    algSpec_map_left_ofAlgHom, ← hsurj.range_comp]
  -- `Spec.map f` is `PrimeSpectrum.comap f.hom` on points by definition (`Spec.map_apply`).
  exact congrArg Set.range (PrimeSpectrum.comap_comp (orbitAlgHom H q : A →+* H)
    (HopfAlgebra.antipodeAlgHom R H : H →+* H))

/-- **The orbit closure is the zero locus of the kernel of the orbit map** `A → H`, for the section
`x` of `X = Spec A` that is given by `q : A → R`. If `H` is flat, this kernel is a stable ideal by
`AlgHom.coact_mem_map_includeLeft_ker` and `coact_orbitAlgHom`. -/
theorem orbitClosure_eq_zeroLocus_ker_orbitAlgHom
    {x : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ 𝐗[R, A]} {q : A →ₐ[R] R}
    (hq : toUnit 𝐗[R, R] ≫ x = (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom q).op) :
    SchemeAction.orbitClosure 𝐆[R, H] x =
      PrimeSpectrum.zeroLocus (RingHom.ker (orbitAlgHom H q : A →+* H) : Set A) := by
  rw [SchemeAction.orbitClosure_def, orbit_eq_range_comap_orbitAlgHom hq]
  -- The topology of `Spec A` is the Zariski topology of `PrimeSpectrum A` by definition.
  exact PrimeSpectrum.closure_range_comap _

/-- Over a field `k`, let the rational points `x` and `y` of `Spec A` correspond to `q` and `r`.
Then `y` is in the closure of the orbit of `x` if and only if `r` vanishes on the functions that
vanish on the orbit. -/
theorem left_apply_mem_orbitClosure_iff_ker_le {k H A : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]
    {x y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A]} {q r : A →ₐ[k] k}
    (hq : toUnit 𝐗[k, k] ≫ x = (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom q).op)
    (hr : toUnit 𝐗[k, k] ≫ y = (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom r).op)
    (a : (𝟙_ (Over (Spec (CommRingCat.of k)))).left) :
    y.left a ∈ SchemeAction.orbitClosure 𝐆[k, H] x ↔
      RingHom.ker (orbitAlgHom H q : A →+* H) ≤ RingHom.ker (r : A →+* k) := by
  have hy : (toUnit 𝐗[k, k]).left ≫ y.left = Spec.map (CommRingCat.ofHom (r : A →+* k)) :=
    (Over.comp_left _ _).symm.trans <|
      (congrArg Over.Hom.left hr).trans (algSpec_map_left_ofAlgHom k r)
  -- The schemes underlying `𝟙_`, `𝐗[k, k]` and `𝐗[k, A]` are `Spec k`, `Spec k` and `Spec A` by
  -- definition. The type ascriptions in the proof of `ha` use this.
  have ha : y.left a = PrimeSpectrum.comap (r : A →+* k) (IsLocalRing.closedPoint k) := by
    obtain rfl : (toUnit 𝐗[k, k]).left (IsLocalRing.closedPoint k) = a :=
      Subsingleton.elim (α := Spec (.of k)) _ _
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans <|
      (congrArg (fun f : Spec (.of k) ⟶ Spec (.of A) ↦ f (IsLocalRing.closedPoint k)) hy).trans <|
        Spec.map_apply _ _
  rw [orbitClosure_eq_zeroLocus_ker_orbitAlgHom hq, ha]
  refine (PrimeSpectrum.mem_zeroLocus _ _).trans ?_
  rw [SetLike.coe_subset_coe, PrimeSpectrum.comap_asIdeal,
    Ideal.eq_bot_of_prime (IsLocalRing.closedPoint k).asIdeal, ← RingHom.ker_eq_comap_bot]

/-- **Closed orbits and faithful flatness.** Let `G = Spec H` be a geometrically reduced affine
group of finite type over a field `k`, and let `X = Spec A` be of finite type. If the orbit of the
rational point `x` of `X` is closed, then `H` is faithfully flat over the image of the orbit map
`A → H` of `x`. This image is the coordinate ring of the orbit. -/
theorem faithfullyFlat_range_orbitAlgHom {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing A] [Algebra k A] [ComoduleAlgebra k H A] [Algebra.FiniteType k H]
    [Algebra.FiniteType k A] [Algebra.IsGeometricallyReduced k H]
    {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A]} {q : A →ₐ[k] k}
    (hq : toUnit 𝐗[k, k] ≫ x = (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom q).op)
    (hx : IsClosed (SchemeAction.orbit 𝐆[k, H] x)) :
    Module.FaithfullyFlat (orbitAlgHom H q).range H := by
  have : GeometricallyReduced 𝐆[k, H].hom :=
    (morphismProperty_hopfSpec_obj_X_hom_iff k @GeometricallyReduced (.of k H)).2
      (inferInstanceAs (GeometricallyReduced (Spec.algebraMap k H)))
  -- The schemes of `G` and `X` are `Spec H` and `Spec A` by definition.
  let i : SchemeAction.orbitScheme 𝐆[k, H] x ⟶ Spec (.of A) := SchemeAction.orbitι 𝐆[k, H] x
  have : IsClosedImmersion i := (SchemeAction.isClosedImmersion_orbitι_iff 𝐆[k, H] x).mpr hx
  let t : Spec (.of H) ⟶ SchemeAction.orbitScheme 𝐆[k, H] x := SchemeAction.toOrbit 𝐆[k, H] x
  have : Flat t := SchemeAction.flat_toOrbit 𝐆[k, H] x
  have : Surjective t := inferInstanceAs (Surjective (SchemeAction.toOrbit 𝐆[k, H] x))
  -- Compose the orbit projection with the inverse of `G`, to remove the antipode.
  let S : H ≃+* H := (HopfAlgebra.antipodeAlgEquiv (R := k) (A := H)).toRingEquiv
  have hS : (S : H →+* H).comp ((HopfAlgebra.antipodeAlgHom k H).comp (orbitAlgHom H q) : A →+* H) =
      (orbitAlgHom H q : A →+* H) :=
    RingHom.ext fun a ↦ by simp [S]
  refine (orbitAlgHom H q).faithfullyFlat_range_of_comp_eq
    (Spec.map S.toCommRingCatIso.hom ≫ t) i ?_
  have ht : t ≫ i = Spec.map (CommRingCat.ofHom
      ((HopfAlgebra.antipodeAlgHom k H).comp (orbitAlgHom H q) : A →+* H)) := by
    refine (SchemeAction.toOrbit_ι 𝐆[k, H] x).trans ?_
    rw [orbitMap_eq_map_antipodeAlgHom_comp_orbitAlgHom hq, algSpec_map_left_ofAlgHom]
  rw [Category.assoc, ht, ← Spec.map_comp]
  exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) hS

/-- **Closed orbits are smooth, on coordinate rings.** Let `G = Spec H` be a geometrically reduced
affine group of finite type over a field `k`, and let `X = Spec A` be of finite type. If `H` is
faithfully flat over the image of the orbit map `A → H` of a rational point, then this image is
smooth over `k`. If the orbit is closed, the hypothesis is
`TauCeti.ComoduleAlgebra.faithfullyFlat_range_orbitAlgHom`, and the image is the coordinate ring of
the orbit. -/
theorem smooth_range_orbitAlgHom {k H A : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing A] [Algebra k A] [ComoduleAlgebra k H A] [Algebra.FiniteType k H]
    [Algebra.FiniteType k A] [Algebra.IsGeometricallyReduced k H] (q : A →ₐ[k] k)
    [Module.FaithfullyFlat (orbitAlgHom H q).range H] :
    Algebra.Smooth k (orbitAlgHom H q).range := by
  have : Algebra.Smooth k H := (smoothCommHopfAlgProperty_iff _).mp <|
    smoothCommHopfAlgProperty_of_geometricallyReduced k (.of k H) (.of_isGeometricallyReduced _)
  exact (orbitAlgHom H q).smooth_range_of_faithfullyFlat

noncomputable section

/-- The action on the underlying affine scheme of `hopfSpec` for bialgebra sections. -/
local instance : ModObj ((Spec (.of H)).asOver (Spec (.of R))) 𝐗[R, A] :=
  specModObj R H A

/-- The translate of the section of `q` by the section of `g` is the section of the translate of `q`
by `g⁻¹`. -/
@[simp]
theorem _root_.WithConv.toGroupSection_smul_toSection (g : WithConv (H →ₐ[R] R)) (q : A →ₐ[R] R) :
    g.toGroupSection • q.toSection = (q.pointAct g⁻¹).toSection := by
  refine (cancel_epi (toUnit 𝐗[R, R])).1 ?_
  refine (ModObj.comp_smul _ _ _).trans ?_
  rw [AlgHom.toUnit_comp_toSection, AlgHom.toUnit_comp_toSection, AlgHom.pointAct_def]
  have hi : (g⁻¹).ofConv = g.ofConv.comp (HopfAlgebra.antipodeAlgHom R H) :=
    AlgHom.ext fun h ↦ WithConv.algHom_inv_apply g h
  simp only [g.toUnit_comp_toGroupSection, hi]
  -- The group object in `specModObj_smul_map` has underlying scheme `(Spec H).asOver`
  -- by definition. The local instance above uses precisely this action.
  exact specModObj_smul_map R H A R g.ofConv q

/-- The inverse section acts by the original convolution point. -/
@[simp]
theorem _root_.WithConv.toGroupSection_inv_smul_toSection (g : WithConv (H →ₐ[R] R))
    (q : A →ₐ[R] R) :
    g.toGroupSection⁻¹ • q.toSection = (q.pointAct g).toSection := by
  rw [← WithConv.toGroupSection_inv, WithConv.toGroupSection_smul_toSection, inv_inv]

end

variable (H) in
/-- The orbit of the rational point of `q : A → R` under the group scheme `Spec H` is closed. -/
def HasClosedOrbit (q : A →ₐ[R] R) : Prop :=
  IsClosed (SchemeAction.orbit 𝐆[R, H] q.toSection)

/-- The orbit of `q` is closed exactly when the orbit of the section of `q` is closed. -/
theorem hasClosedOrbit_iff {q : A →ₐ[R] R} :
    HasClosedOrbit H q ↔ IsClosed (SchemeAction.orbit 𝐆[R, H] q.toSection) :=
  Iff.rfl

/-- The orbit of `q` is closed exactly when its orbit map `A → H` has closed image on prime
spectra. -/
theorem hasClosedOrbit_iff_isClosed_range_comap_orbitAlgHom {q : A →ₐ[R] R} :
    HasClosedOrbit H q ↔
      IsClosed (Set.range (PrimeSpectrum.comap (orbitAlgHom H q : A →+* H))) := by
  rw [hasClosedOrbit_iff, orbit_eq_range_comap_orbitAlgHom q.toUnit_comp_toSection]
  -- The topology of `Spec A` is the Zariski topology of `PrimeSpectrum A` by definition.
  exact Iff.rfl

/-- The orbit of a translate is closed exactly when the orbit is closed. -/
@[simp]
theorem _root_.WithConv.hasClosedOrbit_pointAct_iff {q : A →ₐ[R] R} (g : WithConv (H →ₐ[R] R)) :
    HasClosedOrbit H (q.pointAct g) ↔ HasClosedOrbit H q := by
  rw [hasClosedOrbit_iff, hasClosedOrbit_iff, ← g.toGroupSection_inv_smul_toSection]
  -- By definition, `hopfSpec` has underlying scheme `Spec H`. Both sides use its
  -- group inverse and the action given by `specModObj`.
  exact iff_of_eq (congrArg IsClosed (SchemeAction.orbit_smul 𝐆[R, H] g.toGroupSection⁻¹
    q.toSection))

section Field

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]

/-- Over a field, an orbit meeting the zero locus of a stable ideal lies in that zero locus.
The intersection point need not be rational. -/
theorem _root_.Set.Nonempty.orbit_subset_zeroLocus
    {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A]} {J : Ideal A}
    (h : (SchemeAction.orbit 𝐆[k, H] x ∩ PrimeSpectrum.zeroLocus (J : Set A)).Nonempty)
    (hJ : ∀ b : A, b ∈ J → Comodule.coact (R := k) (C := H) b ∈
      J.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] TensorProduct k A H)) :
    SchemeAction.orbit 𝐆[k, H] x ⊆ PrimeSpectrum.zeroLocus (J : Set A) := by
  obtain ⟨q, rfl⟩ := AlgHom.toSection_bijective.2 x
  obtain ⟨_, hp, hpJ⟩ := h
  rw [orbit_eq_range_comap_orbitAlgHom q.toUnit_comp_toSection] at hp
  obtain ⟨P, rfl⟩ := hp
  -- The points of `𝐗[k, A]` are those of `PrimeSpectrum A` by definition.
  have hJP : J ≤ (PrimeSpectrum.comap (orbitAlgHom H q : A →+* H) P).asIdeal :=
    SetLike.coe_subset_coe.mp ((PrimeSpectrum.mem_zeroLocus _ _).mp hpJ)
  have hP (b : A) (hb : b ∈ J) : orbitAlgHom H q b ∈ P.asIdeal := by simpa using hJP hb
  -- The intersection may have no rational point. Undo its translation modulo `P`.
  have hq (b : A) (hb : b ∈ J) : q b = 0 := by
    have h := (orbitAlgHom H q).pointAct_mem_of_coact_mem (hJ b hb)
      (WithConv.toConv (HopfAlgebra.antipodeAlgHom k H)) (I := P.asIdeal) hP
    rw [orbitAlgHom_pointAct_antipodeAlgHom, AlgHom.comp_apply, Algebra.ofId_apply] at h
    by_contra hb0
    exact P.asIdeal.notMem_of_isUnit ((IsUnit.mk0 _ hb0).map (algebraMap k H)) h
  -- Translate `q` by the universal `H`-point.
  have hu := le_ker_pointAct (H := H) (R := k) (J := J) hJ
    ((Algebra.ofId k H).comp q) (WithConv.toConv (AlgHom.id k H)) fun b hb ↦ by simp [hq b hb]
  rw [← orbitAlgHom_def] at hu
  refine (SchemeAction.orbit_subset_orbitClosure _ _).trans ?_
  rw [orbitClosure_eq_zeroLocus_ker_orbitAlgHom q.toUnit_comp_toSection]
  exact PrimeSpectrum.zeroLocus_anti_mono_ideal hu

/-- If an orbit meets the closure of another orbit, it lies in that closure. The intersection
point need not be rational. -/
theorem _root_.Set.Nonempty.orbit_subset_orbitClosure
    {x y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A]}
    (h : (SchemeAction.orbit 𝐆[k, H] x ∩ SchemeAction.orbitClosure 𝐆[k, H] y).Nonempty) :
    SchemeAction.orbit 𝐆[k, H] x ⊆ SchemeAction.orbitClosure 𝐆[k, H] y := by
  obtain ⟨r, rfl⟩ := AlgHom.toSection_bijective.2 y
  rw [orbitClosure_eq_zeroLocus_ker_orbitAlgHom r.toUnit_comp_toSection] at h ⊢
  exact h.orbit_subset_zeroLocus
    (fun _ ↦ (orbitAlgHom H r).coact_mem_map_includeLeft_ker (coact_orbitAlgHom r))

end Field

end TauCeti.ComoduleAlgebra
