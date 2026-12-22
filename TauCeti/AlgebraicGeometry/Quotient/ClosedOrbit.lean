/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.PointHom
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.ComoduleAction
public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Basic
public import TauCeti.AlgebraicGeometry.Quotient.ComoduleAlgebra
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Quotient
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.StableIdeal
import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.AlgebraicGeometry.GroupAction.ClosedOrbit
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# Closed orbits and the points of the affine quotient

Let `G = Spec H` be a linearly reductive affine group scheme over a field `k`, and let it act on an
affine scheme `X = Spec A`. This file describes the points of the affine quotient
`X // G = Spec A^{co H}` by orbits. Two rational points of `X` have the same image in `X // G`
exactly when their orbit closures meet. If `k` is algebraically closed and `G` and `X` are of
finite type, each closed point of `X // G` is the image of exactly one closed orbit. The schemes
`G` and `X` can be nonreduced and reducible.

The action is `TauCeti.ComoduleAlgebra.specModObj`, the left action `g • x = x · g⁻¹` of the right
coaction, and the orbits are the geometric orbits `TauCeti.SchemeAction.orbit`.

The orbit closure of `x` is the zero locus of the kernel of its orbit map
`TauCeti.ComoduleAlgebra.orbitAlgHom : A → H`. This kernel is a stable ideal, so disjoint orbit
closures have disjoint images
(`TauCeti.ComoduleAlgebra.disjoint_image_comap_zeroLocus`). A fibre over a closed point is closed
and stable, so it contains a closed orbit
(`TauCeti.SchemeAction.exists_isClosed_orbit_subset_of_isClosed`).

## Main results

In the namespace `TauCeti.ComoduleAlgebra.AffineQuotient`:

* `overProjection`: the quotient morphism as a morphism over `Spec R`.
* `smul_overProjection`, `smul_left_projection`: the quotient morphism is constant on the orbits of
  points with values in any scheme.
* `orbitMap_eq_map_orbitAlgHom`: the orbit morphism of a section is the spectrum of its orbit map
  `A → H`, composed with the antipode.
* `orbitClosure_eq_zeroLocus_ker_orbitAlgHom`: the orbit closure of a section is the zero locus of
  the kernel of its orbit map.
* `projection_eq_iff_nonempty_orbitClosure_inter_of_isLinearlyReductive`: two rational
  points have the same image exactly when their orbit closures meet.
* `existsUnique_isClosed_orbit_subset_preimage_projection_of_isLinearlyReductive`: the fibre over a
  closed point contains exactly one closed orbit.

## References

* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Chapter 1, §2, Theorem 1.1 and Corollary 1.2.
* G. Böckle, M. Harris, C. Khare, J. A. Thorne, arXiv:1609.03491v2, §3, Proposition 3.2.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open Algebra.TensorProduct (productMap)
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj

namespace TauCeti.ComoduleAlgebra.AffineQuotient

universe u

/-- The affine group scheme `G = Spec H` over `Spec R`. -/
local notation "𝐆[" R ", " H "]" =>
  Grp.X (Functor.obj (hopfSpec (CommRingCat.of R)) (op (CommHopfAlgCat.of R H)))

/-- The affine scheme `X = Spec A` over `Spec R`. -/
local notation "𝐗[" R ", " A "]" =>
  Functor.obj (algSpec (CommRingCat.of R)) (op (CommAlgCat.of R A))

attribute [local instance] specModObj

section Projection

variable {R H A : Type u} [CommRing R] [CommRing H] [Bialgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]

variable (R H A) in
/-- The quotient morphism as a morphism over `Spec R`. -/
noncomputable def overProjection : 𝐗[R, A] ⟶ 𝐗[R, coinvariants R H A] :=
  (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom (coinvariants R H A).val).op

/-- The scheme morphism under `overProjection` is the quotient morphism `projection`. -/
@[simp]
theorem overProjection_left : (overProjection R H A).left = projection R H A := by
  rw [projection_def]
  rfl

end Projection

/-- The image of a rational point in `X // G` is a closed point. -/
theorem isClosed_singleton_projection {k H A : Type u} [Field k] [CommRing H] [Bialgebra k H]
    [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A])
    (a : (𝟙_ (Over (Spec (CommRingCat.of k)))).left) :
    IsClosed {projection k H A (x.left a)} := by
  obtain rfl : a = IsLocalRing.closedPoint k :=
    Subsingleton.elim (α := Spec (CommRingCat.of k)) _ _
  have h : projection k H A (x.left (IsLocalRing.closedPoint k)) =
      (x.left ≫ projection k H A) (IsLocalRing.closedPoint k) :=
    (Scheme.Hom.comp_apply _ _ _).symm
  have h' : (x ≫ overProjection k H A).left = x.left ≫ projection k H A :=
    (Over.comp_left ..).trans (congrArg (x.left ≫ ·) overProjection_left)
  rw [h, ← h']
  exact TauCeti.AlgebraicGeometry.isClosed_singleton_of_section
    (Over.w (x ≫ overProjection k H A))

section Invariance

variable {R H A : Type u} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]

/-- The quotient morphism over `Spec R` is invariant: a translate `g • x` of a point `x` of `X` with
values in any scheme `T` over `Spec R` has the same image in `X // G` as `x`. -/
@[reassoc (attr := simp)]
theorem smul_overProjection {T : Over (Spec (CommRingCat.of R))} (g : T ⟶ 𝐆[R, H])
    (x : T ⟶ 𝐗[R, A]) : (g • x) ≫ overProjection R H A = x ≫ overProjection R H A := by
  have h₁ : (CommAlgCat.ofHom (coactAlgHom R H A)).op ≫
        (CommAlgCat.ofHom (coinvariants R H A).val).op =
      fst (op (CommAlgCat.of R A)) (op (CommAlgCat.of R H)) ≫
        (CommAlgCat.ofHom (coinvariants R H A).val).op := by
    apply Quiver.Hom.unop_inj
    apply CommAlgCat.hom_ext
    ext a
    simpa using mem_coinvariants.1 a.property
  have h₂ := congrArg (· ≫ overProjection R H A) (specModObj_smul R H A)
  simp only [overProjection, Category.assoc, ← Functor.map_comp, h₁, lift_fst_assoc] at h₂
  rw [Functor.map_comp, Functor.Monoidal.μ_snd_assoc] at h₂
  rw [Hom.smul_def, Category.assoc]
  exact (congrArg (lift g x ≫ ·) h₂).trans (lift_snd_assoc g x _)

/-- **The quotient morphism is constant on orbits**: a translate `g • x` of a point `x` of `X` with
values in any scheme `T` has the same image in `X // G` as `x`. -/
@[reassoc (attr := simp)]
theorem smul_left_projection {T : Over (Spec (CommRingCat.of R))} (g : T ⟶ 𝐆[R, H])
    (x : T ⟶ 𝐗[R, A]) : (g • x).left ≫ projection R H A = x.left ≫ projection R H A := by
  rw [← overProjection_left]
  exact congrArg Over.Hom.left (smul_overProjection g x)

/-- Each section `x` of `X = Spec A` is given by an algebra map `q : A → R`. -/
theorem exists_toUnit_comp_eq_map (x : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ 𝐗[R, A]) :
    ∃ q : A →ₐ[R] R,
      toUnit 𝐗[R, R] ≫ x = (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom q).op := by
  obtain ⟨φ, hφ⟩ := algSpec.fullyFaithful.map_surjective (toUnit 𝐗[R, R] ≫ x)
  exact ⟨φ.unop.hom, hφ.symm⟩

/-- The orbit morphism `g ↦ g • x` is the spectrum of the orbit map `A → H`, composed with the
antipode, for the section `x` of `X = Spec A` that is given by `q : A → R`. -/
theorem orbitMap_eq_map_orbitAlgHom
    {x : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ 𝐗[R, A]} {q : A →ₐ[R] R}
    (hq : toUnit 𝐗[R, R] ≫ x = (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom q).op) :
    orbitMap 𝐆[R, H] x = (algSpec (CommRingCat.of R)).map
      (CommAlgCat.ofHom ((HopfAlgebra.antipodeAlgHom R H).comp (orbitAlgHom H q))).op := by
  have h₁ : toUnit 𝐆[R, H] ≫ x = (algSpec (CommRingCat.of R)).map
      (CommAlgCat.ofHom ((Algebra.ofId R H).comp q)).op := by
    rw [CommAlgCat.ofHom_comp, op_comp, Functor.map_comp, ← hq, ← Category.assoc]
    exact congrArg (· ≫ x) (toUnit_unique _ _)
  have h₂ : (HopfAlgebra.antipodeAlgHom R H).comp (orbitAlgHom H q) =
      (Algebra.TensorProduct.lift ((Algebra.ofId R H).comp q)
        ((AlgHom.id R H).comp (HopfAlgebra.antipodeAlgHom R H)) fun _ _ ↦ .all _ _).comp
          (coactAlgHom R H A) := by
    rw [orbitAlgHom_def, ← AlgHom.comp_assoc, Algebra.TensorProduct.comp_productMap,
      ← AlgHom.comp_assoc,
      Subsingleton.elim ((HopfAlgebra.antipodeAlgHom R H).comp (Algebra.ofId R H))
        (Algebra.ofId R H)]
    -- `productMap f g` is by definition `lift f g` for maps to a commutative algebra.
    rfl
  rw [h₂, ← Category.id_comp (orbitMap 𝐆[R, H] x), comp_orbitMap, h₁]
  have h := specModObj_smul_map R H A H (AlgHom.id R H) ((Algebra.ofId R H).comp q)
  have hid : (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom (AlgHom.id R H)).op = 𝟙 𝐆[R, H] :=
    (algSpec (CommRingCat.of R)).map_id _
  rwa [hid] at h

/-- **The orbit closure is the zero locus of the kernel of the orbit map** `A → H`, for the section
`x` of `X = Spec A` that is given by `q : A → R`. If `H` is flat, this kernel is a stable ideal by
`coact_mem_map_includeLeft_ker` and `coact_orbitAlgHom`. -/
theorem orbitClosure_eq_zeroLocus_ker_orbitAlgHom
    {x : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ 𝐗[R, A]} {q : A →ₐ[R] R}
    (hq : toUnit 𝐗[R, R] ≫ x = (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom q).op) :
    SchemeAction.orbitClosure 𝐆[R, H] x =
      PrimeSpectrum.zeroLocus (RingHom.ker (orbitAlgHom H q : A →+* H) : Set A) := by
  have hinj : Function.Injective (HopfAlgebra.antipodeAlgHom R H : H →+* H) := by
    rw [← HopfAlgebra.antipodeAlgEquiv_toRingHom]
    exact (HopfAlgebra.antipodeAlgEquiv (R := R) (A := H)).injective
  rw [← RingHom.ker_comp_of_injective (orbitAlgHom H q : A →+* H) hinj,
    SchemeAction.orbitClosure_def,
    SchemeAction.orbit_def, orbitMap_eq_map_orbitAlgHom hq]
  exact PrimeSpectrum.closure_range_comap _

end Invariance

section Field

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]

/-- The orbit closure of a rational point `x` lies in the fibre of `X ⟶ X // G` through `x`. -/
theorem orbitClosure_subset_preimage_projection
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A])
    (a : (𝟙_ (Over (Spec (CommRingCat.of k)))).left) :
    SchemeAction.orbitClosure 𝐆[k, H] x ⊆
      projection k H A ⁻¹' {projection k H A (x.left a)} := by
  rw [SchemeAction.orbitClosure_def]
  refine closure_minimal ?_ ((isClosed_singleton_projection x a).preimage
    (projection k H A).continuous)
  intro p hp
  obtain ⟨g, rfl⟩ := (SchemeAction.mem_orbit _ _ _).1 hp
  have h := smul_left_projection (𝟙 𝐆[k, H]) (toUnit 𝐆[k, H] ≫ x)
  rw [← comp_orbitMap, Category.id_comp, Over.comp_left] at h
  have hg : projection k H A ((orbitMap 𝐆[k, H] x).left g) =
      projection k H A (x.left ((toUnit 𝐆[k, H]).left g)) := congrArg (fun f ↦ f g) h
  exact hg.trans (congrArg (fun b ↦ projection k H A (x.left b))
    (Subsingleton.elim (α := Spec (CommRingCat.of k)) _ _))

/-- **Points of the affine quotient and orbit closures.** For a linearly reductive group over a
field, two rational points of `X` have the same image in `X // G` exactly when their orbit closures
meet. -/
theorem projection_eq_iff_nonempty_orbitClosure_inter_of_isLinearlyReductive
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H)
    (x y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A])
    (a : (𝟙_ (Over (Spec (CommRingCat.of k)))).left) :
    projection k H A (x.left a) = projection k H A (y.left a) ↔
      (SchemeAction.orbitClosure 𝐆[k, H] x ∩ SchemeAction.orbitClosure 𝐆[k, H] y).Nonempty := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨q, hq⟩ := exists_toUnit_comp_eq_map x
    obtain ⟨r, hr⟩ := exists_toUnit_comp_eq_map y
    have hxI := orbitClosure_eq_zeroLocus_ker_orbitAlgHom (H := H) hq
    have hyJ := orbitClosure_eq_zeroLocus_ker_orbitAlgHom (H := H) hr
    have hx := SchemeAction.orbit_subset_orbitClosure 𝐆[k, H] x
      (SchemeAction.left_apply_mem_orbit 𝐆[k, H] x a)
    have hy := SchemeAction.orbit_subset_orbitClosure 𝐆[k, H] y
      (SchemeAction.left_apply_mem_orbit 𝐆[k, H] y a)
    rw [Set.not_nonempty_iff_eq_empty, ← Set.disjoint_iff_inter_eq_empty, hxI, hyJ] at hne
    rw [hxI] at hx
    rw [hyJ] at hy
    rw [projection_def] at h
    exact (disjoint_image_comap_zeroLocus hH
      (fun _ ↦ coact_mem_map_includeLeft_ker (orbitAlgHom H q) (coact_orbitAlgHom q))
      (fun _ ↦ coact_mem_map_includeLeft_ker (orbitAlgHom H r) (coact_orbitAlgHom r)) hne).ne_of_mem
      (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy) h
  · rintro ⟨p, hpx, hpy⟩
    exact (orbitClosure_subset_preimage_projection x a hpx).symm.trans
      (orbitClosure_subset_preimage_projection y a hpy)

/-! The group scheme and the scheme are quasi-compact, and of finite type if `H` and `A` are. The
functors `hopfSpec` and `algSpec` hide the spectra from the search for instances, so the proofs name
the spectra. -/

private local instance locallyOfFiniteType_hopfSpec [Algebra.FiniteType k H] :
    LocallyOfFiniteType (𝐆[k, H]).hom := by
  -- `hopfSpec` sends `H` to the structure morphism `Spec H ⟶ Spec k`, by definition.
  change LocallyOfFiniteType (Spec.algebraMap k H)
  infer_instance

omit [ComoduleAlgebra k H A] in
private local instance locallyOfFiniteType_algSpec [Algebra.FiniteType k A] :
    LocallyOfFiniteType (𝐗[k, A]).hom := by
  rw [algSpec_obj_hom]
  exact inferInstanceAs (LocallyOfFiniteType (Spec.algebraMap k A))

private local instance compactSpace_hopfSpec : CompactSpace (𝐆[k, H]).left :=
  inferInstanceAs (CompactSpace (Spec (CommRingCat.of H)))

private local instance compactSpace_algSpec : CompactSpace (𝐗[k, A]).left :=
  inferInstanceAs (CompactSpace (Spec (CommRingCat.of A)))

variable [IsAlgClosed k] [Algebra.FiniteType k H] [Algebra.FiniteType k A]

/-- Two closed orbits in the same fibre of `X ⟶ X // G` are equal. -/
theorem orbit_eq_orbit_of_isLinearlyReductive_of_isClosed_of_projection_eq
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H)
    {x y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A]}
    (hx : IsClosed (SchemeAction.orbit 𝐆[k, H] x)) (hy : IsClosed (SchemeAction.orbit 𝐆[k, H] y))
    (a : (𝟙_ (Over (Spec (CommRingCat.of k)))).left)
    (h : projection k H A (x.left a) = projection k H A (y.left a)) :
    SchemeAction.orbit 𝐆[k, H] x = SchemeAction.orbit 𝐆[k, H] y := by
  rw [projection_eq_iff_nonempty_orbitClosure_inter_of_isLinearlyReductive hH,
    SchemeAction.orbitClosure_def, SchemeAction.orbitClosure_def, hx.closure_eq, hy.closure_eq] at h
  obtain ⟨z, -, hz⟩ := SchemeAction.exists_isClosed_orbit_subset_of_isClosed 𝐆[k, H]
    (hx.inter hy) h fun g ↦
      (Set.mapsTo_iff_image_subset.2
        (SchemeAction.image_translation_orbit 𝐆[k, H] g x).subset).inter_inter
          (Set.mapsTo_iff_image_subset.2 (SchemeAction.image_translation_orbit 𝐆[k, H] g y).subset)
  have key {w : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A]}
      (hw : z.left a ∈ SchemeAction.orbit 𝐆[k, H] w) :
      SchemeAction.orbit 𝐆[k, H] z = SchemeAction.orbit 𝐆[k, H] w := by
    obtain ⟨g, rfl⟩ := (SchemeAction.left_apply_mem_orbit_iff 𝐆[k, H] w z a).1 hw
    exact SchemeAction.orbit_smul 𝐆[k, H] g w
  have hza := hz (SchemeAction.left_apply_mem_orbit 𝐆[k, H] z a)
  exact (key hza.1).symm.trans (key hza.2)

/-- **The unique closed orbit in a fibre of the affine quotient.** Let a linearly reductive group
`G` of finite type over an algebraically closed field act on an affine scheme `X` of finite type.
The fibre of `X ⟶ X // G` over a closed point contains exactly one closed orbit of a rational
point. -/
theorem existsUnique_isClosed_orbit_subset_preimage_projection_of_isLinearlyReductive
    (hH : Coalgebra.IsLinearlyReductive.{u, u, u} k H)
    {p : quotient k H A} (hp : IsClosed {p}) :
    ∃! O : Set (𝐗[k, A]).left, IsClosed O ∧ O ⊆ projection k H A ⁻¹' {p} ∧
      ∃ x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A], SchemeAction.orbit 𝐆[k, H] x = O := by
  obtain ⟨x₀, hx₀⟩ := (surjective_projection_of_isLinearlyReductive (A := A) hH).surj p
  obtain ⟨x, hx, hxp⟩ := SchemeAction.exists_isClosed_orbit_subset_of_isClosed 𝐆[k, H]
    (X := 𝐗[k, A]) (hp.preimage (projection k H A).continuous) ⟨x₀, hx₀⟩ fun g q hq ↦ by
      have h := smul_left_projection (toUnit 𝐗[k, A] ≫ g) (𝟙 𝐗[k, A])
      have h' : (translation 𝐗[k, A] g).hom = (toUnit 𝐗[k, A] ≫ g) • 𝟙 𝐗[k, A] := by
        rw [← comp_translation_hom, Category.id_comp]
      rw [← h'] at h
      have hq' : projection k H A ((translation 𝐗[k, A] g).hom.left q) = projection k H A q :=
        congrArg (fun f ↦ f q) h
      exact hq'.trans hq
  refine ⟨_, ⟨hx, hxp, x, rfl⟩, ?_⟩
  rintro _ ⟨hy, hyp, y, rfl⟩
  let a : (𝟙_ (Over (Spec (CommRingCat.of k)))).left := IsLocalRing.closedPoint k
  exact orbit_eq_orbit_of_isLinearlyReductive_of_isClosed_of_projection_eq hH hy hx a
    ((hyp (SchemeAction.left_apply_mem_orbit 𝐆[k, H] y a)).trans
      (hxp (SchemeAction.left_apply_mem_orbit 𝐆[k, H] x a)).symm)

end Field

end TauCeti.ComoduleAlgebra.AffineQuotient
