/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Integral
public import TauCeti.Algebra.Bialgebra.GeometricallyReductive
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Comodule.Action
public import TauCeti.AlgebraicGeometry.AugmentationPoint.Basic
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver.Sections
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.QuotientMap
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.AlgebraicGeometry.Morphisms.OverTensorUnit
import TauCeti.AlgebraicGeometry.Morphisms.UnderlyingMap
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Over

/-!
# The affine quotient `X // G` of an affine scheme by an affine group action

Let `H` be a commutative `R`-bialgebra and `A` a commutative `H`-comodule algebra, so that the
affine monoid scheme `G = Spec H` acts on `X = Spec A` on the right. The **affine quotient**
`X // G = Spec A^{co H}` is the spectrum of the coinvariants `TauCeti.ComoduleAlgebra.coinvariants`,
with quotient morphism `X ⟶ X // G` induced by the inclusion of the invariant functions.

The quotient morphism is invariant: it has the same composite with the action
`Spec (A ⊗[R] H) ⟶ X` and with the projection `Spec (A ⊗[R] H) ⟶ X`
(`TauCeti.ComoduleAlgebra.AffineQuotient.act_projection`). For a Hopf algebra `H`, it is also
constant on the orbits of the action `TauCeti.ComoduleAlgebra.specModObj`, the left action
`g • x = x · g⁻¹`, for points with values in any scheme over `Spec R`
(`TauCeti.ComoduleAlgebra.AffineQuotient.smul_overProjection`). Every invariant morphism from `X` to
an affine scheme factors uniquely through it
(`TauCeti.ComoduleAlgebra.AffineQuotient.existsUnique_desc`): `X // G` is a categorical quotient
in affine schemes. No hypothesis on `G` is needed for this.

For a reductive group over a field `k` and `A` finitely generated over `k`, `X // G` is the
geometric-invariant-theory quotient of Seshadri. Its points are described here under the hypothesis
that `G` is geometrically reductive (`TauCeti.Bialgebra.IsGeometricallyReductive`), which includes
the linearly reductive groups. Then the projection is surjective
(`TauCeti.ComoduleAlgebra.AffineQuotient.surjective_projection_of_isGeometricallyReductive`), and
two rational points of `X` have the same image exactly when their orbit closures meet
(`projection_eq_iff_nonempty_orbitClosure_inter_of_isGeometricallyReductive`).
If moreover `k` is algebraically closed and `H` and `A` are of finite type, each fibre over a closed
point contains a unique closed orbit
(`existsUnique_isClosed_orbit_subset_preimage_projection_of_isGeometricallyReductive`).
The last two theorems are in `TauCeti.AlgebraicGeometry.Quotient.ClosedOrbit`; the images of closed
stable subsets and the lifting of algebraically closed points are in
`TauCeti.Algebra.Bialgebra.ComoduleAlgebra.GeometricallyReductive`. If `H` is linearly reductive and
`A` is finitely generated over `k`, then `A^{co H}` is finitely generated over `k`
(`TauCeti.ComoduleAlgebra.finiteType_coinvariants`). For geometrically reductive groups, this
finite generation and the universal property for non-affine targets are not proved here.

For a geometrically reductive group over a field, the projection is also universally submersive:
after every base change `T ⟶ X // G`, for an arbitrary scheme `T`, the map from `X ×_{X // G} T` to
`T` is a topological quotient map. The scheme `X` can be nonreduced and reducible, and it need not
be of finite type. Geometric reductivity cannot be omitted. For the additive group acting on `SL₂`
by translations by unipotent upper triangular matrices, the affine quotient is `𝔸²`, and the image
of `SL₂` misses the origin.

The construction and the proof of the universal property follow the affine invariant quotient of
a ring by a monoid action, `TauCeti.AffineInvariantQuotient` in
`TauCeti.AlgebraicGeometry.Quotient.Affine` (its `quotient`, `projection`, `desc` and
`existsUnique_desc`), with the fixed subring replaced by the coinvariants of a coaction.

## Main declarations

* `TauCeti.ComoduleAlgebra.AffineQuotient.quotient`: the affine quotient `Spec A^{co H}`.
* `TauCeti.ComoduleAlgebra.AffineQuotient.projection`: the quotient morphism.
* `TauCeti.ComoduleAlgebra.AffineQuotient.act_projection`: the quotient morphism is invariant.
* `TauCeti.ComoduleAlgebra.AffineQuotient.overProjection`: the quotient morphism as a morphism over
  `Spec R`. Over a field, the image of a rational point is a closed point
  (`TauCeti.ComoduleAlgebra.AffineQuotient.isClosed_singleton_projection`).
* `TauCeti.ComoduleAlgebra.AffineQuotient.smul_overProjection` and
  `TauCeti.ComoduleAlgebra.AffineQuotient.smul_left_projection`: a translate `g • x` of a point has
  the same image in the quotient as `x`, for morphisms over `Spec R` and for the underlying
  morphisms of schemes. `TauCeti.ComoduleAlgebra.AffineQuotient.projection_smul_left_apply` is the
  statement for points of the underlying spaces.
* `TauCeti.ComoduleAlgebra.AffineQuotient.desc`: descent of an invariant morphism to an affine
  target.
* `TauCeti.ComoduleAlgebra.AffineQuotient.existsUnique_desc`: the affine-target universal
  property.
* `TauCeti.ComoduleAlgebra.AffineQuotient.universally_isQuotientMap_projection`: for a
  geometrically reductive group over a field, the quotient morphism is universally submersive.
* `TauCeti.ComoduleAlgebra.AffineQuotient.map` sends an equivariant `φ : A →ₐ[R] B` to a morphism
  `Spec B^{co H} ⟶ Spec A^{co H}`. It commutes with the projections (`projection_map`) and is
  contravariantly functorial (`map_id` and `map_comp`).

For a finite locally free group scheme, the projection is integral and surjective
(`isIntegralHom_projection`, `surjective_projection`), including for non-free actions.
It is finite when `A` is of finite type over the coinvariants (`isFinite_projection`), in
particular when `A` is of finite type over `R` (`isFinite_projection_of_finiteType`).

## References

* C. S. Seshadri, *Geometric reductivity over arbitrary base*, Adv. Math. **26** (1977), 225–274,
  Theorem 3.
* D. Mumford, J. Fogarty, F. Kirwan, *Geometric Invariant Theory*, third edition, Springer (1994),
  Chapter 0, §2 and Chapter 1, §2.
* G. Böckle, M. Harris, C. Khare, J. A. Thorne, arXiv:1609.03491v2, §3 (the paragraph before
  Proposition 3.2, and Proposition 3.2).
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra.AffineQuotient

universe u

variable (R : Type*) (H A : Type u) [CommRing R] [CommRing H] [Bialgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]

/-- The **affine quotient** `X // G = Spec A^{co H}` of `X = Spec A` by the action of
`G = Spec H`: the spectrum of the coinvariants. -/
noncomputable abbrev quotient : Scheme.{u} :=
  Spec (CommRingCat.of (coinvariants R H A))

/-- The quotient morphism `X ⟶ X // G`, induced by the inclusion of the invariant functions. -/
noncomputable def projection : Spec (CommRingCat.of A) ⟶ quotient R H A :=
  Spec.algebraMap (coinvariants R H A) A

/-- The defining equation for the quotient morphism. -/
theorem projection_def : projection R H A = Spec.algebraMap (coinvariants R H A) A := (rfl)

/-- **The quotient morphism is invariant**: composing it with the action
`Spec (coact) : Spec (A ⊗[R] H) ⟶ X` or with the projection
`Spec (a ↦ a ⊗ 1) : Spec (A ⊗[R] H) ⟶ X` gives the same morphism. -/
@[reassoc]
theorem act_projection :
    Spec.map (CommRingCat.ofHom (coactAlgHom R H A).toRingHom) ≫ projection R H A =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] H)) ≫
        projection R H A := by
  rw [projection_def, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext a
  simpa using mem_coinvariants.1 a.property

variable {R H A}

/-- An invariant morphism to an affine scheme pulls back functions to invariant functions. -/
private theorem preimage_mem_coinvariants {Y : Scheme.{u}} [IsAffine Y]
    (f : Spec (CommRingCat.of A) ⟶ Y)
    (hf : Spec.map (CommRingCat.ofHom (coactAlgHom R H A).toRingHom) ≫ f =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] H)) ≫ f)
    (a : Γ(Y, ⊤)) :
    (Spec.preimage (f ≫ Y.isoSpec.hom)).hom a ∈ coinvariants R H A := by
  have h : Spec.map (Spec.preimage (f ≫ Y.isoSpec.hom) ≫
      CommRingCat.ofHom (coactAlgHom R H A).toRingHom) =
      Spec.map (Spec.preimage (f ≫ Y.isoSpec.hom) ≫
        CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] H)) := by
    rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, ← Category.assoc, hf, Category.assoc]
  have ha := congrArg (fun k ↦ k.hom a) (Spec.map_injective h)
  rw [mem_coinvariants]
  simpa using ha

/-- **Descent of an invariant morphism to an affine target** through the affine quotient. -/
noncomputable def desc {Y : Scheme.{u}} [IsAffine Y] (f : Spec (CommRingCat.of A) ⟶ Y)
    (hf : Spec.map (CommRingCat.ofHom (coactAlgHom R H A).toRingHom) ≫ f =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] H)) ≫ f) :
    quotient R H A ⟶ Y :=
  Spec.map (CommRingCat.ofHom
    ((Spec.preimage (f ≫ Y.isoSpec.hom)).hom.codRestrict
      (coinvariants R H A) (preimage_mem_coinvariants f hf))) ≫ Y.isoSpec.inv

/-- The descended morphism factors the given invariant morphism. -/
@[reassoc (attr := simp)]
theorem projection_desc {Y : Scheme.{u}} [IsAffine Y] (f : Spec (CommRingCat.of A) ⟶ Y)
    (hf : Spec.map (CommRingCat.ofHom (coactAlgHom R H A).toRingHom) ≫ f =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] H)) ≫ f) :
    projection R H A ≫ desc f hf = f := by
  rw [desc, projection_def, ← Category.assoc, ← Spec.map_comp]
  have h : CommRingCat.ofHom
      ((Spec.preimage (f ≫ Y.isoSpec.hom)).hom.codRestrict
        (coinvariants R H A) (preimage_mem_coinvariants f hf)) ≫
      CommRingCat.ofHom (algebraMap (coinvariants R H A) A) =
      Spec.preimage (f ≫ Y.isoSpec.hom) := by
    ext a
    rfl
  rw [h, Spec.map_preimage]
  simp

/-- Morphisms from the affine quotient to an affine scheme are determined by their composition
with the quotient morphism. -/
@[ext]
theorem hom_ext {Y : Scheme.{u}} [IsAffine Y] {f g : quotient R H A ⟶ Y}
    (hfg : projection R H A ≫ f = projection R H A ≫ g) : f = g := by
  apply eq_of_SpecMap_comp_eq_of_isAffineOpen
    (CommRingCat.ofHom (coinvariants R H A).val.toRingHom)
    Subtype.val_injective ⊤ (isAffineOpen_top Y) (by simp) (by simp)
  exact hfg

/-- **The affine quotient is a categorical quotient in affine schemes**: every invariant morphism
to an affine scheme factors uniquely through the quotient morphism. -/
theorem existsUnique_desc {Y : Scheme.{u}} [IsAffine Y] (f : Spec (CommRingCat.of A) ⟶ Y)
    (hf : Spec.map (CommRingCat.ofHom (coactAlgHom R H A).toRingHom) ≫ f =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] H)) ≫ f) :
    ∃! g : quotient R H A ⟶ Y, projection R H A ≫ g = f :=
  ⟨desc f hf, projection_desc f hf, fun _ hg ↦ hom_ext (hg.trans (projection_desc f hf).symm)⟩

/-- Descending the composite of the quotient morphism with a morphism to an affine scheme
recovers that morphism. -/
@[simp]
theorem desc_projection {Y : Scheme.{u}} [IsAffine Y] (f : quotient R H A ⟶ Y) :
    desc (projection R H A ≫ f) (by rw [act_projection_assoc]) = f :=
  hom_ext (projection_desc _ _)

section Map

variable {B C : Type u}
  [CommRing B] [Algebra R B] [ComoduleAlgebra R H B]
  [CommRing C] [Algebra R C] [ComoduleAlgebra R H C]

variable (φ : A →ₐ[R] B)
  (hφ : ∀ a : A, Comodule.coact (R := R) (C := H) (φ a) =
    Algebra.TensorProduct.map φ (AlgHom.id R H) (Comodule.coact (R := R) (C := H) a))

/-- The morphism of affine quotients induced by an equivariant algebra map. -/
noncomputable def map : quotient R H B ⟶ quotient R H A :=
  Spec.map (CommRingCat.ofHom (coinvariantsMap φ hφ).toRingHom)

/-- The map on affine quotients is the spectrum of the restriction to coinvariants. -/
theorem map_def : map φ hφ = Spec.map (CommRingCat.ofHom (coinvariantsMap φ hφ).toRingHom) :=
  (rfl)

/-- The quotient projection is natural for equivariant algebra maps. -/
@[reassoc (attr := simp)]
theorem projection_map :
    projection R H B ≫ map φ hφ =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ projection R H A := by
  rw [map_def, projection_def, projection_def, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext a
  simp

/-- The identity on coordinates gives the identity on the quotient. -/
@[simp]
theorem map_id :
    map (H := H) (AlgHom.id R A) (by intro a; simp) = 𝟙 (quotient R H A) := by
  apply hom_ext
  rw [projection_map, Category.comp_id]
  rw [AlgHom.toRingHom_eq_coe, AlgHom.id_toRingHom, CommRingCat.ofHom_id, Spec.map_id,
    Category.id_comp]

/-- Composition of equivariant maps on coordinates reverses on affine quotients. -/
@[reassoc]
theorem map_comp (ψ : B →ₐ[R] C)
    (hψ : ∀ b : B, Comodule.coact (R := R) (C := H) (ψ b) =
      Algebra.TensorProduct.map ψ (AlgHom.id R H) (Comodule.coact (R := R) (C := H) b))
    : map (H := H) (ψ.comp φ) (coact_comp_apply hψ hφ) =
      map ψ hψ ≫ map φ hφ := by
  apply hom_ext
  rw [projection_map, projection_map_assoc, projection_map, ← Category.assoc, ← Spec.map_comp]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom, CommRingCat.ofHom_comp]

end Map

end TauCeti.ComoduleAlgebra.AffineQuotient

namespace TauCeti.ComoduleAlgebra.AffineQuotient

variable (R : Type*) (H A : Type u) [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]
  [Module.Finite R H] [Module.Projective R H]

/-- The affine quotient projection for a finite locally free group scheme is integral,
without a freeness hypothesis. -/
instance isIntegralHom_projection : IsIntegralHom (projection R H A) := by
  rw [projection_def]
  exact IsIntegralHom.SpecMap_iff.mpr
    (algebraMap_isIntegral_iff.mpr isIntegral_coinvariants)

/-- Every point of the affine quotient by a finite locally free group scheme lifts to the
original scheme. -/
instance surjective_projection : Surjective (projection R H A) := by
  rw [projection_def]
  let := isIntegral_coinvariants (R := R) (H := H) (A := A)
  exact ⟨Algebra.IsIntegral.comap_surjective _ _⟩

/-- For a finite locally free group scheme, the projection to the affine quotient is finite
when `A` is of finite type over the coinvariants. -/
theorem isFinite_projection [Algebra.FiniteType (coinvariants R H A) A] :
    IsFinite (projection R H A) := by
  let := isIntegral_coinvariants (R := R) (H := H) (A := A)
  rw [projection_def]
  exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr Algebra.IsIntegral.finite)

/-- For a finite locally free group scheme acting on a finite-type affine scheme, the
projection to the affine quotient is finite. -/
theorem isFinite_projection_of_finiteType [Algebra.FiniteType R A] :
    IsFinite (projection R H A) :=
  have : Algebra.FiniteType (coinvariants R H A) A := .of_restrictScalars_finiteType R _ _
  isFinite_projection R H A

end TauCeti.ComoduleAlgebra.AffineQuotient

namespace TauCeti.ComoduleAlgebra.AffineQuotient

universe v

variable {k : Type v} [Field k] {H A : Type u} [CommRing H] [Bialgebra k H]
  [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]

/-- **The affine quotient by a geometrically reductive group is surjective**: every point of
`X // G` lifts to `X`, without a freeness or finiteness hypothesis. -/
theorem surjective_projection_of_isGeometricallyReductive
    (hH : Bialgebra.IsGeometricallyReductive k H) : Surjective (projection k H A) := by
  rw [projection_def]
  exact ⟨hH.comap_surjective_coinvariants⟩

/-- **The affine quotient by a geometrically reductive group is universally submersive**: every base
change of the quotient morphism `X ⟶ X // G` is a quotient map of topological spaces. -/
theorem universally_isQuotientMap_projection
    (hH : Bialgebra.IsGeometricallyReductive k H) :
    (topologically @Topology.IsQuotientMap).universally (projection k H A) := by
  rw [projection_def]
  exact universally_isQuotientMap_specAlgebraMap fun B _ _ ↦
    isQuotientMap_comap_algebraMap_baseChange B hH

section OverBase

open Opposite MonoidalCategory

/-- The affine scheme `X = Spec A` over `Spec R`. -/
local notation "𝐗[" R ", " A "]" =>
  Functor.obj (algSpec (CommRingCat.of R)) (op (CommAlgCat.of R A))

section Projection

variable {R H A : Type u} [CommRing R] [CommRing H] [Bialgebra R H]
  [CommRing A] [Algebra R A] [ComoduleAlgebra R H A]

variable (R H A) in
/-- The quotient morphism as a morphism over `Spec R`. -/
noncomputable def overProjection : 𝐗[R, A] ⟶ 𝐗[R, coinvariants R H A] :=
  (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom (coinvariants R H A).val).op

/-- The quotient morphism over `Spec R` is the spectrum of the inclusion of the coinvariants. -/
theorem overProjection_def : overProjection R H A =
    (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom (coinvariants R H A).val).op :=
  (rfl)

/-- The scheme morphism under `overProjection` is the quotient morphism `projection`. -/
@[simp]
theorem overProjection_left : (overProjection R H A).left = projection R H A := by
  rw [overProjection_def, algSpec_map_left_ofAlgHom, projection_def]
  -- `algebraMap` of a subalgebra is by definition its inclusion.
  rfl

end Projection

/-- The image in the affine quotient of the section of `q` is the point of the restriction of
`q` to the coinvariants. -/
-- This is not a `simp` lemma: `simp` first rewrites its left side with `AlgHom.toSection_left`.
theorem _root_.AlgHom.projection_toSection_left_apply
    {R H A : Type u} [CommRing R] [CommRing H] [Bialgebra R H] [CommRing A] [Algebra R A]
    [ComoduleAlgebra R H A] (q : A →ₐ[R] R)
    (a : (𝟙_ (Over (Spec (CommRingCat.of R)))).left) :
    projection R H A (q.toSection.left a) =
      Spec.map (CommRingCat.ofHom (q.comp (coinvariants R H A).val : _ →+* R)) a := by
  rw [AlgHom.comp_toRingHom, CommRingCat.ofHom_comp, Spec.map_comp, Scheme.Hom.comp_apply,
    AlgHom.toSection_left, projection_def]
  -- The algebra map from the coinvariants to `A` is the inclusion by definition.
  rfl

/-- Two rational points have the same image in the affine quotient exactly when they agree on the
coinvariants. -/
theorem _root_.AlgHom.projection_toSection_left_apply_eq_iff
    {k H A : Type u} [Field k] [CommRing H] [Bialgebra k H] [CommRing A] [Algebra k A]
    [ComoduleAlgebra k H A] (q r : A →ₐ[k] k)
    (a : (𝟙_ (Over (Spec (CommRingCat.of k)))).left) :
    projection k H A (q.toSection.left a) =
        projection k H A (r.toSection.left a) ↔
      q.comp (coinvariants k H A).val = r.comp (coinvariants k H A).val := by
  rw [AlgHom.projection_toSection_left_apply,
    AlgHom.projection_toSection_left_apply]
  exact AlgHom.specMap_apply_inj a

section Action

open CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

/-- The affine group scheme `G = Spec H` over `Spec R`. -/
local notation "𝐆[" R ", " H "]" =>
  Grp.X (Functor.obj (hopfSpec (CommRingCat.of R)) (op (CommHopfAlgCat.of R H)))

attribute [local instance] specModObj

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
  simp only [overProjection_def, Category.assoc, ← Functor.map_comp, h₁, lift_fst_assoc] at h₂
  rw [Functor.map_comp, Functor.Monoidal.μ_snd_assoc] at h₂
  rw [Hom.smul_def, Category.assoc, overProjection_def]
  exact (congrArg (lift g x ≫ ·) h₂).trans (lift_snd_assoc g x _)

/-- **The quotient morphism is constant on orbits**: a translate `g • x` of a point `x` of `X` with
values in any scheme `T` has the same image in `X // G` as `x`. -/
@[reassoc (attr := simp)]
theorem smul_left_projection {T : Over (Spec (CommRingCat.of R))} (g : T ⟶ 𝐆[R, H])
    (x : T ⟶ 𝐗[R, A]) : (g • x).left ≫ projection R H A = x.left ≫ projection R H A := by
  rw [← overProjection_left]
  exact congrArg Over.Hom.left (smul_overProjection g x)

/-- A point of `T` has the same image in `X // G` under the translate `g • x` and under `x`. -/
@[simp]
theorem projection_smul_left_apply {T : Over (Spec (CommRingCat.of R))} (g : T ⟶ 𝐆[R, H])
    (x : T ⟶ 𝐗[R, A]) (t : T.left) :
    projection R H A ((g • x).left t) = projection R H A (x.left t) :=
  -- The underlying scheme of `𝐗[R, A]` is by definition `Spec A`, the source of `projection`.
  (Scheme.Hom.comp_apply _ _ t).symm.trans
    ((congrArg (fun f : T.left ⟶ quotient R H A ↦ f t) (smul_left_projection g x)).trans
      (Scheme.Hom.comp_apply _ _ t))

end Action

/-- The image of a rational point in `X // G` is a closed point. -/
theorem isClosed_singleton_projection {k H A : Type u} [Field k] [CommRing H] [Bialgebra k H]
    [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ 𝐗[k, A])
    (a : (𝟙_ (Over (Spec (CommRingCat.of k)))).left) :
    IsClosed {projection k H A (x.left a)} := by
  -- The unit object of `Over (Spec k)` is `Spec k` by definition (`Over.tensorUnit_left`).
  obtain rfl : a = IsLocalRing.closedPoint k := Subsingleton.elim _ _
  have h : (x ≫ overProjection k H A).left (IsLocalRing.closedPoint k) =
      projection k H A (x.left (IsLocalRing.closedPoint k)) :=
    (Over.pointValue_comp x _).trans
      (congrArg (fun f : (𝐗[k, A]).left ⟶ (𝐗[k, coinvariants k H A]).left ↦ f (x.left _))
        overProjection_left)
  rw [← h]
  exact TauCeti.AlgebraicGeometry.isClosed_singleton_of_section
    (Over.w (x ≫ overProjection k H A))

end OverBase

end TauCeti.ComoduleAlgebra.AffineQuotient
