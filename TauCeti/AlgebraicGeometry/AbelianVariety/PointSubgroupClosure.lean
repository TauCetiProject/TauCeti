/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup
public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Closure
public import TauCeti.AlgebraicGeometry.GroupScheme.IdentityComponent
import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.IdentityComponent
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
public import TauCeti.GroupTheory.Divisible.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.Topology.NoetherianSpace.ConnectedComponents

/-!
# The identity component of the closure of a subgroup of abelian variety points

For an abelian variety over a perfect field, the reduced Zariski closure of a subgroup of
rational points has finitely many connected components. Its identity component is an abelian
variety, and the inclusion into the original variety is a closed immersion. Applied to the
subgroup of prime-power torsion points, this supplies the abelian subvariety used in the
dimension comparison in Milne, *Abelian Varieties* (2022), §12, in the lemma on torsion density.
Applied to the points orthogonal to an abelian subvariety, it supplies the complement in Poincaré's
reducibility theorem.

If moreover every point of the subgroup `H` is an `n`-th power of a point of `H` for every
`n > 0` (`H.IsRootable`), then every point of `H` factors through the identity component, since a
divisible group has no proper subgroup of finite index. Hence the Zariski closure of `H` is
connected: it is the image of the identity component, and `H` is dense exactly when the identity
component has the dimension of the original variety. The first two facts specialise the
corresponding results for group schemes locally of finite type in
`TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.IdentityComponent`.

For an arbitrary subgroup, if the identity component is a point, the subgroup is finite
(`AbelianVariety.finite_of_dim_pointSubgroupClosureIdentityComponent_eq_zero`):
the closure then has finitely many rational points
(`TauCeti.GroupScheme.finite_points_of_subsingleton_connectedComponent`).

## Main results

* `exists_pos_forall_exists_comp_toOverHom_pointSubgroupClosureIdentityComponentι_eq_pow`:
  for an arbitrary subgroup `H`, the `n`-th powers of the points of `H` factor through the
  identity component of its closure, for some `n > 0`.
* `AbelianVariety.exists_comp_toOverHom_pointSubgroupClosureIdentityComponentι`: for rootable `H`,
  every point of `H` factors through the identity component of its closure.
* `AbelianVariety.range_pointSubgroupClosureIdentityComponentι_of_isRootable`: for
  rootable `H`, the closure of `H` is the image of the identity component.
* `AbelianVariety.dense_iff_dim_pointSubgroupClosureIdentityComponent_eq`: for rootable `H`, `H`
  is dense exactly when the identity component has the dimension of the original variety.
* `AbelianVariety.finite_of_dim_pointSubgroupClosureIdentityComponent_eq_zero`: any subgroup whose
  closure has zero-dimensional identity component is finite.
* `AbelianVariety.pointSubgroupClosureIdentityComponentι_comp_eq_one`: a homomorphism that is
  trivial on `H` is trivial on the identity component of the closure of `H`.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] [PerfectField K] (A : AbelianVariety K)
  (H : Subgroup (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver))

private abbrev closureGroup : Grp (Over (Spec (.of K))) :=
  (ClosedSubgroupScheme.ofPointSubgroup (G := Grp.mk A.toOver) H).val

/-- The identity component of the reduced closure of a subgroup of rational points of an abelian
variety is itself an abelian variety. -/
def pointSubgroupClosureIdentityComponent : AbelianVariety K where
  toOver := (((ClosedSubgroupScheme.ofPointSubgroup (G := Grp.mk A.toOver) H).val :
    Grp (Over (Spec (.of K)))).identityComponent).X
  grpObj := inferInstance
  isProper := inferInstance
  geometricallyIntegral := inferInstance

@[simp]
theorem pointSubgroupClosureIdentityComponent_toOver :
    (A.pointSubgroupClosureIdentityComponent H).toOver =
      (((ClosedSubgroupScheme.ofPointSubgroup (G := Grp.mk A.toOver) H).val :
        Grp (Over (Spec (.of K)))).identityComponent).X :=
  (rfl)

/-- The group-scheme isomorphism from the bundled abelian variety
`A.pointSubgroupClosureIdentityComponent H` to the identity component of the reduced closure. -/
def pointSubgroupClosureIdentityComponentIso :
    Grp.mk (A.pointSubgroupClosureIdentityComponent H).toOver ≅
      ((ClosedSubgroupScheme.ofPointSubgroup (G := Grp.mk A.toOver) H).val :
        Grp (Over (Spec (.of K)))).identityComponent :=
  Iso.refl _

/-- The inclusion from the identity component of the reduced closure into the original abelian
variety. -/
def pointSubgroupClosureIdentityComponentι : A.pointSubgroupClosureIdentityComponent H ⟶ A :=
  let f := (A.pointSubgroupClosureIdentityComponentIso H).hom ≫
    (closureGroup A H).identityComponentι ≫
      (ClosedSubgroupScheme.ofPointSubgroup (G := Grp.mk A.toOver) H).val.arrow
  Hom.mk' f.hom.hom f.hom.isMonHom_hom.one_hom f.hom.isMonHom_hom.mul_hom

/-- The inclusion over `Spec K` is the composite of the comparison isomorphism with the
identity-component inclusion of the reduced closure. -/
@[simp]
theorem toOverHom_pointSubgroupClosureIdentityComponentι :
    Hom.toOverHom (A.pointSubgroupClosureIdentityComponentι H) =
      (A.pointSubgroupClosureIdentityComponentIso H).hom.hom.hom ≫
        (((ClosedSubgroupScheme.ofPointSubgroup (G := Grp.mk A.toOver) H).val :
          Grp (Over (Spec (.of K)))).identityComponentι).hom.hom ≫
        (ClosedSubgroupScheme.ofPointSubgroup (G := Grp.mk A.toOver) H).val.arrow.hom.hom :=
  Hom.toOverHom_mk' _ _ _

/-- The underlying scheme morphism of the inclusion is the composite of the comparison
isomorphism with the identity-component inclusion of the reduced closure. -/
@[simp]
theorem toSchemeHom_pointSubgroupClosureIdentityComponentι :
    Hom.toSchemeHom (A.pointSubgroupClosureIdentityComponentι H) =
      (A.pointSubgroupClosureIdentityComponentIso H).hom.hom.hom.left ≫
        (((ClosedSubgroupScheme.ofPointSubgroup (G := Grp.mk A.toOver) H).val :
          Grp (Over (Spec (.of K)))).identityComponentι).hom.hom.left ≫
        (ClosedSubgroupScheme.ofPointSubgroup (G := Grp.mk A.toOver) H).val.arrow.hom.hom.left :=
  (congrArg Over.Hom.left (toOverHom_pointSubgroupClosureIdentityComponentι A H)).trans
    (by simp only [Over.comp_left])

/-- The underlying morphism over `Spec K` of the comparison isomorphism is an isomorphism. -/
private instance isIso_pointSubgroupClosureIdentityComponentIso_hom :
    IsIso (A.pointSubgroupClosureIdentityComponentIso H).hom.hom.hom :=
  inferInstanceAs (IsIso ((Grp.forget _).map (A.pointSubgroupClosureIdentityComponentIso H).hom))

/-- The underlying scheme morphism of the comparison isomorphism is an isomorphism. -/
private instance isIso_pointSubgroupClosureIdentityComponentIso_hom_left :
    IsIso (A.pointSubgroupClosureIdentityComponentIso H).hom.hom.hom.left :=
  inferInstanceAs (IsIso ((Grp.forget _ ⋙ Over.forget _).map
    (A.pointSubgroupClosureIdentityComponentIso H).hom))

/-- The image of the inclusion is the image of the connected component of the identity in the
closure group. -/
theorem range_pointSubgroupClosureIdentityComponentι :
    Set.range (Hom.toSchemeHom (A.pointSubgroupClosureIdentityComponentι H)) =
      (ClosedSubgroupScheme.ofPointSubgroup (G := Grp.mk A.toOver) H).val.arrow.hom.hom.left ''
        Set.range (((ClosedSubgroupScheme.ofPointSubgroup (G := Grp.mk A.toOver) H).val :
          Grp (Over (Spec (.of K)))).identityComponentι).hom.hom.left := by
  let i := (closureGroup A H).identityComponentι.hom.hom.left
  let j := (ClosedSubgroupScheme.ofPointSubgroup (G := Grp.mk A.toOver) H).val.arrow.hom.hom.left
  rw [← Set.range_comp j i]
  exact range_eq_range_of_surjective _ (i ≫ j)
    (A.pointSubgroupClosureIdentityComponentIso H).hom.hom.hom.left
    (toSchemeHom_pointSubgroupClosureIdentityComponentι A H).symm

/-- The identity component of the closure is a closed abelian subvariety of the original
variety. -/
instance isClosedImmersion_pointSubgroupClosureIdentityComponentι :
    IsClosedImmersion (Hom.toSchemeHom (A.pointSubgroupClosureIdentityComponentι H)) := by
  rw [toSchemeHom_pointSubgroupClosureIdentityComponentι]
  exact inferInstanceAs (IsClosedImmersion
    ((A.pointSubgroupClosureIdentityComponentIso H).hom.hom.hom.left ≫
      (closureGroup A H).identityComponentι.hom.hom.left ≫
        (ClosedSubgroupScheme.ofPointSubgroup (G := Grp.mk A.toOver) H).val.arrow.hom.hom.left))

/-- The reduced closure of a subgroup of points of an abelian variety has finitely many
connected components. -/
instance finite_connectedComponents_pointSubgroupClosure :
    Finite (ConnectedComponents ((ClosedSubgroupScheme.ofPointSubgroup
      (G := Grp.mk A.toOver) H).val : Grp (Over (Spec (.of K)))).X.left) := by
  have := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType (closureGroup A H).X.hom
  infer_instance

/-- There is `n > 0` such that the `n`-th power of every point of `H` factors through the identity
component of the closure of `H`. -/
theorem exists_pos_forall_exists_comp_toOverHom_pointSubgroupClosureIdentityComponentι_eq_pow :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ H,
      ∃ q : 𝟙_ (Over (Spec (.of K))) ⟶ (A.pointSubgroupClosureIdentityComponent H).toOver,
        q ≫ Hom.toOverHom (A.pointSubgroupClosureIdentityComponentι H) = x ^ n := by
  obtain ⟨n, hn, h⟩ :=
    ClosedSubgroupScheme.exists_pos_forall_exists_comp_identityComponentι_ofPointSubgroup_eq_pow
      (G := Grp.mk A.toOver) H
  refine ⟨n, hn, fun x hx ↦ ?_⟩
  obtain ⟨q, hq⟩ := h x hx
  refine ⟨q ≫ inv (A.pointSubgroupClosureIdentityComponentIso H).hom.hom.hom, ?_⟩
  rw [toOverHom_pointSubgroupClosureIdentityComponentι, Category.assoc, IsIso.inv_hom_id_assoc]
  exact hq

/-- **Groups with zero-dimensional closure are finite.** A subgroup of rational points of an
abelian variety over a perfect field is finite when the identity component of its reduced Zariski
closure has dimension zero. -/
theorem finite_of_dim_pointSubgroupClosureIdentityComponent_eq_zero
    (h : (A.pointSubgroupClosureIdentityComponent H).dim = 0) : Finite H := by
  let C := ClosedSubgroupScheme.ofPointSubgroup (G := Grp.mk A.toOver) H
  let G : Grp (Over (Spec (.of K))) := C.val
  -- The identity component of the closure is a point.
  have hB : Subsingleton (A.pointSubgroupClosureIdentityComponent H).toOver.left :=
    (topologicalKrullDim_eq_zero_iff_subsingleton).mp h
  rw [pointSubgroupClosureIdentityComponent_toOver] at hB
  have he : (connectedComponent (Over.pointValue η[G.X])).Subsingleton := by
    rw [← G.range_identityComponentι]
    exact Set.subsingleton_range _
  have := GroupScheme.finite_points_of_subsingleton_connectedComponent he
  -- Every point of `H` lifts to a rational point of the closure.
  exact Set.finite_coe_iff.mpr <|
    (Set.finite_range fun q : 𝟙_ (Over (Spec (.of K))) ⟶ G.X ↦ q ≫ C.val.arrow.hom.hom).subset
      fun p hp ↦ (ClosedSubgroupScheme.exists_comp_ofPointSubgroup_arrow_iff
        (G := Grp.mk A.toOver) H).2 (subset_closure ⟨p, hp, rfl⟩)

variable {A H}

/-- If `H` contains every rational point of its closure, then every rational point of the identity
component of the closure lies in `H`. -/
theorem comp_toOverHom_pointSubgroupClosureIdentityComponentι_mem
    (hH : ∀ x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver,
      Over.pointValue x ∈ closure (Over.pointValue '' (H : Set (𝟙_ _ ⟶ A.toOver))) → x ∈ H)
    (q : 𝟙_ (Over (Spec (.of K))) ⟶ (A.pointSubgroupClosureIdentityComponent H).toOver) :
    q ≫ Hom.toOverHom (A.pointSubgroupClosureIdentityComponentι H) ∈ H := by
  rw [toOverHom_pointSubgroupClosureIdentityComponentι, ← Category.assoc]
  exact ClosedSubgroupScheme.comp_identityComponentι_ofPointSubgroup_mem (G := Grp.mk A.toOver) hH _

open scoped Hom in
/-- A homomorphism of abelian varieties that is trivial on the points of `H` is trivial on the
identity component of the closure of `H`. -/
theorem pointSubgroupClosureIdentityComponentι_comp_eq_one {B : AbelianVariety K} {f : A ⟶ B}
    (hf : ∀ x ∈ H, x ≫ Hom.toOverHom f = 1) :
    A.pointSubgroupClosureIdentityComponentι H ≫ f = 1 := by
  have h := ClosedSubgroupScheme.ofPointSubgroup_arrow_comp_eq (G := Grp.mk A.toOver)
    (f := Hom.toOverHom f) (g := 1) fun x hx ↦ (hf x hx).trans (MonObj.comp_one x).symm
  refine Hom.toOverHom_injective ?_
  rw [Hom.toOverHom_comp, toOverHom_pointSubgroupClosureIdentityComponentι, Category.assoc,
    Category.assoc, h, MonObj.comp_one, MonObj.comp_one, MonObj.comp_one, Hom.toOverHom_one]

/-- Let `H` be a rootable subgroup of rational points of `A`. Then every point of `H` factors
through the identity component of the closure of `H`. -/
theorem exists_comp_toOverHom_pointSubgroupClosureIdentityComponentι
    (hH : H.IsRootable)
    {x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver} (hx : x ∈ H) :
    ∃ q : 𝟙_ (Over (Spec (.of K))) ⟶ (A.pointSubgroupClosureIdentityComponent H).toOver,
      q ≫ Hom.toOverHom (A.pointSubgroupClosureIdentityComponentι H) = x := by
  obtain ⟨q, rfl⟩ :=
    ClosedSubgroupScheme.exists_comp_identityComponentι_ofPointSubgroup_of_isRootable
      (G := Grp.mk A.toOver) hH hx
  refine ⟨q ≫ inv (A.pointSubgroupClosureIdentityComponentIso H).hom.hom.hom, ?_⟩
  rw [toOverHom_pointSubgroupClosureIdentityComponentι, Category.assoc, IsIso.inv_hom_id_assoc]

/-- Let `H` be a rootable subgroup of rational points of `A`. Then the Zariski closure of `H` is
connected: it is the image of the abelian subvariety `A.pointSubgroupClosureIdentityComponent H`. -/
theorem range_pointSubgroupClosureIdentityComponentι_of_isRootable
    (hH : H.IsRootable) :
    Set.range (Hom.toSchemeHom (A.pointSubgroupClosureIdentityComponentι H)) =
      closure (Over.pointValue '' (H : Set (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver))) := by
  rw [range_pointSubgroupClosureIdentityComponentι]
  exact ClosedSubgroupScheme.image_range_identityComponentι_ofPointSubgroup_of_isRootable
    (G := Grp.mk A.toOver) hH

/-- Let `H` be a rootable subgroup of rational points of `A`. Then `H` is Zariski dense in `A`
exactly when the identity component of its closure has the dimension of `A`. -/
theorem dense_iff_dim_pointSubgroupClosureIdentityComponent_eq
    (hH : H.IsRootable) :
    Dense (Over.pointValue '' (H : Set (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver))) ↔
      (A.pointSubgroupClosureIdentityComponent H).dim = A.dim := by
  rw [← surjective_iff_dim_eq_of_isFinite (A.pointSubgroupClosureIdentityComponentι H),
    surjective_iff, ← Set.range_eq_univ (f := ⇑(Hom.toSchemeHom _)),
    range_pointSubgroupClosureIdentityComponentι_of_isRootable hH, dense_iff_closure_eq]

end TauCeti.AlgebraicGeometry.AbelianVariety
