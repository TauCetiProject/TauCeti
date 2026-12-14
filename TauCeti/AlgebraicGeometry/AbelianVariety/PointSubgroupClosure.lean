/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Closure
public import TauCeti.AlgebraicGeometry.GroupScheme.IdentityComponent
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyIntegral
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

If moreover every point of the subgroup `H` is an `n`-th power of a point of `H` for every
`n > 0`, then every point of `H` factors through the identity component, since a divisible group
has no proper subgroup of finite index. Hence the Zariski closure of `H` is connected: it is the
image of the identity component, and `H` is dense exactly when the identity component has the
dimension of the original variety.

## Main results

* `AbelianVariety.exists_comp_toOverHom_pointSubgroupClosureIdentityComponentι`: for such `H`,
  every point of `H` factors through the identity component of its closure.
* `AbelianVariety.range_pointSubgroupClosureIdentityComponentι_of_forall_exists_pow_eq`: for
  such `H`, the closure of `H` is the image of the identity component.
* `AbelianVariety.dense_iff_dim_pointSubgroupClosureIdentityComponent_eq`: for such `H`, `H` is
  dense exactly when the identity component has the dimension of the original variety.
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

variable {A H}

/-- Let `H` be a subgroup of rational points of `A` in which every point is an `n`-th power of a
point of `H` for every `n > 0`. Then every point of `H` factors through the identity component of
the closure of `H`. -/
theorem exists_comp_toOverHom_pointSubgroupClosureIdentityComponentι
    (hH : ∀ x ∈ H, ∀ n : ℕ, 0 < n → ∃ y ∈ H, y ^ n = x)
    {x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver} (hx : x ∈ H) :
    ∃ q : 𝟙_ (Over (Spec (.of K))) ⟶ (A.pointSubgroupClosureIdentityComponent H).toOver,
      q ≫ Hom.toOverHom (A.pointSubgroupClosureIdentityComponentι H) = x := by
  let i := (ClosedSubgroupScheme.ofPointSubgroup (G := Grp.mk A.toOver) H).val.arrow.hom.hom
  have : Mono i := Over.mono_of_mono_left i
  -- Every point of `H` lifts to a rational point of the closure.
  have hlift (y) (hy : y ∈ H) : ∃ q, q ≫ i = y :=
    (ClosedSubgroupScheme.exists_comp_ofPointSubgroup_arrow_iff (G := Grp.mk A.toOver) H).2
      (subset_closure ⟨y, hy, rfl⟩)
  obtain ⟨q, rfl⟩ := hlift x hx
  -- The lift of `x` is divisible among the rational points of the closure.
  have hq : q ∈ (closureGroup A H).identityComponentPoints := by
    refine (closureGroup A H).mem_identityComponentPoints_of_forall_exists_pow_eq fun n hn ↦ ?_
    obtain ⟨y, hy, hyx⟩ := hH _ hx n hn
    obtain ⟨r, rfl⟩ := hlift y hy
    refine ⟨r, (cancel_mono i).1 ?_⟩
    simpa only [IsMonHom.monoidHom_apply] using (map_pow (IsMonHom.monoidHom i _) r n).trans hyx
  obtain ⟨r, rfl⟩ := (closureGroup A H).mem_identityComponentPoints_iff.1 hq
  -- The comparison isomorphism is an isomorphism in `Over (Spec K)`, through `Grp.forget`.
  have : IsIso (A.pointSubgroupClosureIdentityComponentIso H).hom.hom.hom :=
    inferInstanceAs (IsIso ((Grp.forget _).map (A.pointSubgroupClosureIdentityComponentIso H).hom))
  refine ⟨r ≫ inv (A.pointSubgroupClosureIdentityComponentIso H).hom.hom.hom, ?_⟩
  rw [toOverHom_pointSubgroupClosureIdentityComponentι, Category.assoc, IsIso.inv_hom_id_assoc,
    Category.assoc]

/-- Let `H` be a subgroup of rational points of `A` in which every point is an `n`-th power of a
point of `H` for every `n > 0`. Then the Zariski closure of `H` is connected: it is the image of
the abelian subvariety `A.pointSubgroupClosureIdentityComponent H`. -/
theorem range_pointSubgroupClosureIdentityComponentι_of_forall_exists_pow_eq
    (hH : ∀ x ∈ H, ∀ n : ℕ, 0 < n → ∃ y ∈ H, y ^ n = x) :
    Set.range (Hom.toSchemeHom (A.pointSubgroupClosureIdentityComponentι H)) =
      closure (Over.pointValue '' (H : Set (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver))) := by
  refine subset_antisymm ?_ (closure_minimal ?_
    (IsClosedImmersion.isClosedEmbedding _).isClosed_range)
  · rw [range_pointSubgroupClosureIdentityComponentι]
    exact (Set.image_subset_range _ _).trans
      (ClosedSubgroupScheme.range_ofPointSubgroup_arrow (G := Grp.mk A.toOver) H).subset
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨q, rfl⟩ := exists_comp_toOverHom_pointSubgroupClosureIdentityComponentι hH hx
    exact ⟨Over.pointValue q, (Over.pointValue_comp _ _).symm⟩

/-- Let `H` be a subgroup of rational points of `A` in which every point is an `n`-th power of a
point of `H` for every `n > 0`. Then `H` is Zariski dense in `A` exactly when the identity
component of its closure has the dimension of `A`. -/
theorem dense_iff_dim_pointSubgroupClosureIdentityComponent_eq
    (hH : ∀ x ∈ H, ∀ n : ℕ, 0 < n → ∃ y ∈ H, y ^ n = x) :
    Dense (Over.pointValue '' (H : Set (𝟙_ (Over (Spec (.of K))) ⟶ A.toOver))) ↔
      (A.pointSubgroupClosureIdentityComponent H).dim = A.dim := by
  rw [← surjective_iff_dim_eq_of_isFinite (A.pointSubgroupClosureIdentityComponentι H),
    surjective_iff, ← Set.range_eq_univ (f := ⇑(Hom.toSchemeHom _)),
    range_pointSubgroupClosureIdentityComponentι_of_forall_exists_pow_eq hH, dense_iff_closure_eq]

end TauCeti.AlgebraicGeometry.AbelianVariety
