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
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.Topology.KrullDimension.Irreducible
import TauCeti.Topology.NoetherianSpace.ConnectedComponents

/-!
# The identity component of the closure of a subgroup of abelian variety points

For an abelian variety over a perfect field, the reduced Zariski closure of a subgroup of
rational points has finitely many connected components. Its identity component is an abelian
variety, and the inclusion into the original variety is a closed immersion. Applied to the
subgroup of prime-power torsion points, this supplies the abelian subvariety used in the
dimension comparison in Milne, *Abelian Varieties* (2022), §12, in the lemma on torsion density.

If this identity component is a point, the subgroup is finite
(`AbelianVariety.finite_of_dim_pointSubgroupClosureIdentityComponent_eq_zero`):
the connected component of every rational point of the closure is then a point, so distinct
points of the subgroup lie in distinct connected components of the closure.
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
  -- Every point of `H` lifts to a rational point of the closure.
  have hlift : ∀ h : H, ∃ q : 𝟙_ (Over (Spec (.of K))) ⟶ G.X, q ≫ C.val.arrow.hom.hom = h :=
    fun h ↦ (ClosedSubgroupScheme.exists_comp_ofPointSubgroup_arrow_iff (G := Grp.mk A.toOver)
      H).2 (subset_closure ⟨h, h.property, rfl⟩)
  choose q hq using hlift
  refine Finite.of_injective (fun h ↦ (Over.pointValue (q h) : ConnectedComponents G.X.left))
    fun h₁ h₂ h₁₂ ↦ ?_
  have hmem := ConnectedComponents.coe_eq_coe'.mp h₁₂
  have hpt := GroupScheme.subsingleton_connectedComponent_pointValue he (q h₂) hmem
    mem_connectedComponent
  have := congrArg C.val.arrow.hom.hom.left hpt
  rw [← Over.pointValue_comp, ← Over.pointValue_comp, hq, hq] at this
  -- Two sections of `A` over `Spec K` agreeing at the closed point are equal.
  have hw (x : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) : x.left ≫ A.toOver.hom = 𝟙 _ := by
    simp
  refine Subtype.ext (Over.OverMorphism.ext ?_)
  simpa only [Category.id_comp] using
    (TauCeti.AlgebraicGeometry.comp_eq_comp_iff_of_section (hw h₁) (hw h₂) (𝟙 _)
      (IsLocalRing.closedPoint K)).mpr this

end TauCeti.AlgebraicGeometry.AbelianVariety
