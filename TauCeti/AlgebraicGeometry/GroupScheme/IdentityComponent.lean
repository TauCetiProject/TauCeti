/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.AlgebraicGeometry.Geometrically.Connected
public import TauCeti.AlgebraicGeometry.RationalPoint.Dense
public import TauCeti.CategoryTheory.Monoidal.Grp.Subobject
public import Mathlib.GroupTheory.Index
import TauCeti.AlgebraicGeometry.Morphisms.OverTensorUnit
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.Connected.Component
import TauCeti.CategoryTheory.Monoidal.Grp.Translation

/-!
# The identity component of a group scheme

For a group scheme locally of finite type over a field, the connected component containing
the identity is an open and closed subgroup scheme. Its identity gives a rational point, so
the component is geometrically connected. It inherits smoothness and properness from the
ambient group scheme.

When the group scheme has finitely many connected components, the rational points of the
identity component form a subgroup of finite index in the rational points
(`CategoryTheory.Grp.finiteIndex_identityComponentPoints`), since distinct cosets lie in distinct
components. Hence a rational point that is an `n`-th power of a rational point for every `n > 0`
lies in the identity component
(`CategoryTheory.Grp.mem_identityComponentPoints_of_forall_exists_pow_eq`).

## References

* The Stacks Project, Proposition 39.7.11, Tag [0B7R](https://stacks.math.columbia.edu/tag/0B7R).
-/

public section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace CategoryTheory.Grp

universe u

noncomputable section

section LocallyOfFiniteType

variable {k : Type u} [Field k] (G : Grp (Over (Spec (.of k))))
  [LocallyOfFiniteType G.X.hom]

private def identityOpen : G.X.left.Opens :=
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  G.X.left.connectedComponentOpen (Over.pointValue η[G.X])

private theorem coe_identityOpen : (identityOpen G : Set G.X.left) =
    connectedComponent (Over.pointValue η[G.X]) := by
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  unfold identityOpen
  exact Scheme.coe_connectedComponentOpen _ _

private instance : ConnectedSpace (identityOpen G).toScheme := by
  unfold identityOpen
  infer_instance

private abbrev identityOver : Over (Spec (.of k)) :=
  Over.mk ((identityOpen G).ι ≫ G.X.hom)

private abbrev identityOverι : identityOver G ⟶ G.X :=
  Over.homMk (identityOpen G).ι (by rfl)

private instance : Mono (identityOverι G) := Over.mono_of_mono_left _

private def liftIdentityOver {X : Over (Spec (.of k))} (f : X ⟶ G.X)
    (hf : Set.range f.left ⊆ connectedComponent (Over.pointValue η[G.X])) :
    X ⟶ identityOver G :=
  Over.homMk (IsOpenImmersion.lift (identityOpen G).ι f.left (by
    rwa [Scheme.Opens.range_ι, coe_identityOpen])) (by simp [identityOver])

@[simp]
private theorem liftIdentityOver_ι {X : Over (Spec (.of k))} (f : X ⟶ G.X)
    (hf : Set.range f.left ⊆ connectedComponent (Over.pointValue η[G.X])) :
    liftIdentityOver G f hf ≫ identityOverι G = f := by
  ext1
  simp [liftIdentityOver]

private def identityOne : 𝟙_ (Over (Spec (.of k))) ⟶ identityOver G :=
  liftIdentityOver G η[G.X] (by
    rintro _ ⟨s, rfl⟩
    rw [Subsingleton.elim s (IsLocalRing.closedPoint k)]
    exact mem_connectedComponent)

@[simp]
private theorem identityOne_ι : identityOne G ≫ identityOverι G = η[G.X] :=
  liftIdentityOver_ι _ _ _

private instance : GeometricallyConnected (identityOver G).hom := by
  have : ConnectedSpace (identityOver G).left := inferInstanceAs
    (ConnectedSpace (identityOpen G).toScheme)
  exact TauCeti.geometricallyConnected_of_section
    (Over.w (identityOne G) |>.trans Over.tensorUnit_hom)

omit [LocallyOfFiniteType G.X.hom] in
private theorem range_subset_identityComponent_of_comp_eq_one
    {X : Over (Spec (.of k))} [PreconnectedSpace X.left]
    (f : X ⟶ G.X) (a : 𝟙_ (Over (Spec (.of k))) ⟶ X) (h : a ≫ f = η[G.X]) :
    Set.range f.left ⊆ connectedComponent (Over.pointValue η[G.X]) := by
  let p : (𝟙_ (Over (Spec (.of k)))).left := IsLocalRing.closedPoint k
  apply (isPreconnected_range f.left.continuous).subset_connectedComponent
  refine ⟨a.left p, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, h]

private theorem range_identityMul :
    Set.range (((identityOverι G) ⊗ₘ (identityOverι G)) ≫ μ[G.X]).left ⊆
      connectedComponent (Over.pointValue η[G.X]) := by
  have hconnected : ConnectedSpace ((identityOver G) ⊗ (identityOver G)).left := by
    have : ConnectedSpace (identityOver G).left := inferInstanceAs
      (ConnectedSpace (identityOpen G).toScheme)
    have : LocallyOfFiniteType (identityOver G).hom := inferInstanceAs
      (LocallyOfFiniteType ((identityOpen G).ι ≫ G.X.hom))
    rw [Over.tensorObj_left]
    infer_instance
  apply range_subset_identityComponent_of_comp_eq_one G _ (lift (identityOne G) (identityOne G))
  simp [← Hom.mul_def, MonObj.one_eq_one]

private theorem range_identityInv :
    Set.range (identityOverι G ≫ ι[G.X]).left ⊆
      connectedComponent (Over.pointValue η[G.X]) := by
  have : ConnectedSpace (identityOver G).left := inferInstanceAs
    (ConnectedSpace (identityOpen G).toScheme)
  apply range_subset_identityComponent_of_comp_eq_one G _ (identityOne G)
  rw [← Category.assoc, identityOne_ι, GrpObj.one_inv]

private instance identityOverGrpObj : GrpObj (identityOver G) :=
  TauCeti.grpObjOfMono (identityOverι G) (identityOne G)
    (liftIdentityOver G _ (range_identityMul G)) (liftIdentityOver G _ (range_identityInv G))
    (identityOne_ι G) (liftIdentityOver_ι _ _ _) (liftIdentityOver_ι _ _ _)

private instance : IsMonHom (identityOverι G) :=
  TauCeti.isMonHom_grpObjOfMono ..

/-- The identity component of a group scheme locally of finite type over a field, equipped with
its open subscheme structure and the induced group law. -/
def identityComponent : Grp (Over (Spec (.of k))) :=
  Grp.mk (identityOver G)

/-- The inclusion of the identity component into the original group scheme. -/
def identityComponentι : G.identityComponent ⟶ G :=
  Grp.ofHom (identityOverι G)

instance isOpenImmersion_identityComponentι : IsOpenImmersion G.identityComponentι.hom.hom.left :=
  inferInstanceAs (IsOpenImmersion (identityOpen G).ι)

instance isClosedImmersion_identityComponentι :
    IsClosedImmersion G.identityComponentι.hom.hom.left := by
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  exact inferInstanceAs (IsClosedImmersion
    (G.X.left.connectedComponentOpen (Over.pointValue η[G.X])).ι)

instance mono_identityComponentι : Mono G.identityComponentι :=
  (Grp.forget _).mono_of_mono_map (inferInstanceAs (Mono (identityOverι G)))

/-- The image of the inclusion is the connected component of the identity point. -/
@[simp]
theorem range_identityComponentι :
    Set.range G.identityComponentι.hom.hom.left =
      connectedComponent (Over.pointValue η[G.X]) := by
  rw [← coe_identityOpen, ← Scheme.Opens.range_ι]
  rfl

/-- A morphism over the field whose image lies in the connected component of the identity point
factors through the identity component. Uniqueness follows by cancelling the monomorphism
`identityComponentι`. -/
def identityComponentLiftOfRange {X : Over (Spec (.of k))} (f : X ⟶ G.X)
    (hf : Set.range f.left ⊆ connectedComponent (Over.pointValue η[G.X])) :
    X ⟶ G.identityComponent.X :=
  liftIdentityOver G f hf

/-- Composing the lift with the identity-component inclusion recovers the original morphism. -/
@[reassoc (attr := simp)]
theorem identityComponentLiftOfRange_identityComponentι {X : Over (Spec (.of k))} (f : X ⟶ G.X)
    (hf : Set.range f.left ⊆ connectedComponent (Over.pointValue η[G.X])) :
    G.identityComponentLiftOfRange f hf ≫ G.identityComponentι.hom.hom = f :=
  liftIdentityOver_ι G f hf

/-- A rational point factors through the identity component if and only if its underlying point
lies in the connected component of the identity point. -/
theorem exists_comp_identityComponentι_iff {p : 𝟙_ (Over (Spec (.of k))) ⟶ G.X} :
    (∃ q, q ≫ G.identityComponentι.hom.hom = p) ↔
      Over.pointValue p ∈ connectedComponent (Over.pointValue η[G.X]) := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [← range_identityComponentι]
    exact ⟨q.left (IsLocalRing.closedPoint k), rfl⟩
  · intro hp
    have hf : Set.range p.left ⊆ connectedComponent (Over.pointValue η[G.X]) := by
      rintro _ ⟨s, rfl⟩
      rwa [Subsingleton.elim s (IsLocalRing.closedPoint k)]
    exact ⟨G.identityComponentLiftOfRange p hf,
      G.identityComponentLiftOfRange_identityComponentι p hf⟩

/-- A homomorphism from a connected group scheme factors uniquely through the identity component.
Uniqueness follows by cancelling the monomorphism `identityComponentι`. -/
def identityComponentLift {H : Grp (Over (Spec (.of k)))} [PreconnectedSpace H.X.left]
    (f : H ⟶ G) : H ⟶ G.identityComponent := by
  let g := liftIdentityOver G f.hom.hom
    (range_subset_identityComponent_of_comp_eq_one G _ η[H.X] (IsMonHom.one_hom f.hom.hom))
  have hg : g ≫ identityOverι G = f.hom.hom := liftIdentityOver_ι _ _ _
  have : IsMonHom g := by
    constructor <;> rw [← cancel_mono (identityOverι G)] <;>
      simp only [Category.assoc, IsMonHom.one_hom, IsMonHom.mul_hom,
        tensorHom_comp_tensorHom_assoc, hg]
  exact Grp.ofHom g

/-- Composing the lift with the identity-component inclusion recovers the original map. -/
@[reassoc (attr := simp)]
theorem identityComponentLift_identityComponentι {H : Grp (Over (Spec (.of k)))}
    [PreconnectedSpace H.X.left] (f : H ⟶ G) :
    G.identityComponentLift f ≫ G.identityComponentι = f := by
  apply Grp.hom_ext
  exact liftIdentityOver_ι G f.hom.hom
    (range_subset_identityComponent_of_comp_eq_one G _ η[H.X] (IsMonHom.one_hom f.hom.hom))

instance connectedSpace_identityComponent : ConnectedSpace G.identityComponent.X.left :=
  inferInstanceAs (ConnectedSpace (identityOpen G).toScheme)

instance geometricallyConnected_identityComponent :
    GeometricallyConnected G.identityComponent.X.hom :=
  inferInstanceAs (GeometricallyConnected (identityOver G).hom)

instance locallyOfFiniteType_identityComponent : LocallyOfFiniteType G.identityComponent.X.hom :=
  inferInstanceAs (LocallyOfFiniteType (G.identityComponentι.hom.hom.left ≫ G.X.hom))

/-- The rational points of `G` lying in its identity component, as a subgroup of the group of
rational points: the image of the rational points of `G.identityComponent`. -/
def identityComponentPoints : Subgroup (𝟙_ (Over (Spec (.of k))) ⟶ G.X) :=
  (IsMonHom.monoidHom G.identityComponentι.hom.hom (𝟙_ (Over (Spec (.of k))))).range

/-- A rational point lies in `G.identityComponentPoints` if and only if it factors through the
identity component. -/
theorem mem_identityComponentPoints_iff {p : 𝟙_ (Over (Spec (.of k))) ⟶ G.X} :
    p ∈ G.identityComponentPoints ↔ ∃ q, q ≫ G.identityComponentι.hom.hom = p := by
  rw [identityComponentPoints, MonoidHom.mem_range]
  rfl

/-- A rational point lies in `G.identityComponentPoints` if and only if its underlying point lies
in the connected component of the identity point. -/
theorem mem_identityComponentPoints_iff_mem_connectedComponent
    {p : 𝟙_ (Over (Spec (.of k))) ⟶ G.X} :
    p ∈ G.identityComponentPoints ↔
      Over.pointValue p ∈ connectedComponent (Over.pointValue η[G.X]) :=
  G.mem_identityComponentPoints_iff.trans G.exists_comp_identityComponentι_iff

omit [LocallyOfFiniteType G.X.hom] in
/-- The underlying point of a product of rational points is the image of the underlying point of
the second factor under left translation by the first. -/
private theorem pointValue_mul (p q : 𝟙_ (Over (Spec (.of k))) ⟶ G.X) :
    Over.pointValue (p * q) = (TauCeti.MonObj.mulLeft p).left (Over.pointValue q) := by
  rw [← Over.pointValue_comp, TauCeti.MonObj.comp_mulLeft, toUnit_unit, Category.id_comp]

omit [LocallyOfFiniteType G.X.hom] in
private theorem pointValue_one :
    Over.pointValue (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G.X) = Over.pointValue η[G.X] := by
  rw [Hom.one_def, toUnit_unit, Category.id_comp]

/-- Two rational points lie in the same connected component exactly when they lie in the same
coset of the rational points of the identity component: left translation by a rational point is a
homeomorphism of the underlying space. -/
private theorem connectedComponent_pointValue_eq_iff (p q : 𝟙_ (Over (Spec (.of k))) ⟶ G.X) :
    connectedComponent (Over.pointValue p) = connectedComponent (Over.pointValue q) ↔
      p⁻¹ * q ∈ G.identityComponentPoints := by
  rw [mem_identityComponentPoints_iff_mem_connectedComponent, ← pointValue_one]
  have hp : Over.pointValue (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G.X) =
      (TauCeti.MonObj.mulLeft p⁻¹).left (Over.pointValue p) := by
    rw [← pointValue_mul, inv_mul_cancel]
  constructor
  · intro h
    rw [hp, pointValue_mul]
    exact (TauCeti.MonObj.mulLeft p⁻¹).left.continuous.image_connectedComponent_subset _
      ⟨_, h ▸ mem_connectedComponent, rfl⟩
  · intro h
    have hq : Over.pointValue q = (TauCeti.MonObj.mulLeft p).left (Over.pointValue (p⁻¹ * q)) := by
      rw [← pointValue_mul, mul_inv_cancel_left]
    have hp' : Over.pointValue p = (TauCeti.MonObj.mulLeft p).left
        (Over.pointValue (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G.X)) := by
      rw [← pointValue_mul, mul_one]
    refine connectedComponent_eq (hp' ▸ ?_)
    exact hq ▸ (TauCeti.MonObj.mulLeft p).left.continuous.image_connectedComponent_subset _
      ⟨_, h, rfl⟩

/-- If `G` has finitely many connected components, the rational points of its identity component
form a subgroup of finite index in the rational points of `G`: distinct cosets lie in distinct
connected components. -/
theorem finiteIndex_identityComponentPoints [Finite (ConnectedComponents G.X.left)] :
    G.identityComponentPoints.FiniteIndex := by
  let f : (𝟙_ (Over (Spec (.of k))) ⟶ G.X) ⧸ G.identityComponentPoints →
      ConnectedComponents G.X.left :=
    _root_.Quotient.lift (fun p ↦ ConnectedComponents.mk (Over.pointValue p)) fun p q hpq ↦
      ConnectedComponents.coe_eq_coe.2
        ((connectedComponent_pointValue_eq_iff G p q).2 (QuotientGroup.leftRel_apply.1 hpq))
  have hf : Function.Injective f := by
    rintro ⟨p⟩ ⟨q⟩ h
    exact _root_.Quotient.sound (QuotientGroup.leftRel_apply.2
      ((connectedComponent_pointValue_eq_iff G p q).1 (ConnectedComponents.coe_eq_coe.1 h)))
  have := Finite.of_injective f hf
  exact Subgroup.finiteIndex_of_finite_quotient

/-- If `G` has finitely many connected components, a rational point that is an `n`-th power of a
rational point for every `n > 0` lies in the identity component. -/
theorem mem_identityComponentPoints_of_forall_exists_pow_eq
    [Finite (ConnectedComponents G.X.left)] {p : 𝟙_ (Over (Spec (.of k))) ⟶ G.X}
    (hp : ∀ n : ℕ, 0 < n → ∃ q, q ^ n = p) : p ∈ G.identityComponentPoints := by
  have h := (G.finiteIndex_identityComponentPoints).index_ne_zero
  obtain ⟨q, rfl⟩ := hp _ (Nat.factorial_pos G.identityComponentPoints.index)
  exact Subgroup.pow_mem_of_index_ne_zero_of_dvd h q fun _ hm hle ↦ Nat.dvd_factorial hm hle

end LocallyOfFiniteType

variable {k : Type u} [Field k] (G : Grp (Over (Spec (.of k))))

instance smooth_identityComponent [Smooth G.X.hom] : Smooth G.identityComponent.X.hom :=
  inferInstanceAs (Smooth (G.identityComponentι.hom.hom.left ≫ G.X.hom))

instance isProper_identityComponent [IsProper G.X.hom] : IsProper G.identityComponent.X.hom :=
  inferInstanceAs (IsProper (G.identityComponentι.hom.hom.left ≫ G.X.hom))

end

end CategoryTheory.Grp
