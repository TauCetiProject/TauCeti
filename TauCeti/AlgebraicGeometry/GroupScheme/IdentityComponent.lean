/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.AlgebraicGeometry.Geometrically.Connected
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
public import TauCeti.AlgebraicGeometry.GroupScheme.OpenSubgroup
public import TauCeti.AlgebraicGeometry.RationalPoint.Dense
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.GroupScheme.Translation
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.AlgebraicGeometry.Morphisms.OverTensorUnit
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.Scheme.Connected.Component
import TauCeti.GroupTheory.Divisible.Basic

/-!
# The identity component of a group scheme

For a group scheme locally of finite type over a field, the connected component containing
the identity is an open and closed subgroup scheme. Its identity gives a rational point, so
the component is geometrically connected. It inherits smoothness and properness from the
ambient group scheme.

Over a field, the image of a homomorphism that is an open immersion is also closed. Hence an
open subgroup scheme with connected underlying space is the identity component, and the
identity component is characterised among open subgroup schemes. Two consequences follow: the
identity component is a normal subgroup scheme, and its formation commutes with extension of
the base field.

Two rational points lie in the same connected component exactly when they lie in the same coset
of the rational points of the identity component
(`CategoryTheory.Grp.connectedComponent_pointValue_eq_iff`), and these rational points form a
normal subgroup (`CategoryTheory.Grp.normal_identityComponentPoints`). Hence, when the group
scheme has finitely many connected components, the rational points of the identity component
form a subgroup of finite index in the rational points
(`CategoryTheory.Grp.finiteIndex_identityComponentPoints`), and a rational point that is an
`n`-th power of a rational point for every `n > 0` lies in the identity component
(`CategoryTheory.Grp.mem_identityComponentPoints_of_forall_exists_pow_eq`).

More generally, an open subscheme whose underlying set is the connected component of the identity
is an open subgroup scheme (`CategoryTheory.Grp.isOpenSubgroup_of_coe_eq_connectedComponent`), and a
homomorphism maps the connected component of the identity into that of its target
(`CategoryTheory.Grp.apply_mem_connectedComponent`).

## Main declarations

* `CategoryTheory.Grp.identityComponent`: the identity component, with its inclusion
  `CategoryTheory.Grp.identityComponentι`.
* `CategoryTheory.Grp.isClosed_range_of_isOpenImmersion`: an open subgroup scheme of a group
  scheme over a field is closed.
* `CategoryTheory.Grp.range_eq_connectedComponent_of_isOpenImmersion`: an open subgroup scheme
  with connected underlying space has image the connected component of the identity.
* `CategoryTheory.Grp.isIso_identityComponentLift`: such a subgroup scheme is isomorphic to the
  identity component.
* `CategoryTheory.Grp.normal_identityComponentι`: the identity component is normal.
* `CategoryTheory.Grp.identityComponentBaseChangeIso`: the base change of the identity component
  to an extension field is the identity component of the base change.
* `TauCeti.GroupScheme.subsingleton_connectedComponent_pointValue`: if the connected component of
  the identity is a point, so is the connected component of every rational point.
* `TauCeti.GroupScheme.finite_points_of_subsingleton_connectedComponent`: if moreover there are
  finitely many connected components, there are finitely many rational points.

## References

* The Stacks Project, Proposition 39.7.11, Tag [0B7R](https://stacks.math.columbia.edu/tag/0B7R).
* M. Demazure and A. Grothendieck, *Schémas en groupes I* (SGA 3), Exposé VI_A, 2.1.1 and 2.3.1.
-/

public section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace CategoryTheory.Grp

universe u

noncomputable section

section OpenSubgroup

variable {k : Type u} [Field k] {G H : Grp (Over (Spec (.of k)))}

/-- If two morphisms into `G` land in the image of an open subgroup scheme `f : H ⟶ G`, so does
their quotient. -/
private theorem range_mul_inv_subset (f : H ⟶ G) [IsOpenImmersion f.hom.hom.left]
    {X : Over (Spec (.of k))} {u v : X ⟶ G.X} (hu : Set.range u.left ⊆ Set.range f.hom.hom.left)
    (hv : Set.range v.left ⊆ Set.range f.hom.hom.left) :
    Set.range (u * v⁻¹).left ⊆ Set.range f.hom.hom.left := by
  let e := TauCeti.AlgebraicGeometry.overHomEquivOfIsOpenImmersion (T := X) f.hom.hom
  have : u * v⁻¹ = (e.symm ⟨u, hu⟩ * (e.symm ⟨v, hv⟩)⁻¹) ≫ f.hom.hom := by
    rw [MonObj.mul_comp, GrpObj.inv_comp]
    simp [e]
  rw [this, Over.comp_left]
  exact Scheme.Hom.range_comp_subset_range _ _

/-- Over a field, the image of a homomorphism of group schemes that is an open immersion is
closed: an open subgroup scheme is also closed. -/
theorem isClosed_range_of_isOpenImmersion (f : H ⟶ G) [IsOpenImmersion f.hom.hom.left] :
    IsClosed (Set.range f.hom.hom.left) := by
  refine closure_subset_iff_isClosed.mp fun x hx ↦ ?_
  -- Translate by the point `σ` of `G` with values in the residue field of `x`.
  let T : Over (Spec (.of k)) := Over.mk (G.X.left.fromSpecResidueField x ≫ G.X.hom)
  let σ : T ⟶ G.X := Over.homMk (G.X.left.fromSpecResidueField x)
  have hσ (y : T.left) : σ.left y = x := Scheme.fromSpecResidueField_apply x y
  let l : G.X ⊗ T ⟶ G.X := (snd G.X T ≫ σ) * fst G.X T
  -- The point `(1, t)` of `G ⊗ T` is sent to `x` by `l` and to the identity by `fst`.
  let t : T.left := IsLocalRing.closedPoint (G.X.left.residueField x)
  let p : (G.X ⊗ T).left := (lift (toUnit T ≫ η[H.X] ≫ f.hom.hom) (𝟙 T)).left t
  have hlift : lift (toUnit T ≫ η[H.X] ≫ f.hom.hom) (𝟙 T) ≫ l = σ := by
    simp [l, MonObj.comp_mul, ← Hom.one_def]
  have hlp : l.left p = x := by
    rw [← hσ t, ← hlift, Over.comp_left, Scheme.Hom.comp_apply]
  have hsp : (fst G.X T).left p ∈ Set.range f.hom.hom.left := by
    refine ⟨(toUnit T ≫ η[H.X]).left t, ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, Category.assoc, ← Scheme.Hom.comp_apply,
      ← Over.comp_left, lift_fst]
  have hopen := f.hom.hom.left.isOpenEmbedding.isOpen_range
  have hp : p ∈ closure (l.left ⁻¹' Set.range f.hom.hom.left) :=
    (TauCeti.AlgebraicGeometry.isOpenMap_mul_fst σ).preimage_closure_subset_closure_preimage
      (by rwa [Set.mem_preimage, hlp])
  obtain ⟨w, hw⟩ := mem_closure_iff.mp hp _
    ((fst G.X T).left.continuous.isOpen_preimage _ hopen) hsp
  -- On the open set `W` where both `l` and `fst` land in the image of `f`, so does the quotient
  -- `snd ≫ σ = l * fst⁻¹`, and `W` is nonempty.
  let W : (G.X ⊗ T).left.Opens := ⟨l.left ⁻¹' Set.range f.hom.hom.left ∩
      (fst G.X T).left ⁻¹' Set.range f.hom.hom.left,
    (l.left.continuous.isOpen_preimage _ hopen).inter
      ((fst G.X T).left.continuous.isOpen_preimage _ hopen)⟩
  let j : Over.mk (W.ι ≫ (G.X ⊗ T).hom) ⟶ G.X ⊗ T := Over.homMk W.ι
  have key : j ≫ snd G.X T ≫ σ = (j ≫ l) * (j ≫ fst G.X T)⁻¹ := by
    simp [l, MonObj.comp_mul]
  have hrange := range_mul_inv_subset f (u := j ≫ l) (v := j ≫ fst G.X T)
    (by rintro _ ⟨y, rfl⟩; exact y.property.1) (by rintro _ ⟨y, rfl⟩; exact y.property.2)
  rw [← key] at hrange
  let w' : W.toScheme := ⟨w, hw.2, hw.1⟩
  refine hrange ⟨w', ?_⟩
  rw [Over.comp_left, Over.comp_left, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hσ]

/-- An open subgroup scheme with preconnected underlying space has image the connected component
of the identity. -/
theorem range_eq_connectedComponent_of_isOpenImmersion [PreconnectedSpace H.X.left] (f : H ⟶ G)
    [IsOpenImmersion f.hom.hom.left] :
    Set.range f.hom.hom.left = connectedComponent (Over.pointValue η[G.X]) := by
  have he : Over.pointValue η[G.X] ∈ Set.range f.hom.hom.left :=
    ⟨Over.pointValue η[H.X], by rw [← Over.pointValue_comp, IsMonHom.one_hom]⟩
  exact ((isPreconnected_range f.hom.hom.left.continuous).subset_connectedComponent he).antisymm
    (IsClopen.connectedComponent_subset
      ⟨isClosed_range_of_isOpenImmersion f, f.hom.hom.left.isOpenEmbedding.isOpen_range⟩ he)

end OpenSubgroup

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

private instance geometricallyConnected_identityOpen :
    GeometricallyConnected ((identityOpen G).ι ≫ G.X.hom) := by
  have h : Set.range η[G.X].left ⊆ Set.range (identityOpen G).ι := by
    rw [Scheme.Opens.range_ι, coe_identityOpen]
    rintro _ ⟨s, rfl⟩
    rw [Subsingleton.elim s (IsLocalRing.closedPoint k)]
    exact mem_connectedComponent
  exact TauCeti.geometricallyConnected_of_section (s := IsOpenImmersion.lift _ _ h) (by
    rw [IsOpenImmersion.lift_fac_assoc]
    exact (Over.w η[G.X]).trans Over.tensorUnit_hom)

private theorem isOpenSubgroup_identityOpen : G.IsOpenSubgroup (identityOpen G) :=
  isOpenSubgroup_of_eq_connectedComponent (coe_identityOpen G) inferInstance

/-- An open subscheme of a group scheme locally of finite type over a field whose underlying set is
the connected component of the identity is an open subgroup scheme. -/
theorem isOpenSubgroup_of_coe_eq_connectedComponent {U : G.X.left.Opens}
    (hU : (U : Set G.X.left) = connectedComponent (Over.pointValue η[G.X])) :
    G.IsOpenSubgroup U :=
  (TopologicalSpace.Opens.ext (hU.trans (coe_identityOpen G).symm) :
    U = identityOpen G) ▸ isOpenSubgroup_identityOpen G

/-- The identity component of a group scheme locally of finite type over a field, equipped with
its open subscheme structure and the induced group law. -/
def identityComponent : Grp (Over (Spec (.of k))) :=
  G.openSubgroup (isOpenSubgroup_identityOpen G)

/-- The inclusion of the identity component into the original group scheme. -/
def identityComponentι : G.identityComponent ⟶ G :=
  G.openSubgroupι (isOpenSubgroup_identityOpen G)

instance isOpenImmersion_identityComponentι : IsOpenImmersion G.identityComponentι.hom.hom.left :=
  G.isOpenImmersion_openSubgroupι _

instance isClosedImmersion_identityComponentι :
    IsClosedImmersion G.identityComponentι.hom.hom.left :=
  G.isClosedImmersion_openSubgroupι _ (coe_identityOpen G ▸ isClosed_connectedComponent)

instance mono_identityComponentι : Mono G.identityComponentι :=
  G.mono_openSubgroupι _

/-- The image of the inclusion is the connected component of the identity point. -/
@[simp]
theorem range_identityComponentι :
    Set.range G.identityComponentι.hom.hom.left =
      connectedComponent (Over.pointValue η[G.X]) :=
  (G.range_openSubgroupι _).trans (coe_identityOpen G)

/-- A morphism over the field whose image lies in the connected component of the identity point
factors through the identity component. Uniqueness follows by cancelling the monomorphism
`identityComponentι`. -/
def identityComponentLiftOfRange {X : Over (Spec (.of k))} (f : X ⟶ G.X)
    (hf : Set.range f.left ⊆ connectedComponent (Over.pointValue η[G.X])) :
    X ⟶ G.identityComponent.X :=
  G.openSubgroupLiftOfRange _ f ((coe_identityOpen G).symm ▸ hf)

/-- Composing the lift with the identity-component inclusion recovers the original morphism. -/
@[reassoc (attr := simp)]
theorem identityComponentLiftOfRange_identityComponentι {X : Over (Spec (.of k))} (f : X ⟶ G.X)
    (hf : Set.range f.left ⊆ connectedComponent (Over.pointValue η[G.X])) :
    G.identityComponentLiftOfRange f hf ≫ G.identityComponentι.hom.hom = f :=
  G.openSubgroupLiftOfRange_openSubgroupι _ f _

/-- A morphism over the field factors through the identity component if and only if its image lies
in the connected component of the identity point. -/
theorem exists_comp_identityComponentι_iff_range_subset {X : Over (Spec (.of k))} (f : X ⟶ G.X) :
    (∃ g, g ≫ G.identityComponentι.hom.hom = f) ↔
      Set.range f.left ⊆ connectedComponent (Over.pointValue η[G.X]) := by
  rw [← coe_identityOpen G]
  exact G.exists_comp_openSubgroupι_iff _ f

/-- A rational point factors through the identity component if and only if its underlying point
lies in the connected component of the identity point. -/
theorem exists_comp_identityComponentι_iff {p : 𝟙_ (Over (Spec (.of k))) ⟶ G.X} :
    (∃ q, q ≫ G.identityComponentι.hom.hom = p) ↔
      Over.pointValue p ∈ connectedComponent (Over.pointValue η[G.X]) := by
  rw [exists_comp_identityComponentι_iff_range_subset]
  refine ⟨fun h ↦ h ⟨IsLocalRing.closedPoint k, rfl⟩, ?_⟩
  rintro hp _ ⟨s, rfl⟩
  rwa [Subsingleton.elim s (IsLocalRing.closedPoint k)]

/-- A homomorphism from a connected group scheme factors uniquely through the identity component.
Uniqueness follows by cancelling the monomorphism `identityComponentι`. -/
def identityComponentLift {H : Grp (Over (Spec (.of k)))} [PreconnectedSpace H.X.left]
    (f : H ⟶ G) : H ⟶ G.identityComponent :=
  G.openSubgroupLift _ f ((coe_identityOpen G).symm ▸
    range_subset_connectedComponent_of_comp_eq_one f.hom.hom η[H.X] (IsMonHom.one_hom f.hom.hom))

/-- Composing the lift with the identity-component inclusion recovers the original map. -/
@[reassoc (attr := simp)]
theorem identityComponentLift_identityComponentι {H : Grp (Over (Spec (.of k)))}
    [PreconnectedSpace H.X.left] (f : H ⟶ G) :
    G.identityComponentLift f ≫ G.identityComponentι = f :=
  G.openSubgroupLift_openSubgroupι _ f _

instance connectedSpace_identityComponent : ConnectedSpace G.identityComponent.X.left := by
  rw [identityComponent, openSubgroup_X]
  exact inferInstanceAs (ConnectedSpace (identityOpen G).toScheme)

instance geometricallyConnected_identityComponent :
    GeometricallyConnected G.identityComponent.X.hom := by
  rw [identityComponent, openSubgroup_X]
  exact G.geometricallyConnected_identityOpen

instance locallyOfFiniteType_identityComponent : LocallyOfFiniteType G.identityComponent.X.hom :=
  Over.w G.identityComponentι.hom.hom ▸ inferInstance

/-- The rational points of `G` lying in its identity component, as a subgroup of the group of
rational points: the image of the rational points of `G.identityComponent`. -/
def identityComponentPoints : Subgroup (𝟙_ (Over (Spec (.of k))) ⟶ G.X) :=
  (IsMonHom.monoidHom G.identityComponentι.hom.hom (𝟙_ (Over (Spec (.of k))))).range

/-- A rational point lies in `G.identityComponentPoints` if and only if it factors through the
identity component. -/
theorem mem_identityComponentPoints_iff {p : 𝟙_ (Over (Spec (.of k))) ⟶ G.X} :
    p ∈ G.identityComponentPoints ↔ ∃ q, q ≫ G.identityComponentι.hom.hom = p := by
  simp only [identityComponentPoints, MonoidHom.mem_range, IsMonHom.monoidHom_apply]

/-- A rational point lies in `G.identityComponentPoints` if and only if its underlying point lies
in the connected component of the identity point. -/
@[simp]
theorem mem_identityComponentPoints_iff_mem_connectedComponent
    {p : 𝟙_ (Over (Spec (.of k))) ⟶ G.X} :
    p ∈ G.identityComponentPoints ↔
      Over.pointValue p ∈ connectedComponent (Over.pointValue η[G.X]) :=
  G.mem_identityComponentPoints_iff.trans G.exists_comp_identityComponentι_iff

/-- Two rational points lie in the same connected component exactly when they lie in the same
coset of the rational points of the identity component. -/
theorem connectedComponent_pointValue_eq_iff (p q : 𝟙_ (Over (Spec (.of k))) ⟶ G.X) :
    connectedComponent (Over.pointValue p) = connectedComponent (Over.pointValue q) ↔
      p⁻¹ * q ∈ G.identityComponentPoints := by
  rw [mem_identityComponentPoints_iff_mem_connectedComponent, ← Over.pointValue_one,
    ← connectedComponent_eq_iff_mem, eq_comm]
  -- Left translation by `p⁻¹` sends `p` to `1` and `q` to `p⁻¹ * q`; translation by `p` undoes it.
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [TauCeti.MonObj.comp_mulLeft, toUnit_unit, Category.id_comp, inv_mul_cancel] using
      Over.connectedComponent_pointValue_comp_eq (TauCeti.MonObj.mulLeft p⁻¹) h
  · simpa only [TauCeti.MonObj.comp_mulLeft, toUnit_unit, Category.id_comp, mul_one,
      mul_inv_cancel_left] using
      Over.connectedComponent_pointValue_comp_eq (TauCeti.MonObj.mulLeft p) h

/-- The rational points of the identity component form a normal subgroup. -/
instance normal_identityComponentPoints : G.identityComponentPoints.Normal where
  conj_mem n hn g := by
    -- Conjugation by `g` fixes `1`, so it preserves the connected component of `1`.
    have h := Over.connectedComponent_pointValue_comp_eq (GrpObj.mulRight g⁻¹).hom
      (Over.connectedComponent_pointValue_comp_eq (TauCeti.MonObj.mulLeft g)
        ((G.connectedComponent_pointValue_eq_iff 1 n).2 (by rwa [inv_one, one_mul])))
    simp only [TauCeti.MonObj.comp_mulLeft, TauCeti.comp_mulRight_hom, toUnit_unit,
      Category.id_comp, mul_one, mul_inv_cancel] at h
    simpa only [inv_one, one_mul] using (G.connectedComponent_pointValue_eq_iff 1 _).1 h

/-- If `G` has finitely many connected components, the rational points of its identity component
form a subgroup of finite index in the rational points of `G`. -/
instance finiteIndex_identityComponentPoints [Finite (ConnectedComponents G.X.left)] :
    G.identityComponentPoints.FiniteIndex := by
  -- Distinct cosets lie in distinct connected components.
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
    (hp : ∀ n : ℕ, 0 < n → ∃ q, q ^ n = p) : p ∈ G.identityComponentPoints :=
  G.identityComponentPoints.mem_of_forall_exists_pow_eq fun n hn ↦ hp n (Nat.pos_of_ne_zero hn)

end LocallyOfFiniteType

section Characterization

variable {k : Type u} [Field k] (G : Grp (Over (Spec (.of k)))) [LocallyOfFiniteType G.X.hom]

/-- An open subgroup scheme with preconnected underlying space is the identity component: the
factorization of its inclusion through the identity component is an isomorphism. -/
instance isIso_identityComponentLift {H : Grp (Over (Spec (.of k)))} [PreconnectedSpace H.X.left]
    (f : H ⟶ G) [IsOpenImmersion f.hom.hom.left] : IsIso (G.identityComponentLift f) := by
  have hc : (G.identityComponentLift f).hom.hom.left ≫ G.identityComponentι.hom.hom.left =
      f.hom.hom.left := by
    rw [← Over.comp_left, ← Grp.comp_hom_hom, identityComponentLift_identityComponentι]
  have : IsOpenImmersion (G.identityComponentLift f).hom.hom.left := by
    have : IsOpenImmersion
        ((G.identityComponentLift f).hom.hom.left ≫ G.identityComponentι.hom.hom.left) := by
      rw [hc]
      infer_instance
    exact .of_comp _ G.identityComponentι.hom.hom.left
  have : Surjective (G.identityComponentLift f).hom.hom.left := by
    refine ⟨fun y ↦ ?_⟩
    obtain ⟨z, hz⟩ : G.identityComponentι.hom.hom.left y ∈ Set.range f.hom.hom.left := by
      rw [range_eq_connectedComponent_of_isOpenImmersion, ← range_identityComponentι]
      exact Set.mem_range_self y
    refine ⟨z, G.identityComponentι.hom.hom.left.isOpenEmbedding.injective ?_⟩
    rw [← hz, ← Scheme.Hom.comp_apply, hc]
  exact isIso_of_isOpenImmersion_of_surjective _

/-- The identity component is a normal subgroup scheme: conjugation `(g, h) ↦ g * h * g⁻¹` maps
`G × G⁰` into `G⁰`. -/
instance normal_identityComponentι : IsMonHom.Normal G.identityComponentι.hom.hom := by
  have : Mono G.identityComponentι.hom.hom := Over.mono_of_mono_left _
  let c := G.X ◁ G.identityComponentι.hom.hom ≫ GrpObj.conj G.X
  have : GeometricallyConnected (fst G.X G.identityComponent.X).left := by
    rw [Over.fst_left]
    infer_instance
  -- The fibre of the first projection through a point `z` is connected, and it contains the
  -- point `(g, 1)`, which conjugation sends to the identity.
  have hc : Set.range c.left ⊆ connectedComponent (Over.pointValue η[G.X]) := by
    rintro _ ⟨z, rfl⟩
    let g := (fst G.X G.identityComponent.X).left z
    let σ : G.X ⟶ G.X ⊗ G.identityComponent.X := lift (𝟙 _) (toUnit _ ≫ η)
    have hfst : (fst G.X G.identityComponent.X).left (σ.left g) = g := by
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, lift_fst]
      simp
    have hσ : c.left (σ.left g) = Over.pointValue η[G.X] := by
      have : σ ≫ c = toUnit _ ≫ η[G.X] := by
        simp [σ, c, ← Hom.one_def]
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, this, Over.comp_left,
        Scheme.Hom.comp_apply]
      exact congrArg η[G.X].left (Subsingleton.elim _ _)
    rw [← hσ]
    exact (((fst G.X G.identityComponent.X).left.isConnected_preimage_singleton
      g).isPreconnected.image _ c.left.continuous.continuousOn).subset_connectedComponent
      ⟨_, hfst, rfl⟩ ⟨z, rfl, rfl⟩
  rw [IsMonHom.isNormalHom_iff]
  exact ⟨G.identityComponentLiftOfRange c hc, by simp [c]⟩

variable {K : Type u} [Field K] (φ : Spec (.of K) ⟶ Spec (.of k))

private instance : ConnectedSpace ((Over.pullback φ).mapGrp.obj G.identityComponent).X.left :=
  inferInstanceAs (ConnectedSpace ↥(Limits.pullback G.identityComponent.X.hom φ))

/-- The formation of the identity component commutes with extension of the base field: the base
change of `G⁰` along `Spec K ⟶ Spec k` is the identity component of the base change of `G`. -/
def identityComponentBaseChangeIso :
    (Over.pullback φ).mapGrp.obj G.identityComponent ≅
      ((Over.pullback φ).mapGrp.obj G).identityComponent :=
  asIso (identityComponentLift _ ((Over.pullback φ).mapGrp.map G.identityComponentι))

/-- The isomorphism `identityComponentBaseChangeIso` identifies the two inclusions into the base
change of `G`. -/
@[reassoc (attr := simp)]
theorem identityComponentBaseChangeIso_hom_identityComponentι :
    (G.identityComponentBaseChangeIso φ).hom ≫
        ((Over.pullback φ).mapGrp.obj G).identityComponentι =
      (Over.pullback φ).mapGrp.map G.identityComponentι :=
  identityComponentLift_identityComponentι ..

/-- The inverse of `identityComponentBaseChangeIso`, followed by the base change of the inclusion
of `G⁰`, is the inclusion of the identity component of the base change of `G`. -/
@[reassoc (attr := simp)]
theorem identityComponentBaseChangeIso_inv_map_identityComponentι :
    (G.identityComponentBaseChangeIso φ).inv ≫ (Over.pullback φ).mapGrp.map G.identityComponentι =
      ((Over.pullback φ).mapGrp.obj G).identityComponentι := by
  rw [Iso.inv_comp_eq, identityComponentBaseChangeIso_hom_identityComponentι]

end Characterization

variable {k : Type u} [Field k] (G : Grp (Over (Spec (.of k))))

instance smooth_identityComponent [Smooth G.X.hom] : Smooth G.identityComponent.X.hom :=
  Over.w G.identityComponentι.hom.hom ▸ inferInstance

instance isProper_identityComponent [IsProper G.X.hom] : IsProper G.identityComponent.X.hom :=
  Over.w G.identityComponentι.hom.hom ▸ inferInstance

/-- A homomorphism of group schemes over a field maps the connected component of the identity
into the connected component of the identity. -/
theorem apply_mem_connectedComponent {H : Grp (Over (Spec (.of k)))} (f : G ⟶ H) {c : G.X.left}
    (hc : c ∈ connectedComponent (Over.pointValue η[G.X])) :
    f.hom.hom.left c ∈ connectedComponent (Over.pointValue η[H.X]) := by
  have := f.hom.hom.left.continuous.mapsTo_connectedComponent _ hc
  rwa [← Over.pointValue_comp, IsMonHom.one_hom] at this

end

end CategoryTheory.Grp

namespace TauCeti.GroupScheme

universe u

variable {K : Type u} [Field K] {G : Over (Spec (.of K))} [GrpObj G]

/-- The connected component of a rational point of a group scheme over a field is a point as soon
as the connected component of the identity is. -/
theorem subsingleton_connectedComponent_pointValue
    (he : (connectedComponent (Over.pointValue η[G])).Subsingleton)
    (q : 𝟙_ (Over (Spec (.of K))) ⟶ G) :
    (connectedComponent (Over.pointValue q)).Subsingleton := by
  let τ := (MonObj.mulLeft q⁻¹).left
  have hτ : Function.Injective τ := (AlgebraicGeometry.isHomeomorph_mulLeft_left q⁻¹).injective
  have hq : τ (Over.pointValue q) = Over.pointValue η[G] := by
    dsimp only [τ]
    rw [← Over.pointValue_mul, inv_mul_cancel, Over.pointValue_one]
  have hsub := τ.continuous.image_connectedComponent_subset (Over.pointValue q)
  rw [hq] at hsub
  exact Set.subsingleton_of_image hτ.injOn (he.anti hsub)

/-- A group scheme over a field with finitely many connected components, in which the connected
component of the identity is a point, has finitely many rational points. -/
theorem finite_points_of_subsingleton_connectedComponent [Finite (ConnectedComponents G.left)]
    (he : (connectedComponent (Over.pointValue η[G])).Subsingleton) :
    Finite (𝟙_ (Over (Spec (.of K))) ⟶ G) := by
  -- Distinct rational points lie in distinct connected components.
  refine Finite.of_injective (fun q ↦ (Over.pointValue q : ConnectedComponents G.left))
    fun p q hpq ↦ ?_
  exact (AlgebraicGeometry.left_apply_eq_iff_eq p q (IsLocalRing.closedPoint K)).1
    (subsingleton_connectedComponent_pointValue he q (ConnectedComponents.coe_eq_coe'.1 hpq)
      mem_connectedComponent)

end TauCeti.GroupScheme
