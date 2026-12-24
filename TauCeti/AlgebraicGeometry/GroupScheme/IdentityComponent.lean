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
public import TauCeti.AlgebraicGeometry.RationalPoint.Dense
public import TauCeti.CategoryTheory.Monoidal.Grp.Subobject
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.AlgebraicGeometry.Morphisms.OverTensorUnit
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.GroupScheme.Translation.Basic
import TauCeti.AlgebraicGeometry.Scheme.Connected.Component
import TauCeti.CategoryTheory.Monoidal.Grp.Translation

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

/-- Over a field, translation `(g, t) ↦ σ(t) * g` by a `T`-point `σ` of `G` is an open map
`G × T ⟶ G`: it is the first projection after the automorphism `TauCeti.leftTranslationProd σ`. -/
private theorem isOpenMap_mul_fst {T : Over (Spec (.of k))} (σ : T ⟶ G.X) :
    IsOpenMap ((snd G.X T ≫ σ) * fst G.X T).left := by
  have : UniversallyOpen (fst G.X T).left := by
    rw [Over.fst_left]
    infer_instance
  have : IsIso (TauCeti.leftTranslationProd σ).hom.left := by
    rw [← Over.forget_map]
    infer_instance
  rw [← TauCeti.leftTranslationProd_hom_fst σ, Over.comp_left]
  exact Scheme.Hom.isOpenMap _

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
    (isOpenMap_mul_fst σ).preimage_closure_subset_closure_preimage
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
    (hp : ∀ n : ℕ, 0 < n → ∃ q, q ^ n = p) : p ∈ G.identityComponentPoints := by
  have h : G.identityComponentPoints.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨q, rfl⟩ := hp _ (Nat.factorial_pos G.identityComponentPoints.index)
  exact Subgroup.pow_mem_of_index_ne_zero_of_dvd h q fun _ hm hle ↦ Nat.dvd_factorial hm hle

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
  have : IsIso (G.identityComponentLift f).hom.hom.left :=
    (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, inferInstance⟩
  -- The forgetful functor `Grp ⥤ Mon ⥤ Over ⥤ Scheme` reflects isomorphisms.
  have : IsIso ((Grp.forget₂Mon _ ⋙ Mon.forget _ ⋙ Over.forget _).map
      (G.identityComponentLift f)) :=
    inferInstanceAs (IsIso (G.identityComponentLift f).hom.hom.left)
  exact isIso_of_reflects_iso _ (Grp.forget₂Mon _ ⋙ Mon.forget _ ⋙ Over.forget _)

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
  inferInstanceAs (Smooth (G.identityComponentι.hom.hom.left ≫ G.X.hom))

instance isProper_identityComponent [IsProper G.X.hom] : IsProper G.identityComponent.X.hom :=
  inferInstanceAs (IsProper (G.identityComponentι.hom.hom.left ≫ G.X.hom))

end

end CategoryTheory.Grp

namespace TauCeti.GroupScheme

universe u

variable {K : Type u} [Field K] {G : Over (Spec (.of K))} [GrpObj G]

/-- The connected component of a rational point of a group scheme over a field is a point as soon
as the connected component of the identity is: left translation by the inverse of the point is a
homeomorphism carrying the first component into the second. -/
theorem subsingleton_connectedComponent_pointValue
    (he : (connectedComponent (Over.pointValue η[G])).Subsingleton)
    (q : 𝟙_ (Over (Spec (.of K))) ⟶ G) :
    (connectedComponent (Over.pointValue q)).Subsingleton := by
  let τ := (MonObj.mulLeft q⁻¹).left
  have hτ : Function.Injective τ := (isHomeomorph_mulLeft_left q⁻¹).injective
  have hq : τ (Over.pointValue q) = Over.pointValue η[G] := by
    rw [← Over.pointValue_comp]
    simp only [MonObj.comp_mulLeft, toUnit_unit, Category.id_comp, inv_mul_cancel,
      CategoryTheory.Hom.one_def]
  intro y hy z hz
  have hsub := τ.continuous.image_connectedComponent_subset (Over.pointValue q)
  rw [hq] at hsub
  exact hτ (he (hsub ⟨y, hy, rfl⟩) (hsub ⟨z, hz, rfl⟩))

end TauCeti.GroupScheme
