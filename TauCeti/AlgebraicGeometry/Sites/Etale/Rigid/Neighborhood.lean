/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Thin
public import TauCeti.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Scheme.Connected.Component
public import TauCeti.AlgebraicGeometry.Sites.Etale.GeometricPoint
import TauCeti.AlgebraicGeometry.Morphisms.FormallyUnramified.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Connected

/-!
# Rigid étale neighbourhoods of a geometric point

A rigid neighbourhood of a geometric point `s : Spec Ω ⟶ S` is a connected scheme `U`, étale and
separated over `S`, with a chosen lift `Spec Ω ⟶ U` of `s`. Morphisms preserve the chosen lifts.
These are the pieces of Friedlander's rigid étale covers and of the rigid hypercovers from which
the étale topological type of a scheme is built.

Two maps over `S` from a connected `S`-scheme to a separated étale `S`-scheme that agree at one
geometric point are equal. So there is at most one point-preserving map between rigid neighbourhoods
over a given morphism `f` of base schemes and a given morphism `φ` between the spectra of the fields
of the geometric points (`TauCeti.AlgebraicGeometry.RigidNeighborhood.HomOver`). In particular, with
both morphisms the identity, the rigid neighbourhoods of `s` form a preorder. Every compatibility
between such maps holds automatically, which is what makes the étale topological type an honest
pro-simplicial set.

Rigid neighbourhoods are produced as connected components. If `W` is étale and separated over `S`
and locally connected, a lift `w` of `s` to `W` singles out the component of `W` through `w`
(`TauCeti.AlgebraicGeometry.RigidNeighborhood.component`), and maps from rigid neighbourhoods to
it are the same as maps to `W` preserving the points
(`TauCeti.AlgebraicGeometry.RigidNeighborhood.componentHomEquiv`). For a locally Noetherian base
this gives:

* the rigid pullback of a neighbourhood along a map of schemes with geometric points, the
  component of the fibre product through the pair of chosen points
  (`TauCeti.AlgebraicGeometry.RigidNeighborhood.pullback`), with its universal property
  (`TauCeti.AlgebraicGeometry.RigidNeighborhood.pullbackHomEquiv`), for which it is enough that the
  fibre product is locally connected;
* common refinements, so that the rigid neighbourhoods of `s` form a cofiltered category.

Rigid neighbourhoods do not depend on the separably closed field: extending `Ω` gives an
equivalent category (`TauCeti.AlgebraicGeometry.RigidNeighborhood.extendEquivalence`). A rigid
neighbourhood with a section is the base itself
(`TauCeti.AlgebraicGeometry.RigidNeighborhood.isIso_hom_of_comp_eq_id`); in particular the only
rigid neighbourhood of a geometric point of `Spec K`, with `K` separably closed, is `Spec K`.

## References

* D. C. Isaksen, *Étale realization on the 𝔸¹-homotopy theory of schemes*, Adv. Math. 184
  (2004), §5.
* E. M. Friedlander, *Étale homotopy of simplicial schemes*, Annals of Mathematics Studies 104
  (1982), Chapter 4.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

open TauCeti.AlgebraicGeometry.Scheme (GeometricPoint)

variable {R S T : Scheme.{u}}

/-- A rigid étale neighbourhood of a geometric point `s : Spec Ω ⟶ S`: a connected scheme, étale
and separated over `S`, with a chosen lift of `s`. -/
structure RigidNeighborhood (s : GeometricPoint S) where
  /-- The underlying connected scheme. -/
  left : Scheme.{u}
  /-- The structure morphism to the base. -/
  hom : left ⟶ S
  [etale_hom : Etale hom]
  [isSeparated_hom : IsSeparated hom]
  [connectedSpace_left : ConnectedSpace left]
  /-- The chosen lift of the geometric point. -/
  lift : Spec (.of s.Ω) ⟶ left
  lift_hom : lift ≫ hom = s.hom

namespace RigidNeighborhood

attribute [instance] etale_hom isSeparated_hom connectedSpace_left

attribute [reassoc (attr := simp)] lift_hom

variable {r : GeometricPoint R} {s : GeometricPoint S} {t : GeometricPoint T}

instance isLocallyNoetherian_left [IsLocallyNoetherian S] (U : RigidNeighborhood s) :
    IsLocallyNoetherian U.left :=
  LocallyOfFiniteType.isLocallyNoetherian U.hom

/-! ### Point-preserving maps -/

/-- A map of rigid neighbourhoods over a morphism `f : S ⟶ T` of base schemes and a morphism `φ`
between the spectra of the fields of the geometric points: a morphism of schemes over `f` that
sends the chosen lift to the chosen lift. -/
structure HomOver (f : S ⟶ T) (φ : Spec (.of s.Ω) ⟶ Spec (.of t.Ω)) (U : RigidNeighborhood s)
    (V : RigidNeighborhood t) where
  /-- The underlying morphism of schemes. -/
  left : U.left ⟶ V.left
  left_hom : left ≫ V.hom = U.hom ≫ f
  lift_left : U.lift ≫ left = φ ≫ V.lift

namespace HomOver

attribute [reassoc (attr := simp)] left_hom lift_left

variable {f : S ⟶ T} {φ : Spec (.of s.Ω) ⟶ Spec (.of t.Ω)} {U : RigidNeighborhood s}
  {V : RigidNeighborhood t}

/-- **Rigidity.** There is at most one point-preserving map between rigid neighbourhoods over a
given morphism `f` of base schemes and a given morphism `φ` between the spectra of the fields of the
geometric points. -/
instance : Subsingleton (HomOver f φ U V) where
  allEq a b := by
    have h : a.left = b.left :=
      ext_of_preconnectedSpace_of_formallyUnramified V.hom (by simp) U.lift (by simp)
    cases a
    cases b
    congr

/-- If there is a map of rigid neighbourhoods over `f` and `φ`, then `φ` is compatible with the
geometric points. -/
@[reassoc]
theorem comp_hom_eq (a : HomOver f φ U V) : φ ≫ t.hom = s.hom ≫ f := by
  rw [← V.lift_hom, ← U.lift_hom, ← a.lift_left_assoc, a.left_hom, Category.assoc]

/-- The identity map of a rigid neighbourhood. -/
def id (U : RigidNeighborhood s) : HomOver (𝟙 S) (𝟙 _) U U where
  left := 𝟙 _
  left_hom := by simp
  lift_left := by simp

@[simp]
theorem id_left (U : RigidNeighborhood s) : (id U).left = 𝟙 U.left :=
  (rfl)

/-- Composition of maps of rigid neighbourhoods, over the composite of the maps of base
schemes. -/
def comp {g : R ⟶ S} {ψ : Spec (.of r.Ω) ⟶ Spec (.of s.Ω)} {W : RigidNeighborhood r}
    (a : HomOver g ψ W U) (b : HomOver f φ U V) : HomOver (g ≫ f) (ψ ≫ φ) W V where
  left := a.left ≫ b.left
  left_hom := by simp
  lift_left := by simp

@[simp]
theorem comp_left {g : R ⟶ S} {ψ : Spec (.of r.Ω) ⟶ Spec (.of s.Ω)} {W : RigidNeighborhood r}
    (a : HomOver g ψ W U) (b : HomOver f φ U V) : (a.comp b).left = a.left ≫ b.left :=
  (rfl)

/-- Transport a map of rigid neighbourhoods along equalities of the maps it lies over. -/
def ofEq (a : HomOver f φ U V) {f' : S ⟶ T} {φ' : Spec (.of s.Ω) ⟶ Spec (.of t.Ω)} (hf : f = f')
    (hφ : φ = φ') : HomOver f' φ' U V where
  left := a.left
  left_hom := by simp [← hf]
  lift_left := by simp [← hφ]

@[simp]
theorem ofEq_left (a : HomOver f φ U V) {f' : S ⟶ T} {φ' : Spec (.of s.Ω) ⟶ Spec (.of t.Ω)}
    (hf : f = f') (hφ : φ = φ') : (a.ofEq hf hφ).left = a.left :=
  (rfl)

end HomOver

/-- Rigid neighbourhoods of a fixed geometric point form a category, with the point-preserving
maps over the base as morphisms. -/
noncomputable instance : Category (RigidNeighborhood s) where
  Hom U V := HomOver (𝟙 S) (𝟙 _) U V
  id U := .id U
  comp a b := (a.comp b).ofEq (Category.comp_id _) (Category.comp_id _)
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

/-- The category of rigid neighbourhoods of a geometric point is a preorder. -/
instance : Quiver.IsThin (RigidNeighborhood s) := fun U V ↦
  inferInstanceAs (Subsingleton (HomOver (𝟙 S) (𝟙 _) U V))

/-- The morphism of rigid neighbourhoods given by a morphism of schemes over the base that
preserves the chosen lifts. -/
def homMk {U V : RigidNeighborhood s} (a : U.left ⟶ V.left) (ha : a ≫ V.hom = U.hom)
    (hl : U.lift ≫ a = V.lift) : U ⟶ V where
  left := a
  left_hom := by simp [ha]
  lift_left := by simp [hl]

@[simp]
theorem homMk_left {U V : RigidNeighborhood s} (a : U.left ⟶ V.left) (ha : a ≫ V.hom = U.hom)
    (hl : U.lift ≫ a = V.lift) : (homMk a ha hl).left = a :=
  (rfl)

@[simp]
theorem id_left (U : RigidNeighborhood s) : HomOver.left (𝟙 U) = 𝟙 U.left :=
  (rfl)

@[simp, reassoc]
theorem comp_left {U V W : RigidNeighborhood s} (a : U ⟶ V) (b : V ⟶ W) :
    HomOver.left (a ≫ b) = a.left ≫ b.left :=
  (rfl)

/-! ### Neighbourhoods with a section -/

/-- **A rigid neighbourhood with a section is the base.** If the structure morphism of a rigid
neighbourhood has a section, it is an isomorphism. -/
theorem isIso_hom_of_comp_eq_id (U : RigidNeighborhood s) (σ : S ⟶ U.left)
    (hσ : σ ≫ U.hom = 𝟙 S) : IsIso U.hom :=
  U.hom.isIso_of_preconnectedSpace_of_comp_eq_id σ hσ

/-- Over the spectrum of a separably closed field, every rigid neighbourhood is the base. The
geometric point may take values in a larger field. -/
instance isIso_hom_of_isSepClosed {K : Type u} [Field K] [IsSepClosed K]
    {s : GeometricPoint (Spec (.of K))} (U : RigidNeighborhood s) : IsIso U.hom := by
  -- the lift over the larger field is already defined over `K`
  obtain ⟨⟨σ, hσ⟩, -⟩ := (U.hom.bijective_comp_of_formallyUnramified s.hom (𝟙 _)).surjective
    ⟨U.lift, by simp⟩
  exact U.isIso_hom_of_comp_eq_id σ hσ

/-! ### The component through a lifted point -/

section Component

variable {W : Scheme.{u}} [LocallyConnectedSpace W] (h : W ⟶ S) [Etale h] [IsSeparated h]
  (w : Spec (.of s.Ω) ⟶ W) (hw : w ≫ h = s.hom)

/-- The rigid neighbourhood cut out by a lift `w` of the geometric point to a separated étale
`S`-scheme `W`: the connected component of `W` through `w`. -/
noncomputable def component : RigidNeighborhood s where
  left := (W.connectedComponentOpen (w default)).toScheme
  hom := (W.connectedComponentOpen (w default)).ι ≫ h
  lift := IsOpenImmersion.lift _ w
    (Scheme.Hom.range_subset_range_connectedComponentOpen_ι w default)
  lift_hom := by rw [IsOpenImmersion.lift_fac_assoc, hw]

/-- The inclusion of the component through a lifted point. -/
noncomputable def componentι : (component h w hw).left ⟶ W :=
  (W.connectedComponentOpen (w default)).ι

instance : IsOpenImmersion (componentι h w hw) :=
  inferInstanceAs (IsOpenImmersion (Scheme.Opens.ι (X := W) _))

instance : IsClosedImmersion (componentι h w hw) :=
  inferInstanceAs (IsClosedImmersion (W.connectedComponentOpen (w default)).ι)

/-- The image of the component through `w` is the connected component of the image of `w`. -/
@[simp]
theorem range_componentι : Set.range (componentι h w hw) = connectedComponent (w default) :=
  (Scheme.Opens.range_ι _).trans (W.coe_connectedComponentOpen _)

@[reassoc (attr := simp)]
theorem componentι_comp : componentι h w hw ≫ h = (component h w hw).hom :=
  (rfl)

@[reassoc (attr := simp)]
theorem lift_componentι : (component h w hw).lift ≫ componentι h w hw = w :=
  IsOpenImmersion.lift_fac (W.connectedComponentOpen (w default)).ι w
    (Scheme.Hom.range_subset_range_connectedComponentOpen_ι w default)

/-- A point-preserving morphism from `W` to a rigid neighbourhood restricts to the component of
`W` through the chosen point. -/
noncomputable def componentDesc {f : S ⟶ T} {φ : Spec (.of s.Ω) ⟶ Spec (.of t.Ω)}
    {U : RigidNeighborhood t} (a : W ⟶ U.left) (ha : a ≫ U.hom = h ≫ f)
    (hl : w ≫ a = φ ≫ U.lift) : HomOver f φ (component h w hw) U where
  left := componentι h w hw ≫ a
  left_hom := by rw [Category.assoc, ha, componentι_comp_assoc]
  lift_left := by rw [lift_componentι_assoc, hl]

@[simp]
theorem componentDesc_left {f : S ⟶ T} {φ : Spec (.of s.Ω) ⟶ Spec (.of t.Ω)}
    {U : RigidNeighborhood t} (a : W ⟶ U.left) (ha : a ≫ U.hom = h ≫ f)
    (hl : w ≫ a = φ ≫ U.lift) : (componentDesc h w hw a ha hl).left = componentι h w hw ≫ a :=
  (rfl)

variable {f : R ⟶ S} {ψ : Spec (.of r.Ω) ⟶ Spec (.of s.Ω)} {V : RigidNeighborhood r}

/-- A morphism from a rigid neighbourhood to `W` that preserves the points factors through the
component of `W` through the chosen point. -/
noncomputable def componentLift (a : V.left ⟶ W) (ha : a ≫ h = V.hom ≫ f)
    (hl : V.lift ≫ a = ψ ≫ w) : HomOver f ψ V (component h w hw) := by
  have hmem : a (V.lift default) = w default := by
    rw [← Scheme.Hom.comp_apply, hl, Scheme.Hom.comp_apply, Subsingleton.elim (ψ default) default]
  have hrange : Set.range a ⊆ Set.range (componentι h w hw) := by
    rw [range_componentι, ← hmem, ← Scheme.coe_connectedComponentOpen, ← Scheme.Opens.range_ι]
    exact Scheme.Hom.range_subset_range_connectedComponentOpen_ι a (V.lift default)
  exact
    { left := IsOpenImmersion.lift (componentι h w hw) a hrange
      left_hom := by rw [← componentι_comp, IsOpenImmersion.lift_fac_assoc, ha]
      lift_left := by
        rw [← cancel_mono (componentι h w hw), Category.assoc, IsOpenImmersion.lift_fac, hl,
          Category.assoc, lift_componentι] }

@[reassoc (attr := simp)]
theorem componentLift_left_ι (a : V.left ⟶ W) (ha : a ≫ h = V.hom ≫ f)
    (hl : V.lift ≫ a = ψ ≫ w) :
    (componentLift h w hw a ha hl).left ≫ componentι h w hw = a :=
  IsOpenImmersion.lift_fac _ _ _

/-- **Universal property of the component through a lifted point.** Point-preserving maps from a
rigid neighbourhood to the component of `W` through `w` are the point-preserving morphisms to
`W`. -/
noncomputable def componentHomEquiv : HomOver f ψ V (component h w hw) ≃
    {a : V.left ⟶ W // a ≫ h = V.hom ≫ f ∧ V.lift ≫ a = ψ ≫ w} where
  toFun b := ⟨b.left ≫ componentι h w hw, by simp, by simp⟩
  invFun a := componentLift h w hw a.val a.property.1 a.property.2
  left_inv _ := Subsingleton.elim _ _
  right_inv a := by ext1; simp

@[simp]
theorem componentHomEquiv_apply_coe (b : HomOver f ψ V (component h w hw)) :
    (componentHomEquiv h w hw b).val = b.left ≫ componentι h w hw :=
  (rfl)

@[simp]
theorem componentHomEquiv_symm_apply
    (a : {a : V.left ⟶ W // a ≫ h = V.hom ≫ f ∧ V.lift ≫ a = ψ ≫ w}) :
    (componentHomEquiv h w hw).symm a =
      componentLift h w hw a.val a.property.1 a.property.2 :=
  (rfl)

end Component

/-! ### Rigid pullback -/

section Pullback

variable (f : S ⟶ T) (φ : Spec (.of s.Ω) ⟶ Spec (.of t.Ω))
  (hφ : φ ≫ t.hom = s.hom ≫ f)

section Objectwise

variable (U : RigidNeighborhood t) [LocallyConnectedSpace (Limits.pullback U.hom f : Scheme.{u})]

/-- **Rigid pullback.** The pullback of a rigid neighbourhood `U` of `t` along a morphism
`f : S ⟶ T` carrying the geometric point `s` to `t`: the component of `U ×_T S` through the pair
of the chosen lift of `t` and `s`. The fibre product has to be locally connected, which is automatic
for locally Noetherian `S`. -/
noncomputable def pullback : RigidNeighborhood s :=
  component (pullback.snd U.hom f)
    (pullback.lift (φ ≫ U.lift) s.hom (by simp [hφ])) (pullback.lift_snd _ _ _)

/-- The inclusion of a rigid pullback into the fibre product, as an open and closed subscheme. -/
noncomputable def pullbackι : (U.pullback f φ hφ).left ⟶ Limits.pullback U.hom f :=
  componentι _ _ _

instance : IsOpenImmersion (U.pullbackι f φ hφ) :=
  inferInstanceAs (IsOpenImmersion (componentι _ _ _))

instance : IsClosedImmersion (U.pullbackι f φ hφ) :=
  inferInstanceAs (IsClosedImmersion (componentι _ _ _))

@[reassoc (attr := simp)]
theorem pullbackι_snd : U.pullbackι f φ hφ ≫ pullback.snd U.hom f = (U.pullback f φ hφ).hom :=
  componentι_comp _ _ _

@[reassoc (attr := simp)]
theorem lift_pullbackι :
    (U.pullback f φ hφ).lift ≫ U.pullbackι f φ hφ =
      pullback.lift (φ ≫ U.lift) s.hom (by simp [hφ]) :=
  lift_componentι _ _ _

/-- The rigid pullback is the connected component of the fibre product through the pair of chosen
points. -/
@[simp]
theorem range_pullbackι :
    Set.range (U.pullbackι f φ hφ) = connectedComponent
      (pullback.lift (f := U.hom) (g := f) (φ ≫ U.lift) s.hom (by simp [hφ]) default) :=
  range_componentι _ _ _

/-- The projection of a rigid pullback to the original rigid neighbourhood. -/
noncomputable def pullbackProj : HomOver f φ (U.pullback f φ hφ) U :=
  componentDesc _ _ _ (pullback.fst U.hom f) pullback.condition (pullback.lift_fst _ _ _)

@[reassoc (attr := simp)]
theorem pullbackι_fst : U.pullbackι f φ hφ ≫ pullback.fst U.hom f = (U.pullbackProj f φ hφ).left :=
  (rfl)

variable {g : R ⟶ S} {ψ : Spec (.of r.Ω) ⟶ Spec (.of s.Ω)} {V : RigidNeighborhood r}

/-- **Universal property of the rigid pullback.** Maps of rigid neighbourhoods `V ⟶ U` over the
composite `R ⟶ S ⟶ T` are the maps from `V` to the rigid pullback of `U` over `R ⟶ S`. -/
noncomputable def pullbackHomEquiv (hψ : ψ ≫ s.hom = r.hom ≫ g) :
    HomOver g ψ V (U.pullback f φ hφ) ≃ HomOver (g ≫ f) (ψ ≫ φ) V U :=
  equivOfSubsingletonOfSubsingleton (fun a ↦ a.comp (U.pullbackProj f φ hφ)) fun b ↦
    componentLift _ _ _ (pullback.lift b.left (V.hom ≫ g) (by simp))
      (pullback.lift_snd _ _ _) (by
        ext1
        · simp
        · simp [hψ])

@[simp]
theorem pullbackHomEquiv_apply (hψ : ψ ≫ s.hom = r.hom ≫ g)
    (a : HomOver g ψ V (U.pullback f φ hφ)) :
    U.pullbackHomEquiv f φ hφ hψ a = a.comp (U.pullbackProj f φ hφ) :=
  (rfl)

@[reassoc (attr := simp)]
theorem pullbackHomEquiv_symm_left_pullbackProj (hψ : ψ ≫ s.hom = r.hom ≫ g)
    (b : HomOver (g ≫ f) (ψ ≫ φ) V U) :
    ((U.pullbackHomEquiv f φ hφ hψ).symm b).left ≫ (U.pullbackProj f φ hφ).left = b.left :=
  congrArg HomOver.left ((U.pullbackHomEquiv f φ hφ hψ).apply_symm_apply b)

/-- If a rigid neighbourhood of `t` is the whole of `T`, for instance because `T` is the spectrum
of a separably closed field, then its rigid pullback to a connected scheme `S` is the whole of
`S`. -/
theorem isIso_hom_pullback [ConnectedSpace S] [IsIso U.hom] :
    IsIso (U.pullback f φ hφ).hom := by
  let B : RigidNeighborhood s :=
    { left := S, hom := 𝟙 S, lift := s.hom, lift_hom := Category.comp_id _ }
  let a : HomOver (𝟙 S ≫ f) (𝟙 _ ≫ φ) B U :=
    { left := f ≫ inv U.hom
      left_hom := by simp [B]
      lift_left := by simp [B, ← cancel_mono U.hom, hφ] }
  let b := (U.pullbackHomEquiv f φ hφ (by simp)).symm a
  exact isIso_hom_of_comp_eq_id _ b.left (b.left_hom.trans (Category.comp_id _))

end Objectwise

variable [IsLocallyNoetherian S]

/-- Rigid pullback as a functor between the categories of rigid neighbourhoods. It unfolds in
implicit arguments, so that its value at `U` is recognized as `U.pullback f φ hφ` in the types of
composites. -/
@[expose, implicit_reducible]
noncomputable def pullbackFunctor : RigidNeighborhood t ⥤ RigidNeighborhood s where
  obj U := U.pullback f φ hφ
  map {_ V} a := (V.pullbackHomEquiv f φ hφ (by simp)).symm
    (((pullbackProj f φ hφ _).comp a).ofEq (by simp) (by simp))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

@[simp]
theorem pullbackFunctor_obj (U : RigidNeighborhood t) :
    (pullbackFunctor f φ hφ).obj U = U.pullback f φ hφ :=
  (rfl)

/-- The projections from the rigid pullbacks are natural in the rigid neighbourhood. -/
@[reassoc (attr := simp)]
theorem pullbackFunctor_map_left_pullbackProj {U V : RigidNeighborhood t} (a : U ⟶ V) :
    ((pullbackFunctor f φ hφ).map a).left ≫ (V.pullbackProj f φ hφ).left =
      (U.pullbackProj f φ hφ).left ≫ a.left :=
  pullbackHomEquiv_symm_left_pullbackProj f φ hφ V _ _

/-- Rigid pullback along the identity is the identity: the component of `U` through the chosen
lift is `U`. -/
noncomputable def pullbackId :
    pullbackFunctor (𝟙 S) (𝟙 (Spec (.of s.Ω))) (by simp) ≅ 𝟭 (RigidNeighborhood s) :=
  NatIso.ofComponents
    (fun U ↦ iso_of_both_ways (Y := U) (U.pullbackProj (𝟙 S) (𝟙 _) (by simp))
      ((U.pullbackHomEquiv (𝟙 S) (𝟙 _) (by simp) (by simp)).symm
        ((HomOver.id U).ofEq (by simp) (by simp))))
    (by intros; exact Subsingleton.elim _ _)

/-- The comparison of the rigid pullback along the identity with the identity is the projection. -/
@[simp]
theorem pullbackId_hom_app_left (U : RigidNeighborhood s) :
    (pullbackId.hom.app U).left = (U.pullbackProj (𝟙 S) (𝟙 _) (by simp)).left :=
  (rfl)

/-- The inverse comparison for the identity is a section of the projection. -/
@[reassoc (attr := simp)]
theorem pullbackId_inv_app_left_pullbackProj (U : RigidNeighborhood s) :
    (pullbackId.inv.app U).left ≫ (U.pullbackProj (𝟙 S) (𝟙 _) (by simp)).left = 𝟙 U.left :=
  pullbackHomEquiv_symm_left_pullbackProj _ _ _ U _ _

/-- **Iterated rigid pullback.** Rigid pullback along a composite `R ⟶ S ⟶ T` is rigid pullback to
`S` followed by rigid pullback to `R`. -/
noncomputable def pullbackComp [IsLocallyNoetherian R] (g : R ⟶ S)
    (ψ : Spec (.of r.Ω) ⟶ Spec (.of s.Ω)) (hψ : ψ ≫ s.hom = r.hom ≫ g) :
    pullbackFunctor (g ≫ f) (ψ ≫ φ) (by simp [hφ, reassoc_of% hψ]) ≅
      pullbackFunctor f φ hφ ⋙ pullbackFunctor g ψ hψ :=
  have h : (ψ ≫ φ) ≫ t.hom = r.hom ≫ g ≫ f := by simp [hφ, reassoc_of% hψ]
  NatIso.ofComponents
    (fun U : RigidNeighborhood t ↦ iso_of_both_ways (X := U.pullback (g ≫ f) (ψ ≫ φ) h)
      (Y := (U.pullback f φ hφ).pullback g ψ hψ)
      (((U.pullback f φ hφ).pullbackHomEquiv g ψ hψ (by simp)).symm
        ((U.pullbackHomEquiv f φ hφ (by simp [hψ])).symm
          ((U.pullbackProj _ _ h).ofEq (by simp) (by simp))))
      ((U.pullbackHomEquiv _ _ h (by simp)).symm
        ((((U.pullback f φ hφ).pullbackProj g ψ hψ).comp (U.pullbackProj f φ hφ)).ofEq
          (by simp) (by simp))))
    (by intros; exact Subsingleton.elim _ _)

/-- The comparison of the rigid pullback along a composite with the iterated rigid pullback,
followed by the two projections, is the projection. -/
@[reassoc (attr := simp)]
theorem pullbackComp_hom_app_left_pullbackProj [IsLocallyNoetherian R] (g : R ⟶ S)
    (ψ : Spec (.of r.Ω) ⟶ Spec (.of s.Ω)) (hψ : ψ ≫ s.hom = r.hom ≫ g)
    (U : RigidNeighborhood t) :
    ((pullbackComp f φ hφ g ψ hψ).hom.app U).left ≫
        ((U.pullback f φ hφ).pullbackProj g ψ hψ).left ≫ (U.pullbackProj f φ hφ).left =
      (U.pullbackProj (g ≫ f) (ψ ≫ φ) (by simp [hφ, reassoc_of% hψ])).left :=
  (pullbackHomEquiv_symm_left_pullbackProj_assoc _ _ _ _ _ _ _).trans
    (pullbackHomEquiv_symm_left_pullbackProj _ _ _ _ _ _)

/-- The inverse comparison for a composite, followed by the projection, is the composite of the two
projections. -/
@[reassoc (attr := simp)]
theorem pullbackComp_inv_app_left_pullbackProj [IsLocallyNoetherian R] (g : R ⟶ S)
    (ψ : Spec (.of r.Ω) ⟶ Spec (.of s.Ω)) (hψ : ψ ≫ s.hom = r.hom ≫ g)
    (U : RigidNeighborhood t) :
    ((pullbackComp f φ hφ g ψ hψ).inv.app U).left ≫
        (U.pullbackProj (g ≫ f) (ψ ≫ φ) (by simp [hφ, reassoc_of% hψ])).left =
      ((U.pullback f φ hφ).pullbackProj g ψ hψ).left ≫ (U.pullbackProj f φ hφ).left :=
  pullbackHomEquiv_symm_left_pullbackProj _ _ _ _ _ _

end Pullback

/-! ### Refinements -/

/-- **Rigid neighbourhoods are cofiltered.** Over a locally Noetherian base any two rigid
neighbourhoods of a geometric point have a common refinement: the component of their fibre product
through the pair of chosen lifts. -/
instance [IsLocallyNoetherian S] : IsCofiltered (RigidNeighborhood s) where
  cone_objs U V := by
    have hw : pullback.lift U.lift V.lift (by simp) ≫ pullback.snd U.hom V.hom ≫ V.hom = s.hom := by
      simp
    exact ⟨component _ _ hw,
      componentDesc _ _ hw (pullback.fst U.hom V.hom)
        (by rw [pullback.condition, Category.comp_id]) (by simp),
      componentDesc _ _ hw (pullback.snd U.hom V.hom) (by simp) (by simp), trivial⟩
  cone_maps U _ _ _ := ⟨U, 𝟙 U, Subsingleton.elim _ _⟩
  nonempty := ⟨component (𝟙 S) s.hom (Category.comp_id _)⟩

/-! ### Extension of the separably closed field -/

section Extend

variable {s' : GeometricPoint S} (φ : s' ⟶ s)

/-- Precomposing the chosen lifts with a morphism `s' ⟶ s` of geometric points of `S`, an
extension of the separably closed field, sends rigid neighbourhoods of `s` to rigid
neighbourhoods of `s'`. The underlying schemes do not change. -/
@[expose, simps obj_left obj_hom obj_lift]
noncomputable def extend : RigidNeighborhood s ⥤ RigidNeighborhood s' where
  obj U := { left := U.left, hom := U.hom, lift := φ.hom ≫ U.lift, lift_hom := by simp }
  map a := homMk a.left (by simp) (by simp)

@[simp]
theorem extend_map_left {U V : RigidNeighborhood s} (a : U ⟶ V) :
    ((extend φ).map a).left = a.left :=
  (rfl)

/-- **Rigid neighbourhoods do not depend on the separably closed field.** The extension of the
field of a geometric point induces an equivalence of categories of rigid neighbourhoods: a lift
over the larger field is already defined over the smaller one. -/
instance isEquivalence_extend : (extend φ).IsEquivalence where
  full.map_surjective {U V} a := by
    let b : U.left ⟶ V.left := a.left
    have hb : b ≫ V.hom = U.hom := a.left_hom.trans (Category.comp_id _)
    have hl : φ.hom ≫ U.lift ≫ b = φ.hom ≫ V.lift :=
      (Category.assoc _ _ _).symm.trans (a.lift_left.trans (Category.id_comp _))
    have h := (V.hom.bijective_comp_of_formallyUnramified φ.hom s.hom).injective
      (a₁ := ⟨U.lift ≫ b, by simp [hb]⟩) (a₂ := ⟨V.lift, by simp⟩) (Subtype.ext hl)
    exact ⟨homMk b hb congr(($h).val), Subsingleton.elim _ _⟩
  essSurj.mem_essImage V := by
    obtain ⟨⟨v, hv⟩, h⟩ := (V.hom.bijective_comp_of_formallyUnramified φ.hom s.hom).surjective
      ⟨V.lift, by simp⟩
    have h : φ.hom ≫ v = V.lift := congr(($h).val)
    let U : RigidNeighborhood s := { left := V.left, hom := V.hom, lift := v, lift_hom := hv }
    exact ⟨U, ⟨iso_of_both_ways
      (homMk (U := (extend φ).obj U) (𝟙 V.left) (Category.id_comp _)
        ((Category.comp_id _).trans h))
      (homMk (V := (extend φ).obj U) (𝟙 V.left) (Category.id_comp _)
        ((Category.comp_id _).trans h.symm))⟩⟩

/-- The equivalence between the rigid neighbourhoods of a geometric point and those of its
extension to a larger separably closed field. -/
@[expose]
noncomputable def extendEquivalence : RigidNeighborhood s ≌ RigidNeighborhood s' :=
  (extend φ).asEquivalence

@[simp]
theorem extendEquivalence_functor : (extendEquivalence φ).functor = extend φ :=
  rfl

end Extend

end RigidNeighborhood

end TauCeti.AlgebraicGeometry
