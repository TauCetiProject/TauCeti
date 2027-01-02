/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Basic
public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import TauCeti.Geometry.Manifold.Boundary.Diffeomorph
public import TauCeti.Geometry.Manifold.Boundary.Neat.Basic
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import Mathlib.Algebra.Module.Congruence.Defs
import TauCeti.Geometry.Manifold.Boundary.Collar.Transport

/-!
# Unoriented tangles relative to marked boundary points

A parametrized tangle is a neat embedding of a compact one-manifold into a three-manifold with
boundary. In the coordinates of a fixed ambient collar, its image is the union of the collar
lines over the marked points. This is a condition on the image and allows arbitrary smooth
reparametrization of the source, without additional collar coordinates on the source.

For a fixed source, the space of unoriented tangles is the quotient of these embeddings by
smooth reparametrization. The embedding space inherits the weak Whitney topology from
`ContMDiffMap.manifoldWeakWhitneyTopology`. Equality in the quotient is tested by equality of
the embedded subsets, using `Manifold.IsSmoothEmbedding.exists_diffeomorph_of_range_eq`.
A diffeomorphism carrying the collar and marked points to their target counterparts transports
tangles continuously by postcomposition. In particular, diffeomorphisms fixing the ambient collar
act continuously for each fixed diffeomorphism.
-/

public section

noncomputable section

open Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {c : SmoothCollar 2 ∞ M} {E : Finset ((𝓡∂ 3).boundary M)}

local notation "FixCollar" =>
  Diffeomorph.fixingSubgroup (I := 𝓡∂ 3) (n := ∞) (range c)

/-- A parametrized unoriented tangle with source `S` relative to the points `E` and the ambient
collar `c`. In collar coordinates a point of the ambient collar lies on the tangle precisely
when its boundary coordinate is marked. -/
structure TangleEmbedding (S : Type*) [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 1) S] [CompactSpace S]
    (c : SmoothCollar 2 ∞ M) (E : Finset ((𝓡∂ 3).boundary M)) where
  /-- The parametrization of the tangle. -/
  toSmoothEmbedding : SmoothEmbedding (𝓡∂ 1) (𝓡∂ 3) ∞ S M
  /-- The preimage of the ambient boundary is the boundary of the source. -/
  preimage_boundary : toSmoothEmbedding ⁻¹' (𝓡∂ 3).boundary M = (𝓡∂ 1).boundary S
  /-- The tangle is a product over the marked points throughout the collar. -/
  preimage_range_collar' : c ⁻¹' range toSmoothEmbedding = (E : Set _) ×ˢ univ

namespace TangleEmbedding

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 1) S]
  [CompactSpace S] [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 1) S'] [CompactSpace S']

instance : FunLike (TangleEmbedding S c E) S M where
  coe f := f.toSmoothEmbedding
  coe_injective f g h := by
    cases f
    cases g
    cases DFunLike.coe_injective h
    rfl

/-- The constructor coerces to the underlying smooth embedding's function. -/
@[simp]
theorem coe_mk (f : SmoothEmbedding (𝓡∂ 1) (𝓡∂ 3) ∞ S M) (hb hc) :
    ⇑(⟨f, hb, hc⟩ : TangleEmbedding S c E) = ⇑f := (rfl)

/-- The underlying smooth embedding evaluates as the tangle parametrization. -/
@[simp]
theorem coe_toSmoothEmbedding (f : TangleEmbedding S c E) : ⇑f.toSmoothEmbedding = ⇑f :=
  (rfl)

/-- The underlying tangle parametrization is neat. -/
theorem isNeatEmbedding (f : TangleEmbedding S c E) : IsNeatEmbedding 0 2 f :=
  ⟨f.toSmoothEmbedding.isSmoothEmbedding, f.preimage_boundary⟩

/-- In collar coordinates the image is the union of the collar lines over the marked points. -/
theorem preimage_range_collar (f : TangleEmbedding S c E) :
    c ⁻¹' range f = (E : Set _) ×ˢ univ :=
  f.preimage_range_collar'

/-- Two parametrized tangles with the same map are equal. -/
@[ext]
theorem ext {f g : TangleEmbedding S c E} (h : ∀ s, f s = g s) : f = g :=
  DFunLike.ext _ _ h

/-- A collar point is on the tangle precisely when its boundary coordinate is marked. -/
@[simp]
theorem exists_apply_eq_collar_iff (f : TangleEmbedding S c E)
    (p : (𝓡∂ 3).boundary M × normalIioOpens 1) :
    (∃ x, f x = c p) ↔ p.1 ∈ E := by
  rw [← mem_range, ← mem_preimage, f.preimage_range_collar]
  simp

/-- A boundary point is on the tangle precisely when it is marked. -/
@[simp]
theorem exists_apply_eq_boundary_iff (f : TangleEmbedding S c E) (x : (𝓡∂ 3).boundary M) :
    (∃ y, f y = (x : M)) ↔ x ∈ E := by
  simpa only [c.apply_zero] using f.exists_apply_eq_collar_iff (x, normalIioOpensZero one_pos)

/-- The marked points are the image of the boundary of the source. -/
theorem image_boundary (f : TangleEmbedding S c E) :
    f '' (𝓡∂ 1).boundary S = Subtype.val '' (E : Set ((𝓡∂ 3).boundary M)) := by
  rw [f.isNeatEmbedding.image_boundary]
  ext x
  constructor
  · rintro ⟨hx, hboundary⟩
    exact ⟨⟨x, hboundary⟩, (f.exists_apply_eq_boundary_iff ⟨x, hboundary⟩).mp hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(f.exists_apply_eq_boundary_iff y).mpr hy, y.property⟩

/-- Changing the parametrization by a diffeomorphism of the source preserves the tangle image. -/
def reparam [IsManifold (𝓡∂ 1) ∞ S'] (f : TangleEmbedding S c E)
    (e : S' ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ S) : TangleEmbedding S' c E where
  toSmoothEmbedding := f.toSmoothEmbedding.compDiffeomorph e
  preimage_boundary := by
    rw [SmoothEmbedding.coe_compDiffeomorph]
    exact (f.isNeatEmbedding.comp_diffeomorph e).preimage_boundary
  preimage_range_collar' := by
    rw [SmoothEmbedding.range_compDiffeomorph]
    exact f.preimage_range_collar

/-- Evaluation after reparametrization. -/
@[simp]
theorem reparam_apply [IsManifold (𝓡∂ 1) ∞ S'] (f : TangleEmbedding S c E)
    (e : S' ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ S) (x : S') : f.reparam e x = f (e x) :=
  f.toSmoothEmbedding.compDiffeomorph_apply e x

/-- Reparametrization by the identity leaves the embedding unchanged. -/
@[simp]
theorem reparam_refl [IsManifold (𝓡∂ 1) ∞ S] (f : TangleEmbedding S c E) :
    f.reparam (Diffeomorph.refl (𝓡∂ 1) S ∞) = f := by
  ext x
  simp

/-- Successive source reparametrizations combine by composition. -/
@[simp]
theorem reparam_reparam {S'' : Type*} [TopologicalSpace S'']
    [ChartedSpace (EuclideanHalfSpace 1) S''] [CompactSpace S'']
    [IsManifold (𝓡∂ 1) ∞ S'] [IsManifold (𝓡∂ 1) ∞ S'']
    (f : TangleEmbedding S c E) (e : S' ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ S)
    (e' : S'' ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ S') : (f.reparam e).reparam e' = f.reparam (e'.trans e) := by
  ext x
  simp

/-- Parametrized tangles with the same image differ by a smooth reparametrization, even when
their source types, collars or markings differ. -/
theorem range_eq_iff {c' : SmoothCollar 2 ∞ M} {E' : Finset ((𝓡∂ 3).boundary M)}
    (f : TangleEmbedding S c E) (g : TangleEmbedding S' c' E') :
    range f = range g ↔ ∃ e : S ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ S', ∀ x, g (e x) = f x := by
  refine ⟨f.isNeatEmbedding.isSmoothEmbedding.exists_diffeomorph_of_range_eq
    g.isNeatEmbedding.isSmoothEmbedding, ?_⟩
  rintro ⟨e, he⟩
  have hs : Surjective (e : S → S') := e.toEquiv.surjective
  exact (congrArg range (funext he).symm).trans (hs.range_comp g)

/-- Reparametrization preserves the image, including when the source type changes. -/
@[simp]
theorem range_reparam [IsManifold (𝓡∂ 1) ∞ S'] (f : TangleEmbedding S c E)
    (e : S' ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ S) : range (f.reparam e) = range f :=
  f.toSmoothEmbedding.range_compDiffeomorph e

/-- Two parametrized tangles are equivalent when they have the same image. -/
def reparamSetoid : Setoid (TangleEmbedding S c E) :=
  Setoid.ker fun f ↦ range f

/-- Reparametrization equivalence is equality of the embedded subsets. -/
@[simp]
theorem reparamSetoid_iff {f g : TangleEmbedding S c E} :
    reparamSetoid f g ↔ range f = range g := (Iff.rfl)

/-- The smooth map underlying a parametrized tangle. -/
def toContMDiffMap (f : TangleEmbedding S c E) : C^∞⟮𝓡∂ 1, S; 𝓡∂ 3, M⟯ :=
  f.toSmoothEmbedding.toContMDiffMap

/-- The underlying smooth map evaluates as the tangle parametrization. -/
@[simp]
theorem toContMDiffMap_apply (f : TangleEmbedding S c E) (x : S) :
    f.toContMDiffMap x = f x := (rfl)

/-- The underlying smooth map determines the parametrized tangle. -/
theorem toContMDiffMap_injective :
    Injective (toContMDiffMap : TangleEmbedding S c E → C^∞⟮𝓡∂ 1, S; 𝓡∂ 3, M⟯) :=
  fun _ _ h ↦ ext fun x ↦ congrArg (fun f ↦ f x) h

section Map

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] {c' : SmoothCollar 2 ∞ M'} {E' : Finset ((𝓡∂ 3).boundary M')}

/-- Transport a parametrized tangle by a diffeomorphism carrying the collar and marked points
to the prescribed collar and marked points of the target. -/
def map (f : TangleEmbedding S c E) (φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M')
    (hc : ∀ p, φ (c p) = c' (φ.restrictBoundary p.1, p.2))
    (hE : ∀ x, φ.restrictBoundary x ∈ E' ↔ x ∈ E) : TangleEmbedding S c' E' where
  toSmoothEmbedding := f.toSmoothEmbedding.transDiffeomorph φ
  preimage_boundary := by
    rw [SmoothEmbedding.coe_transDiffeomorph]
    exact (f.isNeatEmbedding.diffeomorph_comp φ).preimage_boundary
  preimage_range_collar' := by
    ext p
    have hp := SmoothCollar.symm_apply_collar hc p
    rw [Diffeomorph.restrictBoundary_symm] at hp
    have hmark := hE (φ.symm.restrictBoundary p.1)
    rw [Diffeomorph.restrictBoundary_symm, Diffeomorph.apply_symm_apply] at hmark
    have hinj : Injective (φ : M → M') := φ.injective
    rw [mem_preimage, SmoothEmbedding.range_transDiffeomorph, ← φ.apply_symm_apply (c' p),
      hinj.mem_set_image, hp, coe_toSmoothEmbedding, ← mem_preimage,
      f.preimage_range_collar]
    simpa only [mem_prod, mem_univ, and_true, Finset.mem_coe] using hmark.symm

/-- Transport evaluates by postcomposition with the ambient diffeomorphism. -/
@[simp]
theorem map_apply (f : TangleEmbedding S c E) (φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M')
    (hc : ∀ p, φ (c p) = c' (φ.restrictBoundary p.1, p.2))
    (hE : ∀ x, φ.restrictBoundary x ∈ E' ↔ x ∈ E) (x : S) :
    f.map φ hc hE x = φ (f x) :=
  f.toSmoothEmbedding.transDiffeomorph_apply φ x

/-- Transport moves the embedded image by the ambient diffeomorphism. -/
@[simp]
theorem range_map (f : TangleEmbedding S c E) (φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M')
    (hc : ∀ p, φ (c p) = c' (φ.restrictBoundary p.1, p.2))
    (hE : ∀ x, φ.restrictBoundary x ∈ E' ↔ x ∈ E) :
    range (f.map φ hc hE) = φ '' range f :=
  f.toSmoothEmbedding.range_transDiffeomorph φ

end Map

private theorem fixCollar_restrictBoundary (g : ↥FixCollar) (x : (𝓡∂ 3).boundary M) :
    g.val.restrictBoundary x = x := by
  apply Diffeomorph.restrictBoundary_apply_eq_self
  intro y hy
  exact Diffeomorph.apply_eq_of_mem_fixingSubgroup g.property
    ⟨(⟨y, hy⟩, normalIioOpensZero one_pos), c.apply_zero _⟩

private theorem fixCollar_map_collar (g : ↥FixCollar)
    (p : (𝓡∂ 3).boundary M × normalIioOpens 1) :
    g.val (c p) = c (g.val.restrictBoundary p.1, p.2) := by
  rw [fixCollar_restrictBoundary, Prod.eta]
  exact Diffeomorph.apply_eq_of_mem_fixingSubgroup g.property (mem_range_self p)

private theorem fixCollar_map_markings (g : ↥FixCollar) (x : (𝓡∂ 3).boundary M) :
    g.val.restrictBoundary x ∈ E ↔ x ∈ E := by
  rw [fixCollar_restrictBoundary]

variable [IsManifold (𝓡∂ 3) ∞ M]

@[no_expose]
instance : MulAction (↥FixCollar) (TangleEmbedding S c E) where
  smul g f := f.map g.val (fixCollar_map_collar g) (fixCollar_map_markings g)
  one_smul f := ext fun x ↦ (f.map_apply _ _ _ x).trans rfl
  mul_smul g h f := ext fun x ↦ calc
    _ = (g * h).val (f x) := f.map_apply _ _ _ x
    _ = g.val (h.val (f x)) := rfl
    _ = _ := (((f.map h.val (fixCollar_map_collar h) (fixCollar_map_markings h)).map_apply
      g.val _ _ x).trans (congrArg g.val (f.map_apply h.val _ _ x))).symm

/-- A collar-fixing ambient diffeomorphism acts by postcomposition. -/
@[simp]
theorem smul_apply (g : ↥FixCollar) (f : TangleEmbedding S c E) (x : S) :
    (g • f) x = g.val (f x) :=
  f.map_apply g.val _ _ x

/-- Postcomposition acts on the image by the ambient diffeomorphism. -/
@[simp]
theorem range_smul (g : ↥FixCollar) (f : TangleEmbedding S c E) :
    range (g • f) = g.val '' range f :=
  f.range_map g.val _ _

/-- The ambient action commutes with changing the source parametrization. -/
@[simp]
theorem smul_reparam [IsManifold (𝓡∂ 1) ∞ S'] (g : ↥FixCollar) (f : TangleEmbedding S c E)
    (e : S' ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ S) : g • f.reparam e = (g • f).reparam e := by
  ext x
  simp

/-! ### Topology -/

variable [IsManifold (𝓡∂ 1) ∞ S]

attribute [local instance] ContMDiffMap.manifoldWeakWhitneyTopology

/-- Parametrized tangles inherit the weak Whitney topology from the smooth mapping space. -/
instance : TopologicalSpace (TangleEmbedding S c E) :=
  .induced toContMDiffMap inferInstance

/-- Parametrized tangles embed in the smooth mapping space with the weak Whitney topology. -/
theorem isEmbedding_toContMDiffMap :
    IsEmbedding (toContMDiffMap : TangleEmbedding S c E → C^∞⟮𝓡∂ 1, S; 𝓡∂ 3, M⟯) :=
  ⟨⟨rfl⟩, toContMDiffMap_injective⟩

/-- Transport by a fixed ambient diffeomorphism is continuous in the weak Whitney topology. -/
theorem continuous_map {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
    [IsManifold (𝓡∂ 3) ∞ M'] {c' : SmoothCollar 2 ∞ M'} {E' : Finset ((𝓡∂ 3).boundary M')}
    (φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M') (hc : ∀ p, φ (c p) = c' (φ.restrictBoundary p.1, p.2))
    (hE : ∀ x, φ.restrictBoundary x ∈ E' ↔ x ∈ E) :
    Continuous fun f : TangleEmbedding S c E ↦ f.map φ hc hE := by
  let ψ : C^∞⟮𝓡∂ 3, M; 𝓡∂ 3, M'⟯ := ⟨φ, φ.contMDiff⟩
  apply isEmbedding_toContMDiffMap.isInducing.continuous_iff.mpr
  refine ((ContMDiffMap.continuous_postcomp_manifoldWeakWhitney ψ).comp
    isEmbedding_toContMDiffMap.continuous).congr fun f ↦ ContMDiffMap.ext fun x ↦ ?_
  simp only [Function.comp_apply, ContMDiffMap.comp_apply, toContMDiffMap_apply, map_apply]
  rfl

instance : ContinuousConstSMul (↥FixCollar) (TangleEmbedding S c E) where
  continuous_const_smul g :=
    continuous_map g.val (fixCollar_map_collar g) (fixCollar_map_markings g)

end TangleEmbedding

/-- Unoriented tangles of source type `S`, relative to the marked points `E` and the fixed
ambient collar `c`, modulo smooth reparametrization. -/
abbrev Tangle (S : Type*) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 1) S]
    [CompactSpace S] (c : SmoothCollar 2 ∞ M) (E : Finset ((𝓡∂ 3).boundary M)) :=
  Quotient (TangleEmbedding.reparamSetoid (S := S) (c := c) (E := E))

namespace Tangle

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 1) S] [CompactSpace S]

/-- Forget the parametrization of a tangle. -/
def ofEmbedding (f : TangleEmbedding S c E) : Tangle S c E :=
  Quotient.mk _ f

/-- The raw quotient constructor is the map forgetting the parametrization. -/
@[simp]
theorem mk_eq_ofEmbedding (f : TangleEmbedding S c E) :
    (Quotient.mk _ f : Tangle S c E) = ofEmbedding f := (rfl)

/-- On a parametrized representative, a quotient lift evaluates the original invariant. -/
@[simp]
theorem lift_ofEmbedding {α : Sort*} (φ : TangleEmbedding S c E → α)
    (h : ∀ f g, TangleEmbedding.reparamSetoid f g → φ f = φ g) (f : TangleEmbedding S c E) :
    Quotient.lift φ h (ofEmbedding f) = φ f := (rfl)

/-- The image of the tangle in the ambient manifold. -/
def carrier (T : Tangle S c E) : Set M :=
  Setoid.kerLift (fun f : TangleEmbedding S c E ↦ range f) T

/-- Forgetting the parametrization retains the image. -/
@[simp]
theorem carrier_ofEmbedding (f : TangleEmbedding S c E) : (ofEmbedding f).carrier = range f :=
  (rfl)

/-- Every tangle has a parametrization. -/
theorem ofEmbedding_surjective : Surjective (ofEmbedding : TangleEmbedding S c E → Tangle S c E) :=
  Quotient.mk_surjective

/-- Unoriented tangles are determined by their embedded subsets. -/
@[ext]
theorem ext {T U : Tangle S c E} (h : T.carrier = U.carrier) : T = U :=
  Setoid.kerLift_injective (fun f : TangleEmbedding S c E ↦ range f) h

/-- Two parametrizations give the same tangle exactly when they differ by a diffeomorphism. -/
theorem ofEmbedding_eq_iff (f g : TangleEmbedding S c E) :
    ofEmbedding f = ofEmbedding g ↔ ∃ e : S ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ S, ∀ x, g (e x) = f x := by
  rw [← f.range_eq_iff g, ← carrier_ofEmbedding, ← carrier_ofEmbedding]
  exact ⟨congrArg carrier, ext⟩

/-- Smoothly reparametrizing an embedding leaves its unoriented tangle unchanged. -/
@[simp]
theorem ofEmbedding_reparam [IsManifold (𝓡∂ 1) ∞ S] (f : TangleEmbedding S c E)
    (e : S ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ S) : ofEmbedding (f.reparam e) = ofEmbedding f :=
  (ofEmbedding_eq_iff _ _).mpr ⟨e, fun x ↦ (f.reparam_apply e x).symm⟩

/-- A collar point belongs to the tangle precisely when its boundary coordinate is marked. -/
@[simp]
theorem collar_mem_carrier_iff (T : Tangle S c E) (p : (𝓡∂ 3).boundary M × normalIioOpens 1) :
    c p ∈ T.carrier ↔ p.1 ∈ E := by
  obtain ⟨f, rfl⟩ := ofEmbedding_surjective T
  simpa only [carrier_ofEmbedding, mem_range] using f.exists_apply_eq_collar_iff p

/-- A boundary point belongs to the tangle precisely when it is marked. -/
@[simp]
theorem boundary_mem_carrier_iff (T : Tangle S c E) (x : (𝓡∂ 3).boundary M) :
    (x : M) ∈ T.carrier ↔ x ∈ E := by
  simpa only [c.apply_zero] using T.collar_mem_carrier_iff (x, normalIioOpensZero one_pos)

/-- The image of a tangle is compact. -/
theorem isCompact_carrier (T : Tangle S c E) : IsCompact T.carrier := by
  obtain ⟨f, rfl⟩ := ofEmbedding_surjective T
  rw [carrier_ofEmbedding]
  exact isCompact_range f.isNeatEmbedding.continuous

section Map

variable {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] {c' : SmoothCollar 2 ∞ M'} {E' : Finset ((𝓡∂ 3).boundary M')}
  (φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M') (hc : ∀ p, φ (c p) = c' (φ.restrictBoundary p.1, p.2))
  (hE : ∀ x, φ.restrictBoundary x ∈ E' ↔ x ∈ E)

private theorem reparamSetoid_map (f g : TangleEmbedding S c E)
    (h : TangleEmbedding.reparamSetoid f g) :
    TangleEmbedding.reparamSetoid (f.map φ hc hE) (g.map φ hc hE) := by
  simp only [TangleEmbedding.reparamSetoid_iff, TangleEmbedding.range_map] at h ⊢
  rw [h]

/-- Transport a tangle by a diffeomorphism carrying the collar and marked points to the
prescribed target data. -/
def map (T : Tangle S c E) : Tangle S c' E' :=
  Quotient.map' (fun f ↦ f.map φ hc hE) (reparamSetoid_map φ hc hE) T

/-- Transport of a tangle is computed by transporting any parametrized representative. -/
@[simp]
theorem map_ofEmbedding (f : TangleEmbedding S c E) :
    (ofEmbedding f).map φ hc hE = ofEmbedding (f.map φ hc hE) := (rfl)

/-- The carrier of a transported tangle is the image of its carrier under the diffeomorphism. -/
@[simp]
theorem carrier_map (T : Tangle S c E) : (T.map φ hc hE).carrier = φ '' T.carrier := by
  obtain ⟨f, rfl⟩ := ofEmbedding_surjective T
  simp

/-- Transport by a fixed ambient diffeomorphism is continuous on the tangle quotient. -/
theorem continuous_map [IsManifold (𝓡∂ 3) ∞ M] [IsManifold (𝓡∂ 1) ∞ S] :
    Continuous fun T : Tangle S c E ↦ T.map φ hc hE :=
  (TangleEmbedding.continuous_map φ hc hE).quotient_map' (reparamSetoid_map φ hc hE)

end Map

variable [IsManifold (𝓡∂ 3) ∞ M]

private theorem reparamSetoid_smul (g : ↥FixCollar) (f f' : TangleEmbedding S c E)
    (h : TangleEmbedding.reparamSetoid f f') : TangleEmbedding.reparamSetoid (g • f) (g • f') :=
  reparamSetoid_map g.val (TangleEmbedding.fixCollar_map_collar g)
    (TangleEmbedding.fixCollar_map_markings g) f f' h

@[no_expose]
instance : MulAction (↥FixCollar) (Tangle S c E) := by
  let r : SMulCon (↥FixCollar) (TangleEmbedding S c E) :=
    { TangleEmbedding.reparamSetoid with smul := fun g _ _ h ↦ reparamSetoid_smul g _ _ h }
  exact inferInstanceAs (MulAction (↥FixCollar) r.Quotient)

/-- Forgetting parametrizations commutes with the collar-fixing action. -/
@[simp]
theorem smul_ofEmbedding (g : ↥FixCollar) (f : TangleEmbedding S c E) :
    g • ofEmbedding f = ofEmbedding (g • f) := (rfl)

/-- The subset of the transported tangle is the image under the ambient diffeomorphism. -/
@[simp]
theorem carrier_smul (g : ↥FixCollar) (T : Tangle S c E) :
    (g • T).carrier = g.val '' T.carrier :=
  carrier_map g.val (TangleEmbedding.fixCollar_map_collar g)
    (TangleEmbedding.fixCollar_map_markings g) T

variable [IsManifold (𝓡∂ 1) ∞ S]

/-- The weak Whitney space of parametrized tangles maps onto the tangle space by a quotient map. -/
theorem isQuotientMap_ofEmbedding :
    IsQuotientMap (ofEmbedding : TangleEmbedding S c E → Tangle S c E) :=
  isQuotientMap_quotient_mk'

instance : ContinuousConstSMul (↥FixCollar) (Tangle S c E) where
  continuous_const_smul g :=
    continuous_map g.val (TangleEmbedding.fixCollar_map_collar g)
      (TangleEmbedding.fixCollar_map_markings g)

end Tangle

end TauCeti
