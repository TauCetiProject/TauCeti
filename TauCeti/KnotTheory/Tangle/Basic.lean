/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Basic
public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import TauCeti.Geometry.Manifold.Boundary.Neat.Basic
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp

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
Diffeomorphisms fixing the ambient collar act by postcomposition, continuously for each fixed
diffeomorphism.
-/

public section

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
  toFun : S → M
  /-- The parametrization is a neat smooth embedding. -/
  isNeatEmbedding : IsNeatEmbedding 0 2 toFun
  /-- The tangle is a product over the marked points throughout the collar. -/
  preimage_range_collar : c ⁻¹' range toFun = (E : Set _) ×ˢ univ

namespace TangleEmbedding

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 1) S]
  [CompactSpace S] [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 1) S'] [CompactSpace S']

instance : FunLike (TangleEmbedding S c E) S M where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

/-- The underlying function as a coercion. -/
@[simp]
theorem toFun_eq_coe (f : TangleEmbedding S c E) : f.toFun = ⇑f := (rfl)

/-- Two parametrized tangles with the same map are equal. -/
@[ext]
theorem ext {f g : TangleEmbedding S c E} (h : ∀ s, f s = g s) : f = g :=
  DFunLike.ext _ _ h

/-- A collar point is on the tangle precisely when its boundary coordinate is marked. -/
@[simp]
theorem exists_apply_eq_collar_iff (f : TangleEmbedding S c E)
    (p : (𝓡∂ 3).boundary M × normalIioOpens 1) :
    (∃ x, f x = c p) ↔ p.1 ∈ E := by
  rw [← mem_range, ← mem_preimage, ← f.toFun_eq_coe, f.preimage_range_collar]
  simp

/-- A boundary point is on the tangle precisely when it is marked. -/
@[simp]
theorem exists_apply_eq_boundary_iff (f : TangleEmbedding S c E) (x : (𝓡∂ 3).boundary M) :
    (∃ y, f y = (x : M)) ↔ x ∈ E := by
  simpa only [c.apply_zero] using f.exists_apply_eq_collar_iff (x, normalIioOpensZero one_pos)

/-- The marked points are the image of the boundary of the source. -/
theorem image_boundary (f : TangleEmbedding S c E) :
    f '' (𝓡∂ 1).boundary S = Subtype.val '' (E : Set ((𝓡∂ 3).boundary M)) := by
  rw [← f.toFun_eq_coe, f.isNeatEmbedding.image_boundary, f.toFun_eq_coe]
  ext x
  constructor
  · rintro ⟨hx, hboundary⟩
    exact ⟨⟨x, hboundary⟩, (f.exists_apply_eq_boundary_iff ⟨x, hboundary⟩).mp hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(f.exists_apply_eq_boundary_iff y).mpr hy, y.property⟩

/-- Changing the parametrization by a diffeomorphism of the source preserves the tangle image. -/
def reparam [IsManifold (𝓡∂ 1) ∞ S'] (f : TangleEmbedding S c E)
    (e : S' ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ S) : TangleEmbedding S' c E where
  toFun := f ∘ e
  isNeatEmbedding := f.isNeatEmbedding.comp_diffeomorph e
  preimage_range_collar := by
    have he : Surjective (e : S' → S) := e.toEquiv.surjective
    rw [he.range_comp, ← f.toFun_eq_coe, f.preimage_range_collar]

/-- Evaluation after reparametrization. -/
@[simp]
theorem reparam_apply [IsManifold (𝓡∂ 1) ∞ S'] (f : TangleEmbedding S c E)
    (e : S' ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ S) (x : S') : f.reparam e x = f (e x) := (rfl)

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
  ((f.reparam e).range_eq_iff f).mpr ⟨e, fun x ↦ (f.reparam_apply e x).symm⟩

/-- Two parametrized tangles are equivalent when they have the same image. -/
def reparamSetoid : Setoid (TangleEmbedding S c E) :=
  Setoid.ker fun f ↦ range f

/-- Reparametrization equivalence is equality of the embedded subsets. -/
@[simp]
theorem reparamSetoid_iff {f g : TangleEmbedding S c E} :
    reparamSetoid f g ↔ range f = range g := (Iff.rfl)

/-- The smooth map underlying a parametrized tangle. -/
def toContMDiffMap (f : TangleEmbedding S c E) : C^∞⟮𝓡∂ 1, S; 𝓡∂ 3, M⟯ :=
  ⟨f, f.isNeatEmbedding.contMDiff⟩

/-- The underlying smooth map evaluates as the tangle parametrization. -/
@[simp]
theorem toContMDiffMap_apply (f : TangleEmbedding S c E) (x : S) :
    f.toContMDiffMap x = f x := (rfl)

variable [IsManifold (𝓡∂ 3) ∞ M]

instance : MulAction (↥FixCollar) (TangleEmbedding S c E) where
  smul g f :=
    { toFun := g.val ∘ f
      isNeatEmbedding := f.isNeatEmbedding.diffeomorph_comp g.val
      preimage_range_collar := by
        ext p
        have hg : g.val (c p) = c p :=
          Diffeomorph.apply_eq_of_mem_fixingSubgroup g.property (mem_range_self p)
        have hinj : Injective (g.val : M → M) := g.val.toEquiv.injective
        rw [mem_preimage, ← hg, range_comp, hinj.mem_set_image, mem_range,
          f.exists_apply_eq_collar_iff]
        simp }
  one_smul f := ext fun _ ↦ rfl
  mul_smul g h f := ext fun _ ↦ rfl

/-- A collar-fixing ambient diffeomorphism acts by postcomposition. -/
@[simp]
theorem smul_apply (g : ↥FixCollar) (f : TangleEmbedding S c E) (x : S) :
    (g • f) x = g.val (f x) := (rfl)

/-- Postcomposition acts on the image by the ambient diffeomorphism. -/
@[simp]
theorem range_smul (g : ↥FixCollar) (f : TangleEmbedding S c E) :
    range (g • f) = g.val '' range f := by
  rw [← range_comp]
  exact congrArg range (funext (smul_apply g f))

/-! ### Topology -/

variable [IsManifold (𝓡∂ 1) ∞ S]

attribute [local instance] ContMDiffMap.manifoldWeakWhitneyTopology

/-- Parametrized tangles inherit the weak Whitney topology from the smooth mapping space. -/
noncomputable instance : TopologicalSpace (TangleEmbedding S c E) :=
  .induced toContMDiffMap inferInstance

/-- The topology of parametrized tangles is induced by their underlying smooth maps. -/
theorem isInducing_toContMDiffMap :
    IsInducing (toContMDiffMap : TangleEmbedding S c E → C^∞⟮𝓡∂ 1, S; 𝓡∂ 3, M⟯) :=
  ⟨rfl⟩

instance : ContinuousConstSMul (↥FixCollar) (TangleEmbedding S c E) where
  continuous_const_smul g := by
    let φ : C^∞⟮𝓡∂ 3, M; 𝓡∂ 3, M⟯ := ⟨g.val, g.val.contMDiff⟩
    apply isInducing_toContMDiffMap.continuous_iff.mpr
    refine ((ContMDiffMap.continuous_postcomp_manifoldWeakWhitney φ).comp
      isInducing_toContMDiffMap.continuous).congr fun f ↦ ContMDiffMap.ext fun x ↦ ?_
    simp only [Function.comp_apply, toContMDiffMap_apply, smul_apply]
    exact (ContMDiffMap.comp_apply φ f.toContMDiffMap x).trans
      (congrArg (g.val : M → M) (toContMDiffMap_apply f x))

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
  rw [carrier_ofEmbedding, ← f.toFun_eq_coe]
  exact isCompact_range f.isNeatEmbedding.continuous

variable [IsManifold (𝓡∂ 3) ∞ M]

private theorem reparamSetoid_smul (g : ↥FixCollar) (f f' : TangleEmbedding S c E)
    (h : TangleEmbedding.reparamSetoid f f') : TangleEmbedding.reparamSetoid (g • f) (g • f') := by
  apply TangleEmbedding.reparamSetoid_iff.mpr
  simp only [TangleEmbedding.range_smul, TangleEmbedding.reparamSetoid_iff.mp h]

@[no_expose]
instance : MulAction (↥FixCollar) (Tangle S c E) := by
  letI : SMul (↥FixCollar) (Tangle S c E) :=
    ⟨fun g ↦ Quotient.map' (g • ·) (reparamSetoid_smul g)⟩
  have h (g : ↥FixCollar) (f : TangleEmbedding S c E) :
      ofEmbedding (g • f) = g • ofEmbedding f := rfl
  -- Keep the quotient map computable by using the pushforward only for its proofs.
  exact
    { one_smul := (ofEmbedding_surjective.mulAction ofEmbedding h).one_smul
      mul_smul := (ofEmbedding_surjective.mulAction ofEmbedding h).mul_smul }

/-- Forgetting parametrizations commutes with the collar-fixing action. -/
@[simp]
theorem smul_ofEmbedding (g : ↥FixCollar) (f : TangleEmbedding S c E) :
    g • ofEmbedding f = ofEmbedding (g • f) := (rfl)

/-- The subset of the transported tangle is the image under the ambient diffeomorphism. -/
@[simp]
theorem carrier_smul (g : ↥FixCollar) (T : Tangle S c E) :
    (g • T).carrier = g.val '' T.carrier := by
  obtain ⟨f, rfl⟩ := ofEmbedding_surjective T
  simp only [smul_ofEmbedding, carrier_ofEmbedding, TangleEmbedding.range_smul]

variable [IsManifold (𝓡∂ 1) ∞ S]

/-- The weak Whitney space of parametrized tangles maps onto the tangle space by a quotient map. -/
theorem isQuotientMap_ofEmbedding :
    IsQuotientMap (ofEmbedding : TangleEmbedding S c E → Tangle S c E) :=
  isQuotientMap_quotient_mk'

instance : ContinuousConstSMul (↥FixCollar) (Tangle S c E) where
  continuous_const_smul g :=
    (continuous_const_smul g).quotient_map' (reparamSetoid_smul g)

end Tangle

end TauCeti
