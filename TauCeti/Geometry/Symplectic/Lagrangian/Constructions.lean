/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import TauCeti.Geometry.Symplectic.Prod.Basic
public import TauCeti.Geometry.Symplectic.SymplecticTransport

/-!
# Products, transports, and graphs of Lagrangian subspaces

This file collects the linear symplectic constructions that produce isotropic, coisotropic, and
Lagrangian subspaces out of existing ones. All three groups are pointwise linear algebra over the
symplectic-form API in `TauCeti.Geometry.Symplectic.Lagrangian.Basic`.

* **Products.** The direct-sum symplectic form `ω₁.prod ω₂` on `V × W` has the product
  orthogonal-complement formula `(L₁ × L₂)^(ω₁ ⊕ ω₂) = L₁^ω₁ × L₂^ω₂`, so isotropy, coisotropy,
  and Lagrangian-ness of a product subspace are factorwise.
* **Transports.** A linear equivalence `e : V ≃ₗ[ℝ] W` transports a symplectic form by pulling
  arguments back along `e.symm`, sending a subspace to its image `L.map e.toLinearMap`. Symplectic
  complements commute with transport, so all three boundary predicates are invariant under linear
  coordinate changes.
* **Graphs.** In the twisted product `(V × W, ω₁ ⊖ ω₂)` the graph `{(v, e v)}` of a real-linear
  isomorphism `e : V ≃ W` is Lagrangian exactly when `e` is a symplectomorphism; the special case
  `e = id` makes the diagonal of `(V × V, ω ⊖ ω)` Lagrangian. This is the linear model of the
  Lagrangian-correspondence principle needed by Lagrangian Floer homology: the boundary
  conditions of Floer strips between two Lagrangians are packaged as a single Lagrangian in the
  twisted product, and the diagonal is the model boundary condition for the identity continuation.
  In the direct-sum product `(V × W, ω₁ ⊕ ω₂)` the graph of a linear map `f` is instead a
  symplectic subspace exactly when `(v, w) ↦ ω₁(v, w) + ω₂(f v, f w)` is nondegenerate.
  Inside one space, for transverse Lagrangian subspaces `V = L ⊕ L'`, the graph
  `{x + C x | x ∈ L}` of a linear map `C : L → L'` is Lagrangian exactly when the form
  `(x, y) ↦ ω x (C y)` on `L` is symmetric. When it is, the shear `v ↦ v + C (π v)`, with `π` the
  projection onto `L` along `L'`, is a linear symplectomorphism sending `L` onto the graph.

## Main declarations

* `TauCeti.SymplecticForm.orthogonal_prod`, `isIsotropic_prod_iff`, `isCoisotropic_prod_iff`,
  `isLagrangian_prod_iff`, `isSymplectic_prod_iff`, and the one-way `IsIsotropic.prod`,
  `IsCoisotropic.prod`, `IsLagrangian.prod`, `IsSymplectic.prod`: the product API.
* `TauCeti.SymplecticForm.orthogonal_map_transport`, `IsSymplectomorphism.map_orthogonal`,
  `isIsotropic_map_transport_iff`,
  `isCoisotropic_map_transport_iff`, `isLagrangian_map_transport_iff`,
  `isSymplectic_map_transport_iff`, and the one-way `IsIsotropic.map_transport`,
  `IsCoisotropic.map_transport`, `IsLagrangian.map_transport`, `IsSymplectic.map_transport`: the
  transport API, with `IsSymplectomorphism.isIsotropic_map_iff` and
  `IsSymplectomorphism.isLagrangian_map_iff` for a given linear symplectomorphism.
* `TauCeti.SymplecticForm.isIsotropic_graph_iff`, `isIsotropic_linearEquiv_graph_iff`,
  `IsSymplectomorphism.isLagrangian_graph`, `isLagrangian_graph_iff`, `isLagrangian_diagonal`,
  and `isSymplectic_graph_iff`: the graph API.
* `TauCeti.SymplecticForm.graphForm` with `graphForm_zero`, `graphForm_add`, `graphForm_neg`,
  `graphForm_sub` and `graphForm_smul`, `apply_add_apply_add_eq_sub`,
  `isSymm_graphForm_of_isIsotropic`, `graphShear`, `graphShear_symm_apply`,
  `isSymplectomorphism_graphShear`, `map_graphShear`, and
  `isLagrangian_range_iff_isSymm_graphForm`: graphs over a Lagrangian subspace with an isotropic
  complement.

The conventions follow McDuff--Salamon, *J-holomorphic Curves and Symplectic Topology*,
Sections 2.1 and 2.3; graphs over a transverse Lagrangian subspace follow McDuff--Salamon,
*Introduction to Symplectic Topology*, third edition, Section 2.3. The twisted product form
`ω₁ ⊖ ω₂` itself lives with the rest of the product-form API in
`TauCeti.Geometry.Symplectic.Prod.Basic`, and the graph in a product is Mathlib's submodule
`LinearMap.graph`.
-/

public section

namespace TauCeti

namespace SymplecticForm

section Prod

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {ω₁ : SymplecticForm V} {ω₂ : SymplecticForm W}
variable {L₁ : Submodule ℝ V} {L₂ : Submodule ℝ W}

/-- The symplectic complement of a product subspace is the product of the symplectic
complements for the direct-sum symplectic form. -/
@[simp]
lemma orthogonal_prod :
    (ω₁.prod ω₂).orthogonal (L₁.prod L₂) = (ω₁.orthogonal L₁).prod (ω₂.orthogonal L₂) := by
  ext x
  rw [mem_orthogonal_iff, Submodule.mem_prod, mem_orthogonal_iff, mem_orthogonal_iff]
  constructor
  · intro h
    constructor
    · intro y hy
      have := h (y, 0) (Submodule.mem_prod.2 ⟨hy, Submodule.zero_mem L₂⟩)
      simpa using this
    · intro y hy
      have := h (0, y) (Submodule.mem_prod.2 ⟨Submodule.zero_mem L₁, hy⟩)
      simpa using this
  · rintro ⟨h₁, h₂⟩ y hy
    rw [SymplecticForm.prod_apply]
    rw [h₁ y.1 hy.1, h₂ y.2 hy.2, add_zero]

/-- A product subspace is isotropic for the direct-sum symplectic form exactly when both factors
are isotropic. -/
@[simp]
lemma isIsotropic_prod_iff :
    (ω₁.prod ω₂).IsIsotropic (L₁.prod L₂) ↔ ω₁.IsIsotropic L₁ ∧ ω₂.IsIsotropic L₂ := by
  rw [isIsotropic_iff_le, isIsotropic_iff_le, isIsotropic_iff_le, orthogonal_prod,
    Submodule.le_prod_iff, Submodule.prod_map_fst, Submodule.prod_map_snd]

/-- The product of two isotropic subspaces is isotropic for the direct-sum symplectic form. -/
lemma IsIsotropic.prod (h₁ : ω₁.IsIsotropic L₁) (h₂ : ω₂.IsIsotropic L₂) :
    (ω₁.prod ω₂).IsIsotropic (L₁.prod L₂) :=
  isIsotropic_prod_iff.2 ⟨h₁, h₂⟩

/-- A product subspace is coisotropic for the direct-sum symplectic form exactly when both
factors are coisotropic. -/
@[simp]
lemma isCoisotropic_prod_iff :
    (ω₁.prod ω₂).IsCoisotropic (L₁.prod L₂) ↔
      ω₁.IsCoisotropic L₁ ∧ ω₂.IsCoisotropic L₂ := by
  rw [isCoisotropic_iff_le, isCoisotropic_iff_le, isCoisotropic_iff_le, orthogonal_prod,
    Submodule.le_prod_iff, Submodule.prod_map_fst, Submodule.prod_map_snd]

/-- The product of two coisotropic subspaces is coisotropic for the direct-sum symplectic form. -/
lemma IsCoisotropic.prod (h₁ : ω₁.IsCoisotropic L₁) (h₂ : ω₂.IsCoisotropic L₂) :
    (ω₁.prod ω₂).IsCoisotropic (L₁.prod L₂) :=
  isCoisotropic_prod_iff.2 ⟨h₁, h₂⟩

/-- A product subspace is Lagrangian for the direct-sum symplectic form exactly when both factors
are Lagrangian. -/
@[simp]
lemma isLagrangian_prod_iff :
    (ω₁.prod ω₂).IsLagrangian (L₁.prod L₂) ↔
      ω₁.IsLagrangian L₁ ∧ ω₂.IsLagrangian L₂ := by
  rw [isLagrangian_iff, isIsotropic_prod_iff, isCoisotropic_prod_iff,
    isLagrangian_iff, isLagrangian_iff]
  tauto

/-- The product of two Lagrangian subspaces is Lagrangian for the direct-sum symplectic form. -/
lemma IsLagrangian.prod (h₁ : ω₁.IsLagrangian L₁) (h₂ : ω₂.IsLagrangian L₂) :
    (ω₁.prod ω₂).IsLagrangian (L₁.prod L₂) :=
  isLagrangian_prod_iff.2 ⟨h₁, h₂⟩

/-- A product subspace is symplectic for the direct-sum symplectic form exactly when both factors
are symplectic. -/
@[simp]
lemma isSymplectic_prod_iff :
    (ω₁.prod ω₂).IsSymplectic (L₁.prod L₂) ↔ ω₁.IsSymplectic L₁ ∧ ω₂.IsSymplectic L₂ := by
  rw [isSymplectic_iff_disjoint, isSymplectic_iff_disjoint, isSymplectic_iff_disjoint,
    orthogonal_prod, disjoint_iff, disjoint_iff, disjoint_iff, Submodule.prod_inf_prod,
    Submodule.prod_eq_bot_iff]

/-- The product of two symplectic subspaces is symplectic for the direct-sum symplectic form. -/
lemma IsSymplectic.prod (h₁ : ω₁.IsSymplectic L₁) (h₂ : ω₂.IsSymplectic L₂) :
    (ω₁.prod ω₂).IsSymplectic (L₁.prod L₂) :=
  isSymplectic_prod_iff.2 ⟨h₁, h₂⟩

end Prod

section Transport

variable {V W : Type*}
variable [AddCommGroup V] [Module ℝ V]
variable [AddCommGroup W] [Module ℝ W]
variable {ω : SymplecticForm V} {L : Submodule ℝ V} {e : V ≃ₗ[ℝ] W}

/-- The symplectic complement of a transported subspace is the transport of the symplectic
complement. -/
@[simp]
lemma orthogonal_map_transport :
    (ω.transport e).orthogonal (L.map e.toLinearMap) = (ω.orthogonal L).map e.toLinearMap := by
  ext w
  constructor
  · intro hw
    rw [Submodule.mem_map]
    refine ⟨e.symm w, ?_, by simp⟩
    rw [mem_orthogonal_iff]
    intro v hv
    have h := mem_orthogonal_iff.1 hw (e v)
      (Submodule.mem_map.2 ⟨v, hv, rfl⟩)
    simpa [SymplecticForm.transport_apply] using h
  · intro hw
    rw [mem_orthogonal_iff]
    intro y hy
    rcases Submodule.mem_map.1 hw with ⟨v, hv, hvw⟩
    rcases Submodule.mem_map.1 hy with ⟨x, hx, hxy⟩
    subst hvw
    subst hxy
    simpa [SymplecticForm.transport_apply] using (mem_orthogonal_iff.1 hv x hx)

/-- A linear symplectomorphism carries symplectic complements to symplectic complements. -/
lemma IsSymplectomorphism.map_orthogonal {ω' : SymplecticForm W} (he : IsSymplectomorphism ω ω' e)
    (L : Submodule ℝ V) :
    (ω.orthogonal L).map e.toLinearMap = ω'.orthogonal (L.map e.toLinearMap) := by
  rw [← isSymplectomorphism_iff_transport_eq.1 he, orthogonal_map_transport]

/-- Isotropy is invariant under transporting both the symplectic form and the subspace along a
linear equivalence. -/
@[simp]
lemma isIsotropic_map_transport_iff :
    (ω.transport e).IsIsotropic (L.map e.toLinearMap) ↔ ω.IsIsotropic L := by
  rw [isIsotropic_iff, isIsotropic_iff]
  constructor
  · intro h x hx y hy
    have hxy := h (e x) (Submodule.mem_map.2 ⟨x, hx, rfl⟩)
      (e y) (Submodule.mem_map.2 ⟨y, hy, rfl⟩)
    simpa [SymplecticForm.transport_apply] using hxy
  · intro h x hx y hy
    rcases Submodule.mem_map.1 hx with ⟨x', hx', rfl⟩
    rcases Submodule.mem_map.1 hy with ⟨y', hy', rfl⟩
    simpa [SymplecticForm.transport_apply] using h x' hx' y' hy'

/-- Coisotropy is invariant under transporting both the symplectic form and the subspace along a
linear equivalence. -/
@[simp]
lemma isCoisotropic_map_transport_iff :
    (ω.transport e).IsCoisotropic (L.map e.toLinearMap) ↔ ω.IsCoisotropic L := by
  rw [isCoisotropic_iff, isCoisotropic_iff]
  constructor
  · intro h x hx
    have hx' : e x ∈ (ω.transport e).orthogonal (L.map e.toLinearMap) := by
      rw [orthogonal_map_transport]
      exact Submodule.mem_map.2 ⟨x, hx, rfl⟩
    rcases Submodule.mem_map.1 (h (e x) hx') with ⟨y, hy, hyx⟩
    have : y = x := by simpa using congrArg e.symm hyx
    simpa [this] using hy
  · intro h y hy
    rw [orthogonal_map_transport] at hy
    rcases Submodule.mem_map.1 hy with ⟨x, hx, rfl⟩
    exact Submodule.mem_map.2 ⟨x, h x hx, rfl⟩

/-- Lagrangian-ness is invariant under transporting both the symplectic form and the subspace
along a linear equivalence. -/
@[simp]
lemma isLagrangian_map_transport_iff :
    (ω.transport e).IsLagrangian (L.map e.toLinearMap) ↔ ω.IsLagrangian L := by
  rw [isLagrangian_iff, isLagrangian_iff, isIsotropic_map_transport_iff,
    isCoisotropic_map_transport_iff]

/-- Being a symplectic subspace is invariant under transporting both the symplectic form and the
subspace along a linear equivalence. -/
@[simp]
lemma isSymplectic_map_transport_iff :
    (ω.transport e).IsSymplectic (L.map e.toLinearMap) ↔ ω.IsSymplectic L := by
  rw [isSymplectic_iff_disjoint, isSymplectic_iff_disjoint, orthogonal_map_transport]
  exact disjoint_map_orderIso_iff (Submodule.orderIsoMapComap e)

/-- A linear symplectomorphism carries a subspace to an isotropic subspace exactly when the subspace
is isotropic. -/
lemma IsSymplectomorphism.isIsotropic_map_iff {ω' : SymplecticForm W}
    (he : IsSymplectomorphism ω ω' e) :
    ω'.IsIsotropic (L.map e.toLinearMap) ↔ ω.IsIsotropic L := by
  rw [← isSymplectomorphism_iff_transport_eq.1 he, isIsotropic_map_transport_iff]

/-- A linear symplectomorphism carries a subspace to a Lagrangian subspace exactly when the subspace
is Lagrangian. -/
lemma IsSymplectomorphism.isLagrangian_map_iff {ω' : SymplecticForm W}
    (he : IsSymplectomorphism ω ω' e) :
    ω'.IsLagrangian (L.map e.toLinearMap) ↔ ω.IsLagrangian L := by
  rw [← isSymplectomorphism_iff_transport_eq.1 he, isLagrangian_map_transport_iff]

namespace IsIsotropic

/-- Transport an isotropic subspace along a linear equivalence, together with the transported
symplectic form. -/
lemma map_transport (h : ω.IsIsotropic L) :
    (ω.transport e).IsIsotropic (L.map e.toLinearMap) :=
  isIsotropic_map_transport_iff.2 h

end IsIsotropic

namespace IsCoisotropic

/-- Transport a coisotropic subspace along a linear equivalence, together with the transported
symplectic form. -/
lemma map_transport (h : ω.IsCoisotropic L) :
    (ω.transport e).IsCoisotropic (L.map e.toLinearMap) :=
  isCoisotropic_map_transport_iff.2 h

end IsCoisotropic

namespace IsLagrangian

/-- Transport a Lagrangian subspace along a linear equivalence, together with the transported
symplectic form. -/
lemma map_transport (h : ω.IsLagrangian L) :
    (ω.transport e).IsLagrangian (L.map e.toLinearMap) :=
  isLagrangian_map_transport_iff.2 h

end IsLagrangian

namespace IsSymplectic

/-- Transport a symplectic subspace along a linear equivalence, together with the transported
symplectic form. -/
lemma map_transport (h : ω.IsSymplectic L) :
    (ω.transport e).IsSymplectic (L.map e.toLinearMap) :=
  isSymplectic_map_transport_iff.2 h

end IsSymplectic

end Transport

section Graph

variable {V W : Type*}
variable [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
variable {ω₁ : SymplecticForm V} {ω₂ : SymplecticForm W}

/-- The graph of `f` is isotropic for the twisted product form iff `f` preserves the symplectic
forms pointwise: `ω₂(f v, f w) = ω₁(v, w)`. -/
@[simp]
lemma isIsotropic_graph_iff {f : V →ₗ[ℝ] W} :
    (twistedProd ω₁ ω₂).IsIsotropic f.graph ↔ ∀ v w, ω₂ (f v) (f w) = ω₁ v w := by
  rw [isIsotropic_iff]
  constructor
  · intro h v w
    have hv : ((v, f v) : V × W) ∈ f.graph := by simp [LinearMap.mem_graph_iff]
    have hw : ((w, f w) : V × W) ∈ f.graph := by simp [LinearMap.mem_graph_iff]
    have hvw := h (v, f v) hv (w, f w) hw
    simp only [twistedProd_apply] at hvw
    linarith
  · intro h p hp q hq
    rw [LinearMap.mem_graph_iff] at hp hq
    rw [twistedProd_apply, hp, hq]
    linarith [h p.1 q.1]

/-- The graph of `e` is isotropic for the twisted product form iff `e` is a symplectomorphism.

This is a plain bridging lemma, not a `simp` lemma: the general `isIsotropic_graph_iff` already
puts graph isotropy into its own normal form, so marking this `@[simp]` too would leave two
competing normal forms for `e.toLinearMap.graph`. -/
lemma isIsotropic_linearEquiv_graph_iff {e : V ≃ₗ[ℝ] W} :
    (twistedProd ω₁ ω₂).IsIsotropic e.toLinearMap.graph ↔ IsSymplectomorphism ω₁ ω₂ e := by
  rw [isIsotropic_graph_iff]
  constructor
  · intro h
    exact isSymplectomorphism_iff.2 fun v w => h v w
  · intro h v w
    exact h.apply v w

/-- The graph of a symplectomorphism `e : V ≃ₗ[ℝ] W` is a Lagrangian subspace of the twisted
product `(V × W, ω₁ ⊖ ω₂)`. No finite-dimensionality is required. -/
lemma IsSymplectomorphism.isLagrangian_graph {e : V ≃ₗ[ℝ] W} (h : IsSymplectomorphism ω₁ ω₂ e) :
    (twistedProd ω₁ ω₂).IsLagrangian e.toLinearMap.graph := by
  rw [isLagrangian_iff]
  refine ⟨isIsotropic_linearEquiv_graph_iff.2 h, ?_⟩
  rw [isCoisotropic_iff]
  intro x hx
  rw [mem_orthogonal_iff] at hx
  -- For every `w`, testing against `(w, e w) ∈ graph` gives `ω₁ w x.1 = ω₂ (e w) x.2`.
  have key : ∀ w : V, ω₁ w x.1 - ω₂ (e w) x.2 = 0 := by
    intro w
    have hw : ((w, e w) : V × W) ∈ e.toLinearMap.graph := by simp [LinearMap.mem_graph_iff]
    have hthis := hx (w, e w) hw
    simp only [twistedProd_apply] at hthis
    exact hthis
  -- Rewrite `ω₂ (e w) x.2 = ω₁ w (e.symm x.2)`, so `ω₁ w (x.1 - e.symm x.2) = 0` for all `w`.
  have key2 : ∀ w : V, (ω₁.toBilinForm w) (x.1 - e.symm x.2) = 0 := by
    intro w
    have hb : ω₂ (e w) x.2 = ω₁ w (e.symm x.2) := by
      have hh := h.apply w (e.symm x.2)
      rwa [e.apply_symm_apply] at hh
    have hk := key w
    rw [hb] at hk
    rw [map_sub]
    exact hk
  have hz : x.1 - e.symm x.2 = 0 := ω₁.separatingRight _ key2
  have hx1 : x.1 = e.symm x.2 := sub_eq_zero.mp hz
  rw [LinearMap.mem_graph_iff]
  simp [hx1]

/-- The graph of `e` is Lagrangian for the twisted product form iff `e` is a symplectomorphism. -/
@[simp]
lemma isLagrangian_graph_iff {e : V ≃ₗ[ℝ] W} :
    (twistedProd ω₁ ω₂).IsLagrangian e.toLinearMap.graph ↔ IsSymplectomorphism ω₁ ω₂ e :=
  ⟨fun h => isIsotropic_linearEquiv_graph_iff.1 h.isIsotropic,
    IsSymplectomorphism.isLagrangian_graph⟩

/-- The graph of `f` is a symplectic subspace for the direct-sum form exactly when the form
`(v, w) ↦ ω₁(v, w) + ω₂(f v, f w)` on `V` is nondegenerate: a vector pairing to zero with every
vector under it is zero. -/
lemma isSymplectic_graph_iff {f : V →ₗ[ℝ] W} :
    (ω₁.prod ω₂).IsSymplectic f.graph ↔ ∀ v, (∀ w, ω₁ v w + ω₂ (f v) (f w) = 0) → v = 0 := by
  rw [isSymplectic_iff_disjoint, Submodule.disjoint_def]
  constructor
  · intro h v hv
    have hmem : ((v, f v) : V × W) ∈ f.graph := by simp [LinearMap.mem_graph_iff]
    refine congrArg Prod.fst (h _ hmem (mem_orthogonal_iff'.2 fun y hy ↦ ?_))
    rw [LinearMap.mem_graph_iff] at hy
    simpa only [prod_apply, hy] using hv y.1
  · intro h x hx hxo
    rw [LinearMap.mem_graph_iff] at hx
    have hx₁ : x.1 = 0 := h x.1 fun w ↦ by
      have hw := mem_orthogonal_iff'.1 hxo (w, f w) (by simp [LinearMap.mem_graph_iff])
      simpa only [prod_apply, hx] using hw
    exact Prod.ext hx₁ (by rw [hx, hx₁, map_zero, Prod.snd_zero])

/-- The diagonal of `(V × V, ω ⊖ ω)`, realized as the graph of the identity equivalence, is
Lagrangian. This is the boundary condition modeled by the identity continuation in Lagrangian
Floer homology. -/
lemma isLagrangian_diagonal (ω : SymplecticForm V) :
    (twistedProd ω ω).IsLagrangian (LinearEquiv.refl ℝ V).toLinearMap.graph :=
  (IsSymplectomorphism.refl ω).isLagrangian_graph

end Graph

/-! ### Graphs over a transverse Lagrangian subspace -/

section TransverseGraph

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : SymplecticForm V} {L L' : Submodule ℝ V}

variable (ω) in
/-- The bilinear form `(x, y) ↦ ω x (C y)` on `L` of a linear map `C : L → L'`. Its graph
`{x + C x | x ∈ L}` is Lagrangian when `L` and `L'` are transverse Lagrangian subspaces and this
form is symmetric. -/
def graphForm (C : L →ₗ[ℝ] L') : LinearMap.BilinForm ℝ L :=
  ω.toBilinForm.compl₁₂ L.subtype (L'.subtype ∘ₗ C)

/-- The form of `C` pairs `x` with `C y`. -/
@[simp]
theorem graphForm_apply (C : L →ₗ[ℝ] L') (x y : L) : ω.graphForm C x y = ω x (C y) :=
  (rfl)

/-- The form of the zero map vanishes. -/
@[simp]
theorem graphForm_zero : ω.graphForm (0 : L →ₗ[ℝ] L') = 0 :=
  LinearMap.ext₂ fun x y ↦ by simp

/-- The form of a sum of maps is the sum of their forms. -/
@[simp]
theorem graphForm_add (C D : L →ₗ[ℝ] L') : ω.graphForm (C + D) = ω.graphForm C + ω.graphForm D :=
  LinearMap.ext₂ fun x y ↦ by simp

/-- The form of the negative of a map is the negative of its form. -/
@[simp]
theorem graphForm_neg (C : L →ₗ[ℝ] L') : ω.graphForm (-C) = -ω.graphForm C :=
  LinearMap.ext₂ fun x y ↦ by simp

/-- The form of a difference of maps is the difference of their forms. -/
@[simp]
theorem graphForm_sub (C D : L →ₗ[ℝ] L') : ω.graphForm (C - D) = ω.graphForm C - ω.graphForm D :=
  LinearMap.ext₂ fun x y ↦ by simp

/-- The form of a scalar multiple of a map is the scalar multiple of its form. -/
@[simp]
theorem graphForm_smul (c : ℝ) (C : L →ₗ[ℝ] L') : ω.graphForm (c • C) = c • ω.graphForm C :=
  LinearMap.ext₂ fun x y ↦ by simp

/-- On `L + L'` with `L` and `L'` isotropic, `ω` only pairs `L` with `L'`:
`ω (x + y) (x' + y') = ω x y' - ω x' y`. -/
theorem apply_add_apply_add_eq_sub (hL : ω.IsIsotropic L) (hL' : ω.IsIsotropic L') (x x' : L)
    (y y' : L') : ω ((x : V) + y) ((x' : V) + y') = ω x y' - ω x' y := by
  have h₁ : ω x x' = 0 := isIsotropic_iff.1 hL _ x.property _ x'.property
  have h₂ : ω y y' = 0 := isIsotropic_iff.1 hL' _ y.property _ y'.property
  have h₃ : ω y x' = -ω x' y := (ω.neg_eq _ _).symm
  simp only [map_add, LinearMap.add_apply] at h₁ h₂ h₃ ⊢
  linear_combination h₁ + h₂ + h₃

/-- If the graph `{x + C x}` of a map `C : L → L'` between isotropic subspaces is isotropic, then
the form `(x, y) ↦ ω x (C y)` of `C` is symmetric. -/
theorem isSymm_graphForm_of_isIsotropic (hL : ω.IsIsotropic L) (hL' : ω.IsIsotropic L')
    {C : L →ₗ[ℝ] L'} (hC : ω.IsIsotropic (LinearMap.range (L.subtype + L'.subtype ∘ₗ C))) :
    (ω.graphForm C).IsSymm := by
  refine LinearMap.BilinForm.isSymm_def.2 fun x y ↦ ?_
  have h₀ : ω (x + C x) (y + C y) = 0 := isIsotropic_iff.1 hC _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  have h₁ : ω x y = 0 := isIsotropic_iff.1 hL _ x.property _ y.property
  have h₂ : ω (C x) (C y) = 0 := isIsotropic_iff.1 hL' _ (C x).property _ (C y).property
  have h₃ := ω.neg_eq (C x : V) y
  simp only [graphForm_apply, map_add, LinearMap.add_apply] at h₀ h₁ h₂ h₃ ⊢
  linarith

/-- The shear `v ↦ v + C (π v)` of `V = L ⊕ L'` along a linear map `C : L → L'`, for the projection
`π` onto `L` along `L'`. It sends `L` onto the graph of `C` (`map_graphShear`), and its inverse is
`v ↦ v - C (π v)`. -/
noncomputable def graphShear (h : IsCompl L L') (C : L →ₗ[ℝ] L') : V ≃ₗ[ℝ] V :=
  LinearEquiv.ofLinearMap (LinearMap.id + L'.subtype ∘ₗ C ∘ₗ L.projectionOnto L' h)
    (LinearMap.id - L'.subtype ∘ₗ C ∘ₗ L.projectionOnto L' h)
    (LinearMap.ext fun v ↦ by
      simp [Submodule.projectionOnto_apply_of_mem_right h (C _).property])
    (LinearMap.ext fun v ↦ by
      simp [Submodule.projectionOnto_apply_of_mem_right h (C _).property])

/-- The shear of `C` adds `C (π v)` to `v`. -/
@[simp]
theorem graphShear_apply (h : IsCompl L L') (C : L →ₗ[ℝ] L') (v : V) :
    graphShear h C v = v + C (L.projectionOnto L' h v) :=
  (rfl)

/-- The inverse of the shear of `C` subtracts `C (π v)` from `v`. -/
@[simp]
theorem graphShear_symm_apply (h : IsCompl L L') (C : L →ₗ[ℝ] L') (v : V) :
    (graphShear h C).symm v = v - C (L.projectionOnto L' h v) :=
  (rfl)

/-- The shear of a map `C : L → L'` into an isotropic subspace, with symmetric form, preserves
`ω`. -/
theorem isSymplectomorphism_graphShear (hL' : ω.IsIsotropic L') (h : IsCompl L L')
    {C : L →ₗ[ℝ] L'} (hC : (ω.graphForm C).IsSymm) : IsSymplectomorphism ω ω (graphShear h C) := by
  refine isSymplectomorphism_iff.2 fun u v ↦ ?_
  obtain ⟨x, y, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl h u
  obtain ⟨x', y', rfl, -⟩ := Submodule.existsUnique_add_of_isCompl h v
  -- Only the cross terms `ω x (C x') + ω (C x) x'` are new, and they cancel by symmetry.
  have h₁ := isIsotropic_iff.1 hL' _ y.property _ (C x').property
  have h₂ := isIsotropic_iff.1 hL' _ (C x).property _ y'.property
  have h₃ := isIsotropic_iff.1 hL' _ (C x).property _ (C x').property
  have h₄ := ω.neg_eq (C x : V) x'
  have h₅ := hC.eq x x'
  simp only [graphShear_apply, map_add, Submodule.projectionOnto_apply_left,
    Submodule.projectionOnto_apply_right, add_zero, map_zero, ZeroMemClass.coe_zero,
    graphForm_apply, LinearMap.add_apply] at h₁ h₂ h₃ h₄ h₅ ⊢
  linarith

/-- The shear of `C` sends `L` onto the graph of `C`. -/
theorem map_graphShear (h : IsCompl L L') (C : L →ₗ[ℝ] L') :
    L.map (graphShear h C).toLinearMap = LinearMap.range (L.subtype + L'.subtype ∘ₗ C) := by
  have hmap : L.map (graphShear h C).toLinearMap =
      LinearMap.range ((graphShear h C).toLinearMap ∘ₗ L.subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [hmap]
  congr 1
  ext x
  simp [Submodule.projectionOnto_apply_left h]

/-- For a Lagrangian subspace `L` with an isotropic complement `L'`, the graph `{x + C x | x ∈ L}`
of a linear map `C : L → L'` is Lagrangian exactly when the form `(x, y) ↦ ω x (C y)` of `C` is
symmetric. -/
theorem isLagrangian_range_iff_isSymm_graphForm (hL : ω.IsLagrangian L)
    (hL' : ω.IsIsotropic L') (h : IsCompl L L') (C : L →ₗ[ℝ] L') :
    ω.IsLagrangian (LinearMap.range (L.subtype + L'.subtype ∘ₗ C)) ↔ (ω.graphForm C).IsSymm :=
  ⟨fun hC ↦ isSymm_graphForm_of_isIsotropic hL.isIsotropic hL' hC.isIsotropic,
    fun hC ↦ by
      rwa [← map_graphShear h C, (isSymplectomorphism_graphShear hL' h hC).isLagrangian_map_iff]⟩

end TransverseGraph

end SymplecticForm

end TauCeti
