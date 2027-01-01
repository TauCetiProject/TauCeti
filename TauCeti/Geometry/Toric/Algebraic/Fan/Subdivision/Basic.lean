/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.Fan.Product.Basic
public import TauCeti.Geometry.Toric.Algebraic.Fan.Ray

/-!
# Subdivisions of finite toric fans

A fan `Φ` subdivides a fan `Ψ` when they have the same support and every cone of `Φ` is
contained in a cone of `Ψ`. Every cone of `Ψ` is then covered by the cones of `Φ` which it
contains. This derived conewise form is needed to control affine cone charts and to apply support
criteria for toric maps.

A subdivision has the same support as the original fan and induces a fan morphism whose lattice
and real-linear maps are identities. Subdivisions are reflexive and transitive, and products of
subdivisions are subdivisions.

## Main declarations

* `TauCeti.Toric.Fan.IsSubdivision`: the conewise subdivision relation on finite fans.
* `TauCeti.Toric.Fan.IsSubdivision.support_eq`: a subdivision and the original fan have the same
  support.
* `TauCeti.Toric.Fan.IsSubdivision.toFanHom`: the fan morphism induced by a subdivision.
  `TauCeti.Toric.Fan.IsSubdivision.le_leastCone` and
  `TauCeti.Toric.Fan.IsSubdivision.leastCone_eq_self`: a subdividing cone lies in its least original
  cone, with equality when it is itself an original cone.
* `TauCeti.Toric.Fan.IsSubdivision.refl` and `TauCeti.Toric.Fan.IsSubdivision.trans`: subdivision
  is a preorder relation.
* `TauCeti.Toric.Fan.IsSubdivision.ray_mem_cones`,
  `TauCeti.Toric.Fan.IsSubdivision.rayEmbedding`,
  `TauCeti.Toric.Fan.IsSubdivision.rayEmbedding_refl`,
  `TauCeti.Toric.Fan.IsSubdivision.rayEmbedding_trans`, and
  `TauCeti.Toric.Fan.IsSubdivision.card_ray_le`: every ray of the original fan belongs to a
  subdividing fan, giving a canonical embedding of rays compatible with identity and composition.
* `TauCeti.Toric.Fan.IsSubdivision.prod`: products preserve subdivisions.
* `TauCeti.Toric.Fan.isSubdivision_ofCone_iff`: the subdivisions of the fan of faces of a toric cone
  are the fans whose support is this cone.

## References

The definition is the standard one in §1.4 of W. Fulton, *Introduction to Toric
Varieties*, and §3.3 of D. Cox, J. Little and H. Schenck, *Toric Varieties*.
-/

public section

namespace TauCeti.Toric

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

namespace Fan

/-- A fan `Φ` is a *subdivision* of a fan `Ψ` if both fans have the same support and every
cone of `Φ` lies in a cone of `Ψ`. -/
structure IsSubdivision (Φ Ψ : Fan i) : Prop where
  /-- Every cone of the subdividing fan lies in a cone of the original fan. -/
  exists_cone_le : ∀ ⦃σ⦄, σ ∈ Φ.cones → ∃ τ ∈ Ψ.cones, σ ≤ τ
  /-- The subdividing fan has the same support as the original fan. -/
  support_eq : Φ.support = Ψ.support

namespace IsSubdivision

variable {Φ Ψ Ω : Fan i} {σ τ : PointedCone ℝ V}

/-- Every point of an original cone lies in a subdividing cone contained in it. -/
theorem exists_mem_cone (h : Φ.IsSubdivision Ψ) (hτ : τ ∈ Ψ.cones) {x : V} (hx : x ∈ τ) :
    ∃ σ ∈ Φ.cones, σ ≤ τ ∧ x ∈ σ := by
  have hxΦ : x ∈ Φ.support := h.support_eq.symm ▸ Ψ.subset_support hτ hx
  obtain ⟨σ, hσ, hxσ⟩ := Φ.mem_support.1 hxΦ
  obtain ⟨υ, hυ, hσυ⟩ := h.exists_cone_le hσ
  have hface : (σ ⊓ τ).IsFaceOf σ := by
    have hinter := (Ψ.inf_isFaceOf_right hτ hυ).inf (PointedCone.IsFaceOf.refl σ)
    simpa only [inf_assoc, inf_comm, inf_left_comm, inf_eq_left.mpr hσυ] using hinter
  exact ⟨σ ⊓ τ, Φ.mem_of_isFaceOf hσ hface, inf_le_right, ⟨hxσ, hx⟩⟩

/-- Membership in a cone of the original fan is equivalent to membership in some subdividing
cone contained in it. -/
theorem mem_iff_exists (h : Φ.IsSubdivision Ψ) (hτ : τ ∈ Ψ.cones) {x : V} :
    x ∈ τ ↔ ∃ σ ∈ Φ.cones, σ ≤ τ ∧ x ∈ σ := by
  constructor
  · exact h.exists_mem_cone hτ
  · rintro ⟨σ, _, hστ, hx⟩
    exact hστ hx

/-- A subdivision is complete exactly when the original fan is complete. -/
theorem isComplete_iff (h : Φ.IsSubdivision Ψ) : Φ.IsComplete ↔ Ψ.IsComplete := by
  constructor
  · intro hΦ
    apply Ψ.isComplete_iff.2
    intro x
    obtain ⟨σ, hσ, hxσ⟩ := Φ.isComplete_iff.1 hΦ x
    obtain ⟨τ, hτ, hστ⟩ := h.exists_cone_le hσ
    exact ⟨τ, hτ, hστ hxσ⟩
  · intro hΨ
    apply Φ.isComplete_iff.2
    intro x
    obtain ⟨τ, hτ, hxτ⟩ := Ψ.isComplete_iff.1 hΨ x
    obtain ⟨σ, hσ, _, hxσ⟩ := h.exists_mem_cone hτ hxτ
    exact ⟨σ, hσ, hxσ⟩

/-- A subdivision induces the fan morphism which is the identity on the ambient lattice. -/
noncomputable def toFanHom (h : Φ.IsSubdivision Ψ) : FanHom Φ Ψ :=
  FanHom.ofLatticeMap Φ Ψ (AddMonoidHom.id N) fun σ hσ ↦ by
    obtain ⟨τ, hτ, hστ⟩ := h.exists_cone_le hσ
    rw [Φ.lattice.extend_id, PointedCone.map_id]
    exact ⟨τ, hτ, hστ⟩

/-- The integral map induced by a subdivision is the identity. -/
@[simp]
theorem toFanHom_latticeMap (h : Φ.IsSubdivision Ψ) :
    h.toFanHom.latticeMap = AddMonoidHom.id N := by
  rw [toFanHom, FanHom.ofLatticeMap_latticeMap]

/-- The real-linear map induced by a subdivision is the identity. -/
@[simp]
theorem toFanHom_realMap (h : Φ.IsSubdivision Ψ) : h.toFanHom.realMap = LinearMap.id :=
  by rw [toFanHom, FanHom.ofLatticeMap_realMap, Φ.lattice.extend_id]

/-- A cone of a subdivision lies in its least cone of the original fan. -/
theorem le_leastCone (h : Φ.IsSubdivision Ψ) (hσ : σ ∈ Φ.cones) :
    σ ≤ h.toFanHom.leastCone hσ := by
  simpa using h.toFanHom.map_le_leastCone hσ

/-- A cone of a subdivision which is also a cone of the original fan is its own least cone. -/
theorem leastCone_eq_self (h : Φ.IsSubdivision Ψ) (hσ : σ ∈ Φ.cones) (hσΨ : σ ∈ Ψ.cones) :
    h.toFanHom.leastCone hσ = σ :=
  (h.toFanHom.leastCone_le hσ hσΨ (by rw [toFanHom_realMap, PointedCone.map_id])).antisymm
    (h.le_leastCone hσ)

/-- Every fan is a subdivision of itself. -/
protected theorem refl (Φ : Fan i) : Φ.IsSubdivision Φ where
  exists_cone_le _ hσ := ⟨_, hσ, le_rfl⟩
  support_eq := rfl

/-- Subdivision is transitive. -/
theorem trans (hΦΨ : Φ.IsSubdivision Ψ) (hΨΩ : Ψ.IsSubdivision Ω) :
    Φ.IsSubdivision Ω where
  exists_cone_le _ hσ := by
    obtain ⟨τ, hτ, hστ⟩ := hΦΨ.exists_cone_le hσ
    obtain ⟨υ, hυ, hτυ⟩ := hΨΩ.exists_cone_le hτ
    exact ⟨υ, hυ, hστ.trans hτυ⟩
  support_eq := hΦΨ.support_eq.trans hΨΩ.support_eq

/-- The identity morphism is the morphism induced by the reflexive subdivision. -/
@[simp]
theorem toFanHom_refl (Φ : Fan i) : (IsSubdivision.refl Φ).toFanHom = FanHom.id Φ :=
  FanHom.ext (by simp)

/-- The fan morphism of a composite subdivision is the composite of the induced morphisms.

This is not a `simp` lemma: the intermediate fan `Ψ` occurs only in the hypotheses, so the
left-hand side never determines it. Use `toFanHom_latticeMap` to simplify the underlying maps. -/
theorem toFanHom_trans (hΦΨ : Φ.IsSubdivision Ψ) (hΨΩ : Ψ.IsSubdivision Ω) :
    (hΦΨ.trans hΨΩ).toFanHom = hΨΩ.toFanHom.comp hΦΨ.toFanHom :=
  FanHom.ext (by simp)

/-! ### Rays of a subdivision -/

/-- Every ray of a fan belongs to any fan that subdivides it. -/
theorem ray_mem_cones (h : Φ.IsSubdivision Ψ) (ρ : Ψ.Ray) : ρ.toCone.val ∈ Φ.cones := by
  obtain ⟨σ, hσ, hle, hmem⟩ := h.exists_mem_cone ρ.toCone.property ρ.primitiveGenerator_mem
  exact hle.antisymm ((ρ.primitiveGenerator_mem_iff σ).1 hmem) ▸ hσ

/-- The canonical embedding from the rays of a fan into the rays of any fan that subdivides it. -/
def rayEmbedding (h : Φ.IsSubdivision Ψ) : Ψ.Ray ↪ Φ.Ray where
  toFun ρ := ⟨⟨ρ.toCone.val, h.ray_mem_cones ρ⟩, ρ.finrank_span⟩
  inj' ρ₁ ρ₂ hρ := by
    ext1
    exact Subtype.ext (congrArg (fun ρ : Φ.Ray ↦ ρ.toCone.val) hρ)

/-- The cone underlying the embedded ray is the original ray cone. -/
@[simp]
theorem toCone_rayEmbedding (h : Φ.IsSubdivision Ψ) (ρ : Ψ.Ray) :
    (h.rayEmbedding ρ).toCone.val = ρ.toCone.val := (rfl)

/-- Embedding a ray into a subdividing fan preserves its primitive generator. -/
@[simp]
theorem primitiveGenerator_rayEmbedding (h : Φ.IsSubdivision Ψ) (ρ : Ψ.Ray) :
    (h.rayEmbedding ρ).primitiveGenerator = ρ.primitiveGenerator := by
  rw [Fan.Ray.primitiveGenerator_eq_iff, toCone_rayEmbedding]
  exact ⟨ρ.primitiveGenerator_mem, ρ.primitiveGenerator_isPrimitive⟩

/-- The ray embedding of the reflexive subdivision is the identity embedding. -/
@[simp]
theorem rayEmbedding_refl (Φ : Fan i) :
    (IsSubdivision.refl Φ).rayEmbedding = Function.Embedding.refl Φ.Ray := by
  ext ρ
  rfl

/-- The ray embedding of a composite subdivision is the composite of the ray embeddings.

This is not a `simp` lemma: the intermediate fan `Ψ` occurs only in the hypotheses, so the
left-hand side never determines it. Use `toCone_rayEmbedding` to simplify the underlying cones. -/
theorem rayEmbedding_trans (hΦΨ : Φ.IsSubdivision Ψ) (hΨΩ : Ψ.IsSubdivision Ω) :
    (hΦΨ.trans hΨΩ).rayEmbedding = hΨΩ.rayEmbedding.trans hΦΨ.rayEmbedding := by
  ext ρ
  rfl

/-- A subdividing fan has at least as many rays as the original fan. -/
theorem card_ray_le (h : Φ.IsSubdivision Ψ) : Nat.card Ψ.Ray ≤ Nat.card Φ.Ray :=
  Nat.card_le_card_of_injective h.rayEmbedding h.rayEmbedding.injective

section Prod

variable {N' V' : Type*} [AddCommGroup N'] [AddCommGroup V'] [Module ℝ V'] {i' : N' →+ V'}
  {Φ' Ψ' : Fan i'}

/-- The product of two subdivisions is a subdivision of the product fan. -/
theorem prod (h : Φ.IsSubdivision Ψ) (h' : Φ'.IsSubdivision Ψ') :
    (Φ.prod Φ').IsSubdivision (Ψ.prod Ψ') where
  exists_cone_le _ hξ := by
    obtain ⟨σ, hσ, σ', hσ', rfl⟩ := (Φ.mem_prod_cones Φ').1 hξ
    obtain ⟨τ, hτ, hστ⟩ := h.exists_cone_le hσ
    obtain ⟨τ', hτ', hστ'⟩ := h'.exists_cone_le hσ'
    exact ⟨τ.prod τ', (Ψ.mem_prod_cones Ψ').2 ⟨τ, hτ, τ', hτ', rfl⟩,
      fun _ hx ↦ ⟨hστ hx.1, hστ' hx.2⟩⟩
  support_eq := by
    rw [Fan.support_prod, Fan.support_prod, h.support_eq, h'.support_eq]

/-- The fan morphism of a product subdivision is the product of the induced morphisms. -/
@[simp]
theorem toFanHom_prod (h : Φ.IsSubdivision Ψ) (h' : Φ'.IsSubdivision Ψ') :
    (h.prod h').toFanHom = h.toFanHom.prodMap h'.toFanHom := by
  apply FanHom.ext
  simp only [toFanHom_latticeMap, FanHom.prodMap_latticeMap]
  ext x <;> rfl

end Prod

end IsSubdivision

/-- A fan subdivides the fan of faces of a toric cone if and only if its support is this cone. -/
@[simp]
theorem isSubdivision_ofCone_iff {Φ : Fan i} {σ : PointedCone ℝ V} (hi : IsIntegralLattice i)
    (hσ : IsToricCone i σ) : Φ.IsSubdivision (ofCone hi hσ) ↔ Φ.support = σ := by
  refine ⟨fun h ↦ h.support_eq.trans (support_ofCone hi hσ),
    fun h ↦ ⟨fun τ hτ ↦ ?_, h.trans (support_ofCone hi hσ).symm⟩⟩
  exact ⟨σ, (mem_ofCone_cones hi hσ).2 (.refl σ), (Φ.subset_support hτ).trans h.le⟩

end Fan

end TauCeti.Toric
