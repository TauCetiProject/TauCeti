/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Zhu.Algebra

/-!
# Functoriality of Zhu's algebra

A morphism `f` of the underlying vertex algebras of two vertex operator algebras that preserves
the gradings preserves Zhu's products, the circle products and the vacuum. It therefore induces
an algebra homomorphism `A(V) → A(W)`, `[u] ↦ [f u]`, compatible with identities and
composition. An equivalence of vertex algebras preserving the gradings induces an algebra
equivalence of Zhu's algebras, compatible with `Equiv.refl` and `Equiv.trans`; injectivity uses
that a bijective grading-preserving morphism maps `O(V)` onto `O(W)`.

No compatibility with the conformal vectors is required: Zhu's products and `O(V)` only involve
the fields, the vacuum and the gradings.

## Main definitions

* `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.map`: the algebra homomorphism induced by a
  grading-preserving morphism.
* `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.mapEquiv`: the algebra equivalence induced by a
  grading-preserving equivalence.

## Main results

* `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.map_id` and
  `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.map_comp`: functoriality.
* `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.map_surjective` and
  `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.map_injective`.
* `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.mapEquiv_refl` and
  `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.mapEquiv_trans`.

## References

* C. Dong, H. Li, G. Mason, *Vertex operator algebras and associative algebras*, J. Algebra 206
  (1998), arXiv:q-alg/9612010v1, §2 (the algebra `A_n(V) = V / O_n(V)`).
-/

public section

noncomputable section

namespace TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra

open FormalVertexAxioms

variable {K V W U : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
  {A : VertexOperatorAlgebraAxioms K V} {B : VertexOperatorAlgebraAxioms K W}
  {C : VertexOperatorAlgebraAxioms K U}

/-! ### Morphisms -/

/-- The algebra homomorphism `A(V) → A(W)`, `[u] ↦ [f u]`, induced by a morphism of the
underlying vertex algebras that preserves the gradings. -/
def map (f : A.Hom B.toFormalVertexAxioms)
    (hf : ∀ d u, u ∈ A.grading d → f u ∈ B.grading d) : A.ZhuAlgebra →ₐ[K] B.ZhuAlgebra :=
  lift A ((mk B).comp (f : V →ₗ[K] W))
    (fun u v ↦ by rw [LinearMap.comp_apply, Hom.coe_toLinearMap, f.map_zhuCircle hf, mk_zhuCircle])
    (fun u v ↦ by simp only [LinearMap.comp_apply, Hom.coe_toLinearMap, f.map_zhuStar hf,
      mk_zhuStar])
    (by rw [LinearMap.comp_apply, Hom.coe_toLinearMap, f.map_vacuum, mk_vacuum])

/-- The induced map sends the class `[u]` to `[f u]`. -/
@[simp]
theorem map_mk (f : A.Hom B.toFormalVertexAxioms)
    (hf : ∀ d u, u ∈ A.grading d → f u ∈ B.grading d) (u : V) :
    map f hf (mk A u) = mk B (f u) := by
  simp [map]

/-- The identity morphism induces the identity of Zhu's algebra. -/
@[simp]
theorem map_id :
    map (Hom.id A.toFormalVertexAxioms) (fun _ _ hu ↦ by rwa [Hom.id_apply]) = AlgHom.id K _ :=
  algHom_ext fun u ↦ by simp

/-- The map induced by a composite is the composite of the induced maps. -/
theorem map_comp (g : B.Hom C.toFormalVertexAxioms) (f : A.Hom B.toFormalVertexAxioms)
    (hg : ∀ d u, u ∈ B.grading d → g u ∈ C.grading d)
    (hf : ∀ d u, u ∈ A.grading d → f u ∈ B.grading d) :
    map (g.comp f) (fun d u hu ↦ by rw [Hom.comp_apply]; exact hg d _ (hf d u hu)) =
      (map g hg).comp (map f hf) :=
  algHom_ext fun u ↦ by simp [Hom.comp_apply]

/-- The induced map is surjective when the morphism is. -/
theorem map_surjective {f : A.Hom B.toFormalVertexAxioms}
    (hf : ∀ d u, u ∈ A.grading d → f u ∈ B.grading d) (hs : Function.Surjective f) :
    Function.Surjective (map f hf) := by
  intro x
  obtain ⟨w, rfl⟩ := mk_surjective x
  obtain ⟨u, rfl⟩ := hs w
  exact ⟨mk A u, map_mk f hf u⟩

/-- The induced map is injective when the morphism is bijective: `f` maps `O(V)` onto `O(W)`. -/
theorem map_injective {f : A.Hom B.toFormalVertexAxioms}
    (hf : ∀ d u, u ∈ A.grading d → f u ∈ B.grading d) (hb : Function.Bijective f) :
    Function.Injective (map f hf) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨u, rfl⟩ := mk_surjective x
  rw [map_mk, mk_eq_zero_iff, ← f.map_zhuCircleSpan_of_surjective hf hb.2] at hx
  obtain ⟨v, hv, hvu⟩ := hx
  rw [Hom.coe_toLinearMap] at hvu
  rwa [mk_eq_zero_iff, ← hb.1 hvu]

/-! ### Equivalences -/

/-- The algebra equivalence `A(V) ≃ A(W)`, `[u] ↦ [e u]`, induced by an equivalence of the
underlying vertex algebras that preserves the gradings. -/
def mapEquiv (e : A.Equiv B.toFormalVertexAxioms)
    (he : ∀ d u, u ∈ A.grading d → e u ∈ B.grading d) : A.ZhuAlgebra ≃ₐ[K] B.ZhuAlgebra :=
  have he₀ : ∀ d u, u ∈ A.grading d → e.toHom u ∈ B.grading d := fun d u hu ↦ by
    rw [FormalVertexAxioms.Equiv.coe_toHom]
    exact he d u hu
  have hb : Function.Bijective e.toHom := by
    rw [FormalVertexAxioms.Equiv.coe_toHom]
    exact EquivLike.bijective e
  AlgEquiv.ofBijective (map e.toHom he₀) ⟨map_injective he₀ hb, map_surjective he₀ hb.2⟩

/-- The induced equivalence sends the class `[u]` to `[e u]`. -/
@[simp]
theorem mapEquiv_mk (e : A.Equiv B.toFormalVertexAxioms)
    (he : ∀ d u, u ∈ A.grading d → e u ∈ B.grading d) (u : V) :
    mapEquiv e he (mk A u) = mk B (e u) :=
  -- `AlgEquiv.ofBijective` applies the underlying map `map e.toHom`
  (map_mk _ _ u).trans (by rw [FormalVertexAxioms.Equiv.coe_toHom])

/-- The identity equivalence induces the identity. -/
@[simp]
theorem mapEquiv_refl :
    mapEquiv (FormalVertexAxioms.Equiv.refl A.toFormalVertexAxioms) (fun _ _ hu ↦ by
      rwa [FormalVertexAxioms.Equiv.refl_apply]) = AlgEquiv.refl :=
  AlgEquiv.ext fun x ↦ by
    induction x using induction_on with | h u => simp

/-- The equivalence induced by a composite is the composite of the induced equivalences. -/
theorem mapEquiv_trans (e : A.Equiv B.toFormalVertexAxioms) (e' : B.Equiv C.toFormalVertexAxioms)
    (he : ∀ d u, u ∈ A.grading d → e u ∈ B.grading d)
    (he' : ∀ d u, u ∈ B.grading d → e' u ∈ C.grading d) :
    mapEquiv (e.trans e') (fun d u hu ↦ by
        rw [FormalVertexAxioms.Equiv.trans_apply]
        exact he' d _ (he d u hu)) =
      (mapEquiv e he).trans (mapEquiv e' he') :=
  AlgEquiv.ext fun x ↦ by
    induction x using induction_on with | h u => simp [FormalVertexAxioms.Equiv.trans_apply]

end TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra
