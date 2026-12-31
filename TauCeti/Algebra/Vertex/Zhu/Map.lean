/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Zhu.Algebra

/-!
# Functoriality of Zhu's algebra

Let `f : V → W` be a morphism of vertex operator algebras that maps each weight space `V_d` into
`W_d`. It preserves Zhu's products `*` and `∘` (`TauCeti.FormalVertexAxioms.Hom.map_zhuStar`),
so it maps `O(V)` into `O(W)` and descends to an algebra homomorphism `A(V) → A(W)`,
`[u] ↦ [f u]`. This assignment preserves identities and composition, sends the conformal class to
the conformal class when `f` preserves conformal vectors, and is surjective when `f` is.

A surjective linear map sending each `V_d` into `W_d` maps `V_d` onto `W_d`: the images span `W`
and the weight spaces of `W` are independent. In particular the inverse of a grading-preserving
isomorphism `e : V ≃ W` again preserves gradings, and `e` induces an algebra equivalence
`A(V) ≃ₐ A(W)`, `[u] ↦ [e u]`, compatible with identities, inverses and composition.

No sign condition on the weights is used: negative weights are allowed throughout.

## Main definitions

* `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.map`: the algebra homomorphism `A(V) → A(W)`
  induced by a grading-preserving morphism.
* `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.mapAlgEquiv`: the algebra equivalence
  `A(V) ≃ₐ A(W)` induced by a grading-preserving isomorphism.

## Main results

* `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.map_mk`: `[u] ↦ [f u]`.
* `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.map_id` and
  `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.map_comp`: functoriality.
* `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.map_mk_conformalVector`: the conformal class is
  preserved.
* `TauCeti.VertexOperatorAlgebraAxioms.map_grading_eq_of_surjective`: a surjective
  grading-preserving linear map sends `V_d` onto `W_d`.
* `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.mapAlgEquiv_symm` and
  `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.mapAlgEquiv_trans`: compatibility of the
  equivalence with inverses and composition.

## References

* Y. Zhu, *Modular invariance of characters of vertex operator algebras*, J. Amer. Math. Soc. 9
  (1996), 237–302, §2.1.
* I. B. Frenkel, Y. Zhu, *Vertex operator algebras associated to representations of affine and
  Virasoro algebras*, Duke Math. J. 66 (1992), 123–168, §1.
-/

public section

noncomputable section

namespace TauCeti.VertexOperatorAlgebraAxioms

variable {K V W U : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
  {A : VertexOperatorAlgebraAxioms K V} {B : VertexOperatorAlgebraAxioms K W}
  {C : VertexOperatorAlgebraAxioms K U}

/-! ### Grading-preserving surjections -/

/-- A surjective linear map sending each weight space `V_d` into `W_d` maps `V_d` onto `W_d`. -/
theorem map_grading_eq_of_surjective {f : V →ₗ[K] W}
    (hf : ∀ d u, u ∈ A.grading d → f u ∈ B.grading d) (hs : Function.Surjective f) (d : ℤ) :
    (A.grading d).map f = B.grading d := by
  have htop : ⨆ d, (A.grading d).map f = ⊤ := by
    rw [← Submodule.map_iSup, A.isInternal_grading.submodule_iSup_eq_top, Submodule.map_top,
      LinearMap.range_eq_top.2 hs]
  exact congrFun ((B.isInternal_grading.submodule_iSupIndep.le_iff_eq_of_iSup_eq_top htop).mp
    fun d ↦ Submodule.map_le_iff_le_comap.2 fun u hu ↦ hf d u hu) d

/-- The inverse of a linear equivalence sending each weight space `V_d` into `W_d` sends `W_d`
into `V_d`. -/
theorem symm_apply_mem_grading {e : V ≃ₗ[K] W}
    (he : ∀ d u, u ∈ A.grading d → e u ∈ B.grading d) {d : ℤ} {w : W} (hw : w ∈ B.grading d) :
    e.symm w ∈ A.grading d := by
  rw [← map_grading_eq_of_surjective (f := (e : V →ₗ[K] W)) he e.surjective d] at hw
  obtain ⟨u, hu, rfl⟩ := hw
  simpa using hu

namespace ZhuAlgebra

/-! ### The induced algebra homomorphism -/

/-- The algebra homomorphism `A(V) → A(W)`, `[u] ↦ [f u]`, induced by a morphism of vertex
operator algebras sending each weight space `V_d` into `W_d`. -/
def map (f : A.Hom B.toFormalVertexAxioms) (hf : ∀ d u, u ∈ A.grading d → f u ∈ B.grading d) :
    A.ZhuAlgebra →ₐ[K] B.ZhuAlgebra :=
  lift A (mk B ∘ₗ (f : V →ₗ[K] W))
    (fun u v ↦ by simp [f.map_zhuCircle hf])
    (fun u v ↦ by simp [f.map_zhuStar hf])
    (by simp)

/-- The induced homomorphism sends the class of `u` to the class of `f u`. -/
@[simp]
theorem map_mk (f : A.Hom B.toFormalVertexAxioms)
    (hf : ∀ d u, u ∈ A.grading d → f u ∈ B.grading d) (u : V) :
    map f hf (mk A u) = mk B (f u) := by
  simp [map]

/-- The identity morphism induces the identity of `A(V)`. -/
@[simp]
theorem map_id
    (h : ∀ d u, u ∈ A.grading d → FormalVertexAxioms.Hom.id A.toFormalVertexAxioms u ∈
      A.grading d) :
    map (FormalVertexAxioms.Hom.id A.toFormalVertexAxioms) h = AlgHom.id K A.ZhuAlgebra := by
  ext u
  simp

/-- The homomorphism induced by a composite is the composite of the induced homomorphisms. -/
theorem map_comp (g : B.Hom C.toFormalVertexAxioms)
    (hg : ∀ d u, u ∈ B.grading d → g u ∈ C.grading d) (f : A.Hom B.toFormalVertexAxioms)
    (hf : ∀ d u, u ∈ A.grading d → f u ∈ B.grading d)
    (hgf : ∀ d u, u ∈ A.grading d → g.comp f u ∈ C.grading d) :
    map (g.comp f) hgf = (map g hg).comp (map f hf) := by
  ext u
  simp

/-- A morphism preserving the conformal vectors sends the conformal class of `A(V)` to that of
`A(W)`. -/
theorem map_mk_conformalVector (f : A.Hom B.toFormalVertexAxioms)
    (hf : ∀ d u, u ∈ A.grading d → f u ∈ B.grading d)
    (hω : f A.conformalVector = B.conformalVector) :
    map f hf (mk A A.conformalVector) = mk B B.conformalVector := by
  rw [map_mk, hω]

/-- A surjective morphism induces a surjection of Zhu's algebras. -/
theorem map_surjective (f : A.Hom B.toFormalVertexAxioms)
    (hf : ∀ d u, u ∈ A.grading d → f u ∈ B.grading d) (hs : Function.Surjective f) :
    Function.Surjective (map f hf) := by
  intro y
  induction y using induction_on with | h w =>
  obtain ⟨u, rfl⟩ := hs w
  exact ⟨mk A u, map_mk f hf u⟩

/-! ### The induced algebra equivalence -/

/-- The algebra equivalence `A(V) ≃ₐ A(W)`, `[u] ↦ [e u]`, induced by an isomorphism of vertex
operator algebras sending each weight space `V_d` into `W_d`. -/
def mapAlgEquiv (e : A.Equiv B.toFormalVertexAxioms)
    (he : ∀ d u, u ∈ A.grading d → e u ∈ B.grading d) : A.ZhuAlgebra ≃ₐ[K] B.ZhuAlgebra :=
  AlgEquiv.ofAlgHom (map e.toHom fun d u hu ↦ by simpa using he d u hu)
    (map e.symm.toHom fun d w hw ↦ by
      simpa [← FormalVertexAxioms.Equiv.toLinearEquiv_symm] using
        symm_apply_mem_grading (e := e.toLinearEquiv) (by simpa using he) hw)
    (by ext; simp) (by ext; simp)

/-- The induced equivalence sends the class of `u` to the class of `e u`. -/
@[simp]
theorem mapAlgEquiv_mk (e : A.Equiv B.toFormalVertexAxioms)
    (he : ∀ d u, u ∈ A.grading d → e u ∈ B.grading d) (u : V) :
    mapAlgEquiv e he (mk A u) = mk B (e u) := by
  simp [mapAlgEquiv]

/-- The inverse of the induced equivalence sends the class of `w` to the class of `e⁻¹ w`. -/
@[simp]
theorem mapAlgEquiv_symm_mk (e : A.Equiv B.toFormalVertexAxioms)
    (he : ∀ d u, u ∈ A.grading d → e u ∈ B.grading d) (w : W) :
    (mapAlgEquiv e he).symm (mk B w) = mk A (e.symm w) := by
  rw [AlgEquiv.symm_apply_eq, mapAlgEquiv_mk, FormalVertexAxioms.Equiv.apply_symm_apply]

/-- The induced equivalence, as a homomorphism, is the homomorphism induced by `e`. -/
theorem toAlgHom_mapAlgEquiv (e : A.Equiv B.toFormalVertexAxioms)
    (he : ∀ d u, u ∈ A.grading d → e u ∈ B.grading d)
    (h : ∀ d u, u ∈ A.grading d → e.toHom u ∈ B.grading d) :
    (mapAlgEquiv e he : A.ZhuAlgebra →ₐ[K] B.ZhuAlgebra) = map e.toHom h := by
  ext u
  simp

/-- The identity isomorphism induces the identity of `A(V)`. -/
@[simp]
theorem mapAlgEquiv_refl
    (h : ∀ d u, u ∈ A.grading d → FormalVertexAxioms.Equiv.refl A.toFormalVertexAxioms u ∈
      A.grading d) :
    mapAlgEquiv (FormalVertexAxioms.Equiv.refl A.toFormalVertexAxioms) h = AlgEquiv.refl := by
  ext u
  simp

/-- The inverse of the induced equivalence is induced by the inverse isomorphism. -/
theorem mapAlgEquiv_symm (e : A.Equiv B.toFormalVertexAxioms)
    (he : ∀ d u, u ∈ A.grading d → e u ∈ B.grading d)
    (he' : ∀ d w, w ∈ B.grading d → e.symm w ∈ A.grading d) :
    (mapAlgEquiv e he).symm = mapAlgEquiv e.symm he' := by
  ext w
  simp

/-- The equivalence induced by a composite is the composite of the induced equivalences. -/
theorem mapAlgEquiv_trans (e : A.Equiv B.toFormalVertexAxioms)
    (he : ∀ d u, u ∈ A.grading d → e u ∈ B.grading d) (e' : B.Equiv C.toFormalVertexAxioms)
    (he' : ∀ d u, u ∈ B.grading d → e' u ∈ C.grading d)
    (hee' : ∀ d u, u ∈ A.grading d → e.trans e' u ∈ C.grading d) :
    mapAlgEquiv (e.trans e') hee' = (mapAlgEquiv e he).trans (mapAlgEquiv e' he') := by
  ext u
  simp

end ZhuAlgebra

end TauCeti.VertexOperatorAlgebraAxioms
