/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.LinearPMap.Conj

/-!
# Transporting a partial linear map along linear equivalences

For a partial linear map `T : E →ₗ.[R] F` and linear equivalences `a : E ≃ₗ[R] E'` and
`c : F ≃ₗ[R] F'`, the transport `T.arrowCongr a c` is the partial linear map `c T a⁻¹` from `E'` to
`F'`: its domain is the image `a (dom T)` and it sends `a x` to `c (T x)`. This is the partial-map
counterpart of Mathlib's `LinearEquiv.arrowCongr`, and conjugation `LinearPMap.conj` is the case
`a = c` (`LinearPMap.arrowCongr_self`). It is the form in which an operator between two spaces is
read in other models of its source and target, for instance an operator on completed tensor
products of `L²` spaces read on `L²` sections of external tensor products.

Its graph is the image of the graph of `T` under `a × c`, so the transport is functorial in `a` and
`c`, preserves the extension order and carries the kernel of `T` to its image under `a`.

## Main definitions

* `LinearPMap.arrowCongr T a c`: the transport `c T a⁻¹` of a partial linear map.

## Main results

* `LinearPMap.mem_arrowCongr_domain_iff` and `LinearPMap.arrowCongr_apply`: the domain and the
  action.
* `LinearPMap.mem_graph_arrowCongr_iff`: a pair lies on the graph of the transport exactly when its
  image under `a⁻¹ × c⁻¹` lies on the graph of `T`.
* `LinearPMap.arrowCongr_arrowCongr` and `LinearPMap.arrowCongr_arrowCongr_symm`: functoriality.
* `LinearPMap.arrowCongr_le_arrowCongr_iff`: the transport preserves and reflects extensions.
* `LinearPMap.ker_arrowCongr`: the kernel of the transport is the image of the kernel under `a`.
-/

public section

namespace LinearPMap

variable {R E F E' F' E'' F'' : Type*} [Ring R] [AddCommGroup E] [Module R E] [AddCommGroup F]
  [Module R F] [AddCommGroup E'] [Module R E'] [AddCommGroup F'] [Module R F'] [AddCommGroup E'']
  [Module R E''] [AddCommGroup F''] [Module R F'']

/-- The transport `c T a⁻¹` of a partial linear map `T : E →ₗ.[R] F` along linear equivalences
`a : E ≃ₗ[R] E'` and `c : F ≃ₗ[R] F'`: the partial linear map from `E'` to `F'` with domain
`a (dom T)` sending `a x` to `c (T x)`. -/
def arrowCongr (T : E →ₗ.[R] F) (a : E ≃ₗ[R] E') (c : F ≃ₗ[R] F') : E' →ₗ.[R] F' where
  domain := T.domain.map (a : E →ₗ[R] E')
  toFun := (c : F →ₗ[R] F') ∘ₗ T.toFun ∘ₗ ((a.submoduleMap T.domain).symm : _ →ₗ[R] T.domain)

variable {T T' : E →ₗ.[R] F} {a : E ≃ₗ[R] E'} {c : F ≃ₗ[R] F'}

/-- The domain of the transport is the image of the domain under `a`. -/
theorem arrowCongr_domain (T : E →ₗ.[R] F) (a : E ≃ₗ[R] E') (c : F ≃ₗ[R] F') :
    (T.arrowCongr a c).domain = T.domain.map (a : E →ₗ[R] E') :=
  (rfl)

/-- A vector lies in the domain of `c T a⁻¹` exactly when its preimage under `a` lies in the domain
of `T`. -/
@[simp]
theorem mem_arrowCongr_domain_iff {x : E'} :
    x ∈ (T.arrowCongr a c).domain ↔ a.symm x ∈ T.domain := by
  rw [arrowCongr_domain, Submodule.mem_map_equiv]

/-- The transport acts as `x ↦ c (T (a⁻¹ x))`. -/
@[simp]
theorem arrowCongr_apply (x : (T.arrowCongr a c).domain) :
    T.arrowCongr a c x = c (T ⟨a.symm x, mem_arrowCongr_domain_iff.1 x.property⟩) :=
  (rfl)

/-- A pair lies on the graph of `c T a⁻¹` exactly when its image under `a⁻¹ × c⁻¹` lies on the
graph of `T`. -/
theorem mem_graph_arrowCongr_iff {p : E' × F'} :
    p ∈ (T.arrowCongr a c).graph ↔ (a.symm p.1, c.symm p.2) ∈ T.graph := by
  simp only [mem_graph_iff, Subtype.exists, mem_arrowCongr_domain_iff, arrowCongr_apply,
    exists_and_left, exists_eq_left]
  exact exists_congr fun _ ↦ c.eq_symm_apply.symm

/-- The graph of `c T a⁻¹` is the preimage of the graph of `T` under `a⁻¹ × c⁻¹`. -/
theorem graph_arrowCongr (T : E →ₗ.[R] F) (a : E ≃ₗ[R] E') (c : F ≃ₗ[R] F') :
    (T.arrowCongr a c).graph =
      T.graph.comap ((a.symm : E' →ₗ[R] E).prodMap (c.symm : F' →ₗ[R] F)) := by
  ext p
  exact mem_graph_arrowCongr_iff

/-- Conjugation is transport along the same equivalence on both sides. -/
theorem arrowCongr_self (A : E →ₗ.[R] E) (e : E ≃ₗ[R] E') : A.arrowCongr e e = A.conj e :=
  eq_of_eq_graph <| by ext p; rw [mem_graph_arrowCongr_iff, mem_graph_conj_iff]

/-- Transporting along the identities does nothing. -/
@[simp]
theorem arrowCongr_refl (T : E →ₗ.[R] F) :
    T.arrowCongr (LinearEquiv.refl R E) (LinearEquiv.refl R F) = T :=
  eq_of_eq_graph <| by ext p; rw [mem_graph_arrowCongr_iff]; simp

/-- Transporting along composites is transporting successively. -/
theorem arrowCongr_arrowCongr (T : E →ₗ.[R] F) (a : E ≃ₗ[R] E') (c : F ≃ₗ[R] F')
    (a' : E' ≃ₗ[R] E'') (c' : F' ≃ₗ[R] F'') :
    (T.arrowCongr a c).arrowCongr a' c' = T.arrowCongr (a.trans a') (c.trans c') :=
  eq_of_eq_graph <| by
    ext p
    rw [mem_graph_arrowCongr_iff, mem_graph_arrowCongr_iff, mem_graph_arrowCongr_iff]
    simp

/-- Transporting along `a`, `c` and then along `a⁻¹`, `c⁻¹` recovers the original partial map. -/
@[simp]
theorem arrowCongr_arrowCongr_symm (T : E →ₗ.[R] F) (a : E ≃ₗ[R] E') (c : F ≃ₗ[R] F') :
    (T.arrowCongr a c).arrowCongr a.symm c.symm = T := by
  rw [arrowCongr_arrowCongr, LinearEquiv.self_trans_symm, LinearEquiv.self_trans_symm,
    arrowCongr_refl]

/-- Transport preserves and reflects extensions of partial maps. -/
@[simp]
theorem arrowCongr_le_arrowCongr_iff : T.arrowCongr a c ≤ T'.arrowCongr a c ↔ T ≤ T' := by
  rw [← le_graph_iff, graph_arrowCongr, graph_arrowCongr,
    Submodule.comap_le_comap_iff_of_surjective, le_graph_iff]
  exact a.symm.surjective.prodMap c.symm.surjective

/-- The kernel of `c T a⁻¹` is the image of the kernel of `T` under `a`. -/
theorem ker_arrowCongr (T : E →ₗ.[R] F) (a : E ≃ₗ[R] E') (c : F ≃ₗ[R] F') :
    (T.arrowCongr a c).ker = T.ker.map (a : E →ₗ[R] E') := by
  ext y
  have hT (x : E) : x ∈ T.ker ↔ (x, 0) ∈ T.graph := by simp [mem_ker_iff, eq_comm]
  have hTa : y ∈ (T.arrowCongr a c).ker ↔ (y, 0) ∈ (T.arrowCongr a c).graph := by
    simp [mem_ker_iff, eq_comm]
  rw [Submodule.mem_map_equiv, hT, hTa, mem_graph_arrowCongr_iff]
  simp

end LinearPMap
