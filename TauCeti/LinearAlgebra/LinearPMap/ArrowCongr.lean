/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearPMap
public import TauCeti.LinearAlgebra.LinearPMap.CommonDomain
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Transporting a partial linear map along linear equivalences

For a partial linear map `T : E →ₗ.[R] F` and linear equivalences `a : E ≃ₗ[R] E'` and
`c : F ≃ₗ[R] F'`, the transport `T.arrowCongr a c` is the partial linear map `c T a⁻¹` from `E'` to
`F'`: its domain is the image `a (dom T)` and it sends `a x` to `c (T x)`. This is the partial-map
counterpart of Mathlib's `LinearEquiv.arrowCongr`, and conjugation `LinearPMap.conj` (in
`TauCeti.LinearAlgebra.LinearPMap.Conj`) is defined as the case `a = c`. It is the form in which
an operator between two spaces is read in other models of its source and target, for instance an
operator on completed tensor products of `L²` spaces read on `L²` sections of external tensor
products.

Its graph is the image of the graph of `T` under `a × c`, so the transport is functorial in `a` and
`c`, preserves the extension order and carries the kernel of `T` to its image under `a`.

## Main definitions

* `LinearPMap.arrowCongr T a c`: the transport `c T a⁻¹` of a partial linear map.

## Main results

* `LinearPMap.mem_arrowCongr_domain_iff`, `LinearPMap.arrowCongr_apply` and
  `LinearPMap.arrowCongr_apply_map`: the domain and the action.
* `LinearPMap.mem_graph_arrowCongr_iff`: a pair lies on the graph of the transport exactly when its
  image under `a⁻¹ × c⁻¹` lies on the graph of `T`.
* `LinearPMap.arrowCongr_arrowCongr` and `LinearPMap.arrowCongr_arrowCongr_symm`: functoriality.
* `LinearPMap.arrowCongr_injective` and `LinearPMap.arrowCongr_eq_iff_eq_arrowCongr_symm`:
  transport is injective, with inverse the transport along `a⁻¹` and `c⁻¹`.
* `LinearPMap.arrowCongr_le_arrowCongr_iff`: the transport preserves and reflects extensions.
* `LinearPMap.ker_arrowCongr`: the kernel of the transport is the image of the kernel under `a`.
* `LinearPMap.ker_arrowCongr_eq_bot_iff`: the transport is injective exactly when `T` is.
* `LinearPMap.domRestrict_arrowCongr`: transport commutes with restricting the domain.
* `LinearMap.domainOperator_eq_arrowCongr`: a partial map whose graph is the image of the pairs
  `(ι x, A x)` under `a × c` is the transport of the common-domain operator `ι x ↦ A x`.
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

/-- `a` maps the domain of `T` into the domain of `c T a⁻¹`. -/
theorem map_mem_arrowCongr_domain (x : T.domain) : a x ∈ (T.arrowCongr a c).domain := by
  simp

/-- The transport acts as `x ↦ c (T (a⁻¹ x))`. -/
@[simp]
theorem arrowCongr_apply (x : (T.arrowCongr a c).domain) :
    T.arrowCongr a c x = c (T ⟨a.symm x, mem_arrowCongr_domain_iff.1 x.property⟩) :=
  (rfl)

/-- The transport sends `a x` to `c (T x)`. -/
theorem arrowCongr_apply_map (x : T.domain) {h : a x ∈ (T.arrowCongr a c).domain} :
    T.arrowCongr a c ⟨a x, h⟩ = c (T x) := by
  rw [arrowCongr_apply]
  congr 2
  exact Subtype.ext (a.symm_apply_apply _)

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

/-- Transporting along `a⁻¹`, `c⁻¹` and then along `a`, `c` recovers the original partial map. -/
@[simp]
theorem arrowCongr_symm_arrowCongr (S : E' →ₗ.[R] F') (a : E ≃ₗ[R] E') (c : F ≃ₗ[R] F') :
    (S.arrowCongr a.symm c.symm).arrowCongr a c = S := by
  simpa using arrowCongr_arrowCongr_symm S a.symm c.symm

/-- Transport along `a` and `c` is injective. -/
theorem arrowCongr_injective (a : E ≃ₗ[R] E') (c : F ≃ₗ[R] F') :
    Function.Injective fun T : E →ₗ.[R] F ↦ T.arrowCongr a c :=
  Function.LeftInverse.injective (g := fun S ↦ S.arrowCongr a.symm c.symm)
    (arrowCongr_arrowCongr_symm · a c)

/-- Two partial maps have the same transport exactly when they are equal. -/
@[simp]
theorem arrowCongr_inj : T.arrowCongr a c = T'.arrowCongr a c ↔ T = T' :=
  (arrowCongr_injective a c).eq_iff

/-- A transport of `T` equals `S` exactly when `T` is the transport of `S` along the inverses. -/
theorem arrowCongr_eq_iff_eq_arrowCongr_symm {S : E' →ₗ.[R] F'} :
    T.arrowCongr a c = S ↔ T = S.arrowCongr a.symm c.symm := by
  rw [← arrowCongr_inj (a := a) (c := c), arrowCongr_symm_arrowCongr]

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
  rw [Submodule.mem_map_equiv, mem_ker_iff_mem_graph, mem_ker_iff_mem_graph,
    mem_graph_arrowCongr_iff]
  simp

/-- A transport `c T a⁻¹` is injective exactly when `T` is. -/
@[simp]
theorem ker_arrowCongr_eq_bot_iff : (T.arrowCongr a c).ker = ⊥ ↔ T.ker = ⊥ := by
  rw [ker_arrowCongr, Submodule.map_eq_bot_iff]

/-- Restricting the domain of a transport to the image of a submodule is transporting the
restriction. -/
theorem domRestrict_arrowCongr (T : E →ₗ.[R] F) (a : E ≃ₗ[R] E') (c : F ≃ₗ[R] F')
    (S : Submodule R E) :
    (T.arrowCongr a c).domRestrict (S.map (a : E →ₗ[R] E')) =
      (T.domRestrict S).arrowCongr a c := by
  refine ext ?_ fun x hx hx' ↦ ?_
  · rw [domRestrict_domain, arrowCongr_domain, arrowCongr_domain, domRestrict_domain,
      Submodule.map_inf _ a.injective]
  · -- Both sides restrict `T.arrowCongr a c`, so they agree with it at `x`.
    let y : (T.arrowCongr a c).domain := ⟨x, domRestrict_le.1 hx⟩
    exact (domRestrict_le.2 (y := y) rfl).trans
      ((arrowCongr_le_arrowCongr_iff.2 domRestrict_le).2 rfl).symm

end LinearPMap

namespace LinearMap

variable {R D X X' Y Y' : Type*} [Ring R] [AddCommMonoid D] [Module R D] [AddCommGroup X]
  [Module R X] [AddCommGroup X'] [Module R X'] [AddCommGroup Y] [Module R Y] [AddCommGroup Y']
  [Module R Y']

/-- A partial linear map `K` whose graph consists of the pairs `(a (ι x), c (A x))` is, transported
back along `a` and `c`, the operator `ι x ↦ A x` on the common domain `D`
(`LinearMap.domainOperator`). -/
theorem domainOperator_eq_arrowCongr (ι : D →ₗ[R] X) (A : D →ₗ[R] Y) (hι : Function.Injective ι)
    {K : X' →ₗ.[R] Y'} (a : X ≃ₗ[R] X') (c : Y ≃ₗ[R] Y')
    (hK : ∀ z w, (z, w) ∈ K.graph ↔ ∃ x, a (ι x) = z ∧ c (A x) = w) :
    ι.domainOperator A hι = K.arrowCongr a.symm c.symm := by
  refine LinearPMap.eq_of_eq_graph (SetLike.ext fun p ↦ ?_)
  rw [mem_graph_domainOperator_iff, LinearPMap.mem_graph_arrowCongr_iff, hK]
  simp

end LinearMap
