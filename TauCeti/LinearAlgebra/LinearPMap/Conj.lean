/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.LinearPMap.ArrowCongr
public import TauCeti.LinearAlgebra.LinearPMap.Shift

/-!
# Conjugating a partial linear map by a linear equivalence

For a partial linear map `A : E →ₗ.[R] E` and a linear equivalence `e : E ≃ₗ[R] F`, the
conjugate `A.conj e` is the partial linear map `e A e⁻¹` on `F`: its domain is the image
`e (dom A)` and it sends `e x` to `e (A x)`. This is the partial-map counterpart of Mathlib's
`LinearEquiv.conj` on endomorphisms, and the case `a = c = e` of the transport `c A a⁻¹`
(`LinearPMap.arrowCongr`), from which its basic API is derived. Read in the other direction,
`A.conj e.symm` is the pullback `e⁻¹ A e` of a partial map `A` on `F` along `e`.

Conjugation transports every structure defined through the graph, since the graph of `A.conj e`
is the image of the graph of `A` under `e × e`. It is functorial in `e`, preserves the extension
order and restrictions of the domain, and agrees with `LinearEquiv.conj` on everywhere-defined
maps.

The topological consequences (closedness, closures, cores) are in
`TauCeti.Topology.Algebra.Module.LinearPMap.Conj`, resolvents and spectra in
`TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Conj`, and unitary conjugation of adjoints
and of self-adjoint operators in `TauCeti.Analysis.InnerProductSpace.LinearPMap.Constructions`.

## Main definitions

* `LinearPMap.conj A e`: the conjugate `e A e⁻¹` of a partial linear map by a linear equivalence.

## Main results

* `LinearPMap.arrowCongr_self`: conjugation is transport along `e` on both sides.
* `LinearPMap.mem_conj_domain_iff` and `LinearPMap.conj_apply`: the domain and the action.
* `LinearPMap.graph_conj` and `LinearPMap.mem_graph_conj_iff`: the graph of a conjugate is the
  preimage of the graph of `A` under `e⁻¹ × e⁻¹`.
* `LinearPMap.conj_refl`, `LinearPMap.conj_trans`, `LinearPMap.conj_conj_symm`: functoriality.
* `LinearPMap.conj_le_conj_iff`: conjugation preserves and reflects extensions.
* `LinearPMap.ker_conj`: the kernel of a conjugate is the image of the kernel.
* `LinearPMap.subScalar_conj`: conjugation commutes with scalar shifts.
* `LinearPMap.conj_toPMap`: on everywhere-defined maps conjugation is `LinearEquiv.conj`, and
  `LinearPMap.zero_conj`: the conjugate of the zero map is zero.

## References

K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Sections 1.1 and 1.2.
-/

public section

namespace LinearPMap

variable {R E F G : Type*} [Ring R] [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
  [AddCommGroup G] [Module R G]

/-- The conjugate `e A e⁻¹` of a partial linear map `A` on `E` by a linear equivalence
`e : E ≃ₗ[R] F`: the partial linear map on `F` with domain `e (dom A)` sending `e x` to
`e (A x)`. -/
def conj (A : E →ₗ.[R] E) (e : E ≃ₗ[R] F) : F →ₗ.[R] F :=
  A.arrowCongr e e

variable {A B : E →ₗ.[R] E} {e : E ≃ₗ[R] F}

/-- Conjugation is transport along the same equivalence on both sides. -/
theorem arrowCongr_self (A : E →ₗ.[R] E) (e : E ≃ₗ[R] F) : A.arrowCongr e e = A.conj e :=
  (rfl)

/-- The domain of the conjugate is the image of the domain. -/
theorem conj_domain (A : E →ₗ.[R] E) (e : E ≃ₗ[R] F) :
    (A.conj e).domain = A.domain.map (e : E →ₗ[R] F) :=
  arrowCongr_domain A e e

/-- A vector lies in the domain of `e A e⁻¹` exactly when its preimage under `e` lies in the
domain of `A`. -/
@[simp]
theorem mem_conj_domain_iff {x : F} : x ∈ (A.conj e).domain ↔ e.symm x ∈ A.domain :=
  mem_arrowCongr_domain_iff

/-- `e` maps the domain of `A` into the domain of `e A e⁻¹`. -/
theorem map_mem_conj_domain (x : A.domain) : e x ∈ (A.conj e).domain :=
  map_mem_arrowCongr_domain x

/-- The conjugate acts as `x ↦ e (A (e⁻¹ x))`. -/
@[simp]
theorem conj_apply (x : (A.conj e).domain) :
    A.conj e x = e (A ⟨e.symm x, mem_conj_domain_iff.1 x.property⟩) :=
  arrowCongr_apply x

/-- The conjugate sends `e x` to `e (A x)`. -/
theorem conj_apply_map (x : A.domain) {h : e x ∈ (A.conj e).domain} :
    A.conj e ⟨e x, h⟩ = e (A x) :=
  arrowCongr_apply_map x

/-- A pair lies on the graph of `e A e⁻¹` exactly when its image under `e⁻¹ × e⁻¹` lies on the
graph of `A`. -/
theorem mem_graph_conj_iff {p : F × F} :
    p ∈ (A.conj e).graph ↔ (e.symm p.1, e.symm p.2) ∈ A.graph :=
  mem_graph_arrowCongr_iff

/-- The graph of `e A e⁻¹` is the preimage of the graph of `A` under `e⁻¹ × e⁻¹`. -/
theorem graph_conj (A : E →ₗ.[R] E) (e : E ≃ₗ[R] F) :
    (A.conj e).graph = A.graph.comap ((e.symm : F →ₗ[R] E).prodMap (e.symm : F →ₗ[R] E)) :=
  graph_arrowCongr A e e

/-- The kernel of `e A e⁻¹` is the image of the kernel of `A` under `e`. -/
theorem ker_conj (A : E →ₗ.[R] E) (e : E ≃ₗ[R] F) :
    (A.conj e).ker = A.ker.map (e : E →ₗ[R] F) :=
  ker_arrowCongr A e e

/-- A conjugate `e A e⁻¹` is injective exactly when `A` is. -/
@[simp]
theorem ker_conj_eq_bot_iff : (A.conj e).ker = ⊥ ↔ A.ker = ⊥ :=
  ker_arrowCongr_eq_bot_iff

/-- Conjugating by the identity does nothing. -/
@[simp]
theorem conj_refl (A : E →ₗ.[R] E) : A.conj (LinearEquiv.refl R E) = A :=
  arrowCongr_refl A

/-- Conjugating by a composite is conjugating successively. -/
theorem conj_trans (A : E →ₗ.[R] E) (e : E ≃ₗ[R] F) (e' : F ≃ₗ[R] G) :
    A.conj (e.trans e') = (A.conj e).conj e' :=
  (arrowCongr_arrowCongr A e e e' e').symm

/-- Conjugating by `e` and then by `e⁻¹` recovers the original partial map. -/
@[simp]
theorem conj_conj_symm (A : E →ₗ.[R] E) (e : E ≃ₗ[R] F) : (A.conj e).conj e.symm = A :=
  arrowCongr_arrowCongr_symm A e e

/-- Conjugating by `e⁻¹` and then by `e` recovers the original partial map. -/
@[simp]
theorem conj_symm_conj (B : F →ₗ.[R] F) (e : E ≃ₗ[R] F) : (B.conj e.symm).conj e = B :=
  arrowCongr_symm_arrowCongr B e e

/-- Conjugation by `e` is injective. -/
theorem conj_injective (e : E ≃ₗ[R] F) : Function.Injective fun A : E →ₗ.[R] E ↦ A.conj e :=
  arrowCongr_injective e e

/-- Two partial maps have the same conjugate exactly when they are equal. -/
@[simp]
theorem conj_inj : A.conj e = B.conj e ↔ A = B :=
  arrowCongr_inj

/-- A conjugate of `A` equals `B` exactly when `A` is the conjugate of `B` by the inverse. -/
theorem conj_eq_iff_eq_conj_symm {B : F →ₗ.[R] F} : A.conj e = B ↔ A = B.conj e.symm :=
  arrowCongr_eq_iff_eq_arrowCongr_symm

/-- Conjugation preserves and reflects extensions of partial maps. -/
@[simp]
theorem conj_le_conj_iff : A.conj e ≤ B.conj e ↔ A ≤ B :=
  arrowCongr_le_arrowCongr_iff

/-- Restricting the domain of a conjugate to the image of a submodule is conjugating the
restriction. -/
theorem domRestrict_conj (A : E →ₗ.[R] E) (e : E ≃ₗ[R] F) (S : Submodule R E) :
    (A.conj e).domRestrict (S.map (e : E →ₗ[R] F)) = (A.domRestrict S).conj e :=
  domRestrict_arrowCongr A e e S

/-- On an everywhere-defined map conjugation is `LinearEquiv.conjRingEquiv`, with the domain
transported along `e`. -/
theorem conj_toPMap (f : Module.End R E) (p : Submodule R E) (e : E ≃ₗ[R] F) :
    (f.toPMap p).conj e = (e.conjRingEquiv f).toPMap (p.map (e : E →ₗ[R] F)) :=
  ext (conj_domain _ _) fun _ _ _ ↦ by
    simp [conj_apply, LinearMap.toPMap_apply]

/-- The conjugate of the everywhere-defined zero map is the zero map. -/
@[simp]
theorem zero_conj (e : E ≃ₗ[R] F) : (0 : E →ₗ.[R] E).conj e = 0 :=
  ext (SetLike.ext fun x ↦ by simp [mem_conj_domain_iff]) fun x y _ ↦ by simp [conj_apply]

section CommRing

variable {R E F : Type*} [CommRing R] [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

/-- Conjugation commutes with scalar shifts: `e A e⁻¹ - c I = e (A - c I) e⁻¹`. -/
@[simp]
theorem subScalar_conj (A : E →ₗ.[R] E) (e : E ≃ₗ[R] F) (c : R) :
    (A.conj e).subScalar c = (A.subScalar c).conj e := by
  refine LinearPMap.ext (by ext x; simp) fun x hx hx' ↦ ?_
  simp

end CommRing

end LinearPMap
