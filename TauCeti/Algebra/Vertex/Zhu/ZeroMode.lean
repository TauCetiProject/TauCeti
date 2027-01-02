/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Zhu.Map
public import TauCeti.Algebra.Vertex.Module.ZeroMode
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Zhu's algebra on the level-zero space of a weak module

For a vertex operator algebra `V` and a weak `V`-module `M`, the zero modes and level spaces
`Ω_n(M)` are defined in `TauCeti.Algebra.Vertex.Module.ZeroMode`. On `Ω₀(M)` one has
`o(u * v) = o(u) o(v)`, `o(1) = 1`, and `o(x) = 0` for `x ∈ O(V)`. Thus `u ↦ o(u)` descends to
an algebra homomorphism from Zhu's algebra `A(V)` to the endomorphisms of `Ω₀(M)`, natural in
weak-module morphisms, and compatible with the homomorphism `A(V) → A(W)` induced by a
weight-preserving morphism `V → W` when a `W`-module is pulled back to `V`.

The product law comes from the module Jacobi identity at `(m, n, r) = (wt u, -1, wt v - 1)`:
its left side is `o(u * v) w`, and on `w ∈ Ω₀(M)` its right side reduces to `o(u) o(v) w`.
Annihilation of `O(V)` uses `O(V) = span{((L(-1) + L(0)) u) * v}` and the zero-mode translation
identity. No grading, positivity or finiteness of `M` and no sign condition on `V`'s weights is
used.

## Main declarations

* `TauCeti.FormalVertexAxioms.WeakModule.zeroMode_zhuStar_apply`: the zero-mode product law.
* `TauCeti.FormalVertexAxioms.WeakModule.zeroMode_apply_eq_zero_of_mem_zhuCircleSpan`: annihilation
  of `O(V)` on `Ω₀(M)`.
* `TauCeti.FormalVertexAxioms.WeakModule.zhuAction`: the action `A(V) → End(Ω₀(M))`.
* `TauCeti.FormalVertexAxioms.WeakModule.Hom.map_zhuAction_apply`: naturality of the action in the
  module.
* `TauCeti.FormalVertexAxioms.WeakModule.coe_zhuAction_pullback_apply`: naturality of the action in
  the vertex operator algebra, through `TauCeti.VertexOperatorAlgebraAxioms.ZhuAlgebra.map`.

## References

* Y. Zhu, *Modular invariance of characters of vertex operator algebras*, J. Amer. Math. Soc. 9
  (1996), 237–302, §2.1.
* C. Dong, H. Li, G. Mason, *Vertex operator algebras and associative algebras*, J. Algebra 206
  (1998), arXiv:q-alg/9612010v1, §3, Theorem 3.2 at `n = 0`.
-/

public section

noncomputable section

open scoped VertexOperator
open Finset

namespace TauCeti.FormalVertexAxioms.WeakModule

variable {K V M N : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {A : VertexOperatorAlgebraAxioms K V}

variable (B : A.WeakModule M)

/-! ### The product law -/

/-- On `w ∈ Ω₀(M)` and homogeneous states, `o(u * v) w = o(u) o(v) w`. -/
private theorem zeroMode_zhuStar_apply_of_mem {w : M} (hw : w ∈ B.omegaSpace 0) {d e : ℤ}
    {u v : V} (hu : u ∈ A.grading d) (hv : v ∈ A.grading e) :
    B.zeroMode (A.zhuStar u v) w = B.zeroMode u (B.zeroMode v w) := by
  obtain ⟨P, hP⟩ := (A.field u).exists_forall_ncoeff_apply_eq_zero v
  -- the module Jacobi identity at `(m, n, r) = (d, -1, e - 1)`
  have h := B.jacobi u v w d (-1) (e - 1)
  rw [TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := P + 1) (fun i hi ↦ by
      simp [hP (-1 + i) (by omega)]),
    finsum_eq_single _ 0 (fun i hi ↦ by
      have hi' : 1 ≤ i := Nat.one_le_iff_ne_zero.2 hi
      rw [B.ncoeff_field_apply_eq_zero_of_mem_omegaSpace hw hv (by omega), map_zero,
        B.ncoeff_field_apply_eq_zero_of_mem_omegaSpace hw hu (by omega), map_zero,
        smul_zero, sub_zero, smul_zero])] at h
  rw [A.zhuStar_apply_of_mem hu, VertexOperator.zhuResidue_eq_sum_range hP (M := P + 1)
      le_rfl, map_sum, LinearMap.sum_apply, B.zeroMode_of_mem hu, B.zeroMode_of_mem hv]
  convert h using 1
  · refine sum_congr rfl fun i _ ↦ ?_
    have hi := (A.hasWeight_field hu).map_mem ((i : ℤ) - 1) hv
    rw [map_zsmul, LinearMap.smul_apply, Nat.cast_one, B.zeroMode_of_mem hi,
      show (i : ℤ) - 1 = -1 + i by ring, show e + d - (-1 + (i : ℤ)) - 1 - 1 = d + (e - 1) - i by
        ring]
  · have h₀ : ((B.field u)[[d]]) w = 0 :=
      B.ncoeff_field_apply_eq_zero_of_mem_omegaSpace hw hu (by omega)
    simp [h₀, sub_eq_add_neg]

/-- **The product law**: `o(u * v) = o(u) o(v)` on `Ω₀(M)`. -/
theorem zeroMode_zhuStar_apply {w : M} (hw : w ∈ B.omegaSpace 0) (u v : V) :
    B.zeroMode (A.zhuStar u v) w = B.zeroMode u (B.zeroMode v w) := by
  let g := (LinearMap.applyₗ w).comp B.zeroMode
  have h : A.zhuStar.compr₂ g = LinearMap.compl₂ B.zeroMode g := by
    refine Submodule.hom_ext_of_iSup_eq_top A.isInternal_grading.submodule_iSup_eq_top ?_
    intro d u hu
    refine Submodule.hom_ext_of_iSup_eq_top A.isInternal_grading.submodule_iSup_eq_top ?_
    intro e v hv
    exact B.zeroMode_zhuStar_apply_of_mem hw hu hv
  exact LinearMap.congr_fun (LinearMap.congr_fun h u) v

/-- **`O(V)` acts by zero on `Ω₀(M)`**: `o(x) w = 0` for `x ∈ O(V)` and `w ∈ Ω₀(M)`. -/
theorem zeroMode_apply_eq_zero_of_mem_zhuCircleSpan {w : M} (hw : w ∈ B.omegaSpace 0)
    {x : V} (hx : x ∈ A.zhuCircleSpan) : B.zeroMode x w = 0 := by
  rw [← A.zhuDerivativeSpan_eq_zhuCircleSpan] at hx
  have hle : A.zhuDerivativeSpan ≤ LinearMap.ker ((LinearMap.applyₗ w).comp B.zeroMode) :=
    A.zhuDerivativeSpan_le_iff.2 fun u v ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
        B.zeroMode_zhuStar_apply hw, LinearMap.add_apply, A.L_neg_one_eq_translation, map_add,
        zeroMode_translation_add_zeroMode_L_zero, LinearMap.zero_apply]
  simpa using hle hx

/-! ### The action of Zhu's algebra -/

/-- The zero modes restricted to `Ω₀(M)`. -/
private def zeroModeRestrict : V →ₗ[K] Module.End K (B.omegaSpace 0) where
  toFun v := (B.zeroMode v).restrict fun _ hw ↦ B.zeroMode_apply_mem_omegaSpace hw v
  map_add' u v := by ext; simp
  map_smul' c v := by ext; simp

/-- **Zhu's algebra acts on `Ω₀(M)`**: `[u] ↦ o(u)`. -/
def zhuAction : A.ZhuAlgebra →ₐ[K] Module.End K (B.omegaSpace 0) :=
  VertexOperatorAlgebraAxioms.ZhuAlgebra.lift A B.zeroModeRestrict
    (fun u v ↦ by
      ext w
      simpa [zeroModeRestrict] using B.zeroMode_apply_eq_zero_of_mem_zhuCircleSpan w.property
        (A.zhuCircle_mem_zhuCircleSpan u v))
    (fun u v ↦ by
      ext w
      simpa [zeroModeRestrict] using B.zeroMode_zhuStar_apply w.property u v)
    (by ext w; simp [zeroModeRestrict])

/-- The class `[u]` acts on `Ω₀(M)` by the zero mode `o(u)`. -/
@[simp]
theorem coe_zhuAction_mk_apply (u : V) (w : B.omegaSpace 0) :
    (B.zhuAction (VertexOperatorAlgebraAxioms.ZhuAlgebra.mk A u) w : M) = B.zeroMode u w := by
  simp [zhuAction, zeroModeRestrict]

/-! ### Naturality -/

variable {B} {C : A.WeakModule N}

/-- **Naturality of the action**: a weak-module morphism intertwines the actions of Zhu's
algebra on `Ω₀(M)` and `Ω₀(N)`. -/
@[simp]
theorem Hom.map_zhuAction_apply (f : Hom B C) (x : A.ZhuAlgebra) (w : B.omegaSpace 0) :
    f (B.zhuAction x w) = C.zhuAction x ⟨f w, f.map_mem_omegaSpace w.property⟩ := by
  induction x using VertexOperatorAlgebraAxioms.ZhuAlgebra.induction_on with | h u =>
  simp

/-! ### Change of vertex operator algebra -/

variable {W : Type*} [AddCommGroup W] [Module K W] {A' : VertexOperatorAlgebraAxioms K W}

/-- **Naturality in the vertex operator algebra**: along a morphism `f : V → W` sending each weight
space `V_d` into `W_d`, a class `x ∈ A(V)` acts on `Ω₀(M)` through the pullback of `M` as its
image in `A(W)` acts on `Ω₀(M)`. -/
theorem coe_zhuAction_pullback_apply (E : A'.WeakModule M) (f : A.Hom A'.toFormalVertexAxioms)
    (hf : ∀ d u, u ∈ A.grading d → f u ∈ A'.grading d) (x : A.ZhuAlgebra) (w : E.omegaSpace 0) :
    ((E.pullback f).zhuAction x ⟨w, E.omegaSpace_le_omegaSpace_pullback f hf 0 w.property⟩ : M) =
      E.zhuAction (VertexOperatorAlgebraAxioms.ZhuAlgebra.map f hf x) w := by
  induction x using VertexOperatorAlgebraAxioms.ZhuAlgebra.induction_on with | h u =>
  simp [E.zeroMode_pullback f hf]

end TauCeti.FormalVertexAxioms.WeakModule
