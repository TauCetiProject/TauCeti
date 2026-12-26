/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Zhu.Algebra
public import TauCeti.Algebra.Vertex.Module.Hom
public import TauCeti.Algebra.DirectSum.HomogeneousExtend
import TauCeti.Algebra.Vertex.Module.Identities
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Zero modes and Zhu's algebra on a weak module

Let `V` be a vertex operator algebra and `M` a weak `V`-module. The *zero mode* of a homogeneous
state `u ∈ V_d` is `o(u) = u₍d - 1₎`, the mode that preserves `L(0)`-weights; it is extended
linearly along the grading. For each `n ∈ ℕ`, the space
`Ω_n(M) = {w ∈ M | u₍d + n + p₎ w = 0 for all u ∈ V_d and p ∈ ℕ}`
is stable under the zero modes and preserved by weak-module morphisms. On `Ω₀(M)` one has
`o(u * v) = o(u) o(v)`, `o(1) = 1`, and `o(x) = 0` for `x ∈ O(V)`. Hence `u ↦ o(u)` descends to
an algebra homomorphism from Zhu's algebra `A(V)` to the endomorphisms of `Ω₀(M)`, natural in
weak-module morphisms.

The product law comes from the module Jacobi identity at `(m, n, r) = (wt u, -1, wt v - 1)`:
its left side is `o(u * v) w`, and on `w ∈ Ω₀(M)` its right side reduces to `o(u) o(v) w`.
Annihilation of `O(V)` uses `O(V) = span{((L(-1) + L(0)) u) * v}` and `o((L(-1) + L(0)) u) = 0`,
which is the translation law `(T u)₍ₙ₎ = -n u₍ₙ₋₁₎` on `M`. No grading, positivity or finiteness
of `M` and no sign condition on the weights of `V` is used.

## Main definitions

* `TauCeti.FormalVertexAxioms.WeakModule.zeroMode`: the zero modes `u ↦ o(u)`.
* `TauCeti.FormalVertexAxioms.WeakModule.omegaSpace`: the spaces `Ω_n(M)`.
* `TauCeti.FormalVertexAxioms.WeakModule.zhuAction`: the action `A(V) → End(Ω₀(M))`.

## Main results

* `TauCeti.FormalVertexAxioms.WeakModule.zeroMode_apply_mem_omegaSpace`: each `Ω_n(M)` is stable
  under the zero modes.
* `TauCeti.FormalVertexAxioms.WeakModule.zeroMode_zhuStar_apply`: `o(u * v) = o(u) o(v)` on
  `Ω₀(M)`.
* `TauCeti.FormalVertexAxioms.WeakModule.zeroMode_apply_eq_zero_of_mem_zhuCircleSpan`: `O(V)`
  acts by zero on `Ω₀(M)`.
* `TauCeti.FormalVertexAxioms.WeakModule.Hom.map_zhuAction_apply`: weak-module morphisms
  intertwine the actions.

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

/-! ### Zero modes -/

/-- The zero modes `o(u) = u₍d - 1₎` for `u ∈ V_d`, extended linearly along the grading. -/
def zeroMode (B : A.WeakModule M) : V →ₗ[K] Module.End K M :=
  letI := A.isInternal_grading.chooseDecomposition
  DirectSum.homogeneousExtend A.grading fun d ↦
    ((LinearMap.proj (d - 1)).comp (VertexOperator.ncoeff.comp B.field)).comp
      (A.grading d).subtype

variable (B : A.WeakModule M)

/-- On a homogeneous state `u ∈ V_d`, the zero mode is `u₍d - 1₎`. -/
theorem zeroMode_of_mem {d : ℤ} {u : V} (hu : u ∈ A.grading d) :
    B.zeroMode u = (B.field u)[[d - 1]] := by
  let := A.isInternal_grading.chooseDecomposition
  simp only [zeroMode, DirectSum.homogeneousExtend_of_mem _ _ hu, LinearMap.comp_apply,
    Submodule.subtype_apply, LinearMap.proj_apply]

/-- The vacuum acts by the identity: `o(1) = 1`. -/
@[simp]
theorem zeroMode_vacuum : B.zeroMode A.vacuum = 1 := by
  rw [B.zeroMode_of_mem A.vacuum_mem_grading_zero, ncoeff_field_vacuum]
  simp

/-- The zero modes of `T u` and `L(0) u` sum to zero on the whole weak module. -/
@[simp]
theorem zeroMode_translation_add_zeroMode_L_zero (u : V) :
    B.zeroMode (A.translation u) + B.zeroMode ((A.L 0) u) = 0 := by
  have h : B.zeroMode ∘ₗ (A.L (-1) + A.L 0) = 0 := by
    refine Submodule.hom_ext_of_iSup_eq_top A.isInternal_grading.submodule_iSup_eq_top ?_
    intro d v hv
    rw [LinearMap.comp_apply, LinearMap.add_apply, A.L_neg_one_eq_translation,
      A.L_zero_apply hv, map_add, map_smul]
    rw [B.zeroMode_of_mem (A.translation_apply_mem_grading hv), B.zeroMode_of_mem hv]
    simp [← Int.cast_smul_eq_zsmul K]
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, A.L_neg_one_eq_translation, map_add,
    LinearMap.zero_apply] using LinearMap.congr_fun h u

/-! ### The spaces `Ω_n(M)` -/

/-- The space `Ω_n(M)` of vectors killed by modes of degree strictly below `-n`:
`u₍d + n + p₎ w = 0` for all `u ∈ V_d` and `p ∈ ℕ`. -/
def omegaSpace (n : ℕ) : Submodule K M where
  carrier := {w | ∀ (d : ℤ) (u : V), u ∈ A.grading d →
    ∀ p : ℕ, ((B.field u)[[d + n + p]]) w = 0}
  add_mem' hx hy d u hu p := by rw [map_add, hx d u hu p, hy d u hu p, add_zero]
  zero_mem' _ _ _ _ := map_zero _
  smul_mem' c w hw d u hu p := by rw [map_smul, hw d u hu p, smul_zero]

/-- Membership in `Ω_n(M)` is equivalent to vanishing under all modes of degree below `-n`. -/
theorem mem_omegaSpace {n : ℕ} {w : M} :
    w ∈ B.omegaSpace n ↔
      ∀ (d : ℤ) (u : V), u ∈ A.grading d → ∀ p : ℕ, ((B.field u)[[d + n + p]]) w = 0 :=
  Iff.rfl

/-- Each `Ω_n(M)` is stable under the zero mode of every state. -/
theorem zeroMode_apply_mem_omegaSpace {n : ℕ} {w : M} (hw : w ∈ B.omegaSpace n) (v : V) :
    B.zeroMode v w ∈ B.omegaSpace n := by
  refine A.apply_mem_of_forall_mem_grading ((LinearMap.applyₗ w).comp B.zeroMode)
    (fun e v hv ↦ ?_) v
  intro d a ha p
  rw [LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, B.zeroMode_of_mem hv]
  -- Each mode in the commutator has degree below `-n` and therefore kills `w`.
  have hc := B.ncoeff_field_comp_apply_sub_eq_finsum a v w (d + n + p) (e - 1)
  rw [hw d a ha p, map_zero, sub_zero] at hc
  rw [hc]
  refine finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_
  have hi := (A.hasWeight_field ha).map_mem i hv
  rw [show d + n + p + (e - 1) - i = e + d - i - 1 + n + p by ring, hw _ _ hi p, smul_zero]

/-! ### The product law -/

/-- On `w ∈ Ω₀(M)` and homogeneous states, `o(u * v) w = o(u) o(v) w`. -/
private theorem zeroMode_zhuStar_apply_of_mem {w : M} (hw : w ∈ B.omegaSpace 0) {d e : ℤ}
    {u v : V} (hu : u ∈ A.grading d) (hv : v ∈ A.grading e) :
    B.zeroMode (A.zhuStar u v) w = B.zeroMode u (B.zeroMode v w) := by
  have hkill (d : ℤ) (u : V) (hu : u ∈ A.grading d) (p : ℕ) :
      ((B.field u)[[d + p]]) w = 0 := by
    simpa using hw d u hu p
  obtain ⟨P, hP⟩ := (A.field u).exists_forall_ncoeff_apply_eq_zero v
  -- the module Jacobi identity at `(m, n, r) = (d, -1, e - 1)`
  have h := B.jacobi u v w d (-1) (e - 1)
  rw [TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := P + 1) (fun i hi ↦ by
      simp [hP (-1 + i) (by omega)]),
    finsum_eq_single _ 0 (fun i hi ↦ by
      have hi' : 1 ≤ i := Nat.one_le_iff_ne_zero.2 hi
      rw [show e - 1 + (i : ℤ) = e + ((i - 1 : ℕ) : ℤ) by omega, hkill e v hv (i - 1), map_zero,
        hkill d u hu i, map_zero, smul_zero, sub_zero, smul_zero])] at h
  rw [A.zhuStar_apply_of_mem hu, VertexOperator.zhuResidue_eq_sum_range hP (M := P + 1)
      le_rfl, map_sum, LinearMap.sum_apply, B.zeroMode_of_mem hu, B.zeroMode_of_mem hv]
  convert h using 1
  · refine sum_congr rfl fun i _ ↦ ?_
    have hi := (A.hasWeight_field hu).map_mem ((i : ℤ) - 1) hv
    rw [map_zsmul, LinearMap.smul_apply, Nat.cast_one, B.zeroMode_of_mem hi,
      show (i : ℤ) - 1 = -1 + i by ring, show e + d - (-1 + (i : ℤ)) - 1 - 1 = d + (e - 1) - i by
        ring]
  · have h₀ : ((B.field u)[[d]]) w = 0 := by simpa using hkill d u hu 0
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

/-- A weak-module morphism commutes with the zero modes. -/
@[simp]
theorem Hom.map_zeroMode_apply (f : Hom B C) (u : V) (x : M) :
    f (B.zeroMode u x) = C.zeroMode u (f x) := by
  have h : f.toLinearMap ∘ₗ LinearMap.applyₗ x ∘ₗ B.zeroMode =
      LinearMap.applyₗ (f x) ∘ₗ C.zeroMode := by
    refine Submodule.hom_ext_of_iSup_eq_top A.isInternal_grading.submodule_iSup_eq_top ?_
    intro d v hv
    simp [B.zeroMode_of_mem hv, C.zeroMode_of_mem hv]
  exact LinearMap.congr_fun h u

/-- A weak-module morphism maps `Ω_n(M)` into `Ω_n(N)`. -/
theorem Hom.map_mem_omegaSpace (f : Hom B C) {n : ℕ} {w : M} (hw : w ∈ B.omegaSpace n) :
    f w ∈ C.omegaSpace n := fun d u hu p ↦ by
  rw [← f.map_ncoeff_field_apply, hw d u hu p, map_zero]

/-- **Naturality of the action**: a weak-module morphism intertwines the actions of Zhu's
algebra on `Ω₀(M)` and `Ω₀(N)`. -/
@[simp]
theorem Hom.map_zhuAction_apply (f : Hom B C) (x : A.ZhuAlgebra) (w : B.omegaSpace 0) :
    f (B.zhuAction x w) = C.zhuAction x ⟨f w, f.map_mem_omegaSpace w.property⟩ := by
  induction x using VertexOperatorAlgebraAxioms.ZhuAlgebra.induction_on with | h u =>
  simp

end TauCeti.FormalVertexAxioms.WeakModule
