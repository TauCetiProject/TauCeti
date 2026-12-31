/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.VertexOperatorAlgebra
public import TauCeti.Algebra.Vertex.Module.Hom
public import TauCeti.Algebra.Vertex.Module.Pullback
public import TauCeti.Algebra.DirectSum.HomogeneousExtend
import TauCeti.Algebra.Vertex.Module.Identities
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# Zero modes and level spaces of a weak module

For a vertex operator algebra `V` and a weak `V`-module `M`, the zero mode of a homogeneous
state `u ∈ V_d` is `o(u) = u₍d - 1₎`, extended linearly along the grading. For every `n ∈ ℕ`,
`Ω_n(M) = {w ∈ M | u₍d + n + p₎ w = 0 for all u ∈ V_d and p ∈ ℕ}` is stable under all zero
modes and preserved by weak-module morphisms. The vacuum has zero mode equal to the identity,
and the zero modes of `T u` and `L(0) u` sum to zero. Pulling a module back along a morphism `f` of
the underlying vertex algebras that preserves weights, but need not preserve the conformal vectors,
replaces `o(u)` by `o(f u)` and can only enlarge each `Ω_n`.

No grading, positivity or finiteness of `M` and no sign condition on the weights of `V` is used.
The action of Zhu's algebra on `Ω₀(M)` is developed in `TauCeti.Algebra.Vertex.Zhu.ZeroMode`.

## Main declarations

* `TauCeti.FormalVertexAxioms.WeakModule.zeroMode`: the zero modes `u ↦ o(u)`.
* `TauCeti.FormalVertexAxioms.WeakModule.omegaSpace`: the level spaces `Ω_n(M)`.
* `TauCeti.FormalVertexAxioms.WeakModule.omegaSpace_mono`: inclusion as the level increases.
* `TauCeti.FormalVertexAxioms.WeakModule.ncoeff_field_apply_eq_zero_of_mem_omegaSpace`:
  vanishing for every integer mode index at least the weight plus the level.
* `TauCeti.FormalVertexAxioms.WeakModule.zeroMode_apply_mem_omegaSpace`: stability under zero modes.
* `TauCeti.FormalVertexAxioms.WeakModule.Hom.map_mem_omegaSpace`: preservation of every level space.
* `TauCeti.FormalVertexAxioms.WeakModule.zeroMode_pullback` and
  `TauCeti.FormalVertexAxioms.WeakModule.omegaSpace_le_omegaSpace_pullback`: change of vertex
  operator algebra.

## References

* C. Dong, H. Li, G. Mason, *Vertex operator algebras and associative algebras*, J. Algebra 206
  (1998), arXiv:q-alg/9612010v1, §3.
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

/-- A vector in `Ω_n(M)` is killed by every mode with index at least `d + n`
of a homogeneous state of weight `d`. -/
theorem ncoeff_field_apply_eq_zero_of_mem_omegaSpace {n : ℕ} {w : M}
    (hw : w ∈ B.omegaSpace n) {d : ℤ} {u : V} (hu : u ∈ A.grading d)
    {m : ℤ} (hm : d + n ≤ m) : ((B.field u)[[m]]) w = 0 := by
  obtain ⟨p, rfl⟩ := Int.le.dest hm
  exact (B.mem_omegaSpace.mp hw) d u hu p

/-- The level spaces increase with the level: `Ω_m(M) ≤ Ω_n(M)` for `m ≤ n`. -/
@[gcongr]
theorem omegaSpace_mono : Monotone B.omegaSpace := by
  intro m n hmn w hw
  refine B.mem_omegaSpace.mpr fun d u hu p ↦ ?_
  exact B.ncoeff_field_apply_eq_zero_of_mem_omegaSpace hw hu (by omega)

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

/-! ### Change of vertex operator algebra -/

section Pullback

variable {W : Type*} [AddCommGroup W] [Module K W] {A' : VertexOperatorAlgebraAxioms K W}
  (E : A'.WeakModule M) (f : A.Hom A'.toFormalVertexAxioms)

/-- Along a morphism `f` sending each weight space `V_d` into `W_d`, the zero modes of the
pulled-back module are those of the images: `o(u) = o(f u)`. -/
theorem zeroMode_pullback (hf : ∀ d u, u ∈ A.grading d → f u ∈ A'.grading d) (u : V) :
    (E.pullback f).zeroMode u = E.zeroMode (f u) := by
  have h : (E.pullback f).zeroMode = E.zeroMode ∘ₗ (f : V →ₗ[K] W) := by
    refine Submodule.hom_ext_of_iSup_eq_top A.isInternal_grading.submodule_iSup_eq_top ?_
    intro d v hv
    simp [zeroMode_of_mem _ hv, E.zeroMode_of_mem (hf d v hv)]
  exact LinearMap.congr_fun h u

/-- Along a morphism `f` sending each weight space `V_d` into `W_d`, the level space `Ω_n` of a
`W`-module lies in `Ω_n` of its pullback to `V`. -/
theorem omegaSpace_le_omegaSpace_pullback (hf : ∀ d u, u ∈ A.grading d → f u ∈ A'.grading d)
    (n : ℕ) : E.omegaSpace n ≤ (E.pullback f).omegaSpace n :=
  fun w hw d u hu p ↦ by simpa using hw d (f u) (hf d u hu) p

end Pullback

end TauCeti.FormalVertexAxioms.WeakModule
