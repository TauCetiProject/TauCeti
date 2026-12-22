/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import TauCeti.LinearAlgebra.Complex.Conjugation

/-!
# Real spans of complex lines

A line in the complexification of a real vector space determines a real subspace: the image
of its underlying real vector space under real part. For any nonzero representative `z`,
this is the span of the real and imaginary parts of `z`. Defining it directly on the line
makes independence of the representative automatic. On an isotropic positive line this
subspace is the positive real plane used in the description of period domains.
-/

public section

open scoped TensorProduct LinearAlgebra.Projectivization
open TauCeti

namespace Projectivization

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The real span of a complex line: the real parts of all vectors on that line. -/
noncomputable def realSpan (p : ℙ ℂ (ℂ ⊗[ℝ] W)) : Submodule ℝ W :=
  (p.submodule.restrictScalars ℝ).map (realPart W)

/-- The real span can be computed from any nonzero representative, using its real and
imaginary parts. -/
@[simp]
theorem realSpan_mk {z : ℂ ⊗[ℝ] W} (hz : z ≠ 0) :
    (mk ℂ z hz).realSpan =
      Submodule.span ℝ {realPart W z, imaginaryPart W z} := by
  apply le_antisymm
  · rintro x ⟨u, hu, rfl⟩
    simp only [submodule_mk, Submodule.coe_restrictScalars, SetLike.mem_coe,
      Submodule.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    rw [realPart_smul]
    exact Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · refine Submodule.span_le.2 ?_
    intro x hx
    rcases hx with rfl | rfl
    · exact ⟨z, by simp, rfl⟩
    · refine ⟨-Complex.I • z, ?_, ?_⟩
      · simp [Submodule.mem_span_singleton]
      · simp

/-- Membership in the real span is a real linear combination of the two parts of any
nonzero representative. -/
theorem mem_realSpan_mk_iff {z : ℂ ⊗[ℝ] W} (hz : z ≠ 0) (x : W) :
    x ∈ (mk ℂ z hz).realSpan ↔
      ∃ a b : ℝ, a • realPart W z + b • imaginaryPart W z = x := by
  rw [realSpan_mk, Submodule.mem_span_pair]

/-- The real span is spanned by the two parts of the chosen representative. -/
theorem realSpan_eq_span (p : ℙ ℂ (ℂ ⊗[ℝ] W)) :
    p.realSpan = Submodule.span ℝ {realPart W p.rep, imaginaryPart W p.rep} := by
  simpa using realSpan_mk p.rep_ne_zero

end Projectivization
