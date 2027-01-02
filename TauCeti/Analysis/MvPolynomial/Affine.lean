/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Algebra.MvPolynomial.Additive
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Fibres of affine polynomials

`MvPolynomial.contractibleSpace_fiber_of_totalDegree_eq_one` shows that every fibre of a
degree-one real or complex polynomial is contractible. Each fibre is a nonempty affine
hyperplane, even for an infinite set of variables.
-/

public section

namespace MvPolynomial

variable {ι 𝕜 : Type*} [RCLike 𝕜] {f : MvPolynomial ι 𝕜}

/-- All fibres of a degree-one polynomial are contractible. -/
theorem contractibleSpace_fiber_of_totalDegree_eq_one (hf : f.totalDegree = 1)
    (a : 𝕜) : ContractibleSpace {z // eval z f = a} := by
  let g := f - C (constantCoeff f)
  have hg : g.IsHomogeneous 1 := isHomogeneous_sub_C_of_totalDegree_le_one hf.le
  let ℓ : (ι → 𝕜) →ₗ[𝕜] 𝕜 :=
    { toFun := fun z ↦ eval z g
      map_add' := fun x y ↦ by
        simpa only [aeval_eq_eval] using ((isAdditive_iff_isHomogeneous_one g).mpr hg).aeval_add x y
      map_smul' := fun c z ↦ by simpa using hg.eval_smul c z }
  have hℓ (z : ι → 𝕜) : ℓ z = eval z f - constantCoeff f := by
    simp [ℓ, g]
  have hn : ℓ ≠ 0 := by
    intro h
    have hc : f = C (constantCoeff f) := by
      apply MvPolynomial.funext
      intro z
      rw [eval_C, ← sub_eq_zero, ← hℓ, h, LinearMap.zero_apply]
    rw [hc, totalDegree_C] at hf
    contradiction
  have hlevel : (fun z ↦ eval z f = a) = (fun z ↦ ℓ z = a - constantCoeff f) :=
    _root_.funext fun z ↦ by simp [hℓ]
  rw [hlevel]
  have hc : Convex ℝ {z | ℓ z = a - constantCoeff f} :=
    (convex_singleton (a - constantCoeff f)).linear_preimage (ℓ.restrictScalars ℝ)
  exact hc.contractibleSpace (LinearMap.surjective_iff_ne_zero.mpr hn _)

end MvPolynomial
