/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.DeBranges.Kernel
public import TauCeti.Examples.Analysis.Complex.HermiteBiehlerChecks
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Calculus.DSlope.Basic
import TauCeti.Analysis.InnerProductSpace.Reproducing

/-!
# Checks for de Branges spaces

* **`E(z) = z + i`.** The reproducing kernel is the constant `1 / π`
  (`deBrangesKernel_add_I`), so `B(E)` is the space of constants (`toFun_eq_const`,
  `memDeBranges_one`), with `‖1‖² = ∫ dx / (1 + x²) = π` (`norm_sq_one`) and
  `‖K_w‖² = ‖1 / π‖² = 1 / π = K_w(w)` (`norm_kerFun_sq`).
* **A constant `E`**, such as `E = 1`, is not Hermite–Biehler, and its kernel vanishes identically
  (`deBrangesKernel_const`).

The case `E(z) = e^{-itz}`, the Paley–Wiener space, is
`TauCeti.memDeBranges_cexp_iff_mem_paleyWienerSpace`.
-/

public section

open Complex MeasureTheory Set
open TauCeti.Examples.HermiteBiehler (isHermiteBiehler_add_I)
open scoped ComplexConjugate InnerProductSpace Real

namespace TauCeti.Examples.DeBranges

/-- The function `z + i`, as a Hermite–Biehler function for the instances on `B(z + i)`. -/
instance instFactIsHermiteBiehlerAddI : Fact (IsHermiteBiehler fun z ↦ z + I) :=
  ⟨isHermiteBiehler_add_I⟩

/-- The kernel of `B(z + i)` is the constant `1 / π`, also at the removable singularity. -/
theorem deBrangesKernel_add_I (w z : ℂ) : deBrangesKernel (fun z ↦ z + I) w z = 1 / π := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  refine congrFun ((differentiable_deBrangesKernel (E := fun z ↦ z + I)
    (differentiable_id.add_const I) w).continuous.ext_on (dense_compl_singleton (conj w))
      continuous_const fun u hu ↦ ?_) z
  have h : conj w - u ≠ 0 := sub_ne_zero.2 (Ne.symm hu)
  rw [deBrangesKernel_of_ne hu]
  simp only [map_add, conj_conj, conj_I]
  field_simp
  ring

/-- Every element of `B(z + i)` is a constant function. -/
theorem toFun_eq_const (F : DeBrangesSpace fun z ↦ z + I) (z w : ℂ) :
    DeBrangesSpace.toFun F z = DeBrangesSpace.toFun F w := by
  -- The values of `F` are its inner products with the kernel vectors, which are all equal.
  have h : RKHS.kerFun (DeBrangesSpace fun z ↦ z + I) z 1 =
      RKHS.kerFun (DeBrangesSpace fun z ↦ z + I) w 1 :=
    DeBrangesSpace.toFun_injective <| funext fun u ↦ by
      rw [DeBrangesSpace.toFun_kerFun_one, DeBrangesSpace.toFun_kerFun_one,
        deBrangesKernel_add_I, deBrangesKernel_add_I]
  rw [← DeBrangesSpace.coe_eq_toFun, ← RKHS.kerFun_one_inner, h, RKHS.kerFun_one_inner]

/-- The constant function `1` is in `B(z + i)`. -/
theorem memDeBranges_one : MemDeBranges (fun z ↦ z + I) 1 := by
  have h := (deBrangesSubmodule fun z ↦ z + I).smul_mem (π : ℂ) (mem_deBrangesSubmodule.2
    (isHermiteBiehler_add_I.memDeBranges_deBrangesKernel I))
  have h1 : (π : ℂ) • deBrangesKernel (fun z ↦ z + I) I = 1 := funext fun z ↦ by
    simp [deBrangesKernel_add_I, Real.pi_ne_zero]
  rwa [h1, mem_deBrangesSubmodule] at h

/-- `‖1‖² = ∫ dx / (1 + x²) = π` in `B(z + i)`. -/
theorem norm_sq_one : ‖DeBrangesSpace.of 1 memDeBranges_one‖ ^ 2 = π := by
  rw [DeBrangesSpace.norm_sq_eq_integral, DeBrangesSpace.toFun_of, ← integral_univ_inv_one_add_sq]
  have h (x : ℝ) : ‖(x : ℂ) + I‖ ^ 2 = 1 + x ^ 2 := by
    simpa [normSq_eq_norm_sq, add_comm] using normSq_add_mul_I x 1
  simp [h]

/-- `‖K_w‖² = 1 / π = K_w(w)` in `B(z + i)`. -/
theorem norm_kerFun_sq (w : ℂ) :
    ‖RKHS.kerFun (DeBrangesSpace fun z ↦ z + I) w 1‖ ^ 2 = 1 / π := by
  have h := DeBrangesSpace.norm_kerFun_one_sq (E := fun z ↦ z + I) w
  rw [deBrangesKernel_add_I] at h
  exact_mod_cast h

/-- For a constant `E`, which is not Hermite–Biehler (`TauCeti.not_isHermiteBiehler_const`), the
kernel vanishes identically, also at the removable singularity. -/
@[simp]
theorem deBrangesKernel_const (c w z : ℂ) : deBrangesKernel (fun _ ↦ c) w z = 0 := by
  simp [deBrangesKernel_def, mul_comm c]

end TauCeti.Examples.DeBranges
