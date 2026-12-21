/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.Surfaces.Hirzebruch.Fiber

/-!
# Fibres and restriction degrees on Hirzebruch surfaces

Let `F_n = ℙ(𝒪 ⊕ 𝒪(n))` over a field `k`, with projection `π : F_n ⟶ ℙ¹_k`. Write
`f = π^* [𝒪_{ℙ¹}(1)]` and `s = [𝒪(1)] - n f` in the Picard group. We choose a parametrization
of the fibre over any `p : Spec k ⟶ ℙ¹_k` by `ℙ¹_k`. For a `k`-rational point, the resulting
map to the surface is a closed immersion.

For each class `a s + b f`, the degree of the pullback is `b - n a` along the zero section,
`b` along the infinity section and `a` along each parametrized fibre. These computations give
a retraction of `hirzebruchSurface.picardHom : ℤ × ℤ →+ Additive (LineBundleClass F_n)`.

Here `LineBundleClass.intersectionNumber` measures degree along a morphism from a curve.
The formulas below concern restrictions of line bundles to curves.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter V, Section 2.
* C. Liedtke, *Algebraic surfaces in positive characteristic*, §4.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry.ProjectiveBundles

universe u

namespace TauCeti.AlgebraicGeometry.hirzebruchSurface

/-! ### Degrees of restrictions to the sections and fibres of `F_n` -/

section IntersectionNumbers

variable (k : Type u) [Field k] (n : ℕ)

/-- The restriction of `𝒪(1)` to the zero section has degree `0`. -/
@[simp]
theorem intersectionNumber_zeroSection_twistingSheaf_one :
    LineBundleClass.intersectionNumber k (zeroSection k n)
        (LineBundleClass.mk (twistingSheaf k n 1)) = 0 := by
  rw [LineBundleClass.intersectionNumber_def, LineBundleClass.pullback_mk,
    pullback_zeroSection_twistingSheaf_one,
    projectiveLine.eulerDegree_twistingSheafClass]

/-- The restriction of `f` to the zero section has degree `1`. -/
@[simp]
theorem intersectionNumber_zeroSection_fiberClass :
    LineBundleClass.intersectionNumber k (zeroSection k n)
        (fiberClass k n) = 1 := by
  rw [LineBundleClass.intersectionNumber_def, pullback_zeroSection_fiberClass,
    projectiveLine.eulerDegree_twistingSheafClass]

/-- The restriction of `s` to the zero section has degree `-n`. -/
@[simp]
theorem intersectionNumber_zeroSection_negativeSectionClass :
    LineBundleClass.intersectionNumber k (zeroSection k n)
        (negativeSectionClass k n) = -(n : ℤ) := by
  rw [LineBundleClass.intersectionNumber_def, pullback_zeroSection_negativeSectionClass,
    projectiveLine.eulerDegree_twistingSheafClass]

/-- The restriction of `𝒪(1)` to the infinity section has degree `n`. -/
@[simp]
theorem intersectionNumber_infinitySection_twistingSheaf_one :
    LineBundleClass.intersectionNumber k (infinitySection k n)
        (LineBundleClass.mk (twistingSheaf k n 1)) = (n : ℤ) := by
  rw [LineBundleClass.intersectionNumber_def, LineBundleClass.pullback_mk,
    pullback_infinitySection_twistingSheaf_one,
    projectiveLine.eulerDegree_twistingSheafClass]

/-- The restriction of `f` to the infinity section has degree `1`. -/
@[simp]
theorem intersectionNumber_infinitySection_fiberClass :
    LineBundleClass.intersectionNumber k (infinitySection k n)
        (fiberClass k n) = 1 := by
  rw [LineBundleClass.intersectionNumber_def, pullback_infinitySection_fiberClass,
    projectiveLine.eulerDegree_twistingSheafClass]

/-- The restriction of `s` to the infinity section has degree `0`. -/
@[simp]
theorem intersectionNumber_infinitySection_negativeSectionClass :
    LineBundleClass.intersectionNumber k (infinitySection k n)
        (negativeSectionClass k n) = 0 := by
  rw [LineBundleClass.intersectionNumber_def, pullback_infinitySection_negativeSectionClass,
    projectiveLine.eulerDegree_twistingSheafClass]

/-- The restriction of `𝒪(1)` to the parametrized fibre over any `p` has degree `1`. -/
@[simp]
theorem intersectionNumber_fiberToTotalSpace_twistingSheaf_one
    (p : Spec (.of k) ⟶ projectiveLine k) :
    LineBundleClass.intersectionNumber k (fiberToTotalSpace k n p)
        (LineBundleClass.mk (twistingSheaf k n 1)) = 1 := by
  rw [LineBundleClass.intersectionNumber_def, LineBundleClass.pullback_mk,
    pullback_fiberToTotalSpace_twistingSheaf_one,
    projectiveLine.eulerDegree_twistingSheafClass]

/-- The restriction of `f` to the parametrized fibre over any `p` has degree `0`. -/
@[simp]
theorem intersectionNumber_fiberToTotalSpace_fiberClass
    (p : Spec (.of k) ⟶ projectiveLine k) :
    LineBundleClass.intersectionNumber k (fiberToTotalSpace k n p)
        (fiberClass k n) = 0 := by
  rw [LineBundleClass.intersectionNumber_def, pullback_fiberToTotalSpace_fiberClass,
    LineBundleClass.eulerDegree_one]

/-- The restriction of `s` to the parametrized fibre over any `p` has degree `1`. -/
@[simp]
theorem intersectionNumber_fiberToTotalSpace_negativeSectionClass
    (p : Spec (.of k) ⟶ projectiveLine k) :
    LineBundleClass.intersectionNumber k (fiberToTotalSpace k n p)
        (negativeSectionClass k n) = 1 := by
  rw [LineBundleClass.intersectionNumber_def,
    pullback_fiberToTotalSpace_negativeSectionClass,
    projectiveLine.eulerDegree_twistingSheafClass]

/-- The restriction of `a s + b f` to the zero section has degree `b - n a`. -/
theorem intersectionNumber_zeroSection_zpow_mul_zpow (a b : ℤ) :
    LineBundleClass.intersectionNumber k (zeroSection k n)
        (negativeSectionClass k n ^ a * fiberClass k n ^ b) =
      b - (n : ℤ) * a := by
  simp only [LineBundleClass.intersectionNumber_mul_of_isIntegral,
    LineBundleClass.intersectionNumber_zpow_of_isIntegral,
    intersectionNumber_zeroSection_negativeSectionClass, intersectionNumber_zeroSection_fiberClass]
  ring

/-- The restriction of `a s + b f` to the infinity section has degree `b`. -/
theorem intersectionNumber_infinitySection_zpow_mul_zpow (a b : ℤ) :
    LineBundleClass.intersectionNumber k (infinitySection k n)
        (negativeSectionClass k n ^ a * fiberClass k n ^ b) = b := by
  simp only [LineBundleClass.intersectionNumber_mul_of_isIntegral,
    LineBundleClass.intersectionNumber_zpow_of_isIntegral,
    intersectionNumber_infinitySection_negativeSectionClass,
    intersectionNumber_infinitySection_fiberClass]
  ring

/-- The restriction of `a s + b f` to the parametrized fibre over any `p` has degree `a`. -/
theorem intersectionNumber_fiberToTotalSpace_zpow_mul_zpow
    (p : Spec (.of k) ⟶ projectiveLine k) (a b : ℤ) :
    LineBundleClass.intersectionNumber k (fiberToTotalSpace k n p)
        (negativeSectionClass k n ^ a * fiberClass k n ^ b) = a := by
  simp only [LineBundleClass.intersectionNumber_mul_of_isIntegral,
    LineBundleClass.intersectionNumber_zpow_of_isIntegral,
    intersectionNumber_fiberToTotalSpace_negativeSectionClass,
    intersectionNumber_fiberToTotalSpace_fiberClass]
  ring

end IntersectionNumbers

/-! ### Split injection `ℤ × ℤ ↪ Pic(F_n)` -/

section PicardSplitInjection

/-- For any class this map records `(a, d + n a)`, where `a` and `d` are its restriction
degrees on the fibre over infinity and the zero section. It recovers the coordinates on the
image of `picardHom`. -/
def picardRetract (k : Type u) [Field k] (n : ℕ) :
    Additive (LineBundleClass (hirzebruchSurface k n)) →+ ℤ × ℤ :=
  let a := LineBundleClass.intersectionNumberHom k
    (fiberToTotalSpace k n (projectiveLine.infinitySection k))
  let b := LineBundleClass.intersectionNumberHom k (zeroSection k n)
  a.prod (b + n • a)

/-- The retraction evaluates the fibre degree and the zero-section degree adjusted by `n`
times the fibre degree. -/
@[simp] theorem picardRetract_apply (k : Type u) [Field k] (n : ℕ)
    (L : Additive (LineBundleClass (hirzebruchSurface k n))) :
    picardRetract k n L =
      (LineBundleClass.intersectionNumber k
        (fiberToTotalSpace k n (projectiveLine.infinitySection k)) L.toMul,
       LineBundleClass.intersectionNumber k (zeroSection k n) L.toMul +
         (n : ℤ) * LineBundleClass.intersectionNumber k
           (fiberToTotalSpace k n (projectiveLine.infinitySection k)) L.toMul) := by
  simp only [picardRetract, AddMonoidHom.prod_apply, AddMonoidHom.add_apply,
    AddMonoidHom.nsmul_apply, nsmul_eq_mul, LineBundleClass.intersectionNumberHom_apply]

/-- The retraction `picardRetract` is a left inverse to `picardHom`. -/
@[simp]
theorem picardRetract_comp_picardHom (k : Type u) [Field k] (n : ℕ) :
    (picardRetract k n).comp (picardHom k n) = AddMonoidHom.id (ℤ × ℤ) := by
  ext ⟨a, b⟩ <;>
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, picardHom_apply,
      picardRetract_apply, toMul_ofMul, intersectionNumber_fiberToTotalSpace_zpow_mul_zpow,
      intersectionNumber_zeroSection_zpow_mul_zpow]
  ring

/-- Evaluating the retraction on `a s + b f` recovers `(a, b)`. -/
@[simp↓]
theorem picardRetract_apply_picardHom (k : Type u) [Field k] (n : ℕ) (p : ℤ × ℤ) :
    picardRetract k n (picardHom k n p) = p :=
  DFunLike.congr_fun (picardRetract_comp_picardHom k n) p

/-- Over any field `k`, the classes `s` and `f` generate a free abelian subgroup of rank two in
`Pic(F_n)`. -/
theorem picardHom_injective (k : Type u) [Field k] (n : ℕ) :
    Function.Injective (picardHom k n) :=
  Function.LeftInverse.injective (g := picardRetract k n)
    (fun p ↦ DFunLike.congr_fun (picardRetract_comp_picardHom k n) p)

end PicardSplitInjection

end TauCeti.AlgebraicGeometry.hirzebruchSurface
