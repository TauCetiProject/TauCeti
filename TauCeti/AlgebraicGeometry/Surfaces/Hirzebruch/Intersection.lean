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
`f = π^* [𝒪_{ℙ¹}(1)]` and `s = [𝒪(1)] - n f` in the Picard group. The parametrization is
constructed in `Hirzebruch/Fiber.lean`. The fibre map is a closed immersion when `p` is one.

For each class `a s + b f`, the degree of the pullback is `b - n a` along the zero section,
`b` along the infinity section and `a` along each parametrized fibre. These computations give
a retraction of `hirzebruchSurface.picardHom : ℤ × ℤ →+ Additive (LineBundleClass F_n)`.
For a nontrivial base ring, restriction to a residue-field fibre and to the infinity section
after base change to the same field detects both coefficients, proving injectivity.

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

/-- The restriction of `𝒪(m)` to the zero section has degree `0`. -/
@[simp]
theorem intersectionNumber_zeroSection_twistingSheaf (m : ℤ) :
    LineBundleClass.intersectionNumber k (zeroSection k n)
        (LineBundleClass.mk (twistingSheaf k n m)) = 0 := by
  rw [twistingSheaf_def, projectiveBundle.lineBundleClass_twistingSheaf_eq_zpow,
    LineBundleClass.intersectionNumber_zpow_of_isIntegral, ← twistingSheaf_def,
    LineBundleClass.intersectionNumber_def, LineBundleClass.pullback_mk,
    pullback_zeroSection_twistingSheaf_one,
    projectiveLine.eulerDegree_twistingSheafClass, mul_zero]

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

/-- The restriction of `𝒪(m)` to the infinity section has degree `m * n`. -/
@[simp]
theorem intersectionNumber_infinitySection_twistingSheaf (m : ℤ) :
    LineBundleClass.intersectionNumber k (infinitySection k n)
        (LineBundleClass.mk (twistingSheaf k n m)) = m * n := by
  rw [twistingSheaf_def, projectiveBundle.lineBundleClass_twistingSheaf_eq_zpow,
    LineBundleClass.intersectionNumber_zpow_of_isIntegral, ← twistingSheaf_def,
    LineBundleClass.intersectionNumber_def, LineBundleClass.pullback_mk,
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

variable (R : Type u) [CommRing R]

/-- The restriction of `𝒪(m)` to the parametrized fibre over any `p` has degree `m`. -/
@[simp]
theorem intersectionNumber_fiberToTotalSpace_twistingSheaf (m : ℤ)
    (p : Spec (.of k) ⟶ projectiveLine R) :
    LineBundleClass.intersectionNumber k (fiberToTotalSpace R k n p)
        (LineBundleClass.mk (twistingSheaf R n m)) = m := by
  rw [LineBundleClass.intersectionNumber_def, LineBundleClass.pullback_mk,
    pullback_fiberToTotalSpace_twistingSheaf,
    projectiveLine.eulerDegree_twistingSheafClass]

/-- The restriction of `f` to the parametrized fibre over any `p` has degree `0`. -/
@[simp]
theorem intersectionNumber_fiberToTotalSpace_fiberClass
    (p : Spec (.of k) ⟶ projectiveLine R) :
    LineBundleClass.intersectionNumber k (fiberToTotalSpace R k n p)
        (fiberClass R n) = 0 := by
  rw [LineBundleClass.intersectionNumber_def, pullback_fiberToTotalSpace_fiberClass,
    LineBundleClass.eulerDegree_one]

/-- The restriction of `s` to the parametrized fibre over any `p` has degree `1`. -/
@[simp]
theorem intersectionNumber_fiberToTotalSpace_negativeSectionClass
    (p : Spec (.of k) ⟶ projectiveLine R) :
    LineBundleClass.intersectionNumber k (fiberToTotalSpace R k n p)
        (negativeSectionClass R n) = 1 := by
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
    (p : Spec (.of k) ⟶ projectiveLine R) (a b : ℤ) :
    LineBundleClass.intersectionNumber k (fiberToTotalSpace R k n p)
        (negativeSectionClass R n ^ a * fiberClass R n ^ b) = a := by
  simp only [LineBundleClass.intersectionNumber_mul_of_isIntegral,
    LineBundleClass.intersectionNumber_zpow_of_isIntegral,
    intersectionNumber_fiberToTotalSpace_negativeSectionClass,
    intersectionNumber_fiberToTotalSpace_fiberClass]
  ring

end IntersectionNumbers

/-! ### Split injection `ℤ × ℤ ↪ Pic(F_n)` -/

section PicardSplitInjection

/-- Restricting to the infinity section and then to a field detects the fibre coefficient. -/
theorem intersectionNumber_baseChangeProjection_pullback_infinitySection
    (R k : Type u) [CommRing R] [Field k] [Algebra R k] (n : ℕ) (a b : ℤ) :
    LineBundleClass.intersectionNumber k (projectiveLine.baseChangeProjection R k)
      (LineBundleClass.pullback (infinitySection R n)
        (negativeSectionClass R n ^ a * fiberClass R n ^ b)) = b := by
  simp only [LineBundleClass.pullback_mul, LineBundleClass.pullback_zpow,
    pullback_infinitySection_negativeSectionClass, pullback_infinitySection_fiberClass,
    LineBundleClass.intersectionNumber_mul_of_isIntegral,
    LineBundleClass.intersectionNumber_zpow_of_isIntegral]
  simp only [LineBundleClass.intersectionNumber_def,
    projectiveLine.pullback_twistingSheafClass_baseChangeProjection,
    projectiveLine.eulerDegree_twistingSheafClass, mul_zero, mul_one, zero_add]

variable (R k : Type u) [CommRing R] [Field k] [Algebra R k] (n : ℕ)

/-- Record restriction degrees on the fibre over infinity and the base-changed infinity section. -/
def picardRetract : Additive (LineBundleClass (hirzebruchSurface R n)) →+ ℤ × ℤ :=
  (LineBundleClass.intersectionNumberHom k (fiberToTotalSpace R k n
    (projectiveLine.infinitySection k ≫ projectiveLine.baseChangeProjection R k))).prod
    (LineBundleClass.intersectionNumberHom k
      (projectiveLine.baseChangeProjection R k ≫ infinitySection R n))

@[simp] theorem picardRetract_apply (L : Additive (LineBundleClass (hirzebruchSurface R n))) :
    picardRetract R k n L =
      (LineBundleClass.intersectionNumber k (fiberToTotalSpace R k n
        (projectiveLine.infinitySection k ≫ projectiveLine.baseChangeProjection R k)) L.toMul,
       LineBundleClass.intersectionNumber k (projectiveLine.baseChangeProjection R k)
         (LineBundleClass.pullback (infinitySection R n) L.toMul)) := by
  simp only [picardRetract, AddMonoidHom.prod_apply, LineBundleClass.intersectionNumberHom_apply,
    LineBundleClass.intersectionNumber_def, LineBundleClass.pullback_comp]

/-- The two degrees recover the Picard coordinates. -/
@[simp↓] theorem picardRetract_apply_picardHom (p : ℤ × ℤ) :
    picardRetract R k n (picardHom R n p) = p := by
  obtain ⟨a, b⟩ := p
  simp only [picardRetract_apply, picardHom_apply, toMul_ofMul,
    intersectionNumber_fiberToTotalSpace_zpow_mul_zpow,
    intersectionNumber_baseChangeProjection_pullback_infinitySection]

/-- The restriction map splits the Picard coordinate homomorphism. -/
@[simp] theorem picardRetract_comp_picardHom :
    (picardRetract R k n).comp (picardHom R n) = AddMonoidHom.id (ℤ × ℤ) :=
  AddMonoidHom.ext (picardRetract_apply_picardHom R k n)

/-- Over any nontrivial ring the two classes generate a free abelian subgroup of rank two.
The two coefficients are detected over a single residue field. -/
theorem picardHom_injective (R : Type u) [CommRing R] [Nontrivial R] (n : ℕ) :
    Function.Injective (picardHom R n) := by
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal R
  let k := R ⧸ 𝔪
  let : Field k := Ideal.Quotient.field 𝔪
  exact Function.LeftInverse.injective (picardRetract_apply_picardHom R k n)

end PicardSplitInjection

end TauCeti.AlgebraicGeometry.hirzebruchSurface
