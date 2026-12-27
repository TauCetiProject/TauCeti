/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveLine.Intersection
public import TauCeti.AlgebraicGeometry.Surfaces.Hirzebruch.Fiber

/-!
# Fibres and restriction degrees on Hirzebruch surfaces

Let `F_n = ℙ(𝒪 ⊕ 𝒪(n))` over a commutative ring `R`, with projection `π : F_n ⟶ ℙ¹_R`. Write
`f = π^* [𝒪_{ℙ¹}(1)]` and `s = [𝒪(1)] - n f` in the Picard group. The parametrization is
constructed in `Hirzebruch/Fiber.lean`. The fibre map is a closed immersion when `p` is one.

After base change to a field, the restriction of `a s + b f` has degree `b - n a` on the zero
section and `b` on the infinity section. The fibre over a `k`-valued point has degree `a`
for any field `k` over `R`. These computations give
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

variable (R k : Type u) [CommRing R] [Field k] (n : ℕ)

section Sections

variable [Algebra R k]

/-- The restriction of `𝒪(m)` to the zero section has degree `0`. -/
@[simp]
theorem intersectionNumber_baseChangeProjection_comp_zeroSection_twistingSheaf (m : ℤ) :
    LineBundleClass.intersectionNumber k
      (projectiveLine.baseChangeProjection R k ≫ zeroSection R n)
        (LineBundleClass.mk (twistingSheaf R n m)) = 0 := by
  apply
    projectiveLine.intersectionNumber_baseChangeProjection_comp_of_pullback_eq_twistingSheafClass
  rw [LineBundleClass.pullback_mk,
    pullback_zeroSection_twistingSheaf,
    projectiveLine.twistingSheafClass_zero]

/-- The restriction of `f` to the zero section has degree `1`. -/
@[simp]
theorem intersectionNumber_baseChangeProjection_comp_zeroSection_fiberClass :
    LineBundleClass.intersectionNumber k
      (projectiveLine.baseChangeProjection R k ≫ zeroSection R n)
        (fiberClass R n) = 1 := by
  apply
    projectiveLine.intersectionNumber_baseChangeProjection_comp_of_pullback_eq_twistingSheafClass
  rw [pullback_zeroSection_fiberClass]

/-- The restriction of `s` to the zero section has degree `-n`. -/
@[simp]
theorem intersectionNumber_baseChangeProjection_comp_zeroSection_negativeSectionClass :
    LineBundleClass.intersectionNumber k
      (projectiveLine.baseChangeProjection R k ≫ zeroSection R n)
        (negativeSectionClass R n) = -(n : ℤ) := by
  apply
    projectiveLine.intersectionNumber_baseChangeProjection_comp_of_pullback_eq_twistingSheafClass
  rw [pullback_zeroSection_negativeSectionClass]

/-- The restriction of `𝒪(m)` to the infinity section has degree `m * n`. -/
@[simp]
theorem intersectionNumber_baseChangeProjection_comp_infinitySection_twistingSheaf (m : ℤ) :
    LineBundleClass.intersectionNumber k
      (projectiveLine.baseChangeProjection R k ≫ infinitySection R n)
        (LineBundleClass.mk (twistingSheaf R n m)) = m * n := by
  apply
    projectiveLine.intersectionNumber_baseChangeProjection_comp_of_pullback_eq_twistingSheafClass
  rw [LineBundleClass.pullback_mk,
    pullback_infinitySection_twistingSheaf]

/-- The restriction of `f` to the infinity section has degree `1`. -/
@[simp]
theorem intersectionNumber_baseChangeProjection_comp_infinitySection_fiberClass :
    LineBundleClass.intersectionNumber k
      (projectiveLine.baseChangeProjection R k ≫ infinitySection R n)
        (fiberClass R n) = 1 := by
  apply
    projectiveLine.intersectionNumber_baseChangeProjection_comp_of_pullback_eq_twistingSheafClass
  rw [pullback_infinitySection_fiberClass]

/-- The restriction of `s` to the infinity section has degree `0`. -/
@[simp]
theorem intersectionNumber_baseChangeProjection_comp_infinitySection_negativeSectionClass :
    LineBundleClass.intersectionNumber k
      (projectiveLine.baseChangeProjection R k ≫ infinitySection R n)
        (negativeSectionClass R n) = 0 := by
  apply
    projectiveLine.intersectionNumber_baseChangeProjection_comp_of_pullback_eq_twistingSheafClass
  rw [pullback_infinitySection_negativeSectionClass,
    projectiveLine.twistingSheafClass_zero]

/-- The restriction of `a s + b f` to the zero section has degree `b - n a`. -/
theorem intersectionNumber_baseChangeProjection_comp_zeroSection_zpow_mul_zpow (a b : ℤ) :
    LineBundleClass.intersectionNumber k
      (projectiveLine.baseChangeProjection R k ≫ zeroSection R n)
        (negativeSectionClass R n ^ a * fiberClass R n ^ b) =
      b - (n : ℤ) * a := by
  simp only [LineBundleClass.intersectionNumber_mul_of_isIntegral,
    LineBundleClass.intersectionNumber_zpow_of_isIntegral,
    intersectionNumber_baseChangeProjection_comp_zeroSection_negativeSectionClass,
    intersectionNumber_baseChangeProjection_comp_zeroSection_fiberClass]
  ring

/-- The restriction of `a s + b f` to the infinity section has degree `b`. -/
theorem intersectionNumber_baseChangeProjection_comp_infinitySection_zpow_mul_zpow (a b : ℤ) :
    LineBundleClass.intersectionNumber k
      (projectiveLine.baseChangeProjection R k ≫ infinitySection R n)
        (negativeSectionClass R n ^ a * fiberClass R n ^ b) = b := by
  simp only [LineBundleClass.intersectionNumber_mul_of_isIntegral,
    LineBundleClass.intersectionNumber_zpow_of_isIntegral,
    intersectionNumber_baseChangeProjection_comp_infinitySection_negativeSectionClass,
    intersectionNumber_baseChangeProjection_comp_infinitySection_fiberClass]
  ring

end Sections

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

variable (R k : Type u) [CommRing R] [Field k] [Algebra R k] (n : ℕ)

/-- Record restriction degrees on the fibre over infinity and the base-changed infinity section. -/
def picardRetraction : Additive (LineBundleClass (hirzebruchSurface R n)) →+ ℤ × ℤ :=
  (LineBundleClass.intersectionNumberHom k (fiberToTotalSpace R k n
    (projectiveLine.infinitySection k ≫ projectiveLine.baseChangeProjection R k))).prod
    (LineBundleClass.intersectionNumberHom k
      (projectiveLine.baseChangeProjection R k ≫ infinitySection R n))

@[simp] theorem picardRetraction_apply (L : Additive (LineBundleClass (hirzebruchSurface R n))) :
    picardRetraction R k n L =
      (LineBundleClass.intersectionNumber k (fiberToTotalSpace R k n
        (projectiveLine.infinitySection k ≫ projectiveLine.baseChangeProjection R k)) L.toMul,
       LineBundleClass.intersectionNumber k
         (projectiveLine.baseChangeProjection R k ≫ infinitySection R n) L.toMul) := by
  simp only [picardRetraction, AddMonoidHom.prod_apply, LineBundleClass.intersectionNumberHom_apply]

/-- The two degrees recover the Picard coordinates. -/
@[simp↓] theorem picardRetraction_apply_picardHom (p : ℤ × ℤ) :
    picardRetraction R k n (picardHom R n p) = p := by
  obtain ⟨a, b⟩ := p
  simp only [picardRetraction_apply, picardHom_apply, toMul_ofMul,
    intersectionNumber_fiberToTotalSpace_zpow_mul_zpow,
    intersectionNumber_baseChangeProjection_comp_infinitySection_zpow_mul_zpow]

/-- The restriction map splits the Picard coordinate homomorphism. -/
@[simp] theorem picardRetraction_comp_picardHom :
    (picardRetraction R k n).comp (picardHom R n) = AddMonoidHom.id (ℤ × ℤ) :=
  AddMonoidHom.ext (picardRetraction_apply_picardHom R k n)

/-- Over any nontrivial ring the two classes generate a free abelian subgroup of rank two. -/
theorem picardHom_injective (R : Type u) [CommRing R] [Nontrivial R] (n : ℕ) :
    Function.Injective (picardHom R n) := by
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal R
  let k := R ⧸ 𝔪
  let : Field k := Ideal.Quotient.field 𝔪
  exact Function.LeftInverse.injective (picardRetraction_apply_picardHom R k n)

end PicardSplitInjection

end TauCeti.AlgebraicGeometry.hirzebruchSurface
