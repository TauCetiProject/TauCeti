/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Fiber
public import TauCeti.AlgebraicGeometry.Surfaces.Hirzebruch.Basic
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic

/-!
# Fibres and restriction degrees on Hirzebruch surfaces

Let `F_n = ℙ(𝒪 ⊕ 𝒪(n))` over a field `k`, with projection `π : F_n ⟶ ℙ¹_k`. Write
`f = π^* [𝒪_{ℙ¹}(1)]` and `s = [𝒪(1)] - n f` in the Picard group. We choose a parametrization
of the fibre over any `p : Spec k ⟶ ℙ¹_k` by `ℙ¹_k`. For a `k`-rational point, the resulting
map to the surface is a closed immersion.

For each class `a s + b f`, the degree of the pullback is `b - n a` along the zero section,
`b` along the infinity section and `a` along each parametrized fibre. These computations give
a retraction of `hirzebruchSurface.picardIncl : ℤ × ℤ →+ Additive (LineBundleClass F_n)`.

Here `LineBundleClass.intersectionNumber` measures degree along a morphism from a curve.
Identifying `s` and `f` with the Cartier divisors of the section and fibre, and computing
the surface pairing on Picard classes, remain separate steps.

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

section Fibres

variable (k : Type u) [Field k] (n : ℕ)

/-- A chosen, noncanonical isomorphism identifying the fibre over a point
`p : Spec k ⟶ ℙ¹_k` (presented as the projective bundle of `p^*(𝒪 ⊕ 𝒪(n))` over `Spec k`) with
the projective line `ℙ¹_k`. -/
def fiberIso (p : Spec (.of k) ⟶ projectiveLine k) :
    projectiveLine k ≅
      projectiveBundle (Spec (.of k))
        ((QuasicoherentSheaf.pullback p).obj
          ⟨(bundle k n).obj.obj, inferInstance⟩).obj :=
  projectiveBundle.fiberIso k (bundle k n) p

/-- The fibre inclusion over `p`, parametrized by the choice of `fiberIso`. -/
def fiberInclusion (p : Spec (.of k) ⟶ projectiveLine k) :
    projectiveLine k ⟶ hirzebruchSurface k n :=
  projectiveBundle.fiberInclusion k (bundle k n) p

/-- The parametrization of the fibre commutes with the maps to `Spec k`. -/
theorem fiberIso_hom_projection (p : Spec (.of k) ⟶ projectiveLine k) :
    (fiberIso k n p).hom ≫ projectiveBundle.projection (Spec (.of k))
      ((QuasicoherentSheaf.pullback p).obj ⟨(bundle k n).obj.obj, inferInstance⟩).obj =
        projectiveLine k ↘ Spec (.of k) := by
  exact projectiveBundle.fiberIso_hom_projection k (bundle k n) p

/-- The fibre inclusion over `p` composes with the ruling projection to the constant map at `p`. -/
@[reassoc (attr := simp)]
theorem fiberInclusion_projection (p : Spec (.of k) ⟶ projectiveLine k) :
    fiberInclusion k n p ≫ projection k n = (projectiveLine k ↘ Spec (.of k)) ≫ p := by
  rw [projection_def]
  exact projectiveBundle.fiberInclusion_projection k (bundle k n) p

/-- The parametrized fibre and the ruling projection form a cartesian square over `p`. -/
theorem isPullback_fiberInclusion (p : Spec (.of k) ⟶ projectiveLine k) :
    IsPullback (fiberInclusion k n p) (projectiveLine k ↘ Spec (.of k)) (projection k n) p := by
  rw [projection_def]
  exact projectiveBundle.isPullback_fiberInclusion k (bundle k n) p

/-- For a `k`-rational point `p`, the fibre inclusion `ℙ¹_k ⟶ F_n` is a morphism over `Spec k`. -/
@[reassoc]
theorem fiberInclusion_over {p : Spec (.of k) ⟶ projectiveLine k}
    (hp : p ≫ (projectiveLine k ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    fiberInclusion k n p ≫ (hirzebruchSurface k n ↘ Spec (.of k)) =
      projectiveLine k ↘ Spec (.of k) := by
  rw [over_eq, fiberInclusion_projection_assoc, hp, Category.comp_id]

/-- For a `k`-rational point `p`, the fibre inclusion `ℙ¹_k ⟶ F_n` is a closed immersion. -/
theorem isClosedImmersion_fiberInclusion {p : Spec (.of k) ⟶ projectiveLine k}
    (hp : p ≫ (projectiveLine k ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) :
    IsClosedImmersion (fiberInclusion k n p) := by
  have : IsClosedImmersion p := p.isClosedImmersion_of_comp_eq_id hp
  exact projectiveBundle.isClosedImmersion_fiberInclusion k (bundle k n) p


/-- Pulling back `𝒪(1)` to the parametrized fibre over any `p` gives `𝒪_{ℙ¹}(1)`. -/
@[simp]
theorem pullback_fiberInclusion_twistingSheaf_one
    (p : Spec (.of k) ⟶ projectiveLine k) :
    LineBundleClass.mk ((InvertibleSheaf.pullback (fiberInclusion k n p)).obj
        (twistingSheaf k n 1)) =
      projectiveLine.twistingSheafClass k 1 := by
  rw [twistingSheaf_def, projectiveLine.twistingSheafClass_eq_mk]
  exact projectiveBundle.pullback_fiberInclusion_twistingSheaf_one k (bundle k n) p
    inferInstance

/-- The pullback of the fibre class `f` to the parametrized fibre over any `p` is trivial. -/
@[simp]
theorem pullback_fiberInclusion_fiberClass (p : Spec (.of k) ⟶ projectiveLine k) :
    LineBundleClass.pullback (fiberInclusion k n p) (fiberClass k n) = 1 := by
  rw [fiberClass_def, LineBundleClass.pullback_comp,
    fiberInclusion_projection, ← LineBundleClass.pullback_comp,
    Subsingleton.elim (LineBundleClass.pullback p (projectiveLine.twistingSheafClass k 1)) 1,
    LineBundleClass.pullback_one]

/-- Pulling back `s = [𝒪(1)] - n f` to the parametrized fibre over any `p` gives `𝒪_{ℙ¹}(1)`. -/
@[simp]
theorem pullback_fiberInclusion_negativeSectionClass
    (p : Spec (.of k) ⟶ projectiveLine k) :
    LineBundleClass.pullback (fiberInclusion k n p)
        (negativeSectionClass k n) =
      projectiveLine.twistingSheafClass k 1 := by
  rw [negativeSectionClass_def, LineBundleClass.pullback_mul,
    LineBundleClass.pullback_pow, LineBundleClass.pullback_inv,
    LineBundleClass.pullback_mk, pullback_fiberInclusion_twistingSheaf_one,
    pullback_fiberInclusion_fiberClass, inv_one, one_pow, mul_one]

end Fibres

/-! ### Degrees of restrictions to the sections and fibres of `F_n` -/

section IntersectionNumbers

variable (k : Type u) [Field k] (n : ℕ)

/-- The restriction of `𝒪(1)` to the zero section has degree `0`. -/
@[simp]
theorem intersectionNumber_sectionZero_twistingSheaf_one :
    LineBundleClass.intersectionNumber k (sectionZero k n)
        (LineBundleClass.mk (twistingSheaf k n 1)) = 0 := by
  rw [LineBundleClass.intersectionNumber_def, LineBundleClass.pullback_mk,
    pullback_sectionZero_twistingSheaf_one,
    projectiveLine.eulerDegree_twistingSheafClass]

/-- The restriction of `f` to the zero section has degree `1`. -/
@[simp]
theorem intersectionNumber_sectionZero_fiberClass :
    LineBundleClass.intersectionNumber k (sectionZero k n)
        (fiberClass k n) = 1 := by
  rw [LineBundleClass.intersectionNumber_def, pullback_sectionZero_fiberClass,
    projectiveLine.eulerDegree_twistingSheafClass]

/-- The restriction of `s` to the zero section has degree `-n`. -/
@[simp]
theorem intersectionNumber_sectionZero_negativeSectionClass :
    LineBundleClass.intersectionNumber k (sectionZero k n)
        (negativeSectionClass k n) = -(n : ℤ) := by
  rw [LineBundleClass.intersectionNumber_def, pullback_sectionZero_negativeSectionClass,
    projectiveLine.eulerDegree_twistingSheafClass]

/-- The restriction of `𝒪(1)` to the infinity section has degree `n`. -/
@[simp]
theorem intersectionNumber_sectionInf_twistingSheaf_one :
    LineBundleClass.intersectionNumber k (sectionInf k n)
        (LineBundleClass.mk (twistingSheaf k n 1)) = (n : ℤ) := by
  rw [LineBundleClass.intersectionNumber_def, LineBundleClass.pullback_mk,
    pullback_sectionInf_twistingSheaf_one,
    projectiveLine.eulerDegree_twistingSheafClass]

/-- The restriction of `f` to the infinity section has degree `1`. -/
@[simp]
theorem intersectionNumber_sectionInf_fiberClass :
    LineBundleClass.intersectionNumber k (sectionInf k n)
        (fiberClass k n) = 1 := by
  rw [LineBundleClass.intersectionNumber_def, pullback_sectionInf_fiberClass,
    projectiveLine.eulerDegree_twistingSheafClass]

/-- The restriction of `s` to the infinity section has degree `0`. -/
@[simp]
theorem intersectionNumber_sectionInf_negativeSectionClass :
    LineBundleClass.intersectionNumber k (sectionInf k n)
        (negativeSectionClass k n) = 0 := by
  rw [LineBundleClass.intersectionNumber_def, pullback_sectionInf_negativeSectionClass,
    projectiveLine.eulerDegree_twistingSheafClass]

/-- The restriction of `𝒪(1)` to the parametrized fibre over any `p` has degree `1`. -/
@[simp]
theorem intersectionNumber_fiberInclusion_twistingSheaf_one
    (p : Spec (.of k) ⟶ projectiveLine k) :
    LineBundleClass.intersectionNumber k (fiberInclusion k n p)
        (LineBundleClass.mk (twistingSheaf k n 1)) = 1 := by
  rw [LineBundleClass.intersectionNumber_def, LineBundleClass.pullback_mk,
    pullback_fiberInclusion_twistingSheaf_one,
    projectiveLine.eulerDegree_twistingSheafClass]

/-- The restriction of `f` to the parametrized fibre over any `p` has degree `0`. -/
@[simp]
theorem intersectionNumber_fiberInclusion_fiberClass
    (p : Spec (.of k) ⟶ projectiveLine k) :
    LineBundleClass.intersectionNumber k (fiberInclusion k n p)
        (fiberClass k n) = 0 := by
  rw [LineBundleClass.intersectionNumber_def, pullback_fiberInclusion_fiberClass,
    LineBundleClass.eulerDegree_one]

/-- The restriction of `s` to the parametrized fibre over any `p` has degree `1`. -/
@[simp]
theorem intersectionNumber_fiberInclusion_negativeSectionClass
    (p : Spec (.of k) ⟶ projectiveLine k) :
    LineBundleClass.intersectionNumber k (fiberInclusion k n p)
        (negativeSectionClass k n) = 1 := by
  rw [LineBundleClass.intersectionNumber_def,
    pullback_fiberInclusion_negativeSectionClass,
    projectiveLine.eulerDegree_twistingSheafClass]

/-- The restriction of `a s + b f` to the zero section has degree `b - n a`. -/
theorem intersectionNumber_sectionZero_zpow_mul_zpow (a b : ℤ) :
    LineBundleClass.intersectionNumber k (sectionZero k n)
        (negativeSectionClass k n ^ a * fiberClass k n ^ b) =
      b - (n : ℤ) * a := by
  rw [LineBundleClass.intersectionNumber_mul_of_isIntegral,
    LineBundleClass.intersectionNumber_zpow_of_isIntegral,
    LineBundleClass.intersectionNumber_zpow_of_isIntegral,
    intersectionNumber_sectionZero_negativeSectionClass,
    intersectionNumber_sectionZero_fiberClass]
  ring

/-- The restriction of `a s + b f` to the infinity section has degree `b`. -/
theorem intersectionNumber_sectionInf_zpow_mul_zpow (a b : ℤ) :
    LineBundleClass.intersectionNumber k (sectionInf k n)
        (negativeSectionClass k n ^ a * fiberClass k n ^ b) = b := by
  rw [LineBundleClass.intersectionNumber_mul_of_isIntegral,
    LineBundleClass.intersectionNumber_zpow_of_isIntegral,
    LineBundleClass.intersectionNumber_zpow_of_isIntegral,
    intersectionNumber_sectionInf_negativeSectionClass,
    intersectionNumber_sectionInf_fiberClass]
  ring

/-- The restriction of `a s + b f` to the parametrized fibre over any `p` has degree `a`. -/
theorem intersectionNumber_fiberInclusion_zpow_mul_zpow
    (p : Spec (.of k) ⟶ projectiveLine k) (a b : ℤ) :
    LineBundleClass.intersectionNumber k (fiberInclusion k n p)
        (negativeSectionClass k n ^ a * fiberClass k n ^ b) = a := by
  rw [LineBundleClass.intersectionNumber_mul_of_isIntegral,
    LineBundleClass.intersectionNumber_zpow_of_isIntegral,
    LineBundleClass.intersectionNumber_zpow_of_isIntegral,
    intersectionNumber_fiberInclusion_negativeSectionClass,
    intersectionNumber_fiberInclusion_fiberClass]
  ring

end IntersectionNumbers

/-! ### Split injection `ℤ × ℤ ↪ Pic(F_n)` -/

section PicardSplitInjection

/-- The homomorphism `ℤ × ℤ →+ Additive (Pic(F_n))` sending `(a, b)` to `a s + b f`. -/
def picardIncl (R : Type u) [CommRing R] (n : ℕ) :
    ℤ × ℤ →+ Additive (LineBundleClass (hirzebruchSurface R n)) :=
  (zmultiplesHom _ (Additive.ofMul (negativeSectionClass R n))).coprod
    (zmultiplesHom _ (Additive.ofMul (fiberClass R n)))

@[simp] theorem picardIncl_apply (R : Type u) [CommRing R] (n : ℕ) (a b : ℤ) :
    picardIncl R n (a, b) =
      Additive.ofMul (negativeSectionClass R n ^ a * fiberClass R n ^ b) := by
  simp only [picardIncl, AddMonoidHom.coprod_apply, zmultiplesHom_apply,
    ofMul_mul, ofMul_zpow]

/-- Recover coordinates as `(a, d + n a)`, where `a` and `d` are the degrees of the restrictions
to the fibre over infinity and to the zero section, respectively. -/
def picardRetract (k : Type u) [Field k] (n : ℕ) :
    Additive (LineBundleClass (hirzebruchSurface k n)) →+ ℤ × ℤ :=
  let a := LineBundleClass.intersectionNumberHom k
    (fiberInclusion k n (projectiveLine.infinitySection k))
  let b := LineBundleClass.intersectionNumberHom k (sectionZero k n)
  a.prod (b + n • a)

@[simp] theorem picardRetract_apply (k : Type u) [Field k] (n : ℕ)
    (L : Additive (LineBundleClass (hirzebruchSurface k n))) :
    picardRetract k n L =
      (LineBundleClass.intersectionNumber k (fiberInclusion k n (projectiveLine.infinitySection k))
        L.toMul,
       LineBundleClass.intersectionNumber k (sectionZero k n) L.toMul +
         (n : ℤ) * LineBundleClass.intersectionNumber k
           (fiberInclusion k n (projectiveLine.infinitySection k)) L.toMul) := by
  simp only [picardRetract, AddMonoidHom.prod_apply, AddMonoidHom.add_apply,
    AddMonoidHom.nsmul_apply, nsmul_eq_mul, LineBundleClass.intersectionNumberHom_apply]

/-- The retraction `picardRetract` is a left inverse to `picardIncl`. -/
@[simp]
theorem picardRetract_comp_picardIncl (k : Type u) [Field k] (n : ℕ) :
    (picardRetract k n).comp (picardIncl k n) = AddMonoidHom.id (ℤ × ℤ) := by
  ext ⟨a, b⟩ <;>
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, picardIncl_apply,
      picardRetract_apply, toMul_ofMul, intersectionNumber_fiberInclusion_zpow_mul_zpow,
      intersectionNumber_sectionZero_zpow_mul_zpow]
  ring

/-- Evaluating the retraction on `a s + b f` recovers `(a, b)`. -/
theorem picardRetract_apply_picardIncl (k : Type u) [Field k] (n : ℕ) (a b : ℤ) :
    picardRetract k n (picardIncl k n (a, b)) = (a, b) :=
  DFunLike.congr_fun (picardRetract_comp_picardIncl k n) (a, b)

/-- Over any field `k`, the classes `s` and `f` generate a free abelian subgroup of rank two in
`Pic(F_n)`. -/
theorem picardIncl_injective (k : Type u) [Field k] (n : ℕ) :
    Function.Injective (picardIncl k n) :=
  Function.LeftInverse.injective (g := picardRetract k n)
    (fun p ↦ DFunLike.congr_fun (picardRetract_comp_picardIncl k n) p)

end PicardSplitInjection

end TauCeti.AlgebraicGeometry.hirzebruchSurface
