/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
public import TauCeti.AlgebraicGeometry.CartierDivisor.Excision
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Restriction
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.LinearAlgebra.BilinearMap.IntLinear

/-!
# Bilinearity of the surface intersection pairing

On an integral proper scheme of dimension at most two with factorial local rings, the
intersection pairing on line-bundle classes is additive in each argument. Prime divisors
generate the Picard group, and intersection with each prime divisor is the degree of the
restricted line bundle on its integral curve
(`TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_primeDivisorClass_left`). Consequently
distinct prime divisors meet nonnegatively
(`TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_primeDivisorClass_nonneg_of_ne`), and the
intersection with the class of a Weil divisor `Σ nᵢ Cᵢ` is `Σ nᵢ (Cᵢ · -)`
(`TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_weilToLineBundleClassHom_left`, and
`TauCeti.AlgebraicGeometry.Chow.classIntersectionNumber_weilToLineBundleClassHom_right` on the
other side). A class of finite order in the Picard group is numerically trivial
(`TauCeti.AlgebraicGeometry.Chow.numericallyEquivalent_one_of_isOfFinOrder`).

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter V, Section 1.
* The Stacks Project, Tags 0BEU and 0BE9 (restriction to Cartier divisors and locally factorial
  schemes).
* The prime-divisor nonnegativity and Weil-divisor intersection formula follow
  [QPainleve's surface intersection theory](https://github.com/q-painleve-lean/QPainleve/blob/4699729cb2fef744c02c7a4af1414badd4ad43cb/QPainleve/AlgebraicGeometry/Chow/SurfaceIntersection.lean)
  (Apache-2.0).
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open _root_.AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

private lemma classIntersectionNumber_third_difference (a b c : LineBundleClass X) :
    classIntersectionNumber k X (a * c) b - classIntersectionNumber k X a b =
      classIntersectionNumber k X c (a * b) - classIntersectionNumber k X c a := by
  simp only [classIntersectionNumber_eq, mul_inv_rev]
  simp only [mul_comm, mul_left_comm, mul_assoc]
  ring

private def intersectionAdditiveClasses : Subgroup (LineBundleClass X) where
  carrier := {c | ∀ a b, classIntersectionNumber k X (a * c) b =
    classIntersectionNumber k X a b + classIntersectionNumber k X c b}
  one_mem' := by simp
  mul_mem' := by
    intro c d hc hd a b
    rw [← mul_assoc, hd, hc, hd]
    ring
  inv_mem' := by
    intro c hc a b
    have h := hc (a * c⁻¹) b
    have h₁ := hc c⁻¹ b
    simp only [inv_mul_cancel_right, inv_mul_cancel, classIntersectionNumber_one_left] at h h₁
    linarith

/-- The reduced closure of a codimension-one point of a scheme of dimension at most two is a
scheme of dimension at most one. -/
theorem topologicalKrullDim_subscheme_vanishingIdeal_le_one
    (hdim : topologicalKrullDim X ≤ 2) (η : CodimensionOnePoint X) :
    topologicalKrullDim
      (vanishingIdeal (⟨closure {(η : X)}, isClosed_closure⟩ : Closeds X)).subscheme ≤ 1 := by
  rw [← topologicalKrullDim_range_of_isPreimmersion (vanishingIdeal _).subschemeι,
    range_subschemeι, coe_support_vanishingIdeal]
  refine topologicalKrullDim_closure_singleton_le_of_not_isMax (d := 1) ?_ ?_
  · intro x
    exact WithBot.coe_le_coe.mp ((coheight_le_topologicalKrullDim x).trans hdim)
  · exact Order.coheight_ne_zero.mp (by simp [η.property])

private lemma primeDivisorSubscheme_relativeDimensionLE
    (hdim : topologicalKrullDim X ≤ 2) (η : CodimensionOnePoint X) :
    let I := vanishingIdeal (⟨closure {(η : X)}, isClosed_closure⟩ : Closeds X)
    RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of k)) :=
  (relativeDimensionLE_iff_of_field _).mpr
    (topologicalKrullDim_subscheme_vanishingIdeal_le_one hdim η)

variable [IsProper (X ↘ Spec (.of k))] [IsIntegral X]

omit [IsIntegral X] in
/-- A closed subscheme of a proper scheme over `k` is proper over `k`. -/
private lemma isProper_subscheme (I : X.IdealSheafData) :
    IsProper (I.subscheme ↘ Spec (.of k)) := by
  rw [over_eq_subschemeι_comp]
  infer_instance

variable [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- **Intersection with a prime divisor is the degree on it.** On an integral proper scheme
of dimension at most two with factorial local rings, the surface intersection of the class of the
prime divisor `C = closure {η}` with a line-bundle class `a` is the degree of `a` restricted to
`C`, with its reduced structure. -/
theorem classIntersectionNumber_primeDivisorClass_left [IsLocallyNoetherian X]
    (hdim : topologicalKrullDim X ≤ 2) (η : CodimensionOnePoint X) (a : LineBundleClass X) :
    classIntersectionNumber k X (LineBundleClass.primeDivisorClass η) a =
      LineBundleClass.intersectionNumber k
        (vanishingIdeal (⟨closure {(η : X)}, isClosed_closure⟩ : Closeds X)).subschemeι a := by
  rw [LineBundleClass.primeDivisorClass_def]
  exact classIntersectionNumber_inv_mk_toInvertibleSheaf k _
    (isEffectiveCartier_vanishingIdeal_closure_singleton η.property)
    (topologicalKrullDim_subscheme_vanishingIdeal_le_one hdim η) a

/-- The surface intersection of a line-bundle class `a` with the class of the prime divisor
`C = closure {η}` is the degree of `a` restricted to `C`; see
`classIntersectionNumber_primeDivisorClass_left`. -/
theorem classIntersectionNumber_primeDivisorClass_right [IsLocallyNoetherian X]
    (hdim : topologicalKrullDim X ≤ 2) (η : CodimensionOnePoint X) (a : LineBundleClass X) :
    classIntersectionNumber k X a (LineBundleClass.primeDivisorClass η) =
      LineBundleClass.intersectionNumber k
        (vanishingIdeal (⟨closure {(η : X)}, isClosed_closure⟩ : Closeds X)).subschemeι a := by
  rw [classIntersectionNumber_comm, classIntersectionNumber_primeDivisorClass_left k hdim]

private lemma primeClass_mem_intersectionAdditiveClasses [IsNoetherian X]
    (hdim : topologicalKrullDim X ≤ 2) (η : CodimensionOnePoint X) :
    LineBundleClass.primeDivisorClass η ∈ intersectionAdditiveClasses k (X := X) := by
  have := primeDivisorSubscheme_relativeDimensionLE k hdim η
  have := isProper_subscheme k (vanishingIdeal (⟨closure {(η : X)}, isClosed_closure⟩ : Closeds X))
  intro a b
  have h := classIntersectionNumber_third_difference k a b (LineBundleClass.primeDivisorClass η)
  rw [classIntersectionNumber_primeDivisorClass_left k hdim,
    classIntersectionNumber_primeDivisorClass_left k hdim,
    LineBundleClass.intersectionNumber_mul_of_isIntegral] at h
  rw [classIntersectionNumber_primeDivisorClass_left k hdim]
  linarith

private lemma intersectionAdditiveClasses_eq_top [IsNoetherian X]
    (hdim : topologicalKrullDim X ≤ 2) : intersectionAdditiveClasses k (X := X) = ⊤ := by
  apply top_unique
  intro a _
  obtain ⟨D, hD⟩ := Scheme.CartierDivisor.weilToLineBundleClassHom_surjective
    (X := X) (Additive.ofMul a)
  have hmem : (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul ∈
      intersectionAdditiveClasses k (X := X) := by
    clear hD
    induction D using Finsupp.induction_linear with
    | zero => simp only [map_zero, toMul_zero]; exact
        (intersectionAdditiveClasses k (X := X)).one_mem
    | add D E hD hE =>
      simpa only [map_add, toMul_add] using
        (intersectionAdditiveClasses k (X := X)).mul_mem hD hE
    | single η n =>
      rw [Scheme.CartierDivisor.weilToLineBundleClassHom_single, toMul_zsmul, toMul_ofMul,
        ← LineBundleClass.primeDivisorClass_def]
      exact (intersectionAdditiveClasses k (X := X)).zpow_mem
        (primeClass_mem_intersectionAdditiveClasses k hdim η) n
  simpa only [hD, toMul_ofMul] using hmem

/-- The surface intersection pairing is additive in its first line-bundle class on a proper
integral scheme of dimension at most two with factorial local rings. -/
theorem classIntersectionNumber_mul_left (hdim : topologicalKrullDim X ≤ 2)
    (a b c : LineBundleClass X) :
    classIntersectionNumber k X (a * b) c =
      classIntersectionNumber k X a c + classIntersectionNumber k X b c := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have hb : b ∈ intersectionAdditiveClasses k (X := X) := by
    rw [intersectionAdditiveClasses_eq_top k hdim]
    trivial
  exact hb a c

/-- The surface intersection pairing is additive in its second line-bundle class on a proper
integral scheme of dimension at most two with factorial local rings. -/
theorem classIntersectionNumber_mul_right (hdim : topologicalKrullDim X ≤ 2)
    (a b c : LineBundleClass X) :
    classIntersectionNumber k X a (b * c) =
      classIntersectionNumber k X a b + classIntersectionNumber k X a c := by
  rw [classIntersectionNumber_comm, classIntersectionNumber_mul_left k hdim,
    classIntersectionNumber_comm b a, classIntersectionNumber_comm c a]

/-- The integral intersection form on the Picard group of a proper integral scheme
of dimension at most two with factorial local rings. -/
noncomputable def classIntersectionForm (hdim : topologicalKrullDim X ≤ 2) :
    LinearMap.BilinForm ℤ (Additive (LineBundleClass X)) :=
  (AddMonoidHom.mk'
    (fun a : Additive (LineBundleClass X) ↦ AddMonoidHom.mk'
      (fun b : Additive (LineBundleClass X) ↦ classIntersectionNumber k X a.toMul b.toMul)
      (fun b c ↦ classIntersectionNumber_mul_right k hdim a.toMul b.toMul c.toMul))
    (fun a b ↦ AddMonoidHom.ext fun c ↦
      classIntersectionNumber_mul_left k hdim a.toMul b.toMul c.toMul)).toIntLinearMap₂

@[simp]
theorem classIntersectionForm_apply (hdim : topologicalKrullDim X ≤ 2)
    (a b : Additive (LineBundleClass X)) :
    classIntersectionForm k hdim a b = classIntersectionNumber k X a.toMul b.toMul := by
  simp [classIntersectionForm]

/-- The integral intersection form on the Picard group is symmetric. -/
theorem classIntersectionForm_isSymm (hdim : topologicalKrullDim X ≤ 2) :
    (classIntersectionForm k hdim).IsSymm :=
  ⟨fun a b ↦ by simpa only [classIntersectionForm_apply] using
    classIntersectionNumber_comm (k := k) a.toMul b.toMul⟩

/-- The surface intersection pairing scales by `n` when its first class is raised to the power
`n`. -/
theorem classIntersectionNumber_zpow_left (hdim : topologicalKrullDim X ≤ 2)
    (a b : LineBundleClass X) (n : ℤ) :
    classIntersectionNumber k X (a ^ n) b = n * classIntersectionNumber k X a b := by
  have h := LinearMap.map_smul₂ (classIntersectionForm k hdim) n (Additive.ofMul a)
    (Additive.ofMul b)
  rwa [classIntersectionForm_apply, classIntersectionForm_apply, toMul_zsmul, toMul_ofMul,
    toMul_ofMul, smul_eq_mul] at h

/-- The surface intersection pairing scales by `n` when its second class is raised to the power
`n`. -/
theorem classIntersectionNumber_zpow_right (hdim : topologicalKrullDim X ≤ 2)
    (a b : LineBundleClass X) (n : ℤ) :
    classIntersectionNumber k X a (b ^ n) = n * classIntersectionNumber k X a b := by
  rw [classIntersectionNumber_comm, classIntersectionNumber_zpow_left k hdim,
    classIntersectionNumber_comm]

/-- The surface intersection number with an inverse class is the negative of the intersection
number. -/
theorem classIntersectionNumber_inv_right (hdim : topologicalKrullDim X ≤ 2)
    (a b : LineBundleClass X) :
    classIntersectionNumber k X a b⁻¹ = -classIntersectionNumber k X a b := by
  rw [← zpow_neg_one, classIntersectionNumber_zpow_right k hdim]
  ring

/-- The surface intersection number with an inverse class is the negative of the intersection
number. -/
theorem classIntersectionNumber_inv_left (hdim : topologicalKrullDim X ≤ 2)
    (a b : LineBundleClass X) :
    classIntersectionNumber k X a⁻¹ b = -classIntersectionNumber k X a b := by
  rw [classIntersectionNumber_comm, classIntersectionNumber_inv_right k hdim,
    classIntersectionNumber_comm]

/-- The surface intersection number is unchanged when both classes are inverted. -/
theorem classIntersectionNumber_inv_inv (hdim : topologicalKrullDim X ≤ 2)
    (a b : LineBundleClass X) :
    classIntersectionNumber k X a⁻¹ b⁻¹ = classIntersectionNumber k X a b := by
  rw [classIntersectionNumber_inv_left k hdim, classIntersectionNumber_inv_right k hdim, neg_neg]

/-- **Torsion classes are numerically trivial.** On an integral proper scheme of dimension at
most two with factorial local rings, a line-bundle class of finite order, such as the canonical
class of an Enriques surface, has intersection number zero with every class. -/
theorem numericallyEquivalent_one_of_isOfFinOrder (hdim : topologicalKrullDim X ≤ 2)
    {a : LineBundleClass X} (ha : IsOfFinOrder a) : NumericallyEquivalent k X a 1 := by
  obtain ⟨n, hn, hpow⟩ := ha.exists_pow_eq_one
  refine numericallyEquivalent_one_right.2 fun b ↦ ?_
  -- By bilinearity, `n (a · b) = aⁿ · b = 1 · b = 0`.
  have h := classIntersectionNumber_zpow_left k hdim a b n
  rw [zpow_natCast, hpow, classIntersectionNumber_one_left] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hn.ne')

/-- **Distinct prime divisors meet nonnegatively.** On an integral proper scheme of dimension
at most two with factorial local rings, the surface intersection of the classes of two distinct
prime divisors is nonnegative: it is the length over `k` of their scheme-theoretic intersection. -/
theorem classIntersectionNumber_primeDivisorClass_nonneg_of_ne [IsLocallyNoetherian X]
    (hdim : topologicalKrullDim X ≤ 2) {η η' : CodimensionOnePoint X} (hne : η ≠ η') :
    0 ≤ classIntersectionNumber k X (LineBundleClass.primeDivisorClass η)
      (LineBundleClass.primeDivisorClass η') := by
  have := primeDivisorSubscheme_relativeDimensionLE k hdim η
  have := isProper_subscheme k (vanishingIdeal (⟨closure {(η : X)}, isClosed_closure⟩ : Closeds X))
  rw [classIntersectionNumber_primeDivisorClass_left k hdim, LineBundleClass.primeDivisorClass_def]
  exact LineBundleClass.intersectionNumber_inv_mk_toInvertibleSheaf_nonneg_of_ne k hne

/-- **Intersection with a Weil divisor.** On an integral proper scheme of dimension at most
two with factorial local rings, the surface intersection of the class of a Weil divisor
`D = Σ nᵢ Cᵢ` with a line-bundle class `a` is `Σ nᵢ (Cᵢ · a)`. -/
theorem classIntersectionNumber_weilToLineBundleClassHom_left [IsNoetherian X]
    (hdim : topologicalKrullDim X ≤ 2) (D : SchemeWeilDivisor X) (a : LineBundleClass X) :
    classIntersectionNumber k X (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul a =
      D.sum fun η n ↦ n * classIntersectionNumber k X (LineBundleClass.primeDivisorClass η) a := by
  let f := ((classIntersectionForm k hdim).flip (Additive.ofMul a)).toAddMonoidHom.comp
    (Scheme.CartierDivisor.weilToLineBundleClassHom X)
  have hf (E : SchemeWeilDivisor X) : f E = classIntersectionNumber k X
      (Scheme.CartierDivisor.weilToLineBundleClassHom X E).toMul a := by
    simp [f]
  rw [← hf]
  conv_lhs => rw [← Finsupp.sum_single D]
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun η _ ↦ ?_
  rw [hf, Scheme.CartierDivisor.weilToLineBundleClassHom_single, toMul_zsmul, toMul_ofMul,
    ← LineBundleClass.primeDivisorClass_def, classIntersectionNumber_zpow_left k hdim]

/-- **Intersection with a Weil divisor, on the right.** On an integral proper scheme of
dimension at most two with factorial local rings, the surface intersection of a line-bundle class
`a` with the class of a Weil divisor `D = Σ nᵢ Cᵢ` is `Σ nᵢ (a · Cᵢ)`. -/
theorem classIntersectionNumber_weilToLineBundleClassHom_right [IsNoetherian X]
    (hdim : topologicalKrullDim X ≤ 2) (a : LineBundleClass X) (D : SchemeWeilDivisor X) :
    classIntersectionNumber k X a (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul =
      D.sum fun η n ↦ n * classIntersectionNumber k X a (LineBundleClass.primeDivisorClass η) := by
  rw [classIntersectionNumber_comm, classIntersectionNumber_weilToLineBundleClassHom_left k hdim]
  exact Finsupp.sum_congr fun η _ ↦ by rw [classIntersectionNumber_comm]

end TauCeti.AlgebraicGeometry.Chow
