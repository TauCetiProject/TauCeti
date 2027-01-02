/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
public import TauCeti.AlgebraicGeometry.CartierDivisor.Excision
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Restriction
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Comparison
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.LinearAlgebra.BilinearMap.IntLinear

/-!
# Bilinearity of the surface intersection pairing

On a proper scheme `X` of dimension at most two over a field, the intersection pairing on
line-bundle classes is additive in each argument. The scheme need not be reduced, irreducible or
regular: the pairing is the numerical intersection number of two classes
(`LineBundleClass.eulerIntersectionNumber_eq_classIntersectionNumber`), a coefficient of the
numerical polynomial `χ(X, L₁^{n₁} ⊗ L₂^{n₂})`, whose total degree is at most two by Snapper's
theorem. So a class of finite order in the Picard group is numerically trivial, and the pairing
descends to a nondegenerate symmetric bilinear form on the torsion-free group `Chow.Num k X` of
numerical classes.

If moreover `X` is integral with factorial local rings, intersection with a prime divisor is the
degree of the restricted line bundle on its integral curve. Hence distinct prime divisors meet
nonnegatively, and the intersection with the class of a Weil divisor `Σ nᵢ Cᵢ` is `Σ nᵢ (Cᵢ · -)`.

## Main declarations

* `Chow.classIntersectionNumber_mul_left`, `Chow.classIntersectionNumber_mul_right`: bilinearity;
  `Chow.classIntersectionForm`: the pairing as a bilinear form on the Picard group.
* `Chow.numericallyEquivalent_pow_pow_iff`: `aⁿ ≡ bⁿ` with `n ≠ 0` exactly when `a ≡ b`;
  `Chow.numericallyEquivalent_one_of_isOfFinOrder`: torsion classes are numerically trivial.
* `Chow.Num.intersectionForm`: the pairing as a bilinear form on numerical classes, symmetric
  (`Chow.Num.intersectionForm_isSymm`) and nondegenerate
  (`Chow.Num.intersectionForm_nondegenerate`).
* `Chow.Num.hasUniqueRoots`: the group of numerical classes is torsion-free.
* `Chow.classIntersectionNumber_primeDivisorClass_left`: intersection with a prime divisor;
  `Chow.classIntersectionNumber_primeDivisorClass_nonneg_of_ne`: distinct prime divisors.
* `Chow.classIntersectionNumber_weilToLineBundleClassHom_left` and
  `Chow.classIntersectionNumber_weilToLineBundleClassHom_right`: intersection with a Weil divisor.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter V, Section 1.
* The Stacks Project, Tag 0BER (additivity) and Tags 0BEU and 0BE9 (restriction to Cartier divisors
  and locally factorial schemes).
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

variable [IsProper (X ↘ Spec (.of k))]

/-- The surface intersection pairing is additive in its first line-bundle class on a proper scheme
of dimension at most two. -/
@[stacks 0BER "for d = 2 and F = 𝒪_X"]
theorem classIntersectionNumber_mul_left (hdim : topologicalKrullDim X ≤ 2)
    (a b c : LineBundleClass X) :
    classIntersectionNumber k X (a * b) c =
      classIntersectionNumber k X a c + classIntersectionNumber k X b c := by
  have hX : topologicalKrullDim X ≤ Fintype.card (Fin 2) := by simpa using hdim
  have hupdate (d : LineBundleClass X) : Function.update ![a, c] 0 d = ![d, c] := by
    ext i
    fin_cases i <;> simp
  simpa only [hupdate, LineBundleClass.eulerIntersectionNumber_eq_classIntersectionNumber k hdim]
    using LineBundleClass.eulerIntersectionNumber_update_mul k hX ![a, c] 0 a b

/-- The surface intersection pairing is additive in its second line-bundle class on a proper
scheme of dimension at most two. -/
theorem classIntersectionNumber_mul_right (hdim : topologicalKrullDim X ≤ 2)
    (a b c : LineBundleClass X) :
    classIntersectionNumber k X a (b * c) =
      classIntersectionNumber k X a b + classIntersectionNumber k X a c := by
  rw [classIntersectionNumber_comm, classIntersectionNumber_mul_left k hdim,
    classIntersectionNumber_comm b a, classIntersectionNumber_comm c a]

/-- The integral intersection form on the Picard group of a proper scheme of dimension at most
two. -/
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

/-- **Torsion-freeness of numerical equivalence.** On a proper scheme of dimension at most two,
`aⁿ` and `bⁿ` are numerically equivalent for some `n ≠ 0` exactly when `a` and `b` are. -/
theorem numericallyEquivalent_pow_pow_iff (hdim : topologicalKrullDim X ≤ 2) {n : ℕ} (hn : n ≠ 0)
    {a b : LineBundleClass X} :
    NumericallyEquivalent k X (a ^ n) (b ^ n) ↔ NumericallyEquivalent k X a b := by
  -- By bilinearity, `aⁿ · c = n (a · c)`, and `n` can be cancelled in `ℤ`.
  simp only [numericallyEquivalent_iff, ← zpow_natCast, classIntersectionNumber_zpow_left k hdim,
    mul_right_inj' (Int.natCast_ne_zero.mpr hn)]

/-- **Torsion classes are numerically trivial.** On a proper scheme of dimension at most two, a
line-bundle class of finite order, such as the canonical class of an Enriques surface, has
intersection number zero with every class. -/
theorem numericallyEquivalent_one_of_isOfFinOrder (hdim : topologicalKrullDim X ≤ 2)
    {a : LineBundleClass X} (ha : IsOfFinOrder a) : NumericallyEquivalent k X a 1 := by
  obtain ⟨n, hn, hpow⟩ := ha.exists_pow_eq_one
  rw [← numericallyEquivalent_pow_pow_iff k hdim hn.ne', hpow, one_pow]

namespace Num

/-- The intersection pairing on numerical classes is additive in its first argument. -/
theorem intersectionNumber_mul_left (hdim : topologicalKrullDim X ≤ 2) (x y z : Num k X) :
    intersectionNumber k X (x * y) z =
      intersectionNumber k X x z + intersectionNumber k X y z := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  obtain ⟨b, rfl⟩ := mk_surjective y
  obtain ⟨c, rfl⟩ := mk_surjective z
  simp only [← mk_mul, intersectionNumber_mk_mk, classIntersectionNumber_mul_left k hdim]

/-- The intersection pairing on numerical classes is additive in its second argument. -/
theorem intersectionNumber_mul_right (hdim : topologicalKrullDim X ≤ 2) (x y z : Num k X) :
    intersectionNumber k X x (y * z) =
      intersectionNumber k X x y + intersectionNumber k X x z := by
  simp only [intersectionNumber_comm x, intersectionNumber_mul_left k hdim]

/-- The intersection pairing on numerical classes scales by `n` when its first argument is raised
to the power `n`. -/
theorem intersectionNumber_zpow_left (hdim : topologicalKrullDim X ≤ 2) (x y : Num k X) (n : ℤ) :
    intersectionNumber k X (x ^ n) y = n * intersectionNumber k X x y := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  obtain ⟨b, rfl⟩ := mk_surjective y
  simp only [← mk_zpow, intersectionNumber_mk_mk, classIntersectionNumber_zpow_left k hdim]

/-- The intersection pairing on numerical classes scales by `n` when its second argument is raised
to the power `n`. -/
theorem intersectionNumber_zpow_right (hdim : topologicalKrullDim X ≤ 2) (x y : Num k X) (n : ℤ) :
    intersectionNumber k X x (y ^ n) = n * intersectionNumber k X x y := by
  simp only [intersectionNumber_comm x, intersectionNumber_zpow_left k hdim]

/-- The intersection number of an inverse numerical class is the negative of the intersection
number. -/
theorem intersectionNumber_inv_left (hdim : topologicalKrullDim X ≤ 2) (x y : Num k X) :
    intersectionNumber k X x⁻¹ y = -intersectionNumber k X x y := by
  simpa using intersectionNumber_zpow_left k hdim x y (-1)

/-- The intersection number with an inverse numerical class is the negative of the intersection
number. -/
theorem intersectionNumber_inv_right (hdim : topologicalKrullDim X ≤ 2) (x y : Num k X) :
    intersectionNumber k X x y⁻¹ = -intersectionNumber k X x y := by
  simpa using intersectionNumber_zpow_right k hdim x y (-1)

/-- The integral intersection form on the group of numerical classes of a proper scheme of
dimension at most two, written additively. -/
noncomputable def intersectionForm (hdim : topologicalKrullDim X ≤ 2) :
    LinearMap.BilinForm ℤ (Additive (Num k X)) :=
  (AddMonoidHom.mk'
    (fun x : Additive (Num k X) ↦ AddMonoidHom.mk'
      (fun y : Additive (Num k X) ↦ intersectionNumber k X x.toMul y.toMul)
      (fun y z ↦ intersectionNumber_mul_right k hdim x.toMul y.toMul z.toMul))
    (fun x y ↦ AddMonoidHom.ext fun z ↦
      intersectionNumber_mul_left k hdim x.toMul y.toMul z.toMul)).toIntLinearMap₂

@[simp]
theorem intersectionForm_apply (hdim : topologicalKrullDim X ≤ 2) (x y : Additive (Num k X)) :
    intersectionForm k hdim x y = intersectionNumber k X x.toMul y.toMul := by
  simp [intersectionForm]

/-- The intersection form on numerical classes is symmetric. -/
theorem intersectionForm_isSymm (hdim : topologicalKrullDim X ≤ 2) :
    (intersectionForm k hdim).IsSymm :=
  ⟨fun x y ↦ by simpa only [intersectionForm_apply] using intersectionNumber_comm x.toMul y.toMul⟩

/-- **The intersection form on numerical classes is nondegenerate**: a numerical class with
intersection number zero with every numerical class is trivial. -/
theorem intersectionForm_nondegenerate (hdim : topologicalKrullDim X ≤ 2) :
    (intersectionForm k hdim).Nondegenerate := by
  refine (intersectionForm_isSymm k hdim).isRefl.nondegenerate_iff_separatingLeft.mpr fun x hx ↦
    Additive.toMul.injective (ext_intersectionNumber fun z ↦ ?_)
  simpa using hx (.ofMul z)

/-- **The group of numerical classes is torsion-free** on a proper scheme of dimension at most
two. -/
theorem hasUniqueRoots (hdim : topologicalKrullDim X ≤ 2) : HasUniqueRoots (Num k X) where
  pow_left_injective n hn x y h := by
    obtain ⟨a, rfl⟩ := mk_surjective x
    obtain ⟨b, rfl⟩ := mk_surjective y
    simpa only [← mk_pow, mk_eq_mk_iff, numericallyEquivalent_pow_pow_iff k hdim hn] using h

end Num

omit [IsProper (X ↘ Spec (.of k))] in
private lemma primeDivisorSubscheme_relativeDimensionLE
    (hdim : topologicalKrullDim X ≤ 2) (η : CodimensionOnePoint X) :
    let I := vanishingIdeal (⟨closure {(η : X)}, isClosed_closure⟩ : Closeds X)
    RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of k)) :=
  (relativeDimensionLE_iff_of_field _).mpr
    (topologicalKrullDim_subscheme_vanishingIdeal_closure_le_one hdim η)

variable [IsIntegral X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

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
    (topologicalKrullDim_subscheme_vanishingIdeal_closure_le_one hdim η) a

/-- The surface intersection of a line-bundle class `a` with the class of the prime divisor
`C = closure {η}` is the degree of `a` restricted to `C`; see
`classIntersectionNumber_primeDivisorClass_left`. -/
theorem classIntersectionNumber_primeDivisorClass_right [IsLocallyNoetherian X]
    (hdim : topologicalKrullDim X ≤ 2) (η : CodimensionOnePoint X) (a : LineBundleClass X) :
    classIntersectionNumber k X a (LineBundleClass.primeDivisorClass η) =
      LineBundleClass.intersectionNumber k
        (vanishingIdeal (⟨closure {(η : X)}, isClosed_closure⟩ : Closeds X)).subschemeι a := by
  rw [classIntersectionNumber_comm, classIntersectionNumber_primeDivisorClass_left k hdim]

/-- **Distinct prime divisors meet nonnegatively.** On an integral proper scheme of dimension
at most two with factorial local rings, the surface intersection of the classes of two distinct
prime divisors is nonnegative: it is the length over `k` of their scheme-theoretic intersection. -/
theorem classIntersectionNumber_primeDivisorClass_nonneg_of_ne [IsLocallyNoetherian X]
    (hdim : topologicalKrullDim X ≤ 2) {η η' : CodimensionOnePoint X} (hne : η ≠ η') :
    0 ≤ classIntersectionNumber k X (LineBundleClass.primeDivisorClass η)
      (LineBundleClass.primeDivisorClass η') := by
  have := primeDivisorSubscheme_relativeDimensionLE k hdim η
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
