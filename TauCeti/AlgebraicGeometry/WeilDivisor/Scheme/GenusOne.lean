/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.HighDegree
public import TauCeti.AlgebraicGeometry.Scheme.FunctionField
public import TauCeti.AlgebraicGeometry.WeilDivisor.AbelJacobi.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PicZero
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PointSeparation
public import TauCeti.FieldTheory.FunctionField.Elliptic.Basic

/-!
# Divisors and `Pic⁰` of a curve of genus one

Let `X` be a proper integral curve over a field `k` whose codimension-one local rings are discrete
valuation rings, with `k` integrally closed in the function field `k(X)`, and suppose that `X` has
genus one, `dim_k H¹(X, 𝒪_X) = 1`.

By Riemann–Roch, every divisor `D` of positive degree has `dim_k H⁰(X, 𝒪_X(D)) = deg D`. In
particular, for a codimension-one point `x` and `n ≥ 1`, `dim_k H⁰(X, 𝒪_X(n x)) = n deg x`, which
is `n` at a point of residue degree one. This is the cohomological form of the function-field
ladder `TauCeti.Divisor.dim_natCast_zsmul_ofPoint_of_genus_eq_one`; it is deduced from the
cohomology of line bundles of high degree.

Fix a codimension-one point `x₀` of residue degree one, for instance the image of a `k`-rational
point. This file also proves that the Abel–Jacobi map

`x ↦ [𝒪_X(x - x₀)]`

is a bijection from the codimension-one points of residue degree one onto the degree-zero part
`Pic⁰ X` of the Picard group, sending `x₀` to zero. Under it the group law of `Pic⁰ X` is read
on points by linear equivalence: the images of `x` and `y` add up to the image of `z` exactly when
the divisors `x + y` and `z + x₀` are linearly equivalent.

The two inputs are consequences of the Riemann–Roch theorem in genus one: a divisor of degree one
is linearly equivalent to exactly one point of residue degree one. They are transported from the
corresponding facts for elliptic function fields along the identification of codimension-one
points of `X` with the places of `k(X)` (`SchemeWeilDivisor.equivFunctionFieldDivisor`), which
preserves degrees and linear equivalence; the genus of `X` is the genus of `k(X)` by
`SchemeWeilDivisor.genus_eq_genus_functionField`.

## Main declarations

* `SchemeWeilDivisor.finrank_cohomology_zero_sheaf_eq_relativeDegree_of_genus_eq_one`: in genus
  one, `dim_k H⁰(X, 𝒪_X(D)) = deg D` for every divisor `D` of positive degree;
* `SchemeWeilDivisor.finrank_cohomology_zero_sheaf_natCast_zsmul_ofPoint_of_genus_eq_one`: the
  ladder `dim_k H⁰(X, 𝒪_X(n x)) = n deg x` for `n ≥ 1`;
* `SchemeWeilDivisor.exists_linearlyEquivalent_ofPoint_of_genus_eq_one`: in genus one a divisor of
  degree one is linearly equivalent to a point of residue degree one; uniqueness follows from
  `SchemeWeilDivisor.eq_of_linearlyEquivalent_ofPoint_of_genus_pos`;
* `SchemeWeilDivisor.degreeOneEquivPicZero`: the bijection `x ↦ [𝒪_X(x - x₀)]` from the points of
  residue degree one onto `Pic⁰ X`, with `SchemeWeilDivisor.coe_degreeOneEquivPicZero_apply`;
* `SchemeWeilDivisor.degreeOneEquivPicZero_base` and
  `SchemeWeilDivisor.degreeOneEquivPicZero_add_eq_iff`: the base point goes to zero, and the group
  law of `Pic⁰ X` read on points.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer, 2009,
  Proposition III.3.4.
* R. Hartshorne, *Algebraic Geometry*, Chapter IV, Section 4.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Propositions 6.1.6 and 6.1.7.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Order

namespace TauCeti

namespace AlgebraicGeometry

universe u

noncomputable section

namespace SchemeWeilDivisor

variable (k : Type u) [Field k] {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]
  [hX : Fact (∀ y : X, coheight y ≤ 1)] [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
  [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]

/-! ### Global sections of divisors of positive degree in genus one -/

section GlobalSections

/-- **Riemann–Roch on a curve of genus one.** Let `X` be a proper integral curve of genus one over
`k` whose codimension-one local rings are discrete valuation rings, with `k` integrally closed in
`k(X)`. Every divisor `D` of positive degree has `dim_k H⁰(X, 𝒪_X(D)) = deg D`. -/
theorem finrank_cohomology_zero_sheaf_eq_relativeDegree_of_genus_eq_one
    (hk : IsIntegrallyClosedIn k X.functionField) (hg : X.genus k = 1) {D : SchemeWeilDivisor X}
    (hD : 0 < relativeDegree (X ↘ Spec (.of k)) D) :
    (Module.finrank k (Scheme.Modules.Cohomology (sheaf D) 0) : ℤ) =
      relativeDegree (X ↘ Spec (.of k)) D := by
  -- A divisor of nonzero degree has a point in its support, so `X` has dimension one.
  obtain ⟨y, -⟩ : (Finsupp.support D).Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h ↦ by simp [h] at hD
  have hF := isFunctionField_functionField_of_forall_coheight_le_one_of_coheight_eq_one
    k hX.out y.property
  have hdeg := InvertibleSheaf.eulerDegree_eq_relativeDegree k hX.out
    (eqToIso (toInvertibleSheaf_obj hX.out D))
  rw [Scheme.genus_def] at hg
  have h := InvertibleSheaf.finrank_cohomology_zero_eq_eulerDegree_add_one_sub_genus hX.out hF hk
    (toInvertibleSheaf hX.out D) (by rw [hg, hdeg]; omega)
  rw [toInvertibleSheaf_obj, hdeg, hg] at h
  omega

/-- **The section-dimension ladder on a curve of genus one.** Let `X` be a proper integral curve
of genus one over `k` whose codimension-one local rings are discrete valuation rings, with `k`
integrally closed in `k(X)`. For every codimension-one point `x` and every `n ≥ 1`,
`dim_k H⁰(X, 𝒪_X(n x)) = n deg x`; at a point of residue degree one, such as a `k`-rational
point, this reads `dim_k H⁰(X, 𝒪_X(n x)) = n`. -/
theorem finrank_cohomology_zero_sheaf_natCast_zsmul_ofPoint_of_genus_eq_one
    (hk : IsIntegrallyClosedIn k X.functionField) (hg : X.genus k = 1)
    (x : CodimensionOnePoint X) {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank k (Scheme.Modules.Cohomology (sheaf ((n : ℤ) • WeilDivisor.ofPoint x)) 0) =
      n * (X ↘ Spec (.of k)).residueDegree x := by
  have hdeg : relativeDegree (X ↘ Spec (.of k)) ((n : ℤ) • WeilDivisor.ofPoint x) =
      (n * (X ↘ Spec (.of k)).residueDegree x : ℕ) := by
    rw [map_zsmul, relativeDegree_ofPoint, smul_eq_mul]
    push_cast
    ring
  -- A codimension-one point of a curve is closed, hence of finite degree over `k`.
  have hx : (X ↘ Spec (.of k)).residueDegree x ≠ 0 :=
    Scheme.Hom.residueDegree_ne_zero_of_isClosed _
      (isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one hX.out x.property)
  have h := finrank_cohomology_zero_sheaf_eq_relativeDegree_of_genus_eq_one k hk hg
    (D := (n : ℤ) • WeilDivisor.ofPoint x)
    (by rw [hdeg]; exact_mod_cast Nat.mul_pos hn (Nat.pos_of_ne_zero hx))
  rw [hdeg] at h
  exact_mod_cast h

end GlobalSections

/-! ### Divisors of degree one in genus one -/

section DegreeOne

/-- **A divisor of degree one on a curve of genus one is linearly equivalent to a point of residue
degree one.** Here `X` is a proper integral curve over `k` whose codimension-one local rings are
discrete valuation rings, with `k` integrally closed in `k(X)`. -/
theorem exists_linearlyEquivalent_ofPoint_of_genus_eq_one
    (hk : IsIntegrallyClosedIn k X.functionField) (hg : X.genus k = 1) {D : SchemeWeilDivisor X}
    (hD : relativeDegree (X ↘ Spec (.of k)) D = 1) :
    ∃ x : CodimensionOnePoint X, (X ↘ Spec (.of k)).residueDegree x = 1 ∧
      (WeilDivisor.OrderSystem.ofScheme X).LinearlyEquivalent D (WeilDivisor.ofPoint x) := by
  -- A divisor of nonzero degree has a point in its support, so `X` has dimension one.
  obtain ⟨y, -⟩ : (Finsupp.support D).Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h ↦ by simp [h] at hD
  have : X.IsSeparated := ⟨by rw [← terminal.comp_from (X ↘ Spec (.of k))]; infer_instance⟩
  have hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)) :=
    (UniversallyClosed.eq_valuativeCriterion ▸
      (inferInstance : UniversallyClosed (X ↘ Spec (.of k)))).1
  have hF := isFunctionField_functionField_of_forall_coheight_le_one_of_coheight_eq_one
    k hX.out y.property
  have hgF : genus k X.functionField = 1 :=
    (genus_eq_genus_functionField hex hX.out hF hk).symm.trans hg
  obtain ⟨P, hP, hlin⟩ := Divisor.exists_linearlyEquivalent_ofPoint_of_genus_eq_one hF hk hgF
    (D := equivFunctionFieldDivisor hex hX.out D) (by rw [degree_equivFunctionFieldDivisor, hD])
  have hPx : X.toPlace (k := k) ((CodimensionOnePoint.equivPlace hex hX.out).symm P : X) = P := by
    rw [← CodimensionOnePoint.equivPlace_apply (k := k) hex hX.out, Equiv.apply_symm_apply]
  refine ⟨(CodimensionOnePoint.equivPlace hex hX.out).symm P, ?_, ?_⟩
  · rw [← X.toPlace_degree_eq_residueDegree (k := k), hPx, hP]
  · rw [← linearlyEquivalent_equivFunctionFieldDivisor_iff hex hX.out hF,
      equivFunctionFieldDivisor_ofPoint, hPx]
    exact hlin

end DegreeOne

/-! ### The points of residue degree one as `Pic⁰ X` -/

section PicZero

variable {x₀ : CodimensionOnePoint X} (hx₀ : (X ↘ Spec (.of k)).residueDegree x₀ = 1)

/-- Equality in `Pic⁰ X` is linear equivalence of divisor representatives. -/
private lemma picZero_eq_iff_linearlyEquivalent
    {d e : LineBundleClass.picZero k X} {D E : SchemeWeilDivisor X}
    (hd : (d : Additive (LineBundleClass X)) = Additive.ofMul (toLineBundleClass hX.out D))
    (he : (e : Additive (LineBundleClass X)) = Additive.ofMul (toLineBundleClass hX.out E)) :
    d = e ↔ (WeilDivisor.OrderSystem.ofScheme X).LinearlyEquivalent D E := by
  rw [Subtype.ext_iff, hd, he, Additive.ofMul.injective.eq_iff, toLineBundleClass_eq_iff]

variable (hk : IsIntegrallyClosedIn k X.functionField) (hg : X.genus k = 1)
include hk hg

/-- In genus one, distinct points of residue degree one have distinct Abel–Jacobi classes. -/
private lemma injective_abelJacobiPicZero :
    Function.Injective fun x : {x : CodimensionOnePoint X //
      (X ↘ Spec (.of k)).residueDegree x = 1} ↦ abelJacobiPicZero k hx₀ x.val := by
  intro x y hxy
  have hlin := (picZero_eq_iff_linearlyEquivalent k
    (coe_abelJacobiPicZero_of_residueDegree_eq_one k hx₀ x.property)
    (coe_abelJacobiPicZero_of_residueDegree_eq_one k hx₀ y.property)).mp hxy
  have hdiff : WeilDivisor.pointDifference x.val x₀ - WeilDivisor.pointDifference y.val x₀ =
      WeilDivisor.ofPoint x.val - WeilDivisor.ofPoint y.val := by
    simp only [WeilDivisor.pointDifference]
    abel
  rw [WeilDivisor.OrderSystem.linearlyEquivalent_iff, hdiff,
    ← WeilDivisor.OrderSystem.linearlyEquivalent_iff] at hlin
  exact Subtype.ext (eq_of_linearlyEquivalent_ofPoint_of_genus_pos k hk (by omega) x.property hlin)

/-- In genus one, every degree-zero divisor class is the Abel–Jacobi class of a point of residue
degree one: if `D` has degree zero, then `D + x₀` is linearly equivalent to a point `x`, so that
`D ∼ x - x₀`. -/
private lemma surjective_abelJacobiPicZero :
    Function.Surjective fun x : {x : CodimensionOnePoint X //
      (X ↘ Spec (.of k)).residueDegree x = 1} ↦ abelJacobiPicZero k hx₀ x.val := by
  intro d
  obtain ⟨D, hD⟩ := toLineBundleClass_surjective hX.out
    (d : Additive (LineBundleClass X)).toMul
  have hdeg : relativeDegree (X ↘ Spec (.of k)) D = 0 := by
    rw [← LineBundleClass.eulerDegree_toLineBundleClass k hX.out, hD]
    exact (LineBundleClass.mem_picZero_iff k).mp d.property
  obtain ⟨x, hx, hlin⟩ := exists_linearlyEquivalent_ofPoint_of_genus_eq_one k hk hg
    (D := D + WeilDivisor.ofPoint x₀) (by
      rw [map_add, relativeDegree_ofPoint, hdeg, hx₀, Nat.cast_one, zero_add])
  refine ⟨⟨x, hx⟩, ?_⟩
  apply (picZero_eq_iff_linearlyEquivalent k
    (coe_abelJacobiPicZero_of_residueDegree_eq_one k hx₀ hx)
    (congrArg Additive.ofMul hD).symm).mpr
  rw [WeilDivisor.OrderSystem.linearlyEquivalent_iff]
  have hdiff : WeilDivisor.pointDifference x x₀ - D =
      WeilDivisor.ofPoint x - (D + WeilDivisor.ofPoint x₀) := by
    rw [WeilDivisor.pointDifference]
    abel
  rw [hdiff, ← WeilDivisor.OrderSystem.linearlyEquivalent_iff]
  exact hlin.symm

/-- **The points of residue degree one of a curve of genus one form `Pic⁰`.** On a proper integral
curve of genus one over `k` whose codimension-one local rings are discrete valuation rings, with
`k` integrally closed in `k(X)` and a base point `x₀` of residue degree one, the Abel–Jacobi map
`x ↦ [𝒪_X(x - x₀)]` is a bijection from the codimension-one points of residue degree one onto
`Pic⁰ X`. -/
def degreeOneEquivPicZero :
    {x : CodimensionOnePoint X // (X ↘ Spec (.of k)).residueDegree x = 1} ≃
      LineBundleClass.picZero k X :=
  have h : Function.Bijective (fun x : {x : CodimensionOnePoint X //
      (X ↘ Spec (.of k)).residueDegree x = 1} ↦ abelJacobiPicZero k hx₀ x.val) :=
    ⟨injective_abelJacobiPicZero k hx₀ hk hg, surjective_abelJacobiPicZero k hx₀ hk hg⟩
  Equiv.ofBijective _ h

/-- The genus-one bijection evaluates to the Abel–Jacobi class. -/
@[simp]
theorem degreeOneEquivPicZero_apply
    (x : {x : CodimensionOnePoint X // (X ↘ Spec (.of k)).residueDegree x = 1}) :
    degreeOneEquivPicZero k hx₀ hk hg x = abelJacobiPicZero k hx₀ x.val := by
  unfold degreeOneEquivPicZero
  rfl

/-- The class attached to a point `x` by `degreeOneEquivPicZero` is the class of
the line bundle `𝒪_X(x - x₀)`. -/
theorem coe_degreeOneEquivPicZero_apply
    (x : {x : CodimensionOnePoint X // (X ↘ Spec (.of k)).residueDegree x = 1}) :
    (degreeOneEquivPicZero k hx₀ hk hg x : Additive (LineBundleClass X)) =
      Additive.ofMul (toLineBundleClass hX.out (WeilDivisor.pointDifference x.val x₀)) := by
  rw [degreeOneEquivPicZero_apply, coe_abelJacobiPicZero_of_residueDegree_eq_one k hx₀ x.property]

/-- The base point goes to zero in `Pic⁰ X`. -/
theorem degreeOneEquivPicZero_base : degreeOneEquivPicZero k hx₀ hk hg ⟨x₀, hx₀⟩ = 0 := by
  rw [degreeOneEquivPicZero_apply, abelJacobiPicZero_base]

/-- **The group law of `Pic⁰ X` on the points of residue degree one.** The classes of `x` and `y`
add up to the class of `z` exactly when the divisors `x + y` and `z + x₀` are linearly
equivalent. -/
theorem degreeOneEquivPicZero_add_eq_iff
    (x y z : {x : CodimensionOnePoint X // (X ↘ Spec (.of k)).residueDegree x = 1}) :
    degreeOneEquivPicZero k hx₀ hk hg x + degreeOneEquivPicZero k hx₀ hk hg y =
        degreeOneEquivPicZero k hx₀ hk hg z ↔
      (WeilDivisor.OrderSystem.ofScheme X).LinearlyEquivalent
        (WeilDivisor.ofPoint x.val + WeilDivisor.ofPoint y.val)
        (WeilDivisor.ofPoint z.val + WeilDivisor.ofPoint x₀) := by
  rw [picZero_eq_iff_linearlyEquivalent k (by
    rw [AddMemClass.coe_add, coe_degreeOneEquivPicZero_apply, coe_degreeOneEquivPicZero_apply,
      ← ofMul_mul, ← toLineBundleClass_add])
    (coe_degreeOneEquivPicZero_apply k hx₀ hk hg z),
    WeilDivisor.OrderSystem.linearlyEquivalent_iff,
    WeilDivisor.OrderSystem.linearlyEquivalent_iff]
  have hdiff : WeilDivisor.pointDifference x.val x₀ + WeilDivisor.pointDifference y.val x₀ -
      WeilDivisor.pointDifference z.val x₀ =
      WeilDivisor.ofPoint x.val + WeilDivisor.ofPoint y.val -
        (WeilDivisor.ofPoint z.val + WeilDivisor.ofPoint x₀) := by
    rw [WeilDivisor.pointDifference, WeilDivisor.pointDifference, WeilDivisor.pointDifference]
    abel
  rw [hdiff]

end PicZero

end SchemeWeilDivisor

end

end AlgebraicGeometry

end TauCeti
