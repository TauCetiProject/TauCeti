/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.AlgebraicGeometry.Scheme.SectionValue
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.YOne.Basic
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.Limits.Affine.Product
import TauCeti.AlgebraicGeometry.ModularCurve.YOne.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.DensePoints
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.RationalPoint.ClosedPoint

/-!
# The complex curve `Y₁(N)_ℂ` and its points `u₁(z)`

Let `Y₁(N)_ℂ` be the base change to `ℂ` of the scheme `Y₁(N)`. It is closed in
`Spec ℂ × Spec ℤ[A, B][Δ⁻¹]`, so it is affine. For `N ≥ 4` the uniformisation
`TauCeti.gamma1QuotientEquivYOnePoints` gives for every `z ∈ ℍ` the complex point
`u₁(z) = (E_z, 1 / N)` of `Y₁(N)_ℂ`, where `E_z = ℂ / (ℤ z + ℤ)`, and every point over `ℂ` is of
this form. More generally a complex elliptic curve with a point of exact order `N` gives a point of
`Y₁(N)_ℂ`, which depends only on its isomorphism class. As `Y₁(N)_ℂ` is smooth, its points over `ℂ`
are dense, so a regular function is determined by its values at the points `u₁(z)`.

## Main definitions

* `TauCeti.complexYOne`: the scheme `Y₁(N)_ℂ` over `ℂ`.
* `TauCeti.complexYOnePoint`: its complex point `u₁(z) = (E_z, 1 / N)`, for `z ∈ ℍ`.
* `TauCeti.exactOrderToComplexYOne`: the complex point of `Y₁(N)_ℂ` given by an elliptic curve with
  a point of exact order `N`.

## Main results

* `TauCeti.smooth_complexYOne_over`: the scheme `Y₁(N)_ℂ` is smooth over `ℂ`.
* `TauCeti.smoothOfRelativeDimension_one_complexYOne_over`: for `N ≠ 0` it is smooth of
  relative dimension one over `ℂ` (and empty for `N < 4`).
* `TauCeti.exists_complexYOnePoint_eq`: every point of `Y₁(N)_ℂ` over `ℂ` is `u₁(z)` for some `z`.
* `TauCeti.exists_complexYOnePoint_apply_eq`: the closed points of `Y₁(N)_ℂ` are the `u₁(z)`.
* `TauCeti.isDiscreteValuationRing_stalk_complexYOnePoint`: the local ring at `u₁(z)` is a discrete
  valuation ring.
* `TauCeti.exactOrderToComplexYOne_eq_iff_exists_smul_eq` and
  `TauCeti.exists_exactOrderToComplexYOne_eq`: the points of `Y₁(N)_ℂ` over `ℂ` are the isomorphism
  classes of complex elliptic curves with a point of exact order `N`.
* `TauCeti.eq_of_sectionValue_complexYOnePoint_eq`: a regular function on an open subset of
  `Y₁(N)_ℂ` is determined by its values at the points `u₁(z)`.
* `TauCeti.isAffine_complexYOne`: the scheme `Y₁(N)_ℂ` is affine.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 2.2.3 (Tate normal form) and Chapter 4.
-/

public section

open CategoryTheory Limits AlgebraicGeometry CongruenceSubgroup UpperHalfPlane IsLocalRing
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.UniversalTate
open TauCeti.PointedWeierstrassCurve

namespace TauCeti

/-- The complex modular curve `Y₁(N)_ℂ`, the base change to `ℂ` of the scheme `Y₁(N)`. -/
noncomputable abbrev complexYOne (N : ℕ) : Scheme.{0} :=
  Spec (.of ℂ) ⨯ yOne.{0} N

/-- `Y₁(N)_ℂ` is a scheme over `ℂ` by the first projection. -/
noncomputable instance (N : ℕ) : (complexYOne N).Over (Spec (.of ℂ)) :=
  ⟨prod.fst⟩

/-- The structure morphism of `Y₁(N)_ℂ` is the first projection. -/
@[simp]
theorem complexYOne_over (N : ℕ) : complexYOne N ↘ Spec (.of ℂ) = prod.fst :=
  (rfl)

/-- For `N ≠ 0` the scheme `Y₁(N)_ℂ` is smooth of relative dimension one over `ℂ`. -/
theorem smoothOfRelativeDimension_one_complexYOne_over {N : ℕ} (hN : N ≠ 0) :
    SmoothOfRelativeDimension 1 (complexYOne N ↘ Spec (.of ℂ)) :=
  smoothOfRelativeDimension_one_prod_fst_yOne fun b ↦
    (Spec.natCast_residueField_ne_zero_iff b).2 (Nat.cast_ne_zero.2 hN)

/-- The scheme `Y₁(N)_ℂ` is smooth over `ℂ`. For `N ≥ 4` it is a curve; for `N = 0` it is the base
change of `Spec ℤ[A, B][Δ⁻¹]`. -/
instance smooth_complexYOne_over (N : ℕ) : Smooth (complexYOne N ↘ Spec (.of ℂ)) := by
  obtain rfl | hN := eq_or_ne N 0
  · have : Smooth (terminal.from (yOne.{0} 0)) := by
      rw [← terminal.comp_from (yOneι 0)]
      infer_instance
    exact MorphismProperty.of_isPullback (P := @Smooth)
      (IsPullback.of_hasBinaryProduct' _ _).flip this
  · exact (smoothOfRelativeDimension_one_complexYOne_over hN).smooth

/-- The scheme `Y₁(N)_ℂ` is locally Noetherian, being locally of finite type over `ℂ`. -/
instance isLocallyNoetherian_complexYOne (N : ℕ) : IsLocallyNoetherian (complexYOne N) :=
  LocallyOfFiniteType.isLocallyNoetherian (complexYOne N ↘ Spec (.of ℂ))

variable {N : ℕ}

/-- The complex point `u₁(z) = (E_z, 1 / N)` of `Y₁(N)_ℂ`, for `z ∈ ℍ`. -/
noncomputable def complexYOnePoint (hN : 4 ≤ N) (z : ℍ) : Spec (.of ℂ) ⟶ complexYOne N :=
  prod.lift (𝟙 _) (gamma1QuotientEquivYOnePoints N hN ⟦z⟧)

/-- `u₁(z)` is a point of `Y₁(N)_ℂ` over `ℂ`. -/
@[reassoc (attr := simp)]
theorem complexYOnePoint_fst (hN : 4 ≤ N) (z : ℍ) : complexYOnePoint hN z ≫ prod.fst = 𝟙 _ :=
  prod.lift_fst _ _

/-- `u₁(z)` lies over the complex point of `Y₁(N)` attached to the orbit of `z`. -/
@[reassoc (attr := simp)]
theorem complexYOnePoint_snd (hN : 4 ≤ N) (z : ℍ) :
    complexYOnePoint hN z ≫ prod.snd = gamma1QuotientEquivYOnePoints N hN ⟦z⟧ :=
  prod.lift_snd _ _

/-- Every point of `Y₁(N)_ℂ` over `ℂ`, that is, every complex point whose first projection is the
identity of `Spec ℂ`, is `u₁(z)` for some `z ∈ ℍ`. -/
theorem exists_complexYOnePoint_eq (hN : 4 ≤ N) {x : Spec (.of ℂ) ⟶ complexYOne N}
    (hx : x ≫ prod.fst = 𝟙 _) : ∃ z, complexYOnePoint hN z = x := by
  obtain ⟨q, hq⟩ := (gamma1QuotientEquivYOnePoints N hN).surjective (x ≫ prod.snd)
  obtain ⟨z, rfl⟩ := Quotient.exists_rep q
  exact ⟨z, by ext1 <;> simp [hx, hq]⟩

/-! ### The closed points of `Y₁(N)_ℂ` -/

/-- The point `u₁(z)` of `Y₁(N)_ℂ` is closed. -/
theorem isClosed_singleton_complexYOnePoint (hN : 4 ≤ N) (z : ℍ) :
    IsClosed {complexYOnePoint hN z (closedPoint ℂ)} := by
  refine Scheme.Hom.isClosed_singleton_apply_closedPoint (L := ℂ) (complexYOne N ↘ Spec (.of ℂ)) ?_
  simp [Spec.algebraMap]

/-- Every closed point of `Y₁(N)_ℂ` is `u₁(z)` for some `z ∈ ℍ`. -/
theorem exists_complexYOnePoint_apply_eq (hN : 4 ≤ N) {x : complexYOne N} (hx : IsClosed {x}) :
    ∃ z, complexYOnePoint hN z (closedPoint ℂ) = x := by
  let f : complexYOne N ⟶ Spec (.of ℂ) := complexYOne N ↘ Spec (.of ℂ)
  obtain ⟨z, hz⟩ := exists_complexYOnePoint_eq hN (pointOfClosedPoint_comp f x hx)
  exact ⟨z, hz ▸ pointOfClosedPoint_apply f x hx _⟩

/-- The local ring of `Y₁(N)_ℂ` at `u₁(z)` is a discrete valuation ring. -/
theorem isDiscreteValuationRing_stalk_complexYOnePoint (hN : 4 ≤ N) (z : ℍ) :
    haveI := isRegularLocalRing_stalk_of_smooth (complexYOne N ↘ Spec (.of ℂ))
      (complexYOnePoint hN z (closedPoint ℂ))
    IsDiscreteValuationRing
      ((complexYOne N).presheaf.stalk (complexYOnePoint hN z (closedPoint ℂ))) := by
  have := smoothOfRelativeDimension_one_complexYOne_over (N := N) (by omega)
  exact isDiscreteValuationRing_stalk_of_isClosed_of_smoothOfRelativeDimension
    (complexYOne N ↘ Spec (.of ℂ)) (isClosed_singleton_complexYOnePoint hN z)

/-! ### The point of `Y₁(N)_ℂ` of an elliptic curve with a point of exact order `N` -/

/-- The complex point of `Y₁(N)_ℂ` given by a complex elliptic curve with a point of exact order
`N`, for `N ≥ 4`. Its coordinates are the coefficients of the Tate normal form. -/
noncomputable def exactOrderToComplexYOne (hN : 4 ≤ N) (X : exactOrder ℂ N) :
    Spec (.of ℂ) ⟶ complexYOne N :=
  have : NeZero N := ⟨by omega⟩
  prod.lift (𝟙 _) ((yOnePointsEquiv ℂ N).symm
    ⟨X.val.tateNormalFormCoeffs, tateNormalFormCoeffs_mem_tateNormalFormExactOrder hN X.property⟩)

/-- The point of `Y₁(N)_ℂ` given by `X` is a point over `ℂ`. -/
@[reassoc (attr := simp)]
theorem exactOrderToComplexYOne_fst (hN : 4 ≤ N) (X : exactOrder ℂ N) :
    exactOrderToComplexYOne hN X ≫ prod.fst = 𝟙 _ :=
  prod.lift_fst _ _

/-- The point of `Y₁(N)_ℂ` given by `X` lies over the point of `Y₁(N)` with coordinates the
coefficients of the Tate normal form of `X`. -/
@[reassoc (attr := simp)]
theorem exactOrderToComplexYOne_snd (hN : 4 ≤ N) (X : exactOrder ℂ N) :
    letI : NeZero N := ⟨by omega⟩
    exactOrderToComplexYOne hN X ≫ prod.snd = (yOnePointsEquiv ℂ N).symm
      ⟨X.val.tateNormalFormCoeffs,
        tateNormalFormCoeffs_mem_tateNormalFormExactOrder hN X.property⟩ :=
  prod.lift_snd _ _

/-- Two pairs `(E, P)` give the same point of `Y₁(N)_ℂ` exactly when their Tate normal forms have
the same coefficients. -/
theorem exactOrderToComplexYOne_eq_iff (hN : 4 ≤ N) {X X' : exactOrder ℂ N} :
    exactOrderToComplexYOne hN X = exactOrderToComplexYOne hN X' ↔
      X.val.tateNormalFormCoeffs = X'.val.tateNormalFormCoeffs := by
  have : NeZero N := ⟨by omega⟩
  refine ⟨fun h ↦ ?_, fun h ↦ by simp only [exactOrderToComplexYOne, h]⟩
  simpa using congrArg (· ≫ prod.snd) h

/-- Two pairs `(E, P)` give the same point of `Y₁(N)_ℂ` exactly when they are isomorphic. -/
theorem exactOrderToComplexYOne_eq_iff_exists_smul_eq (hN : 4 ≤ N) {X X' : exactOrder ℂ N} :
    exactOrderToComplexYOne hN X = exactOrderToComplexYOne hN X' ↔
      ∃ C : WeierstrassCurve.VariableChange ℂ, C • X = X' :=
  (exactOrderToComplexYOne_eq_iff hN).trans (tateNormalFormCoeffs_eq_iff_exists_smul_eq hN)

/-- Isomorphic pairs `(E, P)` give the same point of `Y₁(N)_ℂ`. -/
@[simp]
theorem exactOrderToComplexYOne_smul (hN : 4 ≤ N) (C : WeierstrassCurve.VariableChange ℂ)
    (X : exactOrder ℂ N) :
    exactOrderToComplexYOne hN (C • X) = exactOrderToComplexYOne hN X := by
  simp [exactOrderToComplexYOne_eq_iff]

/-- The pair `(E_z, 1 / N)` gives the point `u₁(z)` of `Y₁(N)_ℂ`. -/
@[simp]
theorem exactOrderToComplexYOne_pointedWeierstrassCurve [NeZero N] (hN : 4 ≤ N) (z : ℍ) :
    exactOrderToComplexYOne hN
      ⟨z.pointedWeierstrassCurve N, z.pointedWeierstrassCurve_mem_exactOrder⟩ =
        complexYOnePoint hN z := by
  ext1
  · simp
  · rw [exactOrderToComplexYOne_snd, complexYOnePoint_snd, Equiv.symm_apply_eq,
      yOnePointsEquiv_gamma1QuotientEquivYOnePoints_mk]

/-- Every point of `Y₁(N)_ℂ` over `ℂ` is given by a complex elliptic curve with a point of exact
order `N`. -/
theorem exists_exactOrderToComplexYOne_eq (hN : 4 ≤ N) {x : Spec (.of ℂ) ⟶ complexYOne N}
    (hx : x ≫ prod.fst = 𝟙 _) : ∃ X, exactOrderToComplexYOne hN X = x := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨z, rfl⟩ := exists_complexYOnePoint_eq hN hx
  exact ⟨_, exactOrderToComplexYOne_pointedWeierstrassCurve hN z⟩

/-! ### Regular functions on `Y₁(N)_ℂ` -/

/-- A regular function on an open subset of `Y₁(N)_ℂ` is determined by its values at the points
`u₁(z)`. -/
theorem eq_of_sectionValue_complexYOnePoint_eq (hN : 4 ≤ N) {U : (complexYOne N).Opens}
    {s t : Γ(complexYOne N, U)}
    (h : ∀ z, (complexYOnePoint hN z).sectionValue s = (complexYOnePoint hN z).sectionValue t) :
    s = t := by
  refine (complexYOne N ↘ Spec (.of ℂ)).eq_of_sectionValue_points_eq (K := ℂ) fun x ↦ ?_
  have hx : x.val ≫ complexYOne N ↘ Spec (.of ℂ) = 𝟙 _ := by
    rw [x.property, Spec.algebraMap, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  obtain ⟨z, hz⟩ := exists_complexYOnePoint_eq hN hx
  rw [← hz, h]

/-- `Y₁(N)_ℂ` is closed in `Spec ℂ × Spec ℤ[A, B][Δ⁻¹]`. -/
instance isClosedImmersion_prodMap_yOneι_complex (N : ℕ) :
    IsClosedImmersion (prod.map (𝟙 (Spec (.of ℂ))) (yOneι.{0} N)) :=
  isClosedImmersion_prodMap_yOneι fun hN b ↦
    (Spec.natCast_residueField_ne_zero_iff b).2 (Nat.cast_ne_zero.2 (by omega))

/-- The scheme `Y₁(N)_ℂ` is affine. -/
instance isAffine_complexYOne (N : ℕ) : IsAffine (complexYOne N) :=
  (IsClosedImmersion.isAffine_surjective_of_isAffine
    (prod.map (𝟙 (Spec (.of ℂ))) (yOneι.{0} N))).1

end TauCeti
