/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Orbit
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Tangent.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Subfunctor
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Points
public import TauCeti.LinearAlgebra.RootSystem.SaturatedSet.CurveExponents
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RelativePosition

/-!
# Affine root curves in the loop Grassmannian

Let `T` be a split maximal torus of an affine group `G` of finite type over a commutative ring `k`,
let `P` be a root datum on the character lattice of `T`, and let `x_i : 𝔾ₐ → G` be a system of root
groups. For a coweight `y`, a root `α_i` and an integer `j`, the *affine root curve* is the morphism

`𝔸¹ ⟶ Gr_G`, `a ↦ t^y x_i(t⁻ʲ a)`,

from the affine line to the loop Grassmannian. It passes through `t^y` at `a = 0`. Its derivative
there is the tangent vector `t^(⟨α_i, y⟩ - j) X_i`, for the root vector `X_i`, the image under the
differential of `x_i` of the unit tangent vector of `𝔾ₐ`. For `j > 0` the curve is a monomorphism,
and for `j ≤ 0` it is constant.

For a unit `a`, the point with parameter `a` lies in the orbit of `t^y` or of `t^(y - j α_i^∨)`
under the positive loops, depending on `j`. Now let `y` lie in the saturated set of a coweight `μ`,
and let `j` be at most the string length `k_{α_i}` of `y` in the direction `α_i`. Then each point of
the curve whose parameter is zero or a unit lies in the orbit of `t^ν` for a dominant `ν ≤ μ`. In
particular this holds for all points over fields. For `1 ≤ j ≤ k_{α_i}` the pairs
`(i, ⟨α_i, y⟩ - j)` of a root and the exponent of the tangent vector form the set
`RootPairing.affineRootCurveExponents`, taken for `P.flip`.

A closed subfunctor `Z` of the loop Grassmannian which contains these orbits contains the whole
curve, over every `k`-algebra. More generally it contains the classes of all loops `t^y x_i(a)` for
a Laurent series `a` with exponents at least `-k_{α_i}`: over the polynomial ring `A[r]` one adds
the variable `r` to the leading coefficient of `a`. This coefficient becomes a unit in an extension
of `A[r]`, so that the class lies in `Z` over `A[r]`, and the point `r = 0` gives the claim. Over
dual numbers this gives tangent vectors of `Z` at `t^y`: for `ξ` in the root space of `α_i`, the
deformation `(1 + ε f ξ) t^y` lies in `Z` if the exponents of `f` are at least
`⟨α_i, y⟩ - k_{α_i}`. Indeed it is the class of `t^y x_i(ε t^(-⟨α_i, y⟩) f)`, up to a scalar.

The affine line is the forgetful functor of commutative `k`-algebras. The bounds here are statements
about the orbits and about closed subfunctors which contain them. The curves lie in the affine
Schubert variety of `μ`, the closure of the orbit of `t^μ`, by
`TauCeti.SplitMaximalTorus.RootGroups.range_affineRootCurve_le_positiveLoopOrbitClosure`.

## Main definitions

* `TauCeti.SplitMaximalTorus.RootGroups.affineRootLoop`: the loop `t^y x_i(t⁻ʲ a)`.
* `TauCeti.SplitMaximalTorus.RootGroups.affineRootCurve`: the curve `a ↦ t^y x_i(t⁻ʲ a)` in `Gr_G`.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.affineRootCurve_app_zero`: the value at `0`.
* `TauCeti.SplitMaximalTorus.RootGroups.affineRootCurve_app_inr`: the derivative at `0`.
* `TauCeti.SplitMaximalTorus.RootGroups.affineRootCurve_app_eq_iff` and
  `TauCeti.SplitMaximalTorus.RootGroups.mono_affineRootCurve`: injectivity for `j > 0`.
* `TauCeti.SplitMaximalTorus.RootGroups.positiveLoopOrbit_loopPoint_cocharacter_weylGroup_smul`: the
  orbit of `t^y` depends only on the Weyl orbit of `y`.
* `TauCeti.SplitMaximalTorus.RootGroups.affineRootCurve_app_mem_positiveLoopOrbit_sub` and
  `TauCeti.SplitMaximalTorus.RootGroups.affineRootCurve_app_mem_positiveLoopOrbit_self`: the orbits
  which the curve meets.
* `TauCeti.SplitMaximalTorus.RootGroups.exists_affineRootCurve_app_mem_positiveLoopOrbit`: the
  points of the curve with zero or unit parameter lie in orbits of `t^ν`, for `ν ≤ μ` dominant.
* `TauCeti.SplitMaximalTorus.RootGroups.loopGrassmannianClass_loopPoint_mul_rootPoints_mem` and
  `TauCeti.SplitMaximalTorus.RootGroups.range_affineRootCurve_le`: a closed subfunctor which
  contains the orbits of `t^ν` for `ν ≤ μ` dominant contains the classes of `t^y x_i(a)` above and
  the whole curve.
* `TauCeti.SplitMaximalTorus.RootGroups.loopGrassmannianDeformation_tmul_rootSpaceEquiv`: the
  deformation of `t^y` in the direction of a root as a class of `t^y x_i(a)`.
* `TauCeti.SplitMaximalTorus.RootGroups.loopGrassmannianDeformation_mem_of_mem_lattice`: the root
  tangent vectors of these closed subfunctors at `t^y`.
* `TauCeti.SplitMaximalTorus.RootGroups.exists_eq_sub_of_mem_affineRootCurveExponents`: each pair
  `(i, n)` in the exponent set of `μ` and `y` comes from an affine root curve whose points with zero
  or unit parameter lie in orbits of `t^ν`, for `ν ≤ μ` dominant.

## References

* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum of Mathematics, Pi 14 (2026), e14, §4.2.1, Proposition 4.2.2 and
  Theorem 4.2.3.
-/

public section

open CategoryTheory Opposite WithConv TauCeti.AdditiveGroup TauCeti.Cocharacter
  TauCeti.FunctorOfPoints TauCeti.HopfAlgebra
open TauCeti.LaurentSeries (unitX)
open scoped DualNumber LaurentSeries PowerSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

noncomputable section

variable {k : Type u} [CommRing k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {T : SplitMaximalTorus k H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P) (y : Y) (i : ι) (j : ℤ)

section Loop

variable {A B : Type*} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- The loop `t^y x_i(t⁻ʲ a)` over `A`, for a coweight `y`, a root `α_i`, an integer `j` and
`a ∈ A`. -/
def affineRootLoop (a : A) : WithConv (H →ₐ[k] A⸨X⸩) :=
  loopPoint A (T.cocharacter P y) * D.rootPoints i (.ofAdd (HahnSeries.single (-j) a))

/-- The defining formula of `affineRootLoop`. -/
theorem affineRootLoop_def (a : A) :
    D.affineRootLoop y i j a =
      loopPoint A (T.cocharacter P y) * D.rootPoints i (.ofAdd (HahnSeries.single (-j) a)) :=
  (rfl)

/-- At `a = 0` the loop is `t^y`. -/
@[simp]
theorem affineRootLoop_zero :
    D.affineRootLoop y i j (0 : A) = loopPoint A (T.cocharacter P y) := by
  rw [affineRootLoop_def, map_zero, ofAdd_zero, map_one, mul_one]

/-- The loops with parameters `a` and `b` differ by a positive loop exactly when `j ≤ 0` or `a = b`:
the difference is `x_i(t⁻ʲ (b - a))`, and `x_i` is a closed immersion. -/
theorem inv_affineRootLoop_mul_affineRootLoop_mem_range_iff {a b : A} :
    (D.affineRootLoop y i j a)⁻¹ * D.affineRootLoop y i j b ∈ (AlgHom.mapValue (H := H)
      (HahnSeries.ofPowerSeriesAlg ℤ k : A⟦X⟧ →ₐ[k] A⸨X⸩)).range ↔ j ≤ 0 ∨ a = b := by
  have h : (D.affineRootLoop y i j a)⁻¹ * D.affineRootLoop y i j b =
      D.rootPoints i (.ofAdd (HahnSeries.single (-j) (b - a))) := by
    simp [affineRootLoop_def, mul_assoc, sub_eq_neg_add, ofAdd_add]
  rw [h, rootPoints_mem_range_mapValue_iff, AlgHom.mem_range', HahnSeries.coe_ofPowerSeriesAlg,
    LaurentSeries.mem_range_ofPowerSeries_iff]
  refine ⟨fun h ↦ or_iff_not_imp_left.mpr fun hj ↦ ?_, ?_⟩
  · simpa [sub_eq_zero, eq_comm] using h (-j) (by omega)
  · rintro (hj | rfl) n hn
    · exact HahnSeries.coeff_single_of_ne (by omega)
    · simp

-- Not `@[simp]`: `AlgHom.mapValue_apply` already simplifies the left-hand side.
/-- The loop is natural in the ring of coefficients. -/
theorem mapValue_affineRootLoop (f : A →ₐ[k] B) (a : A) :
    AlgHom.mapValue (HahnSeries.mapAlgHom f) (D.affineRootLoop y i j a) =
      D.affineRootLoop y i j (f a) := by
  rw [affineRootLoop_def, affineRootLoop_def, map_mul, mapValue_loopPoint, mapValue_rootPoints]
  simp

/-- The torus acts on the root group: `t^y x_i(a) = x_i(t^⟨α_i, y⟩ a) t^y` for a Laurent series
`a`. -/
theorem loopPoint_mul_rootPoints (a : A⸨X⸩) :
    loopPoint A (T.cocharacter P y) * D.rootPoints i (.ofAdd a) =
      D.rootPoints i (.ofAdd (HahnSeries.single (P.toLinearMap (P.root i) y) 1 * a)) *
        loopPoint A (T.cocharacter P y) := by
  rw [loopPoint_def, pointsHom_cocharacter_mul_rootPoints, LaurentSeries.val_unitX_zpow]

/-- The torus acts on the root group: `t^y x_i(t⁻ʲ a) = x_i(t^(⟨α_i, y⟩ - j) a) t^y`. -/
theorem affineRootLoop_eq_rootPoints_mul (a : A) :
    D.affineRootLoop y i j a =
      D.rootPoints i (.ofAdd (HahnSeries.single (P.toLinearMap (P.root i) y - j) a)) *
        loopPoint A (T.cocharacter P y) := by
  rw [affineRootLoop_def, loopPoint_mul_rootPoints, HahnSeries.single_mul_single, one_mul,
    sub_eq_add_neg]

/-- **Root groups to first order.** For a Laurent series `a` over `A`, the loop `x_i(ε a)` over
`A[ε]` is `1 + ε a X_i`, for the root vector `X_i`. Here `ε a` is the series with coefficients
`ε aₙ`. -/
theorem rootPoints_dualNumberEquiv_symm_inr (a : A⸨X⸩) :
    D.rootPoints i (.ofAdd ((HahnSeries.dualNumberEquiv k).symm (TrivSqZeroExt.inr a))) =
      (derivationMulEquivLoopTangentKer k H A (.ofAdd (a • derivationComp (B := A⸨X⸩)
        (D.rootHom i).hom (gaTangentLinearEquiv.symm 1))) : WithConv (H →ₐ[k] A[ε]⸨X⸩)) := by
  rw [coe_derivationMulEquivLoopTangentKer_apply, toAdd_ofAdd, ← rootPoints_inr]
  exact (D.mapValue_rootPoints (A := A⸨X⸩[ε]) (B := A[ε]⸨X⸩)
    (HahnSeries.dualNumberEquiv k).symm.toAlgHom i (TrivSqZeroExt.inr a)).symm

/-- **The loop to first order.** Over the dual numbers `A[ε]`,
`t^y x_i(t⁻ʲ ε a) = (1 + ε a t^(⟨α_i, y⟩ - j) X_i) t^y`, for the root vector `X_i`. -/
theorem affineRootLoop_inr (a : A) :
    D.affineRootLoop y i j (TrivSqZeroExt.inr a : A[ε]) =
      derivationMulEquivLoopTangentKer k H A (.ofAdd
        (HahnSeries.single (P.toLinearMap (P.root i) y - j) a • derivationComp (B := A⸨X⸩)
          (D.rootHom i).hom (gaTangentLinearEquiv.symm 1))) *
        loopPoint A[ε] (T.cocharacter P y) := by
  rw [affineRootLoop_eq_rootPoints_mul, ← D.rootPoints_dualNumberEquiv_symm_inr i]
  congr 3
  refine HahnSeries.ext (funext fun n ↦ ?_)
  by_cases hn : n = P.toLinearMap (P.root i) y - j <;> simp [hn, HahnSeries.coeff_single_of_ne]

end Loop

/-- **The affine root curve** `a ↦ t^y x_i(t⁻ʲ a)`: the morphism from the affine line to the loop
Grassmannian which sends `a ∈ A` to the class of the loop `t^y x_i(t⁻ʲ a)` over `A`. -/
def affineRootCurve :
    (unopUnop (CommAlgCat.{u} k) ⋙ forget (CommAlgCat.{u} k)) ⋙ uliftFunctor.{u + 1} ⟶
      (loopGrassmannian k H).obj where
  app A := ↾fun a ↦ (loopGrassmannianProjection k H).app A
    (ULift.up (D.affineRootLoop y i j (A := A.unop.unop) a.down))
  naturality A B f := by
    ext a
    -- Terms, not `rw`: the group `(loopGroup k H).obj R` is `WithConv (H →ₐ[k] R⸨X⸩)` only after
    -- unfolding. The same applies to the proofs below which end in `exact`.
    refine (congrArg (fun g ↦ (loopGrassmannianProjection k H).app B (ULift.up g)) ?_).trans
      (loopGrassmannian_map_projection_app k H f (D.affineRootLoop y i j a.down)).symm
    exact ((loopGroup_map_apply k H f.unop.unop _).trans
      (D.mapValue_affineRootLoop y i j f.unop.unop.hom a.down)).symm

/-- The curve sends `a` to the class of the loop `t^y x_i(t⁻ʲ a)`. -/
@[simp]
theorem affineRootCurve_app_apply (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) (a : A.unop.unop) :
    dsimp% (D.affineRootCurve y i j).app A (ULift.up a) =
      (loopGrassmannianProjection k H).app A
        (ULift.up (D.affineRootLoop y i j (A := A.unop.unop) a)) :=
  (rfl)

/-- **The curve passes through `t^y` at `a = 0`.** -/
theorem affineRootCurve_app_zero (A : CommAlgCat.{u} k) :
    (D.affineRootCurve y i j).app (op (op A)) (ULift.up (0 : A)) =
      constPt (loopGrassmannianClass (loopPoint k (T.cocharacter P y))) A := by
  rw [affineRootCurve_app_apply, affineRootLoop_zero, constPt_loopGrassmannianClass,
    extendLoop_loopPoint]
  exact (loopGrassmannianClass_def _).symm

variable {D y i j}

/-- **Two points of the curve agree exactly when `j ≤ 0` or their parameters are equal.** So the
curve is constant for `j ≤ 0`. For `j > 0` it is injective over every algebra, and over the dual
numbers this says that the tangent vector at `t^y` is not zero. -/
theorem affineRootCurve_app_eq_iff {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ} {a b : A.unop.unop} :
    (D.affineRootCurve y i j).app A (ULift.up a) = (D.affineRootCurve y i j).app A (ULift.up b) ↔
      j ≤ 0 ∨ a = b := by
  rw [affineRootCurve_app_apply, affineRootCurve_app_apply]
  refine (loopGrassmannianProjection_app_eq_iff k H A _ _).trans ?_
  exact (iff_of_eq (congrArg (_ ∈ MonoidHom.range ·)
    (positiveLoopToLoop_app_hom k H A.unop.unop))).trans
      (D.inv_affineRootLoop_mul_affineRootLoop_mem_range_iff y i j)

/-- For `j > 0` the affine root curve is a monomorphism from the affine line to `Gr_G`. -/
theorem mono_affineRootCurve (hj : 0 < j) : Mono (D.affineRootCurve y i j) := by
  have (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) : Mono ((D.affineRootCurve y i j).app A) :=
    (mono_iff_injective _).mpr fun a b h ↦ ULift.down_injective
      ((affineRootCurve_app_eq_iff (a := a.down) (b := b.down)).mp h |>.resolve_left hj.not_ge)
  exact NatTrans.mono_of_mono_app _

variable (D) in
/-- **Constant root group elements which fix `t^y`.** If `⟨α_i, y⟩ ≤ 0`, then the constant loops
`x_i(a)` fix the class of `t^y`: the loop `t^(-y) x_i(a) t^y = x_i(t^(-⟨α_i, y⟩) a)` is positive. -/
theorem rootPoints_algebraMap_smul_loopGrassmannianClass_loopPoint
    (hi : P.toLinearMap (P.root i) y ≤ 0) {R : Type u} [CommRing R] [Algebra k R] (a : R) :
    D.rootPoints i (.ofAdd (algebraMap R R⸨X⸩ a)) •
        loopGrassmannianClass (loopPoint R (T.cocharacter P y)) =
      loopGrassmannianClass (loopPoint R (T.cocharacter P y)) := by
  have h (a : R) : (D.affineRootCurve y i (P.toLinearMap (P.root i) y)).app (op (op (.of k R)))
      (ULift.up a) = loopGrassmannianClass (D.rootPoints i (.ofAdd (algebraMap R R⸨X⸩ a)) *
        loopPoint R (T.cocharacter P y)) := by
    rw [affineRootCurve_app_apply, affineRootLoop_eq_rootPoints_mul, sub_self,
      loopGrassmannianClass_def, HahnSeries.algebraMap_apply, Algebra.algebraMap_self_apply,
      HahnSeries.C_apply]
  rw [smul_loopGrassmannianClass, ← h, affineRootCurve_app_eq_iff (b := 0) |>.mpr (.inl hi), h,
    map_zero, ofAdd_zero, map_one, one_mul]

variable (D y) in
include D in
/-- **The orbit of `t^y` under the positive loops depends only on the Weyl orbit of `y`.** -/
theorem positiveLoopOrbit_loopPoint_cocharacter_weylGroup_smul (w : P.flip.weylGroup) :
    positiveLoopOrbit (loopPoint k (T.cocharacter P (w • y))) =
      positiveLoopOrbit (loopPoint k (T.cocharacter P y)) := by
  have h (w : P.flip.weylGroup) (y : Y) :
      positiveLoopOrbit (loopPoint k (T.cocharacter P (w • y))) ≤
        positiveLoopOrbit (loopPoint k (T.cocharacter P y)) := by
    rw [positiveLoopOrbit_le_positiveLoopOrbit_iff, loopGrassmannianClass_def]
    refine loopGrassmannianProjection_app_mem_positiveLoopOrbit ?_
    rw [extendLoop_loopPoint, loopPoint_def, loopPoint_def,
      ← D.doubleCoset_pointsHom_cocharacter_weylGroup_smul _ w]
    exact DoubleCoset.mem_doubleCoset_self _ _ _
  refine (h w y).antisymm ?_
  simpa using h w⁻¹ (w • y)

/-- A point of the curve lies in the orbit of `t^z` if its loop `t^y x_i(t⁻ʲ a)` lies in the double
coset of `t^z` for the positive loops. Here the loop is written as in
`pointsHom_cocharacter_mul_rootPoints_zpow_neg_mul`. -/
private theorem affineRootCurve_app_mem_positiveLoopOrbit {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ}
    {a : A.unop.unop} {z : Y}
    (h : pointsHom A.unop.unop⸨X⸩ (T.cocharacter P y) unitX *
        D.rootPoints i (.ofAdd (↑(unitX ^ (-j) : A.unop.unop⸨X⸩ˣ) *
          HahnSeries.ofPowerSeriesAlg ℤ k (PowerSeries.C a))) ∈
      DoubleCoset.doubleCoset (pointsHom A.unop.unop⸨X⸩ (T.cocharacter P z) unitX)
        (AlgHom.mapValue (H := H) (HahnSeries.ofPowerSeriesAlg ℤ k :
          A.unop.unop⟦X⟧ →ₐ[k] A.unop.unop⸨X⸩)).range
        (AlgHom.mapValue (H := H) (HahnSeries.ofPowerSeriesAlg ℤ k :
          A.unop.unop⟦X⟧ →ₐ[k] A.unop.unop⸨X⸩)).range) :
    (D.affineRootCurve y i j).app A (ULift.up a) ∈
      (positiveLoopOrbit (loopPoint k (T.cocharacter P z))).obj A := by
  rw [affineRootCurve_app_apply]
  refine loopGrassmannianProjection_app_mem_positiveLoopOrbit ?_
  have hs : (↑(unitX ^ (-j) : A.unop.unop⸨X⸩ˣ) *
      HahnSeries.ofPowerSeriesAlg ℤ k (PowerSeries.C a) : A.unop.unop⸨X⸩) =
        HahnSeries.single (-j) a := by
    rw [LaurentSeries.val_unitX_zpow]
    simp [HahnSeries.C_apply]
  rwa [extendLoop_loopPoint, affineRootLoop_def, loopPoint_def, loopPoint_def, ← hs]

/-- If `j ≤ 0` or `j ≤ ⟨α_i, y⟩`, then the whole curve lies in the orbit of `t^y`. -/
theorem affineRootCurve_app_mem_positiveLoopOrbit_self
    (hj : j ≤ max 0 (P.toLinearMap (P.root i) y)) {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ} (a : A.unop.unop) :
    (D.affineRootCurve y i j).app A (ULift.up a) ∈
      (positiveLoopOrbit (loopPoint k (T.cocharacter P y))).obj A :=
  affineRootCurve_app_mem_positiveLoopOrbit <|
    D.pointsHom_cocharacter_mul_rootPoints_mem_doubleCoset_self (ϖ := PowerSeries.X) (by simp) hj _

/-- **The generic points of the curve.** If `0 ≤ j` and `⟨α_i, y⟩ ≤ j`, then the points of the curve
whose parameter is a unit lie in the orbit of `t^(y - j α_i^∨)`. -/
theorem affineRootCurve_app_mem_positiveLoopOrbit_sub (h0 : 0 ≤ j)
    (hj : P.toLinearMap (P.root i) y ≤ j) {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ} {a : A.unop.unop}
    (ha : IsUnit a) :
    (D.affineRootCurve y i j).app A (ULift.up a) ∈
      (positiveLoopOrbit (loopPoint k (T.cocharacter P (y - j • P.coroot i)))).obj A :=
  affineRootCurve_app_mem_positiveLoopOrbit <|
    D.pointsHom_cocharacter_mul_rootPoints_mem_doubleCoset_sub (ϖ := PowerSeries.X) (by simp) h0 hj
      (ha.map PowerSeries.C).unit

/-- **Points of the affine root curve with zero or unit parameter lie in orbits bounded by `μ`.**
Let `y` lie in the saturated set of the coweight `μ`, and let `j` be at most the string length of
`y` in the direction `α_i`. Then a point of the curve whose parameter is zero or a unit lies in the
orbit of `t^ν` for a dominant coweight `ν` below `μ`. Over a field this applies to every point. -/
theorem exists_affineRootCurve_app_mem_positiveLoopOrbit {b : P.Base} {μ : Y}
    (hy : y ∈ P.flip.saturatedSet b.flip μ) (hj : j ≤ P.flip.saturatedStringLength b.flip μ y i)
    {A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ} {a : A.unop.unop} (ha : a = 0 ∨ IsUnit a) :
    ∃ ν ∈ RootPairing.dominantChamber P.flip b.flip, P.flip.rootLE b.flip ν μ ∧
      (D.affineRootCurve y i j).app A (ULift.up a) ∈
        (positiveLoopOrbit (loopPoint k (T.cocharacter P ν))).obj A := by
  obtain ⟨ν, hν, hle, h⟩ := D.exists_pointsHom_cocharacter_mul_rootPoints_mem_doubleCoset
    (φ := (HahnSeries.ofPowerSeriesAlg ℤ k : A.unop.unop⟦X⟧ →ₐ[k] A.unop.unop⸨X⸩))
    (ϖ := PowerSeries.X) (u := unitX) (a := PowerSeries.C a) hy hj (by simp)
    (ha.imp (fun h ↦ by rw [h, map_zero]) (·.map PowerSeries.C))
  exact ⟨ν, hν, hle, affineRootCurve_app_mem_positiveLoopOrbit h⟩

variable (D) in
/-- **The exponent set of the affine root curves.** Let `y` lie in the saturated set of the coweight
`μ`. A pair `(i, n)` in the exponent set of `μ` and `y` comes from an affine root curve: for some
`j > 0`, `n = ⟨α_i, y⟩ - j` is the exponent of the tangent vector `tⁿ X_i` of the curve
(`affineRootCurve_app_inr`), and the points of this curve whose parameter is zero or a unit lie in
orbits of `t^ν` with `ν` dominant and `ν ≤ μ`. -/
theorem exists_eq_sub_of_mem_affineRootCurveExponents {b : P.Base} {μ : Y}
    (hy : y ∈ P.flip.saturatedSet b.flip μ) {n : ℤ}
    (hn : (i, n) ∈ P.flip.affineRootCurveExponents b.flip μ y) :
    ∃ j : ℤ, 0 < j ∧ n = P.toLinearMap (P.root i) y - j ∧
      ∀ (A : ((CommAlgCat.{u} k)ᵒᵖ)ᵒᵖ) (a : A.unop.unop), a = 0 ∨ IsUnit a →
        ∃ ν ∈ RootPairing.dominantChamber P.flip b.flip, P.flip.rootLE b.flip ν μ ∧
          (D.affineRootCurve y i j).app A (ULift.up a) ∈
            (positiveLoopOrbit (loopPoint k (T.cocharacter P ν))).obj A :=
  let ⟨j, hj1, hj, hn⟩ := RootPairing.mem_affineRootCurveExponents_iff_exists.mp hn
  ⟨j, mod_cast hj1, hn, fun _ _ ↦
    exists_affineRootCurve_app_mem_positiveLoopOrbit hy (mod_cast hj)⟩

section Closed

variable {b : P.Base} {μ : Y} {Z : Subfunctor (loopGrassmannian k H).obj}
  (hZ : ∀ ν ∈ RootPairing.dominantChamber P.flip b.flip, P.flip.rootLE b.flip ν μ →
    positiveLoopOrbit (loopPoint k (T.cocharacter P ν)) ≤ Z)
  (hy : y ∈ P.flip.saturatedSet b.flip μ) (hj : j ≤ P.flip.saturatedStringLength b.flip μ y i)
  {A : Type u} [CommRing A] [Algebra k A]

include hZ hy hj

/-- If the power series `a` is a unit, then the class of `t^y x_i(t⁻ʲ a)` lies in the orbit of
`t^ν` for a dominant `ν ≤ μ`, hence in `Z`. -/
private theorem loopGrassmannianClass_mem_of_isUnit {a : A⟦X⟧} (ha : IsUnit a) :
    loopGrassmannianClass (loopPoint A (T.cocharacter P y) *
      D.rootPoints i (.ofAdd (HahnSeries.single (-j) 1 * HahnSeries.ofPowerSeriesAlg ℤ k a))) ∈
        Z.obj (op (op (.of k A))) := by
  obtain ⟨ν, hν, hle, h⟩ := D.exists_pointsHom_cocharacter_mul_rootPoints_mem_doubleCoset
    (φ := (HahnSeries.ofPowerSeriesAlg ℤ k : A⟦X⟧ →ₐ[k] A⸨X⸩))
    (ϖ := PowerSeries.X) (u := unitX) (a := a) hy hj (by simp) (.inr ha)
  refine hZ ν hν hle _ ?_
  rw [loopGrassmannianClass_def]
  refine loopGrassmannianProjection_app_mem_positiveLoopOrbit ?_
  rwa [extendLoop_loopPoint, loopPoint_def, loopPoint_def, ← LaurentSeries.val_unitX_zpow]

/-- **A closed subfunctor containing the orbits below `μ` contains the classes of `t^y x_i(a)`.**
Let `y` lie in the saturated set of the coweight `μ`, and let `j` be at most the string length of
`y` in the direction `α_i`. Let `Z` be a closed subfunctor of the loop Grassmannian which contains
the orbit of `t^ν` for all dominant coweights `ν ≤ μ`. Then `Z` contains the class of `t^y x_i(a)`
for all Laurent series `a` whose exponents are at least `-j`, over every `k`-algebra `A`. -/
theorem loopGrassmannianClass_loopPoint_mul_rootPoints_mem (hZc : IsClosedSubfunctor Z)
    {a : A⸨X⸩} (ha : a ∈ LaurentSeries.lattice A A (-j)) :
    loopGrassmannianClass (loopPoint A (T.cocharacter P y) * D.rootPoints i (.ofAdd a)) ∈
      Z.obj (op (op (.of k A))) := by
  obtain ⟨a, rfl⟩ := LaurentSeries.mem_lattice_iff_exists.mp ha
  -- The classes are natural in the coefficients.
  have hmap {B C : Type u} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C] (f : B →ₐ[k] C)
      (h : B⟦X⟧) : (loopGrassmannian k H).obj.map (CommAlgCat.ofHom f).op.op
        (loopGrassmannianClass (loopPoint B (T.cocharacter P y) * D.rootPoints i
          (.ofAdd (HahnSeries.single (-j) 1 * HahnSeries.ofPowerSeriesAlg ℤ k h)))) =
      loopGrassmannianClass (loopPoint C (T.cocharacter P y) * D.rootPoints i
        (.ofAdd (HahnSeries.single (-j) 1 *
          HahnSeries.ofPowerSeriesAlg ℤ k (h.map (f : B →+* C))))) := by
    have hf := DFunLike.congr_fun (HahnSeries.mapAlgHom_comp_ofPowerSeriesAlg (Γ := ℤ) f) h
    simp only [AlgHom.comp_apply, PowerSeries.mapAlgHom_apply] at hf
    rw [loopGrassmannian_map_loopGrassmannianClass, map_mul, mapValue_loopPoint,
      mapValue_rootPoints, CommAlgCat.hom_ofHom, map_mul, hf]
    simp
  -- Add a variable `r` to the constant coefficient of `a`. It is then the monic polynomial `p`.
  let p : Polynomial A := .X + .C (PowerSeries.constantCoeff a)
  let h : (Polynomial A)⟦X⟧ := PowerSeries.C .X + a.map Polynomial.C
  have hinj : Function.Injective (algebraMap (Polynomial A) (Localization.Away p)) :=
    IsLocalization.injective (M := Submonoid.powers p) _
      (Submonoid.powers_le.mpr (Polynomial.monic_X_add_C _).mem_nonZeroDivisors)
  have hunit : IsUnit (h.map (algebraMap (Polynomial A) (Localization.Away p))) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simpa [h, p] using IsLocalization.Away.algebraMap_isUnit (S := Localization.Away p) p
  have hr : loopGrassmannianClass (loopPoint (Polynomial A) (T.cocharacter P y) * D.rootPoints i
      (.ofAdd (HahnSeries.single (-j) 1 * HahnSeries.ofPowerSeriesAlg ℤ k h))) ∈
        Z.obj (op (op (.of k (Polynomial A)))) := by
    refine hZc.mem_of_map_mem (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (Polynomial A)
      (Localization.Away p))) hinj ?_
    rw [hmap]
    exact loopGrassmannianClass_mem_of_isUnit hZ hy hj hunit
  -- Specialize to `r = 0`.
  have h0 := Z.map (CommAlgCat.ofHom ((Polynomial.aeval (0 : A)).restrictScalars k)).op.op hr
  have h0a : h.map (((Polynomial.aeval (0 : A)).restrictScalars k : Polynomial A →ₐ[k] A) :
      Polynomial A →+* A) = a := by
    ext n
    simp [h]
  rw [Set.mem_preimage, hmap, h0a] at h0
  exact h0

/-- **A closed subfunctor containing the orbits below `μ` contains the affine root curves.** Let `y`
lie in the saturated set of the coweight `μ`, and let `j` be at most the string length of `y` in the
direction `α_i`. Then the curve `a ↦ t^y x_i(t⁻ʲ a)` factors through every closed subfunctor of the
loop Grassmannian which contains the orbit of `t^ν` for all dominant coweights `ν ≤ μ`. -/
theorem range_affineRootCurve_le (hZc : IsClosedSubfunctor Z) :
    Subfunctor.range (D.affineRootCurve y i j) ≤ Z := by
  rintro A _ ⟨a, rfl⟩
  obtain ⟨a, rfl⟩ := ULift.up_surjective a
  rw [affineRootCurve_app_apply, affineRootLoop_def]
  have h := loopGrassmannianClass_loopPoint_mul_rootPoints_mem (D := D) (A := A.unop.unop) hZ hy hj
    hZc (LaurentSeries.single_mem_lattice (R := A.unop.unop) (V := A.unop.unop) le_rfl a)
  rwa [loopGrassmannianClass_def] at h

end Closed

section Tangent

open Derivation RootPairing
open TauCeti.LaurentSeries (lattice mem_lattice_iff)
open scoped TensorProduct

variable [Module.Projective k (Bialgebra.CotangentSpace k H)]

variable (D y) in
/-- **The deformation of `t^y` in the direction of a root.** For the tangent vector `ξ = c X_i` in
the root space of `α_i` and a Laurent series `f` over `R`, the deformation `(1 + ε f ξ) t^y` of
`t^y` is the class of `t^y x_i(ε t^(-⟨α_i, y⟩) c f)`. -/
theorem loopGrassmannianDeformation_tmul_rootSpaceEquiv {R : Type u} [CommRing R] [Algebra k R]
    (f : R⸨X⸩) (c : k) :
    loopGrassmannianDeformation (loopGrassmannianClass (loopPoint R (T.cocharacter P y)))
        (tangentScalarExtensionEquiv (f ⊗ₜ[k]
          (D.rootSpaceEquiv i c : Module.Dual k (Bialgebra.CotangentSpace k H)))) =
      loopGrassmannianClass (loopPoint R[ε] (T.cocharacter P y) * D.rootPoints i (.ofAdd
        (HahnSeries.single (-P.toLinearMap (P.root i) y) 1 *
          (HahnSeries.dualNumberEquiv k).symm (TrivSqZeroExt.inr (c • f))))) := by
  have hg : HahnSeries.single (P.toLinearMap (P.root i) y) 1 *
      (HahnSeries.single (-P.toLinearMap (P.root i) y) 1 *
        (HahnSeries.dualNumberEquiv k).symm (TrivSqZeroExt.inr (c • f))) =
      ((HahnSeries.dualNumberEquiv k).symm (TrivSqZeroExt.inr (c • f)) : R[ε]⸨X⸩) := by
    simp [← mul_assoc]
  rw [loopGrassmannianDeformation_loopGrassmannianClass, mapValue_loopPoint,
    D.tangentScalarExtensionEquiv_tmul_rootSpaceEquiv, ← D.rootPoints_dualNumberEquiv_symm_inr i,
    ← hg, ← D.loopPoint_mul_rootPoints, hg]

variable (D) in
include D in
/-- **Closed subfunctors which contain the orbits below `μ` have the tangent vectors of the affine
root curves.** Let `Z` be a closed subfunctor of the loop Grassmannian which contains the orbit of
`t^ν` for all dominant coweights `ν ≤ μ`. Let `y` lie in the saturated set of `μ`, with string
length `k_{α_i}` in the direction `α_i`, and let `ξ` lie in the root space of `α_i`. If all
exponents of the Laurent series `f` over `R` are at least `⟨α_i, y⟩ - k_{α_i}`, then the deformation
`(1 + ε f ξ) t^y` of `t^y` lies in `Z`. -/
theorem loopGrassmannianDeformation_mem_of_mem_lattice {b : P.Base} {μ : Y}
    {Z : Subfunctor (loopGrassmannian k H).obj} (hZc : IsClosedSubfunctor Z)
    (hZ : ∀ ν ∈ dominantChamber P.flip b.flip, P.flip.rootLE b.flip ν μ →
      positiveLoopOrbit (loopPoint k (T.cocharacter P ν)) ≤ Z)
    (hy : y ∈ P.flip.saturatedSet b.flip μ) {ξ : Module.Dual k (Bialgebra.CotangentSpace k H)}
    (hξ : ξ ∈ adjointWeightSpace T.coordinateMap.hom (.ofAdd (P.root i))) {R : Type u} [CommRing R]
    [Algebra k R] {f : R⸨X⸩}
    (hf : f ∈ lattice k R
      (P.toLinearMap (P.root i) y - P.flip.saturatedStringLength b.flip μ y i)) :
    loopGrassmannianDeformation (loopGrassmannianClass (loopPoint R (T.cocharacter P y)))
      (tangentScalarExtensionEquiv (f ⊗ₜ[k] ξ)) ∈ Z.obj (op (op (.of k R[ε]))) := by
  obtain ⟨c, hc⟩ := (D.rootSpaceEquiv i).surjective ⟨ξ, hξ⟩
  obtain rfl : (D.rootSpaceEquiv i c : Module.Dual k (Bialgebra.CotangentSpace k H)) = ξ :=
    congrArg Subtype.val hc
  rw [D.loopGrassmannianDeformation_tmul_rootSpaceEquiv y]
  refine D.loopGrassmannianClass_loopPoint_mul_rootPoints_mem hZ hy le_rfl hZc
    (mem_lattice_iff.mpr fun n hn ↦ ?_)
  have hn := mem_lattice_iff.mp hf (n + P.toLinearMap (P.root i) y) (by omega)
  rw [HahnSeries.coeff_single_mul, HahnSeries.coeff_dualNumberEquiv_symm]
  simp [hn]

end Tangent

variable (D y i j) in
/-- **The derivative of the curve at `t^y` is `t^(⟨α_i, y⟩ - j) X_i`**, for the root vector `X_i`.
In terms of dual numbers, the curve sends the parameter `ε a` over `A[ε]` to the class of
`(1 + ε a t^(⟨α_i, y⟩ - j) X_i) t^y`. The first factor is the element of `Lie(LG)(A)` given by this
tangent vector (`derivationMulEquivLoopTangentKer`). -/
theorem affineRootCurve_app_inr (A : CommAlgCat.{u} k) (a : A) :
    (D.affineRootCurve y i j).app (op (op (.of k A[ε]))) (ULift.up (TrivSqZeroExt.inr a)) =
      (loopGrassmannianProjection k H).app (op (op (.of k A[ε])))
        (ULift.up ((derivationMulEquivLoopTangentKer k H A (.ofAdd
          (HahnSeries.single (P.toLinearMap (P.root i) y - j) a • derivationComp (B := A⸨X⸩)
            (D.rootHom i).hom (gaTangentLinearEquiv.symm 1))) : WithConv (H →ₐ[k] A[ε]⸨X⸩)) *
          loopPoint A[ε] (T.cocharacter P y))) := by
  rw [affineRootCurve_app_apply]
  exact congrArg (fun g ↦ (loopGrassmannianProjection k H).app _ (ULift.up g))
    (D.affineRootLoop_inr y i j a)

end

end TauCeti.SplitMaximalTorus.RootGroups
