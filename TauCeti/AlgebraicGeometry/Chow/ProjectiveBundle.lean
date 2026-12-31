/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.Pow
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Projection
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Fiber
import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.LyingOver
import TauCeti.AlgebraicGeometry.AlgebraicCycle.PreimmersionBaseChange
import TauCeti.AlgebraicGeometry.Chow.Degree
import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.Numerical
import TauCeti.AlgebraicGeometry.Chow.FirstChernClass.Total
import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.ProjectiveSpace
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.KrullDimension

/-!
# Chow groups of projective bundles: the classes `p_* (c₁(𝒪(1))^i ∩ p^* α)`

Let `S` be a scheme locally of finite type over a field `κ` and `E` a finite locally free sheaf of
constant rank `e + 1` on `S`, with projective bundle `p : P(E) = Proj_S (Sym E) ⟶ S`, smooth and
proper of relative dimension `e`, and twisting sheaf `𝒪(1)`. Fulton, *Intersection Theory*,
Proposition 3.1 (a), computes the classes `p_* (c₁(𝒪(1))^i ∩ p^* α)` for `α ∈ CH_k(S)` and `i ≤ e`:
they vanish for `i < e`, and are `α` itself for `i = e`. This file proves

`p_* (c₁(𝒪(1))^i ∩ p^* α) = 0` in `CH_{k+e-i}(S)` for `i < e`

(`Chow.properPushforward_c1Pow_twistingSheaf_flatPullback_eq_zero`). In terms of the Segre classes
`s_j(E) ∩ α = p_* (c₁(𝒪(1))^{e+j} ∩ p^* α)`, these vanish for `-e ≤ j < 0` (for `j < -e` the
exponent `e + j` is negative, and `s_j(E) = 0` holds by convention). It is the case of the
projective bundle of `Chow.properPushforward_c1Pow_flatPullback_eq_zero`, which holds for every
flat proper morphism of pure relative dimension `e` and every line bundle.

Over a point, `S = Spec κ`, it also proves the normalization `p_* (c₁(𝒪(1))^e ∩ p^* α) = α`
(`Chow.properPushforward_c1Pow_twistingSheaf_flatPullback_eq_self_of_field`). Here
`P(E) ≅ ℙ^e_κ` by a choice of basis of `E` (`projectiveBundle.fiberToTotalSpace`), and
`p^* [pt] = [P(E)]`. The zero-cycle `c₁(𝒪(1))^e ∩ [P(E)]` has degree the numerical intersection
number `(𝒪(1)^e)` (`Chow.degree_c1Prod_fundamentalClass`), which is one on `ℙ^e_κ`
(`TauCeti.SymmetricAlgebra.eulerIntersectionNumber_twistingSheaf_one`), and a zero-cycle class on
`Spec κ` is determined by its degree. This is the case of the trivial bundle over a point, from
which Fulton deduces the normalization over every base.

Here `P(E)` parametrizes the invertible quotients of `E`. The bundle `ℙ(E)` of lines in `E` used by
Fulton is `P(E^∨)`, with the same twisting sheaf `𝒪(1)`, so the statements apply to it with `E^∨`
in place of `E`.

## References

* W. Fulton, *Intersection Theory*, 2nd ed., Proposition 3.1 (a).
* [The Stacks Project, Section 42.36](https://stacks.math.columbia.edu/tag/02TV).
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.Chow

open ProjectiveBundles projectiveBundle

variable (κ : Type u) [Field κ]

section Vanishing

variable {S : Scheme.{u}} [IsLocallyNoetherian S] [S.Over (Spec (.of κ))]
  [LocallyOfFiniteType (S ↘ Spec (.of κ))] {e : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank S (e + 1))
  [(projectiveBundle S E.obj.obj).Over (Spec (.of κ))]
  [LocallyOfFiniteType (projectiveBundle S E.obj.obj ↘ Spec (.of κ))]
  [(projection S E.obj.obj).IsOver (Spec (.of κ))]

/-- **Pushforward kills `c₁(𝒪(1))^i ∩ p^* α` for `i` below the relative dimension** (Fulton,
*Intersection Theory*, Proposition 3.1 (a), first half): for the projective bundle
`p : P(E) ⟶ S` of a finite locally free sheaf `E` of constant rank `e + 1` on a scheme locally of
finite type over a field, `i < e` and `α ∈ CH_k(S)`, the class
`p_* (c₁(𝒪(1))^i ∩ p^* α) ∈ CH_{k+e-i}(S)` vanishes. -/
theorem properPushforward_c1Pow_twistingSheaf_flatPullback_eq_zero {i : ℕ} (hi : i < e) {k : ℤ}
    (α : ChowGroup S k) :
    ChowGroup.properPushforward κ (projection S E.obj.obj)
        (c1Pow κ (LineBundleClass.mk (twistingSheaf S E.obj.obj 1)) i
          (ChowGroup.flatPullback κ (projection S E.obj.obj) e α)) = 0 :=
  properPushforward_c1Pow_flatPullback_eq_zero κ (projection S E.obj.obj) e _ hi α

end Vanishing

section Field

variable {e : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank (Spec (.of κ)) (e + 1))

/-- Over a field, the chosen coordinates `ℙ^e_κ ≅ P(E)` of the fibre over the unique point. -/
private noncomputable abbrev coords :
    Proj (SymmetricAlgebra.homogeneousSubmodule κ (Fin (e + 1) → κ)) ⟶
      projectiveBundle (Spec (.of κ)) E.obj.obj :=
  fiberToTotalSpace κ E.obj (𝟙 (Spec (.of κ))) (E.rank_apply _)

private instance isOver_coords [(projectiveBundle (Spec (.of κ)) E.obj.obj).Over (Spec (.of κ))]
    [(projection (Spec (.of κ)) E.obj.obj).IsOver (Spec (.of κ))] :
    (coords κ E).IsOver (Spec (.of κ)) where
  comp_over := by
    rw [← comp_over (f := projection (Spec (.of κ)) E.obj.obj) (S := Spec (.of κ)),
      fiberToTotalSpace_projection_assoc]
    simp

private theorem genericPoint_mem_pointsOfDimension :
    genericPoint (projectiveBundle (Spec (.of κ)) E.obj.obj) ∈
      pointsOfDimension (projectiveBundle (Spec (.of κ)) E.obj.obj) (0 + e : ℤ) := by
  rw [zero_add]
  exact genericPoint_mem_pointsOfDimension_iff.mpr (topologicalKrullDim_of_field κ E)

variable [(projectiveBundle (Spec (.of κ)) E.obj.obj).Over (Spec (.of κ))]
  [LocallyOfFiniteType (projectiveBundle (Spec (.of κ)) E.obj.obj ↘ Spec (.of κ))]
  [(projection (Spec (.of κ)) E.obj.obj).IsOver (Spec (.of κ))]

private instance isProper_over :
    IsProper (projectiveBundle (Spec (.of κ)) E.obj.obj ↘ Spec (.of κ)) := by
  rw [← comp_over (f := projection (Spec (.of κ)) E.obj.obj) (S := Spec (.of κ))]
  infer_instance

/-- The flat pullback of the point is the fundamental class `[P(E)]`. -/
private theorem flatPullback_pointClass :
    ChowGroup.flatPullback κ (projection (Spec (.of κ)) E.obj.obj) e (ChowGroup.pointClass κ) =
      fundamentalClass (genericPoint_mem_pointsOfDimension κ E) := by
  classical
  rw [ChowGroup.pointClass_def, ChowGroup.flatPullback_cycleClass, fundamentalClass_def]
  congr 1
  ext1
  rw [coe_cyclesPullback]
  convert AlgebraicCycle.pullback_single_eq_single_genericPoint
    (projection (Spec (.of κ)) E.obj.obj) _ (1 : ℤ)

/-- The degree of `c₁(𝒪(1))^e ∩ [P(E)]` is the numerical intersection number `(𝒪(1)^e)` of
`P(E) ≅ ℙ^e_κ`, which is one. -/
private theorem degree_c1Pow_fundamentalClass :
    ChowGroup.degree κ (projectiveBundle (Spec (.of κ)) E.obj.obj)
      (ChowGroup.congr (by simp)
        (c1Pow κ (LineBundleClass.mk (twistingSheaf (Spec (.of κ)) E.obj.obj 1)) e
          (fundamentalClass (genericPoint_mem_pointsOfDimension κ E)))) = 1 := by
  rw [← TotalChowGroup.degree_of_zero, ChowGroup.of_congr, ← TotalChowGroup.c1Prod_const_of,
    degree_c1Prod_fundamentalClass κ (by simp),
    ← LineBundleClass.eulerIntersectionNumber_pullback_of_isIso κ (coords κ E)]
  simp only [toMul_ofMul, LineBundleClass.pullback_mk, pullback_fiberToTotalSpace_twistingSheaf]
  exact TauCeti.SymmetricAlgebra.eulerIntersectionNumber_twistingSheaf_one (by simp)

/-- **The normalization `p_* (c₁(𝒪(1))^e ∩ p^* α) = α` over a point** (Fulton, *Intersection
Theory*, Proposition 3.1 (a), second half, for `S = Spec κ`): for the projective bundle
`p : P(E) ⟶ Spec κ` of a sheaf `E` of constant rank `e + 1` on the spectrum of a field `κ` and
every class `α ∈ CH_k(Spec κ)`, the class `p_* (c₁(𝒪(1))^e ∩ p^* α) ∈ CH_{k+e-e}(Spec κ)` is `α`.
-/
theorem properPushforward_c1Pow_twistingSheaf_flatPullback_eq_self_of_field {k : ℤ}
    (α : ChowGroup (Spec (.of κ)) k) :
    ChowGroup.properPushforward κ (projection (Spec (.of κ)) E.obj.obj)
        (c1Pow κ (LineBundleClass.mk (twistingSheaf (Spec (.of κ)) E.obj.obj 1)) e
          (ChowGroup.flatPullback κ (projection (Spec (.of κ)) E.obj.obj) e α)) =
      ChowGroup.congr (add_sub_cancel_right k e).symm α := by
  obtain hk | rfl := ne_or_eq k 0
  · have := ChowGroup.subsingleton_of_ne_zero (Spec (.of κ)) hk
    rw [Subsingleton.elim α 0]
    simp
  rw [ChowGroup.eq_degree_smul_pointClass κ α]
  simp only [map_zsmul]
  congr 1
  rw [flatPullback_pointClass,
    ← (ChowGroup.congr (show (0 : ℤ) + e - e = 0 by simp)).injective.eq_iff,
    ChowGroup.congr_congr, ChowGroup.congr_refl, AddEquiv.refl_apply,
    ← ChowGroup.properPushforward_congr,
    ChowGroup.eq_degree_smul_pointClass κ (ChowGroup.properPushforward _ _ _),
    ChowGroup.degree_properPushforward, degree_c1Pow_fundamentalClass, one_smul]

end Field

end TauCeti.AlgebraicGeometry.Chow
