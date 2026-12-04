/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.ProjectivePlane
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.EulerCharacteristic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-!
# The adjunction formula on a surface without the canonical class

Let `X` be an integral projective scheme of dimension at most two over a field `k`, with factorial
local rings, and let `C = V(I)` be an effective Cartier divisor on `X`, with class
`c = [𝒪_X(C)]` in the Picard group. The ideal sequence `0 → 𝒪_X(-C) → 𝒪_X → 𝒪_C → 0` gives
`χ(C, 𝒪_C) = χ(𝒪_X) - χ(c⁻¹)`, and the Euler characteristic of line bundles on `X` is the
numerical polynomial `2χ(a) = 2χ(1) + a · a + λ(a)` of `Chow.two_mul_eulerCharBelow`, with additive
linear part `λ(a) = χ(a) - χ(a⁻¹)` (`Chow.eulerCharLinearForm`). Together they give the
**adjunction formula without the canonical class**:

`2χ(C, 𝒪_C) = λ(c) - c · c`,

and, when the global functions on `C` are the constants, `2p_a(C) - 2 = c · c - λ(c)` for the
arithmetic genus `p_a(C) = dim_k H¹(C, 𝒪_C)`. The curve `C` may be singular, reducible or
nonreduced, and no smoothness of `X` is used.

On a smooth projective surface, surface Riemann–Roch identifies `λ(a)` with `-(a · K)` for the
canonical class `K`, and the formula becomes the adjunction formula `2p_a(C) - 2 = C · (C + K)`
(Hartshorne, *Algebraic Geometry*, V, Exercise 1.3). Conversely, for any class `κ` the adjunction
formula with `κ` in place of `K` holds exactly when `λ(c) = -(c · κ)`, the linear part of
Riemann–Roch for `c` (`Chow.two_mul_genus_sub_two_eq_classIntersectionNumber_mul_iff`).

On the projective plane the formula needs no canonical class at all: a curve `C ⊆ ℙ²` whose
ideal sheaf has class `𝒪(-d)`, that is a plane curve of degree `d`, has `2χ(C, 𝒪_C) = d(3 - d)`.
For `d > 0` the vanishing of `H⁰` and `H¹` of `𝒪(-d)` on the plane gives `dim_k H⁰(C, 𝒪_C) = 1`,
so every plane curve of degree `d > 0`, possibly singular, reducible or nonreduced, has arithmetic
genus `(d - 1)(d - 2)/2` (Hartshorne, *Algebraic Geometry*, V, Example 1.5.1). For a smooth
irreducible plane curve given by an equation, the genus is also computed through its function
field by `TauCeti.AlgebraicGeometry.projectivePlaneCurve.genus_eq`.

## Main declarations

* `Chow.two_mul_eulerCharBelow_subscheme`: `2χ(C, 𝒪_C) = λ(c) - c · c`.
* `Chow.two_mul_genus_sub_two`: `2p_a(C) - 2 = c · c - λ(c)` when `dim_k H⁰(C, 𝒪_C) = 1`.
* `Chow.two_mul_genus_sub_two_eq_classIntersectionNumber_mul_iff`: the adjunction formula
  `2p_a(C) - 2 = c · (c κ)` for a class `κ` is equivalent to `λ(c) = -(c · κ)`.
* `Chow.two_mul_eulerCharBelow_subscheme_projectivePlane`: `2χ(C, 𝒪_C) = d(3 - d)` for a plane
  curve of degree `d`.
* `Chow.finrank_cohomology_zero_subscheme_projectivePlane`: `dim_k H⁰(C, 𝒪_C) = 1` for a plane
  curve of degree `d > 0`.
* `Chow.two_mul_finrank_cohomology_one_projectivePlane`: `2p_a(C) = (d - 1)(d - 2)` for a plane
  curve of degree `d > 0`.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter V, Proposition 1.5, Exercise 1.3 and
  Example 1.5.1.
* [The Stacks Project, Lemma 33.45.1, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM).
* The comparison of adjunction with Riemann–Roch for the class of the curve follows
  `two_mul_genus_sub_two_eq_intersection_iff_riemannRoch` in
  [QPainleve's adjunction file](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Chow/Adjunction.lean)
  (Apache-2.0), which states it for the canonical bundle of a smooth surface.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.SymmetricAlgebra
open Module (finrank)

universe u

namespace TauCeti.AlgebraicGeometry.Chow

section Surface

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
  {I : X.IdealSheafData}

/-- The subscheme of an ideal sheaf on a projective scheme is projective, so its cohomology is
finite-dimensional and its genus is defined. -/
local instance (J : X.IdealSheafData) :
    FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial J.subscheme).obj 1) :=
  have : J.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k J.subschemeι
  Scheme.Modules.finite_cohomology_of_isProjectiveOver k _ 1

/-- On a projective scheme of dimension at most two, the Euler characteristic of the structure
sheaf of an effective Cartier divisor `C = V(I)` is `χ(𝒪_X) - χ(𝒪_X(-C))`, the ideal class being
that of `𝒪_X(-C)`. -/
private theorem eulerCharBelow_one_subscheme (hdim : topologicalKrullDim X ≤ 2)
    (hI : I.IsEffectiveCartier) :
    LineBundleClass.eulerCharBelow k (1 : LineBundleClass I.subscheme) 2 =
      LineBundleClass.eulerCharBelow k (1 : LineBundleClass X) 3 -
        LineBundleClass.eulerCharBelow k (LineBundleClass.mk hI.toInvertibleSheaf) 3 := by
  have hC : topologicalKrullDim I.subscheme < (2 : ℕ) :=
    (hI.topologicalKrullDim_subscheme_le (d := 1) hdim).trans_lt (by decide)
  have h := hI.eulerCharBelow_sub_eulerCharBelow_mul_mk k hC 1
  rwa [one_mul, LineBundleClass.pullback_one, eq_comm] at h

variable [IsIntegral X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]

/-- **Adjunction without the canonical class.** Let `C = V(I)` be an effective Cartier divisor on
an integral projective scheme of dimension at most two over `k` with factorial local rings, and let
`c = [𝒪_X(C)]`. Then `2χ(C, 𝒪_C) = λ(c) - c · c`, where `λ(a) = χ(a) - χ(a⁻¹)` is the linear part
`Chow.eulerCharLinearForm` of the Euler characteristic. The divisor `C` need not be reduced or
irreducible. -/
theorem two_mul_eulerCharBelow_subscheme (hdim : topologicalKrullDim X ≤ 2)
    (hI : I.IsEffectiveCartier) :
    2 * LineBundleClass.eulerCharBelow k (1 : LineBundleClass I.subscheme) 2 =
      eulerCharLinearForm k hdim (Additive.ofMul (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹) -
        classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
          (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ := by
  set J := LineBundleClass.mk hI.toInvertibleSheaf
  have h := two_mul_eulerCharBelow k hdim J
  rw [eulerCharBelow_one_subscheme k hdim hI, classIntersectionNumber_inv_inv k hdim,
    ofMul_inv, map_neg]
  linarith

/-- **Adjunction without the canonical class, genus form.** Let `C = V(I)` be an effective Cartier
divisor on an integral projective scheme of dimension at most two over `k` with factorial local
rings, whose global functions are the constants, `dim_k H⁰(C, 𝒪_C) = 1`. With `c = [𝒪_X(C)]`, the
arithmetic genus `p_a(C) = dim_k H¹(C, 𝒪_C)` satisfies `2p_a(C) - 2 = c · c - λ(c)`, where `λ` is
the linear part `Chow.eulerCharLinearForm` of the Euler characteristic. -/
theorem two_mul_genus_sub_two (hdim : topologicalKrullDim X ≤ 2) (hI : I.IsEffectiveCartier)
    (h0 : finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) = 1) :
    2 * (I.subscheme.genus k : ℤ) - 2 =
      classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
          (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ -
        eulerCharLinearForm k hdim
          (Additive.ofMul (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹) := by
  have h := two_mul_eulerCharBelow_subscheme k hdim hI
  rw [LineBundleClass.eulerCharBelow_one, Scheme.Modules.eulerCharBelow_two, h0,
    Nat.cast_one] at h
  rw [Scheme.genus_def]
  linarith

/-- **Adjunction is the linear part of Riemann–Roch for the curve.** Let `C = V(I)` be an
effective Cartier divisor with constant global functions on an integral projective scheme of
dimension at most two over `k` with factorial local rings, and `c = [𝒪_X(C)]`. For every class
`κ`, the adjunction formula `2p_a(C) - 2 = c · (c κ)` holds if and only if `λ(c) = -(c · κ)`, that
is if and only if `κ` satisfies the linear part of Riemann–Roch for `c`. On a smooth projective
surface, Riemann–Roch provides this for the canonical class `κ = K`. -/
theorem two_mul_genus_sub_two_eq_classIntersectionNumber_mul_iff (hdim : topologicalKrullDim X ≤ 2)
    (hI : I.IsEffectiveCartier)
    (h0 : finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) = 1)
    (κ : LineBundleClass X) :
    2 * (I.subscheme.genus k : ℤ) - 2 =
        classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹
          ((LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ * κ) ↔
      eulerCharLinearForm k hdim (Additive.ofMul (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹) =
        -classIntersectionNumber k X (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ κ := by
  rw [two_mul_genus_sub_two k hdim hI h0, classIntersectionNumber_mul_right k hdim]
  constructor <;> intro h <;> linarith

end Surface

section ProjectivePlane

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V]

local notation "𝒮" => homogeneousSubmodule k V

/-- **The Euler characteristic of a plane curve.** Let `C = V(I)` be an effective Cartier divisor
on the projective plane `Proj (Sym V)`, with `V` of dimension three over `k`, whose ideal sheaf has
the class of `𝒪(-d)`. Then `2χ(C, 𝒪_C) = d(3 - d)`. The curve may be singular, reducible or
nonreduced. -/
theorem two_mul_eulerCharBelow_subscheme_projectivePlane (hV : finrank k V = 3)
    {I : (Proj 𝒮).IdealSheafData} (hI : I.IsEffectiveCartier) {d : ℤ}
    (hd : LineBundleClass.mk hI.toInvertibleSheaf =
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩ ^ (-d)) :
    2 * LineBundleClass.eulerCharBelow k (1 : LineBundleClass I.subscheme) 2 = d * (3 - d) := by
  have : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
  have hdim : topologicalKrullDim (Proj 𝒮) ≤ 2 := by
    have h := topologicalKrullDim_proj_add_one_le_finrank (M := V) k
    rw [hV] at h
    exact (ENat.WithBot.add_le_add_natCast_right_iff (c := 1)).mp (h.trans_eq (by norm_num))
  have h₀ := two_mul_eulerCharBelow_zpow_twistingSheaf_one hV 0
  have hd' := two_mul_eulerCharBelow_zpow_twistingSheaf_one hV (-d)
  rw [zpow_zero] at h₀
  rw [eulerCharBelow_one_subscheme k hdim hI, hd]
  linear_combination h₀ - hd'

/-- **A plane curve has constant global functions.** Let `C = V(I)` be an effective Cartier divisor
on the projective plane `Proj (Sym V)`, with `V` of dimension three over `k`, whose ideal sheaf has
the class of `𝒪(-d)` with `d > 0`. Then `dim_k H⁰(C, 𝒪_C) = 1`, as for the plane itself, because
`H⁰(ℙ², 𝒪(-d))` and `H¹(ℙ², 𝒪(-d))` vanish. The curve may be singular, reducible or
nonreduced. -/
theorem finrank_cohomology_zero_subscheme_projectivePlane (hV : finrank k V = 3)
    {I : (Proj 𝒮).IdealSheafData} (hI : I.IsEffectiveCartier) {d : ℤ}
    (hd : LineBundleClass.mk hI.toInvertibleSheaf =
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩ ^ (-d)) (hd₀ : 0 < d) :
    finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial I.subscheme).obj 0) = 1 := by
  have : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
  let b := Module.finBasisOfFinrankEq k V hV
  have h := hI.eulerCharBelow_sub_eulerCharBelow_of_subsingleton k (n := 1)
    (L := InvertibleSheaf.trivial _) (M := ⟨Proj.twistingSheaf 𝒮 (-d), inferInstance⟩)
    (by rw [LineBundleClass.mk_trivial, one_mul, hd, lineBundleClass_twistingSheaf_eq_zpow k V])
    (b.subsingleton_cohomology_twistingSheaf_of_lt_card (-d) one_pos (by simp))
  have h₀ : finrank k (Scheme.Modules.Cohomology (Proj.twistingSheaf 𝒮 ((0 : ℕ) : ℤ)) 0) = 1 := by
    rw [finrank_cohomology_zero_twistingSheaf 0 b, Nat.multichoose_zero_right]
  have : Subsingleton (Scheme.Modules.Cohomology (Proj.twistingSheaf 𝒮 (-d)) 0) :=
    subsingleton_cohomology_zero_twistingSheaf_of_neg (neg_neg_of_pos hd₀) b
  have h₁ : (1 : LineBundleClass (Proj 𝒮)) =
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 ((0 : ℕ) : ℤ), inferInstance⟩ := by
    rw [lineBundleClass_twistingSheaf_eq_zpow k V, Nat.cast_zero, zpow_zero]
  rw [LineBundleClass.mk_trivial, LineBundleClass.pullback_one,
    LineBundleClass.eulerCharBelow_one k (X := I.subscheme), h₁, LineBundleClass.eulerCharBelow_mk,
    LineBundleClass.eulerCharBelow_mk] at h
  simp only [Scheme.Modules.eulerCharBelow_succ, Scheme.Modules.eulerCharBelow_zero, pow_zero,
    one_mul, zero_add, Module.finrank_zero_of_subsingleton, Nat.cast_zero, sub_zero] at h
  rw [Nat.cast_zero] at h₀
  rw [h₀, Nat.cast_one] at h
  exact_mod_cast h.symm

/-- **The genus of a plane curve.** Let `C = V(I)` be an effective Cartier divisor on the
projective plane `Proj (Sym V)`, with `V` of dimension three over `k`, whose ideal sheaf has the
class of `𝒪(-d)` with `d > 0`. Then `2p_a(C) = (d - 1)(d - 2)` for the arithmetic genus
`p_a(C) = dim_k H¹(C, 𝒪_C)` (the `Scheme.genus` of `C`). The curve may be singular, reducible or
nonreduced; for a smooth plane curve this is its genus `(d - 1)(d - 2)/2`. -/
theorem two_mul_finrank_cohomology_one_projectivePlane (hV : finrank k V = 3)
    {I : (Proj 𝒮).IdealSheafData} (hI : I.IsEffectiveCartier) {d : ℤ}
    (hd : LineBundleClass.mk hI.toInvertibleSheaf =
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩ ^ (-d)) (hd₀ : 0 < d) :
    2 * (finrank k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial I.subscheme).obj 1) : ℤ) =
      (d - 1) * (d - 2) := by
  have h := two_mul_eulerCharBelow_subscheme_projectivePlane hV hI hd
  rw [LineBundleClass.eulerCharBelow_one, Scheme.Modules.eulerCharBelow_two,
    finrank_cohomology_zero_subscheme_projectivePlane hV hI hd hd₀, Nat.cast_one] at h
  linear_combination -h

end ProjectivePlane

end TauCeti.AlgebraicGeometry.Chow
