/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.EulerCharacteristic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.KrullDimension
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct

/-!
# Cohomology and arithmetic genus of plane curves

A plane curve `C ⊆ ℙ²` whose ideal sheaf has class `𝒪(-d)` has `2χ(C, 𝒪_C) = d(3 - d)`.
For `d > 0` the vanishing of `H⁰` and `H¹` of `𝒪(-d)` on the plane gives `dim_k H⁰(C, 𝒪_C) = 1`,
so every plane curve of degree `d > 0`, possibly singular, reducible or nonreduced, has arithmetic
genus `(d - 1)(d - 2)/2` (Hartshorne, *Algebraic Geometry*, V, Example 1.5.1). For a smooth
irreducible plane curve given by an equation, the genus is also computed through its function
field by `TauCeti.AlgebraicGeometry.projectivePlaneCurve.genus_eq`.

## Main declarations

All in the namespace `TauCeti.SymmetricAlgebra`:

* `two_mul_eulerCharBelow_subscheme_projectivePlane`: `2χ(C, 𝒪_C) = d(3 - d)` for a plane
  curve of degree `d`.
* `eulerDegree_pullback_zpow_twistingSheaf_one_projectivePlane`: the restriction of `𝒪(m)` to a
  plane curve of degree `d` has degree `md`.
* `finrank_cohomology_zero_subscheme_projectivePlane`: `dim_k H⁰(C, 𝒪_C) = 1` for a plane
  curve of degree `d > 0`.
* `two_mul_genus_subscheme_projectivePlane`: `2p_a(C) = (d - 1)(d - 2)` for a plane
  curve of degree `d > 0`.

-/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open Module (finrank)

universe u

namespace TauCeti.SymmetricAlgebra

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
  have hdim := topologicalKrullDim_proj_le_of_finrank_eq_succ (n := 2) hV
  have h₀ := two_mul_eulerCharBelow_zpow_twistingSheaf_one hV 0
  have hd' := two_mul_eulerCharBelow_zpow_twistingSheaf_one hV (-d)
  rw [zpow_zero] at h₀
  rw [hI.eulerCharBelow_one_subscheme k (n := 1) (by exact_mod_cast hdim), hd]
  linear_combination h₀ - hd'

/-- **The degree of `𝒪(m)` on a plane curve.** Let `C = V(I)` be an effective Cartier divisor on
the projective plane `Proj (Sym V)`, with `V` of dimension three over `k`, whose ideal sheaf has
the class of `𝒪(-d)`. Then the restriction of `𝒪(m)` to `C` has degree `md`. The curve may be
singular, reducible or nonreduced. -/
theorem eulerDegree_pullback_zpow_twistingSheaf_one_projectivePlane (hV : finrank k V = 3)
    {I : (Proj 𝒮).IdealSheafData} (hI : I.IsEffectiveCartier) {d : ℤ}
    (hd : LineBundleClass.mk hI.toInvertibleSheaf =
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩ ^ (-d)) (m : ℤ) :
    LineBundleClass.eulerDegree k (LineBundleClass.pullback I.subschemeι
      (LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩ ^ m)) = m * d := by
  have : Module.Finite k V := Module.finite_of_finrank_eq_succ hV
  have : I.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  have hC : topologicalKrullDim I.subscheme < (2 : ℕ) :=
    (hI.topologicalKrullDim_subscheme_le (d := 1)
      (by exact_mod_cast topologicalKrullDim_proj_le_of_finrank_eq_succ (n := 2) hV)).trans_lt
        (by exact_mod_cast one_lt_two)
  have hχ := two_mul_eulerCharBelow_zpow_twistingSheaf_one hV
  have hC₁ := two_mul_eulerCharBelow_subscheme_projectivePlane hV hI hd
  rw [LineBundleClass.eulerDegree_eq_eulerCharBelow_sub,
    ← hI.eulerCharBelow_sub_eulerCharBelow_mul_mk k hC, hd, ← zpow_add]
  linarith [hχ m, hχ (m + -d)]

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
theorem two_mul_genus_subscheme_projectivePlane (hV : finrank k V = 3)
    {I : (Proj 𝒮).IdealSheafData} (hI : I.IsEffectiveCartier) {d : ℤ}
    (hd : LineBundleClass.mk hI.toInvertibleSheaf =
      LineBundleClass.mk ⟨Proj.twistingSheaf 𝒮 1, inferInstance⟩ ^ (-d)) (hd₀ : 0 < d) :
    letI := Module.finite_of_finrank_eq_succ hV
    2 * (I.subscheme.genus k : ℤ) = (d - 1) * (d - 2) := by
  have h := two_mul_eulerCharBelow_subscheme_projectivePlane hV hI hd
  rw [LineBundleClass.eulerCharBelow_one, Scheme.Modules.eulerCharBelow_two,
    finrank_cohomology_zero_subscheme_projectivePlane hV hI hd hd₀, Nat.cast_one] at h
  rw [Scheme.genus_def]
  linear_combination -h

end TauCeti.SymmetricAlgebra
