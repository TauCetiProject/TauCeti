/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.Hypersurface
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Quotient
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.EulerCharacteristic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.KrullDimension
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.TensorProduct
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ZeroLocus
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Cohomology and arithmetic genus of plane curves

A plane curve `C ⊆ ℙ²` whose ideal sheaf has class `𝒪(-d)` has `2χ(C, 𝒪_C) = d(3 - d)`.
For `d > 0` the vanishing of `H⁰` and `H¹` of `𝒪(-d)` on the plane gives `dim_k H⁰(C, 𝒪_C) = 1`,
so every plane curve of degree `d > 0`, possibly singular, reducible or nonreduced, has arithmetic
genus `(d - 1)(d - 2)/2` (Hartshorne, *Algebraic Geometry*, V, Example 1.5.1). For a plane curve
given by a nonzero equation of degree `d > 0`,
`TauCeti.AlgebraicGeometry.projectivePlaneCurve.genus_eq` deduces this form of the genus from the
results below; for a smooth one, the genus of its function field is computed by
`TauCeti.AlgebraicGeometry.projectivePlaneCurve.genus_functionField`.

In particular this applies to the plane curve `V₊(F)` cut out by a nonzero form `F` of degree
`d > 0`, whose ideal sheaf is `𝒪(-d)`, and hence to `Proj (k[X, Y, Z] ⧸ (P))` for a nonzero
homogeneous polynomial `P` of degree `d > 0`. The latter is identified with the hypersurface
`V₊(F)` in `Proj (Sym (k³))` for the form `F` corresponding to `P` under the basis of `k³`, as the
scheme-theoretic image of the closed immersion `Proj (Sym (k³) ⧸ (F)) ⟶ Proj (Sym (k³))`.

## Main declarations

In the namespace `TauCeti.SymmetricAlgebra`:

* `two_mul_eulerCharBelow_subscheme_projectivePlane`: `2χ(C, 𝒪_C) = d(3 - d)` for a plane
  curve of degree `d`.
* `finrank_cohomology_zero_subscheme_projectivePlane`: `dim_k H⁰(C, 𝒪_C) = 1` for a plane
  curve of degree `d > 0`.
* `two_mul_genus_subscheme_projectivePlane`: `2p_a(C) = (d - 1)(d - 2)` for a plane
  curve of degree `d > 0`.
* `two_mul_genus_subscheme_hypersurfaceIdeal`: `2p_a(C) = (d - 1)(d - 2)` for the plane curve
  `C = V₊(F)` of a nonzero form `F` of degree `d > 0`.

In the namespace `HomogeneousIdeal`:

* `HomogeneousIdeal.two_mul_genus_proj_quotientGrading`: `2p_a(C) = (d - 1)(d - 2)` for the plane
  curve `C = Proj (k[X, Y, Z] ⧸ (P))` of a nonzero homogeneous polynomial `P` of degree `d > 0`.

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

/-- **The arithmetic genus of a plane curve given by an equation.** The plane curve `V₊(F)` of a
nonzero form `F` of degree `d > 0` in the projective plane `Proj (Sym V)`, with `V` of dimension
three over `k`, has `2p_a = (d - 1)(d - 2)`. The curve may be singular, reducible or nonreduced;
for example every plane cubic, smooth or not, has arithmetic genus one. -/
theorem two_mul_genus_subscheme_hypersurfaceIdeal (hV : finrank k V = 3) {d : ℕ} {F : 𝒮 d}
    (hF : F ≠ 0) (hd : 0 < d) :
    letI := Module.finite_of_finrank_eq_succ hV
    2 * ((hypersurfaceIdeal k F).subscheme.genus k : ℤ) = (d - 1) * (d - 2) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hV
  exact two_mul_genus_subscheme_projectivePlane hV (isEffectiveCartier_hypersurfaceIdeal k hF)
    ((mk_toInvertibleSheaf_hypersurfaceIdeal hF).trans
      (lineBundleClass_twistingSheaf_eq_zpow k V (-d))) (by exact_mod_cast hd)

end TauCeti.SymmetricAlgebra

namespace HomogeneousIdeal

open CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {d : ℕ}

/-- **The arithmetic genus of a plane curve given by a homogeneous polynomial.** For a homogeneous
ideal `I` of `k[X, Y, Z]` generated by a nonzero homogeneous polynomial `P` of degree `d > 0`, the
plane curve `C = Proj (k[X, Y, Z] ⧸ I)` has `2p_a(C) = (d - 1)(d - 2)`. The curve may be singular,
reducible or nonreduced. -/
theorem two_mul_genus_proj_quotientGrading
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin 3) k)) {P : MvPolynomial (Fin 3) k}
    (hI : I.toIdeal = Ideal.span {P}) (hP : P.IsHomogeneous d) (hP₀ : P ≠ 0) (hd : 0 < d) :
    2 * ((Proj I.quotientGrading).genus k : ℤ) = (d - 1) * (d - 2) := by
  -- Transport `I` to the symmetric algebra `Sym (k³) ≅ k[X, Y, Z]` of the standard basis.
  let b := Pi.basisFun k (Fin 3)
  let e := _root_.SymmetricAlgebra.equivMvPolynomial b
  let F : TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 3 → k) d :=
    ⟨e.symm P, _root_.SymmetricAlgebra.equivMvPolynomial_symm_mem_homogeneousSubmodule b hP⟩
  have hF : F ≠ 0 := fun h ↦
    hP₀ (e.symm.injective ((congrArg Subtype.val h).trans (map_zero _).symm))
  let J := I.map (_root_.SymmetricAlgebra.equivMvPolynomialSymmGraded b)
  have hJ : J.toIdeal = Ideal.span {(F : _root_.SymmetricAlgebra k (Fin 3 → k))} := by
    rw [toIdeal_map, hI, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun x ↦ Ideal.span {x})
      (_root_.SymmetricAlgebra.equivMvPolynomialSymmGraded_apply b P)
  have hle : J.toIdeal ≤ I.toIdeal.comap
      (_root_.SymmetricAlgebra.equivMvPolynomialGraded b).toRingHom :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦ by simpa [Ideal.mem_comap] using hx
  -- The two quotients are isomorphic graded rings.
  let ψ' := J.quotientGradingMap I (_root_.SymmetricAlgebra.equivMvPolynomialGraded b) hle
  let ψ := I.quotientGradingMap J (_root_.SymmetricAlgebra.equivMvPolynomialSymmGraded b)
    Ideal.le_comap_map
  have hψ' (x) : ψ' (Ideal.Quotient.mk J.toIdeal x) = Ideal.Quotient.mk I.toIdeal (e x) :=
    (quotientGradingMap_mk J I _ hle x).trans
      (congrArg _ (_root_.SymmetricAlgebra.equivMvPolynomialGraded_apply b x))
  have h₁ : Function.RightInverse ψ ψ' :=
    quotientGradingMap_leftInverse I J _ _ Ideal.le_comap_map hle fun x ↦ by
      simpa only [_root_.SymmetricAlgebra.equivMvPolynomialSymmGraded_apply,
        _root_.SymmetricAlgebra.equivMvPolynomialGraded_apply] using e.apply_symm_apply x
  have h₂ : Function.LeftInverse ψ ψ' :=
    quotientGradingMap_leftInverse J I _ _ hle Ideal.le_comap_map fun x ↦ by
      simpa only [_root_.SymmetricAlgebra.equivMvPolynomialSymmGraded_apply,
        _root_.SymmetricAlgebra.equivMvPolynomialGraded_apply] using e.symm_apply_apply x
  -- So `Proj (k[X, Y, Z] ⧸ I)` is isomorphic over `k` to the image of `Proj (Sym (k³) ⧸ J)`.
  let f : Proj I.quotientGrading ⟶ J.projι.image :=
    (Proj.mapIso ψ' ψ h₁ h₂).hom ≫ J.projι.toImage
  have : f.IsOver (Spec (.of k)) := by
    constructor
    rw [over_proj_quotientGrading, Scheme.IdealSheafData.over_eq_subschemeι_comp,
      Category.assoc, Scheme.Hom.toImage_imageι_assoc, TauCeti.SymmetricAlgebra.over_eq_projToSpec,
      TauCeti.SymmetricAlgebra.projToSpec_def, ← Proj.toSpecCoeff_def, projι_toSpecCoeff,
      Proj.mapIso_hom]
    refine Proj.map_toSpecCoeff _ _ _ fun r ↦ Subtype.ext ?_
    simp only [GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap,
      ← Ideal.Quotient.mk_algebraMap]
    rw [hψ', e.commutes]
  have h := TauCeti.SymmetricAlgebra.two_mul_genus_subscheme_hypersurfaceIdeal
    (Module.finrank_fin_fun k) hF hd
  rw [← TauCeti.SymmetricAlgebra.ker_projι_eq_hypersurfaceIdeal J hJ] at h
  rwa [genus_eq_of_isIso k f]

end HomogeneousIdeal
