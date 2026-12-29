/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Product
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Torsion
import TauCeti.LinearAlgebra.Isomorphisms
import TauCeti.LinearAlgebra.Trace.QuasiInverse

/-!
# Homomorphism groups of isogenous abelian varieties

Let `f : X ⟶ Y` and `g : Y ⟶ X` be homomorphisms of abelian varieties whose composites `f ≫ g`
and `g ≫ f` are multiplication by the same integer `n ≠ 0`, as for an isogeny and its
quasi-inverse (`AbelianVariety.IsIsogeny.exists_comp_eq_mulBy_deg`). Composing with `f` and `g`
maps the homomorphism groups `Hom(Y, X)` and `Hom(X, Y)` and the endomorphism ring `End X` into
one another, with composites multiplication by `n`. Since these groups are torsion-free, the maps
are injective. So if `End X` is finitely generated, so are `Hom(Y, X)` and `Hom(X, Y)`; if
`Hom(Y, X)` is finitely generated, so is `End X`; and `Hom(Y, X)` and `End X` have the same rank.
By cyclicity of the trace, postcomposition with `a ∈ End X` has the same trace on `Hom(Y, X)` as
left multiplication by `a` on `End X`.

## Main results

* `AbelianVariety.finite_end_of_finite_hom`, `AbelianVariety.finite_hom_of_finite_end` and
  `AbelianVariety.finite_hom_of_finite_end'`: a finitely generated `Hom(Y, X)` gives a finitely
  generated `End X`, and a finitely generated `End X` gives finitely generated `Hom(Y, X)` and
  `Hom(X, Y)`.
* `AbelianVariety.finrank_hom_eq_finrank_end`: `Hom(Y, X)` and `End X` have the same rank.
* `AbelianVariety.trace_rightComp_eq_trace_mulLeft`: postcomposition with `a` on `Hom(Y, X)` and
  left multiplication by `a` on `End X` have the same trace.
-/

public section

open CategoryTheory Module

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

variable {K : Type u} [Field K] {X Y : AbelianVariety K}

noncomputable section

/-- Precomposition `u ↦ f ≫ u` by `f : X ⟶ Y`, from the homomorphisms `Y ⟶ X` to `End X`. -/
private def precompToEnd (f : X ⟶ Y) : Additive (Y ⟶ X) →ₗ[ℤ] End X :=
  (compEnd X Y).flip (.ofMul f)

/-- Precomposition `x ↦ g ≫ x` by `g : Y ⟶ X`, from `End X` to the homomorphisms `Y ⟶ X`. -/
private def precompOfEnd (g : Y ⟶ X) : End X →ₗ[ℤ] Additive (Y ⟶ X) where
  toFun x := Additive.ofMul (g ≫ x.toHom)
  map_add' x y := by simp
  map_smul' n x := by rw [End.toHom_zsmul]; simp

/-- Postcomposition `v ↦ v ≫ g` by `g : Y ⟶ X`, from the homomorphisms `X ⟶ Y` to `End X`. -/
private def postcompToEnd (g : Y ⟶ X) : Additive (X ⟶ Y) →ₗ[ℤ] End X :=
  compEnd X Y (.ofMul g)

/-- Postcomposition `x ↦ x ≫ f` by `f : X ⟶ Y`, from `End X` to the homomorphisms `X ⟶ Y`. -/
private def postcompOfEnd (f : X ⟶ Y) : End X →ₗ[ℤ] Additive (X ⟶ Y) where
  toFun x := Additive.ofMul (x.toHom ≫ f)
  map_add' x y := by simp
  map_smul' n x := by rw [End.toHom_zsmul]; simp

variable {f : X ⟶ Y} {g : Y ⟶ X} {n : ℤ} (hfg : f ≫ g = mulBy X n) (hgf : g ≫ f = mulBy Y n)

include hgf in
private lemma precompOfEnd_comp_precompToEnd :
    precompOfEnd g ∘ₗ precompToEnd f = n • LinearMap.id := by
  ext u
  simp [precompOfEnd, precompToEnd, ← Category.assoc, hgf, mulBy_eq_zpow]

include hfg in
private lemma precompToEnd_comp_precompOfEnd :
    precompToEnd f ∘ₗ precompOfEnd g = n • LinearMap.id := by
  refine LinearMap.ext fun x ↦ End.ext ?_
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, End.toHom_zsmul]
  simp [precompOfEnd, precompToEnd, ← Category.assoc, hfg, mulBy_eq_zpow]

include hgf in
private lemma postcompOfEnd_comp_postcompToEnd :
    postcompOfEnd f ∘ₗ postcompToEnd g = n • LinearMap.id := by
  ext v
  simp [postcompOfEnd, postcompToEnd, hgf, mulBy_eq_zpow]

include hfg in
/-- If `f ≫ g` is multiplication by `n ≠ 0` and the homomorphisms `Y ⟶ X` are finitely generated,
so is `End X`. -/
theorem finite_end_of_finite_hom (hn : n ≠ 0) [Module.Finite ℤ (Additive (Y ⟶ X))] :
    Module.Finite ℤ (End X) :=
  Module.Finite.of_injective _ (LinearMap.injective_of_comp_eq_smul
    (IsRegular.of_ne_zero hn).isSMulRegular (precompToEnd_comp_precompOfEnd hfg))

include hgf in
/-- If `g ≫ f` is multiplication by `n ≠ 0` and `End X` is finitely generated, so are the
homomorphisms `Y ⟶ X`. -/
theorem finite_hom_of_finite_end (hn : n ≠ 0) [Module.Finite ℤ (End X)] :
    Module.Finite ℤ (Additive (Y ⟶ X)) :=
  Module.Finite.of_injective _ (LinearMap.injective_of_comp_eq_smul
    (IsRegular.of_ne_zero hn).isSMulRegular (precompOfEnd_comp_precompToEnd hgf))

include hgf in
/-- If `g ≫ f` is multiplication by `n ≠ 0` and `End X` is finitely generated, so are the
homomorphisms `X ⟶ Y`. -/
theorem finite_hom_of_finite_end' (hn : n ≠ 0) [Module.Finite ℤ (End X)] :
    Module.Finite ℤ (Additive (X ⟶ Y)) :=
  Module.Finite.of_injective _ (LinearMap.injective_of_comp_eq_smul
    (IsRegular.of_ne_zero hn).isSMulRegular (postcompOfEnd_comp_postcompToEnd hgf))

include hfg hgf in
/-- If `f : X ⟶ Y` and `g : Y ⟶ X` compose both ways to multiplication by `n ≠ 0`, then the
homomorphisms `Y ⟶ X` and the endomorphisms of `X` have the same rank. -/
theorem finrank_hom_eq_finrank_end (hn : n ≠ 0) [Module.Finite ℤ (Additive (Y ⟶ X))] :
    finrank ℤ (Additive (Y ⟶ X)) = finrank ℤ (End X) := by
  have := finite_end_of_finite_hom hfg hn
  exact le_antisymm (LinearMap.finrank_le_finrank_of_injective
      (LinearMap.injective_of_comp_eq_smul (IsRegular.of_ne_zero hn).isSMulRegular
        (precompOfEnd_comp_precompToEnd hgf)))
    (LinearMap.finrank_le_finrank_of_injective
      (LinearMap.injective_of_comp_eq_smul (IsRegular.of_ne_zero hn).isSMulRegular
        (precompToEnd_comp_precompOfEnd hfg)))

include hfg hgf in
/-- If `f : X ⟶ Y` and `g : Y ⟶ X` compose both ways to multiplication by `n ≠ 0`, then
postcomposition `u ↦ u ≫ a` with `a ∈ End X` has the same trace on the homomorphisms `Y ⟶ X` as
left multiplication by `a` on `End X`. -/
theorem trace_rightComp_eq_trace_mulLeft (hn : n ≠ 0) [Module.Finite ℤ (Additive (Y ⟶ X))]
    (a : End X) :
    LinearMap.trace ℤ (Additive (Y ⟶ X))
        (MonoidHom.toAdditive (Hom.rightComp Y a.toHom)).toIntLinearMap =
      LinearMap.trace ℤ (End X) (LinearMap.mulLeft ℤ a) := by
  have := finite_end_of_finite_hom hfg hn
  refine mul_left_cancel₀ hn (LinearMap.mul_trace_eq_mul_trace_of_comp_eq_smul _ _ n
    (precompOfEnd_comp_precompToEnd hgf) (precompToEnd_comp_precompOfEnd hfg) ?_)
  refine LinearMap.ext fun u ↦ End.ext ?_
  simp [precompToEnd]

end

end TauCeti.AlgebraicGeometry.AbelianVariety
