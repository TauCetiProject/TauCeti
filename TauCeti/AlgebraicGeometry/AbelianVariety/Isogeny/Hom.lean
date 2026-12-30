/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Product
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Finite
import TauCeti.LinearAlgebra.Isomorphisms
import TauCeti.LinearAlgebra.Trace.QuasiInverse

/-!
# Homomorphism groups of isogenous abelian varieties

Let `f : X ⟶ Y` and `g : Y ⟶ X` be homomorphisms of abelian varieties whose composites `f ≫ g`
and `g ≫ f` are multiplication by the same integer `n ≠ 0`, as for an isogeny and its
quasi-inverse (`AbelianVariety.IsIsogeny.exists_comp_eq_mulBy_deg`). Composing with `f` and `g`
maps the homomorphism group `Hom(Y, X)` and the endomorphism ring `End X` into one another, with
composites multiplication by `n`. Since these groups are free of finite rank
(`TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Finite`), the maps are injective and `Hom(Y, X)`
and `End X` have the same rank.
By cyclicity of the trace, postcomposition with `a ∈ End X` has the same trace on `Hom(Y, X)` as
left multiplication by `a` on `End X`.

## Main results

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

include hfg hgf in
/-- If `f : X ⟶ Y` and `g : Y ⟶ X` compose both ways to multiplication by `n ≠ 0`, then the
homomorphisms `Y ⟶ X` and the endomorphisms of `X` have the same rank. -/
theorem finrank_hom_eq_finrank_end (hn : n ≠ 0) :
    finrank ℤ (Additive (Y ⟶ X)) = finrank ℤ (End X) :=
  le_antisymm (LinearMap.finrank_le_finrank_of_injective
      (LinearMap.injective_of_comp_eq_smul (IsRegular.of_ne_zero hn).isSMulRegular
        (precompOfEnd_comp_precompToEnd hgf)))
    (LinearMap.finrank_le_finrank_of_injective
      (LinearMap.injective_of_comp_eq_smul (IsRegular.of_ne_zero hn).isSMulRegular
        (precompToEnd_comp_precompOfEnd hfg)))

include hfg hgf in
/-- If `f : X ⟶ Y` and `g : Y ⟶ X` compose both ways to multiplication by `n ≠ 0`, then
postcomposition `u ↦ u ≫ a` with `a ∈ End X` has the same trace on the homomorphisms `Y ⟶ X` as
left multiplication by `a` on `End X`. -/
theorem trace_rightComp_eq_trace_mulLeft (hn : n ≠ 0) (a : End X) :
    LinearMap.trace ℤ (Additive (Y ⟶ X))
        (MonoidHom.toAdditive (Hom.rightComp Y a.toHom)).toIntLinearMap =
      LinearMap.trace ℤ (End X) (LinearMap.mulLeft ℤ a) := by
  refine mul_left_cancel₀ hn (LinearMap.mul_trace_eq_mul_trace_of_comp_eq_smul _ _ n
    (precompOfEnd_comp_precompToEnd hgf) (precompToEnd_comp_precompOfEnd hfg) ?_)
  refine LinearMap.ext fun u ↦ End.ext ?_
  simp [precompToEnd]

end

end TauCeti.AlgebraicGeometry.AbelianVariety
