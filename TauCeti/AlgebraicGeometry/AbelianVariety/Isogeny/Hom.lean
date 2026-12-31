/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Trace
public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Product
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Isogenous
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Finite
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.QuasiInverse
import TauCeti.LinearAlgebra.Isomorphisms
import TauCeti.LinearAlgebra.Trace.QuasiInverse

/-!
# Homomorphism groups of isogenous abelian varieties

Let `f : X ⟶ Y` and `g : Y ⟶ X` be homomorphisms of abelian varieties whose composites `f ≫ g`
and `g ≫ f` are multiplication by the same integer `n ≠ 0`, as for an isogeny and its
quasi-inverse (`AbelianVariety.IsIsogeny.exists_comp_eq_mulBy_deg`). Then composition with `f` is
injective on homomorphism groups, on either side. As these groups are free of finite rank
(`TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Finite`), the rank of `Hom(A, B)` depends only on the
isogeny classes of `A` and `B`.

Composing with `f` and `g` maps the homomorphism group `Hom(Y, X)` and the endomorphism ring
`End X` into one another, with composites multiplication by `n`. Hence precomposition with `f` and
postcomposition with `g` are injective maps `Hom(Y, X) → End X` and `Hom(X, Y) → End X` whose images
contain `n • End X`, and `Hom(Y, X)` and `End X` have the same rank.
By cyclicity of the trace, postcomposition with `a ∈ End X` has the same trace on `Hom(Y, X)` as
left multiplication by `a` on `End X`.

## Main results

* `AbelianVariety.injective_leftComp`, `AbelianVariety.injective_rightComp`: precomposition
  `u ↦ f ≫ u` on `Hom(Y, Z)` and postcomposition `v ↦ v ≫ f` on `Hom(Z, X)` are injective.
* `AbelianVariety.IsIsogenous.finrank_hom_eq`: if `A` is isogenous to `A'` and `B` to `B'`, then
  `Hom(A, B)` and `Hom(A', B')` have the same rank.
* `AbelianVariety.injective_compEnd_flip`, `AbelianVariety.injective_compEnd`: precomposition
  `u ↦ f ≫ u` and postcomposition `v ↦ v ≫ g` into `End X` are injective.
* `AbelianVariety.zsmul_mem_range_compEnd_flip`, `AbelianVariety.zsmul_mem_range_compEnd`: for
  `a ∈ End X`, the endomorphism `n • a` is a precomposition `f ≫ u` and a postcomposition
  `v ≫ g`.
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
/-- If `g ≫ f` is multiplication by `n ≠ 0`, then precomposition `u ↦ f ≫ u` from the
homomorphisms `Y ⟶ Z` to the homomorphisms `X ⟶ Z` is injective. -/
theorem injective_leftComp (hn : n ≠ 0) (Z : AbelianVariety K) :
    Function.Injective (MonoidHom.toAdditive (Hom.leftComp Z f)).toIntLinearMap := by
  refine LinearMap.injective_of_comp_eq_smul
    (g := (MonoidHom.toAdditive (Hom.leftComp Z g)).toIntLinearMap)
    (IsRegular.of_ne_zero hn).isSMulRegular ?_
  ext u
  simp [← Category.assoc, hgf, mulBy_eq_zpow]

include hfg in
/-- If `f ≫ g` is multiplication by `n ≠ 0`, then postcomposition `v ↦ v ≫ f` from the
homomorphisms `Z ⟶ X` to the homomorphisms `Z ⟶ Y` is injective. -/
theorem injective_rightComp (hn : n ≠ 0) (Z : AbelianVariety K) :
    Function.Injective (MonoidHom.toAdditive (Hom.rightComp Z f)).toIntLinearMap := by
  refine LinearMap.injective_of_comp_eq_smul
    (g := (MonoidHom.toAdditive (Hom.rightComp Z g)).toIntLinearMap)
    (IsRegular.of_ne_zero hn).isSMulRegular ?_
  ext v
  simp [Category.assoc, hfg, mulBy_eq_zpow]

include hfg hgf in
/-- The rank of `Hom(X, Z)` does not change when `X` is replaced by `Y`. -/
private theorem finrank_hom_congr_left (hn : n ≠ 0) (Z : AbelianVariety K) :
    finrank ℤ (Additive (X ⟶ Z)) = finrank ℤ (Additive (Y ⟶ Z)) :=
  le_antisymm (LinearMap.finrank_le_finrank_of_injective (injective_leftComp hfg hn Z))
    (LinearMap.finrank_le_finrank_of_injective (injective_leftComp hgf hn Z))

include hfg hgf in
/-- The rank of `Hom(Z, X)` does not change when `X` is replaced by `Y`. -/
private theorem finrank_hom_congr_right (hn : n ≠ 0) (Z : AbelianVariety K) :
    finrank ℤ (Additive (Z ⟶ X)) = finrank ℤ (Additive (Z ⟶ Y)) :=
  le_antisymm (LinearMap.finrank_le_finrank_of_injective (injective_rightComp hfg hn Z))
    (LinearMap.finrank_le_finrank_of_injective (injective_rightComp hgf hn Z))

/-- The rank of `Hom(A, B)` depends only on the isogeny classes of `A` and `B`. -/
theorem IsIsogenous.finrank_hom_eq {A A' B B' : AbelianVariety K} (hA : IsIsogenous A A')
    (hB : IsIsogenous B B') :
    finrank ℤ (Additive (A ⟶ B)) = finrank ℤ (Additive (A' ⟶ B')) := by
  obtain ⟨_, hf⟩ := isIsogenous_def.mp hA
  obtain ⟨_, hg⟩ := isIsogenous_def.mp hB
  obtain ⟨_, h₁, h₂⟩ := hf.exists_comp_eq_mulBy_deg
  obtain ⟨_, h₃, h₄⟩ := hg.exists_comp_eq_mulBy_deg
  exact (finrank_hom_congr_left h₁ h₂ (Int.natCast_ne_zero.mpr (deg_pos hf).ne') B).trans
    (finrank_hom_congr_right h₃ h₄ (Int.natCast_ne_zero.mpr (deg_pos hg).ne') A')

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

include hfg in
private lemma postcompToEnd_comp_postcompOfEnd :
    postcompToEnd g ∘ₗ postcompOfEnd f = n • LinearMap.id := by
  refine LinearMap.ext fun x ↦ End.ext ?_
  rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, End.toHom_zsmul]
  simp [postcompOfEnd, postcompToEnd, toHom_compEnd, Category.assoc, hfg, mulBy_eq_zpow]

include hgf in
/-- If `g ≫ f` is multiplication by `n ≠ 0`, then precomposition `u ↦ f ≫ u` from the
homomorphisms `Y ⟶ X` to `End X` is injective. -/
theorem injective_compEnd_flip (hn : n ≠ 0) : Function.Injective ((compEnd X Y).flip (.ofMul f)) :=
  fun _ _ h ↦ injective_leftComp hgf hn X (by simpa using congrArg End.toHom h)

include hgf in
/-- If `g ≫ f` is multiplication by `n ≠ 0`, then postcomposition `v ↦ v ≫ g` from the
homomorphisms `X ⟶ Y` to `End X` is injective. -/
theorem injective_compEnd (hn : n ≠ 0) : Function.Injective (compEnd X Y (.ofMul g)) :=
  fun _ _ h ↦ injective_rightComp hgf hn X (by simpa using congrArg End.toHom h)

include hfg in
/-- If `f ≫ g` is multiplication by `n`, then `n • a` is the precomposition `f ≫ (g ≫ a)` for every
`a ∈ End X`. -/
theorem zsmul_mem_range_compEnd_flip (a : End X) :
    n • a ∈ LinearMap.range ((compEnd X Y).flip (.ofMul f)) :=
  ⟨precompOfEnd g a, by
    simpa [precompToEnd] using LinearMap.congr_fun (precompToEnd_comp_precompOfEnd hfg) a⟩

include hfg in
/-- If `f ≫ g` is multiplication by `n`, then `n • a` is the postcomposition `(a ≫ f) ≫ g` for every
`a ∈ End X`. -/
theorem zsmul_mem_range_compEnd (a : End X) :
    n • a ∈ LinearMap.range (compEnd X Y (.ofMul g)) :=
  ⟨postcompOfEnd f a, by
    simpa [postcompToEnd] using LinearMap.congr_fun (postcompToEnd_comp_postcompOfEnd hfg) a⟩

include hfg hgf in
/-- If `f : X ⟶ Y` and `g : Y ⟶ X` compose both ways to multiplication by `n ≠ 0`, then the
homomorphisms `Y ⟶ X` and the endomorphisms of `X` have the same rank. -/
theorem finrank_hom_eq_finrank_end (hn : n ≠ 0) :
    finrank ℤ (Additive (Y ⟶ X)) = finrank ℤ (End X) := by
  let e : Additive (X ⟶ X) ≃+ End X :=
    { toFun x := End.ofHom x.toMul
      invFun x := .ofMul x.toHom
      left_inv x := by simp
      right_inv x := by simp
      map_add' x y := End.toHom_injective (by simp) }
  rw [← finrank_hom_congr_left hfg hgf hn, e.toIntLinearEquiv.finrank_eq]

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
