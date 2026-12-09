/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Prod

/-!
# The local cross product of the classes of two points

In degree zero, the image of the class of a point `x` in the local homology `H₀(X, X ∖ S; R)` along
a set `S` is the point class `TauCeti.localHomologyPointClass`. With integral coefficients, the
local cross product of the point classes of `x` along `S` and of `y` along `T` is the point class
of `(x, y)` along `S × T` (`TauCeti.localHomologyCross_localHomologyPointClass_tmul`). This is the
local form of the absolute statement `[x] × [y] = [(x, y)]`
(`TopCat.singularHomologyCrossBilinear_singularHomology₀Section`).

So the product of the zero-dimensional orientations given by signs `s₁` and `s₂`, such as the
orientations of spaces of rigid Morse trajectories by the signs of the trajectories, has local
orientation `s₁ s₂` times the class of the pair, also after an open embedding of the product
(`TauCeti.localHomologyIsoOfIsOpenEmbedding_hom_localHomologyCross_eq_smul`).

## Main results

* `TauCeti.localHomologyCross_localHomologyPointClass_tmul`: the local cross product of two point
  classes is the point class of the pair.
* `TauCeti.localHomologyIsoOfIsOpenEmbedding_hom_localHomologyCross_eq_smul`: the local cross
  product of two signed point classes, carried along an open embedding of the product, is the
  product of the signs times the point class of the image.

## References

* A. Hatcher, *Algebraic Topology*, Section 3.B (the cross product).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Set Topology TopPair

namespace TauCeti

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]

/-- **The local cross product of two point classes is the point class of the pair.** For
`S ⊆ M` and `T ⊆ N`, the local cross product of the classes of `x` in `H₀(M, M ∖ S; ℤ)` and of `y`
in `H₀(N, N ∖ T; ℤ)` is the class of `(x, y)` in `H₀(M × N, M × N ∖ S × T; ℤ)`. -/
@[simp]
theorem localHomologyCross_localHomologyPointClass_tmul (S : Set M) (T : Set N) (x : M) (y : N) :
    localHomologyCross S T 0 0
        (localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) S x 1 ⊗ₜ
          localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) T y 1) =
      localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) (S ×ˢ T) (x, y) 1 := by
  have e : (uliftIntHomologyIso (TopCat.of (M × N)) (0 + 0)).inv
      (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of M) (TopCat.of N) 0 0 (0 + 0) rfl
        ((uliftIntHomologyIso (TopCat.of M) 0).hom
          (singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) (X := TopCat.of M) x 1))
        ((uliftIntHomologyIso (TopCat.of N) 0).hom
          (singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) (X := TopCat.of N) y 1))) =
      singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) (X := TopCat.of (M × N)) (x, y)
        1 := by
    rw [uliftIntHomologyIso_hom_singularHomology₀Section,
      uliftIntHomologyIso_hom_singularHomology₀Section,
      TopCat.singularHomologyCrossBilinear_singularHomology₀Section, mul_one,
      ← uliftIntHomologyIso_hom_singularHomology₀Section]
    exact Iso.hom_inv_id_apply (uliftIntHomologyIso (TopCat.of (M × N)) 0) _
  -- The point classes are the images of the point sections in local homology.
  simp only [localHomologyPointClass_def]
  refine (localHomologyCross_singularHomologyπ_tmul S T 0 0
    (singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) (X := TopCat.of M) x 1)
    (singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) (X := TopCat.of N) y 1)).trans ?_
  rw [e]
  -- Both sides are the image of the class of `(x, y)` under the quotient map, on the left in
  -- degree `0 + 0` and applied to the class, on the right in degree `0` and as the composite
  -- `localHomologyPointClass_def` evaluated at `1`. These agree by definition.
  rfl

/-- **A face of zero-dimensional factors.** Let `φ : N₁ × N₂ → Y` be an open embedding and let
`a₁`, `a₂` and `w` be `s₁`, `s₂` and `s` times the classes of the points `r.1`, `r.2` and `φ r` in
local homology, in degrees `p = 0` and `q = 0`. Then the local cross product of `a₁` and `a₂`,
carried along `φ`, is `k • w` as soon as `s₁ s₂ = k s`. The degrees are general and the classes
are compared by `HEq`, so that the statement applies to degrees that are only propositionally
zero. -/
theorem localHomologyIsoOfIsOpenEmbedding_hom_localHomologyCross_eq_smul
    {N₁ N₂ Y : Type} [TopologicalSpace N₁] [TopologicalSpace N₂] [TopologicalSpace Y] [T1Space Y]
    {p q : ℕ} (hp : p = 0) (hq : q = 0) {φ : N₁ × N₂ → Y} (hφ : IsOpenEmbedding φ)
    (r : N₁ × N₂)
    {a₁ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) {r.1} p}
    {a₂ : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) {r.2} q}
    {w : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) {φ r} (p + q)}
    {s₁ s₂ s : ℤ} (k : ℤˣ)
    (h₁ : HEq a₁ (s₁ • localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {r.1} r.1 1))
    (h₂ : HEq a₂ (s₂ • localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {r.2} r.2 1))
    (hw : HEq w (s • localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {φ r} (φ r) 1))
    (hs : s₁ * s₂ = k * s) :
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hφ r (p + q)).hom
        (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge
          (p + q) (localHomologyCross {r.1} {r.2} p q (a₁ ⊗ₜ a₂))) = k • w := by
  subst hp hq
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq hw
  -- The tensor product of the signed classes is the signed product, by biadditivity.
  have e {P Q : ModuleCat.{0} ℤ} (a : P) (b : Q) (t₁ t₂ : ℤ) :
      (t₁ • a) ⊗ₜ[ℤ] (t₂ • b) = (t₁ * t₂) • (a ⊗ₜ[ℤ] b) := by
    rw [← TensorProduct.mk_apply, map_zsmul, TensorProduct.mk_apply,
      ← TensorProduct.comm_symm_tmul, ← TensorProduct.mk_apply, map_zsmul, map_zsmul,
      TensorProduct.mk_apply, TensorProduct.comm_symm_tmul, mul_zsmul']
  rw [e, map_zsmul,
    localHomologyCross_localHomologyPointClass_tmul, map_zsmul,
    localHomologyPointClass_restriction_apply, map_zsmul, localHomologyIsoOfIsOpenEmbedding_hom,
    localHomologyPointClass_map_apply, ContinuousMap.coe_mk, Prod.mk.eta, hs, Units.smul_def,
    smul_smul]

end TauCeti
