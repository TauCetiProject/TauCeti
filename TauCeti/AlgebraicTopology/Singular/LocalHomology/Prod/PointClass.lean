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
local cross product of the point classes of `x` along `S` and of `y` along `T`, with coefficients
`a` and `b`, is the point class of `(x, y)` along `S × T` with coefficient `a b`
(`TauCeti.localHomologyCross_localHomologyPointClass_tmul`). This is the local form of the absolute
statement `(a [x]) × (b [y]) = (a b) [(x, y)]`
(`TopCat.singularHomologyCrossBilinear_singularHomology₀Section`).

So the product of the zero-dimensional orientations given by signs `s₁` and `s₂`, such as the
orientations of spaces of rigid Morse trajectories by the signs of the trajectories, has local
orientation `s₁ s₂` times the class of the pair, also after an open embedding of the product
(`TauCeti.localHomologyIsoOfIsOpenEmbedding_hom_localHomologyCross_eq_smul`).

## Main results

* `TauCeti.localHomologyCross_localHomologyPointClass_tmul`: the local cross product of two point
  classes is the point class of the pair, with the product of the coefficients.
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
`S ⊆ M` and `T ⊆ N`, the local cross product of `a` times the class of `x` in `H₀(M, M ∖ S; ℤ)` and
of `b` times the class of `y` in `H₀(N, N ∖ T; ℤ)` is `a b` times the class of `(x, y)` in
`H₀(M × N, M × N ∖ S × T; ℤ)`. -/
@[simp]
theorem localHomologyCross_localHomologyPointClass_tmul (S : Set M) (T : Set N) (x : M) (y : N)
    (a b : ULift.{0} ℤ) :
    localHomologyCross S T 0 0
        (localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) S x a ⊗ₜ
          localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) T y b) =
      localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) (S ×ˢ T) (x, y) (a * b) := by
  have e : (uliftIntHomologyIso (TopCat.of (M × N)) (0 + 0)).inv
      (TopCat.singularHomologyCrossBilinear ℤ (TopCat.of M) (TopCat.of N) 0 0 (0 + 0) rfl
        ((uliftIntHomologyIso (TopCat.of M) 0).hom
          (singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) (X := TopCat.of M) x a))
        ((uliftIntHomologyIso (TopCat.of N) 0).hom
          (singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) (X := TopCat.of N) y b))) =
      singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) (X := TopCat.of (M × N)) (x, y)
        (a * b) := by
    rw [uliftIntHomologyIso_hom_singularHomology₀Section,
      uliftIntHomologyIso_hom_singularHomology₀Section,
      TopCat.singularHomologyCrossBilinear_singularHomology₀Section, ← ULift.mul_down,
      ← uliftIntHomologyIso_hom_singularHomology₀Section]
    exact Iso.hom_inv_id_apply (uliftIntHomologyIso (TopCat.of (M × N)) 0) _
  -- The point classes are the images of the point sections in local homology.
  simp only [localHomologyPointClass_def]
  refine (localHomologyCross_singularHomologyπ_tmul S T 0 0
    (singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) (X := TopCat.of M) x a)
    (singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) (X := TopCat.of N) y b)).trans ?_
  rw [e]
  -- Both sides are the image of the class of `(x, y)` under the quotient map, on the left in
  -- degree `0 + 0` and applied to the class, on the right in degree `0` and as the composite
  -- `localHomologyPointClass_def` evaluated at `a * b`. These agree by definition.
  rfl

/-- **A face of zero-dimensional factors.** Let `φ : N₁ × N₂ → Y` be an open embedding and let
`r ∈ N₁ × N₂`. The local cross product of `s₁` times the class of `r.1` and `s₂` times the class
of `r.2`, carried along `φ`, is `s₁ s₂` times the class of `φ r`. -/
theorem localHomologyIsoOfIsOpenEmbedding_hom_localHomologyCross_eq_smul
    {N₁ N₂ Y : Type} [TopologicalSpace N₁] [TopologicalSpace N₂] [TopologicalSpace Y] [T1Space Y]
    {φ : N₁ × N₂ → Y} (hφ : IsOpenEmbedding φ) (r : N₁ × N₂) (s₁ s₂ : ℤ) :
    (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{0} ℤ)) hφ r (0 + 0)).hom
        (localHomologyRestriction (ModuleCat.of ℤ (ULift.{0} ℤ)) singleton_prod_singleton.ge
          (0 + 0) (localHomologyCross {r.1} {r.2} 0 0
            ((s₁ • localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {r.1} r.1 1) ⊗ₜ
              (s₂ • localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {r.2} r.2 1)))) =
      (s₁ * s₂) • localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {φ r} (φ r) 1 := by
  -- Move the signs into the coefficients of the point classes, where the cross product multiplies
  -- them, and back out.
  rw [← map_zsmul, ← map_zsmul, localHomologyCross_localHomologyPointClass_tmul,
    smul_mul_smul_comm, mul_one, map_zsmul, map_zsmul, localHomologyPointClass_restriction_apply,
    map_zsmul, localHomologyIsoOfIsOpenEmbedding_hom, localHomologyPointClass_map_apply,
    ContinuousMap.coe_mk, Prod.mk.eta]

end TauCeti
