/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Product.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# The Weyl module as a Hermitian inner product space

Let `Φ` be a finite index type (of places), `N : Φ → ℕ` and `μ : Φ → YoungDiagram`. The tensor
product over `τ : Φ` of the Weyl modules of `GL_{N τ}` of highest weight `μ τ` has the basis of
families of semistandard tableaux `∀ τ, BoundedSSYT (N τ) (μ τ)`. In the coordinates dual to the
basis of standard minor products, the contravariant (normalised Fischer) form of the Weyl lattice
has the integer Gram matrix `TauCeti.DualWeylModule.prodGramMatrix`, which is positive definite.
Its complexification makes the Weyl module a Hermitian inner product space.

## Main definitions

* `TauCeti.DualWeylModule.WeylCoord N μ`: the coordinate space
  `(∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ` with `⟪x, y⟫ = xᴴ G y`.
* `TauCeti.DualWeylModule.WeylCoord.toCoords`: the coordinates of a point of `WeylCoord N μ`, a
  linear equivalence with the function space.
* `TauCeti.DualWeylModule.WeylCoord.innerCore`: the inner product core `xᴴ G y` in coordinates.
* `TauCeti.DualWeylModule.WeylCoord.coordsDotProduct`: the linear form `v ↦ x ⬝ᵥ v.coords`.

## Main results

* `TauCeti.DualWeylModule.WeylCoord.coords_arrowCongr_toLin'`: a matrix, as a linear map between two
  coordinate spaces, multiplies the coordinates.
* `TauCeti.DualWeylModule.WeylCoord.inner_eq` and `TauCeti.DualWeylModule.WeylCoord.norm_sq_eq`:
  `⟪x, y⟫ = star x ⬝ᵥ (G *ᵥ y)` and `‖x‖ ^ 2 = re (star x ⬝ᵥ (G *ᵥ x))` in coordinates.
* `TauCeti.DualWeylModule.WeylCoord.inner_eq_map_rat`: the same with `G` the rational Gram matrix
  mapped to `ℂ`.
* `RingEquiv.norm_ofCoords_comp_le_of_forall_norm_map_dotProduct_le`: recovering
  `‖WeylCoord.ofCoords (σ ∘ ζ)‖` from pairings `σ (A ⬝ᵥ ζ)` with dual-unit covectors.

## Implementation notes

The inner product core is `xᴴ G y` for `G = prodGramMatrix ℂ N μ` on the coordinates of the
one-field structure `WeylCoord N μ` (as for `WithLp`), so that it does not clash with the sup norm
of the function space; its axioms come from the positive definiteness of `G`. A type synonym
would need `@[expose]` for the instances to unfold, and `InnerProductSpace.induced` does not unify
with an induced norm here, since the check needs definitions that are not exposed.

## Provenance

The Hermitian Gram form and its positivity follow `New.gramForm` in
`src/Lib/GLn/SchurModule/SchurOrthogonality.lean`, `New.weylGramOver_posDef` in
`src/Lib/GLn/SchurModule/WeylKernel.lean`, and `New.LevelPlaces.LevelForm.valueMetric` and
`New.LevelPlaces.LevelForm.posDef_valueMetric` in `src/Lib/Adelic/AutomorphicForms/PAdicGauge.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic,
PBC) at revision `72fead102f663d5c7a407964a13dc0cf9d977207`, here made the inner product of a
coordinate structure.
-/

public section

open Matrix
open scoped ComplexOrder InnerProductSpace

namespace TauCeti.DualWeylModule

variable {Φ : Type*} (N : Φ → ℕ) (μ : Φ → YoungDiagram)

/-- The coordinate space `(∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ` of the Weyl module in the basis
dual to the standard minor products, with the Hermitian inner product `⟪x, y⟫ = xᴴ G y` of the
Gram matrix `G = prodGramMatrix ℂ N μ` of its contravariant form. -/
@[ext]
structure WeylCoord where
  /-- The point of `WeylCoord N μ` with the given coordinates. -/
  ofCoords ::
  /-- The coordinates of a point of `WeylCoord N μ`. -/
  coords : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ

namespace WeylCoord

/-- `WeylCoord N μ` is in bijection with its coordinate vectors. -/
def equivFun : WeylCoord N μ ≃ ((∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) where
  toFun := coords
  invFun := ofCoords
  left_inv _ := rfl
  right_inv _ := rfl

/-- The coordinatewise additive group structure of `WeylCoord N μ`. -/
instance : AddCommGroup (WeylCoord N μ) := (equivFun N μ).addCommGroup

/-- The coordinatewise `ℂ`-module structure of `WeylCoord N μ`. -/
noncomputable instance : Module ℂ (WeylCoord N μ) := (equivFun N μ).addEquiv.module ℂ

/-- The coordinatewise `ℚ`-module structure of `WeylCoord N μ`. -/
noncomputable instance : Module ℚ (WeylCoord N μ) := (equivFun N μ).addEquiv.module ℚ

/-- The coordinates of a point of `WeylCoord N μ`, a linear equivalence with the function space
`(∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ`. -/
noncomputable def toCoords : WeylCoord N μ ≃ₗ[ℂ] ((∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :=
  (equivFun N μ).addEquiv.linearEquiv ℂ

variable {N μ}

/-- `toCoords` reads off the coordinates. -/
@[simp]
theorem toCoords_apply (x : WeylCoord N μ) : toCoords N μ x = x.coords :=
  (rfl)

/-- The inverse of `toCoords` is `WeylCoord.ofCoords`. -/
@[simp]
theorem toCoords_symm_apply (v : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    (toCoords N μ).symm v = ofCoords v :=
  (rfl)

/-- The coordinates of `0` are `0`. -/
@[simp]
theorem coords_zero : (0 : WeylCoord N μ).coords = 0 := by
  simpa using (toCoords N μ).map_zero

/-- Coordinates are additive. -/
@[simp]
theorem coords_add (x y : WeylCoord N μ) : (x + y).coords = x.coords + y.coords := by
  simpa using (toCoords N μ).map_add x y

/-- The coordinates of `-x` are the negated coordinates of `x`. -/
@[simp]
theorem coords_neg (x : WeylCoord N μ) : (-x).coords = -x.coords := by
  simpa using (toCoords N μ).map_neg x

/-- The coordinates of a difference are the difference of the coordinates. -/
@[simp]
theorem coords_sub (x y : WeylCoord N μ) : (x - y).coords = x.coords - y.coords := by
  simpa using (toCoords N μ).map_sub x y

/-- Coordinates are `ℂ`-linear. -/
@[simp]
theorem coords_smul (c : ℂ) (x : WeylCoord N μ) : (c • x).coords = c • x.coords := by
  exact (toCoords N μ).map_smul c x

/-- Coordinates are `ℚ`-linear. -/
@[simp]
theorem coords_rat_smul (q : ℚ) (x : WeylCoord N μ) : (q • x).coords = q • x.coords := by
  simpa using map_rat_smul (toCoords N μ) q x

/-- The coordinates of a finite sum are the sum of the coordinates. -/
@[simp]
theorem coords_sum {ι : Type*} (s : Finset ι) (f : ι → WeylCoord N μ) :
    (∑ i ∈ s, f i).coords = ∑ i ∈ s, (f i).coords := by
  simpa only [toCoords_apply] using map_sum (toCoords N μ) f s

/-- `WeylCoord N μ` is finite dimensional over `ℂ`. -/
instance [Finite Φ] : FiniteDimensional ℂ (WeylCoord N μ) :=
  (toCoords N μ).symm.finiteDimensional

variable [Fintype Φ] [DecidableEq Φ]

/-- **A matrix as a linear map between coordinate spaces.** The linear map
`WeylCoord N μ → WeylCoord N' μ'` that a matrix `M` gives through `WeylCoord.toCoords` multiplies
the coordinates by `M`. -/
theorem coords_arrowCongr_toLin' {N' : Φ → ℕ} {μ' : Φ → YoungDiagram}
    [DecidableEq (∀ τ, BoundedSSYT (N τ) (μ τ))]
    (M : Matrix (∀ τ, BoundedSSYT (N' τ) (μ' τ)) (∀ τ, BoundedSSYT (N τ) (μ τ)) ℂ)
    (x : WeylCoord N μ) :
    ((toCoords N μ).symm.arrowCongr (toCoords N' μ').symm (toLin' M) x).coords = M *ᵥ x.coords := by
  rw [LinearEquiv.arrowCongr_apply, LinearEquiv.symm_symm, toLin'_apply', mulVecLin_apply,
    toCoords_apply, toCoords_symm_apply]

/-- The linear form `v ↦ x ⬝ᵥ v.coords` on the Weyl coordinate space, for a coordinate vector
`x`. -/
noncomputable def coordsDotProduct (x : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    WeylCoord N μ →ₗ[ℂ] ℂ :=
  dotProductBilin ℂ ℂ x ∘ₗ (toCoords N μ).toLinearMap

/-- `coordsDotProduct x v = x ⬝ᵥ v.coords`. -/
@[simp]
theorem coordsDotProduct_apply (x : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) (v : WeylCoord N μ) :
    coordsDotProduct x v = x ⬝ᵥ v.coords := by
  simp [coordsDotProduct]

variable (N μ) in
/-- The inner product core `⟪x, y⟫ = star x ⬝ᵥ (G *ᵥ y)` of `WeylCoord N μ` in coordinates, for
the positive definite Gram matrix `G = prodGramMatrix ℂ N μ`. -/
@[instance_reducible]
noncomputable def innerCore : InnerProductSpace.Core ℂ (WeylCoord N μ) where
  inner x y := star (toCoords N μ x) ⬝ᵥ (prodGramMatrix ℂ N μ *ᵥ toCoords N μ y)
  conj_inner_symm x y :=
    (posDef_prodGramMatrix_complex μ).isHermitian.star_dotProduct_mulVec_comm _ _
  re_inner_nonneg x := (posDef_prodGramMatrix_complex μ).posSemidef.re_dotProduct_nonneg _
  add_left x y z := by rw [map_add, star_add, add_dotProduct]
  smul_left x y r := by rw [map_smul, star_smul, smul_dotProduct, smul_eq_mul, starRingEnd_apply]
  definite x hx := by
    by_contra h
    have := (posDef_prodGramMatrix_complex μ).re_dotProduct_pos
      ((toCoords N μ).map_ne_zero_iff.2 h)
    rw [hx, map_zero] at this
    exact lt_irrefl _ this

/-- The norm `‖x‖ = √(re (xᴴ G x))` of `WeylCoord N μ`. -/
noncomputable instance : NormedAddCommGroup (WeylCoord N μ) :=
  (innerCore N μ).toNormedAddCommGroup

/-- The inner product `⟪x, y⟫ = xᴴ G y` of `WeylCoord N μ`. -/
noncomputable instance : InnerProductSpace ℂ (WeylCoord N μ) :=
  .ofCore (innerCore N μ).toCore

/-- The inner product of `WeylCoord N μ` is the Gram pairing `star x ⬝ᵥ (G *ᵥ y)` of the
coordinates. -/
theorem inner_eq (x y : WeylCoord N μ) :
    ⟪x, y⟫_ℂ = star (toCoords N μ x) ⬝ᵥ (prodGramMatrix ℂ N μ *ᵥ toCoords N μ y) :=
  (rfl)

/-- The inner product of `WeylCoord N μ` is the pairing of the coordinates by the rational Gram
matrix mapped to `ℂ`. -/
theorem inner_eq_map_rat (x y : WeylCoord N μ) :
    ⟪x, y⟫_ℂ = star (toCoords N μ x) ⬝ᵥ
      ((prodGramMatrix ℚ N μ).map (algebraMap ℚ ℂ) *ᵥ toCoords N μ y) := by
  rw [inner_eq, prodGramMatrix_map]

/-- The squared norm of `x : WeylCoord N μ` is the real part of `xᴴ G x`. -/
theorem norm_sq_eq (x : WeylCoord N μ) :
    ‖x‖ ^ 2 = (star (toCoords N μ x) ⬝ᵥ (prodGramMatrix ℂ N μ *ᵥ toCoords N μ x)).re := by
  rw [← inner_eq, ← RCLike.re_to_complex, inner_self_eq_norm_sq]

end WeylCoord

end TauCeti.DualWeylModule

namespace RingEquiv

open TauCeti TauCeti.DualWeylModule

/-- **Dual characterization of the Weyl Gram norm on conjugates.** If every covector `A` of dual
norm at most `1` on `σ`-conjugates satisfies `‖σ (A ⬝ᵥ ζ)‖ ≤ K`, then
`‖WeylCoord.ofCoords (σ ∘ ζ)‖ ≤ K`. -/
theorem norm_ofCoords_comp_le_of_forall_norm_map_dotProduct_le
    {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ} {μ : Φ → YoungDiagram}
    (σ : ℂ ≃+* ℂ) (ζ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) {K : ℝ}
    (hζ : ∀ A : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ,
      (∀ η : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ,
        ‖σ (A ⬝ᵥ η)‖ ≤ ‖WeylCoord.ofCoords (N := N) (σ ∘ η)‖) →
      ‖σ (A ⬝ᵥ ζ)‖ ≤ K) :
    ‖WeylCoord.ofCoords (N := N) (σ ∘ ζ)‖ ≤ K := by
  classical
  obtain ⟨g, hg, hgu⟩ := exists_dual_vector'' ℂ (WeylCoord.ofCoords (N := N) (σ ∘ ζ))
  obtain ⟨v, hv⟩ := (dotProductEquiv ℂ (∀ τ, BoundedSSYT (N τ) (μ τ))).surjective
    (g.toLinearMap.comp (WeylCoord.toCoords N μ).symm.toLinearMap)
  have hmap (η : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
      σ ((σ.symm ∘ v) ⬝ᵥ η) = g (WeylCoord.ofCoords (N := N) (σ ∘ η)) := by
    have hσv : σ.toRingHom ∘ (σ.symm ∘ v) = v := by ext i; exact σ.apply_symm_apply _
    rw [← RingEquiv.coe_toRingHom, RingHom.map_dotProduct, hσv]
    simpa [dotProductEquiv] using congr_arg (fun f ↦ f (σ ∘ η)) hv
  have hK := hζ (σ.symm ∘ v) fun η ↦ by
    rw [hmap]
    simpa using g.le_of_opNorm_le hg (WeylCoord.ofCoords (N := N) (σ ∘ η))
  simpa [hmap, hgu] using hK

end RingEquiv
