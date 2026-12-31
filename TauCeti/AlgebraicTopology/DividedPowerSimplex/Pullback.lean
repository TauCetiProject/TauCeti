/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DividedPowerSimplex.Forms
public import TauCeti.Algebra.Homology.DG.Algebra.Category
public import Mathlib.AlgebraicTopology.SimplexCategory.Defs

/-!
# Pullback of relative divided-power forms

A map of vertex sets `φ : τ → σ` induces the linear map `R^σ → R^τ`, `v ↦ v ∘ φ`, which sends the
`i`-th basis vector to the sum of the basis vectors in the fibre `φ⁻¹(i)` and the constant vector
`(1, …, 1)` to the constant vector. It therefore induces a map on the quotients by the constants,
and so a map of the relative divided-power forms (`TauCeti.DividedPowerSimplex.Forms`)

`φ^* : Ω(σ, R) → Ω(τ, R)`,

which is a morphism of differential graded `R`-algebras
(`TauCeti.DividedPowerSimplex.pullback`). On generators it is

`φ^* xᵢ = ∑_{φ j = i} xⱼ`,  `φ^* dxᵢ = ∑_{φ j = i} dxⱼ`,

and it preserves the coordinate sum `t` and its divided powers. No injectivity or surjectivity of
`φ` is assumed. When `φ` is not injective, the image `φ^* γᵣ(xᵢ) = γᵣ(∑_{φ j = i} xⱼ)` is computed
by the divided-power addition formula (`TauCeti.DividedPowerSimplex.pullback_dpCoord`). For
instance, collapsing an edge pulls `γ₂(x₀)` back to `γ₂(x₀) + x₀ x₁ + γ₂(x₁)`, retaining the mixed
term (`TauCeti.DividedPowerSimplex.pullback_const_dpCoord_two`). A vertex outside the image of
`φ`, as for a face map, has its coordinate and differential pulled back to zero.

The pullbacks are functorial, so restricting to the maps of the simplex category gives the
simplicial differential graded algebra `n ↦ Ω({0, …, n}, R)`
(`TauCeti.DividedPowerSimplex.simplicialDGAlgebra`), including all its degeneracies.

## Main definitions

* `TauCeti.DividedPowerSimplex.pullback R φ`: the DG algebra map `Ω(σ, R) → Ω(τ, R)` induced by
  `φ : τ → σ`.
* `TauCeti.DividedPowerSimplex.simplicialDGAlgebra R`: the simplicial DG algebra of relative
  divided-power forms on the standard simplices.

## Main results

* `TauCeti.DividedPowerSimplex.pullback_coord`, `TauCeti.DividedPowerSimplex.pullback_dcoord`,
  `TauCeti.DividedPowerSimplex.pullback_dpCoord`: the values on the generators.
* `TauCeti.DividedPowerSimplex.pullback_dpCoordSum`,
  `TauCeti.DividedPowerSimplex.pullback_coordSum`: the pullback preserves `t` and its divided
  powers.
* `TauCeti.DividedPowerSimplex.pullback_dpCoord_apply_of_injective`,
  `TauCeti.DividedPowerSimplex.pullback_dcoord_of_notMem_range` and their companions: an injective
  map, such as a face map, pulls the coordinates at its image back to coordinates, and any map kills
  the coordinates and differentials of the vertices outside its image.
* `TauCeti.DividedPowerSimplex.pullback_id`, `TauCeti.DividedPowerSimplex.pullback_comp`: identity
  and contravariant composition laws.

## References

* [P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), (5.1.6.4)]
-/

public section

noncomputable section

open CategoryTheory Opposite TensorProduct DividedPowerAlgebra

namespace TauCeti.DividedPowerSimplex

variable (R : Type*) [CommRing R] {σ τ υ : Type*}

/-- Precomposition with `φ` fixes the constant vector `(1, …, 1)`. -/
private theorem funLeft_one (φ : τ → σ) : LinearMap.funLeft R R φ (1 : σ → R) = 1 := by
  ext
  simp

/-- Precomposition with `φ` preserves the constants. -/
private theorem span_one_le_comap_funLeft (φ : τ → σ) :
    R ∙ (1 : σ → R) ≤ (R ∙ (1 : τ → R)).comap (LinearMap.funLeft R R φ) := by
  rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_comap, funLeft_one]
  exact Submodule.mem_span_singleton_self _

/-- The map `R^σ ⧸ R ∙ (1, …, 1) → R^τ ⧸ R ∙ (1, …, 1)` induced by precomposition with `φ`. -/
private def quotientMap (φ : τ → σ) : QuotientByConstants R σ →ₗ[R] QuotientByConstants R τ :=
  Submodule.mapQ _ _ (LinearMap.funLeft R R φ) (span_one_le_comap_funLeft R φ)

private theorem quotientMap_comp_mkQ (φ : τ → σ) :
    quotientMap R φ ∘ₗ (R ∙ (1 : σ → R)).mkQ =
      (R ∙ (1 : τ → R)).mkQ ∘ₗ LinearMap.funLeft R R φ :=
  Submodule.mapQ_mkQ _ _ _

/-- **The pullback of relative divided-power forms** along a map of vertex sets `φ : τ → σ`: the
morphism of differential graded algebras `φ^* : Ω(σ, R) → Ω(τ, R)` induced by precomposition with
`φ`, `R^σ → R^τ`. It sends `γᵣ(xᵢ)` to `γᵣ(∑_{φ j = i} xⱼ)` and `dxᵢ` to `∑_{φ j = i} dxⱼ`. -/
def pullback (φ : τ → σ) : DGAlgHom (isDGAlgebra R σ) (isDGAlgebra R τ) where
  toAlgHom := DividedPowerForms.map (LinearMap.funLeft R R φ) (quotientMap R φ)
  map_mem := DividedPowerForms.map_mem_restrictScalarsIntegerGrading _ _
  map_d' x := by
    rw [differential_eq_liftExterior, differential_eq_liftExterior]
    exact DividedPowerForms.liftExterior_derivation_map _ (quotientMap_comp_mkQ R φ) x

private theorem pullback_apply (φ : τ → σ) (x : Forms R σ) :
    pullback R φ x = DividedPowerForms.map (LinearMap.funLeft R R φ) (quotientMap R φ) x :=
  (rfl)

/-- In degree zero the pullback is the map of divided power algebras induced by precomposition with
`φ`. -/
theorem pullback_algebraMap (φ : τ → σ) (a : DividedPowerAlgebra R (σ → R)) :
    pullback R φ (algebraMap _ (Forms R σ) a) =
      algebraMap _ (Forms R τ) (DividedPowerAlgebra.map R (LinearMap.funLeft R R φ) a) :=
  DividedPowerForms.map_algebraMap _ _ a

/-- The pullback sends the one-form `ι (1 ⊗ₜ [v])` to `ι (1 ⊗ₜ [v ∘ φ])`. -/
theorem pullback_ι_one_tmul_mk (φ : τ → σ) (v : σ → R) :
    pullback R φ (ExteriorAlgebra.ι _
      (1 ⊗ₜ[R] Submodule.Quotient.mk (p := R ∙ (1 : σ → R)) v)) =
      ExteriorAlgebra.ι _ (1 ⊗ₜ[R] Submodule.Quotient.mk (p := R ∙ (1 : τ → R)) (v ∘ φ)) := by
  have h : LinearMap.funLeft R R φ v = v ∘ φ := funext (LinearMap.funLeft_apply R R φ v)
  rw [← h]
  exact (DividedPowerForms.map_ι_tmul _ _ _ _).trans (by rw [map_one, quotientMap,
    Submodule.mapQ_apply])

/-- The pullback preserves the divided powers `γᵣ(t)` of the coordinate sum. -/
@[simp]
theorem pullback_dpCoordSum (φ : τ → σ) (r : ℕ) :
    pullback R φ (dpCoordSum R σ r) = dpCoordSum R τ r := by
  rw [dpCoordSum_def, pullback_algebraMap, map_apply_dp, funLeft_one, dpCoordSum_def]

/-- The pullback preserves the coordinate sum `t`. -/
@[simp]
theorem pullback_coordSum (φ : τ → σ) : pullback R φ (coordSum R σ) = coordSum R τ := by
  rw [← dpCoordSum_one, pullback_dpCoordSum, dpCoordSum_one]

/-! ### Identity and composition -/

/-- The identity of the vertex set pulls back to the identity. -/
@[simp]
theorem pullback_id : pullback R (id : σ → σ) = DGAlgHom.id (isDGAlgebra R σ) := by
  have h : quotientMap R (id : σ → σ) = LinearMap.id := Submodule.mapQ_id _ _
  have h' : LinearMap.funLeft R R (id : σ → σ) = LinearMap.id :=
    LinearMap.ext (LinearMap.funLeft_id R R)
  ext x
  rw [DGAlgHom.id_apply, pullback_apply, h, h', DividedPowerForms.map_id, AlgHom.id_apply]

/-- **The pullback is contravariant**: `(φ ∘ ψ)^* = ψ^* ∘ φ^*`. -/
theorem pullback_comp (φ : τ → σ) (ψ : υ → τ) :
    pullback R (φ ∘ ψ) = (pullback R ψ).comp (pullback R φ) := by
  have h : quotientMap R (φ ∘ ψ) = quotientMap R ψ ∘ₗ quotientMap R φ :=
    Submodule.linearMap_qext _ (LinearMap.ext fun v ↦ by simp [quotientMap, LinearMap.funLeft_comp])
  ext x
  rw [DGAlgHom.comp_apply, pullback_apply, pullback_apply, pullback_apply, h,
    LinearMap.funLeft_comp, DividedPowerForms.map_comp, AlgHom.comp_apply]

/-! ### The pullback of the coordinates -/

variable [DecidableEq σ]

/-- Precomposition with `φ` sends the vertex `i` to the sum over its fibre. -/
private theorem funLeft_single [Fintype τ] [DecidableEq τ] (φ : τ → σ) (i : σ) :
    LinearMap.funLeft R R φ (Pi.single i 1) =
      ∑ j ∈ Finset.univ.filter (fun j ↦ φ j = i), (Pi.single j 1 : τ → R) := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply, eq_comm]

/-- **The pullback of a coordinate is the sum over its fibre**: `φ^* xᵢ = ∑_{φ j = i} xⱼ`. -/
theorem pullback_coord [Fintype τ] [DecidableEq τ] (φ : τ → σ) (i : σ) :
    pullback R φ (coord R σ i) = ∑ j ∈ Finset.univ.filter (fun j ↦ φ j = i), coord R τ j := by
  simp only [coord_def, pullback_algebraMap, map_embed_apply, funLeft_single, map_sum]

/-- **The pullback of a differential is the sum over its fibre**: `φ^* dxᵢ = ∑_{φ j = i} dxⱼ`. -/
theorem pullback_dcoord [Fintype τ] [DecidableEq τ] (φ : τ → σ) (i : σ) :
    pullback R φ (dcoord R σ i) = ∑ j ∈ Finset.univ.filter (fun j ↦ φ j = i), dcoord R τ j := by
  rw [← differential_coord, ← DGAlgHom.map_d, pullback_coord, map_sum]
  simp only [differential_coord]

/-- **The pullback of a divided power of a coordinate** is the divided power of the fibre sum:
`φ^* γᵣ(xᵢ) = γᵣ(∑_{φ j = i} xⱼ)`. The divided-power addition formula
`DividedPowerAlgebra.dp_sum` expands it as `∑_k ∏_{φ j = i} γ_{k(j)}(xⱼ)`, summed over the multisets
`k` of size `r` on the fibre. -/
theorem pullback_dpCoord [Fintype τ] [DecidableEq τ] (φ : τ → σ) (r : ℕ) (i : σ) :
    pullback R φ (dpCoord R σ r i) =
      algebraMap _ (Forms R τ)
        (dp R r (∑ j ∈ Finset.univ.filter (fun j ↦ φ j = i), (Pi.single j 1 : τ → R))) := by
  rw [dpCoord_def, pullback_algebraMap, map_apply_dp, funLeft_single]

/-- Precomposition with an injective `φ` sends the vertex `φ j` to the vertex `j`. -/
private theorem funLeft_single_apply_of_injective [DecidableEq τ] {φ : τ → σ}
    (hφ : Function.Injective φ) (j : τ) :
    LinearMap.funLeft R R φ (Pi.single (φ j) 1) = (Pi.single j 1 : τ → R) := by
  ext k
  simp [Pi.single_apply, hφ.eq_iff]

/-- Precomposition with `φ` kills the vertices outside the image of `φ`. -/
private theorem funLeft_single_of_notMem_range {φ : τ → σ} {i : σ} (hi : i ∉ Set.range φ) :
    LinearMap.funLeft R R φ (Pi.single i 1) = 0 := by
  ext k
  rw [LinearMap.funLeft_apply, Pi.single_apply, Pi.zero_apply]
  exact ite_eq_right_iff.mpr fun h ↦ (hi ⟨k, h⟩).elim

/-- If `φ` is injective, it pulls the divided powers of the coordinate at `φ j` back to those at
`j`: `φ^* γᵣ(x_{φ j}) = γᵣ(xⱼ)`. -/
theorem pullback_dpCoord_apply_of_injective [DecidableEq τ] {φ : τ → σ}
    (hφ : Function.Injective φ) (r : ℕ) (j : τ) :
    pullback R φ (dpCoord R σ r (φ j)) = dpCoord R τ r j := by
  rw [dpCoord_def, pullback_algebraMap, map_apply_dp, funLeft_single_apply_of_injective R hφ,
    dpCoord_def]

/-- If `φ` is injective, it pulls the differential of the coordinate at `φ j` back to that at `j`:
`φ^* dx_{φ j} = dxⱼ`. -/
theorem pullback_dcoord_apply_of_injective [DecidableEq τ] {φ : τ → σ}
    (hφ : Function.Injective φ) (j : τ) :
    pullback R φ (dcoord R σ (φ j)) = dcoord R τ j := by
  rw [← differential_coord, ← dpCoord_one, ← DGAlgHom.map_d,
    pullback_dpCoord_apply_of_injective R hφ, dpCoord_one, differential_coord]

/-- A vertex outside the image of `φ`, as for a face map, has the positive divided powers of its
coordinate pulled back to zero. -/
theorem pullback_dpCoord_succ_of_notMem_range {φ : τ → σ} {i : σ} (hi : i ∉ Set.range φ)
    (r : ℕ) : pullback R φ (dpCoord R σ (r + 1) i) = 0 := by
  rw [dpCoord_def, pullback_algebraMap, map_apply_dp, funLeft_single_of_notMem_range R hi,
    dp_null_of_ne_zero r.succ_ne_zero, map_zero]

/-- A vertex outside the image of `φ`, as for a face map, has its coordinate pulled back to zero. -/
theorem pullback_coord_of_notMem_range {φ : τ → σ} {i : σ} (hi : i ∉ Set.range φ) :
    pullback R φ (coord R σ i) = 0 := by
  rw [← dpCoord_one, pullback_dpCoord_succ_of_notMem_range R hi]

/-- A vertex outside the image of `φ`, as for a face map, has its differential pulled back to
zero. -/
theorem pullback_dcoord_of_notMem_range {φ : τ → σ} {i : σ} (hi : i ∉ Set.range φ) :
    pullback R φ (dcoord R σ i) = 0 := by
  rw [← differential_coord, ← DGAlgHom.map_d, pullback_coord_of_notMem_range R hi, map_zero]

/-- **Collapsing an edge** `{0, 1} → {0}` pulls `γ₂(x₀)` back to `γ₂(x₀) + x₀ x₁ + γ₂(x₁)`: the
mixed term `x₀ x₁` is retained. -/
theorem pullback_const_dpCoord_two :
    pullback R (fun _ : Fin 2 ↦ (0 : Fin 1)) (dpCoord R (Fin 1) 2 0) =
      dpCoord R (Fin 2) 2 0 + coord R (Fin 2) 0 * coord R (Fin 2) 1 + dpCoord R (Fin 2) 2 1 := by
  -- `γ₂(x₀ + x₁) = γ₀(x₀) γ₂(x₁) + γ₁(x₀) γ₁(x₁) + γ₂(x₀) γ₀(x₁)`.
  rw [pullback_dpCoord, Finset.filter_true_of_mem fun _ _ ↦ rfl, Fin.sum_univ_two, dp_add,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, dp_zero, dpCoord_def, coord_def, embed_def]
  abel

/-! ### The simplicial DG algebra -/

/-- **The simplicial DG algebra of relative divided-power forms** on the standard simplices: in
simplicial degree `n` it is `Ω({0, …, n}, R)`, and a map `θ : [m] → [n]` of the simplex category
acts by the pullback along `θ`. -/
@[expose]
def simplicialDGAlgebra : SimplexCategoryᵒᵖ ⥤ DGAlgCat R where
  obj n := DGAlgCat.of R (isDGAlgebra R (Fin (n.unop.len + 1)))
  map f := DGAlgCat.ofHom (pullback R f.unop.toOrderHom)
  map_id n := by
    apply DGAlgCat.hom_ext
    simp only [unop_id, SimplexCategory.id_toOrderHom, DGAlgCat.hom_ofHom, DGAlgCat.hom_id]
    exact pullback_id R
  map_comp f g := by
    apply DGAlgCat.hom_ext
    simp only [unop_comp, SimplexCategory.comp_toOrderHom, DGAlgCat.hom_comp, DGAlgCat.hom_ofHom]
    exact pullback_comp R f.unop.toOrderHom g.unop.toOrderHom

/-- In simplicial degree `n`, the simplicial DG algebra is `Ω({0, …, n}, R)`. -/
theorem simplicialDGAlgebra_obj (n : SimplexCategoryᵒᵖ) :
    (simplicialDGAlgebra R).obj n = DGAlgCat.of R (isDGAlgebra R (Fin (n.unop.len + 1))) :=
  (rfl)

/-- The simplicial operator of a map `θ` of the simplex category is the pullback along `θ`. -/
@[simp]
theorem simplicialDGAlgebra_map_hom {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    ((simplicialDGAlgebra R).map f).hom = pullback R f.unop.toOrderHom :=
  (rfl)

end TauCeti.DividedPowerSimplex
