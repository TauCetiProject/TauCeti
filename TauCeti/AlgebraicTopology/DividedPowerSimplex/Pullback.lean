/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DividedPowerSimplex.Forms
public import TauCeti.Algebra.Homology.DG.Algebra.Category
public import TauCeti.Data.Fin.SuccAbove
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

* `TauCeti.DividedPowerSimplex.pullback_apply`: the pullback is the map `DividedPowerForms.map`
  induced by precomposition with `φ`, so the general API of that map applies to it.
* `TauCeti.DividedPowerSimplex.pullback_coord`, `TauCeti.DividedPowerSimplex.pullback_dcoord`,
  `TauCeti.DividedPowerSimplex.pullback_dpCoord`: the values on the generators.
* `TauCeti.DividedPowerSimplex.pullback_dpCoordSum`,
  `TauCeti.DividedPowerSimplex.pullback_coordSum`: the pullback preserves `t` and its divided
  powers.
* `TauCeti.DividedPowerSimplex.pullback_dpCoord_apply_of_injective`,
  `TauCeti.DividedPowerSimplex.pullback_dcoord_of_notMem_range` and their companions: an injective
  map, such as a face map, pulls the coordinates at its image back to coordinates, and any map kills
  the coordinates and differentials of the vertices outside its image.
* `TauCeti.DividedPowerSimplex.pullback_dpCoord_of_fiber_eq_singleton`,
  `TauCeti.DividedPowerSimplex.pullback_dpCoord_of_fiber_eq_pair`: the values at a vertex whose
  fibre has one or two elements.
* `TauCeti.DividedPowerSimplex.pullback_predAbove_dpCoord_self`,
  `TauCeti.DividedPowerSimplex.pullback_predAbove_dpCoord_of_lt`,
  `TauCeti.DividedPowerSimplex.pullback_predAbove_dpCoord_of_gt` and their companions for `coord`
  and `dcoord`: the `i`-th degeneracy sends `γᵣ(xᵢ)` to `∑_{a + b = r} γₐ(xᵢ) γ_b(xᵢ₊₁)` and `dxᵢ`
  to `dxᵢ + dxᵢ₊₁`, and it sends the coordinate at any other vertex to a single coordinate.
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

/-- **The pullback of relative divided-power forms** along a map of vertex sets `φ : τ → σ`: the
morphism of differential graded algebras `φ^* : Ω(σ, R) → Ω(τ, R)` induced by precomposition with
`φ`, `R^σ → R^τ`. It sends `γᵣ(xᵢ)` to `γᵣ(∑_{φ j = i} xⱼ)` and `dxᵢ` to `∑_{φ j = i} dxⱼ`. -/
def pullback (φ : τ → σ) : DGAlgHom (isDGAlgebra R σ) (isDGAlgebra R τ) where
  toAlgHom := DividedPowerForms.map R (LinearMap.funLeft R R φ) (QuotientByConstants.funLeft R φ)
  map_mem := DividedPowerForms.map_mem_restrictScalarsIntegerGrading R _ _
  map_d' x := by
    rw [differential_eq_liftExterior, differential_eq_liftExterior]
    exact DividedPowerForms.liftExterior_derivation_map (h := QuotientByConstants.funLeft R φ) _ R
      (QuotientByConstants.funLeft_mk R φ) x

/-- The pullback is the map `DividedPowerForms.map` of divided-power forms induced by
precomposition with `φ` on `R^σ` and on its quotient by the constants. -/
theorem pullback_apply (φ : τ → σ) (x : Forms R σ) :
    pullback R φ x =
      DividedPowerForms.map R (LinearMap.funLeft R R φ) (QuotientByConstants.funLeft R φ) x :=
  (rfl)

/-- In degree zero the pullback is the map of divided power algebras induced by precomposition with
`φ`. -/
@[simp]
theorem pullback_algebraMap (φ : τ → σ) (a : DividedPowerAlgebra R (σ → R)) :
    pullback R φ (algebraMap _ (Forms R σ) a) =
      algebraMap _ (Forms R τ) (DividedPowerAlgebra.map R (LinearMap.funLeft R R φ) a) :=
  DividedPowerForms.map_algebraMap R _ _ a

/-- The pullback sends the one-form `ι (1 ⊗ₜ [v])` to `ι (1 ⊗ₜ [v ∘ φ])`. -/
@[simp]
theorem pullback_ι_one_tmul_mk (φ : τ → σ) (v : σ → R) :
    pullback R φ (ExteriorAlgebra.ι _
      (1 ⊗ₜ[R] Submodule.Quotient.mk (p := R ∙ (1 : σ → R)) v)) =
      ExteriorAlgebra.ι _ (1 ⊗ₜ[R] Submodule.Quotient.mk (p := R ∙ (1 : τ → R)) (v ∘ φ)) := by
  rw [pullback_apply, DividedPowerForms.map_ι_tmul, map_one, QuotientByConstants.funLeft_mk]

/-- The pullback commutes with the grade involution. -/
@[simp]
theorem pullback_involute (φ : τ → σ) (x : Forms R σ) :
    pullback R φ (CliffordAlgebra.involute (Q := (0 : QuadraticForm _ _)) x) =
      CliffordAlgebra.involute (Q := (0 : QuadraticForm _ _)) (pullback R φ x) :=
  DividedPowerForms.map_involute R _ _ x

/-- The pullback preserves the divided powers `γᵣ(t)` of the coordinate sum. -/
@[simp]
theorem pullback_dpCoordSum (φ : τ → σ) (r : ℕ) :
    pullback R φ (dpCoordSum R σ r) = dpCoordSum R τ r := by
  rw [dpCoordSum_def, pullback_algebraMap, map_apply_dp, LinearMap.funLeft_one, dpCoordSum_def]

/-- The pullback preserves the coordinate sum `t`. -/
@[simp]
theorem pullback_coordSum (φ : τ → σ) : pullback R φ (coordSum R σ) = coordSum R τ := by
  rw [← dpCoordSum_one, pullback_dpCoordSum, dpCoordSum_one]

/-! ### Identity and composition -/

/-- The identity of the vertex set pulls back to the identity. -/
@[simp]
theorem pullback_id : pullback R (id : σ → σ) = DGAlgHom.id (isDGAlgebra R σ) := by
  have h' : LinearMap.funLeft R R (id : σ → σ) = LinearMap.id :=
    LinearMap.ext (LinearMap.funLeft_id R R)
  ext x
  rw [DGAlgHom.id_apply, pullback_apply, QuotientByConstants.funLeft_id, h',
    DividedPowerForms.map_id, AlgHom.id_apply]

/-- **The pullback is contravariant**: `(φ ∘ ψ)^* = ψ^* ∘ φ^*`. -/
theorem pullback_comp (φ : τ → σ) (ψ : υ → τ) :
    pullback R (φ ∘ ψ) = (pullback R ψ).comp (pullback R φ) := by
  ext x
  rw [DGAlgHom.comp_apply, pullback_apply, pullback_apply, pullback_apply,
    QuotientByConstants.funLeft_comp,
    LinearMap.funLeft_comp, DividedPowerForms.map_comp, AlgHom.comp_apply]

/-! ### The pullback of the coordinates -/

variable [DecidableEq σ]

/-- **The pullback of a coordinate is the sum over its fibre**: `φ^* xᵢ = ∑_{φ j = i} xⱼ`. -/
@[simp]
theorem pullback_coord [Fintype τ] [DecidableEq τ] (φ : τ → σ) (i : σ) :
    pullback R φ (coord R σ i) = ∑ j ∈ Finset.univ.filter (fun j ↦ φ j = i), coord R τ j := by
  simp only [coord_def, pullback_algebraMap, map_embed_apply, LinearMap.funLeft_single, map_sum]

/-- **The pullback of a differential is the sum over its fibre**: `φ^* dxᵢ = ∑_{φ j = i} dxⱼ`. -/
@[simp]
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
  rw [dpCoord_def, pullback_algebraMap, map_apply_dp, LinearMap.funLeft_single]

/-- If the fibre of `i` consists of the single vertex `j`, then `φ^* γᵣ(xᵢ) = γᵣ(xⱼ)`. -/
theorem pullback_dpCoord_of_fiber_eq_singleton [DecidableEq τ] {φ : τ → σ} {i : σ} {j : τ}
    (h : ∀ l, φ l = i ↔ l = j) (r : ℕ) :
    pullback R φ (dpCoord R σ r i) = dpCoord R τ r j := by
  have hv : LinearMap.funLeft R R φ (Pi.single i 1) = Pi.single j 1 := by
    ext l
    simp [Pi.single_apply, h]
  rw [dpCoord_def, pullback_algebraMap, map_apply_dp, hv, dpCoord_def]

/-- If `φ` is injective, it pulls the divided powers of the coordinate at `φ j` back to those at
`j`: `φ^* γᵣ(x_{φ j}) = γᵣ(xⱼ)`. -/
theorem pullback_dpCoord_apply_of_injective [DecidableEq τ] {φ : τ → σ}
    (hφ : Function.Injective φ) (r : ℕ) (j : τ) :
    pullback R φ (dpCoord R σ r (φ j)) = dpCoord R τ r j :=
  pullback_dpCoord_of_fiber_eq_singleton R (fun _ ↦ hφ.eq_iff) r

/-- If `φ` is injective, it pulls the coordinate at `φ j` back to that at `j`:
`φ^* x_{φ j} = xⱼ`. -/
theorem pullback_coord_apply_of_injective [DecidableEq τ] {φ : τ → σ}
    (hφ : Function.Injective φ) (j : τ) :
    pullback R φ (coord R σ (φ j)) = coord R τ j := by
  rw [← dpCoord_one, pullback_dpCoord_apply_of_injective R hφ, dpCoord_one]

/-- If `φ` is injective, it pulls the differential of the coordinate at `φ j` back to that at `j`:
`φ^* dx_{φ j} = dxⱼ`. -/
theorem pullback_dcoord_apply_of_injective [DecidableEq τ] {φ : τ → σ}
    (hφ : Function.Injective φ) (j : τ) :
    pullback R φ (dcoord R σ (φ j)) = dcoord R τ j := by
  rw [← differential_coord, ← DGAlgHom.map_d, pullback_coord_apply_of_injective R hφ,
    differential_coord]

/-- A vertex outside the image of `φ`, as for a face map, has the positive divided powers of its
coordinate pulled back to zero. -/
theorem pullback_dpCoord_succ_of_notMem_range {φ : τ → σ} {i : σ} (hi : i ∉ Set.range φ)
    (r : ℕ) : pullback R φ (dpCoord R σ (r + 1) i) = 0 := by
  rw [dpCoord_def, pullback_algebraMap, map_apply_dp,
    LinearMap.funLeft_single_of_notMem_range R hi,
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

/-- If the fibre of `i` consists of two vertices `j` and `k`, then
`φ^* γᵣ(xᵢ) = ∑_{a + b = r} γₐ(xⱼ) γ_b(xₖ)`. -/
theorem pullback_dpCoord_of_fiber_eq_pair [DecidableEq τ] {φ : τ → σ} {i : σ} {j k : τ}
    (hjk : j ≠ k) (h : ∀ l, φ l = i ↔ l = j ∨ l = k) (r : ℕ) :
    pullback R φ (dpCoord R σ r i) =
      ∑ a ∈ Finset.antidiagonal r, dpCoord R τ a.1 j * dpCoord R τ a.2 k := by
  have hv : LinearMap.funLeft R R φ (Pi.single i 1) = Pi.single j 1 + Pi.single k 1 := by
    ext l
    rcases eq_or_ne l j with rfl | hl
    · simp [Pi.single_apply, h, hjk]
    · simp [Pi.single_apply, h, hl]
  rw [dpCoord_def, pullback_algebraMap, map_apply_dp, hv, dp_add]
  simp only [map_sum, map_mul, dpCoord_def]

/-- **Collapsing an edge** `{0, 1} → {0}` pulls `γ₂(x₀)` back to `γ₂(x₀) + x₀ x₁ + γ₂(x₁)`: the
mixed term `x₀ x₁` is retained. -/
theorem pullback_const_dpCoord_two :
    pullback R (fun _ : Fin 2 ↦ (0 : Fin 1)) (dpCoord R (Fin 1) 2 0) =
      dpCoord R (Fin 2) 2 0 + coord R (Fin 2) 0 * coord R (Fin 2) 1 + dpCoord R (Fin 2) 2 1 := by
  rw [pullback_dpCoord_of_fiber_eq_pair R Fin.zero_ne_one (by simp [Fin.forall_fin_two])]
  simp [Finset.Nat.antidiagonal_succ]
  abel

/-- **The `i`-th degeneracy**, the pullback along `Fin.predAbove i`, sends `γᵣ(xᵢ)` to
`∑_{a + b = r} γₐ(xᵢ) γ_b(xᵢ₊₁)`. -/
theorem pullback_predAbove_dpCoord_self {n : ℕ} (i : Fin (n + 1)) (r : ℕ) :
    pullback R i.predAbove (dpCoord R (Fin (n + 1)) r i) =
      ∑ a ∈ Finset.antidiagonal r,
        dpCoord R (Fin (n + 2)) a.1 i.castSucc * dpCoord R (Fin (n + 2)) a.2 i.succ := by
  refine pullback_dpCoord_of_fiber_eq_pair R Fin.castSucc_lt_succ.ne (fun l ↦ ?_) r
  -- Every vertex is `i.castSucc` or `i.castSucc.succAbove k`, which `i.predAbove` sends to `k`.
  obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i.castSucc l
  · simp
  · rw [Fin.predAbove_succAbove, ← Fin.succAbove_castSucc_self, Fin.succAbove_right_inj]
    simp [Fin.succAbove_ne]

/-- The `i`-th degeneracy sends `xᵢ` to `xᵢ + xᵢ₊₁`. -/
theorem pullback_predAbove_coord_self {n : ℕ} (i : Fin (n + 1)) :
    pullback R i.predAbove (coord R (Fin (n + 1)) i) =
      coord R (Fin (n + 2)) i.castSucc + coord R (Fin (n + 2)) i.succ := by
  rw [← dpCoord_one, pullback_predAbove_dpCoord_self]
  simp [Finset.Nat.antidiagonal_succ, add_comm]

/-- The `i`-th degeneracy sends `dxᵢ` to `dxᵢ + dxᵢ₊₁`. -/
theorem pullback_predAbove_dcoord_self {n : ℕ} (i : Fin (n + 1)) :
    pullback R i.predAbove (dcoord R (Fin (n + 1)) i) =
      dcoord R (Fin (n + 2)) i.castSucc + dcoord R (Fin (n + 2)) i.succ := by
  rw [← differential_coord, ← DGAlgHom.map_d, pullback_predAbove_coord_self, map_add,
    differential_coord, differential_coord]

/-- The `i`-th degeneracy sends `γᵣ(xⱼ)` to `γᵣ(xⱼ)` for `j < i`. -/
theorem pullback_predAbove_dpCoord_of_lt {n : ℕ} {i j : Fin (n + 1)} (h : j < i) (r : ℕ) :
    pullback R i.predAbove (dpCoord R (Fin (n + 1)) r j) =
      dpCoord R (Fin (n + 2)) r j.castSucc :=
  pullback_dpCoord_of_fiber_eq_singleton R (fun _ ↦ Fin.predAbove_eq_iff_of_lt h) r

/-- The `i`-th degeneracy sends `xⱼ` to `xⱼ` for `j < i`. -/
theorem pullback_predAbove_coord_of_lt {n : ℕ} {i j : Fin (n + 1)} (h : j < i) :
    pullback R i.predAbove (coord R (Fin (n + 1)) j) = coord R (Fin (n + 2)) j.castSucc := by
  rw [← dpCoord_one, pullback_predAbove_dpCoord_of_lt R h, dpCoord_one]

/-- The `i`-th degeneracy sends `dxⱼ` to `dxⱼ` for `j < i`. -/
theorem pullback_predAbove_dcoord_of_lt {n : ℕ} {i j : Fin (n + 1)} (h : j < i) :
    pullback R i.predAbove (dcoord R (Fin (n + 1)) j) = dcoord R (Fin (n + 2)) j.castSucc := by
  rw [← differential_coord, ← DGAlgHom.map_d, pullback_predAbove_coord_of_lt R h,
    differential_coord]

/-- The `i`-th degeneracy sends `γᵣ(xⱼ)` to `γᵣ(xⱼ₊₁)` for `i < j`. -/
theorem pullback_predAbove_dpCoord_of_gt {n : ℕ} {i j : Fin (n + 1)} (h : i < j) (r : ℕ) :
    pullback R i.predAbove (dpCoord R (Fin (n + 1)) r j) = dpCoord R (Fin (n + 2)) r j.succ :=
  pullback_dpCoord_of_fiber_eq_singleton R (fun _ ↦ Fin.predAbove_eq_iff_of_gt h) r

/-- The `i`-th degeneracy sends `xⱼ` to `xⱼ₊₁` for `i < j`. -/
theorem pullback_predAbove_coord_of_gt {n : ℕ} {i j : Fin (n + 1)} (h : i < j) :
    pullback R i.predAbove (coord R (Fin (n + 1)) j) = coord R (Fin (n + 2)) j.succ := by
  rw [← dpCoord_one, pullback_predAbove_dpCoord_of_gt R h, dpCoord_one]

/-- The `i`-th degeneracy sends `dxⱼ` to `dxⱼ₊₁` for `i < j`. -/
theorem pullback_predAbove_dcoord_of_gt {n : ℕ} {i j : Fin (n + 1)} (h : i < j) :
    pullback R i.predAbove (dcoord R (Fin (n + 1)) j) = dcoord R (Fin (n + 2)) j.succ := by
  rw [← differential_coord, ← DGAlgHom.map_d, pullback_predAbove_coord_of_gt R h,
    differential_coord]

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
