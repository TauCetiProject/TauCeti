/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Data.Finset.Sym
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Basic
public import TauCeti.AlgebraicTopology.DividedPowerSimplex.Forms

/-!
# Pullback of relative divided-power forms along vertex maps

Let `φ : τ → σ` be a map of vertex sets and `S` an algebra over the commutative ring `R`. It
induces the `R`-algebra map

`TauCeti.DividedPowerSimplex.map S φ : Ω(σ, R) → Ω(τ, S)`

of relative divided-power forms which sends the divided power `γᵣ(v)` of a function `v : σ → R` to
`γᵣ(v ∘ φ)`, with coefficients extended to `S`. If the fibre of `i` is finite, it sends the
coordinate `xᵢ` to the fibre sum `∑_{φ j = i} xⱼ`, and `dxᵢ` to `∑_{φ j = i} dxⱼ`. On the divided
powers it is given by the divided-power addition formula, so for a noninjective `φ` there are mixed
terms: if the fibre of `i` is `{j, k}`, then `γᵣ(xᵢ)` goes to `∑_{a + b = r} γₐ(xⱼ) γ_b(xₖ)`. In
general this does not follow from the formula for `xᵢ` and `xᵢ ^ r = r! γᵣ(xᵢ)`, because
multiplication by `r!` need not be injective.

These maps commute with the differentials, preserve the exterior degree and the divided powers
`γᵣ(t)` of the coordinate sum, and compose contravariantly in the vertices and covariantly in the
coefficients. For `S = R` they are the pullbacks `TauCeti.DividedPowerSimplex.pullback R φ`, which
are maps of differential graded `R`-algebras; for `φ = id` they are the changes of coefficients.
No injectivity, surjectivity or finiteness is needed for their construction.

## Main definitions

* `TauCeti.DividedPowerSimplex.map S φ`: the map `Ω(σ, R) → Ω(τ, S)` of a vertex map `φ : τ → σ`
  and an `R`-algebra `S`.
* `TauCeti.DividedPowerSimplex.pullback R φ`: the DG algebra map `Ω(σ, R) → Ω(τ, R)`.

## Main results

* `TauCeti.DividedPowerSimplex.map_algebraMap_dp`,
  `TauCeti.DividedPowerSimplex.map_ι_one_tmul_mk`: the values on the generators `γᵣ(v)` and the
  one-forms of functions `v : σ → R`, for arbitrary vertex sets.
* `TauCeti.DividedPowerSimplex.map_coord_of_fiber_eq`,
  `TauCeti.DividedPowerSimplex.map_dcoord_of_fiber_eq`,
  `TauCeti.DividedPowerSimplex.map_dpCoord_of_fiber_eq`: the values on the coordinates with finite
  fibre, their differentials and their divided powers. For finite `τ` these are
  `TauCeti.DividedPowerSimplex.map_coord`, `TauCeti.DividedPowerSimplex.map_dcoord` and
  `TauCeti.DividedPowerSimplex.map_dpCoord`.
* `TauCeti.DividedPowerSimplex.map_dpCoordSum`: the divided powers of the coordinate sum are
  preserved.
* `TauCeti.DividedPowerSimplex.differential_map`: the maps commute with the differentials.
* `TauCeti.DividedPowerSimplex.map_id`, `TauCeti.DividedPowerSimplex.map_map`: the identity and
  composition laws, the latter along a tower of coefficient rings.
* `TauCeti.DividedPowerSimplex.map_id_pullback`: pullback commutes with change of coefficients.

## References

* [P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), (5.1.6.4)]
-/

public section

noncomputable section

open TensorProduct DividedPowerAlgebra

namespace TauCeti.DividedPowerSimplex

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S] {σ τ υ : Type*}

/-- The map `Ω(σ, R) → Ω(τ, S)` of relative divided-power forms induced by a vertex map
`φ : τ → σ` and an `R`-algebra `S`. It sends `γᵣ(v)`, for a function `v : σ → R`, to `γᵣ(v ∘ φ)`
with coefficients extended to `S`, so if the fibre of `i` is finite it sends `xᵢ` to
`∑_{φ j = i} xⱼ` and `dxᵢ` to `∑_{φ j = i} dxⱼ`. -/
protected def map (φ : τ → σ) : Forms R σ →ₐ[R] Forms S τ :=
  DividedPowerForms.map S (LinearMap.funLeftAlgebraMap S φ) (QuotientByConstants.map S φ)

variable (φ : τ → σ)

/-- The value of `DividedPowerSimplex.map S φ` on the divided power of a function `v : σ → R`: it is
the divided power of `v ∘ φ`, with coefficients extended to `S`. -/
@[simp]
theorem map_algebraMap_dp (r : ℕ) (v : σ → R) :
    DividedPowerSimplex.map S φ (algebraMap _ (Forms R σ) (dp R r v)) =
      algebraMap _ (Forms S τ) (dp S r (LinearMap.funLeftAlgebraMap S φ v)) := by
  rw [DividedPowerSimplex.map, DividedPowerForms.map_algebraMap, map_apply_dp]

/-- The value of `DividedPowerSimplex.map S φ` on the one-form of a function `v : σ → R`: it is the
one-form of `v ∘ φ`, with coefficients extended to `S`. -/
@[simp]
theorem map_ι_one_tmul_mk (v : σ → R) :
    DividedPowerSimplex.map S φ (ExteriorAlgebra.ι _
        (1 ⊗ₜ[R] Submodule.Quotient.mk (p := R ∙ (1 : σ → R)) v)) =
      ExteriorAlgebra.ι _ (1 ⊗ₜ[S] Submodule.Quotient.mk (p := S ∙ (1 : τ → S))
        (LinearMap.funLeftAlgebraMap S φ v)) := by
  rw [DividedPowerSimplex.map, DividedPowerForms.map_ι_tmul, map_one, QuotientByConstants.map_mk]

/-- The maps of relative divided-power forms preserve the exterior degree. -/
theorem map_mem_restrictScalarsIntegerGrading {p : ℤ} {x : Forms R σ}
    (hx : x ∈ ExteriorAlgebra.restrictScalarsIntegerGrading R (DividedPowerAlgebra R (σ → R))
      (DividedPowerAlgebra R (σ → R) ⊗[R] QuotientByConstants R σ) p) :
    DividedPowerSimplex.map S φ x ∈
      ExteriorAlgebra.restrictScalarsIntegerGrading S (DividedPowerAlgebra S (τ → S))
        (DividedPowerAlgebra S (τ → S) ⊗[S] QuotientByConstants S τ) p :=
  DividedPowerForms.map_mem_restrictScalarsIntegerGrading S _ _ hx

/-- **The maps of relative divided-power forms commute with the differentials.** -/
@[simp]
theorem differential_map (x : Forms R σ) :
    differential S τ (DividedPowerSimplex.map S φ x) =
      DividedPowerSimplex.map S φ (differential R σ x) := by
  rw [differential_eq_liftExterior, differential_eq_liftExterior]
  exact DividedPowerForms.liftExterior_derivation_map S _ _
    (fun v ↦ (QuotientByConstants.map_mk S φ v).symm) x

/-- The divided powers `γᵣ(t)` of the coordinate sum are preserved. -/
@[simp]
theorem map_dpCoordSum (r : ℕ) :
    DividedPowerSimplex.map S φ (dpCoordSum R σ r) = dpCoordSum S τ r := by
  rw [dpCoordSum_def, dpCoordSum_def, map_algebraMap_dp, LinearMap.funLeftAlgebraMap_one]

/-- The coordinate sum `t` is preserved. -/
@[simp]
theorem map_coordSum : DividedPowerSimplex.map S φ (coordSum R σ) = coordSum S τ := by
  rw [← dpCoordSum_one, map_dpCoordSum, dpCoordSum_one]

/-- The identity vertex map and the identity of the coefficients induce the identity. -/
@[simp]
theorem map_id : DividedPowerSimplex.map R (id : σ → σ) = AlgHom.id R (Forms R σ) := by
  rw [DividedPowerSimplex.map, LinearMap.funLeftAlgebraMap_id, QuotientByConstants.map_id,
    DividedPowerForms.map_id]

/-- The maps of relative divided-power forms compose, contravariantly in the vertices and
covariantly along a tower `R → S → T` of coefficient rings. -/
@[simp]
theorem map_map (T : Type*) [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (ψ : υ → τ) (x : Forms R σ) :
    DividedPowerSimplex.map T ψ (DividedPowerSimplex.map S φ x) =
      DividedPowerSimplex.map T (φ ∘ ψ) x := by
  rw [DividedPowerSimplex.map, DividedPowerSimplex.map, DividedPowerForms.map_map,
    LinearMap.funLeftAlgebraMap_comp, QuotientByConstants.map_comp, DividedPowerSimplex.map]

/-! ### Values on the coordinates -/

section Coordinates

variable [DecidableEq σ] [DecidableEq τ]

/-- If the fibre of `i` is the finite set `s`, then `dxᵢ` goes to `∑_{j ∈ s} dxⱼ`. -/
theorem map_dcoord_of_fiber_eq {i : σ} {s : Finset τ} (hs : ∀ j, j ∈ s ↔ φ j = i) :
    DividedPowerSimplex.map S φ (dcoord R σ i) = ∑ j ∈ s, dcoord S τ j := by
  rw [dcoord_def, map_ι_one_tmul_mk, LinearMap.funLeftAlgebraMap_single S hs, map_one]
  simp only [dcoord_def, ← Submodule.mkQ_apply, map_sum, tmul_sum]

/-- If the fibre of `i` is the finite set `s`, then `xᵢ` goes to `∑_{j ∈ s} xⱼ`. -/
theorem map_coord_of_fiber_eq {i : σ} {s : Finset τ} (hs : ∀ j, j ∈ s ↔ φ j = i) :
    DividedPowerSimplex.map S φ (coord R σ i) = ∑ j ∈ s, coord S τ j := by
  rw [← dpCoord_one, dpCoord_def, map_algebraMap_dp, LinearMap.funLeftAlgebraMap_single S hs,
    map_one, ← embed_def]
  simp only [coord_def, map_sum]

/-- **The divided powers of the coordinates pull back by the divided-power addition formula**: if
the fibre of `i` is the finite set `s`, then `γᵣ(xᵢ)` goes to the sum, over the multisets `k` of
size `r` in `s`, of the products `∏_{j ∈ s} γ_{k(j)}(xⱼ)`, where `k(j)` is the multiplicity of
`j`. -/
theorem map_dpCoord_of_fiber_eq {i : σ} {s : Finset τ} (hs : ∀ j, j ∈ s ↔ φ j = i) (r : ℕ) :
    DividedPowerSimplex.map S φ (dpCoord R σ r i) =
      ∑ k ∈ s.sym r, s.noncommProd (fun j ↦ dpCoord S τ (Multiset.count j k) j)
        fun _ _ _ _ _ ↦ dpCoord_commute S τ _ _ _ := by
  rw [dpCoord_def, map_algebraMap_dp, LinearMap.funLeftAlgebraMap_single S hs, map_one, dp_sum,
    map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.noncommProd_eq_prod]
  exact (Finset.map_noncommProd _ _ (fun _ _ _ _ _ ↦ Commute.all _ _) _).trans
    (Finset.noncommProd_congr rfl (fun j _ ↦ (dpCoord_def S τ _ j).symm) _)

/-- For finite `τ`, `dxᵢ` goes to the sum of the `dxⱼ` over the fibre of `i`. -/
@[simp]
theorem map_dcoord [Fintype τ] (i : σ) :
    DividedPowerSimplex.map S φ (dcoord R σ i) = ∑ j with φ j = i, dcoord S τ j :=
  map_dcoord_of_fiber_eq S φ (by simp)

/-- For finite `τ`, `xᵢ` goes to the sum of the `xⱼ` over the fibre of `i`. -/
@[simp]
theorem map_coord [Fintype τ] (i : σ) :
    DividedPowerSimplex.map S φ (coord R σ i) = ∑ j with φ j = i, coord S τ j :=
  map_coord_of_fiber_eq S φ (by simp)

/-- For finite `τ`, `γᵣ(xᵢ)` goes to the sum, over the multisets `k` of size `r` in the fibre of
`i`, of the products `∏ⱼ γ_{k(j)}(xⱼ)`, where `k(j)` is the multiplicity of `j`. -/
theorem map_dpCoord [Fintype τ] (r : ℕ) (i : σ) :
    DividedPowerSimplex.map S φ (dpCoord R σ r i) =
      ∑ k ∈ Finset.sym {j | φ j = i} r,
        Finset.noncommProd {j | φ j = i} (fun j ↦ dpCoord S τ (Multiset.count j k) j)
          fun _ _ _ _ _ ↦ dpCoord_commute S τ _ _ _ :=
  map_dpCoord_of_fiber_eq S φ (by simp) r

/-- If the fibre of `i` is `{j, k}`, then `γᵣ(xᵢ)` goes to `∑_{a + b = r} γₐ(xⱼ) γ_b(xₖ)`. In
particular `γ₂(xᵢ)` goes to `γ₂(xⱼ) + xⱼ xₖ + γ₂(xₖ)`, with a mixed term. -/
theorem map_dpCoord_of_fiber_eq_pair {i : σ} {j k : τ} (hjk : j ≠ k)
    (h : ∀ l, φ l = i ↔ l = j ∨ l = k) (r : ℕ) :
    DividedPowerSimplex.map S φ (dpCoord R σ r i) =
      ∑ a ∈ Finset.antidiagonal r, dpCoord S τ a.1 j * dpCoord S τ a.2 k := by
  rw [dpCoord_def, map_algebraMap_dp,
    LinearMap.funLeftAlgebraMap_single S (s := {j, k}) (by simp [h]), Finset.sum_pair hjk, dp_add]
  simp only [map_one, map_sum, map_mul, dpCoord_def]

/-- If the fibre of `i` is the single vertex `j`, then `γᵣ(xᵢ)` goes to `γᵣ(xⱼ)`. -/
theorem map_dpCoord_of_fiber_eq_singleton {i : σ} {j : τ} (h : ∀ l, φ l = i ↔ l = j) (r : ℕ) :
    DividedPowerSimplex.map S φ (dpCoord R σ r i) = dpCoord S τ r j := by
  rw [dpCoord_def, map_algebraMap_dp,
    LinearMap.funLeftAlgebraMap_single S (s := {j}) (by simp [h]), Finset.sum_singleton, map_one,
    dpCoord_def]

/-- If the fibre of `i` is the single vertex `j`, then `dxᵢ` goes to `dxⱼ`. -/
theorem map_dcoord_of_fiber_eq_singleton {i : σ} {j : τ} (h : ∀ l, φ l = i ↔ l = j) :
    DividedPowerSimplex.map S φ (dcoord R σ i) = dcoord S τ j := by
  rw [map_dcoord_of_fiber_eq S φ (s := {j}) (by simp [h]), Finset.sum_singleton]

omit [DecidableEq τ] in
/-- The positive divided powers of a coordinate outside the range of the vertex map go to zero. -/
theorem map_dpCoord_succ_of_notMem_range {i : σ} (hi : i ∉ Set.range φ) (r : ℕ) :
    DividedPowerSimplex.map S φ (dpCoord R σ (r + 1) i) = 0 := by
  classical
  rw [dpCoord_def, map_algebraMap_dp,
    LinearMap.funLeftAlgebraMap_single S (s := ∅) fun j ↦ by simpa using fun h ↦ hi ⟨j, h⟩,
    Finset.sum_empty, dp_null_of_ne_zero r.succ_ne_zero, map_zero]

omit [DecidableEq τ] in
/-- The differential of a coordinate outside the range of the vertex map goes to zero. -/
theorem map_dcoord_of_notMem_range {i : σ} (hi : i ∉ Set.range φ) :
    DividedPowerSimplex.map S φ (dcoord R σ i) = 0 := by
  rw [← differential_coord, ← dpCoord_one, ← differential_map,
    map_dpCoord_succ_of_notMem_range S φ hi 0, map_zero]

end Coordinates

/-! ### Pullback as a map of differential graded algebras -/

section Pullback

variable (R)

/-- **Pullback of relative divided-power forms** along a vertex map `φ : τ → σ`, as a map
`Ω(σ, R) → Ω(τ, R)` of differential graded `R`-algebras. Its values are those of
`TauCeti.DividedPowerSimplex.map R φ`. -/
def pullback (φ : τ → σ) : DGAlgHom (isDGAlgebra R σ) (isDGAlgebra R τ) where
  toAlgHom := DividedPowerSimplex.map R φ
  map_mem := map_mem_restrictScalarsIntegerGrading R φ
  map_d' := differential_map R φ

@[simp]
theorem pullback_apply (φ : τ → σ) (x : Forms R σ) :
    pullback R φ x = DividedPowerSimplex.map R φ x :=
  (rfl)

@[simp]
theorem pullback_id : pullback R (id : σ → σ) = DGAlgHom.id (isDGAlgebra R σ) := by
  ext x
  simp

/-- Pullback is contravariant in the vertex map. -/
@[simp]
theorem pullback_comp_pullback (φ : τ → σ) (ψ : υ → τ) :
    (pullback R ψ).comp (pullback R φ) = pullback R (φ ∘ ψ) := by
  ext x
  simp

variable {R}

/-- **Pullback commutes with change of coefficients**, the map
`TauCeti.DividedPowerSimplex.map S id`. -/
theorem map_id_pullback (φ : τ → σ) (x : Forms R σ) :
    DividedPowerSimplex.map S id (pullback R φ x) =
      pullback S φ (DividedPowerSimplex.map S id x) := by
  simp

end Pullback

end TauCeti.DividedPowerSimplex
