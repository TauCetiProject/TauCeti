/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.DifferenceEquation.BirkhoffGuenther
public import TauCeti.RingTheory.LaurentSeries.DifferenceEquation.BlockGauge

/-!
# Formal trivialization of integral-slope meromorphic q-difference systems

Let `𝕜` be a nontrivially normed field, `q : 𝕜ˣ`, and `μ : ι → ℤ` an integral slope labelling
on a finite index type `ι`. Laurent expansion at zero (`laurentSeries 0`) transports the
meromorphic row-scaled graded model `scaleRowsBySlope μ C` to `LaurentSeries.scaleRowsBySlope μ C`,
intertwines analytic and formal rescaling, and reflects block upper unitriangularity.

Consequently, every block upper triangular meromorphic system `A` with diagonal blocks
`scaleRowsBySlope μ C.val` (in particular every Birkhoff–Guenther normal form) admits a unique
upper block unipotent formal gauge `F̂` over `𝕜⸨X⸩` from the graded model to `A`
(`existsUnique_formalGauge_of_isBirkhoffGuenther`). Any meromorphic block upper unitriangular
gauge between two such systems expands to the ratio `F̂₂ * F̂₁⁻¹`
(`map_laurentSeries_eq_formalGauge_mul_inv`), and passing to the Birkhoff–Guenther normal form
multiplies `F̂` on the left by the expansion of `birkhoffGuentherGauge`
(`formalGauge_birkhoffGuentherForm`).

When `‖(q : 𝕜)‖ < 1`, the formal gauge ratio `F̂₂ * F̂₁⁻¹` between two
Birkhoff–Guenther normal forms with the same Levi graded part `C ∈ leviSubgroup μ 𝕜` is
meromorphic (lies in the image of entrywise Laurent expansion) if and only if the two normal
forms agree (`exists_map_laurentSeries_eq_formalGauge_mul_inv_iff_of_isBirkhoffGuenther`). In
particular, the formal trivialization `F̂` of `birkhoffGuentherMatrix μ C.val u` converges
meromorphically if and only if `u = 0`
(`exists_map_laurentSeries_eq_formalGauge_birkhoffGuentherMatrix_iff`).

## References

* J. Sauloy, *q-Stokes phenomenon* (2024), §3.1.
* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), §3.1, §3.3, and Appendix A.7.
-/

public noncomputable section

open Matrix
open scoped LaurentSeries

namespace TauCeti.meromorphicGerms

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜]

local notation "K" => meromorphicGerms 𝕜 0

section Transport

/-- Entrywise Laurent expansion at zero maps the meromorphic graded model to the formal graded
model. -/
@[simp]
theorem map_laurentSeries_scaleRowsBySlope (μ : ι → ℤ) (C : Matrix ι ι 𝕜) :
    (scaleRowsBySlope μ C).map (laurentSeries 0) = LaurentSeries.scaleRowsBySlope μ C :=
  Matrix.ext fun i j ↦ by
    rw [Matrix.map_apply, laurentSeries_scaleRowsBySlope_apply,
      LaurentSeries.scaleRowsBySlope_apply]

/-- Entrywise Laurent expansion at zero intertwines analytic and formal rescaling of matrices. -/
theorem map_laurentSeries_map_rescale (q : 𝕜ˣ) (M : Matrix ι ι K) :
    (M.map (rescale q)).map (laurentSeries 0) =
      (M.map (laurentSeries 0)).map (LaurentSeries.rescale q) :=
  Matrix.ext fun i j ↦ laurentSeries_rescale q (M i j)

/-- A matrix of meromorphic germs is block upper unitriangular if and only if its entrywise
Laurent expansion at zero is. -/
@[simp]
theorem blockUnitriangular_map_laurentSeries_iff [DecidableEq ι] {μ : ι → ℤ}
    {M : Matrix ι ι K} :
    (M.map (laurentSeries 0)).BlockUnitriangular μ ↔ M.BlockUnitriangular μ := by
  have hinj : Function.Injective (laurentSeries (0 : 𝕜)) := laurentSeries_injective
  simp only [Matrix.blockUnitriangular_iff, Matrix.BlockTriangular, Matrix.map_apply,
    ← Matrix.map_one (laurentSeries (0 : 𝕜)) (map_zero _) (map_one _),
    map_eq_zero_iff (laurentSeries (0 : 𝕜)) hinj, hinj.eq_iff]

/-- A matrix whose diagonal blocks match `scaleRowsBySlope μ C` has entrywise Laurent expansion
at zero matching `LaurentSeries.scaleRowsBySlope μ C` on those blocks. -/
theorem map_laurentSeries_eq_scaleRowsBySlope_of_eq {μ : ι → ℤ} {C : Matrix ι ι 𝕜}
    {A : Matrix ι ι K} (hdiag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C i j) :
    ∀ i j, μ i = μ j → A.map (laurentSeries 0) i j = LaurentSeries.scaleRowsBySlope μ C i j :=
  fun i j h ↦ by
    rw [Matrix.map_apply, hdiag i j h, laurentSeries_scaleRowsBySlope_apply,
      LaurentSeries.scaleRowsBySlope_apply]

end Transport

section FormalTrivialization

variable [Fintype ι] [DecidableEq ι]

/-- **Formal upper block unipotent trivialization of Birkhoff–Guenther normal forms.** For any
unit dilation `q : 𝕜ˣ`, any block upper triangular invertible constant matrix `C`, and any
Birkhoff–Guenther normal form `A` with graded part `(μ, C.val)`, there is a unique block upper
unitriangular formal matrix `F` over `𝕜⸨X⸩` satisfying
`F(qX) * A₀ = A * F(X)` after entrywise Laurent expansion at zero. -/
theorem existsUnique_formalGauge_of_isBirkhoffGuenther (q : 𝕜ˣ) {μ : ι → ℤ} {C : GL ι 𝕜}
    (hC : C.val.BlockTriangular μ) {A : Matrix ι ι K} (hA : IsBirkhoffGuenther μ C.val A) :
    ∃! F : Matrix ι ι 𝕜⸨X⸩,
      F.BlockUnitriangular μ ∧
        F.map (LaurentSeries.rescale q) * (scaleRowsBySlope μ C.val).map (laurentSeries 0) =
          A.map (laurentSeries 0) * F := by
  rw [map_laurentSeries_scaleRowsBySlope]
  exact LaurentSeries.existsUnique_blockUnitriangular_map_rescale_mul_eq q hC
    (LaurentSeries.blockTriangular_scaleRowsBySlope μ hC) (fun _ _ _ ↦ rfl)
    (hA.blockTriangular.map (laurentSeries 0))
    (map_laurentSeries_eq_scaleRowsBySlope_of_eq fun _ _ h ↦ hA.apply_of_eq h)

/-- Any meromorphic block upper unitriangular gauge `G` between two systems sharing the diagonal
blocks of `scaleRowsBySlope μ C.val` has Laurent expansion `F̂₂ * F̂₁⁻¹`. -/
theorem map_laurentSeries_eq_formalGauge_mul_inv (q : 𝕜ˣ) {μ : ι → ℤ} {C : GL ι 𝕜}
    (hC : C.val.BlockTriangular μ) {A₁ A₂ G : Matrix ι ι K}
    (hA₁_tri : A₁.BlockTriangular μ)
    (hA₁_diag : ∀ i j, μ i = μ j → A₁ i j = scaleRowsBySlope μ C.val i j)
    (hA₂_tri : A₂.BlockTriangular μ)
    (hA₂_diag : ∀ i j, μ i = μ j → A₂ i j = scaleRowsBySlope μ C.val i j)
    (hG : G.BlockUnitriangular μ) (heq : G.map (rescale q) * A₁ = A₂ * G) :
    G.map (laurentSeries 0) =
      LaurentSeries.formalGauge q hC (hA₂_tri.map (laurentSeries 0))
          (map_laurentSeries_eq_scaleRowsBySlope_of_eq hA₂_diag) *
        (LaurentSeries.formalGauge q hC (hA₁_tri.map (laurentSeries 0))
          (map_laurentSeries_eq_scaleRowsBySlope_of_eq hA₁_diag))⁻¹ := by
  have hmap_eq : (G.map (laurentSeries 0)).map (LaurentSeries.rescale q) *
        A₁.map (laurentSeries 0) =
      A₂.map (laurentSeries 0) * G.map (laurentSeries 0) := by
    rw [← map_laurentSeries_map_rescale, ← Matrix.map_mul, heq, Matrix.map_mul]
  exact LaurentSeries.eq_formalGauge_mul_inv q hC
    (hA₁_tri.map (laurentSeries 0)) (map_laurentSeries_eq_scaleRowsBySlope_of_eq hA₁_diag)
    (hA₂_tri.map (laurentSeries 0)) (map_laurentSeries_eq_scaleRowsBySlope_of_eq hA₂_diag)
    (hG.map (laurentSeries 0)) hmap_eq

/-- The formal trivialization of the Birkhoff–Guenther normal form of `A` factors as the
Laurent expansion of `birkhoffGuentherGauge` times the formal trivialization of `A`. -/
theorem formalGauge_birkhoffGuentherForm [CompleteSpace 𝕜] (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C ∈ leviSubgroup μ 𝕜) {A : Matrix ι ι K}
    (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j)
    (hC_tri : C.val.BlockTriangular μ)
    (hBG : IsBirkhoffGuenther μ C.val (birkhoffGuentherForm q hq hC hA_tri hA_diag)) :
    LaurentSeries.formalGauge q hC_tri (hBG.blockTriangular.map (laurentSeries 0))
        (map_laurentSeries_eq_scaleRowsBySlope_of_eq fun _ _ h ↦ hBG.apply_of_eq h) =
      (birkhoffGuentherGauge q hq hC hA_tri hA_diag).map (laurentSeries 0) *
        LaurentSeries.formalGauge q hC_tri (hA_tri.map (laurentSeries 0))
          (map_laurentSeries_eq_scaleRowsBySlope_of_eq hA_diag) := by
  have hmap_eq :
      ((birkhoffGuentherGauge q hq hC hA_tri hA_diag).map (laurentSeries 0)).map
          (LaurentSeries.rescale q) * A.map (laurentSeries 0) =
        (birkhoffGuentherForm q hq hC hA_tri hA_diag).map (laurentSeries 0) *
          (birkhoffGuentherGauge q hq hC hA_tri hA_diag).map (laurentSeries 0) := by
    rw [← map_laurentSeries_map_rescale, ← Matrix.map_mul,
      birkhoffGuentherGauge_map_rescale_mul q hq hC hA_tri hA_diag, Matrix.map_mul]
  exact LaurentSeries.formalGauge_eq_mul_of_gauge q hC_tri
    (hA_tri.map (laurentSeries 0)) (map_laurentSeries_eq_scaleRowsBySlope_of_eq hA_diag)
    (hBG.blockTriangular.map (laurentSeries 0))
    (map_laurentSeries_eq_scaleRowsBySlope_of_eq fun _ _ h ↦ hBG.apply_of_eq h)
    ((blockUnitriangular_birkhoffGuentherGauge q hq hC hA_tri hA_diag).map (laurentSeries 0))
    hmap_eq

/-- For two Birkhoff–Guenther normal forms with the same Levi graded part `C ∈ leviSubgroup μ 𝕜`
and contracting dilation `‖(q : 𝕜)‖ < 1`, the formal gauge ratio `F̂₂ * F̂₁⁻¹` is the Laurent
expansion of a meromorphic germ matrix if and only if the two normal forms coincide. -/
theorem exists_map_laurentSeries_eq_formalGauge_mul_inv_iff_of_isBirkhoffGuenther
    (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1) {μ : ι → ℤ} {C : GL ι 𝕜}
    (hC : C ∈ leviSubgroup μ 𝕜) (hC_tri : C.val.BlockTriangular μ) {A₁ A₂ : Matrix ι ι K}
    (hA₁ : IsBirkhoffGuenther μ C.val A₁) (hA₂ : IsBirkhoffGuenther μ C.val A₂) :
    (∃ G : Matrix ι ι K,
      G.map (laurentSeries 0) =
        LaurentSeries.formalGauge q hC_tri (hA₂.blockTriangular.map (laurentSeries 0))
            (map_laurentSeries_eq_scaleRowsBySlope_of_eq fun _ _ h ↦ hA₂.apply_of_eq h) *
          (LaurentSeries.formalGauge q hC_tri (hA₁.blockTriangular.map (laurentSeries 0))
            (map_laurentSeries_eq_scaleRowsBySlope_of_eq fun _ _ h ↦ hA₁.apply_of_eq h))⁻¹) ↔
      A₁ = A₂ := by
  constructor
  · rintro ⟨G, hG⟩
    have hG_uni : G.BlockUnitriangular μ := by
      rw [← blockUnitriangular_map_laurentSeries_iff, hG]
      exact (LaurentSeries.blockUnitriangular_formalGauge q hC_tri _ _).mul
        (LaurentSeries.blockUnitriangular_formalGauge q hC_tri _ _).inv
    have hmap : (G.map (rescale q) * A₁).map (laurentSeries 0) =
        (A₂ * G).map (laurentSeries 0) := by
      rw [Matrix.map_mul, map_laurentSeries_map_rescale, Matrix.map_mul, hG]
      exact LaurentSeries.formalGauge_mul_inv_map_rescale_mul q hC_tri _ _ _ _
    have hG_eq : G.map (rescale q) * A₁ = A₂ * G :=
      Matrix.ext fun i j ↦ laurentSeries_injective (a := 0) <| by
        simpa only [Matrix.map_apply] using congrFun (congrFun hmap i) j
    exact (eq_one_and_eq_of_isBirkhoffGuenther q hq hC hA₁ hA₂ hG_uni hG_eq).2
  · rintro rfl
    refine ⟨1, ?_⟩
    have hdet : IsUnit (LaurentSeries.formalGauge q hC_tri
        (hA₁.blockTriangular.map (laurentSeries 0))
        (map_laurentSeries_eq_scaleRowsBySlope_of_eq fun _ _ h ↦ hA₁.apply_of_eq h)).det :=
      (LaurentSeries.blockUnitriangular_formalGauge q hC_tri _ _).isUnit_det
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_nonsing_inv _ hdet]

/-- The formal trivialization of a Birkhoff–Guenther normal form with Levi graded part
`C ∈ leviSubgroup μ 𝕜` and contracting dilation `‖(q : 𝕜)‖ < 1` is meromorphic if and only if
the system is already the graded model `scaleRowsBySlope μ C.val`. -/
theorem exists_map_laurentSeries_eq_formalGauge_iff_of_isBirkhoffGuenther
    (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1) {μ : ι → ℤ} {C : GL ι 𝕜}
    (hC : C ∈ leviSubgroup μ 𝕜) (hC_tri : C.val.BlockTriangular μ) {A : Matrix ι ι K}
    (hA : IsBirkhoffGuenther μ C.val A) :
    (∃ G : Matrix ι ι K,
      G.map (laurentSeries 0) =
        LaurentSeries.formalGauge q hC_tri (hA.blockTriangular.map (laurentSeries 0))
          (map_laurentSeries_eq_scaleRowsBySlope_of_eq fun _ _ h ↦ hA.apply_of_eq h)) ↔
      A = scaleRowsBySlope μ C.val := by
  have hC_upper : ∀ i j, μ i < μ j → C.val i j = 0 :=
    fun i j hij ↦ (mem_leviSubgroup μ).mp hC i j hij.ne
  have hA₀ := isBirkhoffGuenther_scaleRowsBySlope μ hC_tri hC_upper
  have hF₀ : LaurentSeries.formalGauge q hC_tri (hA₀.blockTriangular.map (laurentSeries 0))
      (map_laurentSeries_eq_scaleRowsBySlope_of_eq fun _ _ h ↦ hA₀.apply_of_eq h) = 1 := by
    refine (LaurentSeries.eq_formalGauge q hC_tri _ _ Matrix.blockUnitriangular_one ?_).symm
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.mul_one,
      map_laurentSeries_scaleRowsBySlope]
  have hiff := exists_map_laurentSeries_eq_formalGauge_mul_inv_iff_of_isBirkhoffGuenther
    q hq hC hC_tri hA₀ hA
  rwa [hF₀, inv_one, Matrix.mul_one, eq_comm (a := scaleRowsBySlope μ C.val)] at hiff

/-- For a Levi graded part `C ∈ leviSubgroup μ 𝕜` and contracting dilation `‖(q : 𝕜)‖ < 1`, the
formal trivialization of `birkhoffGuentherMatrix μ C.val u` is meromorphic if and only if
`u = 0`. -/
theorem exists_map_laurentSeries_eq_formalGauge_birkhoffGuentherMatrix_iff
    (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1) {μ : ι → ℤ} {C : GL ι 𝕜}
    (hC : C ∈ leviSubgroup μ 𝕜) (hC_tri : C.val.BlockTriangular μ)
    (u : BirkhoffGuentherParam μ 𝕜) :
    (∃ G : Matrix ι ι K,
      G.map (laurentSeries 0) =
        LaurentSeries.formalGauge q hC_tri
          ((isBirkhoffGuenther_birkhoffGuentherMatrix μ C.val u).blockTriangular.map
            (laurentSeries 0))
          (map_laurentSeries_eq_scaleRowsBySlope_of_eq fun _ _ h ↦
            (isBirkhoffGuenther_birkhoffGuentherMatrix μ C.val u).apply_of_eq h)) ↔
      u = 0 := by
  have hdiag : C.val.blockDiagonalPart μ = C.val := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases h : μ i = μ j
    · simp [Matrix.blockDiagonalPart_apply, h]
    · simp [Matrix.blockDiagonalPart_apply, h, (mem_leviSubgroup μ).mp hC i j h]
  have hzero : birkhoffGuentherMatrix μ C.val 0 = scaleRowsBySlope μ C.val := by
    rw [birkhoffGuentherMatrix_zero, hdiag]
  rw [exists_map_laurentSeries_eq_formalGauge_iff_of_isBirkhoffGuenther q hq hC hC_tri
      (isBirkhoffGuenther_birkhoffGuentherMatrix μ C.val u), ← hzero]
  constructor
  · intro heq
    exact (birkhoffGuentherEquiv μ C.val).injective (Subtype.ext <| by
      simpa only [birkhoffGuentherEquiv_apply] using heq)
  · rintro rfl
    rfl

end FormalTrivialization

end TauCeti.meromorphicGerms
