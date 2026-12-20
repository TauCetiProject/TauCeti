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

For an invertible block upper triangular constant matrix `C`, every block upper triangular
meromorphic system `A` with diagonal blocks
`scaleRowsBySlope μ C.val` (in particular every Birkhoff–Guenther normal form) admits a unique
upper block unipotent formal gauge `F̂` over `𝕜⸨X⸩` from the graded model to `A`
(`formalGauge`). Any meromorphic block upper unitriangular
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

* J. Sauloy, *Classification analytique locale des équations aux q-différences de pentes
  arbitraires*, Ann. Fac. Sci. Toulouse **33** (2024), 647–679.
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

/-- A matrix whose diagonal blocks match `scaleRowsBySlope μ C` has entrywise Laurent expansion
at zero matching `LaurentSeries.scaleRowsBySlope μ C` on those blocks. -/
theorem map_laurentSeries_apply_of_eq {μ : ι → ℤ} {C : Matrix ι ι 𝕜}
    {A : Matrix ι ι K} (hdiag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C i j) :
    ∀ i j, μ i = μ j → A.map (laurentSeries 0) i j = LaurentSeries.scaleRowsBySlope μ C i j :=
  fun i j h ↦ by
    rw [Matrix.map_apply, hdiag i j h, laurentSeries_scaleRowsBySlope_apply,
      LaurentSeries.scaleRowsBySlope_apply]

end Transport

section FormalTrivialization

variable [Fintype ι] [DecidableEq ι]

section Gauge

/-- The formal gauge from the graded model to the Laurent expansion of a meromorphic system. -/
noncomputable def formalGauge (q : 𝕜ˣ) {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C.val.BlockTriangular μ)
    {A : Matrix ι ι K} (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j) : Matrix ι ι 𝕜⸨X⸩ :=
  LaurentSeries.formalGauge q hC (hA_tri.map (laurentSeries 0))
    (map_laurentSeries_apply_of_eq hA_diag)

/-- The formal gauge is block upper unitriangular. -/
theorem blockUnitriangular_formalGauge
    (q : 𝕜ˣ) {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C.val.BlockTriangular μ)
    {A : Matrix ι ι K} (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j) :
    (formalGauge q hC hA_tri hA_diag).BlockUnitriangular μ :=
  LaurentSeries.blockUnitriangular_formalGauge q hC (hA_tri.map (laurentSeries 0))
    (map_laurentSeries_apply_of_eq hA_diag)

/-- The gauge intertwines the graded model and the Laurent expansion of the system. -/
theorem formalGauge_map_rescale_mul
    (q : 𝕜ˣ) {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C.val.BlockTriangular μ)
    {A : Matrix ι ι K} (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j) :
    (formalGauge q hC hA_tri hA_diag).map (LaurentSeries.rescale q) *
        LaurentSeries.scaleRowsBySlope μ C.val =
      A.map (laurentSeries (0 : 𝕜)) * formalGauge q hC hA_tri hA_diag :=
  LaurentSeries.formalGauge_map_rescale_mul q hC (hA_tri.map (laurentSeries 0))
    (map_laurentSeries_apply_of_eq hA_diag)

/-- The intertwining equation determines the formal gauge among block unitriangular matrices. -/
theorem eq_formalGauge
    (q : 𝕜ˣ) {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C.val.BlockTriangular μ)
    {A : Matrix ι ι K} (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j)
    {F : Matrix ι ι 𝕜⸨X⸩} (hF : F.BlockUnitriangular μ)
    (heq : F.map (LaurentSeries.rescale q) * LaurentSeries.scaleRowsBySlope μ C.val =
      A.map (laurentSeries (0 : 𝕜)) * F) :
    F = formalGauge q hC hA_tri hA_diag :=
  LaurentSeries.eq_formalGauge q hC (hA_tri.map (laurentSeries 0))
    (map_laurentSeries_apply_of_eq hA_diag) hF heq

/-- The graded model needs no gauge transformation. -/
@[simp] theorem formalGauge_scaleRowsBySlope
    (q : 𝕜ˣ) {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C.val.BlockTriangular μ) :
    formalGauge q hC (blockTriangular_scaleRowsBySlope μ hC) (fun _ _ _ ↦ rfl) = 1 := by
  unfold formalGauge
  convert LaurentSeries.formalGauge_scaleRowsBySlope q hC using 2
  exact map_laurentSeries_scaleRowsBySlope μ C.val

end Gauge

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
      formalGauge q hC hA₂_tri hA₂_diag * (formalGauge q hC hA₁_tri hA₁_diag)⁻¹ := by
  have hmap_eq : (G.map (laurentSeries 0)).map (LaurentSeries.rescale q) *
        A₁.map (laurentSeries 0) =
      A₂.map (laurentSeries 0) * G.map (laurentSeries 0) := by
    rw [← map_laurentSeries_map_rescale, ← Matrix.map_mul, heq, Matrix.map_mul]
  exact LaurentSeries.eq_formalGauge_mul_inv q hC
    (hA₁_tri.map (laurentSeries 0)) (map_laurentSeries_apply_of_eq hA₁_diag)
    (hA₂_tri.map (laurentSeries 0)) (map_laurentSeries_apply_of_eq hA₂_diag)
    (hG.map (laurentSeries 0)) hmap_eq

private theorem target_triangular_and_diagonal_of_gauge (q : 𝕜ˣ) {μ : ι → ℤ}
    {A B G : Matrix ι ι K} (hA : A.BlockTriangular μ) (hG : G.BlockUnitriangular μ)
    (he : G.map (rescale q) * A = B * G) :
    B.BlockTriangular μ ∧ ∀ m, B.toSquareBlock μ m = A.toSquareBlock μ m := by
  have hGmap := hG.map (rescale q)
  have hb : B = (G.map (rescale q) * A) * G⁻¹ := by
    rw [he, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG.isUnit_det, Matrix.mul_one]
  refine ⟨hb ▸ (hGmap.blockTriangular.mul hA).mul hG.inv.blockTriangular, fun m ↦ ?_⟩
  rw [hb, (hGmap.blockTriangular.mul hA).toSquareBlock_mul hG.inv.blockTriangular,
    hGmap.blockTriangular.toSquareBlock_mul hA, hGmap.toSquareBlock_eq_one,
    hG.inv.toSquareBlock_eq_one, Matrix.one_mul, Matrix.mul_one]

/-- From a block upper triangular source with the graded diagonal blocks of a triangular unit,
there is at most one block upper unitriangular gauge to a fixed target for any unit dilation. -/
theorem eq_of_blockUnitriangular_of_map_rescale_mul_eq (q : 𝕜ˣ) {μ : ι → ℤ} {C : GL ι 𝕜}
    (hC : C.val.BlockTriangular μ) {A₁ A₂ G₁ G₂ : Matrix ι ι K} (hA₁_tri : A₁.BlockTriangular μ)
    (hA₁_diag : ∀ i j, μ i = μ j → A₁ i j = scaleRowsBySlope μ C.val i j)
    (hG₁ : G₁.BlockUnitriangular μ) (heq₁ : G₁.map (rescale q) * A₁ = A₂ * G₁)
    (hG₂ : G₂.BlockUnitriangular μ) (heq₂ : G₂.map (rescale q) * A₁ = A₂ * G₂) :
    G₁ = G₂ := by
  obtain ⟨hA₂_tri, hblocks⟩ := target_triangular_and_diagonal_of_gauge q hA₁_tri hG₁ heq₁
  have hA₂_diag (i j : ι) (h : μ i = μ j) : A₂ i j = scaleRowsBySlope μ C.val i j :=
    (congrFun (congrFun (hblocks (μ i)) ⟨i, rfl⟩) ⟨j, h.symm⟩).trans (hA₁_diag i j h)
  have he := (map_laurentSeries_eq_formalGauge_mul_inv q hC hA₁_tri hA₁_diag hA₂_tri
    hA₂_diag hG₁ heq₁).trans
    (map_laurentSeries_eq_formalGauge_mul_inv q hC hA₁_tri hA₁_diag hA₂_tri hA₂_diag hG₂ heq₂).symm
  exact Matrix.map_injective (laurentSeries_injective (a := 0)) he

/-- The formal trivialization of the Birkhoff–Guenther normal form of `A` factors as the
Laurent expansion of `birkhoffGuentherGauge` times the formal trivialization of `A`. -/
theorem formalGauge_birkhoffGuentherForm [CompleteSpace 𝕜] (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1)
    {μ : ι → ℤ} {C : GL ι 𝕜} (hC : C ∈ leviSubgroup μ 𝕜) {A : Matrix ι ι K}
    (hA_tri : A.BlockTriangular μ)
    (hA_diag : ∀ i j, μ i = μ j → A i j = scaleRowsBySlope μ C.val i j) :
    formalGauge q (blockTriangular_of_mem_leviSubgroup hC)
        (isBirkhoffGuenther_birkhoffGuentherForm q hq hC hA_tri hA_diag).blockTriangular
        (fun _ _ h ↦
          (isBirkhoffGuenther_birkhoffGuentherForm q hq hC hA_tri hA_diag).apply_of_eq h) =
      (birkhoffGuentherGauge q hq hC hA_tri hA_diag).map (laurentSeries 0) *
        formalGauge q (blockTriangular_of_mem_leviSubgroup hC) hA_tri hA_diag := by
  have hC_tri := blockTriangular_of_mem_leviSubgroup hC
  have hBG := isBirkhoffGuenther_birkhoffGuentherForm q hq hC hA_tri hA_diag
  have hmap_eq :
      ((birkhoffGuentherGauge q hq hC hA_tri hA_diag).map (laurentSeries 0)).map
          (LaurentSeries.rescale q) * A.map (laurentSeries 0) =
        (birkhoffGuentherForm q hq hC hA_tri hA_diag).map (laurentSeries 0) *
          (birkhoffGuentherGauge q hq hC hA_tri hA_diag).map (laurentSeries 0) := by
    rw [← map_laurentSeries_map_rescale, ← Matrix.map_mul,
      birkhoffGuentherGauge_map_rescale_mul q hq hC hA_tri hA_diag, Matrix.map_mul]
  unfold formalGauge
  exact LaurentSeries.formalGauge_eq_mul_of_gauge q hC_tri
    (hA_tri.map (laurentSeries 0)) (map_laurentSeries_apply_of_eq hA_diag)
    (hBG.blockTriangular.map (laurentSeries 0))
    (map_laurentSeries_apply_of_eq fun _ _ h ↦ hBG.apply_of_eq h)
    ((blockUnitriangular_birkhoffGuentherGauge q hq hC hA_tri hA_diag).map (laurentSeries 0))
    hmap_eq

/-- For two Birkhoff–Guenther normal forms with the same Levi graded part `C ∈ leviSubgroup μ 𝕜`
and contracting dilation `‖(q : 𝕜)‖ < 1`, the formal gauge ratio `F̂₂ * F̂₁⁻¹` is the Laurent
expansion of a meromorphic germ matrix if and only if the two normal forms coincide. -/
theorem exists_map_laurentSeries_eq_formalGauge_mul_inv_iff_of_isBirkhoffGuenther
    (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1) {μ : ι → ℤ} {C : GL ι 𝕜}
    (hC : C ∈ leviSubgroup μ 𝕜) {A₁ A₂ : Matrix ι ι K}
    (hA₁ : IsBirkhoffGuenther μ C.val A₁) (hA₂ : IsBirkhoffGuenther μ C.val A₂) :
    (∃ G : Matrix ι ι K,
      G.map (laurentSeries 0) =
        formalGauge q (blockTriangular_of_mem_leviSubgroup hC)
          hA₂.blockTriangular
          (fun _ _ h ↦ hA₂.apply_of_eq h) *
          (formalGauge q (blockTriangular_of_mem_leviSubgroup hC)
            hA₁.blockTriangular
            (fun _ _ h ↦ hA₁.apply_of_eq h))⁻¹) ↔
      A₁ = A₂ := by
  have hC_tri := blockTriangular_of_mem_leviSubgroup hC
  constructor
  · rintro ⟨G, hG⟩
    have hG_uni : G.BlockUnitriangular μ := by
      rw [← Matrix.blockUnitriangular_map_iff (laurentSeries (0 : 𝕜)) laurentSeries_injective, hG]
      exact (blockUnitriangular_formalGauge q hC_tri _ _).mul
        (blockUnitriangular_formalGauge q hC_tri _ _).inv
    have hmap : (G.map (rescale q) * A₁).map (laurentSeries 0) =
        (A₂ * G).map (laurentSeries 0) := by
      rw [Matrix.map_mul, map_laurentSeries_map_rescale, Matrix.map_mul, hG]
      unfold formalGauge
      exact LaurentSeries.formalGauge_mul_inv_map_rescale_mul q hC_tri _ _ _ _
    have hG_eq : G.map (rescale q) * A₁ = A₂ * G :=
      Matrix.map_injective (laurentSeries_injective (a := 0)) hmap
    exact (eq_one_and_eq_of_isBirkhoffGuenther q hq hC hA₁ hA₂ hG_uni hG_eq).2
  · rintro rfl
    refine ⟨1, ?_⟩
    have hdet : IsUnit (formalGauge q hC_tri
          hA₁.blockTriangular
          (fun _ _ h ↦ hA₁.apply_of_eq h)).det :=
      (blockUnitriangular_formalGauge q hC_tri _ _).isUnit_det
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_nonsing_inv _ hdet]

/-- The formal trivialization of a Birkhoff–Guenther normal form with Levi graded part
`C ∈ leviSubgroup μ 𝕜` and contracting dilation `‖(q : 𝕜)‖ < 1` is meromorphic if and only if
the system is already the graded model `scaleRowsBySlope μ C.val`. -/
theorem exists_map_laurentSeries_eq_formalGauge_iff_of_isBirkhoffGuenther
    (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1) {μ : ι → ℤ} {C : GL ι 𝕜}
    (hC : C ∈ leviSubgroup μ 𝕜) {A : Matrix ι ι K}
    (hA : IsBirkhoffGuenther μ C.val A) :
    (∃ G : Matrix ι ι K,
      G.map (laurentSeries 0) =
        formalGauge q (blockTriangular_of_mem_leviSubgroup hC)
          hA.blockTriangular
          (fun _ _ h ↦ hA.apply_of_eq h)) ↔
      A = scaleRowsBySlope μ C.val := by
  have hC_tri := blockTriangular_of_mem_leviSubgroup hC
  have hC_upper : ∀ i j, μ i < μ j → C.val i j = 0 :=
    fun i j hij ↦ (mem_leviSubgroup μ).mp hC i j hij.ne
  have hA₀ := isBirkhoffGuenther_scaleRowsBySlope μ hC_tri hC_upper
  have hF₀ : formalGauge q hC_tri
          hA₀.blockTriangular
          (fun _ _ h ↦ hA₀.apply_of_eq h) = 1 := by
    exact formalGauge_scaleRowsBySlope q hC_tri
  have hiff := exists_map_laurentSeries_eq_formalGauge_mul_inv_iff_of_isBirkhoffGuenther
    q hq hC hA₀ hA
  rwa [hF₀, inv_one, Matrix.mul_one, eq_comm (a := scaleRowsBySlope μ C.val)] at hiff

/-- For a Levi graded part `C ∈ leviSubgroup μ 𝕜` and contracting dilation `‖(q : 𝕜)‖ < 1`, the
formal trivialization of `birkhoffGuentherMatrix μ C.val u` is meromorphic if and only if
`u = 0`. -/
theorem exists_map_laurentSeries_eq_formalGauge_birkhoffGuentherMatrix_iff
    (q : 𝕜ˣ) (hq : ‖(q : 𝕜)‖ < 1) {μ : ι → ℤ} {C : GL ι 𝕜}
    (hC : C ∈ leviSubgroup μ 𝕜)
    (u : BirkhoffGuentherParam μ 𝕜) :
    (∃ G : Matrix ι ι K,
      G.map (laurentSeries 0) =
        formalGauge q (blockTriangular_of_mem_leviSubgroup hC)
          (isBirkhoffGuenther_birkhoffGuentherMatrix μ C.val u).blockTriangular
          (fun _ _ h ↦ (isBirkhoffGuenther_birkhoffGuentherMatrix μ C.val u).apply_of_eq h)) ↔
      u = 0 := by
  have hdiag := Matrix.blockDiagonalPart_eq_self ((mem_leviSubgroup μ).mp hC)
  have hzero : birkhoffGuentherMatrix μ C.val 0 = scaleRowsBySlope μ C.val := by
    rw [birkhoffGuentherMatrix_zero, hdiag]
  have hiff := exists_map_laurentSeries_eq_formalGauge_iff_of_isBirkhoffGuenther q hq hC
    (isBirkhoffGuenther_birkhoffGuentherMatrix μ C.val u)
  rw [hiff, ← hzero]
  constructor
  · intro heq
    exact (birkhoffGuentherEquiv μ C.val).injective (Subtype.ext <| by
      simpa only [birkhoffGuentherEquiv_apply] using heq)
  · rintro rfl
    rfl

end FormalTrivialization

end TauCeti.meromorphicGerms
