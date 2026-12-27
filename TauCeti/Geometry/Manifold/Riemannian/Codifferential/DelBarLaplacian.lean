/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Dolbeault
import TauCeti.Algebra.Ring.NegOnePow

/-!
# The Dolbeault Laplacians and the conjugate Hodge star

Let `M` be an oriented Riemannian manifold of dimension `m` with a smooth metric and a smooth
almost complex structure `J`. With the operators `∂bar* = ± ⋆ ∂ ⋆` and `∂* = ± ⋆ ∂bar ⋆` of
`TauCeti.SmoothAlmostComplexStructure.delBarCodifferential` and
`TauCeti.SmoothAlmostComplexStructure.delCodifferential`, the **Dolbeault Laplacians** of
complex-valued smooth `k`-forms are

* `Δ_∂bar = ∂bar* ∂bar + ∂bar ∂bar*`
  (`TauCeti.SmoothAlmostComplexStructure.delBarLaplacian`), and
* `Δ_∂ = ∂* ∂ + ∂ ∂*` (`TauCeti.SmoothAlmostComplexStructure.delLaplacian`),

with only the first summand in degree `0` and only the second in the top degree `k = m`. Both are
instances of the Laplacian `δD + Dδ` (`TauCeti.SmoothForm.laplacian`) of a family of
complex-linear differentials `D` and codifferentials `δ` on complex-valued forms. On a Hermitian
manifold `∂bar*` and `∂*` are the formal adjoints of `∂bar` and `∂`, so these are the Laplacians
of Dolbeault Hodge theory (Demailly, Chapter VI, §6–§7).

The main results are the intertwining identities for the two Hodge stars of complex-valued forms
(`TauCeti.SmoothForm.complexHodgeStar` and the conjugate star
`TauCeti.SmoothForm.barHodgeStar`, `barStar β = ⋆(conj β)`). They hold on every almost complex
manifold and need no relation between `J` and the metric:

* the complex-linear star exchanges the two Laplacians, `⋆ Δ_∂bar = Δ_∂ ⋆`, since
  `⋆ ∂bar = ± ∂* ⋆` and `⋆ ∂bar* = ± ∂ ⋆`;
* conjugation of the coefficients exchanges them as well, `conj Δ_∂bar = Δ_∂ conj`;
* hence the conjugate star commutes with each of them: `barStar Δ_∂bar = Δ_∂bar barStar`, and
  likewise for `Δ_∂`.

The first is the Dolbeault counterpart of `⋆ Δ_d = Δ_d ⋆`
(`TauCeti.SmoothForm.hodgeStar_hodgeLaplacian`). The last is the identity through which `barStar`
carries `Δ_∂bar`-harmonic forms of type `(p,q)` to `Δ_∂bar`-harmonic forms of type
`(n - p, n - q)` on a compact Hermitian manifold of complex dimension `n`, as used for Serre
duality and the symmetry `h^(p,q) = h^(n-p,n-q)` (Huybrechts, Section 4.1). On a complex
manifold, where `∂bar ∂bar = 0`, the Dolbeault Laplacian commutes with `∂bar` and `∂bar*` (and
`Δ_∂` with `∂` and `∂*`).

## Main definitions

* `TauCeti.SmoothAlmostComplexStructure.delBarLaplacian J o hkl`:
  `Δ_∂bar = ∂bar* ∂bar + ∂bar ∂bar*`.
* `TauCeti.SmoothAlmostComplexStructure.delLaplacian J o hkl`: `Δ_∂ = ∂* ∂ + ∂ ∂*`.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.complexHodgeStar_delBarLaplacian`,
  `TauCeti.SmoothAlmostComplexStructure.complexHodgeStar_delLaplacian`: `⋆ Δ_∂bar = Δ_∂ ⋆` and
  `⋆ Δ_∂ = Δ_∂bar ⋆`.
* `TauCeti.SmoothAlmostComplexStructure.mapCoeff_conj_delBarLaplacian`,
  `TauCeti.SmoothAlmostComplexStructure.mapCoeff_conj_delLaplacian`: `conj Δ_∂bar = Δ_∂ conj` and
  `conj Δ_∂ = Δ_∂bar conj`.
* `TauCeti.SmoothAlmostComplexStructure.barHodgeStar_delBarLaplacian`,
  `TauCeti.SmoothAlmostComplexStructure.barHodgeStar_delLaplacian`:
  `barStar Δ_∂bar = Δ_∂bar barStar` and `barStar Δ_∂ = Δ_∂ barStar`.
* `TauCeti.SmoothAlmostComplexStructure.delBarLaplacian_delBar_of_nijenhuis_eq_zero`,
  `TauCeti.SmoothAlmostComplexStructure.delBarLaplacian_delBarCodifferential_of_nijenhuis_eq_zero`,
  and their `Δ_∂` counterparts: on a complex manifold the Dolbeault Laplacian commutes with
  `∂bar` and `∂bar*`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, §5, (5.2)–(5.3) (the
  formal adjoints `∂* = -⋆ ∂bar ⋆` and `∂bar* = -⋆ ∂ ⋆` and the conjugate star) and §6–§7 (the
  Laplacians `Δ'` and `Δ''`).
* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Section 4.1.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] {m k l : ℕ}

/-! ### The Dolbeault Laplacians -/

namespace SmoothAlmostComplexStructure

open SmoothForm

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (J : SmoothAlmostComplexStructure I M)

/-- The **Dolbeault Laplacian** `Δ_∂bar = ∂bar* ∂bar + ∂bar ∂bar*` of complex-valued smooth
`k`-forms on an oriented Riemannian manifold of dimension `m = k + l` with a smooth almost complex
structure `J`, where `∂bar* = ± ⋆ ∂ ⋆`
(`TauCeti.SmoothAlmostComplexStructure.delBarCodifferential`). In degree `0` only `∂bar* ∂bar`
is present, and in the top degree only `∂bar ∂bar*`. -/
def delBarLaplacian (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    SmoothForm I M ℂ k →ₗ[ℂ] SmoothForm I M ℂ k :=
  laplacian (fun _ ↦ J.delBar) (fun hkl ↦ J.delBarCodifferential o hkl) hkl

/-- The **Laplacian** `Δ_∂ = ∂* ∂ + ∂ ∂*` of complex-valued smooth `k`-forms on an oriented
Riemannian manifold of dimension `m = k + l` with a smooth almost complex structure `J`, where
`∂* = ± ⋆ ∂bar ⋆` (`TauCeti.SmoothAlmostComplexStructure.delCodifferential`). In degree `0` only
`∂* ∂` is present, and in the top degree only `∂ ∂*`. -/
def delLaplacian (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    SmoothForm I M ℂ k →ₗ[ℂ] SmoothForm I M ℂ k :=
  laplacian (fun _ ↦ J.del) (fun hkl ↦ J.delCodifferential o hkl) hkl

/-- The Dolbeault Laplacian is the Laplacian of the pair `(∂bar, ∂bar*)`. -/
theorem delBarLaplacian_def (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    J.delBarLaplacian o hkl =
      laplacian (fun _ ↦ J.delBar) (fun hkl ↦ J.delBarCodifferential o hkl) hkl :=
  (rfl)

/-- The Laplacian `Δ_∂` is the Laplacian of the pair `(∂, ∂*)`. -/
theorem delLaplacian_def (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    J.delLaplacian o hkl =
      laplacian (fun _ ↦ J.del) (fun hkl ↦ J.delCodifferential o hkl) hkl :=
  (rfl)

/-- On a zero-dimensional manifold the Dolbeault Laplacian of functions is zero. -/
@[simp]
theorem delBarLaplacian_zero_zero (o : Manifold.Orientation I M (Fin m)) (hkl : 0 + 0 = m)
    (f : SmoothForm I M ℂ 0) : J.delBarLaplacian o hkl f = 0 :=
  laplacian_zero_zero _ _ hkl f

/-- On a zero-dimensional manifold the Laplacian `Δ_∂` of functions is zero. -/
@[simp]
theorem delLaplacian_zero_zero (o : Manifold.Orientation I M (Fin m)) (hkl : 0 + 0 = m)
    (f : SmoothForm I M ℂ 0) : J.delLaplacian o hkl f = 0 :=
  laplacian_zero_zero _ _ hkl f

/-- In positive dimension the Dolbeault Laplacian of functions is `Δ_∂bar f = ∂bar* ∂bar f`. -/
theorem delBarLaplacian_zero_add_one (o : Manifold.Orientation I M (Fin m))
    (hkl : 0 + (l + 1) = m) (hkl' : 0 + 1 + l = m) (f : SmoothForm I M ℂ 0) :
    J.delBarLaplacian o hkl f = J.delBarCodifferential o hkl' (J.delBar f) :=
  laplacian_zero_add_one _ _ hkl hkl' f

/-- In positive dimension the Laplacian `Δ_∂` of functions is `Δ_∂ f = ∂* ∂ f`. -/
theorem delLaplacian_zero_add_one (o : Manifold.Orientation I M (Fin m))
    (hkl : 0 + (l + 1) = m) (hkl' : 0 + 1 + l = m) (f : SmoothForm I M ℂ 0) :
    J.delLaplacian o hkl f = J.delCodifferential o hkl' (J.del f) :=
  laplacian_zero_add_one _ _ hkl hkl' f

/-- In the top degree the Dolbeault Laplacian is `Δ_∂bar α = ∂bar ∂bar* α`. -/
theorem delBarLaplacian_add_one_zero (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + 0 = m) (α : SmoothForm I M ℂ (k + 1)) :
    J.delBarLaplacian o hkl α = J.delBar (J.delBarCodifferential o hkl α) :=
  laplacian_add_one_zero _ _ hkl α

/-- In the top degree the Laplacian `Δ_∂` is `Δ_∂ α = ∂ ∂* α`. -/
theorem delLaplacian_add_one_zero (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + 0 = m) (α : SmoothForm I M ℂ (k + 1)) :
    J.delLaplacian o hkl α = J.del (J.delCodifferential o hkl α) :=
  laplacian_add_one_zero _ _ hkl α

/-- Strictly between degree `0` and the top degree the Dolbeault Laplacian is
`Δ_∂bar α = ∂bar* ∂bar α + ∂bar ∂bar* α`. -/
theorem delBarLaplacian_add_one_add_one (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + (l + 1) = m) (hkl' : k + 1 + 1 + l = m) (α : SmoothForm I M ℂ (k + 1)) :
    J.delBarLaplacian o hkl α =
      J.delBarCodifferential o hkl' (J.delBar α) + J.delBar (J.delBarCodifferential o hkl α) :=
  laplacian_add_one_add_one _ _ hkl hkl' α

/-- Strictly between degree `0` and the top degree the Laplacian `Δ_∂` is
`Δ_∂ α = ∂* ∂ α + ∂ ∂* α`. -/
theorem delLaplacian_add_one_add_one (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + (l + 1) = m) (hkl' : k + 1 + 1 + l = m) (α : SmoothForm I M ℂ (k + 1)) :
    J.delLaplacian o hkl α =
      J.delCodifferential o hkl' (J.del α) + J.del (J.delCodifferential o hkl α) :=
  laplacian_add_one_add_one _ _ hkl hkl' α

/-- The Dolbeault Laplacian does not depend on the orientation. -/
@[simp]
theorem delBarLaplacian_neg_orientation (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) : J.delBarLaplacian (-o) hkl = J.delBarLaplacian o hkl := by
  simp only [delBarLaplacian_def, delBarCodifferential_neg_orientation]

/-- The Laplacian `Δ_∂` does not depend on the orientation. -/
@[simp]
theorem delLaplacian_neg_orientation (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) : J.delLaplacian (-o) hkl = J.delLaplacian o hkl := by
  simp only [delLaplacian_def, delCodifferential_neg_orientation]

/-! ### Conjugation and the Hodge stars -/

/-- **Conjugation exchanges the Dolbeault Laplacians**: `conj (Δ_∂bar α) = Δ_∂ (conj α)`, since
conjugation of the coefficients turns `∂bar` into `∂` and `∂bar*` into `∂*`. -/
theorem mapCoeff_conj_delBarLaplacian (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α : SmoothForm I M ℂ k) :
    mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (J.delBarLaplacian o hkl α) =
      J.delLaplacian o hkl (mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) α) := by
  have hconj (c : ℂ) (z : ℂ) : Complex.conjCLE (c • z) = (starRingEnd ℂ) c • Complex.conjCLE z := by
    simp
  rcases k with _ | k <;> rcases l with _ | l
  · simp
  · rw [delBarLaplacian_zero_add_one J o hkl (by omega),
      delLaplacian_zero_add_one J o hkl (by omega), mapCoeff_conj_delBarCodifferential,
      J.mapCoeff_delBar_of_map_smul_conj hconj]
  · rw [delBarLaplacian_add_one_zero, delLaplacian_add_one_zero,
      J.mapCoeff_delBar_of_map_smul_conj hconj, mapCoeff_conj_delBarCodifferential]
  · rw [delBarLaplacian_add_one_add_one J o hkl (by omega),
      delLaplacian_add_one_add_one J o hkl (by omega), map_add, mapCoeff_conj_delBarCodifferential,
      J.mapCoeff_delBar_of_map_smul_conj hconj, J.mapCoeff_delBar_of_map_smul_conj hconj,
      mapCoeff_conj_delBarCodifferential]

/-- **Conjugation exchanges the Dolbeault Laplacians**: `conj (Δ_∂ α) = Δ_∂bar (conj α)`. -/
theorem mapCoeff_conj_delLaplacian (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α : SmoothForm I M ℂ k) :
    mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (J.delLaplacian o hkl α) =
      J.delBarLaplacian o hkl (mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) α) := by
  rw [← mapCoeff_conj_mapCoeff_conj (J.delBarLaplacian o hkl _), mapCoeff_conj_delBarLaplacian,
    mapCoeff_conj_mapCoeff_conj]

/-- **The complex-linear Hodge star exchanges the Dolbeault Laplacians**:
`⋆ Δ_∂bar α = Δ_∂ ⋆α`, since `⋆ ∂bar = ± ∂* ⋆` and `⋆ ∂bar* = ± ∂ ⋆` with the same sign. -/
theorem complexHodgeStar_delBarLaplacian (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hlk : l + k = m) (α : SmoothForm I M ℂ k) :
    complexHodgeStar o hkl (J.delBarLaplacian o hkl α) =
      J.delLaplacian o hlk (complexHodgeStar o hkl α) := by
  refine map_laplacian (fun hkl ↦ complexHodgeStar o hkl) _ _
    (fun hkl hkl' hlk α ↦ ?_) (fun hkl hlk β ↦ ?_) hkl hlk α
  · rw [J.complexHodgeStar_delBarCodifferential o hkl hkl',
      J.complexHodgeStar_delBar o hkl' hlk hkl, LinearMap.map_smul_of_tower,
      neg_one_pow_smul_neg_one_pow_smul]
  · rw [J.complexHodgeStar_delBar o (by omega) hlk hkl,
      J.complexHodgeStar_delBarCodifferential o hkl (by omega), LinearMap.map_smul_of_tower,
      neg_one_pow_smul_neg_one_pow_smul]

/-- **The complex-linear Hodge star exchanges the Dolbeault Laplacians**:
`⋆ Δ_∂ α = Δ_∂bar ⋆α`, since `⋆ ∂ = ± ∂bar* ⋆` and `⋆ ∂* = ± ∂bar ⋆` with the same sign. -/
theorem complexHodgeStar_delLaplacian (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hlk : l + k = m) (α : SmoothForm I M ℂ k) :
    complexHodgeStar o hkl (J.delLaplacian o hkl α) =
      J.delBarLaplacian o hlk (complexHodgeStar o hkl α) := by
  refine map_laplacian (fun hkl ↦ complexHodgeStar o hkl) _ _
    (fun hkl hkl' hlk α ↦ ?_) (fun hkl hlk β ↦ ?_) hkl hlk α
  · rw [J.complexHodgeStar_delCodifferential o hkl hkl', J.complexHodgeStar_del o hkl' hlk hkl,
      LinearMap.map_smul_of_tower, neg_one_pow_smul_neg_one_pow_smul]
  · rw [J.complexHodgeStar_del o (by omega) hlk hkl,
      J.complexHodgeStar_delCodifferential o hkl (by omega), LinearMap.map_smul_of_tower,
      neg_one_pow_smul_neg_one_pow_smul]

/-- **The conjugate Hodge star commutes with the Dolbeault Laplacian**:
`barStar Δ_∂bar α = Δ_∂bar barStar α`, where `barStar β = ⋆(conj β)`. Conjugation turns
`Δ_∂bar` into `Δ_∂`, and the complex-linear star turns it back. -/
theorem barHodgeStar_delBarLaplacian (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hlk : l + k = m) (α : SmoothForm I M ℂ k) :
    barHodgeStar o hkl (J.delBarLaplacian o hkl α) =
      J.delBarLaplacian o hlk (barHodgeStar o hkl α) := by
  rw [barHodgeStar_apply, barHodgeStar_apply, mapCoeff_conj_delBarLaplacian,
    complexHodgeStar_delLaplacian]

/-- **The conjugate Hodge star commutes with the Laplacian `Δ_∂`**:
`barStar Δ_∂ α = Δ_∂ barStar α`, where `barStar β = ⋆(conj β)`. -/
theorem barHodgeStar_delLaplacian (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hlk : l + k = m) (α : SmoothForm I M ℂ k) :
    barHodgeStar o hkl (J.delLaplacian o hkl α) = J.delLaplacian o hlk (barHodgeStar o hkl α) := by
  rw [barHodgeStar_apply, barHodgeStar_apply, mapCoeff_conj_delLaplacian,
    complexHodgeStar_delBarLaplacian]

/-! ### Complex manifolds -/

/-- On a complex manifold the Dolbeault Laplacian commutes with `∂bar`:
`Δ_∂bar (∂bar α) = ∂bar (Δ_∂bar α)`, both sides being `∂bar ∂bar* ∂bar α`. -/
theorem delBarLaplacian_delBar_of_nijenhuis_eq_zero (hJ : J.nijenhuis = 0)
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) (hkl' : k + (l + 1) = m)
    (α : SmoothForm I M ℂ k) :
    J.delBarLaplacian o hkl (J.delBar α) = J.delBar (J.delBarLaplacian o hkl' α) :=
  laplacian_D (fun _ α ↦ J.delBar_delBar_eq_zero_of_nijenhuis_eq_zero hJ α) hkl hkl' α

/-- On a complex manifold the Laplacian `Δ_∂` commutes with `∂`:
`Δ_∂ (∂ α) = ∂ (Δ_∂ α)`, both sides being `∂ ∂* ∂ α`. -/
theorem delLaplacian_del_of_nijenhuis_eq_zero (hJ : J.nijenhuis = 0)
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) (hkl' : k + (l + 1) = m)
    (α : SmoothForm I M ℂ k) :
    J.delLaplacian o hkl (J.del α) = J.del (J.delLaplacian o hkl' α) :=
  laplacian_D (fun _ α ↦ J.del_del_eq_zero_of_nijenhuis_eq_zero hJ α) hkl hkl' α

/-- On a complex manifold the Dolbeault Laplacian commutes with `∂bar*`:
`Δ_∂bar (∂bar* β) = ∂bar* (Δ_∂bar β)`, both sides being `∂bar* ∂bar ∂bar* β`. -/
theorem delBarLaplacian_delBarCodifferential_of_nijenhuis_eq_zero (hJ : J.nijenhuis = 0)
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) (hkl' : k + (l + 1) = m)
    (β : SmoothForm I M ℂ (k + 1)) :
    J.delBarLaplacian o hkl' (J.delBarCodifferential o hkl β) =
      J.delBarCodifferential o hkl (J.delBarLaplacian o hkl β) :=
  laplacian_δ
    (fun hkl hkl' β ↦ J.delBarCodifferential_delBarCodifferential_of_nijenhuis_eq_zero hJ o hkl
      hkl' β) hkl hkl' β

/-- On a complex manifold the Laplacian `Δ_∂` commutes with `∂*`:
`Δ_∂ (∂* β) = ∂* (Δ_∂ β)`, both sides being `∂* ∂ ∂* β`. -/
theorem delLaplacian_delCodifferential_of_nijenhuis_eq_zero (hJ : J.nijenhuis = 0)
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) (hkl' : k + (l + 1) = m)
    (β : SmoothForm I M ℂ (k + 1)) :
    J.delLaplacian o hkl' (J.delCodifferential o hkl β) =
      J.delCodifferential o hkl (J.delLaplacian o hkl β) :=
  laplacian_δ
    (fun hkl hkl' β ↦ J.delCodifferential_delCodifferential_of_nijenhuis_eq_zero hJ o hkl hkl' β)
    hkl hkl' β

end SmoothAlmostComplexStructure

end TauCeti
