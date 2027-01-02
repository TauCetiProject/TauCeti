/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Dolbeault
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Symbol
import Mathlib.Algebra.Lie.OfAssociative
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Uncurry
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Leibniz
import TauCeti.Geometry.Manifold.Riemannian.AlmostComplex
import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Naturality
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Metric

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

For an orthogonal `J`, multiplication by a smooth real function `f` with gradient `u` commutes with
the Dolbeault operators up to zeroth-order terms: with exterior multiplication `ε` by a covector and
the interior product `ι`,

`∂bar (f α) = f ∂bar α + ½ (ε_u - i ε_(J u)) α`, `∂ (f α) = f ∂α + ½ (ε_u + i ε_(J u)) α`,
`∂bar* (f β) = f ∂bar* β - ½ (ι_u + i ι_(J u)) β` and `∂* (f β) = f ∂* β - ½ (ι_u - i ι_(J u)) β`.

The anticommutation relation `ι_v ε_u + ε_u ι_v = ⟪v, u⟫` then gives the double commutator
`[[Δ_∂bar, f], g] = -⟪df, dg⟫`, in particular `[[Δ_∂bar, f], f] = -|df|²`. With the normalization
`σ(P)(df) = ½ [[P, f], f]` of second-order principal symbols, this says that the principal symbol of
`Δ_∂bar` at `df_x` is `-½ |df_x|² Id`, that is `½ |ξ|² Id` at `ξ = df_x` in the Fourier convention
`σ(∂ⱼ) = i ξⱼ`: half that of the Hodge Laplacian
(`TauCeti.SmoothForm.coe_lie_lie_hodgeLaplacian_funSMulₗ`). The same holds for `Δ_∂`. No
integrability of `J` is needed.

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
* `TauCeti.SmoothAlmostComplexStructure.delBar_funSMulₗ_val_apply`,
  `TauCeti.SmoothAlmostComplexStructure.del_funSMulₗ_val_apply`,
  `TauCeti.SmoothAlmostComplexStructure.delBarCodifferential_funSMulₗ_val_apply`,
  `TauCeti.SmoothAlmostComplexStructure.delCodifferential_funSMulₗ_val_apply`: the Leibniz rules for
  `∂bar`, `∂`, `∂bar*` and `∂*` with a real function, for an orthogonal `J`.
* `TauCeti.SmoothAlmostComplexStructure.coe_lie_lie_delBarLaplacian_funSMulₗ`,
  `TauCeti.SmoothAlmostComplexStructure.coe_lie_lie_delBarLaplacian_funSMulₗ_self`,
  `TauCeti.SmoothAlmostComplexStructure.coe_lie_lie_delLaplacian_funSMulₗ`,
  `TauCeti.SmoothAlmostComplexStructure.coe_lie_lie_delLaplacian_funSMulₗ_self`: the principal
  symbols, `[[Δ_∂bar, f], g] = -⟪df, dg⟫`, `[[Δ_∂bar, f], f] = -|df|²` and the same for `Δ_∂`.
* `TauCeti.SmoothAlmostComplexStructure.delBarLaplacian_delBar_of_nijenhuis_eq_zero`,
  `TauCeti.SmoothAlmostComplexStructure.delBarLaplacian_delBarCodifferential_of_nijenhuis_eq_zero`,
  and their `Δ_∂` counterparts: on a complex manifold the Dolbeault Laplacian commutes with
  `∂bar` and `∂bar*`.
* `TauCeti.SmoothAlmostComplexStructure.typeProjection_delBarLaplacian`,
  `TauCeti.SmoothAlmostComplexStructure.typeProjection_delLaplacian`: for `J` skew-adjoint for the
  metric, `Δ_∂bar` and `Δ_∂` commute with the projections onto the forms of each type `(p,q)`,
  with no integrability of `J`. Consequently both preserve the forms of type `(p,q)`:
  `TauCeti.SmoothForm.IsOfType.delBarLaplacian` and `TauCeti.SmoothForm.IsOfType.delLaplacian`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, §5, (5.2)–(5.3) (the
  formal adjoints `∂* = -⋆ ∂bar ⋆` and `∂bar* = -⋆ ∂ ⋆` and the conjugate star) and §6–§7 (the
  Laplacians `Δ'` and `Δ''`), and §7 (the principal part of `Δ''` is half that of `Δ`).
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
  exact map_laplacian_of_intertwining
    (fun _ ↦ (mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ)).toAddMonoidHom)
    (fun _ α ↦ J.mapCoeff_delBar_of_map_smul_conj hconj α)
    (fun hkl β ↦ mapCoeff_conj_delBarCodifferential J o hkl β) hkl α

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
  refine map_laplacian (fun hkl ↦ (complexHodgeStar o hkl).toAddMonoidHom) _ _
    (fun hkl hkl' hlk α ↦ ?_) (fun hkl hlk β ↦ ?_) hkl hlk α
  · rw [LinearMap.toAddMonoidHom_coe, J.complexHodgeStar_delBarCodifferential o hkl hkl',
      J.complexHodgeStar_delBar o hkl' hlk hkl, LinearMap.map_smul_of_tower,
      neg_one_pow_smul_neg_one_pow_smul]
  · rw [LinearMap.toAddMonoidHom_coe, J.complexHodgeStar_delBar o (by omega) hlk hkl,
      J.complexHodgeStar_delBarCodifferential o hkl (by omega), LinearMap.map_smul_of_tower,
      neg_one_pow_smul_neg_one_pow_smul]

/-- **The complex-linear Hodge star exchanges the Dolbeault Laplacians**:
`⋆ Δ_∂ α = Δ_∂bar ⋆α`, since `⋆ ∂ = ± ∂bar* ⋆` and `⋆ ∂* = ± ∂bar ⋆` with the same sign. -/
theorem complexHodgeStar_delLaplacian (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (hlk : l + k = m) (α : SmoothForm I M ℂ k) :
    complexHodgeStar o hkl (J.delLaplacian o hkl α) =
      J.delBarLaplacian o hlk (complexHodgeStar o hkl α) := by
  refine map_laplacian (fun hkl ↦ (complexHodgeStar o hkl).toAddMonoidHom) _ _
    (fun hkl hkl' hlk α ↦ ?_) (fun hkl hlk β ↦ ?_) hkl hlk α
  · rw [LinearMap.toAddMonoidHom_coe, J.complexHodgeStar_delCodifferential o hkl hkl',
      J.complexHodgeStar_del o hkl' hlk hkl, LinearMap.map_smul_of_tower,
      neg_one_pow_smul_neg_one_pow_smul]
  · rw [LinearMap.toAddMonoidHom_coe, J.complexHodgeStar_del o (by omega) hlk hkl,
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

/-! ### The types of forms -/

section Types

open scoped RealInnerProductSpace

variable {n : ℕ}

/-- **The Dolbeault Laplacian preserves the type of forms**: the type-`(p,q)` component of
`Δ_∂bar α` is `Δ_∂bar` of the type-`(p,q)` component of `α`, in real dimension `2 n` and for a
smooth almost complex structure `J` that is skew-adjoint for the metric at every point. No
integrability of `J` is needed: `∂bar` raises and `∂bar*` lowers the antiholomorphic degree by
one. -/
theorem typeProjection_delBarLaplacian (o : Manifold.Orientation I M (Fin (2 * n)))
    (hkl : k + l = 2 * n) (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫)
    (p q : ℕ) (α : SmoothForm I M ℂ k) :
    J.typeProjection p q (J.delBarLaplacian o hkl α) =
      J.delBarLaplacian o hkl (J.typeProjection p q α) := by
  -- `∂bar* ∂bar` and `∂bar ∂bar*` both commute with the type projections.
  have hup {l' : ℕ} (hkl' : k + 1 + l' = 2 * n) :
      J.typeProjection p q (J.delBarCodifferential o hkl' (J.delBar α)) =
        J.delBarCodifferential o hkl' (J.delBar (J.typeProjection p q α)) := by
    rw [J.typeProjection_delBarCodifferential o hkl' hJ, typeProjection_delBar]
  have hdown {k' : ℕ} (hkl' : k' + 1 + l = 2 * n) (β : SmoothForm I M ℂ (k' + 1)) :
      J.typeProjection p q (J.delBar (J.delBarCodifferential o hkl' β)) =
        J.delBar (J.delBarCodifferential o hkl' (J.typeProjection p q β)) := by
    cases q with
    | zero =>
      rw [typeProjection_zero_right_delBar_eq_zero,
        J.delBarCodifferential_typeProjection_zero_right_eq_zero o hkl' hJ, map_zero]
    | succ q => rw [typeProjection_delBar, J.typeProjection_delBarCodifferential o hkl' hJ]
  rcases k with _ | k <;> rcases l with _ | l
  · simp
  · rw [J.delBarLaplacian_zero_add_one o hkl (by omega),
      J.delBarLaplacian_zero_add_one o hkl (by omega), hup]
  · rw [delBarLaplacian_add_one_zero, delBarLaplacian_add_one_zero, hdown]
  · rw [J.delBarLaplacian_add_one_add_one o hkl (by omega),
      J.delBarLaplacian_add_one_add_one o hkl (by omega), map_add, hup, hdown]

/-- **The `∂`-Laplacian preserves the type of forms**: the type-`(p,q)` component of `Δ_∂ α` is
`Δ_∂` of the type-`(p,q)` component of `α`, in real dimension `2 n` and for a smooth almost
complex structure `J` that is skew-adjoint for the metric at every point. No integrability of `J`
is needed: this is the conjugate of
`TauCeti.SmoothAlmostComplexStructure.typeProjection_delBarLaplacian`. -/
theorem typeProjection_delLaplacian (o : Manifold.Orientation I M (Fin (2 * n)))
    (hkl : k + l = 2 * n) (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫)
    (p q : ℕ) (α : SmoothForm I M ℂ k) :
    J.typeProjection p q (J.delLaplacian o hkl α) =
      J.delLaplacian o hkl (J.typeProjection p q α) := by
  -- Conjugate the statement for `Δ_∂bar`: conjugation exchanges the types `(p,q)` and `(q,p)`.
  have hconj (c z : ℂ) : (Complex.conjCLE : ℂ →L[ℝ] ℂ) (c • z) =
      (starRingEnd ℂ) c • (Complex.conjCLE : ℂ →L[ℝ] ℂ) z := by simp
  rw [← mapCoeff_conj_mapCoeff_conj (J.typeProjection p q _),
    J.mapCoeff_typeProjection_of_map_smul_conj hconj, mapCoeff_conj_delLaplacian,
    J.typeProjection_delBarLaplacian o hkl hJ,
    ← J.mapCoeff_typeProjection_of_map_smul_conj hconj, ← mapCoeff_conj_delLaplacian,
    mapCoeff_conj_mapCoeff_conj]

variable {J} in
/-- The Dolbeault Laplacian sends forms of type `(p,q)` to forms of type `(p,q)`, for `J`
skew-adjoint for the metric. -/
theorem _root_.TauCeti.SmoothForm.IsOfType.delBarLaplacian
    (o : Manifold.Orientation I M (Fin (2 * n))) (hkl : k + l = 2 * n)
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) {p q : ℕ}
    {α : SmoothForm I M ℂ k} (hα : α.IsOfType J p q) :
    (J.delBarLaplacian o hkl α).IsOfType J p q := by
  rw [SmoothForm.isOfType_iff_typeProjection_eq] at hα ⊢
  exact ⟨hα.1, by rw [J.typeProjection_delBarLaplacian o hkl hJ, hα.2]⟩

variable {J} in
/-- The `∂`-Laplacian sends forms of type `(p,q)` to forms of type `(p,q)`, for `J` skew-adjoint
for the metric. -/
theorem _root_.TauCeti.SmoothForm.IsOfType.delLaplacian
    (o : Manifold.Orientation I M (Fin (2 * n))) (hkl : k + l = 2 * n)
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) {p q : ℕ}
    {α : SmoothForm I M ℂ k} (hα : α.IsOfType J p q) :
    (J.delLaplacian o hkl α).IsOfType J p q := by
  rw [SmoothForm.isOfType_iff_typeProjection_eq] at hα ⊢
  exact ⟨hα.1, by rw [J.typeProjection_delLaplacian o hkl hJ, hα.2]⟩

end Types

/-! ### Leibniz rules and the principal symbol of the Dolbeault Laplacian -/

section Symbol

open scoped RealInnerProductSpace
open _root_.ContinuousAlternatingMap (curryLeftFlipL pairedWedge_apply_eq_sum)

variable {J}

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- At a point, `∂bar f = ½ (⟪u, ·⟫ - i ⟪J u, ·⟫)` for a real function `f` with gradient `u` and
an orthogonal `J`. -/
private theorem delBar_ofReal_apply
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (f : C^∞⟮I, M; ℝ⟯)
    (x : M) (w : TangentSpace I x) :
    (J.delBar (SmoothForm.ofFunction (ContMDiffMap.ofReal f))).val x ![w] =
      (2 : ℂ)⁻¹ *
        (⟪Manifold.mgradient I f x, w⟫ - Complex.I * ⟪J x (Manifold.mgradient I f x), w⟫) := by
  rw [delBar_ofFunction_ofReal_val_apply,
    ContinuousLinearMap.typeProjection_zero_one_ofRealCLM_comp_apply, ← Manifold.inner_mgradient,
    ← Manifold.inner_mgradient, J.inner_apply_left_eq_neg hJ]
  push_cast
  ring

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **The Leibniz rule for `∂bar` and a real function**: for an orthogonal `J`,
`∂bar (f α) = f ∂bar α + ½ (⟪u, ·⟫ - i ⟪J u, ·⟫) ∧ α` at `x`, with `u` the gradient of `f` at
`x`. -/
theorem delBar_funSMulₗ_val_apply
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (f : C^∞⟮I, M; ℝ⟯)
    (α : SmoothForm I M ℂ k) (x : M) :
    (J.delBar (funSMulₗ f α)).val x = f x • (J.delBar α).val x +
      (2 : ℂ)⁻¹ • (complexWedgeCovector k (Manifold.mgradient I f x) (α.val x) -
        Complex.I • complexWedgeCovector k (J x (Manifold.mgradient I f x)) (α.val x)) := by
  ext v
  rw [J.delBar_apply_of_eq_smul (ContMDiffMap.ofReal f) (φ := α) (ψ := funSMulₗ f α)
    (fun y ↦ by rw [coe_funSMulₗ, ContMDiffMap.ofReal_apply, Complex.coe_smul]) x v,
    pairedWedge_apply_eq_sum]
  simp only [ContinuousLinearMap.mul_apply', delBar_ofReal_apply hJ,
    complexWedgeCovector_apply_eq_sum, add_apply, smul_apply, sub_apply, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  rw [add_comm]
  congr 1
  · rw [ContMDiffMap.ofReal_apply, Complex.real_smul]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.real_smul, zsmul_eq_mul, smul_eq_mul]
    push_cast
    ring

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **The Leibniz rule for `∂` and a real function**: for an orthogonal `J`,
`∂ (f α) = f ∂α + ½ (⟪u, ·⟫ + i ⟪J u, ·⟫) ∧ α` at `x`, with `u` the gradient of `f` at `x`. -/
theorem del_funSMulₗ_val_apply
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (f : C^∞⟮I, M; ℝ⟯)
    (α : SmoothForm I M ℂ k) (x : M) :
    (J.del (funSMulₗ f α)).val x = f x • (J.del α).val x +
      (2 : ℂ)⁻¹ • (complexWedgeCovector k (Manifold.mgradient I f x) (α.val x) +
        Complex.I • complexWedgeCovector k (J x (Manifold.mgradient I f x)) (α.val x)) := by
  -- Conjugating the coefficients exchanges `∂` with `∂bar` and commutes with real functions.
  have hd {j : ℕ} (β : SmoothForm I M ℂ j) : J.del β = mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ)
      (J.delBar (mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) β)) := by
    rw [J.mapCoeff_delBar_of_map_smul_conj (fun c z ↦ by simp), mapCoeff_conj_mapCoeff_conj]
  ext v
  rw [hd, hd α, mapCoeff_val_apply, mapCoeff_val_apply, mapCoeff_funSMulₗ,
    delBar_funSMulₗ_val_apply hJ]
  simp [mapCoeff_val_apply, complexWedgeCovector_apply_eq_sum, map_ofNat, mul_add]

/-- **The Leibniz rule for `∂bar*` and a real function**: for an orthogonal `J`,
`∂bar* (f β) = f ∂bar* β - ½ (ι_u + i ι_(J u)) β` at `x`, with `u` the gradient of `f` at `x` and
`ι` the interior product. -/
theorem delBarCodifferential_funSMulₗ_val_apply
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) (f : C^∞⟮I, M; ℝ⟯)
    (β : SmoothForm I M ℂ (k + 1)) (x : M) :
    (J.delBarCodifferential o hkl (funSMulₗ f β)).val x =
      f x • (J.delBarCodifferential o hkl β).val x -
        (2 : ℂ)⁻¹ • (curryLeftFlipL (n := k) (Manifold.mgradient I f x) (β.val x) +
          Complex.I • curryLeftFlipL (n := k) (J x (Manifold.mgradient I f x)) (β.val x)) := by
  have hlk : l + 1 + k = m := by omega
  have := o.fact_finrank_tangentSpace x
  have hm := (o.fact_finrank_tangentSpace x).out
  set u := Manifold.mgradient I f x
  rw [delBarCodifferential_apply J o hkl hlk, delBarCodifferential_apply J o hkl hlk,
    complexHodgeStar_funSMulₗ]
  simp only [SetLike.val_smul, Pi.smul_apply, complexHodgeStar_val_apply,
    del_funSMulₗ_val_apply hJ f]
  simp only [map_add, map_smul, ← Complex.coe_smul]
  set o' := o.orientationAt x
  have key (w : TangentSpace I x) :=
    o'.neg_one_pow_smul_complexFormHodgeStar_complexWedgeCovector_complexFormHodgeStar w
      (hkl.trans hm.symm) (hlk.trans hm.symm) (β.val x)
  linear_combination (norm := module) (2 : ℂ)⁻¹ • key u + ((2 : ℂ)⁻¹ * Complex.I) • key (J x u)

/-- **The Leibniz rule for `∂*` and a real function**: for an orthogonal `J`,
`∂* (f β) = f ∂* β - ½ (ι_u - i ι_(J u)) β` at `x`, with `u` the gradient of `f` at `x` and `ι`
the interior product. -/
theorem delCodifferential_funSMulₗ_val_apply
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) (f : C^∞⟮I, M; ℝ⟯)
    (β : SmoothForm I M ℂ (k + 1)) (x : M) :
    (J.delCodifferential o hkl (funSMulₗ f β)).val x =
      f x • (J.delCodifferential o hkl β).val x -
        (2 : ℂ)⁻¹ • (curryLeftFlipL (n := k) (Manifold.mgradient I f x) (β.val x) -
          Complex.I • curryLeftFlipL (n := k) (J x (Manifold.mgradient I f x)) (β.val x)) := by
  -- Conjugating the coefficients exchanges `∂*` with `∂bar*` and commutes with real functions.
  have hd (γ : SmoothForm I M ℂ (k + 1)) : J.delCodifferential o hkl γ =
      mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ)
        (J.delBarCodifferential o hkl (mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) γ)) := by
    rw [mapCoeff_conj_delBarCodifferential, mapCoeff_conj_mapCoeff_conj]
  ext v
  rw [hd, hd β, mapCoeff_val_apply, mapCoeff_val_apply, mapCoeff_funSMulₗ,
    delBarCodifferential_funSMulₗ_val_apply hJ]
  simp [mapCoeff_val_apply, map_ofNat, sub_eq_add_neg]

variable (J) in
/-- Exterior multiplication by `∂bar f` at `x`, the commutator `[∂bar, f]`, for an orthogonal `J`:
exterior multiplication `TauCeti.complexWedgeLeft` by the `(1,0)`-part `u^(1,0)` of the gradient
`u` of `f` at `x`, read on forms through `TauCeti.complexAlternatingFormEquiv`. -/
private def delBarWedge (f : C^∞⟮I, M; ℝ⟯) (j : ℕ) (x : M) :
    (TangentSpace I x [⋀^Fin j]→L[ℝ] ℂ) →ₗ[ℝ] TangentSpace I x [⋀^Fin (j + 1)]→L[ℝ] ℂ :=
  ((complexAlternatingFormEquiv _ (j + 1)).toLinearMap ∘ₗ
    complexWedgeLeft j ((J.almostComplexStructureAt x).holomorphicPart
      (Manifold.mgradient I f x)) ∘ₗ
    (complexAlternatingFormEquiv _ j).symm.toLinearMap).restrictScalars ℝ

variable (J) in
/-- The commutator `[∂bar*, f]` at `x`, for an orthogonal `J`: minus the contraction
`TauCeti.complexContraction` by the `(1,0)`-part `u^(1,0)` of the gradient `u` of `f` at `x`, read
on forms through `TauCeti.complexAlternatingFormEquiv`. -/
private def delBarContr (f : C^∞⟮I, M; ℝ⟯) (j : ℕ) (x : M) :
    (TangentSpace I x [⋀^Fin (j + 1)]→L[ℝ] ℂ) →ₗ[ℝ] TangentSpace I x [⋀^Fin j]→L[ℝ] ℂ :=
  -((complexAlternatingFormEquiv _ j).toLinearMap ∘ₗ
    complexContraction j ((J.almostComplexStructureAt x).holomorphicPart
      (Manifold.mgradient I f x)) ∘ₗ
    (complexAlternatingFormEquiv _ (j + 1)).symm.toLinearMap).restrictScalars ℝ

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- On forms, wedge with `u^(1,0) = ½ (u - i J u)` is `½ (⟪u, ·⟫ - i ⟪J u, ·⟫) ∧ ·`. -/
private theorem delBarWedge_apply (f : C^∞⟮I, M; ℝ⟯) (j : ℕ) (x : M)
    (α : TangentSpace I x [⋀^Fin j]→L[ℝ] ℂ) :
    delBarWedge J f j x α = (2 : ℂ)⁻¹ • (complexWedgeCovector j (Manifold.mgradient I f x) α -
      Complex.I • complexWedgeCovector j (J x (Manifold.mgradient I f x)) α) := by
  obtain ⟨y, rfl⟩ := (complexAlternatingFormEquiv _ j).surjective α
  simp only [delBarWedge, LinearMap.restrictScalars_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    AlmostComplexStructure.holomorphicPart_apply, almostComplexStructureAt_apply, map_smul,
    map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
    complexWedgeCovector_complexAlternatingFormEquiv]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- On forms, contraction by `u^(1,0) = ½ (u - i J u)` is `½ (ι_u + i ι_(J u))`. -/
private theorem delBarContr_apply (f : C^∞⟮I, M; ℝ⟯) (j : ℕ) (x : M)
    (α : TangentSpace I x [⋀^Fin (j + 1)]→L[ℝ] ℂ) :
    delBarContr J f j x α = -((2 : ℂ)⁻¹ • (curryLeftFlipL (n := j) (Manifold.mgradient I f x) α +
      Complex.I • curryLeftFlipL (n := j) (J x (Manifold.mgradient I f x)) α)) := by
  obtain ⟨y, rfl⟩ := (complexAlternatingFormEquiv _ (j + 1)).surjective α
  simp only [delBarContr, LinearMap.restrictScalars_apply, LinearMap.neg_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    AlmostComplexStructure.holomorphicPart_apply, almostComplexStructureAt_apply, map_smulₛₗ,
    map_sub, LinearMap.smul_apply, LinearMap.add_apply, curryLeftFlipL_complexAlternatingFormEquiv,
    map_inv₀, map_ofNat, Complex.conj_I, neg_smul, sub_neg_eq_add, map_add, RingHom.id_apply]

variable (J) in
/-- The scalar `-h (v^(1,0), u^(1,0)) = -½ (⟪v, u⟫ - i ⟪v, J u⟫)` of the Koszul identities for the
commutators with `∂bar` and `∂bar*`, for the gradients `u` of `f` and `v` of `g` at `x`. -/
private def koszulScalar (f g : C^∞⟮I, M; ℝ⟯) (x : M) : ℂ :=
  -((2 : ℂ)⁻¹ * ((⟪Manifold.mgradient I g x, Manifold.mgradient I f x⟫ : ℂ) -
    Complex.I * ⟪Manifold.mgradient I g x, J x (Manifold.mgradient I f x)⟫))

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The Koszul identity for the commutators with `∂bar` and `∂bar*`:
`[∂bar, f] [∂bar*, g] + [∂bar*, g] [∂bar, f] = -h (v^(1,0), u^(1,0))` in positive degree, for the
gradients `u` of `f` and `v` of `g`, from the anticommutator of wedge and contraction by
`(1,0)`-parts. -/
private theorem delBarWedge_delBarContr_add
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (f g : C^∞⟮I, M; ℝ⟯)
    (j : ℕ) (x : M) (w : TangentSpace I x [⋀^Fin (j + 1)]→L[ℝ] ℂ) :
    delBarWedge J f j x (delBarContr J g j x w) +
        delBarContr J g (j + 1) x (delBarWedge J f (j + 1) x w) =
      koszulScalar J f g x • w := by
  have h := LinearMap.congr_fun
    (AlmostComplexStructure.complexWedgeLeft_comp_complexContraction_add_holomorphicPart
      (J.almostComplexStructureAt x)
      (inner_almostComplexStructureAt_almostComplexStructureAt hJ x) j (Manifold.mgradient I f x)
      (Manifold.mgradient I g x))
    ((complexAlternatingFormEquiv _ (j + 1)).symm w)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    almostComplexStructureAt_apply] at h
  simp only [delBarWedge, delBarContr, LinearMap.restrictScalars_apply, LinearMap.neg_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, map_neg]
  rw [← neg_add, ← map_add, h, map_smul, LinearEquiv.apply_symm_apply]
  exact (neg_smul _ _).symm

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The Koszul identity `[∂bar*, g] [∂bar, f] = -h (v^(1,0), u^(1,0))` on functions. -/
private theorem delBarContr_delBarWedge_zero
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (f g : C^∞⟮I, M; ℝ⟯)
    (x : M) (w : TangentSpace I x [⋀^Fin 0]→L[ℝ] ℂ) :
    delBarContr J g 0 x (delBarWedge J f 0 x w) =
      koszulScalar J f g x • w := by
  have h := LinearMap.congr_fun (complexContraction_comp_complexWedgeLeft_zero
    ((J.almostComplexStructureAt x).holomorphicPart (Manifold.mgradient I f x))
    ((J.almostComplexStructureAt x).holomorphicPart (Manifold.mgradient I g x)))
    ((complexAlternatingFormEquiv _ 0).symm w)
  rw [(J.almostComplexStructureAt x).sesqComplexification_holomorphicPart_holomorphicPart
    (g := innerₗ _) (inner_almostComplexStructureAt_almostComplexStructureAt hJ x)] at h
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, innerₗ_apply_apply,
    almostComplexStructureAt_apply] at h
  simp only [delBarWedge, delBarContr, LinearMap.restrictScalars_apply, LinearMap.neg_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  rw [h, map_smul, LinearEquiv.apply_symm_apply]
  exact (neg_smul _ _).symm

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The Koszul identity `[∂bar, f] [∂bar*, g] = -h (v^(1,0), u^(1,0))` in the top degree, where
exterior multiplication into degree `j + 2` vanishes. -/
private theorem delBarWedge_delBarContr_top
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (f g : C^∞⟮I, M; ℝ⟯)
    {j : ℕ} (x : M) (hj : Module.finrank ℝ (TangentSpace I x) = j + 1)
    (w : TangentSpace I x [⋀^Fin (j + 1)]→L[ℝ] ℂ) :
    delBarWedge J f j x (delBarContr J g j x w) =
      koszulScalar J f g x • w := by
  rw [← delBarWedge_delBarContr_add hJ f g j x w,
    (delBarWedge J f (j + 1) x w).eq_zero_of_finrank_lt
      (by rw [Fintype.card_fin]; omega), _root_.map_zero, add_zero]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The commutator of `∂bar` with a real function is fibrewise, `[∂bar, h] = delBarWedge h`. -/
private theorem delBar_funSMulₗ_val_apply_eq_add_delBarWedge
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (j : ℕ)
    (h : C^∞⟮I, M; ℝ⟯) (a : SmoothForm I M ℂ j) (y : M) :
    (J.delBar.restrictScalars ℝ (funSMulₗ h a)).val y =
      h y • (J.delBar.restrictScalars ℝ a).val y + delBarWedge J h j y (a.val y) := by
  simp [delBar_funSMulₗ_val_apply hJ, delBarWedge_apply]

/-- The commutator of `∂bar*` with a real function is fibrewise, `[∂bar*, h] = delBarContr h`. -/
private theorem delBarCodifferential_funSMulₗ_val_apply_eq_add_delBarContr
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
    (o : Manifold.Orientation I M (Fin m)) (j l' : ℕ) (hjl : j + 1 + l' = m)
    (h : C^∞⟮I, M; ℝ⟯) (b : SmoothForm I M ℂ (j + 1)) (y : M) :
    ((J.delBarCodifferential o hjl).restrictScalars ℝ (funSMulₗ h b)).val y =
      h y • ((J.delBarCodifferential o hjl).restrictScalars ℝ b).val y +
        delBarContr J h j y (b.val y) := by
  simp [delBarCodifferential_funSMulₗ_val_apply hJ, delBarContr_apply, sub_eq_add_neg]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The symmetrized scalar of the Koszul identities is `-⟪u, v⟫`: the imaginary parts cancel. -/
private theorem koszulScalar_add
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (f g : C^∞⟮I, M; ℝ⟯)
    (x : M) :
    koszulScalar J f g x + koszulScalar J g f x =
      -⟪Manifold.mgradient I f x, Manifold.mgradient I g x⟫ := by
  unfold koszulScalar
  have e₁ : ⟪Manifold.mgradient I f x, J x (Manifold.mgradient I g x)⟫ =
      -⟪Manifold.mgradient I g x, J x (Manifold.mgradient I f x)⟫ := by
    rw [real_inner_comm]
    exact J.inner_apply_left_eq_neg hJ x _ _
  rw [e₁, real_inner_comm (Manifold.mgradient I f x)]
  push_cast
  ring

/-- The double commutator `[[Δ_∂bar, f], g]` strictly between degree `0` and the top degree, where
`Δ_∂bar = ∂bar* ∂bar + ∂bar ∂bar*` and both Koszul identities contribute. -/
private theorem lie_lie_delBarLaplacian_funSMulₗ_val_add_one_add_one
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + (l + 1) = m) (f g : C^∞⟮I, M; ℝ⟯)
    (α : SmoothForm I M ℂ (k + 1)) (x : M) :
    (⁅⁅(J.delBarLaplacian o hkl).restrictScalars ℝ, funSMulₗ (F := ℂ) (k := k + 1) f⁆,
        funSMulₗ g⁆ α).val x = (koszulScalar J f g x + koszulScalar J g f x) • α.val x := by
  have hP := delBar_funSMulₗ_val_apply_eq_add_delBarWedge hJ
  have hQ := delBarCodifferential_funSMulₗ_val_apply_eq_add_delBarContr hJ o
  have h : k + 1 + 1 + l = m := by omega
  have hL : (J.delBarLaplacian o hkl).restrictScalars ℝ =
      (J.delBarCodifferential o h).restrictScalars ℝ ∘ₗ J.delBar.restrictScalars ℝ +
        J.delBar.restrictScalars ℝ ∘ₗ (J.delBarCodifferential o hkl).restrictScalars ℝ :=
    LinearMap.ext (J.delBarLaplacian_add_one_add_one o hkl h)
  have hadd := (LieRing.ofAssociativeRing (A := Module.End ℝ (SmoothForm I M ℂ (k + 1)))).add_lie
  rw [hL, hadd, hadd]
  simp only [LinearMap.add_apply, Submodule.coe_add, Pi.add_apply,
    SmoothForm.lie_lie_comp_funSMulₗ_apply _ _ (fun f ↦ delBarWedge J f (k + 1))
      (fun f ↦ delBarContr J f (k + 1)) (hP (k + 1)) (hQ (k + 1) l h),
    SmoothForm.lie_lie_comp_funSMulₗ_apply _ _ (fun f ↦ delBarContr J f k)
      (fun f ↦ delBarWedge J f k) (hQ k (l + 1) hkl) (hP k)]
  linear_combination (norm := module) delBarWedge_delBarContr_add hJ f g k x (α.val x) +
    delBarWedge_delBarContr_add hJ g f k x (α.val x)

/-- **The principal symbol of the Dolbeault Laplacian**, polarized: for an orthogonal almost
complex structure `J` and smooth real functions `f` and `g`, the double commutator of
`Δ_∂bar = ∂bar* ∂bar + ∂bar ∂bar*` with multiplication by `f` and `g` is multiplication by
`-⟪grad f, grad g⟫`, `[[Δ_∂bar, f], g] α = -⟪df, dg⟫ α`. This is half the double commutator
`-2 ⟪df, dg⟫` of the Hodge Laplacian (`TauCeti.SmoothForm.coe_lie_lie_hodgeLaplacian_funSMulₗ`). -/
theorem coe_lie_lie_delBarLaplacian_funSMulₗ
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (f g : C^∞⟮I, M; ℝ⟯)
    (α : SmoothForm I M ℂ k) :
    (⁅⁅(J.delBarLaplacian o hkl).restrictScalars ℝ, funSMulₗ (F := ℂ) (k := k) f⁆,
        funSMulₗ g⁆ α : RoughForm I M ℂ k) =
      fun x ↦ (-⟪Manifold.mgradient I f x, Manifold.mgradient I g x⟫) • α.val x := by
  funext x
  have hm := (o.fact_finrank_tangentSpace x).out
  have hS := koszulScalar_add hJ f g x
  have hP := delBar_funSMulₗ_val_apply_eq_add_delBarWedge hJ
  have hQ := delBarCodifferential_funSMulₗ_val_apply_eq_add_delBarContr hJ o
  rcases k with _ | k <;> rcases l with _ | l
  · -- On a zero-dimensional manifold both sides vanish.
    have : Subsingleton (TangentSpace I x) := Module.finrank_zero_iff.1 (hm.trans (by omega))
    have hL : (J.delBarLaplacian o hkl).restrictScalars ℝ = 0 :=
      LinearMap.ext (J.delBarLaplacian_zero_zero o hkl)
    rw [hL, Subsingleton.elim (Manifold.mgradient I f x) 0]
    simp [Ring.lie_def]
  · -- On functions `Δ_∂bar = ∂bar* ∂bar`.
    have h : 0 + 1 + l = m := by omega
    have hL : (J.delBarLaplacian o hkl).restrictScalars ℝ =
        (J.delBarCodifferential o h).restrictScalars ℝ ∘ₗ J.delBar.restrictScalars ℝ :=
      LinearMap.ext (J.delBarLaplacian_zero_add_one o hkl h)
    rw [hL, SmoothForm.lie_lie_comp_funSMulₗ_apply _ _ (fun f ↦ delBarWedge J f 0)
      (fun f ↦ delBarContr J f 0) (hP 0) (hQ 0 l h)]
    linear_combination (norm := module) delBarContr_delBarWedge_zero hJ f g x (α.val x) +
      delBarContr_delBarWedge_zero hJ g f x (α.val x) + hS • α.val x
  · -- In the top degree `Δ_∂bar = ∂bar ∂bar*`.
    have hL : (J.delBarLaplacian o hkl).restrictScalars ℝ =
        J.delBar.restrictScalars ℝ ∘ₗ (J.delBarCodifferential o hkl).restrictScalars ℝ :=
      LinearMap.ext (J.delBarLaplacian_add_one_zero o hkl)
    rw [hL, SmoothForm.lie_lie_comp_funSMulₗ_apply _ _ (fun f ↦ delBarContr J f k)
      (fun f ↦ delBarWedge J f k) (hQ k 0 hkl) (hP k)]
    linear_combination (norm := module)
      delBarWedge_delBarContr_top hJ f g x (by omega) (α.val x) +
        delBarWedge_delBarContr_top hJ g f x (by omega) (α.val x) + hS • α.val x
  · -- In between, `Δ_∂bar = ∂bar* ∂bar + ∂bar ∂bar*`.
    linear_combination (norm := module)
      lie_lie_delBarLaplacian_funSMulₗ_val_add_one_add_one hJ o hkl f g α x + hS • α.val x

/-- **The principal symbol of the Dolbeault Laplacian**: for an orthogonal almost complex structure
`J` and a smooth real function `f`, `[[Δ_∂bar, f], f] α = -|df|² α`. With the normalization
`σ(P)(df) = ½ [[P, f], f]` of second-order principal symbols, the symbol of `Δ_∂bar` at `df_x` is
`-½ |df_x|² Id`, that is `½ |ξ|² Id` at `ξ = df_x` in the Fourier convention `σ(∂ⱼ) = i ξⱼ`: half
the symbol of the Hodge Laplacian
(`TauCeti.SmoothForm.coe_lie_lie_hodgeLaplacian_funSMulₗ_self`). -/
theorem coe_lie_lie_delBarLaplacian_funSMulₗ_self
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (f : C^∞⟮I, M; ℝ⟯)
    (α : SmoothForm I M ℂ k) :
    (⁅⁅(J.delBarLaplacian o hkl).restrictScalars ℝ, funSMulₗ (F := ℂ) (k := k) f⁆,
        funSMulₗ f⁆ α : RoughForm I M ℂ k) =
      fun x ↦ (-‖Manifold.mgradient I f x‖ ^ 2) • α.val x := by
  simp only [coe_lie_lie_delBarLaplacian_funSMulₗ hJ, real_inner_self_eq_norm_sq]

/-- **The principal symbol of the Laplacian `Δ_∂`**, polarized: for an orthogonal almost complex
structure `J` and smooth real functions `f` and `g`, `[[Δ_∂, f], g] α = -⟪df, dg⟫ α`, the same
double commutator as that of `Δ_∂bar`
(`TauCeti.SmoothAlmostComplexStructure.coe_lie_lie_delBarLaplacian_funSMulₗ`). -/
theorem coe_lie_lie_delLaplacian_funSMulₗ
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (f g : C^∞⟮I, M; ℝ⟯)
    (α : SmoothForm I M ℂ k) :
    (⁅⁅(J.delLaplacian o hkl).restrictScalars ℝ, funSMulₗ (F := ℂ) (k := k) f⁆,
        funSMulₗ g⁆ α : RoughForm I M ℂ k) =
      fun x ↦ (-⟪Manifold.mgradient I f x, Manifold.mgradient I g x⟫) • α.val x := by
  -- Conjugation of the coefficients commutes with multiplication by real functions and exchanges
  -- `Δ_∂` with `Δ_∂bar`.
  set C := mapCoeff (I := I) (M := M) (k := k) (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hC (β : SmoothForm I M ℂ k) : C (C β) = β := mapCoeff_conj_mapCoeff_conj β
  have hΔ (β : SmoothForm I M ℂ k) :
      J.delLaplacian o hkl β = C (J.delBarLaplacian o hkl (C β)) := by
    rw [mapCoeff_conj_delBarLaplacian, hC]
  have hCF (h : C^∞⟮I, M; ℝ⟯) (β : SmoothForm I M ℂ k) : funSMulₗ h (C β) = C (funSMulₗ h β) :=
    (mapCoeff_funSMulₗ _ h β).symm
  have key : ⁅⁅(J.delLaplacian o hkl).restrictScalars ℝ, funSMulₗ (F := ℂ) (k := k) f⁆,
      funSMulₗ g⁆ α = C (⁅⁅(J.delBarLaplacian o hkl).restrictScalars ℝ,
        funSMulₗ (F := ℂ) (k := k) f⁆, funSMulₗ g⁆ (C α)) := by
    simp only [Ring.lie_def, mul_apply_eq_comp, LinearMap.sub_apply,
      LinearMap.restrictScalars_apply, hΔ, hCF, map_sub]
  funext x
  have h := congrFun (coe_lie_lie_delBarLaplacian_funSMulₗ hJ o hkl f g (C α)) x
  ext v
  rw [key, coe_mapCoeff, RoughForm.mapCoeff_apply, h]
  simp [C, mapCoeff_val_apply]

/-- **The principal symbol of the Laplacian `Δ_∂`**: for an orthogonal almost complex structure `J`
and a smooth real function `f`, `[[Δ_∂, f], f] α = -|df|² α`, the same as for `Δ_∂bar`
(`TauCeti.SmoothAlmostComplexStructure.coe_lie_lie_delBarLaplacian_funSMulₗ_self`). -/
theorem coe_lie_lie_delLaplacian_funSMulₗ_self
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (f : C^∞⟮I, M; ℝ⟯)
    (α : SmoothForm I M ℂ k) :
    (⁅⁅(J.delLaplacian o hkl).restrictScalars ℝ, funSMulₗ (F := ℂ) (k := k) f⁆,
        funSMulₗ f⁆ α : RoughForm I M ℂ k) =
      fun x ↦ (-‖Manifold.mgradient I f x‖ ^ 2) • α.val x := by
  simp only [coe_lie_lie_delLaplacian_funSMulₗ hJ, real_inner_self_eq_norm_sq]

end Symbol


end SmoothAlmostComplexStructure

end TauCeti
