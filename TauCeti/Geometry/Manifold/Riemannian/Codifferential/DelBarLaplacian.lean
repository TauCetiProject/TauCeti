/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Dolbeault
public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Symbol
public import Mathlib.Algebra.Lie.OfAssociative
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Uncurry
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Leibniz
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

`∂bar (f α) = f ∂bar α + ½ (ε_u - i ε_(J u)) α`, `∂ (f α) = f ∂α + ½ (ε_u + i ε_(J u)) α`, and
`∂bar* (f β) = f ∂bar* β - ½ (ι_u + i ι_(J u)) β`.

The anticommutation relation `ι_v ε_u + ε_u ι_v = ⟪v, u⟫` then gives the double commutator
`[[Δ_∂bar, f], g] = -⟪df, dg⟫`, in particular `[[Δ_∂bar, f], f] = -|df|²`. With the normalization
`σ(P)(df) = ½ [[P, f], f]` of second-order principal symbols, this says that the principal symbol of
`Δ_∂bar` is `½ |ξ|² Id`, half that of the Hodge Laplacian
(`TauCeti.SmoothForm.coe_lie_lie_hodgeLaplacian_funSMulₗ`); the same holds for `Δ_∂`. The symbol is
real, scalar and positive, so `Δ_∂bar` is elliptic. No integrability of `J` is needed.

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
* `TauCeti.SmoothAlmostComplexStructure.delBar_funSMulₗ_val`,
  `TauCeti.SmoothAlmostComplexStructure.del_funSMulₗ_val`,
  `TauCeti.SmoothAlmostComplexStructure.delBarCodifferential_funSMulₗ_val`: the Leibniz rules for
  `∂bar`, `∂` and `∂bar*` with a real function, for an orthogonal `J`.
* `TauCeti.SmoothAlmostComplexStructure.coe_lie_lie_delBarLaplacian_funSMulₗ`,
  `TauCeti.SmoothAlmostComplexStructure.coe_lie_lie_delBarLaplacian_funSMulₗ_self`,
  `TauCeti.SmoothAlmostComplexStructure.coe_lie_lie_delLaplacian_funSMulₗ`: the principal symbols,
  `[[Δ_∂bar, f], g] = -⟪df, dg⟫`, `[[Δ_∂bar, f], f] = -|df|²` and `[[Δ_∂, f], g] = -⟪df, dg⟫`.
* `TauCeti.SmoothAlmostComplexStructure.delBarLaplacian_delBar_of_nijenhuis_eq_zero`,
  `TauCeti.SmoothAlmostComplexStructure.delBarLaplacian_delBarCodifferential_of_nijenhuis_eq_zero`,
  and their `Δ_∂` counterparts: on a complex manifold the Dolbeault Laplacian commutes with
  `∂bar` and `∂bar*`.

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

/-! ### Leibniz rules and the principal symbol of the Dolbeault Laplacian -/

section Symbol

open scoped RealInnerProductSpace
open _root_.ContinuousAlternatingMap (curryLeftFlipL pairedWedge_mul_apply_eq_sum)

variable {J}

omit [FiniteDimensional ℝ E] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- For an orthogonal `J`, `⟪J u, w⟫ = -⟪u, J w⟫`. -/
private theorem inner_apply_left_eq_neg
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (x : M)
    (u w : TangentSpace I x) : ⟪J x u, w⟫ = -⟪u, J x w⟫ := by
  rw [J.inner_apply_left_eq_neg_swap hJ, real_inner_comm u]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- At a point, `∂bar f = ½ (⟪u, ·⟫ - i ⟪J u, ·⟫)` for a real function `f` with gradient `u` and
an orthogonal `J`. -/
private theorem delBar_ofReal_apply
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (f : C^∞⟮I, M; ℝ⟯)
    (x : M) (w : TangentSpace I x) :
    (J.delBar (SmoothForm.ofFunction (ContMDiffMap.ofReal f))).val x ![w] =
      (2 : ℂ)⁻¹ *
        (⟪Manifold.mgradient I f x, w⟫ - Complex.I * ⟪J x (Manifold.mgradient I f x), w⟫) := by
  have h : ⇑(ContMDiffMap.ofReal f) = Complex.ofRealCLM ∘ f :=
    funext (ContMDiffMap.ofReal_apply _)
  have hf := (f.contMDiff.mdifferentiable (by simp)).mdifferentiableAt (x := x)
  rw [delBar_apply_apply, SmoothForm.ofFunction_apply_zero, h,
    Complex.ofRealCLM.mvfderiv_comp_apply hf, Complex.ofRealCLM.mvfderiv_comp_apply hf,
    ← Manifold.inner_mgradient, ← Manifold.inner_mgradient, inner_apply_left_eq_neg hJ]
  simp only [Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_neg]
  ring

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- At a point, `∂f = ½ (⟪u, ·⟫ + i ⟪J u, ·⟫)` for a real function `f` with gradient `u` and an
orthogonal `J`. -/
private theorem del_ofReal_apply
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (f : C^∞⟮I, M; ℝ⟯)
    (x : M) (w : TangentSpace I x) :
    (J.del (SmoothForm.ofFunction (ContMDiffMap.ofReal f))).val x ![w] =
      (2 : ℂ)⁻¹ *
        (⟪Manifold.mgradient I f x, w⟫ + Complex.I * ⟪J x (Manifold.mgradient I f x), w⟫) := by
  have h : ⇑(ContMDiffMap.ofReal f) = Complex.ofRealCLM ∘ f :=
    funext (ContMDiffMap.ofReal_apply _)
  have hf := (f.contMDiff.mdifferentiable (by simp)).mdifferentiableAt (x := x)
  rw [del_apply_apply, SmoothForm.ofFunction_apply_zero, h,
    Complex.ofRealCLM.mvfderiv_comp_apply hf, Complex.ofRealCLM.mvfderiv_comp_apply hf,
    ← Manifold.inner_mgradient, ← Manifold.inner_mgradient, inner_apply_left_eq_neg hJ]
  simp only [Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_neg]
  ring

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The Leibniz rule for `∂bar` and a real function, for any form `ψ = f φ`. -/
private theorem delBar_val_of_eq_smul
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (f : C^∞⟮I, M; ℝ⟯)
    {φ ψ : SmoothForm I M ℂ k} (h : ∀ y, ψ.val y = f y • φ.val y) (x : M) :
    (J.delBar ψ).val x = f x • (J.delBar φ).val x +
      (2 : ℂ)⁻¹ • (complexWedgeCovector k (Manifold.mgradient I f x) (φ.val x) -
        Complex.I • complexWedgeCovector k (J x (Manifold.mgradient I f x)) (φ.val x)) := by
  ext v
  rw [J.delBar_apply_of_eq_smul (ContMDiffMap.ofReal f) (φ := φ) (ψ := ψ)
    (fun y ↦ by rw [h, ContMDiffMap.ofReal_apply, Complex.coe_smul]) x v,
    pairedWedge_mul_apply_eq_sum (A := ℂ)]
  simp only [delBar_ofReal_apply hJ, complexWedgeCovector_apply_eq_sum, add_apply, smul_apply,
    sub_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]
  rw [add_comm]
  congr 1
  · rw [ContMDiffMap.ofReal_apply, Complex.real_smul]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.real_smul, zsmul_eq_mul, smul_eq_mul]
    push_cast
    ring

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The Leibniz rule for `∂` and a real function, for any form `ψ = f φ`. -/
private theorem del_val_of_eq_smul
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (f : C^∞⟮I, M; ℝ⟯)
    {φ ψ : SmoothForm I M ℂ k} (h : ∀ y, ψ.val y = f y • φ.val y) (x : M) :
    (J.del ψ).val x = f x • (J.del φ).val x +
      (2 : ℂ)⁻¹ • (complexWedgeCovector k (Manifold.mgradient I f x) (φ.val x) +
        Complex.I • complexWedgeCovector k (J x (Manifold.mgradient I f x)) (φ.val x)) := by
  ext v
  rw [J.del_apply_of_eq_smul (ContMDiffMap.ofReal f) (φ := φ) (ψ := ψ)
    (fun y ↦ by rw [h, ContMDiffMap.ofReal_apply, Complex.coe_smul]) x v,
    pairedWedge_mul_apply_eq_sum (A := ℂ)]
  simp only [del_ofReal_apply hJ, complexWedgeCovector_apply_eq_sum, add_apply, smul_apply,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · rw [ContMDiffMap.ofReal_apply, Complex.real_smul]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.real_smul, zsmul_eq_mul, smul_eq_mul]
    push_cast
    ring

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **The Leibniz rule for `∂bar` and a real function**: for an orthogonal `J`,
`∂bar (f α) = f ∂bar α + ½ (⟪u, ·⟫ - i ⟪J u, ·⟫) ∧ α` at `x`, with `u` the gradient of `f` at
`x`. -/
theorem delBar_funSMulₗ_val
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (f : C^∞⟮I, M; ℝ⟯)
    (α : SmoothForm I M ℂ k) (x : M) :
    (J.delBar (funSMulₗ f α)).val x = f x • (J.delBar α).val x +
      (2 : ℂ)⁻¹ • (complexWedgeCovector k (Manifold.mgradient I f x) (α.val x) -
        Complex.I • complexWedgeCovector k (J x (Manifold.mgradient I f x)) (α.val x)) :=
  delBar_val_of_eq_smul hJ f (fun y ↦ congrFun (coe_funSMulₗ f α) y) x

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **The Leibniz rule for `∂` and a real function**: for an orthogonal `J`,
`∂ (f α) = f ∂α + ½ (⟪u, ·⟫ + i ⟪J u, ·⟫) ∧ α` at `x`, with `u` the gradient of `f` at `x`. -/
theorem del_funSMulₗ_val
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (f : C^∞⟮I, M; ℝ⟯)
    (α : SmoothForm I M ℂ k) (x : M) :
    (J.del (funSMulₗ f α)).val x = f x • (J.del α).val x +
      (2 : ℂ)⁻¹ • (complexWedgeCovector k (Manifold.mgradient I f x) (α.val x) +
        Complex.I • complexWedgeCovector k (J x (Manifold.mgradient I f x)) (α.val x)) :=
  del_val_of_eq_smul hJ f (fun y ↦ congrFun (coe_funSMulₗ f α) y) x

/-- **The Leibniz rule for `∂bar*` and a real function**: for an orthogonal `J`,
`∂bar* (f β) = f ∂bar* β - ½ (ι_u + i ι_(J u)) β` at `x`, with `u` the gradient of `f` at `x` and
`ι` the interior product. -/
theorem delBarCodifferential_funSMulₗ_val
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
  simp only [SetLike.val_smul, Pi.smul_apply, complexHodgeStar_val_apply, del_funSMulₗ_val hJ f]
  simp only [map_add, map_smul, ← Complex.coe_smul]
  set o' := o.orientationAt x
  have key (w : TangentSpace I x) :=
    o'.neg_one_pow_smul_complexFormHodgeStar_complexWedgeCovector_complexFormHodgeStar w
      (hkl.trans hm.symm) (hlk.trans hm.symm) (β.val x)
  linear_combination (norm := module) (2 : ℂ)⁻¹ • key u + ((2 : ℂ)⁻¹ * Complex.I) • key (J x u)

variable (J) in
/-- Exterior multiplication by `∂bar f` at `x`, the commutator `[∂bar, f]`, for an orthogonal `J`:
`½ (⟪u, ·⟫ - i ⟪J u, ·⟫) ∧ ·` with `u` the gradient of `f` at `x`. -/
private def delBarWedge (f : C^∞⟮I, M; ℝ⟯) (j : ℕ) (x : M) :
    (TangentSpace I x [⋀^Fin j]→L[ℝ] ℂ) →ₗ[ℝ] TangentSpace I x [⋀^Fin (j + 1)]→L[ℝ] ℂ :=
  ((2 : ℂ)⁻¹ • (complexWedgeCovector j (Manifold.mgradient I f x) -
    Complex.I • complexWedgeCovector j (J x (Manifold.mgradient I f x)))).restrictScalars ℝ

variable (J) in
/-- The commutator `[∂bar*, f]` at `x`, for an orthogonal `J`: `-½ (ι_u + i ι_(J u))` with `u` the
gradient of `f` at `x`. -/
private def delBarContr (f : C^∞⟮I, M; ℝ⟯) (j : ℕ) (x : M) :
    (TangentSpace I x [⋀^Fin (j + 1)]→L[ℝ] ℂ) →ₗ[ℝ] TangentSpace I x [⋀^Fin j]→L[ℝ] ℂ :=
  -((2 : ℂ)⁻¹ • ((curryLeftFlipL (𝕜 := ℝ) (F := ℂ) (n := j)
    (Manifold.mgradient I f x)).toLinearMap +
      Complex.I • (curryLeftFlipL (𝕜 := ℝ) (F := ℂ) (n := j)
        (J x (Manifold.mgradient I f x))).toLinearMap))

variable (J) in
/-- The scalar `-½ ⟪u, v⟫ + ½ i ⟪v, J u⟫` of the Koszul identities for the commutators with `∂bar`
and `∂bar*`, for the gradients `u` of `f` and `v` of `g` at `x`. -/
private def koszulScalar (f g : C^∞⟮I, M; ℝ⟯) (x : M) : ℂ :=
  -(2 : ℂ)⁻¹ * ⟪Manifold.mgradient I f x, Manifold.mgradient I g x⟫ +
    (2 : ℂ)⁻¹ * Complex.I * ⟪Manifold.mgradient I g x, J x (Manifold.mgradient I f x)⟫

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The interior product of complex-valued forms is complex linear. -/
private theorem curryLeftFlipL_complex_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : V) {j : ℕ} (c : ℂ) (w : V [⋀^Fin (j + 1)]→L[ℝ] ℂ) :
    curryLeftFlipL (n := j) u (c • w) = c • curryLeftFlipL (n := j) u w := by
  ext v
  simp

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The Koszul identity for the commutators with `∂bar` and `∂bar*`:
`[∂bar, f] [∂bar*, g] + [∂bar*, g] [∂bar, f] = -½ ⟪u, v⟫ + ½ i ⟪v, J u⟫` in positive degree,
for the gradients `u` of `f` and `v` of `g`. -/
private theorem delBarWedge_delBarContr_add
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (f g : C^∞⟮I, M; ℝ⟯)
    (j : ℕ) (x : M) (w : TangentSpace I x [⋀^Fin (j + 1)]→L[ℝ] ℂ) :
    delBarWedge J f j x (delBarContr J g j x w) +
        delBarContr J g (j + 1) x (delBarWedge J f (j + 1) x w) =
      koszulScalar J f g x • w := by
  simp only [delBarWedge, delBarContr, koszulScalar, LinearMap.restrictScalars_apply,
    LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply, map_add,
    map_sub, map_smul, map_neg, curryLeftFlipL_complex_smul, ContinuousLinearMap.coe_coe]
  set u := Manifold.mgradient I f x
  set v := Manifold.mgradient I g x
  have h₁ := curryLeftFlipL_complexWedgeCovector_add v u w
  have h₂ := curryLeftFlipL_complexWedgeCovector_add (J x v) u w
  have h₃ := curryLeftFlipL_complexWedgeCovector_add v (J x u) w
  have h₄ := curryLeftFlipL_complexWedgeCovector_add (J x v) (J x u) w
  have e₁ : ⟪J x v, J x u⟫ = ⟪u, v⟫ := (hJ x v u).trans (real_inner_comm _ _)
  have e₂ : ⟪J x v, u⟫ = -⟪v, J x u⟫ := inner_apply_left_eq_neg hJ x v u
  have e₃ : ⟪v, u⟫ = ⟪u, v⟫ := real_inner_comm _ _
  rw [e₁] at h₄
  rw [e₂] at h₂
  rw [e₃] at h₁
  beta_reduce at h₁ h₂ h₃ h₄ ⊢
  linear_combination (norm := skip) (-(4 : ℂ)⁻¹) • h₁ + (-(4 : ℂ)⁻¹ * Complex.I) • h₂ +
    ((4 : ℂ)⁻¹ * Complex.I) • h₃ + (-(4 : ℂ)⁻¹) • h₄
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq, Complex.coe_algebraMap] <;> ring

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The Koszul identity `[∂bar*, g] [∂bar, f] = -½ ⟪u, v⟫ + ½ i ⟪v, J u⟫` on functions. -/
private theorem delBarContr_delBarWedge_zero
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (f g : C^∞⟮I, M; ℝ⟯)
    (x : M) (w : TangentSpace I x [⋀^Fin 0]→L[ℝ] ℂ) :
    delBarContr J g 0 x (delBarWedge J f 0 x w) =
      koszulScalar J f g x • w := by
  simp only [delBarWedge, delBarContr, koszulScalar, LinearMap.restrictScalars_apply,
    LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply, map_sub,
    curryLeftFlipL_complex_smul, ContinuousLinearMap.coe_coe]
  set u := Manifold.mgradient I f x
  set v := Manifold.mgradient I g x
  have h₁ := curryLeftFlipL_complexWedgeCovector_zero v u w
  have h₂ := curryLeftFlipL_complexWedgeCovector_zero (J x v) u w
  have h₃ := curryLeftFlipL_complexWedgeCovector_zero v (J x u) w
  have h₄ := curryLeftFlipL_complexWedgeCovector_zero (J x v) (J x u) w
  rw [(hJ x v u).trans (real_inner_comm _ _)] at h₄
  rw [inner_apply_left_eq_neg hJ x v u] at h₂
  rw [real_inner_comm] at h₁
  beta_reduce at h₁ h₂ h₃ h₄ ⊢
  linear_combination (norm := skip) (-(4 : ℂ)⁻¹) • h₁ + (-(4 : ℂ)⁻¹ * Complex.I) • h₂ +
    ((4 : ℂ)⁻¹ * Complex.I) • h₃ + (-(4 : ℂ)⁻¹) • h₄
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq, Complex.coe_algebraMap] <;> ring

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The Koszul identity `[∂bar, f] [∂bar*, g] = -½ ⟪u, v⟫ + ½ i ⟪v, J u⟫` in the top degree, where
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
private theorem delBar_funSMulₗ_val_eq_add_delBarWedge
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫) (j : ℕ)
    (h : C^∞⟮I, M; ℝ⟯) (a : SmoothForm I M ℂ j) (y : M) :
    (J.delBar.restrictScalars ℝ (funSMulₗ h a)).val y =
      h y • (J.delBar.restrictScalars ℝ a).val y + delBarWedge J h j y (a.val y) := by
  simp [delBar_funSMulₗ_val hJ, delBarWedge]

/-- The commutator of `∂bar*` with a real function is fibrewise, `[∂bar*, h] = delBarContr h`. -/
private theorem delBarCodifferential_funSMulₗ_val_eq_add_delBarContr
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
    (o : Manifold.Orientation I M (Fin m)) (j l' : ℕ) (hjl : j + 1 + l' = m)
    (h : C^∞⟮I, M; ℝ⟯) (b : SmoothForm I M ℂ (j + 1)) (y : M) :
    ((J.delBarCodifferential o hjl).restrictScalars ℝ (funSMulₗ h b)).val y =
      h y • ((J.delBarCodifferential o hjl).restrictScalars ℝ b).val y +
        delBarContr J h j y (b.val y) := by
  simp [delBarCodifferential_funSMulₗ_val hJ, delBarContr, sub_eq_add_neg]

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
    exact inner_apply_left_eq_neg hJ x _ _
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
  have hP := delBar_funSMulₗ_val_eq_add_delBarWedge hJ
  have hQ := delBarCodifferential_funSMulₗ_val_eq_add_delBarContr hJ o
  have h : k + 1 + 1 + l = m := by omega
  have hL : (J.delBarLaplacian o hkl).restrictScalars ℝ =
      (J.delBarCodifferential o h).restrictScalars ℝ ∘ₗ J.delBar.restrictScalars ℝ +
        J.delBar.restrictScalars ℝ ∘ₗ (J.delBarCodifferential o hkl).restrictScalars ℝ :=
    LinearMap.ext (J.delBarLaplacian_add_one_add_one o hkl h)
  -- The ring commutator is additive in its first argument.
  have hadd (a b c d : Module.End ℝ (SmoothForm I M ℂ (k + 1))) :
      ⁅⁅a + b, c⁆, d⁆ = ⁅⁅a, c⁆, d⁆ + ⁅⁅b, c⁆, d⁆ := by
    simp only [Ring.lie_def, add_mul, mul_add, sub_mul, mul_sub]
    abel
  rw [hL, hadd]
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
  have hP := delBar_funSMulₗ_val_eq_add_delBarWedge hJ
  have hQ := delBarCodifferential_funSMulₗ_val_eq_add_delBarContr hJ o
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
structure `J` and smooth real functions `f` and `g`, `[[Δ_∂, f], g] α = -⟪df, dg⟫ α`. Conjugation of
the coefficients commutes with multiplication by real functions and exchanges `Δ_∂` with
`Δ_∂bar` (`TauCeti.SmoothAlmostComplexStructure.mapCoeff_conj_delLaplacian`). -/
theorem coe_lie_lie_delLaplacian_funSMulₗ
    (hJ : ∀ (x : M) (u w : TangentSpace I x), ⟪J x u, J x w⟫ = ⟪u, w⟫)
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (f g : C^∞⟮I, M; ℝ⟯)
    (α : SmoothForm I M ℂ k) :
    (⁅⁅(J.delLaplacian o hkl).restrictScalars ℝ, funSMulₗ (F := ℂ) (k := k) f⁆,
        funSMulₗ g⁆ α : RoughForm I M ℂ k) =
      fun x ↦ (-⟪Manifold.mgradient I f x, Manifold.mgradient I g x⟫) • α.val x := by
  set C := mapCoeff (I := I) (M := M) (k := k) (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hC (β : SmoothForm I M ℂ k) : C (C β) = β := mapCoeff_conj_mapCoeff_conj β
  have hΔ (β : SmoothForm I M ℂ k) :
      J.delLaplacian o hkl β = C (J.delBarLaplacian o hkl (C β)) := by
    rw [mapCoeff_conj_delBarLaplacian, hC]
  have hCF (h : C^∞⟮I, M; ℝ⟯) (β : SmoothForm I M ℂ k) : funSMulₗ h (C β) = C (funSMulₗ h β) :=
    Subtype.ext <| funext fun y ↦ by
      ext v
      simp [C, coe_funSMulₗ, mapCoeff_val_apply]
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

end Symbol


end SmoothAlmostComplexStructure

end TauCeti
