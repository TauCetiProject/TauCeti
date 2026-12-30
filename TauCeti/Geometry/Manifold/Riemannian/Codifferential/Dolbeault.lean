/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Complex
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic
import TauCeti.Algebra.Ring.NegOnePow
import TauCeti.Algebra.Ring.Parity
import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType.Vanishing
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# The type components `∂*` and `∂bar*` of the codifferential

Let `M` be an oriented Riemannian manifold of dimension `m = k + 1 + l` with a smooth metric and a
smooth almost complex structure `J`, and let `⋆` be the complex-linear Hodge star of complex-valued
forms. The codifferential of complex-valued forms is `d* = (-1) ^ (m (k + 2) + 1) ⋆ d ⋆`
(`TauCeti.SmoothForm.complexCodifferential_apply`). Replacing `d` by `∂bar` and by `∂` defines

* `∂* = (-1) ^ (m (k + 2) + 1) ⋆ ∂bar ⋆`
  (`TauCeti.SmoothAlmostComplexStructure.delCodifferential`), and
* `∂bar* = (-1) ^ (m (k + 2) + 1) ⋆ ∂ ⋆`
  (`TauCeti.SmoothAlmostComplexStructure.delBarCodifferential`).

A nonempty manifold with an almost complex structure has even dimension `m = 2 n`, so the sign is
`-1` and these are Demailly's formulas `∂* = -⋆ ∂bar ⋆` and `∂bar* = -⋆ ∂ ⋆`, with `⋆` the
complex-linear star, of type `(n - q, n - p)` on forms of type `(p,q)` (Demailly, Chapter VI,
(5.2)–(5.3); `TauCeti.SmoothAlmostComplexStructure.delCodifferential_apply_eq_neg` and
`TauCeti.SmoothAlmostComplexStructure.delBarCodifferential_apply_eq_neg`). On a Hermitian manifold
they are the formal adjoints of `∂` and `∂bar`. This file does not integrate: it identifies both
operators as type components of the codifferential, which is the formal adjoint of `d`. The
adjointness for `∂bar` is `TauCeti.SmoothAlmostComplexStructure.integral_inner_delBarSection`.

When `J` is skew-adjoint for the metric at every point, as an orthogonal almost complex structure
is, the Hodge star preserves the difference `p - q` of the types
(`TauCeti.SmoothForm.isOfType_complexHodgeStar_iff`), so `⋆ ∂ ⋆` lowers the type `(p, q + 1)` to
`(p, q)` and `⋆ ∂bar ⋆` lowers `(p + 1, q)` to `(p, q)`. More precisely, on a form `β` of type
`(p, q + 1)` the operator `∂bar*` is the type-`(p,q)` component of `d*β`, and on a form of type
`(p + 1, q)` the operator `∂*` is the type-`(p,q)` component of `d*β`. This holds on every almost
complex manifold: the star intertwines the type projections
(`TauCeti.SmoothForm.typeProjection_complexHodgeStar`), and `∂` is a type component of `d`. On a
complex manifold, where `d = ∂ + ∂bar`, the codifferential splits as `d* = ∂* + ∂bar*`, and
`∂* ∂* = 0`, `∂bar* ∂bar* = 0`.

The conjugate Hodge star `barStar β = ⋆(conj β)` exchanges `∂bar` and `∂bar*` up to sign. In real
dimension `2 n`, for `J` skew-adjoint for the metric, it maps forms of type `(p,q)` to forms of type
`(n - p, n - q)`, so it carries the harmonic forms of type `(p,q)`, those killed by `∂bar` and
`∂bar*`, conjugate-linearly and bijectively onto those of type `(n - p, n - q)`. In bidegree
`(p, 0)` these are the `∂bar`-closed forms, as `∂bar*` lowers the antiholomorphic degree. This is
the pointwise half of Serre symmetry `h^{p,q} = h^{n-p,n-q}` (Huybrechts, Section 4.1); it needs
neither compactness nor integrability of `J`.

## Main definitions

* `TauCeti.SmoothAlmostComplexStructure.delCodifferential J o hkl`: `∂* = ± ⋆ ∂bar ⋆`.
* `TauCeti.SmoothAlmostComplexStructure.delBarCodifferential J o hkl`: `∂bar* = ± ⋆ ∂ ⋆`.
* `TauCeti.SmoothAlmostComplexStructure.delBarHarmonicTypeForms J o hkl`: the `∂bar`-harmonic
  forms of type `(p, q + 1)`, killed by `∂bar*` and `∂bar`.
* `TauCeti.SmoothAlmostComplexStructure.typeFormsBarHodgeStarEquiv`: the conjugate Hodge star, a
  conjugate-linear isomorphism from the forms of type `(p, q)` onto those of type `(n - p, n - q)`.
* `TauCeti.SmoothAlmostComplexStructure.delBarHarmonicTypeFormsBarHodgeStarEquiv`: its restriction,
  a conjugate-linear isomorphism from the harmonic forms of type `(p, q + 1)` onto those of type
  `(n - p, n - q - 1)`.
* `TauCeti.SmoothAlmostComplexStructure.kerDelBarTypeZeroBarHodgeStarEquiv`: the conjugate Hodge
  star, a conjugate-linear isomorphism from the `∂bar`-closed forms of type `(p, 0)` onto the
  harmonic forms of type `(n - p, n)`.

## Main results

* `TauCeti.SmoothForm.IsOfType.delCodifferential`,
  `TauCeti.SmoothForm.IsOfType.delBarCodifferential`: `∂*` and `∂bar*` lower the types
  `(p + 1, q)` and `(p, q + 1)` to `(p, q)`.
* `TauCeti.SmoothForm.IsOfType.typeProjection_complexCodifferential_eq_delCodifferential`,
  `TauCeti.SmoothForm.IsOfType.typeProjection_complexCodifferential_eq_delBarCodifferential`: they
  are the type-`(p,q)` components of the codifferential.

In the namespace `TauCeti.SmoothAlmostComplexStructure`:

* `delCodifferential_apply_eq_neg`, `delBarCodifferential_apply_eq_neg`: `∂* = -⋆ ∂bar ⋆` and
  `∂bar* = -⋆ ∂ ⋆`.
* `complexCodifferential_eq_delCodifferential_add_delBarCodifferential`: `d* = ∂* + ∂bar*`
  wherever `d = ∂ + ∂bar`, in particular when the Nijenhuis tensor vanishes.
* `complexHodgeStar_delCodifferential`, `complexHodgeStar_delBarCodifferential`:
  `⋆∂*β = (-1) ^ (k + 1) ∂bar ⋆β` and `⋆∂bar*β = (-1) ^ (k + 1) ∂ ⋆β`.
* `complexHodgeStar_delBar`, `complexHodgeStar_del`: `⋆∂bar α = (-1) ^ (k + 1) ∂*⋆α` and
  `⋆∂α = (-1) ^ (k + 1) ∂bar*⋆α`.
* `mapCoeff_conj_delBarCodifferential`, `mapCoeff_conj_delCodifferential`: conjugation of the
  coefficients exchanges `∂*` and `∂bar*`.
* `delBarCodifferential_eq_sum_typeProjection`, `delCodifferential_eq_sum_typeProjection`:
  `∂bar*β = ∑ (d*(β^{p,q+1}))^{p,q}` and `∂*β = ∑ (d*(β^{p+1,q}))^{p,q}`, for `J` skew-adjoint.
* `typeProjection_delBarCodifferential`, `typeProjection_delCodifferential`: `∂bar*` and `∂*`
  intertwine the type projections.
* `delBarCodifferential_delBarCodifferential_of_nijenhuis_eq_zero`,
  `delCodifferential_delCodifferential_of_nijenhuis_eq_zero`: `∂bar* ∂bar* = 0` and `∂* ∂* = 0`
  on a complex manifold.
* `barHodgeStar_delBar`, `barHodgeStar_delBarCodifferential`:
  `barStar (∂bar α) = (-1) ^ (k + 1) ∂bar* (barStar α)` and
  `barStar (∂bar* β) = (-1) ^ (k + 1) ∂bar (barStar β)`.
* `typeFormsBarHodgeStarEquiv_symm_apply`, `typeFormsBarHodgeStarEquiv_apply_apply`: the inverse
  of the conjugate star on forms of a type, and its square `(-1) ^ (k l)`.
* `delBarHarmonicTypeFormsBarHodgeStarEquiv_symm_apply`,
  `delBarHarmonicTypeFormsBarHodgeStarEquiv_apply_apply`: the inverse of the conjugate star on
  harmonic forms, and its square `(-1) ^ (k l)`.
* `finrank_delBarHarmonicTypeForms_eq`,
  `finrank_ker_delBarType_zero_eq_finrank_delBarHarmonicTypeForms`: the harmonic forms of types
  `(p,q)` and `(n - p, n - q)` have the same dimension.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, §5, (5.2)–(5.3) (the
  formal adjoints `∂* = -⋆ ∂bar ⋆` and `∂bar* = -⋆ ∂ ⋆` for the complex-linear star).
* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Section 3.2,
  and Section 4.1 (the conjugate star on harmonic forms and Serre symmetry).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {m k l : ℕ}

open SmoothForm

namespace SmoothAlmostComplexStructure

variable (J : SmoothAlmostComplexStructure I M)

/-! ### The operators `∂*` and `∂bar*` -/

/-- The operator `∂* = (-1) ^ (m (k + 2) + 1) ⋆ ∂bar ⋆` on complex-valued smooth `(k + 1)`-forms of
an oriented Riemannian manifold of dimension `m = k + 1 + l` with a smooth almost complex structure
`J`, for the complex-linear Hodge star `⋆`. The sign is `-1`, so this is `-⋆ ∂bar ⋆`
(`TauCeti.SmoothAlmostComplexStructure.delCodifferential_apply_eq_neg`). -/
def delCodifferential (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) :
    SmoothForm I M ℂ (k + 1) →ₗ[ℂ] SmoothForm I M ℂ k :=
  (-1 : ℝ) ^ (m * (k + 2) + 1) •
    (complexHodgeStar o (by omega : l + 1 + k = m) ∘ₗ J.delBar ∘ₗ complexHodgeStar o hkl)

/-- The operator `∂bar* = (-1) ^ (m (k + 2) + 1) ⋆ ∂ ⋆` on complex-valued smooth `(k + 1)`-forms of
an oriented Riemannian manifold of dimension `m = k + 1 + l` with a smooth almost complex structure
`J`, for the complex-linear Hodge star `⋆`. The sign is `-1`, so this is `-⋆ ∂ ⋆`
(`TauCeti.SmoothAlmostComplexStructure.delBarCodifferential_apply_eq_neg`). -/
def delBarCodifferential (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m) :
    SmoothForm I M ℂ (k + 1) →ₗ[ℂ] SmoothForm I M ℂ k :=
  (-1 : ℝ) ^ (m * (k + 2) + 1) •
    (complexHodgeStar o (by omega : l + 1 + k = m) ∘ₗ J.del ∘ₗ complexHodgeStar o hkl)

/-- `∂*β = (-1) ^ (m (k + 2) + 1) ⋆ ∂bar ⋆β`. -/
theorem delCodifferential_apply (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    (hlk : l + 1 + k = m) (β : SmoothForm I M ℂ (k + 1)) :
    J.delCodifferential o hkl β =
      (-1 : ℝ) ^ (m * (k + 2) + 1) • complexHodgeStar o hlk (J.delBar (complexHodgeStar o hkl β)) :=
  (rfl)

/-- `∂bar*β = (-1) ^ (m (k + 2) + 1) ⋆ ∂ ⋆β`. -/
theorem delBarCodifferential_apply (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    (hlk : l + 1 + k = m) (β : SmoothForm I M ℂ (k + 1)) :
    J.delBarCodifferential o hkl β =
      (-1 : ℝ) ^ (m * (k + 2) + 1) • complexHodgeStar o hlk (J.del (complexHodgeStar o hkl β)) :=
  (rfl)

include J in
omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The sign `(-1) ^ (m (k + 2) + 1)` of `∂*` and `∂bar*` is `-1`: on a nonempty manifold the
dimension `m` is even, since every tangent space carries a complex structure, and on an empty
manifold every form is zero. -/
private theorem neg_one_pow_smul_eq_neg (o : Manifold.Orientation I M (Fin m))
    (α : SmoothForm I M ℂ k) : ((-1 : ℝ) ^ (m * (k + 2) + 1)) • α = -α := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
  · exact SmoothBundleForm.ext fun x ↦ isEmptyElim x
  have hm : Even m := by
    simpa [o.finrank_tangentSpace_eq x] using (J.almostComplexStructureAt x).even_finrank_real
  rw [pow_succ, (hm.mul_right _).neg_one_pow, one_mul]
  exact neg_one_smul ℝ α

/-- **Demailly's formula for `∂*`**: `∂*β = -⋆ ∂bar ⋆β`, for the complex-linear Hodge star `⋆`
(Demailly, Chapter VI, (5.2)–(5.3)). -/
theorem delCodifferential_apply_eq_neg (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (hlk : l + 1 + k = m) (β : SmoothForm I M ℂ (k + 1)) :
    J.delCodifferential o hkl β =
      -complexHodgeStar o hlk (J.delBar (complexHodgeStar o hkl β)) := by
  rw [delCodifferential_apply J o hkl hlk, J.neg_one_pow_smul_eq_neg o]

/-- **Demailly's formula for `∂bar*`**: `∂bar*β = -⋆ ∂ ⋆β`, for the complex-linear Hodge star `⋆`
(Demailly, Chapter VI, (5.2)–(5.3)). -/
theorem delBarCodifferential_apply_eq_neg (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (hlk : l + 1 + k = m) (β : SmoothForm I M ℂ (k + 1)) :
    J.delBarCodifferential o hkl β =
      -complexHodgeStar o hlk (J.del (complexHodgeStar o hkl β)) := by
  rw [delBarCodifferential_apply J o hkl hlk, J.neg_one_pow_smul_eq_neg o]

/-- Reversing the orientation does not change `∂*`: it negates both Hodge stars. -/
@[simp]
theorem delCodifferential_neg_orientation (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) : J.delCodifferential (-o) hkl = J.delCodifferential o hkl := by
  ext β : 1
  simp [delCodifferential_apply J _ hkl (by omega : l + 1 + k = m)]

/-- Reversing the orientation does not change `∂bar*`: it negates both Hodge stars. -/
@[simp]
theorem delBarCodifferential_neg_orientation (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) : J.delBarCodifferential (-o) hkl = J.delBarCodifferential o hkl := by
  ext β : 1
  simp [delBarCodifferential_apply J _ hkl (by omega : l + 1 + k = m)]

/-- Conjugation of the coefficients turns `∂bar*` into `∂*`: `conj (∂bar*β) = ∂*(conj β)`. -/
theorem mapCoeff_conj_delBarCodifferential (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (β : SmoothForm I M ℂ (k + 1)) :
    mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (J.delBarCodifferential o hkl β) =
      J.delCodifferential o hkl (mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) β) := by
  have hlk : l + 1 + k = m := by omega
  rw [delBarCodifferential_apply J o hkl hlk, delCodifferential_apply J o hkl hlk,
    map_smul, mapCoeff_conj_complexHodgeStar,
    J.mapCoeff_del_of_map_smul_conj (fun c z ↦ by simp), mapCoeff_conj_complexHodgeStar]

/-- Conjugation of the coefficients turns `∂*` into `∂bar*`: `conj (∂*β) = ∂bar*(conj β)`. -/
theorem mapCoeff_conj_delCodifferential (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (β : SmoothForm I M ℂ (k + 1)) :
    mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) (J.delCodifferential o hkl β) =
      J.delBarCodifferential o hkl (mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) β) := by
  rw [← mapCoeff_conj_mapCoeff_conj (J.delBarCodifferential o hkl _),
    mapCoeff_conj_delBarCodifferential, mapCoeff_conj_mapCoeff_conj]

/-- **The Hodge star of `∂*`**: `⋆∂*β = (-1) ^ (k + 1) ∂bar ⋆β`. -/
theorem complexHodgeStar_delCodifferential (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (hkl' : k + (l + 1) = m) (β : SmoothForm I M ℂ (k + 1)) :
    complexHodgeStar o hkl' (J.delCodifferential o hkl β) =
      (-1 : ℝ) ^ (k + 1) • J.delBar (complexHodgeStar o hkl β) := by
  rw [delCodifferential_apply J o hkl (by omega), LinearMap.map_smul_of_tower,
    complexHodgeStar_complexHodgeStar, smul_smul,
    neg_one_pow_mul_neg_one_pow_eq_neg_one_pow_add_one hkl]

/-- **The Hodge star of `∂bar*`**: `⋆∂bar*β = (-1) ^ (k + 1) ∂ ⋆β`. -/
theorem complexHodgeStar_delBarCodifferential (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (hkl' : k + (l + 1) = m) (β : SmoothForm I M ℂ (k + 1)) :
    complexHodgeStar o hkl' (J.delBarCodifferential o hkl β) =
      (-1 : ℝ) ^ (k + 1) • J.del (complexHodgeStar o hkl β) := by
  rw [delBarCodifferential_apply J o hkl (by omega), LinearMap.map_smul_of_tower,
    complexHodgeStar_complexHodgeStar, smul_smul,
    neg_one_pow_mul_neg_one_pow_eq_neg_one_pow_add_one hkl]

/-- **The Hodge star of `∂bar`**: `⋆∂bar α = (-1) ^ (k + 1) ∂*⋆α` for a complex-valued
`k`-form `α`. -/
theorem complexHodgeStar_delBar (o : Manifold.Orientation I M (Fin m)) (hkl : k + (l + 1) = m)
    (hlk : l + 1 + k = m) (hkl' : k + 1 + l = m) (α : SmoothForm I M ℂ k) :
    complexHodgeStar o hkl' (J.delBar α) =
      (-1 : ℝ) ^ (k + 1) • J.delCodifferential o hlk (complexHodgeStar o hkl α) := by
  rw [delCodifferential_apply J o hlk hkl', complexHodgeStar_complexHodgeStar,
    LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, smul_smul, smul_smul,
    neg_one_pow_mul_neg_one_pow_mul_neg_one_pow_eq_one hkl, one_smul]

/-- **The Hodge star of `∂`**: `⋆∂α = (-1) ^ (k + 1) ∂bar*⋆α` for a complex-valued `k`-form
`α`. -/
theorem complexHodgeStar_del (o : Manifold.Orientation I M (Fin m)) (hkl : k + (l + 1) = m)
    (hlk : l + 1 + k = m) (hkl' : k + 1 + l = m) (α : SmoothForm I M ℂ k) :
    complexHodgeStar o hkl' (J.del α) =
      (-1 : ℝ) ^ (k + 1) • J.delBarCodifferential o hlk (complexHodgeStar o hkl α) := by
  rw [delBarCodifferential_apply J o hlk hkl', complexHodgeStar_complexHodgeStar,
    LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, smul_smul, smul_smul,
    neg_one_pow_mul_neg_one_pow_mul_neg_one_pow_eq_one hkl, one_smul]

/-! ### The conjugate Hodge star, `∂bar` and `∂bar*` -/

/-- **The conjugate Hodge star of `∂bar`**: `barStar (∂bar α) = (-1) ^ (k + 1) ∂bar* (barStar α)`
for a complex-valued `k`-form `α`, where `barStar β = ⋆(conj β)`. -/
theorem barHodgeStar_delBar (o : Manifold.Orientation I M (Fin m)) (hkl : k + (l + 1) = m)
    (hlk : l + 1 + k = m) (hkl' : k + 1 + l = m) (α : SmoothForm I M ℂ k) :
    barHodgeStar o hkl' (J.delBar α) =
      (-1 : ℝ) ^ (k + 1) • J.delBarCodifferential o hlk (barHodgeStar o hkl α) := by
  rw [barHodgeStar_apply, barHodgeStar_apply,
    J.mapCoeff_delBar_of_map_smul_conj (fun c z ↦ by simp), J.complexHodgeStar_del o hkl hlk hkl']

/-- **The conjugate Hodge star of `∂bar*`**: `barStar (∂bar* β) = (-1) ^ (k + 1) ∂bar (barStar β)`
for a complex-valued `(k + 1)`-form `β`, where `barStar β = ⋆(conj β)`. -/
theorem barHodgeStar_delBarCodifferential (o : Manifold.Orientation I M (Fin m))
    (hkl : k + 1 + l = m) (hkl' : k + (l + 1) = m) (β : SmoothForm I M ℂ (k + 1)) :
    barHodgeStar o hkl' (J.delBarCodifferential o hkl β) =
      (-1 : ℝ) ^ (k + 1) • J.delBar (barHodgeStar o hkl β) := by
  rw [barHodgeStar_apply, barHodgeStar_apply, mapCoeff_conj_delBarCodifferential,
    complexHodgeStar_delCodifferential]

/-- The conjugate Hodge star of a `∂bar`-closed form is killed by `∂bar*`. -/
theorem delBarCodifferential_barHodgeStar_eq_zero (o : Manifold.Orientation I M (Fin m))
    (hkl : k + (l + 1) = m) (hlk : l + 1 + k = m) {α : SmoothForm I M ℂ k}
    (hα : J.delBar α = 0) : J.delBarCodifferential o hlk (barHodgeStar o hkl α) = 0 := by
  have h := J.barHodgeStar_delBar o hkl hlk (by omega) α
  rw [hα, map_zero, eq_comm] at h
  exact (smul_eq_zero.1 h).resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))

/-- The conjugate Hodge star of a form killed by `∂bar*` is `∂bar`-closed. -/
theorem delBar_barHodgeStar_eq_zero (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    {β : SmoothForm I M ℂ (k + 1)} (hβ : J.delBarCodifferential o hkl β = 0) :
    J.delBar (barHodgeStar o hkl β) = 0 := by
  have h := J.barHodgeStar_delBarCodifferential o hkl (by omega) β
  rw [hβ, map_zero, eq_comm] at h
  exact (smul_eq_zero.1 h).resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))

/-! ### `d* = ∂* + ∂bar*` on complex manifolds -/

/-- **`d* = ∂* + ∂bar*`** on complex-valued `(k + 1)`-forms wherever `d = ∂ + ∂bar` on the
`l`-forms, `k + 1 + l = m`. -/
theorem complexCodifferential_eq_delCodifferential_add_delBarCodifferential
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    (hd : ∀ φ : SmoothForm I M ℂ l, mextDerivₗ I l φ = J.del φ + J.delBar φ)
    (β : SmoothForm I M ℂ (k + 1)) :
    complexCodifferential o hkl β =
      J.delCodifferential o hkl β + J.delBarCodifferential o hkl β := by
  have hlk : l + 1 + k = m := by omega
  rw [complexCodifferential_apply o hkl hlk, delCodifferential_apply J o hkl hlk,
    delBarCodifferential_apply J o hkl hlk, hd, map_add, smul_add, add_comm]

/-- **`d* = ∂* + ∂bar*`** on a complex manifold: if the Nijenhuis tensor of `J` vanishes, the
codifferential of complex-valued forms is the sum of `∂*` and `∂bar*`. -/
theorem complexCodifferential_eq_delCodifferential_add_delBarCodifferential_of_nijenhuis_eq_zero
    (hJ : J.nijenhuis = 0) (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    (β : SmoothForm I M ℂ (k + 1)) :
    complexCodifferential o hkl β = J.delCodifferential o hkl β + J.delBarCodifferential o hkl β :=
  J.complexCodifferential_eq_delCodifferential_add_delBarCodifferential o hkl
    (J.mextDerivₗ_eq_del_add_delBar_of_nijenhuis_eq_zero hJ) β

/-- On a complex manifold, `∂bar* ∂bar* = 0`: it is `± ⋆ ∂∂ ⋆`, and `∂∂ = 0`. -/
theorem delBarCodifferential_delBarCodifferential_of_nijenhuis_eq_zero {l' : ℕ}
    (hJ : J.nijenhuis = 0) (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    (hkl' : k + 1 + 1 + l' = m) (β : SmoothForm I M ℂ (k + 1 + 1)) :
    J.delBarCodifferential o hkl (J.delBarCodifferential o hkl' β) = 0 := by
  obtain rfl : l = l' + 1 := by omega
  rw [delBarCodifferential_apply J o hkl (by omega), delBarCodifferential_apply J o hkl' (by omega),
    LinearMap.map_smul_of_tower, complexHodgeStar_complexHodgeStar, smul_smul,
    LinearMap.map_smul_of_tower, J.del_del_eq_zero_of_nijenhuis_eq_zero hJ, smul_zero, map_zero,
    smul_zero]

/-- On a complex manifold, `∂* ∂* = 0`: it is `± ⋆ ∂bar ∂bar ⋆`, and `∂bar ∂bar = 0`. -/
theorem delCodifferential_delCodifferential_of_nijenhuis_eq_zero {l' : ℕ}
    (hJ : J.nijenhuis = 0) (o : Manifold.Orientation I M (Fin m)) (hkl : k + 1 + l = m)
    (hkl' : k + 1 + 1 + l' = m) (β : SmoothForm I M ℂ (k + 1 + 1)) :
    J.delCodifferential o hkl (J.delCodifferential o hkl' β) = 0 := by
  obtain rfl : l = l' + 1 := by omega
  rw [delCodifferential_apply J o hkl (by omega), delCodifferential_apply J o hkl' (by omega),
    LinearMap.map_smul_of_tower, complexHodgeStar_complexHodgeStar, smul_smul,
    LinearMap.map_smul_of_tower, J.delBar_delBar_eq_zero_of_nijenhuis_eq_zero hJ, smul_zero,
    map_zero, smul_zero]

end SmoothAlmostComplexStructure

/-! ### Types -/

namespace SmoothForm.IsOfType

open SmoothAlmostComplexStructure

variable {n : ℕ} {J : SmoothAlmostComplexStructure I M} {p q : ℕ} {β : SmoothForm I M ℂ (k + 1)}

/-- **`∂bar*` is a type component of the codifferential.** On a complex-valued form `β` of type
`(p, q + 1)`, `∂bar*β` is the type-`(p,q)` component of `d*β`, in real dimension `2 n` and for a
smooth almost complex structure `J` that is skew-adjoint for the metric at every point. No
integrability of `J` is needed. -/
theorem typeProjection_complexCodifferential_eq_delBarCodifferential
    (o : Manifold.Orientation I M (Fin (2 * n))) (hkl : k + 1 + l = 2 * n)
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p ≤ n) (hq : q < n)
    (hβ : β.IsOfType J p (q + 1)) :
    J.typeProjection p q (complexCodifferential o hkl β) = J.delBarCodifferential o hkl β := by
  have hlk : l + 1 + k = 2 * n := by omega
  -- `⋆β` has type `(n - (q + 1), n - p)`, and `∂⋆β` is the type-`(n - q, n - p)` component of
  -- `d⋆β`; the star carries that component to the type-`(p,q)` component of `⋆d⋆β`.
  have hγ := hβ.complexHodgeStar o hkl hJ hp hq
  have hγd := hγ.del_eq
  rw [show n - (q + 1) + 1 = n - q by omega] at hγd
  rw [complexCodifferential_apply o hkl hlk, LinearMap.map_smul_of_tower,
    typeProjection_complexHodgeStar o hlk hJ (p := n - q) (q := n - p)
      (by have := hβ.add_eq; omega) (by have := hβ.add_eq; omega) (by omega),
    ← hγd, delBarCodifferential_apply J o hkl hlk]

/-- **`∂*` is a type component of the codifferential.** On a complex-valued form `β` of type
`(p + 1, q)`, `∂*β` is the type-`(p,q)` component of `d*β`, in real dimension `2 n` and for a
smooth almost complex structure `J` that is skew-adjoint for the metric at every point. No
integrability of `J` is needed. -/
theorem typeProjection_complexCodifferential_eq_delCodifferential
    (o : Manifold.Orientation I M (Fin (2 * n))) (hkl : k + 1 + l = 2 * n)
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p < n) (hq : q ≤ n)
    (hβ : β.IsOfType J (p + 1) q) :
    J.typeProjection p q (complexCodifferential o hkl β) = J.delCodifferential o hkl β := by
  have hlk : l + 1 + k = 2 * n := by omega
  -- `⋆β` has type `(n - q, n - (p + 1))`, and `∂bar⋆β` is the type-`(n - q, n - p)` component of
  -- `d⋆β`; the star carries that component to the type-`(p,q)` component of `⋆d⋆β`.
  have hγ := hβ.complexHodgeStar o hkl hJ hp hq
  have hγd := hγ.delBar_eq
  rw [show n - (p + 1) + 1 = n - p by omega] at hγd
  rw [complexCodifferential_apply o hkl hlk, LinearMap.map_smul_of_tower,
    typeProjection_complexHodgeStar o hlk hJ (p := n - q) (q := n - p)
      (by have := hβ.add_eq; omega) (by have := hβ.add_eq; omega) (by omega),
    ← hγd, delCodifferential_apply J o hkl hlk]

/-- `∂bar*` lowers the type `(p, q + 1)` to `(p, q)`, in real dimension `2 n` and for a smooth
almost complex structure `J` that is skew-adjoint for the metric at every point. -/
theorem delBarCodifferential (o : Manifold.Orientation I M (Fin (2 * n)))
    (hkl : k + 1 + l = 2 * n) (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫)
    (hp : p ≤ n) (hq : q < n) (hβ : β.IsOfType J p (q + 1)) :
    (J.delBarCodifferential o hkl β).IsOfType J p q :=
  hβ.typeProjection_complexCodifferential_eq_delBarCodifferential o hkl hJ hp hq ▸
    J.isOfType_typeProjection (by have := hβ.add_eq; omega) _

/-- `∂*` lowers the type `(p + 1, q)` to `(p, q)`, in real dimension `2 n` and for a smooth almost
complex structure `J` that is skew-adjoint for the metric at every point. -/
theorem delCodifferential (o : Manifold.Orientation I M (Fin (2 * n)))
    (hkl : k + 1 + l = 2 * n) (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫)
    (hp : p < n) (hq : q ≤ n) (hβ : β.IsOfType J (p + 1) q) :
    (J.delCodifferential o hkl β).IsOfType J p q :=
  hβ.typeProjection_complexCodifferential_eq_delCodifferential o hkl hJ hp hq ▸
    J.isOfType_typeProjection (by have := hβ.add_eq; omega) _

end SmoothForm.IsOfType

/-! ### `∂*` and `∂bar*` as sums of type components of the codifferential -/

namespace SmoothAlmostComplexStructure

variable {n : ℕ} (J : SmoothAlmostComplexStructure I M)

/-- **`∂bar*` as a sum of type components of the codifferential.** In real dimension `2 n` and for a
smooth almost complex structure `J` that is skew-adjoint for the metric at every point,
`∂bar*β = ∑ (d*(β^{p,q+1}))^{p,q}` over the types `(p,q)` with `p + q = k`. No integrability of
`J` is needed. Together with the fibrewise self-adjointness of the type projections, this gives
the formal adjointness `TauCeti.SmoothAlmostComplexStructure.integral_inner_delBarSection`. -/
theorem delBarCodifferential_eq_sum_typeProjection (o : Manifold.Orientation I M (Fin (2 * n)))
    (hkl : k + 1 + l = 2 * n) (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫)
    (β : SmoothForm I M ℂ (k + 1)) :
    J.delBarCodifferential o hkl β = ∑ pq ∈ Finset.antidiagonal k,
      J.typeProjection pq.1 pq.2
        (complexCodifferential o hkl (J.typeProjection pq.1 (pq.2 + 1) β)) := by
  have hn : Module.finrank ℝ E = 2 * n := by simpa using o.card_eq.symm
  refine (J.map_eq_of_forall_isOfType (f := J.delBarCodifferential o hkl)
    (g := ∑ pq ∈ Finset.antidiagonal k, J.typeProjection pq.1 pq.2 ∘ₗ
      complexCodifferential o hkl ∘ₗ J.typeProjection pq.1 (pq.2 + 1)) ?_ β).trans
    (by simp [LinearMap.sum_apply])
  intro p q hpq ψ hψ
  -- Beyond the complex dimension there is nothing to prove.
  by_cases hp : n < p
  · simp [hψ.eq_zero_of_finrank_lt_two_mul_left (by omega)]
  by_cases hq : n < q
  · simp [hψ.eq_zero_of_finrank_lt_two_mul_right (by omega)]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply]
  cases q with
  | zero =>
    -- `⋆ψ` has type `(n, n - p)`, so `∂⋆ψ` has type `(n + 1, n - p)` and vanishes.
    have h₀ := (hψ.complexHodgeStar o hkl hJ (by omega) (Nat.zero_le n)).del
      |>.eq_zero_of_finrank_lt_two_mul_left (by omega)
    rw [delBarCodifferential_apply J o hkl (by omega), h₀, map_zero, smul_zero]
    refine (Finset.sum_eq_zero fun pq _ ↦ ?_).symm
    rw [hψ.typeProjection_of_ne (by simp), map_zero, map_zero]
  | succ q =>
    rw [Finset.sum_eq_single (p, q)]
    · rw [hψ.typeProjection_self,
        hψ.typeProjection_complexCodifferential_eq_delBarCodifferential o hkl hJ (by omega)
          (by omega)]
    · intro pq _ hne
      rw [hψ.typeProjection_of_ne (by simpa [Prod.ext_iff] using hne), map_zero, map_zero]
    · exact fun h ↦ absurd (Finset.mem_antidiagonal.2 (by omega)) h

/-- **`∂*` as a sum of type components of the codifferential.** In real dimension `2 n` and for a
smooth almost complex structure `J` that is skew-adjoint for the metric at every point,
`∂*β = ∑ (d*(β^{p+1,q}))^{p,q}` over the types `(p,q)` with `p + q = k`. No integrability of `J`
is needed. -/
theorem delCodifferential_eq_sum_typeProjection (o : Manifold.Orientation I M (Fin (2 * n)))
    (hkl : k + 1 + l = 2 * n) (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫)
    (β : SmoothForm I M ℂ (k + 1)) :
    J.delCodifferential o hkl β = ∑ pq ∈ Finset.antidiagonal k,
      J.typeProjection pq.1 pq.2
        (complexCodifferential o hkl (J.typeProjection (pq.1 + 1) pq.2 β)) := by
  -- Conjugate the formula for `∂bar*`: conjugation exchanges the types `(p,q)` and `(q,p)`.
  have hconj (c z : ℂ) : (Complex.conjCLE : ℂ →L[ℝ] ℂ) (c • z) =
      (starRingEnd ℂ) c • (Complex.conjCLE : ℂ →L[ℝ] ℂ) z := by simp
  rw [← mapCoeff_conj_mapCoeff_conj (J.delCodifferential o hkl β), mapCoeff_conj_delCodifferential,
    J.delBarCodifferential_eq_sum_typeProjection o hkl hJ]
  simp only [map_sum, J.mapCoeff_typeProjection_of_map_smul_conj hconj,
    mapCoeff_conj_complexCodifferential, mapCoeff_conj_mapCoeff_conj]
  exact Finset.Nat.sum_antidiagonal_swap (f := fun pq ↦ J.typeProjection pq.1 pq.2
    (complexCodifferential o hkl (J.typeProjection (pq.1 + 1) pq.2 β)))

/-- **`∂bar*` intertwines the type projections**: the type-`(p,q)` component of `∂bar*β` is
`∂bar*` of the type-`(p, q + 1)` component of `β`, in real dimension `2 n` and for a smooth almost
complex structure `J` that is skew-adjoint for the metric at every point. -/
theorem typeProjection_delBarCodifferential (o : Manifold.Orientation I M (Fin (2 * n)))
    (hkl : k + 1 + l = 2 * n) (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫)
    (p q : ℕ) (β : SmoothForm I M ℂ (k + 1)) :
    J.typeProjection p q (J.delBarCodifferential o hkl β) =
      J.delBarCodifferential o hkl (J.typeProjection p (q + 1) β) := by
  by_cases hpq : p + q = k
  · rw [J.delBarCodifferential_eq_sum_typeProjection o hkl hJ,
      J.delBarCodifferential_eq_sum_typeProjection o hkl hJ, map_sum]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    by_cases hab : (p, q) = ab
    · subst hab
      simp
    · have h' : ¬ (ab.1 = p ∧ ab.2 = q) := fun h ↦ hab (Prod.ext h.1.symm h.2.symm)
      simp [hab, h']
  · rw [J.typeProjection_eq_zero hpq, J.typeProjection_eq_zero (by omega)]
    simp

/-- **`∂*` intertwines the type projections**: the type-`(p,q)` component of `∂*β` is `∂*` of the
type-`(p + 1, q)` component of `β`, in real dimension `2 n` and for a smooth almost complex
structure `J` that is skew-adjoint for the metric at every point. -/
theorem typeProjection_delCodifferential (o : Manifold.Orientation I M (Fin (2 * n)))
    (hkl : k + 1 + l = 2 * n) (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫)
    (p q : ℕ) (β : SmoothForm I M ℂ (k + 1)) :
    J.typeProjection p q (J.delCodifferential o hkl β) =
      J.delCodifferential o hkl (J.typeProjection (p + 1) q β) := by
  -- Conjugate the statement for `∂bar*`: conjugation exchanges the types `(p,q)` and `(q,p)`.
  have hconj (c z : ℂ) : (Complex.conjCLE : ℂ →L[ℝ] ℂ) (c • z) =
      (starRingEnd ℂ) c • (Complex.conjCLE : ℂ →L[ℝ] ℂ) z := by simp
  rw [← mapCoeff_conj_mapCoeff_conj (J.typeProjection p q _),
    J.mapCoeff_typeProjection_of_map_smul_conj hconj, mapCoeff_conj_delCodifferential,
    J.typeProjection_delBarCodifferential o hkl hJ,
    ← J.mapCoeff_typeProjection_of_map_smul_conj hconj, ← mapCoeff_conj_delCodifferential,
    mapCoeff_conj_mapCoeff_conj]

/-! ### Harmonic forms of each type -/

section Bidegree

variable {p q : ℕ}

/-- The **`∂bar`-harmonic forms of type `(p, q + 1)`**: the complex-valued smooth forms of type
`(p, q + 1)` killed by `∂bar*` and `∂bar`. -/
def delBarHarmonicTypeForms (o : Manifold.Orientation I M (Fin m)) (hkl : p + q + 1 + l = m) :
    Submodule ℂ (J.typeForms (F := ℂ) p (q + 1)) :=
  LinearMap.ker (J.delBarCodifferential o hkl ∘ₗ (J.typeForms (F := ℂ) p (q + 1)).subtype) ⊓
    LinearMap.ker (J.delBarType p (q + 1))

/-- The `∂bar`-harmonic forms of type `(p, q + 1)` are the intersection of the kernels of `∂bar*`
and of `∂bar` on the forms of type `(p, q + 1)`. -/
theorem delBarHarmonicTypeForms_def (o : Manifold.Orientation I M (Fin m))
    (hkl : p + q + 1 + l = m) :
    J.delBarHarmonicTypeForms o hkl =
      LinearMap.ker (J.delBarCodifferential o hkl ∘ₗ (J.typeForms (F := ℂ) p (q + 1)).subtype) ⊓
        LinearMap.ker (J.delBarType p (q + 1)) :=
  (rfl)

/-- A form of type `(p, q + 1)` is harmonic exactly when `∂bar*` and `∂bar` kill it. -/
@[simp]
theorem mem_delBarHarmonicTypeForms (o : Manifold.Orientation I M (Fin m)) (hkl : p + q + 1 + l = m)
    (β : J.typeForms (F := ℂ) p (q + 1)) :
    β ∈ J.delBarHarmonicTypeForms o hkl ↔
      J.delBarCodifferential o hkl β = 0 ∧ J.delBar (β : SmoothForm I M ℂ (p + (q + 1))) = 0 := by
  rw [delBarHarmonicTypeForms_def, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker,
    ← Submodule.coe_eq_zero (x := J.delBarType p (q + 1) β), coe_delBarType, LinearMap.comp_apply,
    Submodule.subtype_apply]

/-- Harmonic forms of type `(p, q + 1)` are `∂bar`-closed. -/
theorem delBarHarmonicTypeForms_le_ker (o : Manifold.Orientation I M (Fin m))
    (hkl : p + q + 1 + l = m) :
    J.delBarHarmonicTypeForms o hkl ≤ LinearMap.ker (J.delBarType p (q + 1)) :=
  (J.delBarHarmonicTypeForms_def o hkl).trans_le inf_le_right

/-! ### The conjugate Hodge star of forms of a type -/

variable {p' q' l' : ℕ}

/-- The conjugate Hodge star of a form of type `(p, q)` in real dimension `2 n` is a form of type
`(p', q')`, where `p + p' = n` and `q + q' = n`. -/
private def typeFormsBarHodgeStar (o : Manifold.Orientation I M (Fin (2 * n)))
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p + p' = n)
    (hq : q + q' = n) : J.typeForms (F := ℂ) p q →ₗ⋆[ℂ] J.typeForms (F := ℂ) p' q' :=
  ((barHodgeStar o (by omega : p + q + (p' + q') = 2 * n)).comp
      (J.typeForms (F := ℂ) p q).subtype).codRestrict (J.typeForms (F := ℂ) p' q') fun β ↦
    (J.mem_typeForms _ _ _).2 ((isOfType_barHodgeStar_iff o _ hJ rfl rfl (by omega)).2
      ((J.mem_typeForms _ _ _).1 β.property))

/-- The underlying form of `TauCeti.SmoothAlmostComplexStructure.typeFormsBarHodgeStar`. -/
private theorem coe_typeFormsBarHodgeStar_apply (o : Manifold.Orientation I M (Fin (2 * n)))
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p + p' = n)
    (hq : q + q' = n) (β : J.typeForms (F := ℂ) p q) :
    (J.typeFormsBarHodgeStar o hJ hp hq β : SmoothForm I M ℂ (p' + q')) =
      barHodgeStar o (by omega) (β : SmoothForm I M ℂ (p + q)) :=
  (rfl)

/-- **The conjugate Hodge star on forms of a type.** For a smooth almost complex structure `J`
skew-adjoint for the metric at every point, on an oriented manifold of real dimension `2 n`, the
conjugate Hodge star `barStar β = ⋆(conj β)` is a conjugate-linear isomorphism from the forms of
type `(p, q)` onto the forms of type `(p', q')`, where `p' = n - p` and `q' = n - q`
(`TauCeti.SmoothForm.isOfType_barHodgeStar_iff`). Its inverse is `(-1) ^ (k l)` times the
conjugate Hodge star, in degrees `k = p + q` and `l = p' + q'`
(`TauCeti.SmoothAlmostComplexStructure.typeFormsBarHodgeStarEquiv_symm_apply`). -/
def typeFormsBarHodgeStarEquiv (o : Manifold.Orientation I M (Fin (2 * n)))
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p + p' = n)
    (hq : q + q' = n) : J.typeForms (F := ℂ) p q ≃ₗ⋆[ℂ] J.typeForms (F := ℂ) p' q' where
  toFun := J.typeFormsBarHodgeStar o hJ hp hq
  map_add' := map_add _
  map_smul' := map_smulₛₗ _
  invFun γ := ((-1 : ℂ) ^ ((p + q) * (p' + q'))) •
    J.typeFormsBarHodgeStar o hJ (by omega) (by omega) γ
  left_inv β := Subtype.ext <| by
    rw [Submodule.coe_smul, coe_typeFormsBarHodgeStar_apply, coe_typeFormsBarHodgeStar_apply,
      barHodgeStar_barHodgeStar, neg_one_pow_smul_eq_neg_one_pow_smul ℝ (S := ℂ),
      neg_one_pow_smul_neg_one_pow_smul]
  right_inv γ := Subtype.ext <| by
    rw [coe_typeFormsBarHodgeStar_apply, Submodule.coe_smul, map_smulₛₗ, map_pow, map_neg, map_one,
      coe_typeFormsBarHodgeStar_apply, barHodgeStar_barHodgeStar,
      neg_one_pow_smul_eq_neg_one_pow_smul ℝ (S := ℂ), Nat.mul_comm (p + q),
      neg_one_pow_smul_neg_one_pow_smul]

/-- The conjugate-linear isomorphism
`TauCeti.SmoothAlmostComplexStructure.typeFormsBarHodgeStarEquiv` is the conjugate Hodge star on
the underlying forms. -/
@[simp]
theorem coe_typeFormsBarHodgeStarEquiv_apply (o : Manifold.Orientation I M (Fin (2 * n)))
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p + p' = n)
    (hq : q + q' = n) (β : J.typeForms (F := ℂ) p q) :
    (J.typeFormsBarHodgeStarEquiv o hJ hp hq β : SmoothForm I M ℂ (p' + q')) =
      barHodgeStar o (by omega) (β : SmoothForm I M ℂ (p + q)) :=
  J.coe_typeFormsBarHodgeStar_apply o hJ hp hq β

/-- **The inverse of the conjugate Hodge star on forms of a type** is `(-1) ^ (k l)` times the
conjugate Hodge star in the other direction, in degrees `k = p + q` and `l = p' + q'`. -/
@[simp]
theorem typeFormsBarHodgeStarEquiv_symm_apply (o : Manifold.Orientation I M (Fin (2 * n)))
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p + p' = n)
    (hq : q + q' = n) (γ : J.typeForms (F := ℂ) p' q') :
    (J.typeFormsBarHodgeStarEquiv o hJ hp hq).symm γ =
      ((-1 : ℂ) ^ ((p + q) * (p' + q'))) •
        J.typeFormsBarHodgeStarEquiv o hJ (by omega) (by omega) γ :=
  -- The inverse field of the structure, with its map unfolded to the conjugate star.
  (rfl)

/-- **The square of the conjugate Hodge star on forms of a type**: going from type `(p, q)` to type
`(p', q')` and back multiplies a form by `(-1) ^ (k l)`, in degrees `k = p + q` and
`l = p' + q'`. -/
@[simp]
theorem typeFormsBarHodgeStarEquiv_apply_apply (o : Manifold.Orientation I M (Fin (2 * n)))
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p + p' = n)
    (hq : q + q' = n) (β : J.typeForms (F := ℂ) p q) :
    J.typeFormsBarHodgeStarEquiv o hJ (by omega) (by omega)
        (J.typeFormsBarHodgeStarEquiv o hJ hp hq β) =
      ((-1 : ℂ) ^ ((p + q) * (p' + q'))) • β := by
  refine Subtype.ext ?_
  rw [coe_typeFormsBarHodgeStarEquiv_apply, coe_typeFormsBarHodgeStarEquiv_apply,
    barHodgeStar_barHodgeStar, Submodule.coe_smul, neg_one_pow_smul_eq_neg_one_pow_smul ℝ (S := ℂ)]

/-- The restriction of `TauCeti.SmoothAlmostComplexStructure.typeFormsBarHodgeStarEquiv` to
submodules `S` and `T` that the conjugate Hodge star maps into each other, in both directions. -/
private def typeFormsBarHodgeStarEquivRestrict (o : Manifold.Orientation I M (Fin (2 * n)))
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p + p' = n)
    (hq : q + q' = n) (S : Submodule ℂ (J.typeForms (F := ℂ) p q))
    (T : Submodule ℂ (J.typeForms (F := ℂ) p' q'))
    (hS : ∀ β ∈ S, J.typeFormsBarHodgeStarEquiv o hJ hp hq β ∈ T)
    (hT : ∀ γ ∈ T, J.typeFormsBarHodgeStarEquiv o hJ (by omega) (by omega) γ ∈ S) :
    S ≃ₗ⋆[ℂ] T :=
  (J.typeFormsBarHodgeStarEquiv o hJ hp hq).ofSubmodules S T <| le_antisymm
    (Submodule.map_le_iff_le_comap.2 hS) fun γ hγ ↦ Submodule.mem_map.2
      ⟨(J.typeFormsBarHodgeStarEquiv o hJ hp hq).symm γ, by
        rw [typeFormsBarHodgeStarEquiv_symm_apply]
        exact Submodule.smul_mem _ _ (hT γ hγ), LinearEquiv.apply_symm_apply _ _⟩

/-- The restriction `TauCeti.SmoothAlmostComplexStructure.typeFormsBarHodgeStarEquivRestrict` is
the conjugate Hodge star on forms of a type. -/
private theorem coe_typeFormsBarHodgeStarEquivRestrict_apply
    (o : Manifold.Orientation I M (Fin (2 * n)))
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p + p' = n)
    (hq : q + q' = n) (S : Submodule ℂ (J.typeForms (F := ℂ) p q))
    (T : Submodule ℂ (J.typeForms (F := ℂ) p' q'))
    (hS : ∀ β ∈ S, J.typeFormsBarHodgeStarEquiv o hJ hp hq β ∈ T)
    (hT : ∀ γ ∈ T, J.typeFormsBarHodgeStarEquiv o hJ (by omega) (by omega) γ ∈ S) (β : S) :
    (J.typeFormsBarHodgeStarEquivRestrict o hJ hp hq S T hS hT β : J.typeForms (F := ℂ) p' q') =
      J.typeFormsBarHodgeStarEquiv o hJ hp hq β := by
  rw [typeFormsBarHodgeStarEquivRestrict, LinearEquiv.ofSubmodules_apply]

/-- The inverse of the restriction
`TauCeti.SmoothAlmostComplexStructure.typeFormsBarHodgeStarEquivRestrict` is the inverse of the
conjugate Hodge star on forms of a type. -/
private theorem coe_typeFormsBarHodgeStarEquivRestrict_symm_apply
    (o : Manifold.Orientation I M (Fin (2 * n)))
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p + p' = n)
    (hq : q + q' = n) (S : Submodule ℂ (J.typeForms (F := ℂ) p q))
    (T : Submodule ℂ (J.typeForms (F := ℂ) p' q'))
    (hS : ∀ β ∈ S, J.typeFormsBarHodgeStarEquiv o hJ hp hq β ∈ T)
    (hT : ∀ γ ∈ T, J.typeFormsBarHodgeStarEquiv o hJ (by omega) (by omega) γ ∈ S) (γ : T) :
    ((J.typeFormsBarHodgeStarEquivRestrict o hJ hp hq S T hS hT).symm γ :
        J.typeForms (F := ℂ) p q) = (J.typeFormsBarHodgeStarEquiv o hJ hp hq).symm γ := by
  rw [typeFormsBarHodgeStarEquivRestrict, LinearEquiv.ofSubmodules_symm_apply]

/-! ### The conjugate Hodge star of harmonic forms -/

/-- The conjugate Hodge star of a harmonic form of type `(p, q + 1)` in real dimension `2 n` is a
harmonic form of type `(p', q' + 1)`, where `p + p' = n` and `q + 1 + (q' + 1) = n`. -/
theorem typeFormsBarHodgeStarEquiv_mem_delBarHarmonicTypeForms
    (o : Manifold.Orientation I M (Fin (2 * n)))
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p + p' = n)
    (hq : q + 1 + (q' + 1) = n) (hkl : p + q + 1 + l = 2 * n) (hkl' : p' + q' + 1 + l' = 2 * n)
    {β : J.typeForms (F := ℂ) p (q + 1)} (hβ : β ∈ J.delBarHarmonicTypeForms o hkl) :
    J.typeFormsBarHodgeStarEquiv o hJ hp hq β ∈ J.delBarHarmonicTypeForms o hkl' := by
  obtain ⟨h₁, h₂⟩ := (J.mem_delBarHarmonicTypeForms o hkl _).1 hβ
  obtain rfl : l = p' + q' + 1 := by omega
  obtain rfl : l' = p + (q + 1) := by omega
  rw [mem_delBarHarmonicTypeForms, coe_typeFormsBarHodgeStarEquiv_apply]
  exact ⟨J.delBarCodifferential_barHodgeStar_eq_zero o (by omega) hkl' h₂,
    J.delBar_barHodgeStar_eq_zero o hkl h₁⟩

/-- **The conjugate Hodge star on harmonic forms.** For a smooth almost complex structure `J`
skew-adjoint for the metric at every point, on an oriented manifold of real dimension `2 n`, the
conjugate Hodge star `barStar β = ⋆(conj β)` is a conjugate-linear isomorphism from the harmonic
forms of type `(p, q + 1)` onto the harmonic forms of type `(p', q' + 1)`, where `p' = n - p` and
`q' + 1 = n - (q + 1)`: it exchanges `∂bar` and `∂bar*` up to sign
(`TauCeti.SmoothAlmostComplexStructure.barHodgeStar_delBar`,
`TauCeti.SmoothAlmostComplexStructure.barHodgeStar_delBarCodifferential`). It is the restriction
of `TauCeti.SmoothAlmostComplexStructure.typeFormsBarHodgeStarEquiv`. Its inverse is
`(-1) ^ (k l) barStar` in degrees `k = p + q + 1` and `l = p' + q' + 1`
(`TauCeti.SmoothAlmostComplexStructure.delBarHarmonicTypeFormsBarHodgeStarEquiv_symm_apply`). The
metric enters through `⋆`; neither compactness nor integrability of `J` is needed. -/
def delBarHarmonicTypeFormsBarHodgeStarEquiv (o : Manifold.Orientation I M (Fin (2 * n)))
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p + p' = n)
    (hq : q + 1 + (q' + 1) = n) (hkl : p + q + 1 + l = 2 * n) (hkl' : p' + q' + 1 + l' = 2 * n) :
    J.delBarHarmonicTypeForms o hkl ≃ₗ⋆[ℂ] J.delBarHarmonicTypeForms o hkl' :=
  J.typeFormsBarHodgeStarEquivRestrict o hJ hp hq _ _
    (fun _ ↦ J.typeFormsBarHodgeStarEquiv_mem_delBarHarmonicTypeForms o hJ hp hq hkl hkl')
    fun _ ↦ J.typeFormsBarHodgeStarEquiv_mem_delBarHarmonicTypeForms o hJ (by omega) (by omega)
      hkl' hkl

/-- The conjugate-linear isomorphism
`TauCeti.SmoothAlmostComplexStructure.delBarHarmonicTypeFormsBarHodgeStarEquiv` is the conjugate
Hodge star on the underlying forms. -/
@[simp]
theorem coe_delBarHarmonicTypeFormsBarHodgeStarEquiv_apply
    (o : Manifold.Orientation I M (Fin (2 * n)))
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p + p' = n)
    (hq : q + 1 + (q' + 1) = n) (hkl : p + q + 1 + l = 2 * n) (hkl' : p' + q' + 1 + l' = 2 * n)
    (β : J.delBarHarmonicTypeForms o hkl) :
    ((J.delBarHarmonicTypeFormsBarHodgeStarEquiv o hJ hp hq hkl hkl' β :
        J.typeForms (F := ℂ) p' (q' + 1)) : SmoothForm I M ℂ (p' + (q' + 1))) =
      barHodgeStar o (by omega) ((β : J.typeForms (F := ℂ) p (q + 1)) :
        SmoothForm I M ℂ (p + (q + 1))) := by
  rw [delBarHarmonicTypeFormsBarHodgeStarEquiv, coe_typeFormsBarHodgeStarEquivRestrict_apply,
    coe_typeFormsBarHodgeStarEquiv_apply]

/-- **The inverse of the conjugate Hodge star on harmonic forms** is `(-1) ^ (k l)` times the
conjugate Hodge star in the other direction, in degrees `k = p + q + 1` and `l = p' + q' + 1`. -/
@[simp]
theorem delBarHarmonicTypeFormsBarHodgeStarEquiv_symm_apply
    (o : Manifold.Orientation I M (Fin (2 * n)))
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p + p' = n)
    (hq : q + 1 + (q' + 1) = n) (hkl : p + q + 1 + l = 2 * n) (hkl' : p' + q' + 1 + l' = 2 * n)
    (γ : J.delBarHarmonicTypeForms o hkl') :
    (J.delBarHarmonicTypeFormsBarHodgeStarEquiv o hJ hp hq hkl hkl').symm γ =
      ((-1 : ℂ) ^ ((p + (q + 1)) * (p' + (q' + 1)))) •
        J.delBarHarmonicTypeFormsBarHodgeStarEquiv o hJ (by omega) (by omega) hkl' hkl γ := by
  refine Subtype.ext ?_
  rw [delBarHarmonicTypeFormsBarHodgeStarEquiv, delBarHarmonicTypeFormsBarHodgeStarEquiv,
    coe_typeFormsBarHodgeStarEquivRestrict_symm_apply, Submodule.coe_smul,
    coe_typeFormsBarHodgeStarEquivRestrict_apply, typeFormsBarHodgeStarEquiv_symm_apply]

/-- **The square of the conjugate Hodge star on harmonic forms**: going from type `(p, q + 1)` to
type `(p', q' + 1)` and back multiplies a harmonic form by `(-1) ^ (k l)`, in degrees
`k = p + q + 1` and `l = p' + q' + 1`. -/
@[simp]
theorem delBarHarmonicTypeFormsBarHodgeStarEquiv_apply_apply
    (o : Manifold.Orientation I M (Fin (2 * n)))
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p + p' = n)
    (hq : q + 1 + (q' + 1) = n) (hkl : p + q + 1 + l = 2 * n) (hkl' : p' + q' + 1 + l' = 2 * n)
    (β : J.delBarHarmonicTypeForms o hkl) :
    J.delBarHarmonicTypeFormsBarHodgeStarEquiv o hJ (by omega) (by omega) hkl' hkl
        (J.delBarHarmonicTypeFormsBarHodgeStarEquiv o hJ hp hq hkl hkl' β) =
      ((-1 : ℂ) ^ ((p + (q + 1)) * (p' + (q' + 1)))) • β := by
  refine Subtype.ext ?_
  rw [delBarHarmonicTypeFormsBarHodgeStarEquiv, delBarHarmonicTypeFormsBarHodgeStarEquiv,
    coe_typeFormsBarHodgeStarEquivRestrict_apply, Submodule.coe_smul,
    coe_typeFormsBarHodgeStarEquivRestrict_apply, typeFormsBarHodgeStarEquiv_apply_apply]

/-- **Serre symmetry of the harmonic forms of each type**: in real dimension `2 n`, for `J`
skew-adjoint for the metric at every point, the harmonic forms of types `(p, q + 1)` and
`(n - p, n - (q + 1))` have the same dimension, through the conjugate Hodge star
(`TauCeti.SmoothAlmostComplexStructure.delBarHarmonicTypeFormsBarHodgeStarEquiv`). -/
theorem finrank_delBarHarmonicTypeForms_eq (o : Manifold.Orientation I M (Fin (2 * n)))
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p + p' = n)
    (hq : q + 1 + (q' + 1) = n) (hkl : p + q + 1 + l = 2 * n) (hkl' : p' + q' + 1 + l' = 2 * n) :
    Module.finrank ℂ (J.delBarHarmonicTypeForms o hkl) =
      Module.finrank ℂ (J.delBarHarmonicTypeForms o hkl') :=
  (J.delBarHarmonicTypeFormsBarHodgeStarEquiv o hJ hp hq hkl hkl').finrank_eqₛₗ

/-! ### Holomorphic forms and harmonic forms of top antiholomorphic degree -/

/-- The conjugate Hodge star of a `∂bar`-closed form of type `(p, 0)` in real dimension `2 n` is a
harmonic form of type `(p', q' + 1)`, where `p + p' = n` and `q' + 1 = n`. -/
theorem typeFormsBarHodgeStarEquiv_mem_delBarHarmonicTypeForms_of_mem_ker
    (o : Manifold.Orientation I M (Fin (2 * n)))
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p + p' = n)
    (hq : q' + 1 = n) (hkl' : p' + q' + 1 + l' = 2 * n) {β : J.typeForms (F := ℂ) p 0}
    (hβ : β ∈ LinearMap.ker (J.delBarType (F := ℂ) p 0)) :
    J.typeFormsBarHodgeStarEquiv o hJ hp ((zero_add _).trans hq) β ∈
      J.delBarHarmonicTypeForms o hkl' := by
  have hβ' : J.delBar (β : SmoothForm I M ℂ (p + 0)) = 0 := by
    have h := congrArg Subtype.val (LinearMap.mem_ker.1 hβ)
    rwa [coe_delBarType, Submodule.coe_zero] at h
  obtain rfl : p = l' := by omega
  rw [mem_delBarHarmonicTypeForms, coe_typeFormsBarHodgeStarEquiv_apply]
  refine ⟨J.delBarCodifferential_barHodgeStar_eq_zero o (by omega) hkl' hβ', ?_⟩
  -- `∂bar` of the star has type `(p', q' + 2)`, and `q' + 2 > n`.
  rw [← coe_typeFormsBarHodgeStarEquiv_apply _ o hJ hp ((zero_add _).trans hq)]
  exact ((J.mem_typeForms _ _ _).1 (J.typeFormsBarHodgeStarEquiv o hJ hp _ β).property
    ).delBar.eq_zero_of_finrank_lt_two_mul_right
      ((o.card_eq.symm.trans (Fintype.card_fin _)).trans_lt (by omega))

/-- The conjugate Hodge star of a harmonic form of type `(p', q' + 1)` with `q' + 1 = n`, in real
dimension `2 n`, is a `∂bar`-closed form of type `(p, 0)`, where `p + p' = n`. -/
theorem typeFormsBarHodgeStarEquiv_mem_ker_of_mem_delBarHarmonicTypeForms
    (o : Manifold.Orientation I M (Fin (2 * n)))
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p + p' = n)
    (hq : q' + 1 = n) (hkl' : p' + q' + 1 + l' = 2 * n) {γ : J.typeForms (F := ℂ) p' (q' + 1)}
    (hγ : γ ∈ J.delBarHarmonicTypeForms o hkl') :
    J.typeFormsBarHodgeStarEquiv o hJ ((add_comm _ _).trans hp) ((add_zero _).trans hq) γ ∈
      LinearMap.ker (J.delBarType (F := ℂ) p 0) := by
  obtain ⟨h₁, -⟩ := (J.mem_delBarHarmonicTypeForms o hkl' _).1 hγ
  obtain rfl : p = l' := by omega
  refine LinearMap.mem_ker.2 <| Subtype.ext <| (J.coe_delBarType _ _ _).trans ?_
  rw [coe_typeFormsBarHodgeStarEquiv_apply]
  exact J.delBar_barHodgeStar_eq_zero o hkl' h₁

/-- **The conjugate Hodge star from `∂bar`-closed forms of type `(p, 0)`.** For a smooth almost
complex structure `J` skew-adjoint for the metric at every point, on an oriented manifold of real
dimension `2 n`, the conjugate Hodge star is a conjugate-linear isomorphism from the `∂bar`-closed
forms of type `(p, 0)` onto the harmonic forms of type `(p', n)`, where `p' = n - p`. It is the
restriction of `TauCeti.SmoothAlmostComplexStructure.typeFormsBarHodgeStarEquiv`. Its inverse is
`(-1) ^ (k l)` times the conjugate Hodge star, in degrees `k = p` and `l = p' + n`
(`TauCeti.SmoothAlmostComplexStructure.coe_kerDelBarTypeZeroBarHodgeStarEquiv_symm_apply`). On a
complex manifold the `∂bar`-closed forms of type `(p, 0)` are the holomorphic `p`-forms. -/
def kerDelBarTypeZeroBarHodgeStarEquiv (o : Manifold.Orientation I M (Fin (2 * n)))
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p + p' = n)
    (hq : q' + 1 = n) (hkl' : p' + q' + 1 + l' = 2 * n) :
    LinearMap.ker (J.delBarType (F := ℂ) p 0) ≃ₗ⋆[ℂ] J.delBarHarmonicTypeForms o hkl' :=
  J.typeFormsBarHodgeStarEquivRestrict o hJ hp ((zero_add _).trans hq) _ _
    (fun _ ↦ J.typeFormsBarHodgeStarEquiv_mem_delBarHarmonicTypeForms_of_mem_ker o hJ hp hq hkl')
    fun _ ↦ J.typeFormsBarHodgeStarEquiv_mem_ker_of_mem_delBarHarmonicTypeForms o hJ hp hq hkl'

/-- The conjugate-linear isomorphism
`TauCeti.SmoothAlmostComplexStructure.kerDelBarTypeZeroBarHodgeStarEquiv` is the conjugate Hodge
star on the underlying forms. -/
@[simp]
theorem coe_kerDelBarTypeZeroBarHodgeStarEquiv_apply (o : Manifold.Orientation I M (Fin (2 * n)))
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p + p' = n)
    (hq : q' + 1 = n) (hkl' : p' + q' + 1 + l' = 2 * n)
    (β : LinearMap.ker (J.delBarType (F := ℂ) p 0)) :
    ((J.kerDelBarTypeZeroBarHodgeStarEquiv o hJ hp hq hkl' β :
        J.typeForms (F := ℂ) p' (q' + 1)) : SmoothForm I M ℂ (p' + (q' + 1))) =
      barHodgeStar o (by omega) ((β : J.typeForms (F := ℂ) p 0) : SmoothForm I M ℂ (p + 0)) := by
  rw [kerDelBarTypeZeroBarHodgeStarEquiv, coe_typeFormsBarHodgeStarEquivRestrict_apply,
    coe_typeFormsBarHodgeStarEquiv_apply]

/-- **The inverse of the conjugate Hodge star from `∂bar`-closed forms of type `(p, 0)`** is
`(-1) ^ (k l)` times the conjugate Hodge star, in degrees `k = p` and `l = p' + q' + 1`. -/
@[simp]
theorem coe_kerDelBarTypeZeroBarHodgeStarEquiv_symm_apply
    (o : Manifold.Orientation I M (Fin (2 * n)))
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p + p' = n)
    (hq : q' + 1 = n) (hkl' : p' + q' + 1 + l' = 2 * n) (γ : J.delBarHarmonicTypeForms o hkl') :
    (((J.kerDelBarTypeZeroBarHodgeStarEquiv o hJ hp hq hkl').symm γ :
        J.typeForms (F := ℂ) p 0) : SmoothForm I M ℂ (p + 0)) =
      (-1 : ℝ) ^ ((p + 0) * (p' + (q' + 1))) • barHodgeStar o (by omega)
        ((γ : J.typeForms (F := ℂ) p' (q' + 1)) : SmoothForm I M ℂ (p' + (q' + 1))) := by
  rw [kerDelBarTypeZeroBarHodgeStarEquiv, coe_typeFormsBarHodgeStarEquivRestrict_symm_apply,
    typeFormsBarHodgeStarEquiv_symm_apply, Submodule.coe_smul, coe_typeFormsBarHodgeStarEquiv_apply,
    neg_one_pow_smul_eq_neg_one_pow_smul ℝ (S := ℂ)]

/-- **Serre symmetry between `∂bar`-closed forms of type `(p, 0)` and harmonic forms of type
`(n - p, n)`**, in real dimension `2 n`, for `J` skew-adjoint for the metric at every point,
through the conjugate Hodge star
(`TauCeti.SmoothAlmostComplexStructure.kerDelBarTypeZeroBarHodgeStarEquiv`). -/
theorem finrank_ker_delBarType_zero_eq_finrank_delBarHarmonicTypeForms
    (o : Manifold.Orientation I M (Fin (2 * n)))
    (hJ : ∀ x (u v : TangentSpace I x), ⟪J x u, v⟫ = -⟪u, J x v⟫) (hp : p + p' = n)
    (hq : q' + 1 = n) (hkl' : p' + q' + 1 + l' = 2 * n) :
    Module.finrank ℂ (LinearMap.ker (J.delBarType (F := ℂ) p 0)) =
      Module.finrank ℂ (J.delBarHarmonicTypeForms o hkl') :=
  (J.kerDelBarTypeZeroBarHodgeStarEquiv o hJ hp hq hkl').finrank_eqₛₗ

end Bidegree

end SmoothAlmostComplexStructure

end TauCeti
