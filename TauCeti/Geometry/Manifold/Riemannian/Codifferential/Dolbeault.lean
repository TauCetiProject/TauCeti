/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Codifferential.Complex
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic
import TauCeti.Algebra.Ring.Parity
import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType.Vanishing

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

## Main definitions

* `TauCeti.SmoothAlmostComplexStructure.delCodifferential J o hkl`: `∂* = ± ⋆ ∂bar ⋆`.
* `TauCeti.SmoothAlmostComplexStructure.delBarCodifferential J o hkl`: `∂bar* = ± ⋆ ∂ ⋆`.
* `TauCeti.SmoothAlmostComplexStructure.delBarHarmonicTypeForms J o hkl`: the `∂bar`-harmonic
  forms of type `(p, q + 1)`, killed by `∂bar*` and `∂bar`.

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

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter VI, §5, (5.2)–(5.3) (the
  formal adjoints `∂* = -⋆ ∂bar ⋆` and `∂bar* = -⋆ ∂ ⋆` for the complex-linear star).
* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer, 2005, Section 3.2.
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

end Bidegree

end SmoothAlmostComplexStructure

end TauCeti
