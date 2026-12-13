/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Deformation
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The Böhm–Wilking discrepancy

Let `V` be a finite-dimensional real inner product space of dimension `n` with inner product `g`,
let `Q = reactionTensor` be the reaction term of the curvature evolution `R' = Q(R)` under Ricci
flow, and `B = reactionBilinear V` its polarization. Böhm and Wilking deform an algebraic
curvature tensor by `ℓ_(a,b)(r) = r + k ⊙ g`, adding a Kulkarni–Nomizu product with the inner
product (`TauCeti.FourTensor.boehmWilkingDeformation_apply_eq_add_kulkarniNomizu`, with
`k = b Ric₀ + (a Scal / n) g`). From the reaction on such products
(`TauCeti.FourTensor.reactionBilinear_kulkarniNomizu_innerₗ_right`,
`TauCeti.FourTensor.reactionTensor_kulkarniNomizu_innerₗ`) this file derives their formula for
the discrepancy between `Q` and its conjugate by `ℓ_(a,b)`, the identity that transports
`Q`-invariant cones `C` to `Q`-invariant cones `ℓ_(a,b)(C)`.

For `X = Q / 2`, the discrepancy is `D_(a,b)(r) = ℓ_(a,b)⁻¹ X(ℓ_(a,b) r) - X(r)`
(`TauCeti.FourTensor.boehmWilkingDiscrepancy`), so that `ℓ_(a,b)⁻¹ Q(ℓ_(a,b) r) = Q(r) + 2 D`.
For `n ≥ 3`, nonzero eigenfactors and algebraic `r`,
`D_(a,b)(r) = ((n - 2) b² - 2 (a - b)) Ric₀ ∧ Ric₀ + 2 a Ric ∧ Ric + 2 b² Ric₀² ∧ id + κ I`
with `κ = tr(Ric₀♯ Ric₀♯) / (n (1 + 2 (n - 1) a)) · (n b² (1 - 2 b) - 2 (a - b) (1 - 2 b + n b²))`
and `I` the constant-curvature tensor. It is stated for four-tensors, with `A ∧ B` written as
`(A ⊙ B) / 2` (`TauCeti.FourTensor.boehmWilkingDiscrepancy_eq`), and for bivector operators
(`TauCeti.FourTensor.curvatureEndomorphism_boehmWilkingDiscrepancy`). The discrepancy depends
only on the Ricci tensor of `r`, not on its Weyl part.

On the parameter curve `2 a = 2 b + (n - 2) b²` the `Ric₀ ∧ Ric₀` term drops out. All the
remaining terms are diagonal in an orthonormal eigenbasis `e` of the Ricci tensor, so the
discrepancy is a combination of the plane curvature tensors `planeCurvature (e i) (e j)`, which
for `i ≠ j` are curvature tensors of `S² × ℝⁿ⁻²`. When `Ric ≥ 0` and
`0 ≤ b ≤ (√(2 n (n - 2) + 4) - 2) / (n (n - 2))` every coefficient is nonnegative. This is the
computation behind Böhm and Wilking's transport of invariant cones.

## Main definitions

* `TauCeti.FourTensor.boehmWilkingDiscrepancy`: the discrepancy `D_(a,b)`.

## Main results

* `TauCeti.FourTensor.reactionTensor_boehmWilkingDeformation`,
  `TauCeti.FourTensor.boehmWilkingDeformationEquiv_symm_reactionTensor`,
  `TauCeti.FourTensor.boehmWilkingDiscrepancy_eq`, and
  `TauCeti.FourTensor.curvatureEndomorphism_boehmWilkingDiscrepancy`.
* `TauCeti.FourTensor.IsAlgebraicCurvature.boehmWilkingDiscrepancy`: the discrepancy of an
  algebraic curvature tensor is an algebraic curvature tensor.
* `TauCeti.FourTensor.boehmWilking_denominators_pos_of_two_mul_eq`: on the parameter curve with
  `0 ≤ b`, the denominators `1 + 2 (n - 1) a` and `1 + (n - 2) b` are positive.
* `TauCeti.FourTensor.boehmWilkingDiscrepancy_eq_of_two_mul_eq`: the discrepancy formula on the
  parameter curve `2 a = 2 b + (n - 2) b²`.
* `TauCeti.FourTensor.exists_boehmWilkingDiscrepancy_eq_sum_planeCurvature`: for
  `2 a = 2 b + (n - 2) b²` with `0 ≤ b ≤ (√(2 n (n - 2) + 4) - 2) / (n (n - 2))` and nonnegative
  Ricci curvature, the discrepancy is a nonnegative combination of the plane curvature tensors of
  an orthonormal eigenbasis of the Ricci tensor.

## References

* C. Böhm and B. Wilking, *Manifolds with positive curvature operators are space forms*, Ann. of
  Math. (2) 167 (2008), 1079–1097, Section 2, Theorem 2, and Section 3, Proposition 3.2.
* R. S. Hamilton, *Four-manifolds with positive curvature operator*, J. Differential Geom. 24
  (1986), 153–179, Section 2.
-/

public section

open LinearMap (BilinForm)
open scoped InnerProductSpace

noncomputable section

namespace TauCeti.FourTensor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The Böhm–Wilking discrepancy -/

/-- The reaction tensor of a Böhm–Wilking deformation `ℓ_(a,b)(r) = r + k ⊙ g`, where
`k = b Ric₀ + (a Scal / n) g`, of an algebraic curvature tensor `r` in dimension `n ≠ 2`:
`Q(ℓ_(a,b) r) = Q(r) + 2 (r(k) ⊙ g + k ⊙ Ric(r)) + Q(k ⊙ g)`. -/
theorem reactionTensor_boehmWilkingDeformation {r : FourTensor V} (hr : IsAlgebraicCurvature r)
    (hn : Module.finrank ℝ V ≠ 2) (a b : ℝ) :
    reactionTensor (boehmWilkingDeformation a b r) = reactionTensor r +
      (2 : ℝ) • (kulkarniNomizu (curvatureAction r (b • tracelessRicci r +
          (a * scalar r / Module.finrank ℝ V) • innerₗ V)) (innerₗ V) +
        kulkarniNomizu (b • tracelessRicci r + (a * scalar r / Module.finrank ℝ V) • innerₗ V)
          (ricci r)) +
      reactionTensor (kulkarniNomizu (b • tracelessRicci r +
        (a * scalar r / Module.finrank ℝ V) • innerₗ V) (innerₗ V)) := by
  rw [boehmWilkingDeformation_apply_eq_add_kulkarniNomizu hn, reactionTensor_add,
    reactionBilinear_kulkarniNomizu_innerₗ_right hr ((hr.isSymm_tracelessRicci.smul b).add
      ((BilinForm.isSymm_iff.mpr isSymm_inner).smul _))]

variable (V) in
/-- The **Böhm–Wilking discrepancy** `D_(a,b)(r) = ℓ_(a,b)⁻¹ X(ℓ_(a,b) r) - X(r)` of the vector
field `X = Q / 2`, where `Q = reactionTensor` and `ℓ_(a,b) = boehmWilkingDeformation a b`. It
measures how far the deformation `ℓ_(a,b)` is from intertwining the reaction ODE `R' = Q(R)`
with itself: `ℓ_(a,b)⁻¹ Q(ℓ_(a,b) r) = Q(r) + 2 D_(a,b)(r)`
(`TauCeti.FourTensor.boehmWilkingDeformationEquiv_symm_reactionTensor`). The inverse is written
as `ℓ_(-a / (1 + 2 (n - 1) a), -b / (1 + (n - 2) b))`, which inverts `ℓ_(a,b)` whenever both
eigenfactors `1 + 2 (n - 1) a` and `1 + (n - 2) b` are nonzero. -/
def boehmWilkingDiscrepancy (a b : ℝ) (r : FourTensor V) : FourTensor V :=
  (1 / 2 : ℝ) • (boehmWilkingDeformation (-a / (1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a))
      (-b / (1 + ((Module.finrank ℝ V : ℝ) - 2) * b))
      (reactionTensor (boehmWilkingDeformation a b r)) - reactionTensor r)

/-- Definition of `boehmWilkingDiscrepancy V a b r`. -/
theorem boehmWilkingDiscrepancy_def (a b : ℝ) (r : FourTensor V) :
    boehmWilkingDiscrepancy V a b r =
      (1 / 2 : ℝ) • (boehmWilkingDeformation (-a / (1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a))
        (-b / (1 + ((Module.finrank ℝ V : ℝ) - 2) * b))
        (reactionTensor (boehmWilkingDeformation a b r)) - reactionTensor r) := (rfl)

/-- For nonzero eigenfactors, the inverse Böhm–Wilking deformation carries the reaction of the
deformed tensor to the reaction plus twice the discrepancy:
`ℓ_(a,b)⁻¹ Q(ℓ_(a,b) r) = Q(r) + 2 D_(a,b)(r)`. -/
theorem boehmWilkingDeformationEquiv_symm_reactionTensor {a b : ℝ}
    (ha : 1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a ≠ 0)
    (hb : 1 + ((Module.finrank ℝ V : ℝ) - 2) * b ≠ 0) (r : FourTensor V) :
    (boehmWilkingDeformationEquiv ha hb).symm (reactionTensor (boehmWilkingDeformation a b r)) =
      reactionTensor r + (2 : ℝ) • boehmWilkingDiscrepancy V a b r := by
  rw [boehmWilkingDiscrepancy_def, smul_smul, boehmWilkingDeformationEquiv_symm_apply]
  norm_num

/-- **The Böhm–Wilking discrepancy formula** (Böhm–Wilking, Theorem 2). For an algebraic curvature
tensor `r` on an `n`-dimensional space, `n ≥ 3`, and nonzero eigenfactors
`1 + 2 (n - 1) a` and `1 + (n - 2) b`,
`D_(a,b)(r) = ((n - 2) b² - 2 (a - b)) / 2 · Ric₀ ⊙ Ric₀ + a · Ric ⊙ Ric + b² · Ric₀² ⊙ g + κ I`,
where `Ric₀² = ⟪Ric₀♯ Ric₀♯ ·, ·⟫`, `I` is the constant-curvature tensor and
`κ = tr(Ric₀♯ Ric₀♯) / (n (1 + 2 (n - 1) a)) · (n b² (1 - 2 b) - 2 (a - b) (1 - 2 b + n b²))`.
In particular `D_(a,b)(r)` depends only on the Ricci tensor of `r`, not on its Weyl part. Since
the bivector operator of `A ⊙ B` is `2 A♯ ∧ B♯`, this is the operator identity of
`TauCeti.FourTensor.curvatureEndomorphism_boehmWilkingDiscrepancy`. -/
theorem boehmWilkingDiscrepancy_eq {r : FourTensor V} (hr : IsAlgebraicCurvature r)
    (hn : 2 < Module.finrank ℝ V) {a b : ℝ}
    (ha : 1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a ≠ 0)
    (hb : 1 + ((Module.finrank ℝ V : ℝ) - 2) * b ≠ 0) :
    boehmWilkingDiscrepancy V a b r =
      ((((Module.finrank ℝ V : ℝ) - 2) * b ^ 2 - 2 * (a - b)) / 2) •
          kulkarniNomizu (tracelessRicci r) (tracelessRicci r) +
        a • kulkarniNomizu (ricci r) (ricci r) +
        b ^ 2 • kulkarniNomizu ((innerₗ V).comp
          (tracelessRicciEndomorphism r ∘ₗ tracelessRicciEndomorphism r)) (innerₗ V) +
        (LinearMap.trace ℝ V (tracelessRicciEndomorphism r ∘ₗ tracelessRicciEndomorphism r) /
            (Module.finrank ℝ V * (1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a)) *
          (Module.finrank ℝ V * b ^ 2 * (1 - 2 * b) -
            2 * (a - b) * (1 - 2 * b + Module.finrank ℝ V * b ^ 2))) • constantCurvature V := by
  have hn0 : (Module.finrank ℝ V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (Module.finrank ℝ V : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by norm_cast; omega)
  have hn2 : (Module.finrank ℝ V : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by norm_cast; omega)
  -- Write `ℓ_(a,b) r = r + k ⊙ g` and let `m` be its Ricci form.
  obtain ⟨k, hk_def⟩ : ∃ k : BilinForm ℝ V,
      k = b • tracelessRicci r + (a * scalar r / Module.finrank ℝ V) • innerₗ V := ⟨_, rfl⟩
  have hk : k.IsSymm :=
    hk_def ▸ (hr.isSymm_tracelessRicci.smul b).add ((BilinForm.isSymm_iff.mpr isSymm_inner).smul _)
  have hA : curvatureAction (boehmWilkingDeformation a b r) =
      curvatureAction r + curvatureAction (kulkarniNomizu k (innerₗ V)) := by
    rw [hk_def, boehmWilkingDeformation_apply_eq_add_kulkarniNomizu hn.ne', map_add]
  obtain ⟨m, hm_def⟩ : ∃ m : BilinForm ℝ V, m = ricci (boehmWilkingDeformation a b r) :=
    ⟨_, rfl⟩
  have hm : m = (1 + ((Module.finrank ℝ V : ℝ) - 2) * b) • tracelessRicci r +
      ((1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a) * scalar r / Module.finrank ℝ V) •
        innerₗ V := hm_def ▸ ricci_boehmWilkingDeformation a b r
  have hmsymm : m.IsSymm := hm_def ▸ (hr.boehmWilkingDeformation a b).isSymm_ricci
  have hρ : ricci r = tracelessRicci r + (scalar r / Module.finrank ℝ V) • innerₗ V := by
    rw [tracelessRicci_apply]; exact (sub_add_cancel (G := BilinForm ℝ V) _ _).symm
  -- Expand the inverse deformation through the Ricci and scalar contractions of `Q(ℓ_(a,b) r)`,
  -- and every reaction and action term through the contraction formulas above.
  rw [boehmWilkingDiscrepancy_def, boehmWilkingDeformation_apply, scalarPart_apply,
    tracelessRicciPart_apply, tracelessRicci_apply,
    (hr.boehmWilkingDeformation a b).ricci_reactionTensor,
    (hr.boehmWilkingDeformation a b).scalar_reactionTensor, ← hm_def,
    hA, LinearMap.add_apply, curvatureAction_kulkarniNomizu_innerₗ hk hmsymm,
    reactionTensor_boehmWilkingDeformation hr hn.ne', ← hk_def,
    reactionTensor_kulkarniNomizu_innerₗ hk, hm, hk_def, hρ]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    curvatureAction_innerₗ, hρ, bilinFormToEnd_innerₗ, tracelessRicciEndomorphism_apply]
  -- Evaluate on four vectors: what remains is an identity of real polynomials in `a`, `b`, `n`,
  -- the scalar curvature, `tr(Ric₀♯ Ric₀♯)` and the values of the bilinear forms involved.
  refine ext_vec fun u v z w ↦ ?_
  simp only [sub_apply, add_apply, smul_apply, kulkarniNomizu_apply, constantCurvature_apply,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul,
    LinearMap.id_comp, LinearMap.comp_id, map_add, map_smul, LinearMap.trace_id,
    LinearMap.BilinForm.trace_bilinFormToEnd, metricTrace_tracelessRicci,
    LinearMap.BilinMap.metricTrace_inner,
    innerₗ_apply_apply, LinearMap.BilinForm.inner_bilinFormToEnd_left, smul_eq_mul]
  generalize hα : 1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a = α at ha ⊢
  generalize hβ : 1 + ((Module.finrank ℝ V : ℝ) - 2) * b = β at hb ⊢
  obtain rfl : a = (α - 1) / (2 * ((Module.finrank ℝ V : ℝ) - 1)) := by
    rw [← hα]; field_simp; ring
  obtain rfl : b = (β - 1) / ((Module.finrank ℝ V : ℝ) - 2) := by
    rw [← hβ]; field_simp; ring
  field_simp
  ring

/-- The Böhm–Wilking discrepancy of an algebraic curvature tensor is an algebraic curvature
tensor. -/
theorem IsAlgebraicCurvature.boehmWilkingDiscrepancy {r : FourTensor V}
    (hr : IsAlgebraicCurvature r) (a b : ℝ) :
    IsAlgebraicCurvature (boehmWilkingDiscrepancy V a b r) := by
  rw [boehmWilkingDiscrepancy_def]
  exact mem_algebraicCurvatureSubmodule.mp <| Submodule.smul_mem _ _ <| Submodule.sub_mem _
    (mem_algebraicCurvatureSubmodule.mpr
      ((hr.boehmWilkingDeformation a b).reactionTensor.boehmWilkingDeformation _ _))
    (mem_algebraicCurvatureSubmodule.mpr hr.reactionTensor)

/-- On the Böhm–Wilking parameter curve `2 a = 2 b + (n - 2) b²` with `2 ≤ n` and `0 ≤ b`, the
denominators `1 + 2 (n - 1) a` and `1 + (n - 2) b` of the discrepancy formula
`TauCeti.FourTensor.boehmWilkingDiscrepancy_eq` and of the inverse of `ℓ_(a,b)` are positive. -/
theorem boehmWilking_denominators_pos_of_two_mul_eq {n a b : ℝ} (hn : 2 ≤ n) (hb : 0 ≤ b)
    (hab : 2 * a = 2 * b + (n - 2) * b ^ 2) :
    0 < 1 + 2 * (n - 1) * a ∧ 0 < 1 + (n - 2) * b := by
  have ha : 0 ≤ a := by nlinarith
  constructor <;> nlinarith

/-- **The Böhm–Wilking discrepancy on the parameter curve** `2 a = 2 b + (n - 2) b²`, along which
the `Ric₀ ⊙ Ric₀` term of `TauCeti.FourTensor.boehmWilkingDiscrepancy_eq` vanishes:
`D_(a,b)(r) = a · Ric ⊙ Ric + b² · Ric₀² ⊙ g + κ I` with
`κ = tr(Ric₀♯ Ric₀♯) b² (2 - 4 b - n (n - 2) b²) / (n (1 + 2 (n - 1) a))`. -/
theorem boehmWilkingDiscrepancy_eq_of_two_mul_eq {r : FourTensor V}
    (hr : IsAlgebraicCurvature r) (hn : 2 < Module.finrank ℝ V) {a b : ℝ}
    (ha : 1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a ≠ 0)
    (hb : 1 + ((Module.finrank ℝ V : ℝ) - 2) * b ≠ 0)
    (hab : 2 * a = 2 * b + ((Module.finrank ℝ V : ℝ) - 2) * b ^ 2) :
    boehmWilkingDiscrepancy V a b r =
      a • kulkarniNomizu (ricci r) (ricci r) +
        b ^ 2 • kulkarniNomizu ((innerₗ V).comp
          (tracelessRicciEndomorphism r ∘ₗ tracelessRicciEndomorphism r)) (innerₗ V) +
        (LinearMap.trace ℝ V (tracelessRicciEndomorphism r ∘ₗ tracelessRicciEndomorphism r) *
            b ^ 2 * (2 - 4 * b - Module.finrank ℝ V * ((Module.finrank ℝ V : ℝ) - 2) * b ^ 2) /
            (Module.finrank ℝ V * (1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a))) •
          constantCurvature V := by
  rw [boehmWilkingDiscrepancy_eq hr hn ha hb,
    show (((Module.finrank ℝ V : ℝ) - 2) * b ^ 2 - 2 * (a - b)) / 2 = 0 by linarith, zero_smul,
    zero_add, show 2 * (a - b) = ((Module.finrank ℝ V : ℝ) - 2) * b ^ 2 by linarith]
  congr 2
  ring

/-- **The Böhm–Wilking discrepancy is a nonnegative combination of plane curvatures**
(Böhm–Wilking, proof of Proposition 3.2). Let `r` be an algebraic curvature tensor with
nonnegative Ricci curvature on a space of dimension `n ≥ 3`, and let `0 ≤ b` and
`2 a = 2 b + (n - 2) b²`. If moreover `n (n - 2) b² + 4 b ≤ 2`, that is
`b ≤ (√(2 n (n - 2) + 4) - 2) / (n (n - 2))`, then there are an orthonormal eigenbasis `e` of the
Ricci tensor, with eigenvalues `ρ`, and coefficients `cᵢⱼ ≥ 0` such that
`D_(a,b)(r) = ∑ᵢ ∑ⱼ cᵢⱼ planeCurvature (e i) (e j)`. -/
theorem exists_boehmWilkingDiscrepancy_eq_sum_planeCurvature {r : FourTensor V}
    (hr : IsAlgebraicCurvature r) (hric : ∀ u, 0 ≤ ricci r u u)
    (hn : 2 < Module.finrank ℝ V) {a b : ℝ} (hb : 0 ≤ b)
    (hab : 2 * a = 2 * b + ((Module.finrank ℝ V : ℝ) - 2) * b ^ 2)
    (hb' : (Module.finrank ℝ V : ℝ) * ((Module.finrank ℝ V : ℝ) - 2) * b ^ 2 + 4 * b ≤ 2) :
    ∃ (e : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V) (ρ : Fin (Module.finrank ℝ V) → ℝ)
      (c : Fin (Module.finrank ℝ V) → Fin (Module.finrank ℝ V) → ℝ),
      (∀ i x, ricci r (e i) x = ρ i * ⟪e i, x⟫_ℝ) ∧ (∀ i j, 0 ≤ c i j) ∧
      boehmWilkingDiscrepancy V a b r = ∑ i, ∑ j, c i j • planeCurvature (e i) (e j) := by
  have hn3 : (3 : ℝ) ≤ Module.finrank ℝ V := by exact_mod_cast hn
  have ha0 : 0 ≤ a := by nlinarith
  obtain ⟨ha, hb0⟩ := boehmWilking_denominators_pos_of_two_mul_eq (by linarith) hb hab
  -- Diagonalize the Ricci endomorphism in an orthonormal basis `e`, with eigenvalues `ρ ≥ 0`.
  have hT := hr.isSymmetric_ricciEndomorphism
  set e := hT.eigenvectorBasis rfl
  set ρ := hT.eigenvalues rfl
  have hric_e (i : Fin (Module.finrank ℝ V)) (x : V) : ricci r (e i) x = ρ i * ⟪e i, x⟫_ℝ := by
    rw [← inner_ricciEndomorphism_left, hT.apply_eigenvectorBasis, real_inner_smul_left,
      RCLike.ofReal_real_eq_id, id]
  have hρ (i) : 0 ≤ ρ i := by
    simpa [hric_e, real_inner_self_eq_norm_sq, e.orthonormal.1 i] using hric (e i)
  -- The trace-free Ricci endomorphism has eigenvalues `μ i = ρ i - Scal / n` in the same basis.
  set μ : Fin (Module.finrank ℝ V) → ℝ := fun i ↦ ρ i - scalar r / Module.finrank ℝ V
  have hT₀ (i) : tracelessRicciEndomorphism r (e i) = μ i • e i :=
    ext_inner_right ℝ fun y ↦ by rw [inner_tracelessRicciEndomorphism_left,
      tracelessRicci_apply_apply, hric_e, real_inner_smul_left]; ring
  have hsq_e (i) (x : V) : (innerₗ V).comp
      (tracelessRicciEndomorphism r ∘ₗ tracelessRicciEndomorphism r) (e i) x =
        μ i ^ 2 * ⟪e i, x⟫_ℝ := by
    simp [hT₀]; ring
  have hg_e (i) (x : V) : innerₗ V (e i) x = 1 * ⟪e i, x⟫_ℝ := by simp
  -- The coefficient of the round tensor is nonnegative by the bound on `b`.
  set κ := LinearMap.trace ℝ V (tracelessRicciEndomorphism r ∘ₗ tracelessRicciEndomorphism r) *
      b ^ 2 * (2 - 4 * b - Module.finrank ℝ V * ((Module.finrank ℝ V : ℝ) - 2) * b ^ 2) /
      (Module.finrank ℝ V * (1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a)) with hκ
  have hκ0 : 0 ≤ κ := by
    have htrace : 0 ≤ LinearMap.trace ℝ V
        (tracelessRicciEndomorphism r ∘ₗ tracelessRicciEndomorphism r) := by
      rw [LinearMap.trace_eq_sum_inner _ e]
      exact Finset.sum_nonneg fun i _ ↦ by
        simpa [hT₀, real_inner_smul_right, e.orthonormal.1 i] using mul_self_nonneg (μ i)
    exact div_nonneg (mul_nonneg (mul_nonneg htrace (sq_nonneg b)) (by linarith))
      (mul_nonneg (by linarith) ha.le)
  refine ⟨e, ρ, fun i j ↦ a * ρ i * ρ j + b ^ 2 * μ i ^ 2 + κ / 2, hric_e,
    fun i j ↦ by have := hρ i; have := hρ j; positivity, ?_⟩
  rw [boehmWilkingDiscrepancy_eq_of_two_mul_eq hr hn ha.ne' hb0.ne' hab, ← hκ,
    constantCurvature_eq_half_smul_kulkarniNomizu,
    kulkarniNomizu_eq_sum_planeCurvature e hric_e hric_e,
    kulkarniNomizu_eq_sum_planeCurvature e hsq_e hg_e,
    kulkarniNomizu_eq_sum_planeCurvature e hg_e hg_e]
  simp only [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← add_smul]
  -- Each summand is `cᵢⱼ • planeCurvature (e i) (e j)`; compare the scalar coefficients.
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by congr 1; ring

/-- **The Böhm–Wilking discrepancy formula, operator form** (Böhm–Wilking, Theorem 2). On
bivectors, with `Ric♯` and `Ric₀♯` the Ricci and trace-free Ricci endomorphisms and `A ∧ B`
the operator `exteriorPower.symmMap₂ A B`,
`D_(a,b)(R) = ((n - 2) b² - 2 (a - b)) Ric₀ ∧ Ric₀ + 2 a Ric ∧ Ric + 2 b² Ric₀² ∧ id + κ I`
with `I = id` and `κ` as in `TauCeti.FourTensor.boehmWilkingDiscrepancy_eq`. -/
theorem curvatureEndomorphism_boehmWilkingDiscrepancy {r : FourTensor V}
    (hr : IsAlgebraicCurvature r) (hn : 2 < Module.finrank ℝ V) {a b : ℝ}
    (ha : 1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a ≠ 0)
    (hb : 1 + ((Module.finrank ℝ V : ℝ) - 2) * b ≠ 0) :
    curvatureEndomorphism (boehmWilkingDiscrepancy V a b r) =
      (((Module.finrank ℝ V : ℝ) - 2) * b ^ 2 - 2 * (a - b)) •
          exteriorPower.symmMap₂ (tracelessRicciEndomorphism r) (tracelessRicciEndomorphism r) +
        (2 * a) • exteriorPower.symmMap₂ (ricciEndomorphism r) (ricciEndomorphism r) +
        (2 * b ^ 2) • exteriorPower.symmMap₂
          (tracelessRicciEndomorphism r ∘ₗ tracelessRicciEndomorphism r) LinearMap.id +
        (LinearMap.trace ℝ V (tracelessRicciEndomorphism r ∘ₗ tracelessRicciEndomorphism r) /
            (Module.finrank ℝ V * (1 + 2 * ((Module.finrank ℝ V : ℝ) - 1) * a)) *
          (Module.finrank ℝ V * b ^ 2 * (1 - 2 * b) -
            2 * (a - b) * (1 - 2 * b + Module.finrank ℝ V * b ^ 2))) • LinearMap.id := by
  rw [boehmWilkingDiscrepancy_eq hr hn ha hb]
  simp only [map_add, map_smul, curvatureEndomorphism_kulkarniNomizu,
    curvatureEndomorphism_constantCurvature, LinearMap.bilinFormToEnd_innerₗ_comp,
    bilinFormToEnd_innerₗ, ← tracelessRicciEndomorphism_apply, ← ricciEndomorphism_apply,
    smul_smul]
  module

end TauCeti.FourTensor
