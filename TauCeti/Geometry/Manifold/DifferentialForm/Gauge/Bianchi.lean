/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Curvature
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Squared
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.MapCoeff
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Assoc

/-!
# The square of the covariant exterior derivative and the Bianchi identity

Let `A` be a `𝔨`-valued `1`-form, the connection `d + A` of a trivial principal bundle, or the
connection form of a principal bundle on its total space. Its covariant exterior derivative
`d_A α = dα + [A ∧ α]` acts on `𝔨`-valued forms of every degree
(`TauCeti.gaugeCovariantExtDeriv`). For a bracket `β` which is skew-symmetric and satisfies the
Jacobi identity this file proves:

* the graded Jacobi identity `[A ∧ [A ∧ α]] = ½ [[A ∧ A] ∧ α]` for a `1`-form `A` and a form `α`
  of any degree (`TauCeti.SmoothForm.wedgeWith_wedgeWith_self`), and its special case
  `[A ∧ [A ∧ A]] = 0` (`TauCeti.SmoothForm.wedgeWith_wedgeWith_self_self`);
* the square of the covariant exterior derivative is the curvature,
  `d_A (d_A α) = [F_A ∧ α]` in every degree
  (`TauCeti.gaugeCovariantExtDeriv_gaugeCovariantExtDeriv`), with `F_A = dA + ½ [A ∧ A]`;
* the **Bianchi identity** `d_A F_A = 0`, that is `dF_A = [F_A ∧ A]`
  (`TauCeti.gaugeCovariantExtDeriv_gaugeCurvature`), so a curvature with central values is closed
  (`TauCeti.mextDerivₗ_gaugeCurvature_eq_zero_of_apply_eq_zero`). In particular `dF_A` vanishes on
  vectors on which `A` vanishes (`TauCeti.mextDerivₗ_gaugeCurvature_apply_eq_zero`).

By the square identity `d_A` is a differential, `d_A ∘ d_A = 0`, for a flat connection, which is
what turns the forms with values in the Lie algebra into the deformation complex of a flat
connection; the
Bianchi identity makes every coefficient map killing brackets, such as a central projection, send
the curvature to a closed form. The sign conventions are those of `TauCeti.gaugeCurvature`; the
graded Leibniz rule `TauCeti.SmoothForm.mextDerivₗ_wedgeWith` supplies the derivatives of the
wedges.

## References

* D. S. Freed, *Classical Chern–Simons theory, part 1*, Adv. Math. 113 (1995), equation (1.16).
* I. Kolář, P. W. Michor, J. Slovák, *Natural operations in differential geometry*, Springer
  (1993), §11.13 and Theorem 11.15.
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

variable {𝔨 : Type*} [NormedAddCommGroup 𝔨] [NormedSpace ℝ 𝔨]
  (β : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨) {k : ℕ}

namespace SmoothForm

variable [IsManifold I 1 M]

/-- **The graded Jacobi identity.** For a skew-symmetric bracket satisfying the Jacobi identity,
a `𝔨`-valued `1`-form `A` and a `𝔨`-valued `k`-form `α`, `[A ∧ [A ∧ α]] = ½ [[A ∧ A] ∧ α]`, the
wedge on the right transported from degree `1 + 1 + k` to degree `1 + (1 + k)`. -/
theorem wedgeWith_wedgeWith_self (hβ : ∀ a b, β a b = -β b a)
    (hJ : ∀ a b c, β a (β b c) = β (β a b) c + β b (β a c)) (A : SmoothForm I M 𝔨 1)
    (α : SmoothForm I M 𝔨 k) :
    SmoothForm.wedgeWith β A (SmoothForm.wedgeWith β A α) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M 𝔨 q) (Nat.add_assoc 1 1 k)
        ((2 : ℝ)⁻¹ • SmoothForm.wedgeWith β (SmoothForm.wedgeWith β A A) α) := by
  -- The endomorphism-valued pairing `μ (a, b) = [a, [b, ·]]` composes the two brackets. Forms
  -- with values in `𝔨 →L[ℝ] 𝔨` are handled as rough forms, which carry no bundle topology.
  let μ : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨 := (ContinuousLinearMap.compL ℝ 𝔨 𝔨 𝔨).bilinearComp β β
  -- By the Jacobi identity the antisymmetrization of `μ` is `ad ∘ β`, so `ad [A ∧ A] = 2 μ(A ∧ A)`.
  have hμ : RoughForm.mapCoeff β (RoughForm.wedgeWith β A.val A.val) =
      (2 : ℝ) • RoughForm.wedgeWith μ A.val A.val := by
    refine funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ContinuousLinearMap.ext fun c ↦ ?_
    have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
    rw [hv]
    simp only [RoughForm.mapCoeff_apply, Pi.smul_apply, _root_.smul_apply,
      RoughForm.wedgeWith_apply_one_one, _root_.sub_apply, map_sub, μ,
      ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply,
      hβ (A.val x ![v 1]) (A.val x ![v 0]), map_neg, _root_.neg_apply]
    linear_combination (norm := module) (-2 : ℝ) • hJ (A.val x ![v 0]) (A.val x ![v 1]) c
  -- The outer bracket `[[A ∧ A] ∧ α]` is the evaluation pairing after `ad = β`.
  have hW : RoughForm.wedgeWith β (RoughForm.wedgeWith β A.val A.val) α.val =
      RoughForm.wedgeWith (ContinuousLinearMap.id ℝ (𝔨 →L[ℝ] 𝔨))
        (RoughForm.mapCoeff β (RoughForm.wedgeWith β A.val A.val)) α.val := by
    rw [RoughForm.wedgeWith_mapCoeff_left, ContinuousLinearMap.id_comp]
  refine Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
  -- After `hW` and `hμ` the two sides differ by reassociating the triple wedge.
  simp only [SmoothForm.cast_apply, Submodule.coe_smul, SmoothForm.coe_wedgeWith, hW, hμ,
    RoughForm.wedgeWith_smul_left, smul_smul, inv_mul_cancel₀ (two_ne_zero (α := ℝ)), one_smul]
  rw [RoughForm.wedgeWith_assoc μ (ContinuousLinearMap.id ℝ (𝔨 →L[ℝ] 𝔨)) β β fun _ _ _ ↦ rfl]
  simp only [Function.comp_def, Fin.cast_cast, Fin.cast_refl, id]

/-- **The triple bracket of a `1`-form vanishes.** For a skew-symmetric bracket satisfying the
Jacobi identity, `[A ∧ [A ∧ A]] = 0` for every `𝔨`-valued `1`-form `A`. -/
theorem wedgeWith_wedgeWith_self_self (hβ : ∀ a b, β a b = -β b a)
    (hJ : ∀ a b c, β a (β b c) = β (β a b) c + β b (β a c)) (A : SmoothForm I M 𝔨 1) :
    SmoothForm.wedgeWith β A (SmoothForm.wedgeWith β A A) = 0 := by
  refine Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
  -- By the graded Jacobi identity `X = ½ [[A ∧ A] ∧ A]`, and by antisymmetry
  -- `[[A ∧ A] ∧ A] = -X`, so `X = -½ X`.
  have h := congrArg (fun φ : SmoothForm I M 𝔨 (1 + (1 + 1)) ↦ φ.val x v)
    (wedgeWith_wedgeWith_self β hβ hJ A A)
  simp only [SmoothForm.cast_apply, Submodule.coe_smul, Pi.smul_apply, _root_.smul_apply,
    SmoothForm.wedgeWith_comm_of_antisymm β hβ (SmoothForm.wedgeWith β A A) A,
    Function.comp_def, Fin.cast_refl, id] at h
  rw [ZeroMemClass.coe_zero, Pi.zero_apply, _root_.zero_apply]
  linear_combination (norm := module) (2 / 3 : ℝ) • h

end SmoothForm

variable [IsManifold I 2 M]

/-- **The square of the covariant exterior derivative is the curvature.** For a skew-symmetric
bracket satisfying the Jacobi identity, `d_A (d_A α) = [F_A ∧ α]` for a `𝔨`-valued form `α` of
any degree `k`, the wedge transported from degree `2 + k` to degree `k + 1 + 1`. In particular
`d_A ∘ d_A = 0` when the connection is flat, `F_A = 0`. -/
theorem gaugeCovariantExtDeriv_gaugeCovariantExtDeriv (hβ : ∀ a b, β a b = -β b a)
    (hJ : ∀ a b c, β a (β b c) = β (β a b) c + β b (β a c)) (A : SmoothForm I M 𝔨 1)
    (α : SmoothForm I M 𝔨 k) :
    gaugeCovariantExtDeriv β A (gaugeCovariantExtDeriv β A α) =
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M 𝔨 q)
        (by omega : 2 + k = k + 1 + 1) (SmoothForm.wedgeWith β (gaugeCurvature β A) α) := by
  have hdd : mextDerivₗ I (k + 1) (mextDerivₗ I k α) = 0 :=
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I k) α
  -- Expand both covariant derivatives and the curvature into exterior derivatives and wedges.
  rw [gaugeCovariantExtDeriv_def β A (gaugeCovariantExtDeriv β A α),
    gaugeCovariantExtDeriv_def β A α, map_add, map_add, hdd, zero_add, SmoothForm.mextDerivₗ_cast,
    SmoothForm.mextDerivₗ_wedgeWith, SmoothForm.wedgeWith_cast_right,
    SmoothForm.wedgeWith_wedgeWith_self β hβ hJ, gaugeCurvature_def]
  -- Pointwise, `-[A ∧ dα]` from the Leibniz rule cancels `[A ∧ dα]`.
  refine Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
  simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
    _root_.add_apply, _root_.smul_apply, SmoothForm.cast_apply, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, Function.comp_def, Fin.cast_cast, pow_one,
    neg_smul, one_smul, Submodule.coe_neg, Pi.neg_apply, _root_.neg_apply]
  abel

/-- **The Bianchi identity.** For a skew-symmetric bracket satisfying the Jacobi identity, the
curvature `F_A = dA + ½ [A ∧ A]` is covariantly closed: `d_A F_A = dF_A + [A ∧ F_A] = 0`. -/
theorem gaugeCovariantExtDeriv_gaugeCurvature (hβ : ∀ a b, β a b = -β b a)
    (hJ : ∀ a b c, β a (β b c) = β (β a b) c + β b (β a c)) (A : SmoothForm I M 𝔨 1) :
    gaugeCovariantExtDeriv β A (gaugeCurvature β A) = 0 := by
  have hdd : mextDerivₗ I 2 (mextDerivₗ I 1 A) = 0 :=
    LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I 1) A
  -- `dF_A = ½ ([dA ∧ A] - [A ∧ dA])`, `[A ∧ F_A] = [A ∧ dA] + ½ [A ∧ [A ∧ A]]`, and
  -- `[A ∧ dA] = -[dA ∧ A]` by antisymmetry, while `[A ∧ [A ∧ A]] = 0`.
  rw [gaugeCovariantExtDeriv_def, gaugeCurvature_def, map_add, map_add, map_smul, map_smul, hdd,
    zero_add, SmoothForm.mextDerivₗ_wedgeWith (k := 1) (l := 1),
    SmoothForm.wedgeWith_wedgeWith_self_self β hβ hJ, smul_zero, add_zero]
  refine Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
  simp only [Submodule.coe_add, Submodule.coe_smul, Pi.add_apply, Pi.smul_apply,
    _root_.add_apply, _root_.smul_apply, SmoothForm.cast_apply, pow_one, neg_smul,
    one_smul, Submodule.coe_neg, Pi.neg_apply, _root_.neg_apply, ZeroMemClass.coe_zero,
    Pi.zero_apply, _root_.zero_apply,
    SmoothForm.wedgeWith_comm_of_antisymm β hβ A (mextDerivₗ I 1 A), Function.comp_def,
    Fin.cast_refl, id]
  module

/-- **The Bianchi identity where the connection vanishes**: `dF_A = -[A ∧ F_A]` vanishes on three
tangent vectors on which `A` vanishes. For a principal connection these are the horizontal
vectors. -/
theorem mextDerivₗ_gaugeCurvature_apply_eq_zero (hβ : ∀ a b, β a b = -β b a)
    (hJ : ∀ a b c, β a (β b c) = β (β a b) c + β b (β a c)) (A : SmoothForm I M 𝔨 1) {x : M}
    {v : Fin 3 → TangentSpace I x} (hv : ∀ i, A.val x ![v i] = 0) :
    (mextDerivₗ I 2 (gaugeCurvature β A)).val x v = 0 := by
  have h := gaugeCovariantExtDeriv_val_apply β A (gaugeCurvature β A) x v
  rw [gaugeCovariantExtDeriv_gaugeCurvature β hβ hJ, SmoothForm.wedgeWith_apply,
    Finset.sum_eq_zero fun σ _ ↦ ?_, smul_zero, add_zero] at h
  · rw [mextDerivₗ_apply, ← h, ZeroMemClass.coe_zero, Pi.zero_apply, zero_apply]
  · have h0 : (fun i : Fin 1 ↦ (v ∘ Fin.cast (Nat.add_comm 1 2)) (σ (Fin.castAdd 2 i))) =
        ![v (Fin.cast (Nat.add_comm 1 2) (σ (Fin.castAdd 2 0)))] := by
      funext i
      rw [Subsingleton.elim i 0, Matrix.cons_val_fin_one, Function.comp_apply]
    rw [h0, hv, map_zero, zero_apply, smul_zero]

/-- **A curvature with central values is closed.** For a skew-symmetric bracket satisfying the
Jacobi identity, if every bracket `[F_A(v), z]` vanishes, for instance when the curvature takes
values in the centre of `𝔨`, then the bracket term `[A ∧ F_A]` of the Bianchi identity vanishes,
so `dF_A = 0`. -/
theorem mextDerivₗ_gaugeCurvature_eq_zero_of_apply_eq_zero (hβ : ∀ a b, β a b = -β b a)
    (hJ : ∀ a b c, β a (β b c) = β (β a b) c + β b (β a c)) {A : SmoothForm I M 𝔨 1}
    (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0) :
    mextDerivₗ I 2 (gaugeCurvature β A) = 0 := by
  refine Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
  have h := congrArg (fun φ : SmoothForm I M 𝔨 3 ↦ φ.val x v)
    (gaugeCovariantExtDeriv_gaugeCurvature β hβ hJ A)
  -- Every bracket `[a, F_A(u)]` in the wedge `[A ∧ F_A]` vanishes.
  have hz (a : 𝔨) (u : Fin 2 → TangentSpace I x) : β a ((gaugeCurvature β A).val x u) = 0 := by
    rw [hβ, hF, neg_zero]
  simpa only [gaugeCovariantExtDeriv_val_apply, SmoothForm.wedgeWith_apply, hz, smul_zero,
    Finset.sum_const_zero, add_zero, ZeroMemClass.coe_zero, Pi.zero_apply, _root_.zero_apply,
    mextDerivₗ_apply] using h

/-- **The covariant derivative squares to the curvature.** On `𝔨`-valued functions,
`d_A (d_A η) = [F_A, η]` when the bracket `β` is skew-symmetric and satisfies the Leibniz form
`[a, [b, c]] = [[a, b], c] + [b, [a, c]]` of the Jacobi identity. This is the degree `0` case of
`TauCeti.gaugeCovariantExtDeriv_gaugeCovariantExtDeriv`. -/
theorem gaugeCovariantExtDeriv_gaugeCovariantDeriv (hβ : ∀ a b, β a b = -β b a)
    (hJ : ∀ a b c, β a (β b c) = β (β a b) c + β b (β a c)) (A : SmoothForm I M 𝔨 1)
    (η : SmoothForm I M 𝔨 0) :
    gaugeCovariantExtDeriv β A (gaugeCovariantDeriv β A η) =
      SmoothForm.wedgeWith β (gaugeCurvature β A) η := by
  have h := gaugeCovariantExtDeriv_gaugeCovariantExtDeriv β hβ hJ A η
  rwa [gaugeCovariantExtDeriv_eq_gaugeCovariantDeriv, LinearEquiv.cast_apply, cast_eq] at h

end TauCeti
