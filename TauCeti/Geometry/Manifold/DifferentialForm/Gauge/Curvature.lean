/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

/-!
# Covariant derivatives and curvature of connections on a trivial bundle

Let `P = M × K` be the trivial principal bundle over a manifold `M` with structure group a Lie
group `K`, with Lie algebra `𝔨`. Its connections are the operators `d + A` for the `𝔨`-valued
`1`-forms `A`. The bracket of `𝔨` enters as a continuous bilinear map
`β : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨`, `[a, b] = β a b`, and wedge products of `𝔨`-valued forms are the paired
wedges `SmoothForm.wedgeWith β`. Each statement assumes only the identities of `β` it uses.

* The connection `d + A` has the covariant derivative `d_A ξ = dξ + [A, ξ]` on `𝔨`-valued
  functions (`TauCeti.gaugeCovariantDeriv`), the covariant exterior derivative
  `d_A α = dα + [A ∧ α]` on `𝔨`-valued forms of every degree (`TauCeti.gaugeCovariantExtDeriv`),
  which is `d_A` on functions in degree `0`
  (`TauCeti.gaugeCovariantExtDeriv_eq_gaugeCovariantDeriv`), and the
  curvature `F_A = dA + ½ [A ∧ A]` (`TauCeti.gaugeCurvature`). For a skew-symmetric bracket,
  `F_A (v, w) = dA (v, w) + [A v, A w]` (`TauCeti.gaugeCurvature_val`). For any bracket,
  `F_A (v, w) = dA (v, w)` when `A v = 0`
  (`TauCeti.gaugeCurvature_val_eq_mextDeriv_of_apply_eq_zero`).
* Along a line of connections, `F_(A + t b) = F_A + t d_A b + (t² / 2) [b ∧ b]`
  (`TauCeti.gaugeCurvature_add_smul`).
* The square `d_A (d_A α) = [F_A ∧ α]` and the Bianchi identity `d_A F_A = 0` are in
  `TauCeti.Geometry.Manifold.DifferentialForm.Gauge.Bianchi`.
* The trivial connection `d` (`A = 0`) is flat, `F_0 = 0` (`TauCeti.gaugeCurvature_zero`), and
  its covariant derivatives are the exterior derivative.
* For the zero bracket of an abelian Lie algebra, both covariant derivatives are the exterior
  derivative and `F_A = dA` (`TauCeti.gaugeCurvature_zero_bracket`).
* The curvature is natural. A coefficient map `L : 𝔨 → 𝔩` intertwining the brackets carries
  `F_A` to the curvature of `L ∘ A` (`TauCeti.mapCoeff_gaugeCurvature`), and pullback along a
  smooth map carries `F_A` to the curvature of the pulled-back form
  (`TauCeti.mpullback_gaugeCurvature`). In particular a coefficient map killing all brackets,
  such as a covector `ν` of `𝔨` vanishing on `[𝔨, 𝔨]`, sees only the exterior derivative:
  `L ∘ F_A = d(L ∘ A)` (`TauCeti.mapCoeff_gaugeCurvature_eq_mextDerivₗ`), and likewise
  `L ∘ d_A b = d(L ∘ b)` (`TauCeti.mapCoeff_gaugeCovariantExtDeriv_eq_mextDerivₗ`).

## Main definitions

* `TauCeti.gaugeCovariantDeriv`, `TauCeti.gaugeCovariantExtDeriv`: the covariant derivatives
  `d_A` on `𝔨`-valued functions and on `𝔨`-valued forms of every degree.
* `TauCeti.gaugeCurvature`: the curvature `F_A = dA + ½ [A ∧ A]`.

## Main results

* `TauCeti.gaugeCovariantDeriv_val_eq_mextDeriv`: `d_A ξ = dξ` for a function `ξ` whose
  brackets all vanish, such as a function into the centre of `𝔨`.
* `TauCeti.gaugeCurvature_add_smul`: the curvature along a line of connections.
* `TauCeti.gaugeCurvature_smul`: `F_(t A) = t dA + ½ t² [A ∧ A]`.
* `TauCeti.gaugeCovariantDeriv_add_of_apply_eq_zero`, `TauCeti.gaugeCurvature_add_of_apply_eq_zero`:
  adding a one-form `a` whose brackets all vanish leaves `d_A` on functions unchanged and adds
  `da` to the curvature.
* `TauCeti.mapCoeff_gaugeCurvature`, `TauCeti.mpullback_gaugeCurvature`: naturality of the
  curvature in the coefficients and under pullback.
* `TauCeti.gaugeCurvature_mpullback_eq_zero`: pullbacks of flat forms are flat.
* `TauCeti.gaugeCurvature_mpullback_bracket_eq_zero`: pullbacks of forms with central curvature
  have central curvature.
* `TauCeti.gaugeCurvature_bracket_eq_zero_of_gaugeCurvature_eq_zero`: a flat connection has
  central curvature, every bracket `[F_A(v, w), z]` vanishing.
* `TauCeti.mpullback_gaugeCurvature_apply_pair`: the same under pullback along a map which is
  only `C²` at a point.
* `TauCeti.mapCoeff_gaugeCovariantDeriv_of_forall_apply`,
  `TauCeti.mapCoeff_gaugeCovariantExtDeriv_of_forall_apply`: a coefficient map `L : 𝔨 → 𝔩` with
  `L [A(v), a] = [A'(v), L a]` carries `d_A` to `d_{A'}` on functions and on forms of every
  degree, without preserving brackets.
* `TauCeti.mapCoeff_gaugeCovariantDeriv`, `TauCeti.mpullback_gaugeCovariantDeriv`: naturality of
  the covariant derivative of `𝔨`-valued functions.
* `TauCeti.mapCoeff_gaugeCovariantExtDeriv`, `TauCeti.mpullback_gaugeCovariantExtDeriv`:
  naturality of the covariant exterior derivative of `𝔨`-valued forms of every degree, in the
  coefficients and under pullback.
* `TauCeti.gaugeCovariantExtDeriv_val_vecCons`: `d_A α (a, w) = dα (a, w) + [A(a), α(w)]` for a
  tangent vector `a` whose contraction with `α` vanishes.
* `TauCeti.mpullback_gaugeCovariantExtDeriv_apply_pair`: the same under pullback along a map which
  is only `C²` at a point.
* `TauCeti.mapCoeff_gaugeCurvature_eq_mextDerivₗ`: `L ∘ F_A = d(L ∘ A)` when `L` kills brackets.
* `TauCeti.gaugeCovariantExtDeriv_eq_mextDerivₗ`: `d_A b = db` for a one-form `b` whose brackets
  all vanish, such as a one-form with values in the centre of `𝔨`.
* `TauCeti.mapCoeff_gaugeCovariantDeriv_eq_mextDerivₗ`,
  `TauCeti.mapCoeff_gaugeCovariantExtDeriv_eq_mextDerivₗ`: `L ∘ d_A ξ = d(L ∘ ξ)` and
  `L ∘ d_A b = d(L ∘ b)` when `L` kills brackets.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M 𝔨 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [NormedAddCommGroup 𝔨] [NormedSpace ℝ 𝔨]
  (β : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨) {k : ℕ}

/-- The **covariant derivative** `d_A ξ = dξ + [A, ξ]` of a `𝔨`-valued function `ξ`, regarded
as a `0`-form, for the connection `d + A` of the trivial bundle given by a `𝔨`-valued `1`-form
`A`, where the bracket of `𝔨` is the continuous bilinear map `β`. -/
def gaugeCovariantDeriv (A : SmoothForm I M 𝔨 1) :
    SmoothForm I M 𝔨 0 →ₗ[ℝ] SmoothForm I M 𝔨 1 :=
  mextDerivₗ I 0 + SmoothForm.wedgeWith β A

/-- The **covariant exterior derivative** `d_A α = dα + [A ∧ α]` of a `𝔨`-valued `k`-form `α`,
for the connection `d + A` of the trivial bundle. The wedge `[A ∧ α]` has degree `1 + k`, which
is transported to the degree `k + 1` of `dα`. -/
def gaugeCovariantExtDeriv (A : SmoothForm I M 𝔨 1) :
    SmoothForm I M 𝔨 k →ₗ[ℝ] SmoothForm I M 𝔨 (k + 1) :=
  mextDerivₗ I k + (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M 𝔨 q)
    (Nat.add_comm 1 k)).toLinearMap ∘ₗ SmoothForm.wedgeWith β A

/-- The **curvature** `F_A = dA + ½ [A ∧ A]` of the connection `d + A` of the trivial bundle,
given by a `𝔨`-valued `1`-form `A`. -/
def gaugeCurvature (A : SmoothForm I M 𝔨 1) : SmoothForm I M 𝔨 2 :=
  mextDerivₗ I 1 A + (2 : ℝ)⁻¹ • SmoothForm.wedgeWith β A A

theorem gaugeCovariantDeriv_apply (A : SmoothForm I M 𝔨 1) (ξ : SmoothForm I M 𝔨 0) :
    gaugeCovariantDeriv β A ξ = mextDerivₗ I 0 ξ + SmoothForm.wedgeWith β A ξ :=
  (rfl)

/-- On `𝔨`-valued `1`-forms the degree transport is trivial: `d_A b = db + [A ∧ b]`. -/
theorem gaugeCovariantExtDeriv_apply (A b : SmoothForm I M 𝔨 1) :
    gaugeCovariantExtDeriv β A b = mextDerivₗ I 1 b + SmoothForm.wedgeWith β A b :=
  (rfl)

theorem gaugeCurvature_def (A : SmoothForm I M 𝔨 1) :
    gaugeCurvature β A = mextDerivₗ I 1 A + (2 : ℝ)⁻¹ • SmoothForm.wedgeWith β A A :=
  (rfl)

/-- The covariant exterior derivative `d_A α = dα + [A ∧ α]` of a `𝔨`-valued `k`-form, the wedge
transported from degree `1 + k` to degree `k + 1`. -/
theorem gaugeCovariantExtDeriv_def (A : SmoothForm I M 𝔨 1) (α : SmoothForm I M 𝔨 k) :
    gaugeCovariantExtDeriv β A α = mextDerivₗ I k α +
      LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M 𝔨 q) (Nat.add_comm 1 k)
        (SmoothForm.wedgeWith β A α) :=
  (rfl)

/-- The covariant exterior derivative `d_A α = dα + [A ∧ α]` evaluated at tangent vectors. -/
theorem gaugeCovariantExtDeriv_val_apply (A : SmoothForm I M 𝔨 1) (α : SmoothForm I M 𝔨 k)
    (x : M) (v : Fin (k + 1) → TangentSpace I x) :
    (gaugeCovariantExtDeriv β A α).val x v = mextDeriv α.val x v +
      (SmoothForm.wedgeWith β A α).val x (v ∘ Fin.cast (Nat.add_comm 1 k)) := by
  rw [gaugeCovariantExtDeriv_def, Submodule.coe_add, Pi.add_apply, _root_.add_apply,
    mextDerivₗ_apply, SmoothForm.cast_apply]

/-- **The covariant exterior derivative along a vector annihilated by the form.** If a `𝔨`-valued
`k`-form `α` vanishes at `x` as soon as one of its arguments is the tangent vector `a`, then
`d_A α (a, w) = dα (a, w) + [A(a), α(w)]`: of the bracket term `[A ∧ α] (a, w)` only the part in
which `A` takes the argument `a` remains. -/
theorem gaugeCovariantExtDeriv_val_vecCons (A : SmoothForm I M 𝔨 1) (α : SmoothForm I M 𝔨 k)
    {x : M} {a : TangentSpace I x}
    (hα : ∀ (v : Fin k → TangentSpace I x) (i : Fin k), α.val x (Function.update v i a) = 0)
    (w : Fin k → TangentSpace I x) :
    (gaugeCovariantExtDeriv β A α).val x (Matrix.vecCons a w) =
      mextDeriv α.val x (Matrix.vecCons a w) + β (A.val x ![a]) (α.val x w) := by
  rw [gaugeCovariantExtDeriv_val_apply]
  refine congrArg (mextDeriv α.val x (Matrix.vecCons a w) + ·) ?_
  cases k with
  | zero =>
    have ha : Matrix.vecCons a w ∘ Fin.cast (Nat.add_comm 1 0) = ![a] :=
      funext (Fin.forall_fin_one.2 rfl)
    -- CHECK: the wedge has degree `1 + 0`, which is `1` by definition.
    refine (SmoothForm.wedgeWith_apply_zero_right β A α x _).trans ?_
    rw [ha, Subsingleton.elim w 0]
  | succ l =>
    -- The vectors other than `a`, indexed as in the antiderivation rule for `ι_a (A ∧ α)`.
    let w' : Fin (0 + 1 + l) → TangentSpace I x :=
      w ∘ Fin.cast (show 0 + 1 + l = l + 1 by omega)
    -- CHECK: both cases hold by computation of `Fin.cast` and `Matrix.vecCons`.
    have hcons : Matrix.vecCons a w ∘ Fin.cast (Nat.add_comm 1 (l + 1)) =
        Matrix.vecCons a w' :=
      funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    -- The contraction `ι_a α` vanishes.
    have hzero : ContinuousAlternatingMap.curryLeftTopological (α.val x) a = 0 := by
      refine ContinuousAlternatingMap.ext fun v ↦ ?_
      rw [ContinuousAlternatingMap.curryLeftTopological_apply_apply, _root_.zero_apply]
      have h := hα (Matrix.vecCons a v) 0
      rwa [show Function.update (Matrix.vecCons a v) 0 a = Matrix.vecCons a v from
        Function.update_eq_self 0 _] at h
    have h := ContinuousAlternatingMap.curryLeftTopological_pairedWedge (k := 0) (l := l)
      β β.continuous₂ (A.val x) (α.val x) a w'
    rw [hzero, ContinuousAlternatingMap.pairedWedge_zero_right, _root_.zero_apply, smul_zero,
      add_zero, ContinuousAlternatingMap.pairedWedge_apply_zero_left,
      ContinuousAlternatingMap.curryLeftTopological_apply_apply,
      ContinuousAlternatingMap.curryLeftTopological_apply_apply, Matrix.zero_empty] at h
    rw [SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply', hcons]
    -- CHECK: `w'` transported back to `Fin (l + 1)` along the two degree casts is `w`.
    exact h

/-- In degree `0` the covariant exterior derivative is the covariant derivative
`d_A ξ = dξ + [A, ξ]` of `𝔨`-valued functions. -/
@[simp]
theorem gaugeCovariantExtDeriv_eq_gaugeCovariantDeriv (A : SmoothForm I M 𝔨 1) :
    gaugeCovariantExtDeriv (k := 0) β A = gaugeCovariantDeriv β A :=
  LinearMap.ext fun ξ ↦ Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    rw [gaugeCovariantExtDeriv_val_apply, gaugeCovariantDeriv_apply, Submodule.coe_add,
      Pi.add_apply, _root_.add_apply, mextDerivₗ_apply, Fin.cast_refl, Function.comp_id]

/-- The covariant derivative `d_A ξ = dξ + [A, ξ]` evaluated at a tangent vector. -/
theorem gaugeCovariantDeriv_val (A : SmoothForm I M 𝔨 1) (ξ : SmoothForm I M 𝔨 0) (x : M)
    (v : Fin 1 → TangentSpace I x) :
    (gaugeCovariantDeriv β A ξ).val x v = mextDeriv ξ.val x v + β (A.val x v) (ξ.val x 0) := by
  rw [gaugeCovariantDeriv_apply, Submodule.coe_add, Pi.add_apply,
    _root_.add_apply, mextDerivₗ_apply]
  exact congrArg _ (SmoothForm.wedgeWith_apply_zero_right β A ξ x v)

/-- **The covariant derivative of a central function is its exterior derivative**: if every
bracket `[a, ξ(x)]` vanishes, for instance when `ξ` takes values in the centre of `𝔨`, the bracket
term of `d_A ξ = dξ + [A, ξ]` vanishes. -/
theorem gaugeCovariantDeriv_val_eq_mextDeriv (A : SmoothForm I M 𝔨 1) {ξ : SmoothForm I M 𝔨 0}
    (hξ : ∀ x a, β a (ξ.val x 0) = 0) :
    (gaugeCovariantDeriv β A ξ).val = mextDeriv ξ.val :=
  funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    rw [gaugeCovariantDeriv_val, hξ, add_zero]

/-- The covariant exterior derivative `d_A b = db + [A ∧ b]` evaluated at two tangent vectors. -/
theorem gaugeCovariantExtDeriv_val (A b : SmoothForm I M 𝔨 1) (x : M)
    (v w : TangentSpace I x) :
    (gaugeCovariantExtDeriv β A b).val x ![v, w] = mextDeriv b.val x ![v, w] +
      (β (A.val x ![v]) (b.val x ![w]) - β (A.val x ![w]) (b.val x ![v])) := by
  rw [gaugeCovariantExtDeriv_apply, Submodule.coe_add, Pi.add_apply,
    _root_.add_apply, mextDerivₗ_apply, SmoothForm.wedgeWith_apply_one_one]

/-- The curvature `F_A = dA + ½ [A ∧ A]` evaluated at two tangent vectors. For a skew-symmetric
bracket, `½ [A ∧ A] (v, w) = [A v, A w]`. -/
theorem gaugeCurvature_val (hβ : ∀ a b, β a b = -β b a) (A : SmoothForm I M 𝔨 1) (x : M)
    (v w : TangentSpace I x) :
    (gaugeCurvature β A).val x ![v, w] =
      mextDeriv A.val x ![v, w] + β (A.val x ![v]) (A.val x ![w]) := by
  simp only [gaugeCurvature_def, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
    Pi.smul_apply, _root_.add_apply, _root_.smul_apply,
    mextDerivₗ_apply, SmoothForm.wedgeWith_apply_one_one, hβ (A.val x ![w])]
  module

/-- On a pair of tangent vectors one of which is annihilated by `A`, the curvature is the
exterior derivative: `F_A (v, w) = dA (v, w)` when `A v = 0`, for any bracket. -/
theorem gaugeCurvature_val_eq_mextDeriv_of_apply_eq_zero (A : SmoothForm I M 𝔨 1) {x : M}
    {v : TangentSpace I x} (hv : A.val x ![v] = 0) (w : TangentSpace I x) :
    (gaugeCurvature β A).val x ![v, w] = mextDeriv A.val x ![v, w] := by
  simp only [gaugeCurvature_def, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
    Pi.smul_apply, _root_.add_apply, _root_.smul_apply, mextDerivₗ_apply,
    SmoothForm.wedgeWith_apply_one_one, hv, map_zero, zero_apply, sub_zero,
    smul_zero, add_zero]

/-- **The curvature along a line of connections.** For a skew-symmetric bracket,
`F_(A + t b) = F_A + t d_A b + (t² / 2) [b ∧ b]`. -/
theorem gaugeCurvature_add_smul (hβ : ∀ a b, β a b = -β b a) (A b : SmoothForm I M 𝔨 1)
    (t : ℝ) :
    gaugeCurvature β (A + t • b) = gaugeCurvature β A + t • gaugeCovariantExtDeriv β A b +
      (t ^ 2 / 2) • SmoothForm.wedgeWith β b b := by
  simp only [gaugeCurvature_def, gaugeCovariantExtDeriv_apply, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply,
    SmoothForm.wedgeWith_comm_one_one_of_antisymm β hβ A b]
  module

/-- The curvature of `t A` is `t dA + ½ t² [A ∧ A]`. -/
theorem gaugeCurvature_smul (t : ℝ) (A : SmoothForm I M 𝔨 1) :
    gaugeCurvature β (t • A) =
      t • mextDerivₗ I 1 A + (t ^ 2 / 2) • SmoothForm.wedgeWith β A A := by
  rw [gaugeCurvature_def, map_smul, map_smul, map_smul, LinearMap.smul_apply, smul_smul, smul_smul]
  congr 2
  ring

/-- The covariant derivative of the trivial connection `d` is the exterior derivative. -/
@[simp]
theorem gaugeCovariantDeriv_zero :
    gaugeCovariantDeriv β (0 : SmoothForm I M 𝔨 1) = mextDerivₗ I 0 :=
  LinearMap.ext fun ξ ↦ by
    rw [gaugeCovariantDeriv_apply, map_zero, LinearMap.zero_apply, add_zero]

/-- The covariant exterior derivative of the trivial connection `d` is the exterior derivative,
in every degree. -/
@[simp]
theorem gaugeCovariantExtDeriv_zero :
    gaugeCovariantExtDeriv β (0 : SmoothForm I M 𝔨 1) = mextDerivₗ I k :=
  LinearMap.ext fun α ↦ by
    rw [gaugeCovariantExtDeriv_def, map_zero, LinearMap.zero_apply, map_zero, add_zero]

/-- **Adding a central one-form does not change the covariant derivative.** If every bracket
`[a(v), z]` vanishes, for instance when `a` takes values in the centre of `𝔨`, then
`d_(A + a) ξ = d_A ξ` for every `𝔨`-valued function `ξ`. -/
theorem gaugeCovariantDeriv_add_of_apply_eq_zero {A a : SmoothForm I M 𝔨 1}
    (ha : ∀ x v z, β (a.val x v) z = 0) :
    gaugeCovariantDeriv β (A + a) = gaugeCovariantDeriv β A :=
  LinearMap.ext fun ξ ↦ Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    rw [gaugeCovariantDeriv_val, gaugeCovariantDeriv_val, Submodule.coe_add, Pi.add_apply,
      _root_.add_apply, map_add, _root_.add_apply, ha, add_zero]

/-- The trivial connection `d` is flat: `F_0 = 0`. -/
@[simp]
theorem gaugeCurvature_zero : gaugeCurvature β (0 : SmoothForm I M 𝔨 1) = 0 := by
  rw [gaugeCurvature_def, map_zero, map_zero, smul_zero, add_zero]

/-- For the zero bracket, that of an abelian Lie algebra, the covariant derivative is the
exterior derivative. -/
@[simp]
theorem gaugeCovariantDeriv_zero_bracket (A : SmoothForm I M 𝔨 1) :
    gaugeCovariantDeriv (0 : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨) A = mextDerivₗ I 0 :=
  LinearMap.ext fun ξ ↦ Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    rw [gaugeCovariantDeriv_val, zero_apply, zero_apply,
      add_zero, mextDerivₗ_apply]

/-- For the zero bracket, the covariant exterior derivative is the exterior derivative, in
every degree. -/
@[simp]
theorem gaugeCovariantExtDeriv_zero_bracket (A : SmoothForm I M 𝔨 1) :
    gaugeCovariantExtDeriv (0 : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨) A = mextDerivₗ I k :=
  LinearMap.ext fun α ↦ Subtype.ext <| funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ by
    simp [gaugeCovariantExtDeriv_val_apply, RoughForm.wedgeWith_apply, mextDerivₗ_apply]

/-- For the zero bracket, the curvature `F_A = dA` is the exterior derivative of `A`. -/
@[simp]
theorem gaugeCurvature_zero_bracket (A : SmoothForm I M 𝔨 1) :
    gaugeCurvature (0 : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨) A = mextDerivₗ I 1 A :=
  SmoothBundleForm.ext_eval₂ fun x v w ↦ by
    simp only [SmoothBundleForm.eval₂_apply,
      gaugeCurvature_val (0 : 𝔨 →L[ℝ] 𝔨 →L[ℝ] 𝔨) fun _ _ ↦ by simp, zero_apply, add_zero,
      mextDerivₗ_apply]

/-- **The curvature is natural in the coefficients.** If a coefficient map `L : 𝔨 → 𝔩`
intertwines the brackets, `L [a, b] = [L a, L b]'`, it carries the curvature of `A` to the
curvature of `L ∘ A`: `L ∘ F_A = F_(L ∘ A)`. -/
theorem mapCoeff_gaugeCurvature {𝔩 : Type*} [NormedAddCommGroup 𝔩] [NormedSpace ℝ 𝔩]
    (β' : 𝔩 →L[ℝ] 𝔩 →L[ℝ] 𝔩) (L : 𝔨 →L[ℝ] 𝔩) (hL : ∀ a b, L (β a b) = β' (L a) (L b))
    (A : SmoothForm I M 𝔨 1) :
    SmoothForm.mapCoeff L (gaugeCurvature β A) =
      gaugeCurvature β' (SmoothForm.mapCoeff L A) := by
  rw [gaugeCurvature_def, gaugeCurvature_def, map_add, map_smul, SmoothForm.mextDerivₗ_mapCoeff]
  -- The wedge has degree `1 + 1`, which `SmoothForm.mapCoeff_wedgeWith` states explicitly.
  exact congrArg (_ + (2 : ℝ)⁻¹ • ·) (SmoothForm.mapCoeff_wedgeWith β β' L L L hL A A)

/-- **A coefficient map killing all brackets sees only the exterior derivative.** If `L` vanishes
on every bracket `[a, b]`, for instance a covector of `𝔨` vanishing on `[𝔨, 𝔨]`, then
`L ∘ F_A = d(L ∘ A)`. -/
theorem mapCoeff_gaugeCurvature_eq_mextDerivₗ {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : 𝔨 →L[ℝ] F) (hL : ∀ a b, L (β a b) = 0) (A : SmoothForm I M 𝔨 1) :
    SmoothForm.mapCoeff L (gaugeCurvature β A) = mextDerivₗ I 1 (SmoothForm.mapCoeff L A) := by
  rw [mapCoeff_gaugeCurvature β 0 L (by simpa using hL), gaugeCurvature_zero_bracket]

/-- **The covariant exterior derivative of a central one-form is its exterior derivative**: if
every bracket `[a, b(v)]` vanishes, for instance when `b` takes values in the centre of `𝔨`, the
bracket term of `d_A b = db + [A ∧ b]` vanishes, whatever the connection `A`. -/
theorem gaugeCovariantExtDeriv_eq_mextDerivₗ (A : SmoothForm I M 𝔨 1) {b : SmoothForm I M 𝔨 1}
    (hb : ∀ x v a, β a (b.val x v) = 0) :
    gaugeCovariantExtDeriv β A b = mextDerivₗ I 1 b :=
  SmoothBundleForm.ext_eval₂ fun x v w ↦ by
    simp only [SmoothBundleForm.eval₂_apply, gaugeCovariantExtDeriv_val, hb, sub_zero, add_zero,
      mextDerivₗ_apply]

/-- **The curvature after adding a central one-form.** For a skew-symmetric bracket, if every
bracket `[a(v), z]` vanishes, for instance when `a` takes values in the centre of `𝔨`, then
`F_(A + a) = F_A + da`: the bracket terms `[A ∧ a]` and `½ [a ∧ a]` vanish. -/
theorem gaugeCurvature_add_of_apply_eq_zero (hβ : ∀ a b, β a b = -β b a)
    {A a : SmoothForm I M 𝔨 1} (ha : ∀ x v z, β (a.val x v) z = 0) :
    gaugeCurvature β (A + a) = gaugeCurvature β A + mextDerivₗ I 1 a := by
  have haa : SmoothForm.wedgeWith β a a = 0 := SmoothBundleForm.ext_eval₂ fun x v w ↦ by
    simp only [SmoothBundleForm.eval₂_apply, SmoothForm.wedgeWith_apply_one_one, ha, sub_zero,
      Submodule.coe_zero, Pi.zero_apply, _root_.zero_apply]
  rw [← one_smul ℝ a, gaugeCurvature_add_smul β hβ, one_smul, one_smul,
    gaugeCovariantExtDeriv_eq_mextDerivₗ β A fun x v z ↦ by rw [hβ, ha, neg_zero], haa, smul_zero,
    add_zero]

/-- **A coefficient map killing all brackets turns the covariant exterior derivative into the
exterior derivative**: if `L` vanishes on every bracket `[a, b]`, then `L ∘ d_A b = d(L ∘ b)`. -/
theorem mapCoeff_gaugeCovariantExtDeriv_eq_mextDerivₗ {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : 𝔨 →L[ℝ] F) (hL : ∀ a b, L (β a b) = 0) (A b : SmoothForm I M 𝔨 1) :
    SmoothForm.mapCoeff L (gaugeCovariantExtDeriv β A b) =
      mextDerivₗ I 1 (SmoothForm.mapCoeff L b) :=
  SmoothBundleForm.ext_eval₂ fun x v w ↦ by
    simp only [SmoothBundleForm.eval₂_apply, SmoothForm.mextDerivₗ_mapCoeff,
      SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, gaugeCovariantExtDeriv_val, map_add,
      map_sub, hL, sub_zero, add_zero, mextDerivₗ_apply]

/-- **The curvature commutes with pullback.** For a smooth map `f`, `f^* F_A = F_(f^* A)`. -/
theorem mpullback_gaugeCurvature {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' 2 M'] (f : M' → M) (hf : ContMDiff I' I ∞ f)
    (A : SmoothForm I M 𝔨 1) :
    SmoothForm.mpullback f hf (gaugeCurvature β A) =
      gaugeCurvature β (SmoothForm.mpullback f hf A) := by
  rw [gaugeCurvature_def, gaugeCurvature_def, map_add, map_smul,
    SmoothForm.mextDerivₗ_mpullback]
  -- The wedge has degree `1 + 1`, which `SmoothForm.mpullback_wedgeWith` states explicitly.
  exact congrArg (_ + (2 : ℝ)⁻¹ • ·) (SmoothForm.mpullback_wedgeWith β f hf A A)

variable {β} in
/-- **Pullbacks of flat forms are flat.** For a smooth map `f`, if `F_A = 0` then
`F_(f^* A) = 0`. -/
theorem gaugeCurvature_mpullback_eq_zero {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' 2 M'] {f : M' → M} (hf : ContMDiff I' I ∞ f)
    {A : SmoothForm I M 𝔨 1} (hA : gaugeCurvature β A = 0) :
    gaugeCurvature β (SmoothForm.mpullback f hf A) = 0 := by
  rw [← mpullback_gaugeCurvature, hA, map_zero]

variable {β} in
/-- **Pullbacks of forms with central curvature have central curvature.** For a smooth map `f`,
if every bracket `[F_A(v, w), z]` vanishes, so does every bracket `[F_(f^* A)(v, w), z]`. -/
theorem gaugeCurvature_mpullback_bracket_eq_zero {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' 2 M'] {f : M' → M} (hf : ContMDiff I' I ∞ f)
    {A : SmoothForm I M 𝔨 1} (hF : ∀ x v z, β ((gaugeCurvature β A).val x v) z = 0) (x : M')
    (v : Fin 2 → TangentSpace I' x) (z : 𝔨) :
    β ((gaugeCurvature β (SmoothForm.mpullback f hf A)).val x v) z = 0 := by
  rw [← mpullback_gaugeCurvature, SmoothForm.mpullback_apply]
  exact hF _ _ _

variable {β} in
/-- **A flat connection has central curvature**: if `F_A = 0`, every bracket `[F_A(v, w), z]`
vanishes. -/
theorem gaugeCurvature_bracket_eq_zero_of_gaugeCurvature_eq_zero {A : SmoothForm I M 𝔨 1}
    (hF : gaugeCurvature β A = 0) (x : M) (v : Fin 2 → TangentSpace I x) (z : 𝔨) :
    β ((gaugeCurvature β A).val x v) z = 0 := by
  simp [hF]

section Intertwining

/-! ### Coefficient maps intertwining two covariant derivatives

Let `A'` be a one-form with values in a second Lie algebra `𝔩`. A coefficient map `L : 𝔨 → 𝔩` need
not preserve brackets, and `A'` need not be `L ∘ A`: if only `L [A(v), a] = [A'(v), L a]` for every
tangent vector `v` and every `a ∈ 𝔨`, then `L` already carries `d_A` to `d_{A'}`, on functions and
on forms of every degree. This applies when `L` is a linear map between representations rather than
a homomorphism of Lie algebras. For a homomorphism `φ : G → H` with differential `dφ : 𝔤 → 𝔥`, a
`G`-equivariant linear map `N : 𝔤 → 𝔥` carries `d_A` to `d_{dφ ∘ A}`, and a `G`-equivariant linear
map `r : 𝔥 → 𝔤` carries `d_{dφ ∘ A}` to `d_A`. -/

variable {β} {𝔩 : Type*} [NormedAddCommGroup 𝔩] [NormedSpace ℝ 𝔩] {β' : 𝔩 →L[ℝ] 𝔩 →L[ℝ] 𝔩}
  {L : 𝔨 →L[ℝ] 𝔩} {A : SmoothForm I M 𝔨 1} {A' : SmoothForm I M 𝔩 1}

/-- If a coefficient map `L` satisfies `L [A(v), a] = [A'(v), L a]` for all `v` and `a`, it
carries the covariant derivative `d_A ξ` of a function to `d_{A'} (L ∘ ξ)`. Unlike in
`TauCeti.mapCoeff_gaugeCovariantDeriv`, `L` need not preserve brackets. -/
theorem mapCoeff_gaugeCovariantDeriv_of_forall_apply
    (hL : ∀ x v a, L (β (A.val x v) a) = β' (A'.val x v) (L a)) (ξ : SmoothForm I M 𝔨 0) :
    SmoothForm.mapCoeff L (gaugeCovariantDeriv β A ξ) =
      gaugeCovariantDeriv β' A' (SmoothForm.mapCoeff L ξ) :=
  SmoothBundleForm.ext fun x v ↦ by
    rw [gaugeCovariantDeriv_val, ← mextDerivₗ_apply, SmoothForm.mextDerivₗ_mapCoeff]
    simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, gaugeCovariantDeriv_val, map_add,
      hL, mextDerivₗ_apply]

/-- If a coefficient map `L` satisfies `L [A(v), a] = [A'(v), L a]` for all `v` and `a`, it
carries the covariant exterior derivative `d_A α` of a form of any degree to `d_{A'} (L ∘ α)`. -/
theorem mapCoeff_gaugeCovariantExtDeriv_of_forall_apply
    (hL : ∀ x v a, L (β (A.val x v) a) = β' (A'.val x v) (L a)) (α : SmoothForm I M 𝔨 k) :
    SmoothForm.mapCoeff L (gaugeCovariantExtDeriv β A α) =
      gaugeCovariantExtDeriv β' A' (SmoothForm.mapCoeff L α) := by
  -- `L [A ∧ α] = [A' ∧ L α]`, term by term in the sum over permutations.
  have hw : SmoothForm.mapCoeff L (SmoothForm.wedgeWith β A α) =
      SmoothForm.wedgeWith β' A' (SmoothForm.mapCoeff L α) :=
    SmoothBundleForm.ext fun x v ↦ by
      rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, SmoothForm.wedgeWith_apply,
        SmoothForm.wedgeWith_apply, map_smul, map_sum]
      refine congrArg _ (Finset.sum_congr rfl fun σ _ ↦ ?_)
      rw [Units.smul_def, Units.smul_def, map_zsmul, hL, SmoothForm.coe_mapCoeff,
        RoughForm.mapCoeff_apply]
  rw [gaugeCovariantExtDeriv_def, gaugeCovariantExtDeriv_def, map_add, SmoothForm.mapCoeff_cast,
    hw, SmoothForm.mextDerivₗ_mapCoeff]

end Intertwining

/-- **The covariant derivative is natural in the coefficients.** If a coefficient map `L : 𝔨 → 𝔩`
intertwines the brackets, it carries `d_A ξ` to `d_(L ∘ A) (L ∘ ξ)`. -/
theorem mapCoeff_gaugeCovariantDeriv {𝔩 : Type*} [NormedAddCommGroup 𝔩] [NormedSpace ℝ 𝔩]
    (β' : 𝔩 →L[ℝ] 𝔩 →L[ℝ] 𝔩) (L : 𝔨 →L[ℝ] 𝔩) (hL : ∀ a b, L (β a b) = β' (L a) (L b))
    (A : SmoothForm I M 𝔨 1) (ξ : SmoothForm I M 𝔨 0) :
    SmoothForm.mapCoeff L (gaugeCovariantDeriv β A ξ) =
      gaugeCovariantDeriv β' (SmoothForm.mapCoeff L A) (SmoothForm.mapCoeff L ξ) :=
  mapCoeff_gaugeCovariantDeriv_of_forall_apply (fun x v a ↦ by
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
    exact hL _ _) ξ

/-- **The covariant exterior derivative is natural in the coefficients.** If a coefficient map
`L : 𝔨 → 𝔩` intertwines the brackets, it carries `d_A α` to `d_(L ∘ A) (L ∘ α)`, for a form `α` of
any degree. -/
theorem mapCoeff_gaugeCovariantExtDeriv {𝔩 : Type*} [NormedAddCommGroup 𝔩] [NormedSpace ℝ 𝔩]
    (β' : 𝔩 →L[ℝ] 𝔩 →L[ℝ] 𝔩) (L : 𝔨 →L[ℝ] 𝔩) (hL : ∀ a b, L (β a b) = β' (L a) (L b))
    (A : SmoothForm I M 𝔨 1) (α : SmoothForm I M 𝔨 k) :
    SmoothForm.mapCoeff L (gaugeCovariantExtDeriv β A α) =
      gaugeCovariantExtDeriv β' (SmoothForm.mapCoeff L A) (SmoothForm.mapCoeff L α) :=
  mapCoeff_gaugeCovariantExtDeriv_of_forall_apply (fun x v a ↦ by
    rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
    exact hL _ _) α

/-- **A coefficient map killing all brackets turns the covariant derivative into the exterior
derivative**: if `L` vanishes on every bracket `[a, b]`, then `L ∘ d_A ξ = d(L ∘ ξ)`. This is the
degree-zero companion of `TauCeti.mapCoeff_gaugeCovariantExtDeriv_eq_mextDerivₗ`. -/
theorem mapCoeff_gaugeCovariantDeriv_eq_mextDerivₗ {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : 𝔨 →L[ℝ] F) (hL : ∀ a b, L (β a b) = 0) (A : SmoothForm I M 𝔨 1)
    (ξ : SmoothForm I M 𝔨 0) :
    SmoothForm.mapCoeff L (gaugeCovariantDeriv β A ξ) =
      mextDerivₗ I 0 (SmoothForm.mapCoeff L ξ) := by
  rw [mapCoeff_gaugeCovariantDeriv β 0 L (by simpa using hL), gaugeCovariantDeriv_zero_bracket]

/-- **The covariant derivative commutes with pullback.** For a smooth map `f`,
`f^* (d_A ξ) = d_(f^* A) (f^* ξ)`. -/
theorem mpullback_gaugeCovariantDeriv {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' 2 M'] (f : M' → M) (hf : ContMDiff I' I ∞ f)
    (A : SmoothForm I M 𝔨 1) (ξ : SmoothForm I M 𝔨 0) :
    SmoothForm.mpullback f hf (gaugeCovariantDeriv β A ξ) =
      gaugeCovariantDeriv β (SmoothForm.mpullback f hf A) (SmoothForm.mpullback f hf ξ) := by
  rw [gaugeCovariantDeriv_apply, gaugeCovariantDeriv_apply, map_add,
    SmoothForm.mextDerivₗ_mpullback]
  -- The wedge has degree `1 + 0`, which `SmoothForm.mpullback_wedgeWith` states explicitly.
  exact congrArg (_ + ·) (SmoothForm.mpullback_wedgeWith β f hf A ξ)

/-- **The covariant exterior derivative commutes with pullback.** For a smooth map `f`,
`f^* (d_A α) = d_(f^* A) (f^* α)`, for a form `α` of any degree. -/
theorem mpullback_gaugeCovariantExtDeriv {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' 2 M'] (f : M' → M) (hf : ContMDiff I' I ∞ f)
    (A : SmoothForm I M 𝔨 1) (α : SmoothForm I M 𝔨 k) :
    SmoothForm.mpullback f hf (gaugeCovariantExtDeriv β A α) =
      gaugeCovariantExtDeriv β (SmoothForm.mpullback f hf A) (SmoothForm.mpullback f hf α) := by
  rw [gaugeCovariantExtDeriv_def, gaugeCovariantExtDeriv_def, map_add, SmoothForm.mpullback_cast,
    SmoothForm.mpullback_wedgeWith, SmoothForm.mextDerivₗ_mpullback]

/-- **The curvature pulled back at a point.** For a skew-symmetric bracket and a map `f` which is
`C²` at `x`, the pullback of `F_A` at `x` is computed from the pulled-back form `a = f^* A`,
`(f^* F_A)_x (v, w) = da_x (v, w) + [a_x v, a_x w]`. Unlike `TauCeti.mpullback_gaugeCurvature`,
`f` need not be smooth everywhere, as for a local section of a principal bundle. -/
theorem mpullback_gaugeCurvature_apply_pair {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' 2 M'] (hβ : ∀ a b, β a b = -β b a) {f : M' → M}
    {x : M'} (hf : ContMDiffAt I' I 2 f x) (A : SmoothForm I M 𝔨 1) (v w : TangentSpace I' x) :
    mpullback (F := 𝔨) I' I f (gaugeCurvature β A).val x ![v, w] =
      mextDeriv (mpullback (F := 𝔨) I' I f A.val) x ![v, w] +
        β (mpullback (F := 𝔨) I' I f A.val x ![v]) (mpullback (F := 𝔨) I' I f A.val x ![w]) := by
  rw [mpullback_apply_pair, gaugeCurvature_val β hβ, ← mpullback_apply_pair,
    mpullback_mextDeriv_at hf ((A.contMDiff (f x)).of_le (m := 1) (by simp)),
    mpullback_apply_one, mpullback_apply_one]

/-- **The covariant exterior derivative pulled back at a point.** For a map `f` which is `C²` at
`x`, the pullback of `d_A b` at `x` is computed from the pulled-back forms `a = f^* A` and
`c = f^* b`, `(f^* (d_A b))_x (v, w) = dc_x (v, w) + ([a_x v, c_x w] - [a_x w, c_x v])`. Unlike
`TauCeti.mpullback_gaugeCovariantExtDeriv`, `f` need not be smooth everywhere, as for a local
section of a principal bundle. -/
theorem mpullback_gaugeCovariantExtDeriv_apply_pair {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' 2 M'] {f : M' → M} {x : M'} (hf : ContMDiffAt I' I 2 f x)
    (A b : SmoothForm I M 𝔨 1) (v w : TangentSpace I' x) :
    mpullback (F := 𝔨) I' I f (gaugeCovariantExtDeriv β A b).val x ![v, w] =
      mextDeriv (mpullback (F := 𝔨) I' I f b.val) x ![v, w] +
        (β (mpullback (F := 𝔨) I' I f A.val x ![v]) (mpullback (F := 𝔨) I' I f b.val x ![w]) -
          β (mpullback (F := 𝔨) I' I f A.val x ![w]) (mpullback (F := 𝔨) I' I f b.val x ![v])) := by
  rw [mpullback_apply_pair, gaugeCovariantExtDeriv_val, ← mpullback_apply_pair,
    mpullback_mextDeriv_at hf ((b.contMDiff (f x)).of_le (m := 1) (by simp)),
    mpullback_apply_one, mpullback_apply_one, mpullback_apply_one, mpullback_apply_one]

end TauCeti
