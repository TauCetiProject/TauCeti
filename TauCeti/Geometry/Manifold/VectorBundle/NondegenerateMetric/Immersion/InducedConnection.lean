/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Immersion.SecondFundamentalForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.NondegenerateMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Tangent

/-!
# The connection induced on a nondegenerate immersion

Let `f : M → N` be a `C²` map into a manifold with a nondegenerate metric `g` and a covariant
derivative `∇` on its tangent bundle, and suppose that all the forms induced on `M` are strong. The
tangential part of the covariant derivative along `f`,

`∇^ind_v Y = (∇_v (df Y))^⊤ ∈ T_x M`,

is then a covariant derivative on the tangent bundle of `M`. It is torsion free when `∇` is, and
compatible with the induced metric when `∇` is compatible with `g`. So the Levi-Civita connection of
`g` induces the Levi-Civita connection of the induced metric. The ambient metric is not required to
be strong, only the induced one.

The last statement also holds locally and for any covariant derivative on `M`: if `gM` is a
nondegenerate metric on `M` which agrees with the induced forms near `x`, then a torsion-free
covariant derivative compatible with `gM` is at `x` the tangential part of the ambient one. This
gives the *Gauss formula* `∇_v (df Y) = df (∇^M_v Y) + B (v, Y)`.

## Main definitions

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.inducedConnection`: the induced covariant
  derivative on the tangent bundle of `M`.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `isTorsionFree_inducedConnection`, `isMetricCompatible_inducedConnection`: the induced connection
  is torsion free, and compatible with the induced metric.
* `IsLeviCivitaConnection.apply_eq_tangentialPart_alongMap`: every torsion-free covariant derivative
  compatible with the induced metric is given by the tangential part.
* `IsLeviCivitaConnection.alongMap_mfderiv_eq`: the Gauss formula.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 4 (the induced connection and the Gauss formula).
-/

public section

noncomputable section

open Bundle Filter CovariantDerivative VectorField
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {k l : ℕ∞ω} {g : ContMDiffNondegenerateMetric (I := J) (M := N) k}
  {cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)} {f : M → N} {x : M}

section InducedConnection

variable [IsManifold I 1 M]

variable (g cov) in
/-- The **induced connection** of a `C²` map `f : M → N` whose induced forms are strong, for a
nondegenerate metric and a covariant derivative `∇` on `N`: the covariant derivative on the tangent
bundle of `M` which differentiates a vector field `Y` to the tangential part of `∇ (df Y)`. -/
def inducedConnection (hf : ContMDiff I J 2 f) (hx : ∀ x, (g.inducedFormL I f x).IsInvertible) :
    CovariantDerivative I E (fun x : M ↦ TangentSpace I x) where
  toFun Y x := g.tangentialPart I f x ∘L cov.alongMap I f (fun y ↦ mfderiv I J f y (Y y)) x
  isCovariantDerivativeOnUniv :=
    have : IsManifold J 2 N := .of_le (n := ∞) (by norm_cast)
    { add := fun {Y Z x} hY hZ _ ↦ by
        have h : (fun y ↦ mfderiv I J f y ((Y + Z) y)) =
            (fun y ↦ mfderiv I J f y (Y y)) + fun y ↦ mfderiv I J f y (Z y) :=
          funext fun y ↦ map_add _ _ _
        rw [h, cov.alongMap_add f _ _
          ((hf x).mdifferentiableAt_sectionCoord_mfderiv_of_mdifferentiableAt le_rfl hY)
          ((hf x).mdifferentiableAt_sectionCoord_mfderiv_of_mdifferentiableAt le_rfl hZ),
          ContinuousLinearMap.comp_add]
      leibniz := fun {Y φ x} hY hφ _ ↦ by
        have h : (fun y ↦ mfderiv I J f y ((φ • Y) y)) = φ • fun y ↦ mfderiv I J f y (Y y) :=
          funext fun y ↦ map_smul _ _ _
        ext v
        simp only [h, cov.alongMap_smul f _ φ hφ
          ((hf x).mdifferentiableAt_sectionCoord_mfderiv_of_mdifferentiableAt le_rfl hY),
          ContinuousLinearMap.comp_apply, add_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply, map_add, map_smul, tangentialPart_mfderiv (hx x)] }

/-- The induced connection differentiates `Y` to the tangential part of the derivative of `df Y`
along `f`. -/
@[simp]
theorem inducedConnection_apply (hf : ContMDiff I J 2 f)
    (hx : ∀ x, (g.inducedFormL I f x).IsInvertible) (Y : Π y : M, TangentSpace I y) (x : M)
    (v : TangentSpace I x) :
    g.inducedConnection cov hf hx Y x v =
      g.tangentialPart I f x (cov.alongMap I f (fun y ↦ mfderiv I J f y (Y y)) x v) := (rfl)

/-- **The Gauss formula for the induced connection.** The covariant derivative of `df Y` along `f`
is the sum of the image of the induced derivative of `Y` and the second fundamental form. -/
theorem alongMap_mfderiv_eq_mfderiv_inducedConnection_add [FiniteDimensional ℝ E]
    [IsManifold I 2 M] (hf : ContMDiff I J 2 f) (hx : ∀ x, (g.inducedFormL I f x).IsInvertible)
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    cov.alongMap I f (fun y ↦ mfderiv I J f y (Y y)) x v =
      mfderiv I J f x (g.inducedConnection cov hf hx Y x v) +
        g.secondFundamentalForm I cov f x v (Y x) := by
  rw [inducedConnection_apply, secondFundamentalForm_apply (hf x) (hx x) hY,
    mfderiv_tangentialPart_add_normalPart]

/-- The connection induced by a torsion-free covariant derivative is torsion free. -/
theorem isTorsionFree_inducedConnection [IsManifold I 2 M]
    (hf : ContMDiff I J 2 f) (hx : ∀ x, (g.inducedFormL I f x).IsInvertible)
    (ht : cov.IsTorsionFree) : (g.inducedConnection cov hf hx).IsTorsionFree := by
  have : IsManifold J 2 N := .of_le (n := ∞) (by norm_cast)
  rw [CovariantDerivative.isTorsionFree_iff]
  intro X Y x hX hY
  have : CompleteSpace E := completeSpace_of_isInvertible_inducedFormL (hx x)
  rw [inducedConnection_apply, inducedConnection_apply, ← map_sub,
    cov.alongMap_mfderiv_sub_alongMap_mfderiv ht (hf x) hX hY, tangentialPart_mfderiv (hx x)]

/-- The connection induced by a covariant derivative compatible with `g` is compatible with every
nondegenerate metric given by the induced forms, in particular with the induced metric. -/
theorem isMetricCompatible_inducedConnection [IsManifold I ∞ M]
    {gM : ContMDiffNondegenerateMetric (I := I) (M := M) l}
    (hf : ContMDiff I J 2 f) (hx : ∀ x, (g.inducedFormL I f x).IsInvertible) (hk : k ≠ 0)
    (hgM : ∀ x, gM x = g.inducedFormL I f x) (hcov : g.IsMetricCompatible cov) :
    gM.IsMetricCompatible (g.inducedConnection cov hf hx) := by
  have : IsManifold J 2 N := .of_le (n := ∞) (by norm_cast)
  rw [isMetricCompatible_def]
  intro x Y Z hY hZ v
  have h := hcov.mvfderiv_apply_alongMap hk ((hf x).mdifferentiableAt two_ne_zero)
    ((hf x).mdifferentiableAt_sectionCoord_mfderiv_of_mdifferentiableAt le_rfl hY)
    ((hf x).mdifferentiableAt_sectionCoord_mfderiv_of_mdifferentiableAt le_rfl hZ) v
  simp only [hgM, inducedFormL_apply]
  rw [h, g.apply_comm (f x) (mfderiv I J f x (Y x)),
    g.apply_comm (f x) (mfderiv I J f x (Y x)), ← inducedFormL_apply, ← inducedFormL_apply,
    inducedConnection_apply, inducedConnection_apply, inducedFormL_tangentialPart (hx x),
    inducedFormL_tangentialPart (hx x)]

/-- **The induced connection is Levi-Civita.** The Levi-Civita connection of `g` induces the
Levi-Civita connection of the induced metric. -/
theorem isLeviCivitaConnection_inducedConnection [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {gM : ContMDiffNondegenerateMetric (I := I) (M := M) l}
    (hf : ContMDiff I J 2 f) (hx : ∀ x, (g.inducedFormL I f x).IsInvertible) (hk : k ≠ 0)
    (hgM : ∀ x, gM x = g.inducedFormL I f x) (hcov : g.IsLeviCivitaConnection cov) :
    gM.IsLeviCivitaConnection (g.inducedConnection cov hf hx) := by
  have : IsManifold I 2 M := .of_le (n := ∞) (by norm_cast)
  exact isLeviCivitaConnection_iff_isMetricCompatible_and_isTorsionFree.2
    ⟨isMetricCompatible_inducedConnection hf hx hk hgM hcov.isMetricCompatible,
      isTorsionFree_inducedConnection hf hx hcov.isTorsionFree⟩

end InducedConnection

/-! ### Other covariant derivatives compatible with the induced metric -/

section Local

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  {gM : ContMDiffNondegenerateMetric (I := I) (M := M) l}
  {covM : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

/-- **The tangential part of the ambient derivative, tested on tangent vectors.** Let `f` be `C²` at
`x`, let `gM` be a nondegenerate metric on `M` given near `x` by the forms induced from `g`, and let
`∇^M` and `∇` be Levi-Civita connections of `gM` and `g`. Then
`gM (∇^M_v Y, w) = g (∇_v (df Y), df w)` at `x`. The induced form need not be strong. -/
theorem IsLeviCivitaConnection.apply_eq_apply_alongMap_mfderiv
    (hM : gM.IsLeviCivitaConnection covM) (hcov : g.IsLeviCivitaConnection cov)
    (hk : k ≠ 0) (hf : ContMDiffAt I J 2 f x) (hgM : ∀ᶠ y in 𝓝 x, gM y = g.inducedFormL I f y)
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) (v w : TangentSpace I x) :
    gM x (covM Y x v) w =
      g (f x) (cov.alongMap I f (fun y ↦ mfderiv I J f y (Y y)) x v) (mfderiv I J f x w) := by
  have : IsManifold J 2 N := .of_le (n := ∞) (by norm_cast)
  have : IsManifold I 2 M := .of_le (n := ∞) (by norm_cast)
  have hf1 : MDifferentiableAt I J f x := hf.mdifferentiableAt two_ne_zero
  let X : Π y : M, TangentSpace I y := FiberBundle.extend E v
  let Z : Π y : M, TangentSpace I y := FiberBundle.extend E w
  have hX : MDiffAt (T% X) x := FiberBundle.mdifferentiableAt_extend I E v
  have hZ : MDiffAt (T% Z) x := FiberBundle.mdifferentiableAt_extend I E w
  -- `A U V W` pairs the derivative of `df V` along `U` with `df W`.
  let A : (Π y : M, TangentSpace I y) → (Π y : M, TangentSpace I y) →
      (Π y : M, TangentSpace I y) → ℝ := fun U V W ↦
    g (f x) (cov.alongMap I f (fun y ↦ mfderiv I J f y (V y)) x (U x)) (mfderiv I J f x (W x))
  -- The product rule for the induced pairing of two fields.
  have hdiff {U V W : Π y : M, TangentSpace I y} (hV : MDiffAt (T% V) x)
      (hW : MDiffAt (T% W) x) :
      mvfderiv I (fun y ↦ gM y (V y) (W y)) x (U x) = A U V W + A U W V := by
    have heq : (fun y ↦ gM y (V y) (W y)) =ᶠ[𝓝 x]
        fun y ↦ g (f y) (mfderiv I J f y (V y)) (mfderiv I J f y (W y)) :=
      hgM.mono fun y hy ↦ by simp only [hy, inducedFormL_apply]
    rw [heq.mvfderiv_eq, hcov.isMetricCompatible.mvfderiv_apply_alongMap hk hf1
      (hf.mdifferentiableAt_sectionCoord_mfderiv_of_mdifferentiableAt le_rfl hV)
      (hf.mdifferentiableAt_sectionCoord_mfderiv_of_mdifferentiableAt le_rfl hW),
      g.apply_comm (f x) (mfderiv I J f x (V x))]
  -- The differential carries brackets to differences of covariant derivatives along `f`.
  have hbracket {U V W : Π y : M, TangentSpace I y} (hU : MDiffAt (T% U) x)
      (hV : MDiffAt (T% V) x) :
      gM x (mlieBracket I U V x) (W x) = A U V W - A V U W := by
    rw [hgM.self_of_nhds, inducedFormL_apply,
      ← cov.alongMap_mfderiv_sub_alongMap_mfderiv hcov.isTorsionFree hf hU hV, map_sub, sub_apply]
  have hkos := hM.two_apply_eq_koszul hX hY hZ
  rw [koszul_apply, hdiff hY hZ, hdiff hZ hX, hdiff hX hY, hbracket hX hY, hbracket hX hZ,
    hbracket hY hZ] at hkos
  have hv : X x = v := FiberBundle.extend_apply_self E v
  have hw : Z x = w := FiberBundle.extend_apply_self E w
  simp only [A, hv, hw] at hkos
  linarith

/-- **The Levi-Civita connection of the induced metric is the tangential part of the ambient one.**
Let `f` be `C²` at `x`, let `gM` be a nondegenerate metric on `M` given near `x` by the forms
induced from `g`, strong at `x`, and let `∇^M` and `∇` be Levi-Civita connections
of `gM` and `g`. Then `∇^M_v Y` is the tangential part of `∇_v (df Y)` at `x`. -/
theorem IsLeviCivitaConnection.apply_eq_tangentialPart_alongMap
    (hM : gM.IsLeviCivitaConnection covM) (hcov : g.IsLeviCivitaConnection cov)
    (hk : k ≠ 0) (hf : ContMDiffAt I J 2 f x) (hx : (g.inducedFormL I f x).IsInvertible)
    (hgM : ∀ᶠ y in 𝓝 x, gM y = g.inducedFormL I f y)
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    covM Y x v =
      g.tangentialPart I f x (cov.alongMap I f (fun y ↦ mfderiv I J f y (Y y)) x v) := by
  refine (eq_tangentialPart_iff hx).2 fun w ↦ ?_
  rw [← hM.apply_eq_apply_alongMap_mfderiv hcov hk hf hgM hY, hgM.self_of_nhds,
    inducedFormL_apply]

/-- **The Gauss formula.** Let `f` be `C²` at `x`, let `gM` be a nondegenerate metric on `M` given
near `x` by the forms induced from `g`, and let `∇^M` and `∇` be Levi-Civita connections
of `gM` and `g`. Then `∇_v (df Y) = df (∇^M_v Y) + B (v, Y)` at `x`. -/
theorem IsLeviCivitaConnection.alongMap_mfderiv_eq
    (hM : gM.IsLeviCivitaConnection covM) (hcov : g.IsLeviCivitaConnection cov)
    (hk : k ≠ 0) (hf : ContMDiffAt I J 2 f x)
    (hgM : ∀ᶠ y in 𝓝 x, gM y = g.inducedFormL I f y)
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    cov.alongMap I f (fun y ↦ mfderiv I J f y (Y y)) x v =
      mfderiv I J f x (covM Y x v) + g.secondFundamentalForm I cov f x v (Y x) := by
  have : IsManifold I 2 M := .of_le (n := ∞) (by norm_cast)
  have hx : (g.inducedFormL I f x).IsInvertible := hgM.self_of_nhds ▸ gM.isStrong.isInvertible x
  rw [hM.apply_eq_tangentialPart_alongMap hcov hk hf hx hgM hY,
    secondFundamentalForm_apply hf hx hY, mfderiv_tangentialPart_add_normalPart]

end Local

end TauCeti.Manifold.ContMDiffNondegenerateMetric
