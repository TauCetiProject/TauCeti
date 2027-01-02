/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Immersion.SecondFundamentalForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.NondegenerateMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Tangent
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Basic

/-!
# The connection induced on a nondegenerate immersion

Let `f : M → N` be a `C²` map into a manifold with a nondegenerate metric `g` and a covariant
derivative `∇` on its tangent bundle, and suppose that all the forms induced on `M` are strong. The
tangential part of the covariant derivative along `f`,

`∇^ind_v Y = (∇_v (df Y))^⊤ ∈ T_x M`,

is then a covariant derivative on the tangent bundle of `M`. It is torsion free when `∇` is, and
compatible with the induced metric when `∇` is compatible with `g`. So the Levi-Civita connection of
`g` induces the Levi-Civita connection of the induced metric. For a `C^{n+2}` map and a metric and a
covariant derivative of class `C^n`, the induced connection has class `C^n`.

There is also a local characterization, for Levi-Civita connections on both manifolds. Let `gM` be a
nondegenerate metric on `M` which agrees with the induced forms near `x`, let `f` be `C²` at `x`,
and let `∇^M` and `∇` be Levi-Civita connections of `gM` and `g`. Then `∇^M_v Y` is at `x` the
tangential part of `∇_v (df Y)`, for vector fields `Y` differentiable at `x`. This gives the
*Gauss formula* `∇_v (df Y) = df (∇^M_v Y) + B (v, Y)`.

The model space of `N` has finite dimension throughout. The results that use compatibility of `∇`
with `g` assume that `g` has class `C^k` with `k ≠ 0`, that is, at least `C¹`.

## Main definitions

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.inducedConnection`: the induced covariant
  derivative on the tangent bundle of `M`.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `isTorsionFree_inducedConnection`: the connection induced by a torsion-free one is torsion free.
* `isMetricCompatible_inducedConnection`: the connection induced by one compatible with `g` is
  compatible with the induced metric.
* `IsLeviCivitaConnection.apply_eq_tangentialPart_alongMap`: every Levi-Civita connection of the
  induced metric is the tangential part of a Levi-Civita connection of `g`.
* `alongMap_mfderiv_eq_mfderiv_inducedConnection_add_secondFundamentalForm`,
  `IsLeviCivitaConnection.alongMap_mfderiv_eq_mfderiv_add_secondFundamentalForm`: the Gauss formula.
* `contMDiffCovariantDerivative_inducedConnection`: regularity of the induced connection.
* `IsLeviCivitaConnection.contMDiffAt_apply_of_eventually_eq_inducedFormL`,
  `IsLeviCivitaConnection.mdifferentiableAt_apply_of_eventually_eq_inducedFormL`: regularity at a
  point of a Levi-Civita connection of a metric which is the induced one near the point.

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

/-- At a point where the induced form is strong, `(∇_X (df Y))^⊤ - (∇_Y (df X))^⊤ = [X, Y]` for a
torsion-free covariant derivative. -/
theorem tangentialPart_alongMap_mfderiv_sub [IsManifold I 2 M] (ht : cov.IsTorsionFree)
    (hf : ContMDiffAt I J 2 f x) (hx : (g.inducedFormL I f x).IsInvertible)
    {X Y : Π y : M, TangentSpace I y} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    g.tangentialPart I f x (cov.alongMap I f (fun y ↦ mfderiv I J f y (Y y)) x (X x)) -
        g.tangentialPart I f x (cov.alongMap I f (fun y ↦ mfderiv I J f y (X y)) x (Y x)) =
      mlieBracket I X Y x := by
  have : IsManifold J 2 N := .of_le (n := ∞) (by norm_cast)
  have : CompleteSpace E := completeSpace_of_isInvertible_inducedFormL hx
  rw [← map_sub, cov.alongMap_mfderiv_sub_alongMap_mfderiv ht hf hX hY, tangentialPart_mfderiv hx]

/-- The product rule for the induced pairing of two vector fields, with the tangential parts of the
ambient derivatives, at a point where the induced form is strong. The covariant derivative is
compatible with `g`, and `g` has class at least `C¹`. -/
theorem IsMetricCompatible.mvfderiv_apply_mfderiv [IsManifold I 1 M]
    (hcov : g.IsMetricCompatible cov) (hk : k ≠ 0) (hf : ContMDiffAt I J 2 f x)
    (hx : (g.inducedFormL I f x).IsInvertible)
    {Y Z : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ g.inducedFormL I f y (Y y) (Z y)) x v =
      g.inducedFormL I f x
          (g.tangentialPart I f x (cov.alongMap I f (fun y ↦ mfderiv I J f y (Y y)) x v)) (Z x) +
        g.inducedFormL I f x (Y x)
          (g.tangentialPart I f x (cov.alongMap I f (fun y ↦ mfderiv I J f y (Z y)) x v)) := by
  have : IsManifold J 2 N := .of_le (n := ∞) (by norm_cast)
  simp only [inducedFormL_apply, g.apply_comm (f x) (mfderiv I J f x (Y x)),
    apply_mfderiv_tangentialPart_left hx]
  rw [hcov.mvfderiv_apply_alongMap hk (hf.mdifferentiableAt two_ne_zero)
    (hf.mdifferentiableAt_sectionCoord_mfderiv_of_mdifferentiableAt le_rfl hY)
    (hf.mdifferentiableAt_sectionCoord_mfderiv_of_mdifferentiableAt le_rfl hZ) v,
    g.apply_comm (f x) (mfderiv I J f x (Y x))]

variable (g cov) in
/-- The **induced connection** of a `C²` map `f : M → N` whose induced forms are strong, for a
nondegenerate metric and a covariant derivative `∇` on `N`: the covariant derivative on the tangent
bundle of `M` which differentiates a vector field `Y` to the tangential part of `∇ (df Y)`. -/
def inducedConnection [IsManifold I 1 M] (hf : ContMDiff I J 2 f)
    (hx : ∀ x, (g.inducedFormL I f x).IsInvertible) :
    CovariantDerivative I E (fun x : M ↦ TangentSpace I x) where
  toFun Y x := g.tangentialPart I f x ∘L cov.alongMap I f (fun y ↦ mfderiv I J f y (Y y)) x
  isCovariantDerivativeOnUniv :=
    have : IsManifold J 2 N := .of_le (n := ∞) (by norm_cast)
    { add := fun {Y Z x} hY hZ _ ↦ by
        rw [cov.alongMap_mfderiv_add (hf x) hY hZ, ContinuousLinearMap.comp_add]
      leibniz := fun {Y φ x} hY hφ _ ↦ by
        ext v
        simp only [cov.alongMap_mfderiv_smul (hf x) hφ hY, ContinuousLinearMap.comp_apply,
          add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
          tangentialPart_mfderiv (hx x)] }

/-- The induced connection differentiates `Y` to the tangential part of the derivative of `df Y`
along `f`. -/
@[simp]
theorem inducedConnection_apply [IsManifold I 1 M] (hf : ContMDiff I J 2 f)
    (hx : ∀ x, (g.inducedFormL I f x).IsInvertible) (Y : Π y : M, TangentSpace I y) (x : M)
    (v : TangentSpace I x) :
    g.inducedConnection cov hf hx Y x v =
      g.tangentialPart I f x (cov.alongMap I f (fun y ↦ mfderiv I J f y (Y y)) x v) := (rfl)

/-- **The Gauss formula for the induced connection.** The covariant derivative of `df Y` along `f`
is the sum of the image of the induced derivative of `Y` and the second fundamental form. -/
theorem alongMap_mfderiv_eq_mfderiv_inducedConnection_add_secondFundamentalForm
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
  rw [CovariantDerivative.isTorsionFree_iff]
  intro X Y x hX hY
  rw [inducedConnection_apply, inducedConnection_apply,
    tangentialPart_alongMap_mfderiv_sub ht (hf x) (hx x) hX hY]

/-- The connection induced by a covariant derivative compatible with `g` is compatible with every
nondegenerate metric given by the induced forms, in particular with the induced metric. The metric
`g` has class at least `C¹`. -/
theorem isMetricCompatible_inducedConnection [IsManifold I ∞ M]
    {gM : ContMDiffNondegenerateMetric (I := I) (M := M) l}
    (hf : ContMDiff I J 2 f) (hk : k ≠ 0) (hgM : ∀ x, gM x = g.inducedFormL I f x)
    (hcov : g.IsMetricCompatible cov) :
    gM.IsMetricCompatible (g.inducedConnection cov hf
      fun x ↦ isInvertible_inducedFormL_of_apply_eq (hgM x)) := by
  rw [isMetricCompatible_def]
  intro x Y Z hY hZ v
  simpa only [hgM, inducedConnection_apply] using
    hcov.mvfderiv_apply_mfderiv hk (hf x) (isInvertible_inducedFormL_of_apply_eq (hgM x)) hY hZ v

/-- **The induced connection is Levi-Civita.** The Levi-Civita connection of `g` induces the
Levi-Civita connection of the induced metric, for `g` of class at least `C¹`. -/
theorem isLeviCivitaConnection_inducedConnection [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {gM : ContMDiffNondegenerateMetric (I := I) (M := M) l}
    (hf : ContMDiff I J 2 f) (hk : k ≠ 0) (hgM : ∀ x, gM x = g.inducedFormL I f x)
    (hcov : g.IsLeviCivitaConnection cov) :
    gM.IsLeviCivitaConnection (g.inducedConnection cov hf
      fun x ↦ isInvertible_inducedFormL_of_apply_eq (hgM x)) := by
  have : IsManifold I 2 M := .of_le (n := ∞) (by norm_cast)
  exact isLeviCivitaConnection_iff_isMetricCompatible_and_isTorsionFree.2
    ⟨isMetricCompatible_inducedConnection hf hk hgM hcov.isMetricCompatible,
      isTorsionFree_inducedConnection hf _ hcov.isTorsionFree⟩

section Regularity

variable [T2Space N] {n : ℕ∞ω} [ENat.LEInfty n] [ContMDiffCovariantDerivative cov n]

/-- **Regularity of the induced connection at a point.** Where the map is `C^{n+2}`, the induced
derivative of a `C^{n+1}` vector field along a `C^n` vector field is `C^n`, for a metric and a
covariant derivative of class `C^n`. -/
theorem contMDiffAt_inducedConnection_apply [IsManifold I 1 M] (hf : ContMDiff I J 2 f)
    (hx : ∀ x, (g.inducedFormL I f x).IsInvertible) (hnk : n ≤ k)
    (hfx : ContMDiffAt I J (n + 1 + 1) f x) {X Y : Π y : M, TangentSpace I y}
    (hX : CMDiffAt n (T% X) x) (hY : CMDiffAt (n + 1) (T% Y) x) :
    CMDiffAt n (T% fun y ↦ g.inducedConnection cov hf hx Y y (X y)) x := by
  have hdf : ContMDiffAt I J.tangent (n + 1)
      (fun y ↦ TotalSpace.mk' F (f y) (mfderiv I J f y (Y y))) x := by
    simpa only [id_eq] using hfx.mfderiv_apply_sectionAlong (b := id) hY le_rfl
  simpa only [inducedConnection_apply] using
    contMDiffAt_tangentialPart_apply (hfx.of_le le_self_add) hnk le_rfl (hx x)
      (cov.contMDiffAt_alongMap_apply hdf hX)

/-- **Regularity of the induced connection.** The connection induced along a `C^{n+2}` map by a
metric and a covariant derivative of class `C^n` has class `C^n`. -/
theorem contMDiffCovariantDerivative_inducedConnection [IsManifold I ∞ M] [T2Space M]
    (hf : ContMDiff I J (n + 1 + 1) f)
    (hx : ∀ x, (g.inducedFormL I f x).IsInvertible) (hnk : n ≤ k) :
    ContMDiffCovariantDerivative (g.inducedConnection cov (hf.of_le
      (one_add_one_eq_two.ge.trans (add_le_add_left le_add_self 1))) hx) n where
  contMDiff.contMDiff {Y} hY := by
    rw [contMDiffOn_univ] at hY
    intro x hxu
    have : FiniteDimensional ℝ E :=
      finiteDimensional_of_injective_mfderiv (injective_mfderiv_of_isInvertible_inducedFormL (hx x))
    have : IsManifold I (n + 1) M := .of_le (n := ∞)
      (add_le_add_left ENat.LEInfty.out 1 |>.trans (by simp))
    have : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
      TangentBundle.contMDiffVectorBundle
    exact (contMDiffOn_hom_of_forall_contMDiff ENat.LEInfty.out le_rfl fun X hX y _ ↦
      (contMDiffAt_inducedConnection_apply _ hx hnk (hf y) ((hX y).of_le ENat.LEInfty.out)
        (hY y)).contMDiffWithinAt) x hxu

end Regularity

end InducedConnection

/-! ### Other covariant derivatives compatible with the induced metric -/

section Local

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  {gM : ContMDiffNondegenerateMetric (I := I) (M := M) l}
  {covM : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

/-- **The Levi-Civita connection of the induced metric is the tangential part of the ambient one.**
Let `f` be `C²` at `x`, let `g` have class at least `C¹`, let `gM` be a nondegenerate metric on `M`
given near `x` by the forms induced from `g`, and let `∇^M` and `∇` be Levi-Civita connections of
`gM` and `g`. Then `∇^M_v Y` is the tangential part of `∇_v (df Y)` at `x`. The induced form is
strong at `x`, since `gM` is nondegenerate and the model space of `M` has finite dimension. -/
theorem IsLeviCivitaConnection.apply_eq_tangentialPart_alongMap
    (hM : gM.IsLeviCivitaConnection covM) (hcov : g.IsLeviCivitaConnection cov)
    (hk : k ≠ 0) (hf : ContMDiffAt I J 2 f x) (hgM : ∀ᶠ y in 𝓝 x, gM y = g.inducedFormL I f y)
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    covM Y x v =
      g.tangentialPart I f x (cov.alongMap I f (fun y ↦ mfderiv I J f y (Y y)) x v) := by
  have : IsManifold I 2 M := .of_le (n := ∞) (by norm_cast)
  have hx : (g.inducedFormL I f x).IsInvertible :=
    isInvertible_inducedFormL_of_apply_eq hgM.self_of_nhds
  refine (gM.isStrong.isInvertible x).injective ?_
  ext w
  have hX := FiberBundle.mdifferentiableAt_extend I E v
  have hZ := FiberBundle.mdifferentiableAt_extend I E w
  -- Both operators are torsion free and compatible with `gM` at `x`, so both satisfy the Koszul
  -- formula of `gM` at `x`.
  have h₁ := hM.two_apply_eq_koszul hX hY hZ
  have h₂ := two_apply_eq_koszulBilinear_of_apply_sub_apply_eq_mlieBracket (b := fun y ↦ gM y)
    (D := fun V ↦ g.tangentialPart I f x ∘L cov.alongMap I f (fun y ↦ mfderiv I J f y (V y)) x)
    (fun _ _ hU hV ↦ tangentialPart_alongMap_mfderiv_sub hcov.isTorsionFree hf hx hU hV)
    gM.apply_comm (fun U V W _ hV hW ↦ by
      have heq : (fun y ↦ gM y (V y) (W y)) =ᶠ[𝓝 x] fun y ↦ g.inducedFormL I f y (V y) (W y) :=
        hgM.mono fun y hy ↦ by simp only [hy]
      rw [heq.mvfderiv_eq, hgM.self_of_nhds]
      exact hcov.isMetricCompatible.mvfderiv_apply_mfderiv hk hf hx hV hW (U x)) hX hY hZ
  rw [gM.koszul_apply] at h₁
  rw [koszulBilinear_apply] at h₂
  simp only [FiberBundle.extend_apply_self, ContinuousLinearMap.comp_apply] at h₁ h₂
  linarith

/-- **The tangential part of the ambient derivative, tested on tangent vectors.** Let `f` be `C²` at
`x`, let `g` have class at least `C¹`, let `gM` be a nondegenerate metric on `M` given near `x` by
the forms induced from `g`, and let `∇^M` and `∇` be Levi-Civita connections of `gM` and `g`. Then
`gM (∇^M_v Y, w) = g (∇_v (df Y), df w)` at `x`. -/
theorem IsLeviCivitaConnection.apply_eq_apply_alongMap_mfderiv
    (hM : gM.IsLeviCivitaConnection covM) (hcov : g.IsLeviCivitaConnection cov)
    (hk : k ≠ 0) (hf : ContMDiffAt I J 2 f x) (hgM : ∀ᶠ y in 𝓝 x, gM y = g.inducedFormL I f y)
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) (v w : TangentSpace I x) :
    gM x (covM Y x v) w =
      g (f x) (cov.alongMap I f (fun y ↦ mfderiv I J f y (Y y)) x v) (mfderiv I J f x w) := by
  have hx : (g.inducedFormL I f x).IsInvertible :=
    isInvertible_inducedFormL_of_apply_eq hgM.self_of_nhds
  rw [hM.apply_eq_tangentialPart_alongMap hcov hk hf hgM hY, hgM.self_of_nhds, inducedFormL_apply,
    apply_mfderiv_tangentialPart_left hx]

/-- **The Gauss formula.** Let `f` be `C²` at `x`, let `g` have class at least `C¹`, let `gM` be a
nondegenerate metric on `M` given near `x` by the forms induced from `g`, and let `∇^M` and `∇` be
Levi-Civita connections of `gM` and `g`. Then `∇_v (df Y) = df (∇^M_v Y) + B (v, Y)` at `x`. -/
theorem IsLeviCivitaConnection.alongMap_mfderiv_eq_mfderiv_add_secondFundamentalForm
    (hM : gM.IsLeviCivitaConnection covM) (hcov : g.IsLeviCivitaConnection cov)
    (hk : k ≠ 0) (hf : ContMDiffAt I J 2 f x)
    (hgM : ∀ᶠ y in 𝓝 x, gM y = g.inducedFormL I f y)
    {Y : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    cov.alongMap I f (fun y ↦ mfderiv I J f y (Y y)) x v =
      mfderiv I J f x (covM Y x v) + g.secondFundamentalForm I cov f x v (Y x) := by
  have : IsManifold I 2 M := .of_le (n := ∞) (by norm_cast)
  have hx : (g.inducedFormL I f x).IsInvertible :=
    isInvertible_inducedFormL_of_apply_eq hgM.self_of_nhds
  rw [hM.apply_eq_tangentialPart_alongMap hcov hk hf hgM hY,
    secondFundamentalForm_apply hf hx hY, mfderiv_tangentialPart_add_normalPart]

/-- Near `x`, `∇^M_Y Z` is the tangential part of `∇_Y (df Z)`. -/
private theorem eventually_apply_eq_tangentialPart_alongMap
    (hM : gM.IsLeviCivitaConnection covM) (hcov : g.IsLeviCivitaConnection cov)
    (hk : k ≠ 0) (hf : ContMDiffAt I J 2 f x) (hgM : ∀ᶠ y in 𝓝 x, gM y = g.inducedFormL I f y)
    {Z : Π y : M, TangentSpace I y} (hZ : ∀ᶠ y in 𝓝 x, MDiffAt (T% Z) y)
    (Y : Π y : M, TangentSpace I y) :
    ∀ᶠ y in 𝓝 x, covM Z y (Y y) =
      g.tangentialPart I f y (cov.alongMap I f (fun y ↦ mfderiv I J f y (Z y)) y (Y y)) := by
  have : IsManifold J 2 N := .of_le (n := ∞) (by norm_cast)
  have : IsManifold I 2 M := .of_le (n := ∞) (by norm_cast)
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by simp)).1 hf,
    eventually_eventually_nhds.2 hgM, hZ] with y hfy hgy hZy
  exact hM.apply_eq_tangentialPart_alongMap hcov hk hfy hgy hZy (Y y)

/-- **Regularity of the Levi-Civita connection of the induced metric.** Let `f` be `C^{n+2}` at `x`,
let `g` have class at least `C¹` and `C^n`, let `gM` be a nondegenerate metric on `M` given near `x`
by the forms induced from `g`, and let `∇^M` and `∇` be Levi-Civita connections of `gM` and `g`,
with `∇` of class `C^n`. Then `∇^M_Y Z` is `C^n` at `x` for a `C^n` vector field `Y` and a `C^{n+1}`
vector field `Z`. -/
theorem IsLeviCivitaConnection.contMDiffAt_apply_of_eventually_eq_inducedFormL [T2Space N]
    {n : ℕ∞ω} [ENat.LEInfty n] [ContMDiffCovariantDerivative cov n]
    (hM : gM.IsLeviCivitaConnection covM) (hcov : g.IsLeviCivitaConnection cov)
    (hk : k ≠ 0) (hnk : n ≤ k) (hf : ContMDiffAt I J (n + 1 + 1) f x)
    (hgM : ∀ᶠ y in 𝓝 x, gM y = g.inducedFormL I f y) {Y Z : Π y : M, TangentSpace I y}
    (hY : CMDiffAt n (T% Y) x) (hZ : CMDiffAt (n + 1) (T% Z) x) :
    CMDiffAt n (T% fun y ↦ covM Z y (Y y)) x := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by norm_cast)
  have hdZ : ContMDiffAt I J.tangent (n + 1)
      (fun y ↦ TotalSpace.mk' F (f y) (mfderiv I J f y (Z y))) x := by
    simpa only [id_eq] using hf.mfderiv_apply_sectionAlong (b := id) hZ le_rfl
  have h2 : (2 : ℕ∞ω) ≤ n + 1 + 1 := by
    rw [← one_add_one_eq_two]; gcongr; exact le_add_self
  exact (contMDiffAt_tangentialPart_apply (hf.of_le le_self_add) hnk le_rfl
    (isInvertible_inducedFormL_of_apply_eq hgM.self_of_nhds)
    (cov.contMDiffAt_alongMap_apply hdZ hY)).congr_of_eventuallyEq
      ((eventually_apply_eq_tangentialPart_alongMap hM hcov hk (hf.of_le h2) hgM
        ((hZ.of_le le_add_self).eventually_mdifferentiableAt one_ne_zero) Y).mono
          fun y hy ↦ congrArg (TotalSpace.mk' E y) hy)

/-- **Differentiability of the Levi-Civita connection of the induced metric.** Let `f` be `C³` at
`x`, let `g` have class at least `C¹`, let `gM` be a nondegenerate metric on `M` given near `x` by
the forms induced from `g`, and let `∇^M` and `∇` be Levi-Civita connections of `gM` and `g`, with
`∇` of class `C¹`. Then `∇^M_Y Z` is differentiable at `x` for a vector field `Y` differentiable at
`x` and a vector field `Z` of class `C²` at `x`. -/
theorem IsLeviCivitaConnection.mdifferentiableAt_apply_of_eventually_eq_inducedFormL [T2Space N]
    [ContMDiffCovariantDerivative cov 1]
    (hM : gM.IsLeviCivitaConnection covM) (hcov : g.IsLeviCivitaConnection cov)
    (hk : k ≠ 0) (hf : ContMDiffAt I J 3 f x) (hgM : ∀ᶠ y in 𝓝 x, gM y = g.inducedFormL I f y)
    {Y Z : Π y : M, TangentSpace I y} (hY : MDiffAt (T% Y) x) (hZ : CMDiffAt 2 (T% Z) x) :
    MDiffAt (T% fun y ↦ covM Z y (Y y)) x := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by norm_cast)
  have hf2 : ContMDiffAt I J 2 f x := hf.of_le (by norm_num)
  have hdZ : ContMDiffAt I J.tangent 2
      (fun y ↦ TotalSpace.mk' F (f y) (mfderiv I J f y (Z y))) x :=
    hf.mfderiv_apply_sectionAlong (b := id) hZ (by norm_num)
  exact (mdifferentiableAt_tangentialPart_apply hk hf2
    (isInvertible_inducedFormL_of_apply_eq hgM.self_of_nhds)
    (cov.mdifferentiableAt_alongMap_apply le_rfl hdZ hY)).congr_of_eventuallyEq
      ((eventually_apply_eq_tangentialPart_alongMap hM hcov hk hf2 hgM
        (hZ.eventually_mdifferentiableAt two_ne_zero) Y).mono
          fun y hy ↦ congrArg (TotalSpace.mk' E y) hy)

end Local

end TauCeti.Manifold.ContMDiffNondegenerateMetric
