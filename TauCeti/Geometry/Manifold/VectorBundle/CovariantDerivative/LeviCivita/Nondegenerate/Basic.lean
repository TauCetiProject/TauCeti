/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Pairing
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic

/-!
# Levi-Civita connections of nondegenerate metrics

Let `g` be a field of symmetric nondegenerate bilinear forms of class `C^k` on the tangent bundle
of `M`, as bundled by `TauCeti.Manifold.ContMDiffNondegenerateMetric`; no positivity is assumed, so
this covers pseudo-Riemannian metrics of every signature. This file states what it means for a
covariant derivative `∇` on `TM` to be compatible with `g`,

`X (g (Y, Z)) = g (∇_X Y, Z) + g (Y, ∇_X Z)`,

and to be a Levi-Civita connection of `g`, that is, torsion free and compatible with `g`.
The canonical connection of a bundled Riemannian metric is Levi-Civita for its associated
nondegenerate metric (`isLeviCivitaConnection_toNondegenerateMetric_leviCivitaConnection`).

The Koszul formula

`2 g (∇_X Y, Z) = X g(Y, Z) + Y g(Z, X) - Z g(X, Y) + g([X, Y], Z) - g([X, Z], Y) - g([Y, Z], X)`

holds for every torsion-free covariant derivative compatible with `g`, and conversely characterizes
them. Since `g` is nondegenerate, a tangent vector is determined by its pairings with differentiable
vector fields, so the Koszul formula determines `∇_X Y` for every `Y` differentiable at the base
point: a torsion-free connection compatible with a nondegenerate metric is unique on differentiable
vector fields. This is the uniqueness half of the fundamental theorem of pseudo-Riemannian
geometry.

In the first part of the file, the Koszul formula, its characterization of torsion-free compatible
connections and the uniqueness theorem hold at every regularity `k` of `g` and on manifolds
modelled on any real normed space; only the tensoriality lemmas for the Koszul expression need
`k ≠ 0` and a complete model. Torsion-freeness is then the Lie-bracket condition
`CovariantDerivative.IsTorsionFree`, `∇_X Y - ∇_Y X = [X, Y]`, since Mathlib's torsion tensor
assumes a finite-dimensional model, and nondegeneracy is injectivity of `g` into the continuous
dual: no continuous inverse is needed, so uniqueness also holds for weak metrics on Banach
manifolds, for which existence of a compatible torsion-free connection does not follow from
nondegeneracy alone. On finite-dimensional manifolds a Levi-Civita connection is a compatible
connection whose torsion tensor vanishes. The vanishing covariant metric derivative characterizes
compatibility for metrics of nonzero regularity.

For the metric of a Riemannian bundle instance, these notions agree with Mathlib's
`CovariantDerivative.IsMetricCompatible` and `CovariantDerivative.IsLeviCivitaConnection`, and
Mathlib's `CovariantDerivative.leviCivitaConnection` is a Levi-Civita connection of
the nondegenerate metric obtained from the bundled Riemannian metric.

## Main definitions and results

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.koszul`: the Koszul expression of `g`.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible`: compatibility of a covariant
  derivative on `TM` with `g`; for `k ≠ 0` such a derivative preserves the pairing `g`
  (`TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.preservesPairing`).
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.two_apply_eq_koszul` and
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.isMetricCompatible_and_isTorsionFree_iff`: the
  Koszul formula for a torsion-free connection compatible with a metric of any regularity on a
  manifold modelled on any normed space, and its characterization of such connections.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.leviCivitaConnection_unique`: two torsion-free
  connections compatible with a metric of any regularity, strong or weak, agree on vector fields
  differentiable at the base point.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.isMetricCompatible_iff_derivBilinearTensor_eq_zero`
  characterizes compatibility with `g` as the vanishing of the covariant derivative `∇g` of `g`.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLeviCivitaConnection`: a torsion-free covariant
  derivative compatible with `g`.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLeviCivitaConnection.two_apply_eq_koszul` and
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.isLeviCivitaConnection_iff`: the Koszul formula,
  and its characterization of the Levi-Civita connections of a metric on a
  finite-dimensional manifold.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLeviCivitaConnection.uniqueness` and
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLeviCivitaConnection.difference_eq_zero`:
  uniqueness of the Levi-Civita connection of `g` on differentiable vector fields.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.isMetricCompatible_ofRiemannianBundle_iff`:
  compatibility with the metric of a Riemannian bundle, regarded as a nondegenerate metric, is
  `CovariantDerivative.IsMetricCompatible`.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.isLeviCivitaConnection_iff_of_apply_eq_inner`:
  for a metric given by a Riemannian bundle instance, the comparison with
  `CovariantDerivative.IsLeviCivitaConnection`.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Ch. 3, Thm. 11.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Thm. 5.10.
* M. Bruveris, *Riemannian geometry for shape analysis and computational anatomy*,
  arXiv:1807.11290, §2.3: the Koszul formula on Banach manifolds and the representability
  condition for weak metrics.
* `Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita`: the
  `injective_inner_mdifferentiableAt_vectorField`, `IsLeviCivitaConnection.apply_eq_extend`, and
  `IsLeviCivitaConnection.uniqueness` arguments adapted here, with the inner product replaced by
  `g` and positivity by nondegeneracy.
* `TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic`: the
  positive-definite Koszul development generalized here to `g`.
-/

public section

open Bundle FiberBundle VectorField
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {cov cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {X Y Z : Π x : M, TangentSpace I x} {x : M}

section AnyRegularity

variable {k : ℕ∞ω} (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)

/-! ### Nondegeneracy along differentiable vector fields -/

/-- A tangent vector is determined by its pairings under a nondegenerate metric with the values of
vector fields that are differentiable at its base point. -/
theorem injective_apply_mdifferentiableAt_vectorField (x : M) :
    Function.Injective fun u : TangentSpace I x ↦
      fun (Z : Π x : M, TangentSpace I x) (_ : MDiffAt (T% Z) x) ↦ g x u (Z x) := by
  intro u u' h
  rw [← sub_eq_zero]
  refine (g.nondegenerate x).1 _ fun w ↦ ?_
  have hw := congr_fun₂ h (extend E w) (mdifferentiableAt_extend I E w)
  simp only [extend_apply_self] at hw
  simp [hw]

/-! ### The Koszul expression -/

/-- The right-hand side of the Koszul formula for the metric `g`,

`X g(Y, Z) + Y g(Z, X) - Z g(X, Y) + g([X, Y], Z) - g([X, Z], Y) - g([Y, Z], X)`,

evaluated at `x`. For a torsion-free covariant derivative `∇` compatible with `g` it computes
`2 g(∇_X Y, Z)`, by
`TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.two_apply_eq_koszul`. -/
def koszul (X Y Z : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  TauCeti.Manifold.koszulBilinear I g X Y Z x

/-- The defining formula for the Koszul expression of a nondegenerate metric. -/
theorem koszul_apply (X Y Z : Π x : M, TangentSpace I x) (x : M) :
    g.koszul X Y Z x =
      mvfderiv I (fun y ↦ g y (Y y) (Z y)) x (X x)
        + mvfderiv I (fun y ↦ g y (Z y) (X y)) x (Y x)
        - mvfderiv I (fun y ↦ g y (X y) (Y y)) x (Z x)
        + g x (mlieBracket I X Y x) (Z x)
        - g x (mlieBracket I X Z x) (Y x)
        - g x (mlieBracket I Y Z x) (X x) :=
  TauCeti.Manifold.koszulBilinear_apply g X Y Z x

/-- Antisymmetrizing the Koszul expression in its first two arguments returns twice the pairing
of the Lie bracket with the third argument. -/
theorem koszul_sub_koszul_swap_first_two :
    g.koszul X Y Z x - g.koszul Y X Z x = 2 * g x (mlieBracket I X Y x) (Z x) :=
  TauCeti.Manifold.koszulBilinear_sub_koszulBilinear_swap_first_two g.apply_comm

/-- Symmetrizing the Koszul expression in its last two arguments returns twice the derivative of
their pairing along the first argument. -/
theorem koszul_add_koszul_swap_last_two :
    g.koszul Z X Y x + g.koszul Z Y X x =
      2 * mvfderiv I (fun y ↦ g y (X y) (Y y)) x (Z x) :=
  TauCeti.Manifold.koszulBilinear_add_koszulBilinear_swap_last_two g.apply_comm

/-- For a metric whose pairing is the inner product of a Riemannian bundle instance, the Koszul
expression is `TauCeti.Manifold.koszul`. -/
theorem koszul_eq_of_apply_eq_inner [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ x (v w : TangentSpace I x), g x v w = inner ℝ v w) :
    g.koszul X Y Z x = TauCeti.Manifold.koszul I X Y Z x := by
  simp only [koszul_apply, TauCeti.Manifold.koszul_apply, hg]

/-! ### Tensoriality of the Koszul expression -/

section Koszul

variable [CompleteSpace E] {Y' : Π x : M, TangentSpace I x} {f : M → ℝ}

/-- The Koszul expression is additive in the differentiated vector field. -/
theorem koszul_add_second (hk : k ≠ 0) (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (hY' : MDiffAt (T% Y') x) (hZ : MDiffAt (T% Z) x) :
    g.koszul X (Y + Y') Z x = g.koszul X Y Z x + g.koszul X Y' Z x := by
  simpa only [koszul] using
    (TauCeti.Manifold.koszulBilinear_add_second (b := g)
      (fun hU hV ↦ g.mdifferentiableAt_apply hk hU hV) hX hY hY' hZ)

/-- The Koszul expression obeys the connection Leibniz rule in its second argument. -/
theorem koszul_smul_second (hk : k ≠ 0) (hf : MDiffAt f x) (hX : MDiffAt (T% X) x)
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    g.koszul X (f • Y) Z x =
      f x * g.koszul X Y Z x + 2 * d% f x (X x) * g x (Y x) (Z x) := by
  simpa only [koszul] using
    (TauCeti.Manifold.koszulBilinear_smul_second (b := g)
      (fun hU hV ↦ g.mdifferentiableAt_apply hk hU hV) g.apply_comm hf hX hY hZ)

/-- The Koszul expression is tensorial in its first argument. -/
theorem tensorialAt_koszul_first (hk : k ≠ 0) (hY : MDiffAt (T% Y) x)
    (hZ : MDiffAt (T% Z) x) :
    TensorialAt I E (fun X : Π y : M, TangentSpace I y ↦ g.koszul X Y Z x) x := by
  simpa only [koszul] using
    (TauCeti.Manifold.tensorialAt_koszulBilinear_first (b := g)
      (fun hU hV ↦ g.mdifferentiableAt_apply hk hU hV) g.apply_comm hY hZ)

/-- The Koszul expression is tensorial in its third argument. -/
theorem tensorialAt_koszul_third (hk : k ≠ 0) (hX : MDiffAt (T% X) x)
    (hY : MDiffAt (T% Y) x) :
    TensorialAt I E (fun Z : Π y : M, TangentSpace I y ↦ g.koszul X Y Z x) x := by
  simpa only [koszul] using
    (TauCeti.Manifold.tensorialAt_koszulBilinear_third (b := g)
      (fun hU hV ↦ g.mdifferentiableAt_apply hk hU hV) g.apply_comm hX hY)

end Koszul

/-! ### Compatibility with the metric -/

/-- A covariant derivative `∇` on the tangent bundle is compatible with the nondegenerate metric
`g` when `v (g(Y, Z)) = g(∇_v Y, Z) + g(Y, ∇_v Z)` for every tangent vector `v` at `x` and all
vector fields `Y`, `Z` differentiable at `x`. -/
def IsMetricCompatible (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) : Prop :=
  ∀ ⦃x : M⦄ ⦃Y Z : Π x : M, TangentSpace I x⦄, MDiffAt (T% Y) x → MDiffAt (T% Z) x →
    ∀ v : TangentSpace I x,
      mvfderiv I (fun y ↦ g y (Y y) (Z y)) x v = g x (cov Y x v) (Z x) + g x (Y x) (cov Z x v)

/-- Compatibility with a nondegenerate metric, in its defining arbitrary-tangent-vector form. -/
theorem isMetricCompatible_def :
    g.IsMetricCompatible cov ↔
      ∀ ⦃x : M⦄ ⦃Y Z : Π x : M, TangentSpace I x⦄,
        MDiffAt (T% Y) x → MDiffAt (T% Z) x → ∀ v : TangentSpace I x,
          mvfderiv I (fun y ↦ g y (Y y) (Z y)) x v =
            g x (cov Y x v) (Z x) + g x (Y x) (cov Z x v) :=
  Iff.rfl

variable {g}

/-- The product rule satisfied by a covariant derivative compatible with a nondegenerate metric. -/
theorem IsMetricCompatible.mvfderiv_eq (h : g.IsMetricCompatible cov) (hY : MDiffAt (T% Y) x)
    (hZ : MDiffAt (T% Z) x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ g y (Y y) (Z y)) x v = g x (cov Y x v) (Z x) + g x (Y x) (cov Z x v) :=
  h hY hZ v

/-- A connection compatible with a nondegenerate metric of class `C^k`, `k ≠ 0`, preserves the
pairing given by the metric. -/
theorem IsMetricCompatible.preservesPairing (h : g.IsMetricCompatible cov) (hk : k ≠ 0) :
    cov.PreservesPairing fun x ↦ (g x).toBilinForm where
  mdifferentiableAt _ _ _ hY hZ := by
    simpa only [ContinuousLinearMap.toBilinForm_apply] using g.mdifferentiableAt_apply hk hY hZ
  mvfderiv_eq _ _ _ hY hZ v := by
    simpa only [ContinuousLinearMap.toBilinForm_apply] using h.mvfderiv_eq hY hZ v

/-- Compatibility with a nondegenerate metric may be tested along differentiable vector fields
`X` rather than along arbitrary tangent vectors. -/
theorem isMetricCompatible_iff :
    g.IsMetricCompatible cov ↔ ∀ ⦃x : M⦄ ⦃X Y Z : Π x : M, TangentSpace I x⦄,
      MDiffAt (T% X) x → MDiffAt (T% Y) x → MDiffAt (T% Z) x →
      mvfderiv I (fun y ↦ g y (Y y) (Z y)) x (X x) =
        g x (cov Y x (X x)) (Z x) + g x (Y x) (cov Z x (X x)) := by
  refine ⟨fun h _ X _ _ _ hY hZ ↦ h.mvfderiv_eq hY hZ (X _), fun h x Y Z hY hZ v ↦ ?_⟩
  simpa only [extend_apply_self] using h (mdifferentiableAt_extend I E v) hY hZ

/-- For a metric whose pairing is the inner product of a Riemannian bundle instance,
compatibility with the metric is Mathlib's `CovariantDerivative.IsMetricCompatible`. -/
theorem isMetricCompatible_iff_of_apply_eq_inner [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ x (v w : TangentSpace I x), g x v w = inner ℝ v w) :
    g.IsMetricCompatible cov ↔ cov.IsMetricCompatible (M := M) (V := TangentSpace I) := by
  simp only [isMetricCompatible_iff, CovariantDerivative.isMetricCompatible_iff, hg]

/-! ### The Koszul formula and uniqueness at every regularity -/

/-- **The Koszul formula** for a torsion-free covariant derivative `∇` compatible with a
nondegenerate metric `g` of any regularity: `2 g(∇_X Y, Z)` is the Koszul expression of `g`.
Torsion-freeness is the Lie-bracket condition, so the model space may be any normed space. -/
theorem IsMetricCompatible.two_apply_eq_koszul (h : g.IsMetricCompatible cov)
    (ht : cov.IsTorsionFree) (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (hZ : MDiffAt (T% Z) x) :
    2 * g x (cov Y x (X x)) (Z x) = g.koszul X Y Z x :=
  TauCeti.Manifold.two_apply_eq_koszulBilinear_of_isTorsionFree ht g.apply_comm
    (fun _ _ _ hU hV hW ↦ isMetricCompatible_iff.mp h hU hV hW) hX hY hZ

variable (g) in
/-- A covariant derivative on the tangent bundle is torsion free and compatible with a
nondegenerate metric `g` of any regularity exactly when it satisfies the Koszul formula for `g`. -/
theorem isMetricCompatible_and_isTorsionFree_iff :
    g.IsMetricCompatible cov ∧ cov.IsTorsionFree ↔ ∀ ⦃x : M⦄ ⦃X Y Z : Π x : M, TangentSpace I x⦄,
      MDiffAt (T% X) x → MDiffAt (T% Y) x → MDiffAt (T% Z) x →
      2 * g x (cov Y x (X x)) (Z x) = g.koszul X Y Z x := by
  refine ⟨fun h _ _ _ _ hX hY hZ ↦ h.1.two_apply_eq_koszul h.2 hX hY hZ, fun h ↦ ⟨?_, ?_⟩⟩
  · exact isMetricCompatible_iff.mpr
      (TauCeti.Manifold.metricProductRule_of_two_apply_eq_koszulBilinear g.apply_comm h)
  · exact TauCeti.Manifold.isTorsionFree_of_two_apply_eq_koszulBilinear g.apply_comm
      g.injective_apply_mdifferentiableAt_vectorField h

variable (g) in
/-- **Uniqueness of the Levi-Civita connection** of a nondegenerate metric of any regularity on a
manifold modelled on any normed space: two torsion-free covariant derivatives compatible with `g`
agree on every vector field differentiable at the base point. Only the injectivity of `g` into the
continuous dual enters, so this holds for weak as well as strong metrics.

The differentiability hypothesis on `Y` is needed, since a `CovariantDerivative` is unconstrained
on vector fields that are not differentiable. -/
theorem leviCivitaConnection_unique (h : g.IsMetricCompatible cov) (ht : cov.IsTorsionFree)
    (h' : g.IsMetricCompatible cov') (ht' : cov'.IsTorsionFree) (hY : MDiffAt (T% Y) x)
    (v : TangentSpace I x) :
    cov Y x v = cov' Y x v := by
  refine g.injective_apply_mdifferentiableAt_vectorField x ?_
  ext Z hZ
  have hv := mdifferentiableAt_extend I E v
  have hk := h.two_apply_eq_koszul ht hv hY hZ
  have hk' := h'.two_apply_eq_koszul ht' hv hY hZ
  rw [extend_apply_self] at hk hk'
  linarith

end AnyRegularity

section LeviCivita

variable {k : ℕ∞ω} {g : ContMDiffNondegenerateMetric (I := I) (M := M) k}

/-! ### Levi-Civita connections -/

variable [FiniteDimensional ℝ E]

/-- A covariant derivative on the tangent bundle is compatible with a nondegenerate metric `g`
exactly when the covariant derivative `∇g` of `g`, as a field of bilinear forms, vanishes. -/
theorem isMetricCompatible_iff_derivBilinearTensor_eq_zero
    (hk : k ≠ 0) :
    g.IsMetricCompatible cov ↔ ∀ x, cov.derivBilinearTensor g x = 0 :=
  (cov.derivBilinearTensor_eq_zero_iff fun _ _ _ ↦ g.mdifferentiableAt_apply hk).symm

variable (g) in
/-- A covariant derivative on the tangent bundle is a **Levi-Civita connection** of the
nondegenerate metric `g` when it is torsion free and compatible with `g`. -/
structure IsLeviCivitaConnection (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) :
    Prop where
  /-- A Levi-Civita connection is compatible with the metric. -/
  isMetricCompatible : g.IsMetricCompatible cov
  /-- A Levi-Civita connection is torsion free. -/
  torsion : cov.torsion = 0

/-- A Levi-Civita connection is torsion free in the Lie-bracket sense of
`CovariantDerivative.IsTorsionFree`. -/
theorem IsLeviCivitaConnection.isTorsionFree (h : g.IsLeviCivitaConnection cov) :
    cov.IsTorsionFree :=
  (cov.isTorsionFree_iff_torsion_eq_zero).mpr h.torsion

/-- A covariant derivative on the tangent bundle is a Levi-Civita connection of a nondegenerate
metric exactly when it is compatible with the metric and torsion free in the Lie-bracket sense. -/
theorem isLeviCivitaConnection_iff_isMetricCompatible_and_isTorsionFree :
    g.IsLeviCivitaConnection cov ↔ g.IsMetricCompatible cov ∧ cov.IsTorsionFree :=
  ⟨fun h ↦ ⟨h.isMetricCompatible, h.isTorsionFree⟩,
    fun h ↦ ⟨h.1, (cov.isTorsionFree_iff_torsion_eq_zero).mp h.2⟩⟩

/-- Two nondegenerate metrics with the same values, possibly of different regularity classes, have
the same Levi-Civita connections. -/
theorem isLeviCivitaConnection_iff_of_forall_apply_eq {l : ℕ∞ω}
    {g' : ContMDiffNondegenerateMetric (I := I) (M := M) l}
    (h : ∀ x (v w : TangentSpace I x), g x v w = g' x v w) :
    g.IsLeviCivitaConnection cov ↔ g'.IsLeviCivitaConnection cov := by
  simp only [isLeviCivitaConnection_iff_isMetricCompatible_and_isTorsionFree,
    isMetricCompatible_def, h]

/-- The covariant derivative of a nondegenerate metric along one of its Levi-Civita connections
vanishes. -/
theorem IsLeviCivitaConnection.derivBilinearTensor_eq_zero
    (h : g.IsLeviCivitaConnection cov) (hk : k ≠ 0) (x : M) :
    cov.derivBilinearTensor g x = 0 :=
  (isMetricCompatible_iff_derivBilinearTensor_eq_zero hk).mp h.isMetricCompatible x

/-- **The Koszul formula**: for a Levi-Civita connection `∇` of a nondegenerate metric `g`,
`2 g(∇_X Y, Z)` is the Koszul expression of `g`. -/
theorem IsLeviCivitaConnection.two_apply_eq_koszul (h : g.IsLeviCivitaConnection cov)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    2 * g x (cov Y x (X x)) (Z x) = g.koszul X Y Z x :=
  h.isMetricCompatible.two_apply_eq_koszul h.isTorsionFree hX hY hZ

/-- A covariant derivative on the tangent bundle is a Levi-Civita connection of a nondegenerate
metric exactly when it satisfies the Koszul formula. -/
theorem isLeviCivitaConnection_iff :
    g.IsLeviCivitaConnection cov ↔ ∀ ⦃x : M⦄ ⦃X Y Z : Π x : M, TangentSpace I x⦄,
      MDiffAt (T% X) x → MDiffAt (T% Y) x → MDiffAt (T% Z) x →
      2 * g x (cov Y x (X x)) (Z x) = g.koszul X Y Z x :=
  isLeviCivitaConnection_iff_isMetricCompatible_and_isTorsionFree.trans
    (isMetricCompatible_and_isTorsionFree_iff g)

/-- **Uniqueness of the Levi-Civita connection** of a nondegenerate metric: two Levi-Civita
connections of `g` agree on every vector field differentiable at the base point.

The differentiability hypothesis on `Y` is needed, since a `CovariantDerivative` is unconstrained
on vector fields that are not differentiable. -/
theorem IsLeviCivitaConnection.uniqueness (h : g.IsLeviCivitaConnection cov)
    (h' : g.IsLeviCivitaConnection cov') (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    cov Y x v = cov' Y x v :=
  g.leviCivitaConnection_unique h.isMetricCompatible h.isTorsionFree h'.isMetricCompatible
    h'.isTorsionFree hY v

/-- Uniqueness of the Levi-Civita connection of a nondegenerate metric, as the vanishing of the
endomorphism-valued one-form `CovariantDerivative.difference` of two of them. -/
theorem IsLeviCivitaConnection.difference_eq_zero (h : g.IsLeviCivitaConnection cov)
    (h' : g.IsLeviCivitaConnection cov') : cov.difference cov' = 0 :=
  CovariantDerivative.difference_eq_zero_of_forall fun _ _ hY ↦
    ContinuousLinearMap.ext (h.uniqueness h' hY)

/-! ### The positive-definite specialization -/

/-- A connection is compatible with the metric of a smooth Riemannian bundle, regarded as a
nondegenerate metric, exactly when it is compatible with the Riemannian metric. -/
@[simp]
theorem isMetricCompatible_ofRiemannianBundle_iff
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    (ofRiemannianBundle I M).IsMetricCompatible cov ↔
      cov.IsMetricCompatible (M := M) (V := TangentSpace I) :=
  isMetricCompatible_iff_of_apply_eq_inner (ofRiemannianBundle_apply I M)

/-- For a metric whose pairing is the inner product of a Riemannian bundle instance, its
Levi-Civita connections are those of Mathlib's `CovariantDerivative.IsLeviCivitaConnection`. -/
theorem isLeviCivitaConnection_iff_of_apply_eq_inner
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ x (v w : TangentSpace I x), g x v w = inner ℝ v w) :
    g.IsLeviCivitaConnection cov ↔ cov.IsLeviCivitaConnection :=
  ⟨fun h ↦ ⟨(isMetricCompatible_iff_of_apply_eq_inner hg).mp h.isMetricCompatible, h.torsion⟩,
    fun h ↦ ⟨(isMetricCompatible_iff_of_apply_eq_inner hg).mpr h.isMetricCompatible, h.torsion⟩⟩

variable (I M) in
/-- Mathlib's Levi-Civita connection of a smooth Riemannian manifold is a Levi-Civita connection of
its metric, viewed as a nondegenerate metric. -/
theorem isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    (ofRiemannianBundle I M).IsLeviCivitaConnection
      (CovariantDerivative.leviCivitaConnection I M) :=
  (isLeviCivitaConnection_iff_of_apply_eq_inner (ofRiemannianBundle_apply I M)).mpr
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I)

end LeviCivita

end TauCeti.Manifold.ContMDiffNondegenerateMetric

open TauCeti.Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]


/-- The bundled connection is Levi-Civita for the associated nondegenerate metric. -/
theorem isLeviCivitaConnection_toNondegenerateMetric_leviCivitaConnection
    [IsManifold I ∞ M] {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (hn : 1 ≤ n) : g.toNondegenerateMetric.IsLeviCivitaConnection (g.leviCivitaConnection hn) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I 1 E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le hn
  exact (ContMDiffNondegenerateMetric.isLeviCivitaConnection_iff_of_apply_eq_inner
    fun x v w ↦ (g.toNondegenerateMetric_apply x v w).trans
      (g.inner_riemannianBundle x v w).symm).2
    (g.isLeviCivitaConnection_leviCivitaConnection hn)

end Bundle.ContMDiffRiemannianMetric
