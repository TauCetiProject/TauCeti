/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.MeasureTheory.Group.Integral
public import TauCeti.Topology.VectorBundle.IsometricAction

/-!
# Haar averages of operators between sections of bundles with group actions

Let a group `G` act on a manifold `M`, and on vector bundles `E` and `F` over `M` by linear
isometries of the fibres covering this action (`TauCeti.IsometricBundleAction`), written
`Φ g y : E_{g⁻¹ y} → E_y` and `Ψ g y : F_{g⁻¹ y} → F_y`, so that `g` moves a section `s` of `E` to
`y ↦ Φ g y (s (g⁻¹ y))`. Suppose that the elements `g⁻¹` move `C^n` sections of `E` to `C^n`
sections, by maps `σ g`. An operator `P : Γ(E) → Γ(F)` on the `C^n` sections is moved by `g` to
`g • P = g ∘ P ∘ g⁻¹`, that is

`(g • P) s (x) = Ψ g x (P (σ g s) (g⁻¹ x))`.

For a measure `ν` on `G`, such as a Haar measure, the **Haar average** of `P` is the operator `Q`
with `Q s (x) = ∫ (g • P) s (x) dν(g)`. The fibres of `F` are only normed spaces, not necessarily
complete, so this identity is read through every continuous linear functional `φ` on `F_x`:

`φ (Q s x) = ∫ φ ((g • P) s x) dν(g)`.

Averages of pseudodifferential operators between bundles are constructed in this form, with the
action on `M` written through diffeomorphisms `ρ g`, for instance for operators of order `-∞` in
`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_forall_apply_eq_integral`. This
file proves the basic properties of such averages, the bundle forms of
`TauCeti.pushforwardOperator_eq_of_forall_apply_eq_integral` and
`TauCeti.integral_pushforwardOperator_apply_of_forall_eq` for operators on functions:

* `TauCeti.IsometricBundleAction.eq_of_forall_apply_eq_integral`: the identity determines `Q`,
  since continuous linear functionals separate the points of a normed space over `ℝ` or `ℂ`;
* `TauCeti.IsometricBundleAction.apply_eq_apply_inv_smul_of_forall_apply_eq_integral`: **the Haar
  average is equivariant.** For a left-invariant `ν`, `Q` commutes with the actions:
  if `v y = Φ h y (u (h⁻¹ y))` for all `y`, then `Q v y = Ψ h y (Q u (h⁻¹ y))`. This is the form of
  equivariance from which the realizations of equivariant elliptic operators in `L²` commute with
  the unitary representations of `G`
  (`TauCeti.IsSectionClassicalElliptic.isEquivariant_sectionChartSobolevRealization`);
* `TauCeti.IsometricBundleAction.apply_eq_measureReal_smul_of_forall_apply_eq_integral`,
  `TauCeti.IsometricBundleAction.eq_of_forall_apply_eq_integral_of_isProbabilityMeasure`:
  **averaging fixes equivariant operators**, up to the total mass `ν(G)`; for a probability
  measure the average of an equivariant operator is the operator itself, and in particular
  averaging over the trivial group does nothing.

For bundle maps, the operators of order zero, the corresponding average is
`TauCeti.LinearBundleAction.averageHom`, with the same two properties
(`TauCeti.LinearBundleAction.averageHom_equivariant`,
`TauCeti.LinearBundleAction.averageHom_of_forall`).

Equivariance is the left invariance of `ν`, through `h • (g • P) = (h g) • P`, and needs neither
measurability nor integrability of the integrands: both sides of
`∫ f (h g) dν(g) = ∫ f g dν(g)` vanish together when `f` is not integrable.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (averaging operators over a compact group).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti.IsometricBundleAction

variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] {EM : Type*} [NormedAddCommGroup EM]
  [NormedSpace 𝕜' EM] {HM : Type*} [TopologicalSpace HM] {I : ModelWithCorners 𝕜' EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {n : ℕ∞ω}
  {𝕜 : Type*} [RCLike 𝕜]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedSpace 𝕜' V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle V E] [VectorBundle 𝕜 V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedSpace 𝕜' W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, NormedSpace 𝕜 (F x)] [FiberBundle W F] [VectorBundle 𝕜 W F]
  {G : Type*} [Group G] [MulAction G M]
  {Φ : IsometricBundleAction 𝕜 V E G} {Ψ : IsometricBundleAction 𝕜 W F G}
  {σ : G → Cₛ^n⟮I; V, E⟯ → Cₛ^n⟮I; V, E⟯} {P Q : Cₛ^n⟮I; V, E⟯ → Cₛ^n⟮I; W, F⟯}

/-- Moving the section `u` by `h` and then by `g⁻¹` is moving it by `(h⁻¹ g)⁻¹ = g⁻¹ h`. -/
private theorem inv_mul_apply_eq_of_forall_apply_eq
    (hσ : ∀ g s y, σ g s y = Φ g⁻¹ y (s (g⁻¹⁻¹ • y)))
    {h : G} {u v : Cₛ^n⟮I; V, E⟯} (hv : ∀ y, v y = Φ h y (u (h⁻¹ • y))) (g : G) :
    σ (h⁻¹ * g) u = σ g v := by
  ext y
  -- The vector `Φ k y (u (k⁻¹ • y))` depends on `k` only through its value, so it can be rewritten
  -- along `(h⁻¹ * g)⁻¹ = g⁻¹ * h`.
  have key : ∀ k k' : G, k = k' → Φ k y (u (k⁻¹ • y)) = Φ k' y (u (k'⁻¹ • y)) := by
    rintro k _ rfl
    rfl
  rw [hσ, hσ, hv, key _ (g⁻¹ * h) (by rw [mul_inv_rev, inv_inv]), Φ.map_mul]

/-- Moving an equivariant operator by any `g` gives it back. -/
private theorem apply_apply_inv_smul_eq (hσ : ∀ g s y, σ g s y = Φ g⁻¹ y (s (g⁻¹⁻¹ • y)))
    (hP : ∀ (h : G) (u v : Cₛ^n⟮I; V, E⟯),
      (∀ y, v y = Φ h y (u (h⁻¹ • y))) → ∀ y, P v y = Ψ h y (P u (h⁻¹ • y)))
    (g : G) (s : Cₛ^n⟮I; V, E⟯) (x : M) :
    Ψ g x (P (σ g s) (g⁻¹ • x)) = P s x :=
  (hP g (σ g s) s (fun y ↦ by rw [hσ, Φ.apply_inv_apply]) x).symm

variable [MeasurableSpace G] {ν : Measure G}

omit [NormedSpace 𝕜 V] [∀ x, NormedSpace 𝕜 (E x)] [VectorBundle 𝕜 V E] in
/-- **The Haar average is unique.** Two operators `Q₁` and `Q₂` whose values, read through every
continuous linear functional, are the averages `∫ φ (Ψ g x (P (σ g s) (g⁻¹ • x))) dν(g)` of the
moved operators are equal. -/
theorem eq_of_forall_apply_eq_integral {Q₁ Q₂ : Cₛ^n⟮I; V, E⟯ → Cₛ^n⟮I; W, F⟯}
    (hQ₁ : ∀ s x (φ : F x →L[𝕜] 𝕜), φ (Q₁ s x) = ∫ g, φ (Ψ g x (P (σ g s) (g⁻¹ • x))) ∂ν)
    (hQ₂ : ∀ s x (φ : F x →L[𝕜] 𝕜), φ (Q₂ s x) = ∫ g, φ (Ψ g x (P (σ g s) (g⁻¹ • x))) ∂ν) :
    Q₁ = Q₂ := by
  ext s x
  exact (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).2 fun φ ↦ (hQ₁ s x φ).trans (hQ₂ s x φ).symm

/-- **The Haar average is equivariant.** Let `ν` be a left-invariant measure on `G`, such as a
Haar measure, and let `Q` be the Haar average of an operator `P` between the `C^n` sections of `E`
and `F`: `φ (Q s x) = ∫ φ (Ψ g x (P (σ g s) (g⁻¹ • x))) dν(g)` for every continuous linear
functional `φ` on `F_x`, where `σ g` moves sections by `g⁻¹`. Then `Q` commutes with the actions
of `G`: if `v` is `u` moved by `h`, that is `v y = Φ h y (u (h⁻¹ • y))`, then
`Q v y = Ψ h y (Q u (h⁻¹ • y))`. -/
theorem apply_eq_apply_inv_smul_of_forall_apply_eq_integral [MeasurableMul G]
    [ν.IsMulLeftInvariant] (hσ : ∀ g s y, σ g s y = Φ g⁻¹ y (s (g⁻¹⁻¹ • y)))
    (hQ : ∀ s x (φ : F x →L[𝕜] 𝕜), φ (Q s x) = ∫ g, φ (Ψ g x (P (σ g s) (g⁻¹ • x))) ∂ν)
    (h : G) {u v : Cₛ^n⟮I; V, E⟯} (hv : ∀ y, v y = Φ h y (u (h⁻¹ • y))) (y : M) :
    Q v y = Ψ h y (Q u (h⁻¹ • y)) := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).2 fun φ ↦ ?_
  -- Read `φ ∘ Ψ h y` as a functional on the fibre over `h⁻¹ • y`, and move by `h * g` at once.
  have hmul (g : G) : φ (Ψ h y (Ψ g (h⁻¹ • y) (P (σ g u) (g⁻¹ • h⁻¹ • y)))) =
      φ (Ψ (h * g) y (P (σ (h⁻¹ * (h * g)) u) ((h * g)⁻¹ • y))) := by
    rw [inv_mul_cancel_left, Ψ.map_mul]
  have hu := hQ u (h⁻¹ • y) (φ.comp (Ψ h y).toContinuousLinearMap)
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, hmul] at hu
  rw [hu, hQ]
  rw [integral_mul_left_eq_self (fun k ↦ φ (Ψ k y (P (σ (h⁻¹ * k) u) (k⁻¹ • y)))) h]
  simp only [inv_mul_apply_eq_of_forall_apply_eq hσ hv]

/-- **Averaging fixes equivariant operators, up to the total mass.** If `P` commutes with the
actions of `G` and `Q` is its average for a measure `ν`, then `Q s x = ν(G) • P s x`. -/
theorem apply_eq_measureReal_smul_of_forall_apply_eq_integral
    (hσ : ∀ g s y, σ g s y = Φ g⁻¹ y (s (g⁻¹⁻¹ • y)))
    (hP : ∀ (h : G) (u v : Cₛ^n⟮I; V, E⟯),
      (∀ y, v y = Φ h y (u (h⁻¹ • y))) → ∀ y, P v y = Ψ h y (P u (h⁻¹ • y)))
    (hQ : ∀ s x (φ : F x →L[𝕜] 𝕜), φ (Q s x) = ∫ g, φ (Ψ g x (P (σ g s) (g⁻¹ • x))) ∂ν)
    (s : Cₛ^n⟮I; V, E⟯) (x : M) :
    Q s x = (ν.real Set.univ : 𝕜) • P s x := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).2 fun φ ↦ ?_
  simp only [hQ, apply_apply_inv_smul_eq hσ hP, integral_const, map_smul,
    RCLike.real_smul_eq_coe_mul, smul_eq_mul]

/-- **Averaging over a probability measure fixes equivariant operators.** If `P` commutes with
the actions of `G` and `ν` is a probability measure, such as the normalized Haar measure of a
compact group, the average of `P` is `P`. In particular averaging over the trivial group does
nothing. -/
theorem eq_of_forall_apply_eq_integral_of_isProbabilityMeasure [IsProbabilityMeasure ν]
    (hσ : ∀ g s y, σ g s y = Φ g⁻¹ y (s (g⁻¹⁻¹ • y)))
    (hP : ∀ (h : G) (u v : Cₛ^n⟮I; V, E⟯),
      (∀ y, v y = Φ h y (u (h⁻¹ • y))) → ∀ y, P v y = Ψ h y (P u (h⁻¹ • y)))
    (hQ : ∀ s x (φ : F x →L[𝕜] 𝕜), φ (Q s x) = ∫ g, φ (Ψ g x (P (σ g s) (g⁻¹ • x))) ∂ν) :
    Q = P := by
  ext s x
  rw [apply_eq_measureReal_smul_of_forall_apply_eq_integral hσ hP hQ, probReal_univ,
    RCLike.ofReal_one, one_smul]

end TauCeti.IsometricBundleAction
