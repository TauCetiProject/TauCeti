/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Basic

/-!
# Semilinear elliptic regularity on the Sobolev space `H¹(M)`

Let `M` be a closed smooth Riemannian manifold, with Riemannian volume `dV` and Sobolev space
`H¹(M)` (`TauCeti.Manifold.SobolevH1`). A weak solution of `Δ⁺w = f` gains one classical derivative
over `f` in every dimension (`TauCeti.Manifold.SobolevH1.contMDiff_succ_of_dirichletForm_eq`). When
`f` is a smooth expression in `w` and the point, this bootstraps: a continuous weak solution is
smooth.

Continuity is needed to start. It is not automatic, since for `w ∈ H¹(M)` the nonlinearity need not
even be integrable. In dimension at most three it follows from square integrability of the
nonlinearity by De Giorgi's theorem.

## Main results

* `SobolevH1.contMDiff_and_neg_laplaceBeltrami_eq_of_forall_contMDiff_imp`: a continuous weak
  solution of `Δ⁺u = f` is smooth, and a classical solution, if `f` is `Cᵏ` whenever `u` is.
* `TauCeti.Manifold.SobolevH1.contMDiff_of_dirichletForm_eq_semilinear`: the case
  `Δ⁺u = A Φ(u) + C` with `A`, `C` and `Φ` smooth, in every dimension.
* `SobolevH1.exists_eq_ofSmooth_and_neg_laplaceBeltrami_eq_of_dirichletForm_eq_semilinear`:
  a weak solution of `Δ⁺w = A Φ(w) + C` in dimension at most three with `L²` right-hand side is a
  smooth classical solution.

## References

* T. Aubin, *Some Nonlinear Problems in Riemannian Geometry*, Springer (1998), §3.7.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society (2010),
  §6.3.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer (2001), Chapter 8.

## Attribution

Adapted from the semilinear bootstrap of
[TauCetiProject/TauCeti#40536](https://github.com/TauCetiProject/TauCeti/pull/40536).
-/

public section

open Bundle MeasureTheory Module
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

namespace TauCeti.Manifold

namespace SobolevH1

section Semilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- **The smooth bootstrap for nonlinear equations.** Let `M` be a closed smooth Riemannian
manifold, of any dimension, and let `w ∈ H¹(M)` agree almost everywhere with a continuous function
`u` and solve `D(w, φ) = ∫ f φ dV` against every smooth function `φ`. If the datum `f` is as regular
as `u`, in the sense that `f` is `Cᵏ` whenever `u` is, then `u` is smooth on `M` and solves
`-laplaceBeltrami I u x = f x` everywhere. The datum may depend on `u`, as in
`f(x) = F(x, u(x))` for a function `F` smooth near the graph of `u`. -/
theorem contMDiff_and_neg_laplaceBeltrami_eq_of_forall_contMDiff_imp
    {w : SobolevH1 I M} {u f : M → ℝ} (hu : Continuous u)
    (hwu : toLp w =ᵐ[riemannianVolume I M] u)
    (hw : ∀ φ : C^∞⟮I, M; ℝ⟯,
      dirichletForm w (ofSmooth φ) = ∫ x, f x * φ x ∂riemannianVolume I M)
    (hf : ∀ k : ℕ, ContMDiff I 𝓘(ℝ) k u → ContMDiff I 𝓘(ℝ) k f) :
    ContMDiff I 𝓘(ℝ) ∞ u ∧ ∀ x, -laplaceBeltrami I u x = f x := by
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have (k : ℕ) : IsContMDiffRiemannianBundle I (k + 1) E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)
  have hk (k : ℕ) : ContMDiff I 𝓘(ℝ) k u := by
    induction k with
    | zero => exact contMDiff_zero_iff.2 hu
    | succ k ih => exact_mod_cast contMDiff_succ_of_dirichletForm_eq (hf k ih) hu hwu hw
  exact ⟨contMDiff_infty.2 hk, neg_laplaceBeltrami_eq_of_dirichletForm_eq (hk 2)
    (hf 0 (hk 0)).continuous hwu hw⟩

/-- **Semilinear smooth bootstrap on `H¹(M)`.** Let `M` be a closed smooth Riemannian manifold, of
any dimension, let `A` and `C` be smooth on `M`, and let `Φ : ℝ → ℝ` be smooth. If `w ∈ H¹(M)`
agrees almost everywhere with a continuous function `u : M → ℝ` and solves
`D(w, φ) = ∫ (A Φ(u) + C) φ dV` against every smooth function `φ`, then `u` is smooth on `M`
and `-laplaceBeltrami I u x = A x * Φ (u x) + C x` holds everywhere on `M`. -/
theorem contMDiff_of_dirichletForm_eq_semilinear
    {A C : M → ℝ} (hA : ContMDiff I 𝓘(ℝ) ∞ A) (hC : ContMDiff I 𝓘(ℝ) ∞ C)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {w : SobolevH1 I M} {u : M → ℝ}
    (hu_cont : Continuous u) (hwu : toLp w =ᵐ[riemannianVolume I M] u)
    (hw : ∀ φ : C^∞⟮I, M; ℝ⟯, dirichletForm w (ofSmooth φ) =
      ∫ x, (A x * Φ (u x) + C x) * φ x ∂riemannianVolume I M) :
    ContMDiff I 𝓘(ℝ) ∞ u ∧ ∀ x, -laplaceBeltrami I u x = A x * Φ (u x) + C x :=
  contMDiff_and_neg_laplaceBeltrami_eq_of_forall_contMDiff_imp hu_cont hwu hw fun k hk ↦
    have hk' : (k : ℕ∞ω) ≤ (⊤ : ℕ∞) := by exact_mod_cast le_top
    ((hA.of_le hk').mul ((hΦ.of_le hk').contMDiff.comp hk)).add (hC.of_le hk')

/-- **Semilinear weak solutions in dimension `< 4` are smooth.** Let `M` be a closed smooth
Riemannian manifold of dimension `< 4`, let `A, C : M → ℝ` and `Φ : ℝ → ℝ` be smooth, and let
`w ∈ H¹(M)` satisfy `D(w, ψ) = ∫ (A Φ(w) + C) ψ dV` for every smooth function `ψ`, with
`A Φ(w) + C ∈ L²(M)`. Then `w` is a smooth function `u` solving `-laplaceBeltrami I u x =
A x * Φ (u x) + C x` everywhere on `M`. -/
theorem exists_eq_ofSmooth_and_neg_laplaceBeltrami_eq_of_dirichletForm_eq_semilinear
    (hE : finrank ℝ E < 4)
    {A C : M → ℝ} (hA : ContMDiff I 𝓘(ℝ) ∞ A) (hC : ContMDiff I 𝓘(ℝ) ∞ C)
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {w : SobolevH1 I M}
    (hf : MemLp (fun x ↦ A x * Φ (toLp w x) + C x) 2 (riemannianVolume I M))
    (hw : ∀ ψ : C^∞⟮I, M; ℝ⟯,
      dirichletForm w (ofSmooth ψ) =
        ∫ x, (A x * Φ (toLp w x) + C x) * ψ x ∂riemannianVolume I M) :
    ∃ u : C^∞⟮I, M; ℝ⟯,
      w = ofSmooth u ∧ ∀ x, -laplaceBeltrami I u x = A x * Φ (u x) + C x := by
  have hE2 : (finrank ℝ E : ℝ) < 2 * ((2 : ℝ≥0) : ℝ) := by
    exact_mod_cast (by omega : finrank ℝ E < 2 * 2)
  obtain ⟨u, hu_cont, hwu⟩ :=
    exists_continuous_ae_eq_of_dirichletForm_eq (r := 2) le_rfl hE2 hf hw
  have hw' : ∀ ψ : C^∞⟮I, M; ℝ⟯,
      dirichletForm w (ofSmooth ψ) =
        ∫ x, (A x * Φ (u x) + C x) * ψ x ∂riemannianVolume I M := fun ψ ↦ by
    rw [hw ψ]
    refine integral_congr_ae ?_
    filter_upwards [hwu] with x hx
    rw [hx]
  obtain ⟨hu_sm, hΔ⟩ := contMDiff_of_dirichletForm_eq_semilinear hA hC hΦ hu_cont hwu hw'
  exact ⟨⟨u, hu_sm⟩, toLp_ae_eq_iff_eq_ofSmooth.1 hwu, hΔ⟩

end Semilinear

end SobolevH1

end TauCeti.Manifold
