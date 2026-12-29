/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Variation
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Family
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.Section
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.KoszulVariation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# The first variation of the Levi-Civita connection

Let `g_s` be a one-parameter family of smooth nondegenerate metrics on `M`, of any signature,
jointly `C²` in `(s, x)` as a map into the bundle of bilinear forms on `TM`, and let `∇ˢ` be a
Levi-Civita connection of `g_s` for `s` near `t`. Write `h = ∂ₛ g_s` for the parameter derivative at
`s = t`, a symmetric field of bilinear forms. This file proves that for a vector field `Y` which is
differentiable at `x`, the curve `s ↦ ∇ˢ_v Y` in `T_x M` is differentiable at `t`, and that its
derivative `(∂ₜ∇)_v Y` satisfies the **first variation formula**

`2 g_t((∂ₜ∇)_v Y, w) = (∇ᵗ_v h)(Y, w) + (∇ᵗ_Y h)(v, w) - (∇ᵗ_w h)(v, Y)`,

where `∇ᵗh` is the covariant derivative `CovariantDerivative.derivBilinearTensor` of `h`. In index
notation this is the classical variation `∂ₜΓ^k_ij = ½ g^kl (∇_i h_jl + ∇_j h_il - ∇_l h_ij)` of the
Christoffel symbols.

For a smooth family `g` of nondegenerate metrics over a parameter manifold `P`, as bundled by
`TauCeti.Manifold.ContMDiffNondegenerateMetricFamily`, the formula holds along every parameter
curve `c` differentiable at `t`, provided the connections are Levi-Civita near `t`. Here `h` is
the first variation `δ_{c'(t)} g` of the family in the direction of the velocity of `c`.
Consequently the derivative at `t` of `s ↦ ∇^{c s}_v Y` depends only on `c t` and `c'(t)`.

The proof differentiates the Koszul formula `2 g_s(∇ˢ_X Y, Z) = K_{g_s}(X, Y, Z)` in `s`. The
parameter derivative of the Koszul expression is the Koszul expression of `h`
(`TauCeti.Manifold.hasDerivAt_koszulBilinear`, in
`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.KoszulVariation`).
Differentiability of `s ↦ ∇ˢ_v Y` comes from writing it as `g_s⁻¹` applied to half the Koszul
covector, and the identity
`TauCeti.Manifold.koszulBilinear_sub_two_mul_apply_eq_derivBilinearTensor` turns
`K_h(v, Y, w) - 2 h(∇ᵗ_v Y, w)` into the right-hand side. No positivity is used. Since the
difference `∇ˢ - ∇ᵗ` is tensorial, `s ↦ ∇ˢ_v Y` differs by a constant from the same curve for any
smooth extension of `Y x`, so only differentiability of `Y` at `x` is needed.

## Main results

* `TauCeti.Manifold.differentiableAt_covariantDerivative_apply_of_isLeviCivitaConnection`: a
  family of Levi-Civita connections of a jointly `C²` family of nondegenerate metrics varies
  differentiably.
* `TauCeti.Manifold.two_mul_apply_deriv_eq_derivBilinearTensor_of_isLeviCivitaConnection`: the
  first variation formula for the Levi-Civita connection.

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetricFamily`, for a smooth family over a
parameter manifold along a parameter curve:

* `differentiableAt_covariantDerivative_apply_of_isLeviCivitaConnection` and
  `two_mul_apply_deriv_eq_derivBilinearTensor_of_isLeviCivitaConnection`: the two results above,
  with `h` the first variation of the family in the direction of the velocity of the curve.
* `deriv_covariantDerivative_apply_eq_of_mfderiv_eq`: the variation of the connection depends only
  on the position and velocity of the curve.
* `hasDerivAt_difference_of_isLeviCivitaConnection` and
  `two_mul_apply_deriv_difference_eq_derivBilinearTensor`: the same results for the difference
  tensors `∇ˢ - ∇ᵗ` (Mathlib's `CovariantDerivative.difference`), whose derivative `Γ'` at `t` is
  the tensor of the first variation formula.
* `deriv_difference_eq_zero_of_derivBilinearTensor_eq_zero`: `Γ'` vanishes where the first
  variation of the metric is parallel.
* `contMDiff_deriv_difference_of_isLeviCivitaConnection`: `Γ'` is a smooth tensor field. Its
  pairings with the metric on a chart-local frame are smooth by the first variation formula and
  the Koszul expression of `h`, and the sharp of the metric recovers `Γ'` from them.

## References

* A. L. Besse, *Einstein Manifolds*, Springer (1987), Section 1.K, Theorem 1.174.
* B. Chow and D. Knopf, *The Ricci Flow: An Introduction*, AMS (2004), Chapter 3, Lemma 3.2.
* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Ch. 3, Thm. 11: the Koszul formula for nondegenerate metrics.
* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §19.2.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

noncomputable section

open Bundle FiberBundle Filter Module Set VectorField
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {h : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {t : ℝ} {x : M}

variable [IsManifold I ∞ M]

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-! ### Families of Levi-Civita connections -/

variable {g : ℝ → ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : ℝ → CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {Y : Π x : M, TangentSpace I x}

/-- The metric pairing of the covariant derivative is half the Koszul expression on
extensions of the direction and test vectors. -/
private theorem two_mul_apply_eq_koszulBilinear_extend
    {g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov₀ : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g₀.IsLeviCivitaConnection cov₀) (hY : MDiffAt (T% Y) x)
    (v w : TangentSpace I x) :
    2 * g₀ x (cov₀ Y x v) w = koszulBilinear I g₀ (extend E v) Y (extend E w) x := by
  have h := hcov.two_apply_eq_koszul (mdifferentiableAt_extend I E v) hY
    (mdifferentiableAt_extend I E w)
  rw [ContMDiffNondegenerateMetric.koszul_apply, ← koszulBilinear_apply] at h
  simpa using h

omit [FiniteDimensional ℝ E] in
private theorem two_mul_apply_deriv_eq_of_koszul_derivative
    {G : ℝ → E →L[ℝ] E →L[ℝ] ℝ} {U : ℝ → E} {G' : E →L[ℝ] E →L[ℝ] ℝ}
    {K : ℝ → ℝ} {K' : ℝ} {w : E}
    (hG : HasDerivAt G G' t) (hU : HasDerivAt U (deriv U t) t)
    (hK : HasDerivAt K K' t) (heq : (fun s ↦ 2 * G s (U s) w) =ᶠ[𝓝 t] K) :
    2 * G t (deriv U t) w = K' - 2 * G' (U t) w := by
  have hprod := ((hG.clm_apply hU).clm_apply (hasDerivAt_const t w)).const_mul 2
  simp only [map_zero, add_zero, add_apply] at hprod
  have h := hprod.unique (hK.congr_of_eventuallyEq heq)
  linarith

/-- The curve `s ↦ ∇ˢ_v Y` differs by a constant from the curve `s ↦ ∇ˢ_v Y₀` for the extension
`Y₀` of `Y x`: the difference `∇ˢ - ∇ᵗ` is tensorial, so `∇ˢ_v Y - ∇ᵗ_v Y` depends on `Y` only
through `Y x`. -/
private theorem apply_eq_apply_extend_add (hY : MDiffAt (T% Y) x) (s : ℝ) (v : TangentSpace I x) :
    cov s Y x v = cov s (extend E (Y x)) x v + (cov t Y x v - cov t (extend E (Y x)) x v) := by
  have hd {Z : Π x : M, TangentSpace I x} (hZ : MDiffAt (T% Z) x) :=
    IsCovariantDerivativeOn.difference_apply (cov s).isCovariantDerivativeOnUniv
      (cov t).isCovariantDerivativeOnUniv (Set.mem_univ x) hZ
  have h := (hd hY).symm.trans (extend_apply_self (F := E) (Y x) ▸ hd
    (mdifferentiableAt_extend I E (Y x)))
  have h' := congr($h v)
  simp only [sub_apply] at h'
  rw [← sub_add_cancel (cov s Y x v) (cov t Y x v), h']
  abel

private theorem differentiableAt_covariantDerivative_apply_of_koszul
    (hcov : ∀ᶠ s in 𝓝 t, (g s).IsLeviCivitaConnection (cov s))
    (hG : DifferentiableAt ℝ (fun s ↦ (g s x : E →L[ℝ] E →L[ℝ] ℝ)) t)
    (hY : MDiffAt (T% Y) x) (v : TangentSpace I x)
    (hK : ∀ w : TangentSpace I x,
      DifferentiableAt ℝ (fun s ↦ koszulBilinear I (g s) (extend E v) Y (extend E w) x) t) :
    DifferentiableAt ℝ (fun s ↦ cov s Y x v) t := by
  let G : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun s ↦ g s x
  let U : ℝ → E := fun s ↦ tangentSpaceCastModel I x (cov s Y x v)
  have hφ : DifferentiableAt ℝ (fun s ↦ G s (U s)) t := by
    refine (differentiableAt_clm_apply (F := E) (G := ℝ)).mpr fun w ↦ ?_
    refine ((hK w).const_mul (2⁻¹ : ℝ)).congr_of_eventuallyEq (hcov.mono fun s hs ↦ ?_)
    dsimp only
    rw [← two_mul_apply_eq_koszulBilinear_extend hs hY v w, inv_mul_cancel_left₀ two_ne_zero]
    -- Both sides pair the same tangent vectors, read in the model for the normed-space derivative.
    rfl
  -- At `t`, `G` unfolds to the metric at `x` with its tangent fibre read as `E`.
  exact hG.of_clm_apply_of_isInvertible (A := G) (u := U) hφ
    (show (G t).IsInvertible from (g t).isStrong.isInvertible x)

/-- Levi-Civita connections vary differentiably with the metric, for vector fields `C²` at `x`. -/
private theorem differentiableAt_covariantDerivative_apply_of_contMDiffAt
    (hcov : ∀ᶠ s in 𝓝 t, (g s).IsLeviCivitaConnection (cov s))
    (hg : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) q.2 (g q.1 q.2))
      (t, x))
    (hY : CMDiffAt 2 (T% Y) x) (v : TangentSpace I x) :
    DifferentiableAt ℝ (fun s ↦ cov s Y x v) t := by
  -- The metrics at `x`, as a curve of bilinear forms on the model space.
  set G : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun s ↦ g s x
  have hG : DifferentiableAt ℝ G t := differentiableAt_clm_apply₂.mpr
    (differentiableAt_apply_apply_of_contMDiffAt (b := fun s ↦ g s) (by norm_num) hg)
  exact differentiableAt_covariantDerivative_apply_of_koszul hcov hG
    (hY.mdifferentiableAt two_ne_zero) v fun w ↦
      differentiableAt_koszulBilinear (b := fun s ↦ g s) hg (contMDiffAt_extend I E v) hY
        (contMDiffAt_extend I E w)

/-- The first variation of the Levi-Civita connection, for vector fields `C²` at `x`. -/
private theorem two_mul_apply_deriv_eq_of_contMDiffAt
    (hcov : ∀ᶠ s in 𝓝 t, (g s).IsLeviCivitaConnection (cov s))
    (hg : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) q.2 (g q.1 q.2))
      (t, x))
    (hh : ∀ y v w, HasDerivAt (fun s ↦ g s y v w) (h y v w) t)
    (hY : CMDiffAt 2 (T% Y) x) (v w : TangentSpace I x) :
    2 * g t x (deriv (fun s ↦ cov s Y x v) t) w =
      (cov t).derivBilinearTensor h x (Y x) w v + (cov t).derivBilinearTensor h x v w (Y x) -
        (cov t).derivBilinearTensor h x v (Y x) w := by
  -- The curve `s ↦ ∇ˢ_v Y` and the metrics at `x`, read in the model space.
  set u : ℝ → E := fun s ↦ cov s Y x v
  have hu' : DifferentiableAt ℝ u t :=
    differentiableAt_covariantDerivative_apply_of_contMDiffAt hcov hg hY v
  have hu : HasDerivAt u (deriv u t) t := hu'.hasDerivAt
  set G : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun s ↦ g s x
  have hG : HasDerivAt G (h x) t := hasDerivAt_clm_apply₂.mpr (hh x)
  have hright := hasDerivAt_koszulBilinear (b := fun s ↦ g s) hg (Eventually.of_forall hh)
    (contMDiffAt_extend I E v) hY (contMDiffAt_extend I E w)
  have hK := two_mul_apply_deriv_eq_of_koszul_derivative (w := tangentSpaceCastModel I x w)
    hG hu hright (hcov.mono fun _ hs ↦
      two_mul_apply_eq_koszulBilinear_extend hs (hY.mdifferentiableAt two_ne_zero) v w)
  -- Rewrite the Koszul expression of the symmetric field `h` along the torsion-free `∇ᵗ`.
  have hsymm (y : M) (a c : TangentSpace I y) : h y a c = h y c a :=
    (hh y a c).unique ((hh y c a).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (g s).apply_comm y a c))
  have hid := koszulBilinear_sub_two_mul_apply_eq_derivBilinearTensor
    hcov.self_of_nhds.torsion hsymm
    (fun _ _ ↦ mdifferentiableAt_apply_apply_of_hasDerivAt_family (b := fun s ↦ g s) hg
      (Eventually.of_forall hh))
    (mdifferentiableAt_extend I E v) (hY.mdifferentiableAt two_ne_zero)
    (mdifferentiableAt_extend I E w)
  simp only [extend_apply_self] at hid
  -- Unfold `G` and `u` and read the pairing with `w` in the model space of the tangent fibre.
  exact hK.trans hid

/-- For a vector field `Y` differentiable at `x`, the curve `s ↦ ∇ˢ_v Y` has the same derivative at
`t` as the curve `s ↦ ∇ˢ_v Y₀` for the extension `Y₀` of `Y x`. -/
private theorem hasDerivAt_apply_of_extend
    (hcov : ∀ᶠ s in 𝓝 t, (g s).IsLeviCivitaConnection (cov s))
    (hg : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) q.2 (g q.1 q.2))
      (t, x))
    (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    HasDerivAt (fun s ↦ cov s Y x v) (deriv (fun s ↦ cov s (extend E (Y x)) x v) t) t := by
  -- `s ↦ ∇ˢ_v Y` and `s ↦ ∇ˢ_v Y₀` for the extension `Y₀` of `Y x` differ by a constant.
  set u : ℝ → E := fun s ↦ cov s (extend E (Y x)) x v
  set c : E := cov t Y x v - cov t (extend E (Y x)) x v
  have hu : DifferentiableAt ℝ u t := differentiableAt_covariantDerivative_apply_of_contMDiffAt
    hcov hg (contMDiffAt_extend I E (Y x)) v
  -- Elaborated without the goal as expected type, so that `u` fixes the codomain as `E`.
  have h := (hu.hasDerivAt.add_const c).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ apply_eq_apply_extend_add hY s v)
  exact h

/-- **Levi-Civita connections vary differentiably with the metric.** Let `g_s` be a family of
smooth nondegenerate metrics, jointly `C²` in `(s, y)` at `(t, x)`, and let `∇ˢ` be a Levi-Civita
connection of `g_s` for `s` near `t`. Then for every vector field `Y` which is differentiable at `x`
and every `v ∈ T_x M`, the curve `s ↦ ∇ˢ_v Y` in `T_x M` is differentiable at `t`. -/
theorem differentiableAt_covariantDerivative_apply_of_isLeviCivitaConnection
    (hcov : ∀ᶠ s in 𝓝 t, (g s).IsLeviCivitaConnection (cov s))
    (hg : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) q.2 (g q.1 q.2))
      (t, x))
    (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    DifferentiableAt ℝ (fun s ↦ cov s Y x v) t :=
  -- The tangent space at `x` is read as the normed space `E`.
  (hasDerivAt_apply_of_extend hcov hg hY v).differentiableAt

/-- **The first variation of the Levi-Civita connection.** Let `g_s` be a family of smooth
nondegenerate metrics, jointly `C²` in `(s, y)` at `(t, x)`, with parameter derivative
`h = ∂ₛ g_s` at `s = t`, and let `∇ˢ` be a Levi-Civita connection of `g_s` for `s` near `t`.
Then for every vector field `Y` differentiable at `x` and all `v, w ∈ T_x M`,

`2 g_t((∂ₜ∇)_v Y, w) = (∇ᵗ_v h)(Y, w) + (∇ᵗ_Y h)(v, w) - (∇ᵗ_w h)(v, Y)`,

where `(∂ₜ∇)_v Y` is the derivative at `t` of `s ↦ ∇ˢ_v Y` and `∇ᵗh` is the covariant derivative
`CovariantDerivative.derivBilinearTensor` of `h` along `∇ᵗ`. -/
theorem two_mul_apply_deriv_eq_derivBilinearTensor_of_isLeviCivitaConnection
    (hcov : ∀ᶠ s in 𝓝 t, (g s).IsLeviCivitaConnection (cov s))
    (hg : ContMDiffAt (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 2
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) q.2 (g q.1 q.2))
      (t, x))
    (hh : ∀ y v w, HasDerivAt (fun s ↦ g s y v w) (h y v w) t)
    (hY : MDiffAt (T% Y) x) (v w : TangentSpace I x) :
    2 * g t x (deriv (fun s ↦ cov s Y x v) t) w =
      (cov t).derivBilinearTensor h x (Y x) w v + (cov t).derivBilinearTensor h x v w (Y x) -
        (cov t).derivBilinearTensor h x v (Y x) w := by
  have hderiv : deriv (fun s ↦ cov s Y x v) t = deriv (fun s ↦ cov s (extend E (Y x)) x v) t :=
    (hasDerivAt_apply_of_extend hcov hg hY v).deriv
  rw [hderiv]
  simpa only [extend_apply_self] using
    two_mul_apply_deriv_eq_of_contMDiffAt hcov hg hh (contMDiffAt_extend I E (Y x)) v w

end FiniteDimensional

/-! ### Families of metrics over a parameter manifold -/

namespace ContMDiffNondegenerateMetricFamily

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  (g : ContMDiffNondegenerateMetricFamily I M IP P) {c : ℝ → P}
  {Y : Π x : M, TangentSpace I x}

variable [FiniteDimensional ℝ E] {cov : ℝ → CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}

omit [FiniteDimensional ℝ E] in
private theorem hasDerivAt_koszulBilinear_comp
    (hc : MDifferentiableAt 𝓘(ℝ) IP c t)
    {X Y Z : Π x : M, TangentSpace I x} (hX : CMDiffAt 2 (T% X) x)
    (hY : CMDiffAt 2 (T% Y) x) (hZ : CMDiffAt 2 (T% Z) x) :
    HasDerivAt (fun s ↦ koszulBilinear I (g.metric (c s)) X Y Z x)
      (koszulBilinear I (g.variation (c t) (mfderiv 𝓘(ℝ) IP c t 1)) X Y Z x) t := by
  exact hasDerivAt_koszulBilinear_of_hasDerivAt_mvfderiv
    (g.hasDerivAt_mvfderiv_metric_apply_apply_comp hc hY hZ (X x))
    (g.hasDerivAt_mvfderiv_metric_apply_apply_comp hc hZ hX (Y x))
    (g.hasDerivAt_mvfderiv_metric_apply_apply_comp hc hX hY (Z x))
    (fun u w ↦ by simpa only [metric_apply] using g.hasDerivAt_apply_apply_comp hc x u w)

section FirstOrderPath

variable (hc : MDifferentiableAt 𝓘(ℝ) IP c t)
  (hcov : ∀ᶠ s in 𝓝 t, (g.metric (c s)).IsLeviCivitaConnection (cov s))

include hc hcov

private theorem differentiableAt_apply_extend
    (u v : TangentSpace I x) :
    DifferentiableAt ℝ (F := E) (fun s ↦ cov s (extend E u) x v) t := by
  let G : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun s ↦ g.metric (c s) x
  have hG : DifferentiableAt ℝ G t :=
    (differentiableAt_clm_apply₂ (F := E) (F' := E) (G := ℝ)).mpr fun a w ↦ by
      simp only [G, metric_apply]
      exact (g.hasDerivAt_apply_apply_comp hc x a w).differentiableAt
  exact differentiableAt_covariantDerivative_apply_of_koszul hcov hG
    (mdifferentiableAt_extend I E u) v fun w ↦
      (g.hasDerivAt_koszulBilinear_comp hc (contMDiffAt_extend I E v)
        (contMDiffAt_extend I E u) (contMDiffAt_extend I E w)).differentiableAt

/-- The connection difference at a fixed point is differentiable along a differentiable path
of a smooth metric family, provided the connections are Levi-Civita near the evaluation time. -/
theorem hasDerivAt_difference_of_isLeviCivitaConnection (y : M) :
    HasDerivAt (F := E →L[ℝ] E →L[ℝ] E) (fun s ↦ (cov s).difference (cov t) y)
      (deriv (fun s ↦ (cov s).difference (cov t) y) t) t := by
  -- The tangent fibre at `y` is definitionally `E` and is read in its model-space instances.
  let G : ℝ → E →L[ℝ] E →L[ℝ] E := fun s ↦ (cov s).difference (cov t) y
  have hG : DifferentiableAt ℝ G t := by
    refine (differentiableAt_clm_apply₂ (F := E) (F' := E) (G := E)).mpr
      fun (u v : TangentSpace I y) ↦ ?_
    have h := (g.differentiableAt_apply_extend hc hcov u v).sub_const (cov t (extend E u) y v)
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
      congrArg (fun A ↦ A v) ((cov s).difference_apply_eq_extend (cov t) y u))
  exact DifferentiableAt.hasDerivAt (𝕜 := ℝ) (F := E →L[ℝ] E →L[ℝ] E) hG

private theorem hasDerivAt_apply_of_difference
    (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    HasDerivAt (F := E) (fun s ↦ cov s Y x v)
      (deriv (fun s ↦ (cov s).difference (cov t) x) t (Y x) v) t := by
  have h := (hasDerivAt_clm_apply₂ (F := E) (F' := E) (G := E)).mp
    (g.hasDerivAt_difference_of_isLeviCivitaConnection hc hcov x) (Y x) v
  refine (HasDerivAt.add_const (F := E) (cov t Y x v) h).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ ?_)
  have heq := congrArg (fun A ↦ A v) ((cov s).difference_apply (cov t) hY)
  rw [sub_apply] at heq
  exact sub_eq_iff_eq_add.mp heq.symm

/-- Along a parameter path `c` differentiable at `t`, suppose the connections are Levi-Civita
near `t`. Write `h = δ_{c'(t)} g` and let `Γ'` be the derivative of the connection difference.
Then

`2 g(Γ'(u, v), w) = (∇ᵗ_v h)(u, w) + (∇ᵗ_u h)(v, w) - (∇ᵗ_w h)(v, u)`. -/
theorem two_mul_apply_deriv_difference_eq_derivBilinearTensor
    (y : M) (u v w : TangentSpace I y) :
    2 * g (c t, y) (deriv (fun s ↦ (cov s).difference (cov t) y) t u v) w =
      (cov t).derivBilinearTensor (g.variation (c t) (mfderiv 𝓘(ℝ) IP c t 1)) y u w v +
        (cov t).derivBilinearTensor (g.variation (c t) (mfderiv 𝓘(ℝ) IP c t 1)) y v w u -
        (cov t).derivBilinearTensor (g.variation (c t) (mfderiv 𝓘(ℝ) IP c t 1)) y v u w := by
  let h := g.variation (c t) (mfderiv 𝓘(ℝ) IP c t 1)
  let U : ℝ → E := fun s ↦ cov s (extend E u) y v
  let G : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun s ↦ g (c s, y)
  have hU := g.hasDerivAt_apply_of_difference hc hcov (mdifferentiableAt_extend I E u) v
  have hG : HasDerivAt G (h y) t := hasDerivAt_clm_apply₂.mpr (g.hasDerivAt_apply_apply_comp hc y)
  let w' : E := tangentSpaceCastModel I y w
  have hright := g.hasDerivAt_koszulBilinear_comp hc (contMDiffAt_extend I E v)
    (contMDiffAt_extend I E u) (contMDiffAt_extend I E w)
  have heq : (fun s ↦ 2 * G s (U s) w') =ᶠ[𝓝 t]
      fun s ↦ koszulBilinear I (g.metric (c s)) (extend E v) (extend E u) (extend E w) y := by
    filter_upwards [hcov] with s hs
    have hPair := two_mul_apply_eq_koszulBilinear_extend hs (mdifferentiableAt_extend I E u) v w
    rw [metric_apply] at hPair
    -- Unfold `G`, `U` and `w'` to read the metric pairing in the tangent fibre as `E`.
    exact hPair
  have hK := two_mul_apply_deriv_eq_of_koszul_derivative hG
    hU.differentiableAt.hasDerivAt hright heq
  have hderiv := hU.deriv
  rw [extend_apply_self] at hderiv
  have hh := g.mdifferentiable_variation (c t) (mfderiv 𝓘(ℝ) IP c t 1) y
  have hid := koszulBilinear_sub_two_mul_apply_eq_derivBilinearTensor hcov.self_of_nhds.torsion
    (g.variation_apply_comm _ _) (fun _ _ hV hW ↦ by
      simpa [mdifferentiableAt_section_iff] using hh.clm_bundle_apply₂ hV hW)
    (mdifferentiableAt_extend I E v) (mdifferentiableAt_extend I E u)
    (mdifferentiableAt_extend I E w)
  simp only [extend_apply_self] at hid
  -- The same identifications read the derivative of `U` and the pairing with `w'` in `E`.
  dsimp only
  exact (congrArg (fun v' : E ↦ 2 * G t v' w') hderiv.symm).trans (hK.trans hid)

end FirstOrderPath

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The connection difference is differentiated in the model space. Its derivative in the
tangent fibre is obtained through the inverse of the defining model-space identification. -/
private theorem hasDerivAt_in_tangentSpace {y : M} {f : ℝ → E} {v : E}
    (h : HasDerivAt f v t) :
    HasDerivAt (F := TangentSpace I y) (fun r ↦ f r) v t := by
  let L := (tangentSpaceCastModel I y).symm.toContinuousLinearMap
  -- The inverse model identification acts as the identity on the underlying vectors.
  have hL (w : E) : L w = (w : TangentSpace I y) := rfl
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    one_smul, Function.comp_def, hL] using (L.comp_hasFDerivAt h.hasFDerivAt).hasDerivAt

/-- In a fixed tangent trivialization, the derivative of the lifted Christoffel map is the
derivative of the tensorial difference of the slice connections. -/
theorem hasDerivAt_symmL_christoffelMap
    (g : ContMDiffNondegenerateMetricFamily I M 𝓘(ℝ) ℝ) (x : M) {y : M}
    (hy : y ∈ (trivializationAt E (TangentSpace I) x).baseSet) (u v : E) :
    let e := trivializationAt E (TangentSpace I) x
    let cov := fun r : ℝ ↦ (g.metric r).leviCivitaConnection
    HasDerivAt (F := TangentSpace I y) (fun r ↦ e.symmL ℝ y (christoffelMap (Module.finBasis ℝ E)
      ((cov r).isCovariantDerivativeOn (s := e.baseSet)) y v u))
      (deriv (fun r ↦ (cov r).difference (cov t) y) t (e.symmL ℝ y v) (e.symmL ℝ y u)) t := by
  let e := trivializationAt E (TangentSpace I) x
  let cov := fun r : ℝ ↦ (g.metric r).leviCivitaConnection
  have hcov : ∀ᶠ r in 𝓝 t, (g.metric (id r)).IsLeviCivitaConnection (cov r) :=
    Eventually.of_forall fun r ↦ (g.metric r).isLeviCivitaConnection_leviCivitaConnection
  have hY := mdifferentiableAt_symm_of_mem_baseSet (I := I) (e := e) v hy
  have h := g.hasDerivAt_apply_of_difference mdifferentiableAt_id hcov hY (e.symmL ℝ y u)
  simp only [e.symmL_apply (R := ℝ) hy] at h
  simpa only [e, cov, e.symmL_apply (R := ℝ) hy] using
    hasDerivAt_in_tangentSpace (I := I) (y := y) (h.congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ (covariantDerivative_symm_apply_symm (Module.finBasis ℝ E)
        ((cov r).isCovariantDerivativeOn (s := e.baseSet)) hy v u).symm))

/-- **Levi-Civita connections vary differentiably along a parameter curve.** Let `g` be a smooth
family of nondegenerate metrics parametrized by `P`, let `c` be differentiable at `t`, and let
`∇ˢ` be a Levi-Civita connection of `g_{c s}` near `t`. Then for every vector
field `Y` which is differentiable at `x` and every `v ∈ T_x M`, the curve `s ↦ ∇ˢ_v Y` in `T_x M`
is differentiable at `t`. -/
theorem differentiableAt_covariantDerivative_apply_of_isLeviCivitaConnection
    (hc : MDifferentiableAt 𝓘(ℝ) IP c t)
    (hcov : ∀ᶠ s in 𝓝 t, (g.metric (c s)).IsLeviCivitaConnection (cov s))
    (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    DifferentiableAt ℝ (fun s ↦ cov s Y x v) t :=
  (g.hasDerivAt_apply_of_difference hc hcov hY v).differentiableAt

/-- **The first variation of the Levi-Civita connection along a parameter curve.** Let `g` be a
smooth family of nondegenerate metrics parametrized by `P`, let `c` be differentiable at `t`,
and let `∇ˢ` be a Levi-Civita connection of `g_{c s}` near `t`. Write
`h = δ_{c'(t)} g` for the first variation of `g` at `c t` in the direction of the velocity of `c`,
which is the parameter derivative `∂ₜ g_{c t}`. Then for every vector field `Y` which is
differentiable at `x` and all `v, w ∈ T_x M`,

`2 g_{c t}((∂ₜ∇)_v Y, w) = (∇ᵗ_v h)(Y, w) + (∇ᵗ_Y h)(v, w) - (∇ᵗ_w h)(v, Y)`,

where `(∂ₜ∇)_v Y` is the derivative at `t` of `s ↦ ∇ˢ_v Y` and `∇ᵗh` is the covariant derivative
`CovariantDerivative.derivBilinearTensor` of `h` along `∇ᵗ`. -/
theorem two_mul_apply_deriv_eq_derivBilinearTensor_of_isLeviCivitaConnection
    (hc : MDifferentiableAt 𝓘(ℝ) IP c t)
    (hcov : ∀ᶠ s in 𝓝 t, (g.metric (c s)).IsLeviCivitaConnection (cov s))
    (hY : MDiffAt (T% Y) x) (v w : TangentSpace I x) :
    2 * g (c t, x) (deriv (fun s ↦ cov s Y x v) t) w =
      (cov t).derivBilinearTensor (g.variation (c t) (mfderiv 𝓘(ℝ) IP c t 1)) x (Y x) w v +
        (cov t).derivBilinearTensor (g.variation (c t) (mfderiv 𝓘(ℝ) IP c t 1)) x v w (Y x) -
        (cov t).derivBilinearTensor (g.variation (c t) (mfderiv 𝓘(ℝ) IP c t 1)) x v (Y x) w := by
  have hd := HasDerivAt.deriv (F := E) (g.hasDerivAt_apply_of_difference hc hcov hY v)
  exact (congrArg (fun z : E ↦ 2 * g (c t, x) z w) hd).trans
    (g.two_mul_apply_deriv_difference_eq_derivBilinearTensor hc hcov x (Y x) v w)

/-- **The variation of the Levi-Civita connection vanishes where the metric variation is
parallel.** Let `g` be a smooth family of nondegenerate metrics parametrized by `P`, let `c` be
differentiable at `t`, and let `∇ˢ` be a Levi-Civita connection of `g_{c s}` near `t`.
If the first variation `h = δ_{c'(t)} g` is parallel at `y` for `∇ᵗ`, as for the
conformal variation `h = λ g_{c t}` by a constant `λ`, then the derivative `Γ'` at `t` of the
difference tensors `∇ˢ - ∇ᵗ` vanishes at `y`. -/
theorem deriv_difference_eq_zero_of_derivBilinearTensor_eq_zero
    (hc : MDifferentiableAt 𝓘(ℝ) IP c t)
    (hcov : ∀ᶠ s in 𝓝 t, (g.metric (c s)).IsLeviCivitaConnection (cov s)) {y : M}
    (hh : (cov t).derivBilinearTensor (g.variation (c t) (mfderiv 𝓘(ℝ) IP c t 1)) y = 0) :
    deriv (fun s ↦ (cov s).difference (cov t) y) t = 0 := by
  ext u v : 2
  refine ((g.metric (c t)).nondegenerate y).1 _ fun w ↦ ?_
  have h := g.two_mul_apply_deriv_difference_eq_derivBilinearTensor hc hcov y u v w
  simp only [hh, zero_apply, sub_zero, add_zero, mul_eq_zero, two_ne_zero, false_or] at h
  simpa [metric_apply] using h

/-- The pairing `g_{c t}(Γ'(X, Y), Z)` of the variation of a family of Levi-Civita connections with
smooth vector fields is smooth on an open set: by the first variation formula and the Koszul
expression of `h = δ_{c'(t)} g`, it is `K_h(Y, X, Z) / 2 - h(∇ᵗ_Y X, Z)`. -/
private theorem contMDiffOn_apply_deriv_difference [IsManifold IP 1 P]
    (hc : MDifferentiableAt 𝓘(ℝ) IP c t)
    (hcov : ∀ᶠ s in 𝓝 t, (g.metric (c s)).IsLeviCivitaConnection (cov s))
    {s : Set M} (hs : IsOpen s)
    {X Y Z : Π y : M, TangentSpace I y}
    (hX : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun y ↦ TotalSpace.mk' E y (X y)) s)
    (hY : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun y ↦ TotalSpace.mk' E y (Y y)) s)
    (hZ : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun y ↦ TotalSpace.mk' E y (Z y)) s) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun y ↦ g (c t, y) (deriv (fun s ↦ (cov s).difference (cov t) y) t (X y) (Y y)) (Z y))
      s := by
  set h := g.variation (c t) (mfderiv 𝓘(ℝ) IP c t 1)
  have hh := g.contMDiff_variation (c t) (mfderiv 𝓘(ℝ) IP c t 1)
  have hcovX := (hcov.self_of_nhds.contMDiffOn le_rfl (by simp) hs
    (by simpa using hX)).clm_bundle_apply hY
  have hK := (contMDiffOn_const (c := (2 : ℝ)⁻¹)).mul
    (contMDiffOn_koszulBilinear (n := ∞) (m := ∞) (b := h) hs (by simp)
      (by simpa using hh.contMDiffOn) (by simpa using hY) (by simpa using hX)
      (by simpa using hZ))
  refine (hK.sub (hh.contMDiffOn.clm_bundle_apply₂_trivial hcovX hZ)).congr fun y hy ↦ ?_
  have hd {U : Π y : M, TangentSpace I y}
      (hU : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun y ↦ TotalSpace.mk' E y (U y)) s) :
      MDiffAt (T% U) y :=
    (hU.mdifferentiableOn (by simp)).mdifferentiableAt (hs.mem_nhds hy)
  have hid := koszulBilinear_sub_two_mul_apply_eq_derivBilinearTensor hcov.self_of_nhds.torsion
    (g.variation_apply_comm _ _)
    (fun _ _ hV hW ↦ by
      simpa [mdifferentiableAt_section_iff] using
        ((hh y).mdifferentiableAt (by simp)).clm_bundle_apply₂ hV hW)
    (hd hY) (hd hX) (hd hZ)
  have h₂ := g.two_mul_apply_deriv_difference_eq_derivBilinearTensor hc hcov y (X y) (Y y) (Z y)
  simp only [Pi.mul_apply]
  linarith

/-- **The variation of a family of Levi-Civita connections is a smooth tensor field.** Let `g` be
a smooth family of nondegenerate metrics parametrized by `P`, let `c` be differentiable at `t`,
and let `∇ˢ` be a Levi-Civita connection of `g_{c s}` near `t`. Then the
derivative `Γ'` at `t` of the difference tensors `∇ˢ - ∇ᵗ` is a smooth section of
`Hom(TM, Hom(TM, TM))`. -/
theorem contMDiff_deriv_difference_of_isLeviCivitaConnection [IsManifold IP 1 P]
    (hc : MDifferentiableAt 𝓘(ℝ) IP c t)
    (hcov : ∀ᶠ s in 𝓝 t, (g.metric (c s)).IsLeviCivitaConnection (cov s)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] TangentSpace I y) y
        (deriv (fun s ↦ (cov s).difference (cov t) y) t)) := by
  intro x
  set e := trivializationAt E (TangentSpace I) x
  set fr := e.localFrame (finBasis ℝ E)
  have hs : IsOpen e.baseSet := e.open_baseSet
  have hframe (j : Fin (finrank ℝ E)) : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E y (fr j y)) e.baseSet :=
    e.contMDiffOn_localFrame_baseSet ∞ (finBasis ℝ E) j
  have hbase : MapsTo id e.baseSet (e.baseSet ∩ e.baseSet) := fun y hy ↦ ⟨hy, hy⟩
  -- The vectors `Γ'(eⱼ, eₖ)` are the sharps of the covectors `g_{c t}(Γ'(eⱼ, eₖ), ·)`, which are
  -- smooth since their evaluations on the frame are.
  have hvec (j k : Fin (finrank ℝ E)) : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
      (fun y ↦ TotalSpace.mk' E y
        (deriv (fun s ↦ (cov s).difference (cov t) y) t (fr j y) (fr k y))) e.baseSet := by
    have hflat : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
        (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) y
          (g (c t, y) (deriv (fun s ↦ (cov s).difference (cov t) y) t (fr j y) (fr k y))))
        e.baseSet := by
      refine contMDiffOn_hom_of_localFrame (I := I) (e := e)
        (e' := trivializationAt ℝ (Trivial M ℝ) x) (finBasis ℝ E) (f := id) contMDiffOn_id
        (fun y hy ↦ ⟨hy, by simp [Trivial.eq_trivialization]⟩) fun l y hy ↦ ?_
      rw [contMDiffWithinAt_totalSpace_iff]
      refine ⟨contMDiffWithinAt_id, ?_⟩
      simpa [Trivial.eq_trivialization] using
        contMDiffOn_apply_deriv_difference g hc hcov hs (hframe j) (hframe k) (hframe l) y hy
    refine ((g.metric (c t)).contMDiffOn_sharp le_rfl hflat).congr fun y _ ↦ ?_
    simp only [← metric_apply, ← ContMDiffNondegenerateMetric.inverse_apply,
      ((g.metric (c t)).isStrong.isInvertible y).inverse_apply_self]
  have hhom (j : Fin (finrank ℝ E)) : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) y
        (deriv (fun s ↦ (cov s).difference (cov t) y) t (fr j y))) e.baseSet :=
    contMDiffOn_hom_of_localFrame (I := I) (e := e) (e' := e) (finBasis ℝ E) (f := id)
      contMDiffOn_id hbase fun k ↦ hvec j k
  exact (contMDiffOn_hom_of_localFrame (I := I) (e := e)
    (e' := trivializationAt (E →L[ℝ] E)
      (fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x) (finBasis ℝ E) (f := id)
    (A := fun y ↦ deriv (fun s ↦ (cov s).difference (cov t) y) t) contMDiffOn_id
    (fun y hy ↦ by rw [hom_trivializationAt_baseSet]; exact ⟨hy, hy, hy⟩) hhom).contMDiffAt
      (hs.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I) x))

/-- **The variation of the Levi-Civita connection depends only on the position and velocity of
the parameter curve.** Let `g` be a smooth family of nondegenerate metrics parametrized by `P`,
and let `∇ᵖ` be a Levi-Civita connection of `g_p` near the common parameter position.
If two parameter curves `c₁` and `c₂` are differentiable at `t` and have the same position
and velocity there, then for every vector field `Y`
differentiable at `x` the curves `s ↦ ∇^{c₁ s}_v Y` and `s ↦ ∇^{c₂ s}_v Y` have the same
derivative at `t`. -/
theorem deriv_covariantDerivative_apply_eq_of_mfderiv_eq
    {cov : P → CovariantDerivative I E (fun x : M ↦ TangentSpace I x)} {c₁ c₂ : ℝ → P}
    (hcov : ∀ᶠ p in 𝓝 (c₁ t), (g.metric p).IsLeviCivitaConnection (cov p))
    (hc₁ : MDifferentiableAt 𝓘(ℝ) IP c₁ t) (hc₂ : MDifferentiableAt 𝓘(ℝ) IP c₂ t) (h₀ : c₁ t = c₂ t)
    (h₁ : mfderiv 𝓘(ℝ) IP c₁ t 1 = mfderiv 𝓘(ℝ) IP c₂ t 1) (hY : MDiffAt (T% Y) x)
    (v : TangentSpace I x) :
    deriv (fun s ↦ cov (c₁ s) Y x v) t = deriv (fun s ↦ cov (c₂ s) Y x v) t := by
  -- Along each curve, the first variation formula only involves its position and velocity.
  have key (c : ℝ → P) (hc : MDifferentiableAt 𝓘(ℝ) IP c t) (p : P) (u : TangentSpace IP p)
      (hcov : ∀ᶠ p' in 𝓝 p, (g.metric p').IsLeviCivitaConnection (cov p'))
      (hp : c t = p) (hu : mfderiv 𝓘(ℝ) IP c t 1 = u) (w : TangentSpace I x) :
      2 * g (p, x) (deriv (fun s ↦ cov (c s) Y x v) t) w =
        (cov p).derivBilinearTensor (g.variation p u) x (Y x) w v +
          (cov p).derivBilinearTensor (g.variation p u) x v w (Y x) -
          (cov p).derivBilinearTensor (g.variation p u) x v (Y x) w := by
    subst hp hu
    exact g.two_mul_apply_deriv_eq_derivBilinearTensor_of_isLeviCivitaConnection hc
      (hc.continuousAt.eventually hcov) hY v w
  rw [← sub_eq_zero]
  refine ((g.metric (c₁ t)).nondegenerate x).1 _ fun w ↦ ?_
  have e₁ := key c₁ hc₁ (c₁ t) _ hcov rfl rfl w
  have e₂ := key c₂ hc₂ (c₁ t) _ hcov h₀.symm h₁.symm w
  simp only [metric_apply, map_sub, LinearMap.sub_apply, ContinuousLinearMap.toBilinForm_apply]
  linarith

end ContMDiffNondegenerateMetricFamily

end TauCeti.Manifold
