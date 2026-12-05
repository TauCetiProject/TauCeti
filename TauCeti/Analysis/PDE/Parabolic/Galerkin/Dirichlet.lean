/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.DirichletProblem
public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Eigenbasis

/-!
# The Galerkin method for the parabolic Dirichlet problem

Let `Ω ⊆ ℝⁿ` be open and let `L(t)` be the divergence-form operator

`L(t) u = -∂ᵢ(aⁱʲ(t, ·) ∂ⱼu) + bⁱ(t, ·) ∂ᵢu + c(t, ·) u`

with bounded, jointly measurable coefficients, uniformly elliptic for almost every `t`. The weak
solution `u ∈ L²(t₀, t₁; H¹₀(Ω))` of `∂ₜu + L(t) u = f`, `u = 0` on `(t₀, t₁) × ∂Ω`, exists by
`TauCeti.PDE.exists_hasWeakLineDerivOn_gelfandDual_energyFormH1` and is unique by
`TauCeti.PDE.ae_eq_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`; let `w` be its continuous
`L²(Ω)`-valued representative. This file shows that `u` is the limit of the classical **Galerkin
approximations** built on Dirichlet eigenfunctions.

Let `φ i ∈ H¹₀(Ω)` be Dirichlet eigenfunctions of a time-independent symmetric operator `L₀` with
coercive energy form, whose values form a Hilbert basis `e` of `L²(Ω)`, as
`TauCeti.PDE.exists_hilbertBasis_forall_isDirichletEigenvalue` provides on a bounded domain, for
instance for `L₀ = -Δ`. For finite index sets `K m` that eventually contain every finite set, let
`u_m` solve `∂ₜu_m + L(t) u_m = f` tested against `span {φ i | i ∈ K m}`, starting from the
truncated expansion `∑_{i ∈ K m} ⟪e i, w(t₀)⟫ e i` of the initial value. Then `u_m → u` in
`L²(t₀, t₁; H¹₀(Ω))`, and the continuous `L²(Ω)`-valued representatives converge uniformly on
`[t₀, t₁]`
(`TauCeti.PDE.tendsto_integral_norm_sub_sq_and_tendstoUniformlyOn_of_galerkin_energyFormH1`).

This is the abstract convergence theorem of the Galerkin method in an eigenbasis,
`HasWeakLineDerivOn.tendsto_integral_norm_sub_sq_and_tendstoUniformlyOn_of_galerkin_eigenbasis`,
for the Gelfand triple `H¹₀(Ω) ↪ L²(Ω) ↪ H⁻¹(Ω)`, with the energy form of `L₀` as the coercive
form and the energy forms of `L(t)` as `A(t)`. Gårding's inequality for `L(t)` is
`TauCeti.PDE.ae_garding_energyFormH1`, and `t ↦ A(t) v w` is measurable because the coefficients
are jointly measurable (`TauCeti.PDE.aestronglyMeasurable_energyFormH1`). The operator `L₀` that
supplies the basis need not be related to `L(t)`, and no regularity of `∂Ω` is used.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §7.1.2, Theorems 1–3.
-/

public section

open MeasureTheory Filter Set Topology TopologicalSpace
open scoped InnerProductSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace
  W1p0.instStrongDualNormedAddCommGroup W1p0.instStrongDualNormedSpace

/-- Shortcut instance for the norm of a subspace of `H¹₀(Ω)`; without it, instance search for the
dual of a Galerkin space times out. -/
noncomputable local instance instNormedAddCommGroupSubmoduleW1p0
    (S : Submodule ℝ (W1p0 mu Omega 2)) : NormedAddCommGroup S :=
  Submodule.normedAddCommGroup S

/-- Shortcut instance for the inner product of a subspace of `H¹₀(Ω)`, for the same reason. It is
stated over the seminorm of `instNormedAddCommGroupSubmoduleW1p0`, which is the one the statements
below elaborate with, rather than over `Submodule.seminormedAddCommGroup`. -/
noncomputable local instance instInnerProductSpaceSubmoduleW1p0
    (S : Submodule ℝ (W1p0 mu Omega 2)) :
    @InnerProductSpace ℝ S _ (instNormedAddCommGroupSubmoduleW1p0 S).toSeminormedAddCommGroup :=
  Submodule.innerProductSpace S

/-! The next three shortcut instances make the topology, addition and scalar action of a subspace
of `H¹₀(Ω)` found by instance search (for instance in `StrongDual ℝ S`) unfold in one step to those
of the two shortcuts above, which is how they arise from the normed structure. Without them,
type-checking the statement of the convergence theorem has to unfold both sides through the nested
Sobolev subtypes, and exceeds the default heartbeat limit. -/

/-- Shortcut instance for the topology of a subspace of `H¹₀(Ω)`, through its norm. -/
noncomputable local instance instTopologicalSpaceSubmoduleW1p0
    (S : Submodule ℝ (W1p0 mu Omega 2)) : TopologicalSpace S :=
  (instNormedAddCommGroupSubmoduleW1p0 S).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- Shortcut instance for the addition of a subspace of `H¹₀(Ω)`, through its norm. -/
noncomputable local instance instAddCommMonoidSubmoduleW1p0
    (S : Submodule ℝ (W1p0 mu Omega 2)) : AddCommMonoid S :=
  (instNormedAddCommGroupSubmoduleW1p0 S).toSeminormedAddCommGroup.toAddCommGroup.toAddCommMonoid

/-- Shortcut instance for the scalar action on a subspace of `H¹₀(Ω)`, through its inner
product. -/
noncomputable local instance instModuleSubmoduleW1p0
    (S : Submodule ℝ (W1p0 mu Omega 2)) : Module ℝ S :=
  (instInnerProductSpaceSubmoduleW1p0 S).toNormedSpace.toModule

variable {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : ℝ → EuclideanSpace ℝ ι → ℝ}
  {a₀ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b₀ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {c₀ : EuclideanSpace ℝ ι → ℝ} {t₀ t₁ lam Lam beta gamma : ℝ}
  {s : Type*} {e : HilbertBasis s ℝ (Lp ℝ 2 (mu.restrict Omega))} {κ : s → ℝ}
  {φ : s → W1p0 mu Omega 2} {K : ℕ → Finset s}

/-- **Convergence of the Galerkin method for the parabolic Dirichlet problem.** Let the
coefficients of `L(t)` be jointly a.e. strongly measurable on `(t₀, t₁) × Ω`, with `a(t, ·)`
uniformly elliptic with constants `λ, Λ`, `‖b(t, ·)‖ ≤ β` and `‖c(t, ·)‖ ≤ γ` on `Ω` for almost
every `t`. Let `φ i ∈ H¹₀(Ω)` be Dirichlet eigenfunctions of an operator `L₀` with symmetric
coercive energy form, `a₀(φ i, v) = κ i ⟪φ i, v⟫_{L²(Ω)}`, whose values form a Hilbert basis `e`
of `L²(Ω)`, and let the finite index sets `K m` tend to `atTop`.

Let `u` be a weak solution of `∂ₜu + L(t) u = f`, `u = 0` on `(t₀, t₁) × ∂Ω`, in the sense of
`TauCeti.PDE.exists_hasWeakLineDerivOn_gelfandDual_energyFormH1`, with continuous `L²(Ω)`-valued
representative `w`. Let `u_m ∈ L²(t₀, t₁; V_m)` be Galerkin approximations in
`V_m = span {φ i | i ∈ K m}`: `u_m' + L(t) u_m = f` tested against `V_m`, with continuous
representatives `w_m` of their values starting from `w_m(t₀) = ∑_{i ∈ K m} ⟪e i, w(t₀)⟫ e i`.
Then `u_m → u` in `L²(t₀, t₁; H¹₀(Ω))`, and `w_m → w` uniformly on `[t₀, t₁]`. -/
theorem tendsto_integral_norm_sub_sq_and_tendstoUniformlyOn_of_galerkin_energyFormH1
    [DecidableEq ι] (ht : t₀ < t₁)
    (ha : AEStronglyMeasurable (Function.uncurry a)
      ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
    (hb : AEStronglyMeasurable (Function.uncurry b)
      ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
    (hc : AEStronglyMeasurable (Function.uncurry c)
      ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
    (hell : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) (a t) lam Lam)
    (hb_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖b t x‖ ≤ beta)
    (hc_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ‖c t x‖ ≤ gamma)
    (hcoeff₀ : MemLp (fun x ↦ energyIntegrand (a₀ x) (b₀ x) (c₀ x)) ⊤ (mu.restrict Omega))
    (hcoercive₀ : IsCoercive (energyFormH1L0 hcoeff₀))
    (hsymm₀ : ∀ u v : W1p0 mu Omega 2,
      energyFormH1 a₀ b₀ c₀ (u : W1p mu Omega 2) (v : W1p mu Omega 2) =
        energyFormH1 a₀ b₀ c₀ (v : W1p mu Omega 2) (u : W1p mu Omega 2))
    (hφ : ∀ i, W1p.value (φ i : W1p mu Omega 2) = e i)
    (heig : ∀ i (v : W1p0 mu Omega 2),
      energyFormH1 a₀ b₀ c₀ (φ i : W1p mu Omega 2) (v : W1p mu Omega 2) =
        κ i * ⟪W1p.value (φ i : W1p mu Omega 2), W1p.value (v : W1p mu Omega 2)⟫_ℝ)
    (hK : Tendsto K atTop atTop)
    {f : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {u : ℝ → W1p0 mu Omega 2}
    {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (hd : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t ↦ (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (heq : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) =
        f t v)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t ↦ W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    {uW : ∀ m, ℝ → Submodule.span ℝ (φ '' K m)}
    {uW' : ∀ m, ℝ → StrongDual ℝ (Submodule.span ℝ (φ '' K m))}
    {wW : ℕ → ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (hW : ∀ m, HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t ↦ (W1p0.valueL ∘L (Submodule.span ℝ (φ '' K m)).subtypeL).gelfandDual
        (W1p0.valueL (uW m t : W1p0 mu Omega 2))) (uW' m) 1)
    (huW : ∀ m, MemLp (uW m) 2 (volume.restrict (Ioo t₀ t₁)))
    (huW' : ∀ m, MemLp (uW' m) 2 (volume.restrict (Ioo t₀ t₁)))
    (heqW : ∀ m, ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ k : Submodule.span ℝ (φ '' K m),
      uW' m t k + energyFormH1 (a t) (b t) (c t) ((uW m t : W1p0 mu Omega 2) : W1p mu Omega 2)
        ((k : W1p0 mu Omega 2) : W1p mu Omega 2) = f t k)
    (hwW : ∀ m, ContinuousOn (wW m) (Icc t₀ t₁))
    (haeW : ∀ m, (fun t ↦ W1p0.valueL (uW m t : W1p0 mu Omega 2))
      =ᵐ[volume.restrict (Ioo t₀ t₁)] wW m)
    (h₀ : ∀ m, wW m t₀ = ∑ i ∈ K m, ⟪e i, w t₀⟫_ℝ • e i) :
    Tendsto (fun m ↦ ∫ t in Ioo t₀ t₁, ‖u t - uW m t‖ ^ 2) atTop (𝓝 0) ∧
      TendstoUniformlyOn wW w atTop (Icc t₀ t₁) := by
  obtain ⟨A, hα, hβ, hA_apply, hΛ, hG⟩ :=
    exists_garding_energyFormH1_of_lt ht ha hb hc hell hb_bound hc_bound
  have heqA := ae_add_apply_eq_of_energyFormH1 hA_apply heq
  refine
    HasWeakLineDerivOn.tendsto_integral_norm_sub_sq_and_tendstoUniformlyOn_of_galerkin_eigenbasis
    (f := f) hcoercive₀ (energyFormH1L0_comm hcoeff₀ hsymm₀) W1p0.valueL_injective
    (fun i ↦ by rw [W1p0.valueL_apply]; exact hφ i)
    (fun i v ↦ by rw [energyFormH1L0_apply, W1p0.valueL_apply, W1p0.valueL_apply]; exact heig i v)
    hK hd hu hu' hα hβ hG (fun v z ↦ ?_) hΛ heqA hw hae hW huW huW' (fun m ↦ ?_) hwW haeW h₀
  · exact (aestronglyMeasurable_energyFormH1 ha hb hc _ _).congr
      (by filter_upwards [hA_apply] with t hAt using (hAt v z).symm)
  · filter_upwards [hA_apply, heqW m] with t hAt heqt k
    rw [hAt, heqt]

end TauCeti.PDE
