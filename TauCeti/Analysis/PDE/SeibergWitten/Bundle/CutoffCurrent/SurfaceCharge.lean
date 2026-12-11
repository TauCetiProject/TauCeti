/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CutoffCurrent.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.HermitianLine.SurfaceIntegral
import TauCeti.Geometry.Manifold.DeRham.PoincarePairing.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity

/-!
# The charge of the cutoff current on a closed surface

Let `(V, J, ∇)` be a Hermitian line over a manifold `M`, `α` a smooth section and
`Θ = i F_∇ + d(χ(|α|²) τ) = d(χ(|α|²) τ) - f` its cutoff current
(`CovariantDerivative.cutoffCurrent`). For a smooth map `g : N → M` from a closed surface oriented
by `oN`, this file computes the charge `(2π)⁻¹ ∫_N g^* Θ`:

`∫_N g^* Θ = 2π ⟨e(V), g_*[N]⟩`

(`CovariantDerivative.IsHermitianLine.`
`integralTopForm_mpullback_cutoffCurrent_eq_two_pi_mul_evalFundamentalClass_eulerClass`), where
`e(V)` is the Euler class of `V` oriented as a complex line, its first Chern class, and
`⟨e(V), g_*[N]⟩` its Kronecker pairing with the image of the fundamental class of `N`. The
pullback `g^* Θ` is the cutoff current of the pulled-back line and section
(`CovariantDerivative.IsHermitianLine.cutoffCurrent_pullback`), which differs from minus its
curvature form by the exact form `d(χ(|α ∘ g|²) g^* τ)`. On the closed surface `N` that form
integrates to zero, and the curvature integral is the Chern–Weil integral
`∫_N g^* f = -2π ⟨e(V), g_*[N]⟩`
(`CovariantDerivative.IsHermitianLine.`
`integralTopForm_mpullback_lineCurvatureForm_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass`).

So the charge of the cutoff current on a closed surface is an integer, the degree of `V` along
`g`, and it does not depend on the section `α`, the cutoff `χ` or the unitary connection, and is
unchanged when `g` moves through a continuous homotopy
(`CovariantDerivative.IsHermitianLine.integralTopForm_mpullback_cutoffCurrent_eq_of_homotopic`).

In Taubes's passage from solutions of the Seiberg–Witten equations to pseudoholomorphic curves,
`V` is the twisting line `E` over the four-manifold, and the connection, the section `α` and the
cutoff current vary with the large parameter `r`. The charge of every closed surface is then the
same integer `⟨c₁(E), g_*[N]⟩` for every `r` and every solution. This is the closed counterpart
of the framed charge of a disc with boundary where `α` does not vanish
(`CovariantDerivative.IsHermitianLine.`
`integralTopForm_smul_mpullback_cutoffCurrent_eq_two_pi_mul_degree`).

## Main results

* `CovariantDerivative.IsHermitianLine.`
  `integralTopForm_mpullback_cutoffCurrent_eq_two_pi_mul_evalFundamentalClass_eulerClass`:
  `∫_N g^* Θ = 2π ⟨e(V), g_*[N]⟩`.
* `CovariantDerivative.IsHermitianLine.integralTopForm_mpullback_cutoffCurrent_eq_of_homotopic`:
  the charge does not depend on the section, the cutoff, the unitary connection or the homotopy
  class of `g`.

## References

* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §5–§6.
-/

public section

open Bundle Filter Module TauCeti
open scoped ContDiff Manifold Real Topology

noncomputable section

namespace CovariantDerivative.IsHermitianLine

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  {N : Type} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ, X) ∞ N] [T2Space N]
  [CompactSpace N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {J : Π x : M, V x →L[ℝ] V x}

/-- **The charge of the cutoff current on a closed surface is the degree of the line.** Let
`(V, J, ∇)` be a Hermitian line over `M`, oriented by `o` as a complex line, `α` a smooth section,
`χ` a smooth cutoff vanishing near `0` and `Θ` the cutoff current. For a smooth map `g` from a
closed surface oriented by `oN`, `∫_N g^* Θ = 2π ⟨e(V), g_*[N]⟩`. -/
theorem integralTopForm_mpullback_cutoffCurrent_eq_two_pi_mul_evalFundamentalClass_eulerClass
    (hX : finrank ℝ X = 2) (oN : Manifold.Orientation 𝓘(ℝ, X) N (Fin 2))
    (hL : cov.IsHermitianLine J) (o : VectorBundleOrientation F V (Fin 2))
    (hJo : ∀ x, ∃ b : OrthonormalBasis (Fin 2) ℝ (V x),
      b.toBasis.orientation = o x ∧ J x (b 0) = b 1)
    {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) (g : C^∞⟮𝓘(ℝ, X), N; I, M⟯) :
    integralTopForm oN (mpullback 𝓘(ℝ, X) I g (cov.cutoffCurrent J χ α)) =
      2 * π * ((oN.toHomologicalOrientation hX).evalFundamentalClass hX
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (ContinuousMap.ofClass g)
          (o.eulerClass hL.finrank_eq_two)).down := by
  -- On `N`, the cutoff current `Θ` and the curvature form `f` of the pulled-back line and section
  -- add up to the exact form `dτ`, with `τ` the cutoff phase form.
  have hLg := hL.pullback g
  let αg : Π y, (ContinuousMap.ofClass g *ᵖ V) y := fun y ↦ α (g y)
  have hαg : ContMDiff 𝓘(ℝ, X) (𝓘(ℝ, X).prod 𝓘(ℝ, F)) ∞
      (fun y ↦ TotalSpace.mk' F (E := ContinuousMap.ofClass g *ᵖ V) y (αg y)) :=
    (Bundle.Pullback.contMDiff_mk_iff (ContinuousMap.ofClass g) g.contMDiff).2
      (hα.comp g.contMDiff)
  let Θ : SmoothForm 𝓘(ℝ, X) N ℝ 2 :=
    ⟨_, (hLg.isSmoothForm_cutoffCurrent hαg hχ hχ₀).mem_smoothBundleForms⟩
  let f : SmoothForm 𝓘(ℝ, X) N ℝ 2 := ⟨_, hLg.isSmoothForm_lineCurvatureForm.mem_smoothBundleForms⟩
  let τ : SmoothForm 𝓘(ℝ, X) N ℝ 1 :=
    ⟨_, (isSmoothForm_cutoffPhaseForm (cov := cov.pullback (J := 𝓘(ℝ, X)) (ContinuousMap.ofClass g))
      hLg.contMDiff hαg hχ hχ₀).mem_smoothBundleForms⟩
  have hexact : Θ + f ∈ exactForms 𝓘(ℝ, X) N 2 := by
    rw [exactForms_succ]
    refine ⟨τ, Subtype.ext ?_⟩
    simp only [Θ, f, τ, mextDerivₗ_apply, Submodule.coe_add]
    funext y
    -- `rw` cannot rewrite the cutoff current here: its motive retypes the fibres of the pullback
    -- bundle, which are those of `V` only by definition.
    exact ((congrArg (· + _) (CovariantDerivative.cutoffCurrent_apply _ _ y)).trans
      (sub_add_cancel _ _)).symm
  have hf : (f : RoughForm 𝓘(ℝ, X) N ℝ 2) = mpullback 𝓘(ℝ, X) I g (cov.lineCurvatureForm J) :=
    hL.lineCurvatureForm_pullback g
  have h := integralTopForm_eq_zero_of_mem_exactForms oN hexact
  rw [Submodule.coe_add, integralTopForm_add_of_compactSpace oN (Θ.isSmoothForm.of_le bot_le)
    (f.isSmoothForm.of_le bot_le)] at h
  rw [← hL.cutoffCurrent_pullback hα hχ hχ₀ g, eq_neg_of_add_eq_zero_left h, hf,
    integralTopForm_mpullback_lineCurvatureForm_eq_neg_two_pi_mul_evalFundamentalClass_eulerClass
      hX oN hL o hJo g, neg_neg]

/-- **The charge of the cutoff current on a closed surface is topological.** For two unitary
connections on the same line `(V, J)`, two smooth sections, two smooth cutoffs vanishing near `0`,
and two smooth maps `g₀` and `g₁` from a closed oriented surface that are homotopic through
continuous maps, the two cutoff currents have the same integral: `∫_N g₀^* Θ' = ∫_N g₁^* Θ`. -/
theorem integralTopForm_mpullback_cutoffCurrent_eq_of_homotopic
    {cov' : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov' ∞]
    (hX : finrank ℝ X = 2) (oN : Manifold.Orientation 𝓘(ℝ, X) N (Fin 2))
    (hL : cov.IsHermitianLine J) (hL' : cov'.IsHermitianLine J)
    (o : VectorBundleOrientation F V (Fin 2))
    (hJo : ∀ x, ∃ b : OrthonormalBasis (Fin 2) ℝ (V x),
      b.toBasis.orientation = o x ∧ J x (b 0) = b 1)
    {α α' : Π x : M, V x} (hα : CMDiff ∞ (T% α)) (hα' : CMDiff ∞ (T% α')) {χ χ' : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) (hχ' : ContDiff ℝ ∞ χ') (hχ₀' : χ' =ᶠ[𝓝 0] 0)
    {g₀ g₁ : C^∞⟮𝓘(ℝ, X), N; I, M⟯}
    (h : (ContinuousMap.ofClass g₀).Homotopic (ContinuousMap.ofClass g₁)) :
    integralTopForm oN (mpullback 𝓘(ℝ, X) I g₀ (cov'.cutoffCurrent J χ' α')) =
      integralTopForm oN (mpullback 𝓘(ℝ, X) I g₁ (cov.cutoffCurrent J χ α)) := by
  rw [integralTopForm_mpullback_cutoffCurrent_eq_two_pi_mul_evalFundamentalClass_eulerClass
      hX oN hL' o hJo hα' hχ' hχ₀' g₀,
    integralTopForm_mpullback_cutoffCurrent_eq_two_pi_mul_evalFundamentalClass_eulerClass
      hX oN hL o hJo hα hχ hχ₀ g₁,
    HomologicalOrientation.evalFundamentalClass_eq_of_homotopic _ hX _ h]

end CovariantDerivative.IsHermitianLine
