/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Holder.C2HolderBoundary.Basic
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Calculus.IteratedGradient.Multilinear
import TauCeti.Analysis.Holder.C2HolderBoundary.Flattening
import TauCeti.Analysis.PDE.Regularity.Boundary.Curved.SecondDerivatives
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Topology.MetricSpace.Holder

/-!
# Classical `C^{2,α}` regularity up to a `C^{2,α}` boundary

Let `0 < α < 1` and let `Ω ⊆ ℝ^{n+1}` be an open set with `C^{2,α}` boundary
(`Set.HasC2HolderBoundary`). Let `u ∈ H¹(Ω)` be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f` in `Ω`
vanishing on the boundary near a frontier point `z`, with `a` uniformly elliptic and of class
`C^{1,α}` and `f` locally `α`-Hölder up to the boundary. If `g` is `C²` in `Ω` and represents `u`,
then `Dg` and `D²g` are `α`-Hölder on `T ∩ Ω` for a neighbourhood `T` of `z`
(in the `TauCeti.PDE` namespace,
`exists_mem_nhds_holderOnWith_fderiv_and_iteratedFDeriv_two_inter_of_hasC2HolderBoundary`).

This is the curved counterpart of `TauCeti.Analysis.PDE.Regularity.Boundary.Classical`, and the
classical form of the Sobolev statement of
`TauCeti.Analysis.PDE.Regularity.Boundary.Curved.SecondDerivatives`.

## The argument

The boundary is straightened near `z` by a shear of Jacobian determinant one
(`Set.HasC2HolderBoundary.exists_isChangeOfVariables_halfSpace`), and the Sobolev form of
`C^{2,α}` regularity up to a curved boundary (in the `TauCeti.PDE` namespace,
`exists_lowerOrder_eq_restrictL_and_holderOnWith_iteratedGradient_of_isChangeOfVariables`) makes
the weak gradient and the weak Hessian of `u` agree almost everywhere near `z` with fields that are
`α`-Hölder up to the boundary. Since `g` is `C²` and represents `u`, its classical gradient and
Hessian agree with these fields almost everywhere (`TauCeti.W1p.gradient_ae_eq_of_contDiffOn`,
`TauCeti.Wkp.iteratedGradient_ae_eq_of_contDiffOn`), hence everywhere by continuity. The isometry
`TauCeti.IteratedGradient.toContinuousMultilinearMapₗᵢ` turns the Hessian field into
`iteratedFDeriv ℝ 2 g`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 6.18 (regularity up to a `C^{2,α}` boundary portion).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace NNReal Topology

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **Classical `C^{2,α}` regularity up to a `C^{2,α}` boundary.** Let `0 < α < 1` and let `Ω` be an
open set with `C^{2,α}` boundary. Suppose that, on an open set `W`, `a` is uniformly elliptic with
entries of class `C¹` whose first derivatives are `α`-Hölder near each point, and that
`f ∈ L²(Ω)` is `α`-Hölder up to the boundary near each point of `W ∩ closure Ω`. Let `u ∈ H¹(Ω)`
be a weak solution of `-∂ᵢ(aⁱʲ ∂ⱼu) = f` in `Ω` that vanishes on `∂Ω ∩ W`, in the sense that
`ψ u ∈ H¹₀(Ω)` for every smooth `ψ` compactly supported in `W`, and let `g` be `C²` in `Ω` with
`u = g` almost everywhere. Then every frontier point `z ∈ W` has a neighbourhood `T` such that `Dg`
and `D²g` are `α`-Hölder on `T ∩ Ω`. -/
theorem exists_mem_nhds_holderOnWith_fderiv_and_iteratedFDeriv_two_inter_of_hasC2HolderBoundary
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {Ω W : Opens E}
    (hbdry : (Ω : Set E).HasC2HolderBoundary α)
    {a : E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {lam Lam : ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) W)
    (hell : UniformlyEllipticOn W a lam Lam)
    (hda : ∀ x ∈ W, ∃ ρ > 0, ∃ C : ℝ≥0, ∀ i j,
      HolderOnWith C α (fderiv ℝ fun y => a y i j) (ball x ρ))
    {f : E → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    (hfH : ∀ x ∈ (W : Set E) ∩ closure Ω, ∃ ρ > 0, ∃ C : ℝ≥0,
      HolderOnWith C α f (ball x ρ ∩ closure Ω))
    {u : W1p volume Ω 2}
    (hu : ∀ v : W1p0 volume Ω 2, energyFormH1 a 0 0 u (v : W1p volume Ω 2) =
      ∫ x in Ω, f x * W1p.value (v : W1p volume Ω 2) x)
    (hu0 : ∀ ψ : E → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ W →
      ∃ v : W1p0 volume Ω 2,
        W1p.value (v : W1p volume Ω 2) =ᵐ[volume.restrict Ω] fun x => ψ x * W1p.value u x)
    {g : E → ℝ} (hg : ContDiffOn ℝ 2 g Ω) (hug : W1p.value u =ᵐ[volume.restrict Ω] g)
    {z : E} (hz : z ∈ frontier (Ω : Set E)) (hzW : z ∈ W) :
    ∃ T ∈ 𝓝 z, ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ g) (T ∩ Ω) ∧
      HolderOnWith K α (iteratedFDeriv ℝ 2 g) (T ∩ Ω) := by
  -- Straighten the boundary near `z` and write `z = Φ y₀` with `y₀` on the hyperplane.
  obtain ⟨U', U, Φ, Ψ, L, KT, ν, hΦ, hΨ, hΨΦ, hΦΨ, -, hT, hν, himage, hfr, hzU⟩ :=
    hbdry.exists_isChangeOfVariables_halfSpace hz
  obtain ⟨y₀, ⟨hy₀ν, hy₀U'⟩, rfl⟩ : z ∈ Φ '' ({y | ⟪y, ν⟫_ℝ = 0} ∩ U') := hfr ▸ ⟨hz, hzU⟩
  -- The Sobolev form of the regularity up to the boundary.
  obtain ⟨V, hV, w, hw, ⟨Q, ⟨CQ, hQ⟩, hwQ⟩, G, ⟨CG, hG⟩, hwG⟩ :=
    exists_lowerOrder_eq_restrictL_and_holderOnWith_iteratedGradient_of_isChangeOfVariables
      hα hα1 hΦ hΨ hΨΦ hΦΨ (ne_zero_of_norm_ne_zero (hν ▸ one_ne_zero)) himage hT hy₀U' hy₀ν hzW
      ha hell hda hf hfH hu hu0
  -- On `Ω ⊓ V`, the part of `Ω` near `z`, the weak gradient and Hessian are Hölder fields.
  have hSΩ : Ω ⊓ V ≤ Ω := inf_le_left
  have hSc : ((Ω ⊓ V : Opens E) : Set E) ⊆ closure (Ω : Set E) ∩ V :=
    inter_subset_inter_left _ subset_closure
  have hgS : ContDiffOn ℝ 2 g (Ω ⊓ V : Opens E) := hg.mono inter_subset_left
  have hugS : W1p.value u =ᵐ[volume.restrict ((Ω ⊓ V : Opens E) : Set E)] g :=
    ae_restrict_of_ae_restrict_of_subset inter_subset_left hug
  -- The classical gradient of `g` is the Hölder field `Q` on `Ω ⊓ V`.
  have hQeq : EqOn (∇ g) Q (Ω ⊓ V : Opens E) := by
    have hgrad : W1p.gradient (W1p.restrictL hSΩ u)
        =ᵐ[volume.restrict ((Ω ⊓ V : Opens E) : Set E)] ∇ g :=
      W1p.gradient_ae_eq_of_contDiffOn _ (hgS.of_le one_le_two)
        ((W1p.value_restrictL_ae hSΩ u).trans hugS)
    rw [← hw] at hgrad
    refine Measure.eqOn_open_of_ae_eq (μ := volume) (hgrad.symm.trans hwQ) (Ω ⊓ V).isOpen ?_
      ((hQ.continuousOn hα).mono hSc)
    exact gradient_eq_toDual_symm_comp_fderiv g ▸ (toDual ℝ E).symm.continuous.comp_continuousOn
      (hgS.continuousOn_fderiv_of_isOpen (Ω ⊓ V).isOpen one_le_two)
  -- The classical Hessian of `g` is the Hölder field `G` on `Ω ⊓ V`.
  have hGeq : EqOn (iteratedGradientChain g 1) G (Ω ⊓ V : Opens E) := by
    have hval : Wkp.value 2 w =ᵐ[volume.restrict ((Ω ⊓ V : Opens E) : Set E)] g := by
      -- `Wkp.value_succ` is stated for `1 + 1`, which the numeral `2` unfolds to.
      rw [show Wkp.value 2 w = Wkp.value 1 (Wkp.lowerOrder 1 w) from Wkp.value_succ 1 w,
        Wkp.value_one, hw]
      exact (W1p.value_restrictL_ae hSΩ u).trans hugS
    refine Measure.eqOn_open_of_ae_eq (μ := volume)
      ((Wkp.iteratedGradient_ae_eq_of_contDiffOn 1 w hgS hval).symm.trans hwG) (Ω ⊓ V).isOpen
      (fun x hx => ?_) ((hG.continuousOn hα).mono hSc)
    exact (contDiffAt_iteratedGradientChain (m := 0) (hgS.contDiffAt ((Ω ⊓ V).isOpen.mem_nhds hx)) 1
      (by norm_num)).continuousAt.continuousWithinAt
  have hD1 : HolderOnWith CQ α (fderiv ℝ g) (Ω ⊓ V : Opens E) :=
    ((InnerProductSpace.toDual ℝ E).isometry.comp_holderOnWith (hQ.mono hSc)).congr fun x hx => by
      rw [Function.comp_apply, ← hQeq hx, toDual_gradient]
  have hD2 : HolderOnWith CG α (iteratedFDeriv ℝ 2 g) (Ω ⊓ V : Opens E) :=
    ((IteratedGradient.toContinuousMultilinearMapₗᵢ E 1).isometry.comp_holderOnWith
      (hG.mono hSc)).congr fun x hx => by
      rw [Function.comp_apply, ← hGeq hx]
      exact IteratedGradient.toContinuousMultilinearMapₗᵢ_iteratedGradientChain g 1 x
  exact ⟨V, V.isOpen.mem_nhds hV, max CQ CG,
    (hD1.mono_const (le_max_left _ _)).mono (inter_comm _ _).subset,
    (hD2.mono_const (le_max_right _ _)).mono (inter_comm _ _).subset⟩

end PDE

end TauCeti
