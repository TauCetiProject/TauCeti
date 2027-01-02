/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.Basic
public import TauCeti.Analysis.PDE.Ellipticity.InverseCoercive
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.InnerProductSpace.Variational.Form.Kernel
import TauCeti.Analysis.PDE.EnergyForm.Garding
import TauCeti.Analysis.PDE.EnergyForm.Poincare

/-!
# Compact form pairs of elliptic operators

Let `P` be a compact form pair on `H¹₀(Ω)` whose form is the energy form of a uniformly elliptic
operator `-div(a ∇u)`. In positive dimension the energy vanishes only at `0`, since an element of
`H¹₀(Ω)` with zero gradient vanishes, and a compact form pair with nonnegative energy is coercive on
a complement of its kernel. So the energy is coercive on all of `H¹₀(Ω)`. This is a Poincaré
inequality that uses the compactness in `P` in place of the boundedness of `Ω`.

For the Dirichlet Laplacian on a bounded open set see `TauCeti.dirichletLaplacianFormPair` and
`TauCeti.isCoercive_dirichletFormH1L0`.

## Main results

* `TauCeti.CompactFormPair.exists_pos_mul_norm_sq_le_energy_of_isUniformlyEllipticAE`: the energy of
  an elliptic pair is coercive, `α ‖u‖² ≤ a(u, u)` with `α > 0`.
-/

public section

open MeasureTheory TopologicalSpace

namespace TauCeti

open PDE

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- **Coercivity of an elliptic form pair.** In positive dimension, let the form of a compact form
pair on `H¹₀(Ω)` be the energy form of `-div(a ∇u)`, with `a` almost everywhere uniformly elliptic
and strongly measurable on `Ω`. Then `α ‖u‖² ≤ a(u, u)` for some `α > 0`, with the norm of `H¹(Ω)`.
The open set `Ω` need not be bounded. -/
theorem CompactFormPair.exists_pos_mul_norm_sq_le_energy_of_isUniformlyEllipticAE {ι H : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}
    {P : CompactFormPair ℝ (W1p0 mu Omega 2) H} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    {lam Lam : ℝ}
    (hform : ∀ u v, P.form u v = energyFormH1 a 0 0 (u : W1p mu Omega 2) (v : W1p mu Omega 2))
    (ha : IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ham : AEStronglyMeasurable a (mu.restrict Omega)) :
    ∃ α > 0, ∀ u, α * ‖u‖ ^ 2 ≤ P.energy u := by
  -- Replace `a` by an almost everywhere equal field that is elliptic at every point.
  obtain ⟨a', haa', ha'⟩ := ha.exists_ae_eq_uniformlyEllipticOn
  replace ha' := ha'.mono_set (Set.subset_univ (Omega : Set (EuclideanSpace ℝ ι)))
  replace ham := ham.congr haa'
  replace hform (u v) := (hform u v).trans (energyFormH1_congr_ae haa' .rfl .rfl _ _)
  have hq (u : W1p0 mu Omega 2) : 0 ≤ P.energy u := by
    rw [CompactFormPair.energy_def, RCLike.re_to_real, hform]
    exact (mul_nonneg ha'.pos.le (sq_nonneg _)).trans
      (ha'.mul_norm_gradient_sq_le_energyFormH1_self_of_zero_drift (gamma := 0) ham
        aestronglyMeasurable_const (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) _)
  have hker : P.formKernel = ⊥ := (Submodule.eq_bot_iff _).2 fun u hu ↦
    ha'.eq_zero_of_energyFormH1_self_eq_zero (gamma := 0) ham aestronglyMeasurable_const
      (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl)
      ((hform u u).symm.trans (CompactFormPair.mem_formKernel.1 hu u))
  obtain ⟨α, hα, h⟩ := P.exists_pos_mul_norm_sq_le_energy hq
  have htop : P.kernelOrthogonal = ⊤ := by
    simpa [hker] using P.isCompl_formKernel.sup_eq_top
  exact ⟨α, hα, fun u ↦ h u (htop ▸ Submodule.mem_top)⟩

end TauCeti
