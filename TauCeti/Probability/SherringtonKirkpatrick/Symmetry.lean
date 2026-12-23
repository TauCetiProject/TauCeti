/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.SherringtonKirkpatrick.Basic

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Symmetries of the mixed `p`-spin models

The covariance `N ξ(R(x, y))` of the energy field depends on two configurations only through
their overlap. So the law of the energy field is invariant under every map of configurations
that preserves overlaps, such as relabelling the sites and flipping the spins on a fixed set of
sites. Relabelling the sites also preserves the law of the external fields. So the average
`ν(f) = E⟨f⟩` of a function of replicas is invariant under relabelling the sites; it is also
invariant under relabelling the replicas.

## Main definitions

* `TauCeti.SherringtonKirkpatrick.relabelDisorder e`: the disorder with its sites relabelled along a
  bijection `e`, as a measurable equivalence.
* `TauCeti.SherringtonKirkpatrick.replicaMean ξ κ f`: the average `ν(f) = E⟨f⟩` of a function
  `f` of replicas indexed by any finite type, under the product of copies of the Gibbs law and
  the disorder law, for a probability measure `κ`.

## Main results

* `TauCeti.SherringtonKirkpatrick.map_comp_multivariateGaussian_energyCovariance`: reading the
  energy field along a map of configurations that preserves overlaps, between two site sets of
  the same size, gives the energy field of the second site set.
* `TauCeti.SherringtonKirkpatrick.map_comp_equiv_multivariateGaussian_energyCovariance` and
  `TauCeti.SherringtonKirkpatrick.map_xor_multivariateGaussian_energyCovariance`: the cases of a
  relabelling of the sites and of a flip of the spins.
* `TauCeti.SherringtonKirkpatrick.measurePreserving_relabelDisorder`: relabelling the sites carries
  the law of the disorder on one site set to the law on the other.
* `TauCeti.SherringtonKirkpatrick.gibbsLaw_relabelDisorder` and
  `TauCeti.SherringtonKirkpatrick.partitionFunction_relabelDisorder`: the Gibbs law of the
  relabelled disorder is the relabelled Gibbs law, and the partition function is unchanged.
* `TauCeti.SherringtonKirkpatrick.replicaMean_comp_replica_embedding`: `ν(f)` depends only on the
  replicas that `f` reads, so it does not change when replicas are added.
* `TauCeti.SherringtonKirkpatrick.replicaMean_comp_replica_equiv` and
  `TauCeti.SherringtonKirkpatrick.replicaMean_comp_site_equiv`: `ν(f)` is invariant under
  relabelling the replicas and under relabelling the sites.

## References

* D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer Monographs in Mathematics, 2013,
  Section 1.1.
* M. Talagrand, *Mean Field Models for Spin Glasses. Volume I: Basic Examples*, Springer, 2011,
  Section 1.2.
-/

noncomputable section

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.SherringtonKirkpatrick

variable {ι ι' : Type*}

/-! ### Relabelling the sites of the disorder -/

/-- Relabelling the sites of the disorder along a bijection `e : ι ≃ ι'`: the energy field `H`
becomes `x ↦ H(x ∘ e)`, and the external field `h_i` becomes the field at the site `e i`. -/
def relabelDisorder (e : ι ≃ ι') : Disorder ι ≃ᵐ Disorder ι' :=
  ((MeasurableEquiv.toLp 2 _).symm.trans
    ((MeasurableEquiv.arrowCongr' (e.arrowCongr (.refl Bool)) (.refl ℝ)).trans
      (MeasurableEquiv.toLp 2 _))).prodCongr (MeasurableEquiv.arrowCongr' e (.refl ℝ))

@[simp]
theorem relabelDisorder_fst_apply (e : ι ≃ ι') (ω : Disorder ι) (x : ι' → Bool) :
    (relabelDisorder e ω).1 x = ω.1 (x ∘ e) :=
  (rfl)

@[simp]
theorem relabelDisorder_snd_apply (e : ι ≃ ι') (ω : Disorder ι) (i : ι') :
    (relabelDisorder e ω).2 i = ω.2 (e.symm i) :=
  (rfl)

@[simp]
theorem relabelDisorder_symm (e : ι ≃ ι') : (relabelDisorder e).symm = relabelDisorder e.symm :=
  (rfl)

variable [Fintype ι] [Fintype ι']

/-- Relabelling the sites relabels the exponent of the Gibbs weight. -/
@[simp]
theorem exponent_relabelDisorder (e : ι ≃ ι') (ω : Disorder ι) (x : ι' → Bool) :
    exponent (relabelDisorder e ω) x = exponent ω (x ∘ e) := by
  simp only [exponent_def, relabelDisorder_fst_apply, relabelDisorder_snd_apply, spin_comp]
  rw [← e.sum_comp]
  simp only [e.symm_apply_apply]

/-- Relabelling the sites carries the Gibbs law to its image under `x ↦ x ∘ e.symm`. -/
theorem gibbsLaw_relabelDisorder (e : ι ≃ ι') (ω : Disorder ι) :
    gibbsLaw (relabelDisorder e ω) = (gibbsLaw ω).map (· ∘ e.symm) := by
  have h : (fun x ↦ -exponent ω x) =
      (fun x ↦ -exponent (relabelDisorder e ω) x) ∘ e.arrowCongr (.refl Bool) := by
    funext x
    simp [Function.comp_def]
  rw [gibbsLaw_def, gibbsLaw_def, h]
  exact (map_gibbs_comp (e := e.arrowCongr (.refl Bool)) .of_discrete _ 1).symm

/-! ### Invariance of the law of the energy field -/

/-- A map of configurations that preserves overlaps, between two site sets of the same size,
preserves the covariance of the energy field. -/
theorem submatrix_energyCovariance (ξ : Mixture) {φ : (ι' → Bool) → ι → Bool}
    (hφ : ∀ x y, spinOverlap (φ x) (φ y) = spinOverlap x y)
    (hcard : Fintype.card ι = Fintype.card ι') :
    (energyCovariance ξ ι).submatrix φ φ = energyCovariance ξ ι' := by
  ext x y
  rw [Matrix.submatrix_apply, energyCovariance_apply, energyCovariance_apply, hφ, hcard]

variable [DecidableEq ι] [DecidableEq ι']

/-- **The law of the energy field is invariant under overlap-preserving maps.** If `H` is the
energy field on the sites `ι` and `φ` maps the configurations on `ι'` to those on `ι`, preserving
overlaps, with `ι` and `ι'` of the same size, then `x ↦ H(φ x)` is the energy field on `ι'`. -/
theorem map_comp_multivariateGaussian_energyCovariance (ξ : Mixture)
    {φ : (ι' → Bool) → ι → Bool} (hφ : ∀ x y, spinOverlap (φ x) (φ y) = spinOverlap x y)
    (hcard : Fintype.card ι = Fintype.card ι') :
    (multivariateGaussian 0 (energyCovariance ξ ι)).map (fun H ↦ WithLp.toLp 2 fun x ↦ H (φ x)) =
      multivariateGaussian 0 (energyCovariance ξ ι') := by
  rw [TauCeti.Probability.map_comp_multivariateGaussian 0 (posSemidef_energyCovariance ξ) φ,
    submatrix_energyCovariance ξ hφ hcard]
  simp only [PiLp.zero_apply, ← Pi.zero_def, WithLp.toLp_zero]

/-- **The law of the energy field does not depend on the labels of the sites**: for a bijection
`e : ι ≃ ι'`, reading the energy field on `ι` at `x ∘ e` gives the energy field on `ι'`. -/
theorem map_comp_equiv_multivariateGaussian_energyCovariance (ξ : Mixture) (e : ι ≃ ι') :
    (multivariateGaussian 0 (energyCovariance ξ ι)).map
        (fun H ↦ WithLp.toLp 2 fun x : ι' → Bool ↦ H (x ∘ e)) =
      multivariateGaussian 0 (energyCovariance ξ ι') :=
  map_comp_multivariateGaussian_energyCovariance ξ (spinOverlap_comp_equiv e)
    (Fintype.card_congr e)

/-- **The law of the energy field is invariant under spin flips**: flipping the spins at the
sites where `ε` is `true` does not change the law of the energy field. -/
theorem map_xor_multivariateGaussian_energyCovariance (ξ : Mixture) (ε : ι → Bool) :
    (multivariateGaussian 0 (energyCovariance ξ ι)).map
        (fun H ↦ WithLp.toLp 2 fun x ↦ H fun i ↦ xor (ε i) (x i)) =
      multivariateGaussian 0 (energyCovariance ξ ι) :=
  map_comp_multivariateGaussian_energyCovariance ξ (spinOverlap_xor ε) rfl

/-! ### Invariance of the partition function and of the law of the disorder -/

/-- **Relabelling the sites preserves the partition function.** -/
@[simp]
theorem partitionFunction_relabelDisorder (e : ι ≃ ι') (ω : Disorder ι) :
    partitionFunction (relabelDisorder e ω) = partitionFunction ω := by
  simp only [partitionFunction_def, exponent_relabelDisorder]
  exact (e.arrowCongr (.refl Bool)).symm.sum_comp fun x ↦ Real.exp (exponent ω x)

/-- **Relabelling the sites preserves the law of the disorder**: for a bijection `e : ι ≃ ι'`, the
relabelled disorder has the law of the disorder on `ι'`. -/
theorem measurePreserving_relabelDisorder (ξ : Mixture) (κ : Measure ℝ) (e : ι ≃ ι') :
    MeasurePreserving (relabelDisorder e) (disorderLaw ξ κ ι) (disorderLaw ξ κ ι') := by
  rw [disorderLaw_def, disorderLaw_def]
  have hH : MeasurePreserving
      (fun H : EuclideanSpace ℝ (ι → Bool) ↦ WithLp.toLp 2 fun x : ι' → Bool ↦ H (x ∘ e))
      (multivariateGaussian 0 (energyCovariance ξ ι))
      (multivariateGaussian 0 (energyCovariance ξ ι')) :=
    ⟨by fun_prop, map_comp_equiv_multivariateGaussian_energyCovariance ξ e⟩
  have hfields := measurePreserving_pi_comp_equiv (fun _ : ι ↦ κ) e.symm
  -- The laws of the external fields on `ι` and on `ι'` are images of each other, so if one is
  -- s-finite then so is the other.
  refine hH.prodMap_of_sfinite_imp hfields fun _ ↦ ?_
  rw [← (measurePreserving_pi_comp_equiv (fun _ : ι' ↦ κ) e).map_eq]
  infer_instance

/-! ### Averages of functions of replicas -/

variable {R R' F : Type*} [Fintype R] [Fintype R'] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The integral `ν(f)` of a function `f` of replicas indexed by `R`, with values in a normed
space: the mean of `f` under the product of copies of the Gibbs law, integrated over the disorder.
When `κ` is a probability measure, this is the average `ν(f) = E⟨f⟩`. It is `0` if the mean is not
integrable over the disorder, or if the normed space is not complete. -/
def replicaMean (ξ : Mixture) (κ : Measure ℝ) (f : (R → ι → Bool) → F) : F :=
  ∫ ω, ∫ s, f s ∂Measure.pi (fun _ : R ↦ gibbsLaw ω) ∂disorderLaw ξ κ ι

theorem replicaMean_def (ξ : Mixture) (κ : Measure ℝ) (f : (R → ι → Bool) → F) :
    replicaMean ξ κ f = ∫ ω, ∫ s, f s ∂Measure.pi (fun _ : R ↦ gibbsLaw ω) ∂disorderLaw ξ κ ι :=
  (rfl)

/-- **`ν(f)` depends only on the replicas that `f` reads.** Reading a function of the replicas `R`
along an injection `τ` of `R` into a larger set `R'` of replicas does not change its average. -/
theorem replicaMean_comp_replica_embedding (ξ : Mixture) (κ : Measure ℝ) (τ : R ↪ R')
    (f : (R → ι → Bool) → F) :
    replicaMean ξ κ (fun s : R' → ι → Bool ↦ f (s ∘ τ)) = replicaMean ξ κ f := by
  simp only [replicaMean_def]
  congr 1
  funext ω
  have hτ := measurePreserving_pi_comp_embedding (fun _ : R' ↦ gibbsLaw ω) τ
  rw [← hτ.map_eq, integral_map hτ.measurable.aemeasurable .of_discrete]
  simp only [Function.comp_def]

/-- **Relabelling the replicas does not change `ν(f)`.** -/
theorem replicaMean_comp_replica_equiv (ξ : Mixture) (κ : Measure ℝ) (τ : R ≃ R')
    (f : (R → ι → Bool) → F) :
    replicaMean ξ κ (fun s : R' → ι → Bool ↦ f (s ∘ τ)) = replicaMean ξ κ f :=
  replicaMean_comp_replica_embedding ξ κ τ.toEmbedding f

/-- **Relabelling the sites does not change `ν(f)`.** For a bijection `e : ι ≃ ι'`, the value of
`ν` for the model on `ι'` at the function that reads `f` on the configurations `x ∘ e` is the value
of `ν` for the model on `ι` at `f`. -/
theorem replicaMean_comp_site_equiv (ξ : Mixture) (κ : Measure ℝ) (e : ι ≃ ι')
    (f : (R → ι → Bool) → F) :
    replicaMean ξ κ (fun s : R → ι' → Bool ↦ f fun r ↦ s r ∘ e) = replicaMean ξ κ f := by
  rw [replicaMean_def, replicaMean_def, ← (measurePreserving_relabelDisorder ξ κ e).integral_comp']
  congr 1
  funext ω
  rw [gibbsLaw_relabelDisorder, ← Measure.pi_map_pi fun _ ↦ Measurable.of_discrete.aemeasurable,
    integral_map Measurable.of_discrete.aemeasurable .of_discrete]
  simp only [Function.comp_assoc, e.symm_comp_self, Function.comp_id]

end TauCeti.SherringtonKirkpatrick
