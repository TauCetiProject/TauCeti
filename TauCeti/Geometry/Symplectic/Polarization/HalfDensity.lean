/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.HalfDensity
public import TauCeti.Geometry.Symplectic.Polarization.Cotangent

/-!
# Half-densities of the vertical polarization of a cotangent bundle

Let `π : T*M → M` be the cotangent bundle of a manifold `M` modelled on a finite-dimensional space
and `P = ker dπ` its vertical polarization. The half-density correction of geometric quantization
uses half-densities transverse to `P`, that is, on the quotients `T_z(T*M) / P_z`. The differential
of `π` identifies this quotient with `T_{π z} M`, so the line of transverse half-densities at `z` is
canonically the fibre at `z` of the pullback `π *ᵖ |Λ|^{1/2}` of the half-density bundle of `M`
(`TauCeti.CotangentBundle.transverseHalfDensityEquiv`). In formulas, a transverse half-density `μ`
is evaluated on the classes of tangent vectors `wᵢ` of `T*M` as the corresponding half-density of
`M` on the vectors `dπ wᵢ`.

Under this identification the polarized transverse half-densities, those covariantly constant along
`P`, are the half-densities of `M`: for `n ≠ 0`, a `Cⁿ` transverse half-density is polarized exactly
when it is the pullback of a `Cⁿ` half-density on `M`
(`CovariantDerivative.isPolarizedSection_transverseHalfDensityEquiv_iff`). Covariant constancy
is taken for the pullback of a connection on the half-density bundle of `M`; along `P` the choice
does not matter.

## References

* W. Graham, D. A. Vogan, Jr.,
  [*Geometric quantization for nilpotent coadjoint orbits*](https://math.mit.edu/~dav/quant.pdf),
  Definition 5.5 and equation (5.7).
* N. M. J. Woodhouse, *Geometric Quantization*, second edition, Oxford, 1992.
-/

public section

noncomputable section

open Bundle Module
open scoped ContDiff Manifold

namespace TauCeti.CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Transverse

variable [IsManifold I 1 M]

/-- **Transverse half-densities of the vertical polarization.** The half-densities on the quotient
of `T_z(T*M)` by the vertical space `ker dπ_z` are the half-densities on the tangent space of `M` at
the base point of `z`, by transport along the isomorphism `T_z(T*M) / ker dπ_z ≃ T_{π z} M` induced
by the differential of the projection `π`. -/
def transverseHalfDensityEquiv (z : CotangentBundle I M) :
    HalfDensity (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z ⧸
        (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
          (TotalSpace.proj : CotangentBundle I M → M) z).ker) (finrank ℝ E) ≃ₗ[ℝ]
      HalfDensityBundle I M z.proj :=
  LinearEquiv.mapCharDensity (LinearMap.quotKerEquivOfSurjective
    (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
      (TotalSpace.proj : CotangentBundle I M → M) z).toLinearMap (Bundle.mfderiv_proj_surjective z))

/-- The half-density of `M` corresponding to a transverse half-density `μ` takes on the projections
`dπ wᵢ` of tangent vectors of `T*M` the value of `μ` on their classes. -/
@[simp]
theorem transverseHalfDensityEquiv_apply_mfderiv (z : CotangentBundle I M)
    (μ : HalfDensity (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z ⧸
      (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
        (TotalSpace.proj : CotangentBundle I M → M) z).ker) (finrank ℝ E))
    (w : Fin (finrank ℝ E) → TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    transverseHalfDensityEquiv z μ (fun i ↦ mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
        (TotalSpace.proj : CotangentBundle I M → M) z (w i)) =
      μ (fun i ↦ Submodule.Quotient.mk (w i)) := by
  rw [transverseHalfDensityEquiv, LinearEquiv.mapCharDensity_apply]
  exact congrArg μ (funext fun i ↦ LinearMap.quotKerEquivOfSurjective_symm_apply
    (f := (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
      (TotalSpace.proj : CotangentBundle I M → M) z).toLinearMap)
    (Bundle.mfderiv_proj_surjective z) (w i))

/-- The transverse half-density corresponding to a half-density `ν` of `M` is evaluated on the
classes of tangent vectors `wᵢ` of `T*M` as `ν` on their projections `dπ wᵢ`. -/
@[simp]
theorem transverseHalfDensityEquiv_symm_apply_mk (z : CotangentBundle I M)
    (ν : HalfDensityBundle I M z.proj)
    (w : Fin (finrank ℝ E) → TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z) :
    (transverseHalfDensityEquiv z).symm ν (fun i ↦ Submodule.Quotient.mk (w i)) =
      ν (fun i ↦ mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
        (TotalSpace.proj : CotangentBundle I M → M) z (w i)) := by
  rw [← transverseHalfDensityEquiv_apply_mfderiv, LinearEquiv.apply_symm_apply]

end Transverse

end TauCeti.CotangentBundle

namespace CovariantDerivative

open TauCeti TauCeti.CotangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Polarized transverse half-densities are half-densities on the base.** Let `∇` be a connection
on the half-density bundle of `M` and `n ≠ 0`. A field `τ` of half-densities on the quotients of the
tangent spaces of `T*M` by the vertical polarization, of class `Cⁿ` as a section of the pullback of
the half-density bundle of `M`, is polarized for the pullback of `∇` exactly when it is the pullback
of a `Cⁿ` half-density `ν` on `M`. -/
theorem isPolarizedSection_transverseHalfDensityEquiv_iff
    (cov : CovariantDerivative I ℝ (HalfDensityBundle I M)) {n : ℕ∞ω} (hn : n ≠ 0)
    {τ : ∀ z : CotangentBundle I M, HalfDensity (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) z ⧸
      (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
        (TotalSpace.proj : CotangentBundle I M → M) z).ker) (finrank ℝ E)}
    (hτ : ContMDiff (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (I.prod 𝓘(ℝ)) n
      (fun z : CotangentBundle I M ↦
        TotalSpace.mk' ℝ (E := HalfDensityBundle I M) z.proj
          (transverseHalfDensityEquiv z (τ z)))) :
    (cov.pullback (J := I.prod 𝓘(ℝ, E →L[ℝ] ℝ))
        (⟨TotalSpace.proj, FiberBundle.continuous_proj _ _⟩ :
          C(CotangentBundle I M, M))).IsPolarizedSection
        (fun z ↦ (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) I
          (TotalSpace.proj : CotangentBundle I M → M) z).ker)
        (fun z ↦ transverseHalfDensityEquiv z (τ z)) ↔
      ∃ ν : ∀ x, HalfDensityBundle I M x,
        ContMDiff I (I.prod 𝓘(ℝ)) n (fun x ↦ TotalSpace.mk' ℝ x (ν x)) ∧
          ∀ z : CotangentBundle I M, τ z = (transverseHalfDensityEquiv z).symm (ν z.proj) :=
  haveI := FiniteDimensional.completeSpace ℝ E
  (cov.isPolarizedSection_pullback_iff_exists_contMDiff hn hτ).trans <|
    exists_congr fun ν ↦ and_congr_right fun _ ↦
      funext_iff.trans (forall_congr' fun z ↦
        ((transverseHalfDensityEquiv z).eq_symm_apply (x := ν z.proj) (y := τ z)).symm)

end CovariantDerivative
