/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.NormalOperator
public import TauCeti.NumberTheory.ModularForms.QExpansion.Quasiperiodic
public import TauCeti.NumberTheory.ModularForms.VectorValued.Cusp.Automorphy
public import TauCeti.Analysis.Complex.Fuchsian.Cusp.Extension
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Eigenspace.Split
import TauCeti.LinearAlgebra.Basis.Diagonal
import TauCeti.Analysis.Complex.UpperHalfPlane.Growth

/-!
# Cusp monodromy

Bounded holomorphic maps into finite-dimensional complex normed spaces with semisimple
translation monodromy have vector limits at infinity.
Integral cusp data supply vector and norm limits for the compactified quotient.
A holomorphic map with unitary monodromy under a nonzero translation, whose norm is bounded
everywhere by the norm of its cusp limit, is constant.
-/

namespace TauCeti.UpperHalfPlane

open _root_.UpperHalfPlane TauCeti.Subgroup.CuspDatum
open scoped Manifold InnerProductSpace MatrixGroups ContDiff

public noncomputable section

/-- A bounded holomorphic vector-valued map with semisimple monodromy under a
nonzero translation has a finite vector limit at the cusp. -/
theorem exists_tendsto_of_semisimple_quasiperiodic
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V) (hT : Module.End.IsSemisimple T) {h : ℝ} (hh₀ : h ≠ 0)
    {H : UpperHalfPlane → V}
    (htrans : ∀ z, H (h +ᵥ z) = T (H z))
    (hHhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) H)
    (hHbdd : IsBoundedAtImInfty H) :
    ∃ v : V, Filter.Tendsto H atImInfty (nhds v) := by
  classical
  obtain ⟨b, μ, heig⟩ := Module.End.exists_basis_apply_eq_smul hT.iSup_eigenspace_eq_top
  let c (i : Fin (Module.finrank ℂ V)) : V →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj i).comp b.equivFunL.toContinuousLinearMap
  have hcoord : ∀ i, ∃ L : ℂ,
      Filter.Tendsto (fun z ↦ c i (H z)) atImInfty (nhds L) := by
    intro i
    apply exists_tendsto_of_quasiperiodic (u := μ i) hh₀
    · intro z
      simpa [c, Module.Basis.equivFunL_apply, htrans] using
        b.repr_apply_eq_mul_of_apply_eq_smul b heig (H z) i
    · exact (mdifferentiable_const (c := c i)).clm_apply hHhol
    · exact ((c i).isBigO_comp H atImInfty).trans hHbdd
  choose L hL using hcoord
  refine ⟨b.equivFunL.symm L, ?_⟩
  apply b.equivFunL.toHomeomorph.isInducing.tendsto_nhds_iff.2
  apply tendsto_pi_nhds.2
  intro i
  have hi : b.repr (b.equivFunL.symm L) i = L i := by
    simpa using congrFun (b.equivFunL.apply_symm_apply L) i
  simpa [c, hi] using hL i

/-- A cusp datum for an integral modular subgroup has an integral scaling with the same cusp
and cusp orbit in which a bounded holomorphic automorphic vector map with unitary multiplier
has a finite limit. -/
theorem exists_integral_cuspDatum_tendsto_inv_smul
    {G : Subgroup SL(2, ℤ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]
    (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (F : UpperHalfPlane → V)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) F)
    (haut : ∀ γ : G, ∀ τ, F ((γ : SL(2, ℤ)) • τ) = ρ γ (F τ))
    (hbdd : ∀ g : SL(2, ℤ), ∃ C, ∀ᶠ z in atImInfty, ‖F (g • z)‖ ≤ C)
    (D : (G.map sl2zToPSL2R).CuspDatum) :
    ∃ g : SL(2, ℤ), ∃ E : (G.map sl2zToPSL2R).CuspDatum,
      E.cusp = D.cusp ∧ E.cuspOrbit = D.cuspOrbit ∧
      E.scaling = sl2zToPSL2R g ∧
      ∃ v : V, Filter.Tendsto (fun z => F (E.scaling⁻¹ • z)) atImInfty (nhds v) := by
  obtain ⟨g, E, hEc, hEo, hEs⟩ := TauCeti.Subgroup.CuspDatum.exists_integral_scaling D
  refine ⟨g, E, hEc, hEo, hEs, ?_⟩
  obtain ⟨γ, hγ⟩ := sl2zToPSL2R.subgroupMap_surjective G E.generator
  have hγval := congrArg Subtype.val hγ
  apply exists_tendsto_of_semisimple_quasiperiodic (ρ γ).toLinearMap
    (Module.End.isFinitelySemisimple_iff_isSemisimple.mp
      (ρ γ).toLinearMap.isFinitelySemisimple_of_isStarNormal) E.width_pos.ne'
  · exact TauCeti.Subgroup.CuspDatum.apply_inv_smul_width_vadd E γ hγval (fun γ ↦ ρ γ) F (haut γ)
  · exact TauCeti.Subgroup.CuspDatum.mdifferentiable_inv_smul E F hhol
  · exact TauCeti.Subgroup.CuspDatum.isBoundedAtImInfty_inv_smul hbdd E g hEs

/-- Let `F : ℍ → V` be holomorphic, automorphic of weight zero under `G` with unitary multiplier
`ρ`, and bounded near every cusp. Each cusp orbit has a cusp datum `D` and a `v : V` with
`F (D.scaling⁻¹ • z) → v` at `i∞` and `‖F z‖ → ‖v‖` as `(D.scaling • z).im → ∞`. -/
theorem exists_cuspDatum_tendsto_inv_smul_and_norm
    {G : Subgroup SL(2, ℤ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]
    (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (F : UpperHalfPlane → V)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) F)
    (haut : ∀ γ : G, ∀ τ, F ((γ : SL(2, ℤ)) • τ) = ρ γ (F τ))
    (hbdd : ∀ g : SL(2, ℤ), ∃ C, ∀ᶠ z in atImInfty, ‖F (g • z)‖ ≤ C)
    (C : (G.map sl2zToPSL2R).CuspOrbit) :
    ∃ D : (G.map sl2zToPSL2R).CuspDatum, ∃ v : V, D.cuspOrbit = C ∧
      Filter.Tendsto (fun z => F (D.scaling⁻¹ • z)) atImInfty (nhds v) ∧
      Filter.Tendsto (fun z => ‖F z‖)
        (Filter.comap (fun z : UpperHalfPlane => (D.scaling • z).im) Filter.atTop)
        (nhds ‖v‖) := by
  obtain ⟨g, E, -, hEo, -, v, hv⟩ :=
    exists_integral_cuspDatum_tendsto_inv_smul ρ F hhol haut hbdd C.cuspDatum
  refine ⟨E, v, hEo.trans C.cuspOrbit_cuspDatum, hv, ?_⟩
  have hnorm := (continuous_norm.tendsto v).comp hv
  have hsc : Filter.Tendsto (fun z : UpperHalfPlane => E.scaling • z)
      (Filter.comap (fun z : UpperHalfPlane => (E.scaling • z).im) Filter.atTop)
      atImInfty := Filter.tendsto_comap_iff.2 Filter.tendsto_comap
  simpa only [Function.comp_def, inv_smul_smul] using hnorm.comp hsc

/-- A holomorphic map with unitary monodromy under a nonzero translation, a finite cusp limit,
and norm bounded everywhere by the norm of that limit is constant. -/
theorem eq_const_of_cusp_limit_max
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (U : V ≃ₗᵢ[ℂ] V) {h : ℝ} (hh : h ≠ 0)
    (H : UpperHalfPlane → V)
    (htrans : ∀ z, H (h +ᵥ z) = U (H z))
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) H)
    (v : V) (hlim : Filter.Tendsto H atImInfty (nhds v))
    (hmax : ∀ z, ‖H z‖ ≤ ‖v‖) :
    ∀ z, H z = v := by
  have hUv : U v = v := map_eq_of_translation_tendsto U U.continuous.continuousAt htrans hlim
  let φ : UpperHalfPlane → ℂ := fun z => ⟪v, H z⟫_ℂ
  have hφtrans : ∀ z, φ (h +ᵥ z) = φ z := by
    intro z
    simp only [φ, htrans]
    conv_lhs => rw [← hUv]
    exact U.inner_map_map v (H z)
  have hinner : ∀ z, ⟪v, H z⟫_ℂ = ⟪v, v⟫_ℂ :=
    eq_of_periodic_norm_le_cusp_limit hh (UpperHalfPlane.periodic_comp_ofComplex hφtrans)
      ((mdifferentiable_const (c := innerSL ℂ v)).clm_apply hhol)
      (((innerSL ℂ v).continuous.tendsto v).comp hlim) fun z ↦ by
        calc
          ‖⟪v, H z⟫_ℂ‖ ≤ ‖v‖ * ‖H z‖ := norm_inner_le_norm _ _
          _ ≤ ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_left (hmax z) (norm_nonneg v)
          _ = ‖⟪v, v⟫_ℂ‖ := by
            rw [inner_self_eq_norm_sq_to_K]
            simp [pow_two]
  intro z
  apply eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℂ) (hmax z)
  rw [inner_re_symm, hinner z]
  exact inner_self_eq_norm_sq v

end

end TauCeti.UpperHalfPlane
