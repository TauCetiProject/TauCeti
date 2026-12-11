/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.VectorValued.UnitaryEigenbasis
public import TauCeti.NumberTheory.ModularForms.VectorValued.CuspVector
public import TauCeti.NumberTheory.ModularForms.VectorValued.CuspAutomorphy
public import Mathlib.Geometry.Manifold.Complex
public import TauCeti.NumberTheory.ModularForms.QExpansion.ScalarCuspExtension
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Cusp monodromy

This file reduces vector-valued cusp behavior to scalar limits in a unitary eigenbasis.
-/

namespace TauCetiRoadmap.VectorValuedModularFunctions

open UpperHalfPlane
open scoped Manifold InnerProductSpace MatrixGroups ContDiff

public noncomputable section

/-- Coordinates in an orthonormal eigenbasis transform by the corresponding
eigenvalue. -/
theorem orthonormal_eigenbasis_repr_map
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]
    (U : V ≃ₗᵢ[ℂ] V)
    (b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V)
    (μ : Fin (Module.finrank ℂ V) → ℂ)
    (heig : ∀ i, U (b i) = μ i • b i)
    (x : V) (i : Fin (Module.finrank ℂ V)) :
    b.repr (U x) i = μ i * b.repr x i := by
  classical
  rw [← b.sum_repr x]
  simp only [map_sum, map_smul, heig]
  simp [Pi.single_apply, mul_comm]


/-- Every orthonormal-basis coordinate of a vector-valued holomorphic map is
holomorphic. -/
theorem mdifferentiable_orthonormalBasis_repr
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]
    (b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V)
    (H : UpperHalfPlane → V)
    (hH : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) H)
    (i : Fin (Module.finrank ℂ V)) :
    MDiff (fun z => b.repr (H z) i) := by
  let f : UpperHalfPlane → ℂ := fun z => ⟪b i, H z⟫_ℂ
  have hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V →L[ℂ] ℂ)
      (fun _ : UpperHalfPlane => innerSL ℂ (b i)) := mdifferentiable_const
  have hf : MDiff f := hc.clm_apply hH
  simpa only [f, b.repr_apply_apply] using hf

/-- A norm bound for a vector-valued map bounds every coordinate in an
orthonormal basis. -/
theorem isBoundedAtImInfty_orthonormalBasis_repr
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]
    (b : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V)
    (H : UpperHalfPlane → V) (hH : IsBoundedAtImInfty H)
    (i : Fin (Module.finrank ℂ V)) :
    IsBoundedAtImInfty (fun z => b.repr (H z) i) := by
  rw [UpperHalfPlane.isBoundedAtImInfty_iff] at hH ⊢
  obtain ⟨M, A, hM⟩ := hH
  refine ⟨M, A, fun z hz => ?_⟩
  calc
    ‖b.repr (H z) i‖ = ‖⟪b i, H z⟫_ℂ‖ := by
      rw [b.repr_apply_apply]
    _ ≤ ‖b i‖ * ‖H z‖ := norm_inner_le_norm _ _
    _ = ‖H z‖ := by rw [b.orthonormal.1 i, one_mul]
    _ ≤ M := hM z hz


/-- A bounded holomorphic scalar with unit quasi-period has a finite cusp limit:
the trivial phase uses removable scalar descent, and every nontrivial phase
decays to zero. -/
theorem exists_tendsto_of_quasiperiodic_unit
    {h : ℝ} (hh : 0 < h) {u : ℂ} (hu : ‖u‖ = 1)
    {f : UpperHalfPlane → ℂ}
    (htrans : ∀ z, f (h +ᵥ z) = u * f z)
    (hfhol : MDiff f) (hfbdd : IsBoundedAtImInfty f) :
    ∃ L : ℂ, Filter.Tendsto f atImInfty (nhds L) := by
  obtain ⟨beta, hbeta0, hbeta1, hbetau⟩ := exists_unit_phase hu
  rcases hbeta0.eq_or_lt with rfl | hbetapos
  · have hu1 : u = 1 := by
      simpa using hbetau.symm
    have hftrans : ∀ z, f (h +ᵥ z) = f z := by
      intro z
      simpa [hu1] using htrans z
    have hfper : Function.Periodic (f.comp UpperHalfPlane.ofComplex) h := fun z => by
      rcases le_or_gt z.im 0 with hz | hz
      · simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_nonpos hz,
          UpperHalfPlane.ofComplex_apply_of_im_nonpos
            (by simpa using hz : (z + h).im ≤ 0)]
      · change f (UpperHalfPlane.ofComplex (z + h)) =
          f (UpperHalfPlane.ofComplex z)
        rw [← show h +ᵥ UpperHalfPlane.ofComplex z =
            UpperHalfPlane.ofComplex (z + h) by
          apply UpperHalfPlane.ext
          simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz,
            UpperHalfPlane.ofComplex_apply_of_im_pos
              (by simpa using hz : 0 < (z + h).im), add_comm]]
        exact hftrans (UpperHalfPlane.ofComplex z)
    obtain ⟨F, -, -, -, -, -, hlim, -⟩ :=
      TauCeti.NumberTheory.ModularForms.exists_scalarCuspExtension
        hh hfper hfhol hfbdd
    exact ⟨F 0, hlim⟩
  · refine ⟨0, tendsto_zero_of_quasiperiodic_phase hh hbetapos hbeta1 ?_
      hfhol hfbdd⟩
    intro z
    simpa only [hbetau] using htrans z

/-- A bounded holomorphic vector-valued map with unitary monodromy under a
positive translation has a finite vector limit at the cusp. -/
theorem exists_tendsto_of_unitary_quasiperiodic
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]
    (U : V ≃ₗᵢ[ℂ] V) {h : ℝ} (hh : 0 < h)
    {H : UpperHalfPlane → V}
    (htrans : ∀ z, H (h +ᵥ z) = U (H z))
    (hHhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) H)
    (hHbdd : IsBoundedAtImInfty H) :
    ∃ v : V, Filter.Tendsto H atImInfty (nhds v) := by
  classical
  obtain ⟨b, μ, hμ, heig⟩ := exists_orthonormal_eigenbasis_of_linearIsometryEquiv U
  have hcoord : ∀ i, ∃ L : ℂ,
      Filter.Tendsto (fun z ↦ b.repr (H z) i) atImInfty (nhds L) := by
    intro i
    apply exists_tendsto_of_quasiperiodic_unit hh (hμ i)
    · intro z
      rw [htrans, orthonormal_eigenbasis_repr_map U b μ heig]
    · exact mdifferentiable_orthonormalBasis_repr b H hHhol i
    · exact isBoundedAtImInfty_orthonormalBasis_repr b H hHbdd i
  choose L hL using hcoord
  let v : V := ∑ i, L i • b i
  refine ⟨v, tendsto_of_tendsto_basis_repr b.toBasis ?_⟩
  intro i
  have hvBasis : b.toBasis.repr v i = L i := by
    have hall := congrArg (fun c => c i) (b.toBasis.repr_sum_self L)
    simpa only [v, b.coe_toBasis] using hall
  have hv : b.repr v i = L i := by
    rw [← b.coe_toBasis_repr_apply]
    exact hvBasis
  simpa only [b.coe_toBasis_repr_apply, hv] using hL i

/-- Every effective cusp can be represented by an integral scaling in which a
bounded holomorphic automorphic vector map has a genuine vector cusp limit. -/
theorem exists_integral_scaled_cusp_vector_limit
    {G : Subgroup SL(2, ℤ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]
    (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (F : UpperHalfPlane → V)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) F)
    (haut : ∀ γ : G, ∀ τ, F ((γ : SL(2, ℤ)) • τ) = ρ γ (F τ))
    (hbdd : ∀ g : SL(2, ℤ), ∃ C, ∀ᶠ z in atImInfty, ‖F (g • z)‖ ≤ C)
    (D : (effectiveGroup G).CuspDatum) :
    ∃ g : SL(2, ℤ), ∃ E : (effectiveGroup G).CuspDatum,
      E.cusp = D.cusp ∧ E.cuspOrbit = D.cuspOrbit ∧
      E.scaling = sl2zToPSL2R g ∧
      ∃ v : V, Filter.Tendsto (fun z => F (E.scaling⁻¹ • z)) atImInfty (nhds v) := by
  obtain ⟨g, E, hEc, hEo, hEs⟩ := exists_integral_scaling_cuspDatum D
  refine ⟨g, E, hEc, hEo, hEs, ?_⟩
  apply exists_tendsto_of_unitary_quasiperiodic
      (ρ (effectiveLift E.generator)) E.width_pos
  · exact cusp_scaled_translation_automorphy ρ F haut E
  · exact hhol.comp <|
      (contMDiff_const_smul (I := 𝓘(ℂ, ℂ)) (n := ∞) E.scaling⁻¹).mdifferentiable
        (by simp)
  · exact isBoundedAtImInfty_inv_integral_scaling hbdd E g hEs

/-- The invariant norm has the native scaling-coordinate limit required by the
actual compactification at every effective cusp orbit. -/
theorem exists_norm_limit_at_effective_cusp
    {G : Subgroup SL(2, ℤ)}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]
    (ρ : G →* (V ≃ₗᵢ[ℂ] V)) (F : UpperHalfPlane → V)
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) F)
    (haut : ∀ γ : G, ∀ τ, F ((γ : SL(2, ℤ)) • τ) = ρ γ (F τ))
    (hbdd : ∀ g : SL(2, ℤ), ∃ C, ∀ᶠ z in atImInfty, ‖F (g • z)‖ ≤ C)
    (C : (effectiveGroup G).CuspOrbit) :
    ∃ D : (effectiveGroup G).CuspDatum, ∃ v : V, D.cuspOrbit = C ∧
      Filter.Tendsto (fun z => F (D.scaling⁻¹ • z)) atImInfty (nhds v) ∧
      Filter.Tendsto (fun z => ‖F z‖)
        (Filter.comap (fun z : UpperHalfPlane => (D.scaling • z).im) Filter.atTop)
        (nhds ‖v‖) := by
  obtain ⟨g, E, -, hEo, -, v, hv⟩ :=
    exists_integral_scaled_cusp_vector_limit ρ F hhol haut hbdd C.cuspDatum
  refine ⟨E, v, hEo.trans C.cuspOrbit_cuspDatum, hv, ?_⟩
  have hnorm := (continuous_norm.tendsto v).comp hv
  have hsc : Filter.Tendsto (fun z : UpperHalfPlane => E.scaling • z)
      (Filter.comap (fun z : UpperHalfPlane => (E.scaling • z).im) Filter.atTop)
      atImInfty := by
    rw [atImInfty, Filter.tendsto_comap_iff]
    have ht : Filter.Tendsto (fun z : UpperHalfPlane => (E.scaling • z).im)
        (Filter.comap (fun z : UpperHalfPlane => (E.scaling • z).im) Filter.atTop) Filter.atTop :=
      Filter.tendsto_comap
    convert ht using 1
    funext z
    exact UpperHalfPlane.coe_im _
  have hc := hnorm.comp hsc
  convert hc using 1
  funext z
  simp [Function.comp_def]

/-- If the compactified norm maximum occurs at a cusp, the corresponding
unitary-periodic vector map is already constant. -/
theorem eq_const_of_cusp_limit_max
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (U : V ≃ₗᵢ[ℂ] V) {h : ℝ} (hh : 0 < h)
    (H : UpperHalfPlane → V)
    (htrans : ∀ z, H (h +ᵥ z) = U (H z))
    (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, V) H)
    (v : V) (hlim : Filter.Tendsto H atImInfty (nhds v))
    (hmax : ∀ z, ‖H z‖ ≤ ‖v‖) :
    ∀ z, H z = v := by
  have hshift : Filter.Tendsto (fun z : UpperHalfPlane => h +ᵥ z)
      atImInfty atImInfty := by
    rw [atImInfty, Filter.tendsto_comap_iff]
    simpa [Function.comp_def, UpperHalfPlane.coe_vadd] using
      (Filter.tendsto_comap : Filter.Tendsto
        (fun z : UpperHalfPlane => (z : ℂ).im) atImInfty Filter.atTop)
  have hlimShift := hlim.comp hshift
  have hlimU := (U.continuous.tendsto v).comp hlim
  have hlimU' : Filter.Tendsto (fun z => U (H z)) atImInfty (nhds v) :=
    hlimShift.congr' (Filter.Eventually.of_forall htrans)
  have hUv : U v = v := tendsto_nhds_unique hlimU hlimU'
  let φ : UpperHalfPlane → ℂ := fun z => ⟪v, H z⟫_ℂ
  have hφtrans : ∀ z, φ (h +ᵥ z) = φ z := by
    intro z
    simp only [φ, htrans]
    calc
      ⟪v, U (H z)⟫_ℂ = ⟪U v, U (H z)⟫_ℂ :=
        congrArg (fun w => ⟪w, U (H z)⟫_ℂ) hUv.symm
      _ = ⟪v, H z⟫_ℂ := U.inner_map_map v (H z)
  have hφper : Function.Periodic (φ.comp UpperHalfPlane.ofComplex) h := fun z => by
    rcases le_or_gt z.im 0 with hz | hz
    · simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_nonpos hz,
        UpperHalfPlane.ofComplex_apply_of_im_nonpos
          (by simpa using hz : (z + h).im ≤ 0)]
    · change φ (UpperHalfPlane.ofComplex (z + h)) = φ (UpperHalfPlane.ofComplex z)
      rw [← show h +ᵥ UpperHalfPlane.ofComplex z =
          UpperHalfPlane.ofComplex (z + h) by
        apply UpperHalfPlane.ext
        simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz,
          UpperHalfPlane.ofComplex_apply_of_im_pos
            (by simpa using hz : 0 < (z + h).im), add_comm]]
      exact hφtrans (UpperHalfPlane.ofComplex z)
  have hφhol : MDiff φ := by
    exact (mdifferentiable_const (c := innerSL ℂ v)).clm_apply hhol
  have hφbdd : IsBoundedAtImInfty φ := by
    rw [UpperHalfPlane.isBoundedAtImInfty_iff]
    refine ⟨‖v‖ * ‖v‖, 0, fun z _ => ?_⟩
    exact (norm_inner_le_norm v (H z)).trans
      (mul_le_mul_of_nonneg_left (hmax z) (norm_nonneg v))
  have hφlim : Filter.Tendsto φ atImInfty (nhds ⟪v, v⟫_ℂ) := by
    exact ((innerSL ℂ v).continuous.tendsto v).comp hlim
  obtain ⟨Φ, -, hΦdiff, -, hΦeq, -, hΦlim, -⟩ :=
    TauCeti.NumberTheory.ModularForms.exists_scalarCuspExtension
      hh hφper hφhol hφbdd
  have hΦ0 : Φ 0 = ⟪v, v⟫_ℂ :=
    tendsto_nhds_unique hΦlim hφlim
  have hΦmax : IsMaxOn (fun q : ℂ => ‖Φ q‖) (Metric.ball 0 1) 0 := by
    intro q hq
    change ‖Φ q‖ ≤ ‖Φ 0‖
    by_cases hq0 : q = 0
    · subst q
      exact le_rfl
    · have hqnorm : ‖q‖ < 1 := by
        simpa only [Metric.mem_ball, dist_zero_right] using hq
      let τ : UpperHalfPlane :=
        ⟨Function.Periodic.invQParam h q,
          Function.Periodic.im_invQParam_pos_of_norm_lt_one hh hqnorm hq0⟩
      have hqτ : Function.Periodic.qParam h (τ : ℂ) = q :=
        Function.Periodic.qParam_right_inv hh.ne' hq0
      have hΦq : Φ q = φ τ := by
        rw [← hqτ]
        exact hΦeq τ
      rw [hΦq, hΦ0]
      calc
        ‖φ τ‖ = ‖⟪v, H τ⟫_ℂ‖ := rfl
        _ ≤ ‖v‖ * ‖H τ‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_left (hmax τ) (norm_nonneg v)
        _ = ‖⟪v, v⟫_ℂ‖ := by
          rw [inner_self_eq_norm_sq_to_K]
          simp [pow_two]
  have hzero : (0 : ℂ) ∈ Metric.ball 0 1 := by
    norm_num [Metric.mem_ball]
  have hΦconst := Complex.eq_const_of_exists_max hΦdiff hzero hΦmax
  intro z
  have hqmem : Function.Periodic.qParam h (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using
      Function.Periodic.norm_qParam_lt_one hh z.im_pos
  have hinner : ⟪v, H z⟫_ℂ = ⟪v, v⟫_ℂ := by
    calc
      ⟪v, H z⟫_ℂ = φ z := rfl
      _ = Φ (Function.Periodic.qParam h (z : ℂ)) := (hΦeq z).symm
      _ = Φ 0 := hΦconst hqmem
      _ = ⟪v, v⟫_ℂ := hΦ0
  apply eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℂ) (hmax z)
  rw [← inner_conj_symm, starRingEnd_apply, RCLike.star_def,
    RCLike.conj_re, hinner]
  exact inner_self_eq_norm_sq v

end

end TauCetiRoadmap.VectorValuedModularFunctions
