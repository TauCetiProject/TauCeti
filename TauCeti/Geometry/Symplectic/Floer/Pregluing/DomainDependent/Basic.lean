/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Linearization
import TauCeti.Analysis.Fredholm.Criteria
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Analysis.Sobolev.Strip.Glued.Index
import TauCeti.Analysis.Sobolev.Strip.Glued.Kernel
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# Linear gluing of cylinders with domain-dependent Floer data

Let `(V, ω)` be a symplectic vector space, `J_t` a family of endomorphisms and `H_t` a
Hamiltonian, both of period one in `t`, and let `x` be a one-periodic orbit of `X_{H_t}`. Let `u`
and `v` be maps of the cylinder converging to `x` at `+∞` and at `-∞` respectively, and let
`w_R` (`TauCeti.Floer.preglue`) be the pre-glued map, `u(s + R, t)` for `s ≤ -1` and
`v(s - R, t)` for `s ≥ 1`. Many of the cylinders that break in the one-dimensional moduli spaces
of Floer theory carry domain-dependent data rather than the cylindrical datum `K = H_t dt`: a
continuation cylinder from `H₋` to `H₊`, or the pair of pants capped at one input by a PSS plane,
read on the cylinder (`TauCeti.Floer.cappedCylinderComponent`). Such data `(J', K_s, K_t)` depend
on `(s, t)`, and are cylindrical only near the ends of the cylinder. This file proves the linear
gluing theorems when `u` and `v` carry data `(J_u, K_s^u, K_t^u)` and `(J_v, K_s^v, K_t^v)` which
are the cylindrical data `(J_t, 0, H_t)` near the glued ends: for `s` large along `u` and for `-s`
large along `v`. Along `w_R` the data `(J_R, K_s^R, K_t^R)` are those of `u` translated by `R` on
`s < 0` and those of `v` translated by `-R` on `s ≥ 0`, for every large `R`. The theorems for the
cylindrical datum `K = H_t dt` are the case of constant data.

The linearized operator `D_{w_R}` along `w_R`, realized from `W^{1,q}(ℝ × S¹, V)` to
`L^q(ℝ × S¹, V)`, is within any `ε > 0` in operator norm of the operator of the glued coefficient
field `TauCeti.gluedCoeff` of the operators `D_u` and `D_v`, for every large `R`
(`TauCeti.SymplecticForm.eventually_norm_floerSobolevOperator_preglue_sub_le_of_eventually_eq`, in
`TauCeti.Geometry.Symplectic.Floer.Pregluing.Linearization`). On the ends the coefficient fields of
`D_u` and `D_v` converge to that of the stationary cylinder over `x`, since there the data are
cylindrical.

* **Uniformly bounded right inverses.** Stabilize `D_u` and `D_v` by maps `ιᵢ : Sᵢ → L^q` whose
  sections vanish for `s > T` and for `s < -T` respectively, so that `(ξ, σ) ↦ D_u ξ + ι₁ σ` and
  `(ξ, σ) ↦ D_v ξ + ι₂ σ` have bounded linear right inverses `Q₁` and `Q₂`. The linear gluing
  estimate
  `TauCeti.StripSobolev.exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff` gives
  the stabilized operators of the glued coefficient fields right inverses of norm at most
  `4 (‖Q₁‖ + ‖Q₂‖)`, and since the stabilized operator
  `A'_R (ξ, σ₁, σ₂) = D_{w_R} ξ + j_R (σ₁, σ₂)`, with the stabilizers translated to the two ends of
  the neck, is close to them in operator norm, a Neumann series turns these into right inverses of
  `A'_R` of norm at most `8 (‖Q₁‖ + ‖Q₂‖)`, for every large `R`
  (`eventually_exists_rightInverse_coprod_floerSobolevOperator_preglue_of_eventually_eq`). With
  zero stabilizers, if `D_u` and `D_v` have bounded linear right inverses `Q_u` and `Q_v`, then
  `D_{w_R}` has right inverses of norm at most `8 (‖Q_u‖ + ‖Q_v‖)`
  (`eventually_exists_rightInverse_floerSobolevOperator_preglue_of_eventually_eq`) and is onto
  (`eventually_surjective_floerSobolevOperator_preglue_of_eventually_eq`). For the datum
  `K = H_t dt` these are `eventually_exists_rightInverse_coprod_floerSobolevOperator_preglue`,
  `eventually_exists_rightInverse_floerSobolevOperator_preglue` and
  `eventually_surjective_floerSobolevOperator_preglue`. This holds on `W^{1,q}` for every exponent
  `1 ≤ q`. A right inverse of the linearization along the approximate solution `w_R`, bounded
  independently of `R`, is the linear estimate on which the gluing of regular broken trajectories
  rests; the Newton iteration uses it for `q > 2`, where the elements of `W^{1,q}` are continuous
  (`TauCeti.CylinderSobolev.continuousValue`) and the quadratic estimate holds.
* **Additivity of the index.** On `W^{1,q}`, for every finite exponent `1 ≤ q`: if `D_u` and
  `D_v` are Fredholm, then for every large `R` so is `D_{w_R}`, and
  `ind D_{w_R} = ind D_u + ind D_v`
  (`eventually_isFredholm_and_index_floerSobolevOperator_preglue_of_eventually_eq`, and
  `eventually_isFredholm_and_index_floerSobolevOperator_preglue` for the datum `K = H_t dt`). The
  operators of the glued coefficient fields have this index for long necks, and so does every
  operator within a fixed distance of them, independent of `R`
  (`exists_pos_exists_forall_ge_isFredholm_and_index_eq_of_norm_sub_jetOperator_gluedCoeff_le`, in
  the namespace `TauCeti.StripSobolev`); `D_{w_R}` is eventually that close. Here `D_u` and
  `D_v` need not be onto, and `u` and `v` need not solve the Floer equation. When `D_u` and `D_v`
  have bounded right inverses and finite-dimensional kernels, as along regular trajectories, then
  for every large `R` the operator `D_{w_R}` is onto and its kernel, the space the solutions glued
  near `w_R` are modelled on, has dimension `dim ker D_u + dim ker D_v`
  (`eventually_finiteDimensional_and_finrank_ker_floerSobolevOperator_preglue_of_eventually_eq`,
  and `eventually_finiteDimensional_and_finrank_ker_floerSobolevOperator_preglue` for the datum
  `K = H_t dt`). For `q > 2` this is the kernel over which the Newton iteration parametrizes the
  glued solutions.
* **The kernel itself.** On `W^{1,q}`, for every finite exponent `1 ≤ q`, suppose moreover that
  the stabilized operators of `D_u` and `D_v` have finite-dimensional kernels `E₁` and `E₂`; for
  regular pieces the stabilizers can be the zero maps on the zero space (`Sᵢ = Unit`), and `Eᵢ` is
  then a copy of the kernel of `D_u` or `D_v`. For every large `R` the kernel of `A'_R` is a copy
  of `E₁ × E₂`: the gluing map `TauCeti.StripSobolev.gluingKerMap` of the glued coefficient field,
  followed by the projection `ξ ↦ ξ - Q' (A'_R ξ)` along the range of a right inverse `Q'` of
  `A'_R`, is a linear bijection from `E₁ × E₂` onto the kernel of `A'_R`, for all right inverses of
  norm at most a given bound
  (`eventually_forall_projKerOfRightInverse_gluingKerMap_bijective_preglue_of_eventually_eq`, and
  `eventually_forall_projKerOfRightInverse_gluingKerMap_bijective_preglue` for the datum
  `K = H_t dt`). So the kernel directions along `w_R` are the pre-glued kernel directions of the
  two pieces, corrected twice along ranges of right inverses: the gluing map is a bijection onto
  the kernel of the stabilized operator of the glued coefficient field for long necks
  (`TauCeti.StripSobolev.exists_forall_ge_forall_gluingKerMap_bijective`), and the projection
  compares the kernels of two nearby operators with bounded right inverses
  (`ContinuousLinearMap.projKerOfRightInverse_comp_ker_subtypeL_bijective`).
* **A Floer cylinder glued to domain-dependent data.** When `u` has the cylindrical datum
  `H_t dt` and `v` data `D` that are cylindrical for large `-s`, the data along `w_R` can be taken
  to be the translate `D(s - R, t)`, and the right inverses, the index and the kernel are those of
  the pieces (`eventually_exists_rightInverse_floerSobolevOperator_preglue_comp_sub`,
  `eventually_isFredholm_and_index_floerSobolevOperator_preglue_comp_sub`,
  `eventually_finiteDimensional_and_finrank_ker_floerSobolevOperator_preglue_comp_sub`,
  `eventually_forall_projKerOfRightInverse_gluingKerMap_bijective_preglue_comp_sub`).
  Symmetrically, when `u` carries data `D` that are cylindrical for large `s` and `v` has the
  cylindrical datum, the data along `w_R` can be taken to be the translate `D(s + R, t)`
  (`eventually_exists_rightInverse_floerSobolevOperator_preglue_comp_add`,
  `eventually_isFredholm_and_index_floerSobolevOperator_preglue_comp_add`,
  `eventually_finiteDimensional_and_finrank_ker_floerSobolevOperator_preglue_comp_add`,
  `eventually_forall_projKerOfRightInverse_gluingKerMap_bijective_preglue_comp_add`): this glues a
  Floer cylinder to the positive end of a continuation cylinder or of the capped pair of pants.

These are the linear estimates on which the gluing of broken Floer trajectories, and of a Floer
cylinder to a continuation cylinder or to the capped pair of pants, rests.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the linearized operator along a pre-glued curve and its uniformly bounded right inverse.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), on gluing Floer trajectories and continuation cylinders.
-/

public section

open Filter Set Function ContinuousLinearMap MeasureTheory
open scoped ENNReal Topology

namespace TauCeti.SymplecticForm

open Floer CylinderSobolev
open StripSobolev (stripMeasure gluedStabilizer gluingKerMap
  exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff
  exists_pos_exists_forall_ge_isFredholm_and_index_eq_of_norm_sub_jetOperator_gluedCoeff_le
  exists_forall_ge_forall_gluingKerMap_bijective)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {x : ℝ → V}
  {u v : ℝ × ℝ → V} {Ju Jv : ℝ × ℝ → V → V →L[ℝ] V} {Ksu Ktu Ksv Ktv : ℝ × ℝ → V → ℝ}
  {Jg : ℝ → ℝ × ℝ → V → V →L[ℝ] V} {Ksg Ktg : ℝ → ℝ × ℝ → V → ℝ}

/-- The coefficient field along `u` for data that are the cylindrical data `(J_t, 0, H_t)` for
large `s` converges, as `s → +∞` and uniformly in `t ∈ [0, 1]`, to that along the stationary
cylinder over `x`, and likewise along `v` as `s → -∞`. -/
private theorem tendstoUniformlyOn_curry_floerJetCoeff_of_eventually_eq
    {Ju : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} (hJ : ContDiff ℝ 1 (uncurry J))
    (hH : ContDiff ℝ 2 (uncurry H))
    (hJp : Periodic J 1) (hHp : Periodic H 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxp : Periodic x 1)
    {l : Filter ℝ} (hux : TendstoUniformly (fun s t ↦ u (s, t)) x l)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) l)
    (hdu : ∀ᶠ s in l, ∀ t, Ju (s, t) = J t ∧ Ks (s, t) = 0 ∧ Kt (s, t) = H t) :
    TendstoUniformlyOn (curry (ω.floerJetCoeff Ju Ks Kt u))
      (fun t ↦ ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) (fun p ↦ x p.2)
        (0, t)) l (Icc 0 1) :=
  (ω.tendstoUniformlyOn_curry_floerJetCoeff hJ hH hJp hHp hx hxp hux hdux).congr
    (hdu.mono fun _ hs t _ ↦ (ω.floerJetCoeff_congr_data u (hs t).1 (hs t).2.1 (hs t).2.2).symm)

section Exponent

variable {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- **Uniformly bounded right inverses of the stabilized operator along the pre-glued map.** Under
the hypotheses of
`TauCeti.SymplecticForm.eventually_memLp_floerJetCoeff_preglue_of_eventually_eq`, stabilize the
realizations `D_u` and `D_v` of the linearized operators along `u` and `v` for their data, from
`W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)` for an exponent `1 ≤ q`, by maps `ιᵢ : Sᵢ → L^q` whose
sections vanish for `s > T` and for `s < -T` respectively, so that `(ξ, σ) ↦ D_u ξ + ι₁ σ` and
`(ξ, σ) ↦ D_v ξ + ι₂ σ` have bounded linear right inverses `Q₁` and `Q₂`. Then for every large
gluing parameter `R`, the stabilized operator `(ξ, σ₁, σ₂) ↦ D_{w_R} ξ + j_R (σ₁, σ₂)` along the
pre-glued map `w_R` for the data `(J_R, K_s^R, K_t^R)`, with the stabilizers translated to the two
ends of the neck (`j_R = TauCeti.StripSobolev.gluedStabilizer ι₁ ι₂ R`), has a bounded linear right
inverse of norm at most `8 (‖Q₁‖ + ‖Q₂‖)`, independent of `R`. -/
theorem eventually_exists_rightInverse_coprod_floerSobolevOperator_preglue_of_eventually_eq
    (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (hMu : MemLp (ω.floerJetCoeff Ju Ksu Ktu u) ∞ stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff Jv Ksv Ktv v) ∞ stripMeasure)
    {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂]
    [NormedSpace ℝ S₂] {ι₁ : S₁ →L[ℝ] Lp V q stripMeasure} {ι₂ : S₂ →L[ℝ] Lp V q stripMeasure}
    {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0)
    {Q₁ : Lp V q stripMeasure →L[ℝ] W1p V q × S₁} {Q₂ : Lp V q stripMeasure →L[ℝ] W1p V q × S₂}
    (hQ₁ : ((ω.floerSobolevOperator q Ju Ksu Ktu u).coprod ι₁).comp Q₁ =
      ContinuousLinearMap.id ℝ _)
    (hQ₂ : ((ω.floerSobolevOperator q Jv Ksv Ktv v).coprod ι₂).comp Q₂ =
      ContinuousLinearMap.id ℝ _) :
    ∀ᶠ R in atTop, ∃ Q : Lp V q stripMeasure →L[ℝ] W1p V q × (S₁ × S₂),
      ((ω.floerSobolevOperator q (Jg R) (Ksg R) (Ktg R) (preglue x u v R)).coprod
          (gluedStabilizer ι₁ ι₂ R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
        ‖Q‖ ≤ 8 * (‖Q₁‖ + ‖Q₂‖) := by
  -- The stabilized operators of the glued coefficient fields have right inverses bounded by `4 K`.
  obtain ⟨R₀, hR₀⟩ := exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff hMu hMv
    (tendstoUniformlyOn_curry_floerJetCoeff_of_eventually_eq hJ hH hJp hHp hx hxp hux hdux hdu)
    (tendstoUniformlyOn_curry_floerJetCoeff_of_eventually_eq hJ hH hJp hHp hx hxp hvx hdvx hdv)
    hι₁ hι₂ (by rw [← floerSobolevOperator_def ω q]; exact hQ₁)
    (by rw [← floerSobolevOperator_def ω q]; exact hQ₂)
  obtain ⟨K, hK⟩ : ∃ K, K = ‖Q₁‖ + ‖Q₂‖ := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  filter_upwards [eventually_ge_atTop R₀,
    ω.eventually_norm_floerSobolevOperator_preglue_sub_le_of_eventually_eq (q := q)
      hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx hdu hdv hgu hgv hMu hMv
      (by positivity : 0 < 1 / (8 * (K + 1)))] with R hR hS
  obtain ⟨Q, hQ, hQn⟩ := hR₀ R hR
  rw [← hK] at hQn
  -- The stabilized operators differ by `D_{w_R}` minus the glued operator on the first factor,
  -- and a Neumann series corrects `Q`.
  obtain ⟨Q', hQ', hQ'n⟩ := exists_rightInverse_of_norm_sub_mul_le_half hQ _ (by
    calc _ ≤ 1 / (8 * (K + 1)) * (4 * K) :=
          mul_le_mul ((opNorm_coprod_sub_coprod_le _ _ _).trans hS) hQn (opNorm_nonneg _)
            (by positivity)
      _ ≤ 1 / 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        linarith)
  exact ⟨Q', hQ', hK ▸ hQ'n.trans (by linarith)⟩

/-- **Uniformly bounded right inverses of the stabilized operator along the pre-glued map.** Let
`J` be a `C¹` family of endomorphisms and `H` a `C²` Hamiltonian, both of period one in `t`, and
let `x` be an orbit of `X_{H_t}` of period one. Let `u` and `v` be `C¹` maps converging to `x` in
`C¹`, uniformly in `t`, as `s → +∞` and as `s → -∞` respectively, along which the coefficients of
the linearized operators of the datum `K = H_t dt` are essentially bounded. Stabilize the
realizations `D_u` and `D_v` of these operators, from `W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)`
for an exponent `1 ≤ q`, by maps `ιᵢ : Sᵢ → L^q` whose sections vanish for `s > T` and for
`s < -T` respectively, so that `(ξ, σ) ↦ D_u ξ + ι₁ σ` and `(ξ, σ) ↦ D_v ξ + ι₂ σ` have bounded
linear right inverses `Q₁` and `Q₂`. Then for every large gluing parameter `R`, the stabilized
operator `(ξ, σ₁, σ₂) ↦ D_{w_R} ξ + j_R (σ₁, σ₂)` along the pre-glued map `w_R`, with the
stabilizers translated to the two ends of the neck
(`j_R = TauCeti.StripSobolev.gluedStabilizer ι₁ ι₂ R`), has a bounded linear right inverse of norm
at most `8 (‖Q₁‖ + ‖Q₂‖)`, independent of `R`. -/
theorem eventually_exists_rightInverse_coprod_floerSobolevOperator_preglue
    (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hMu : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u) ∞
      stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v) ∞
      stripMeasure)
    {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂]
    [NormedSpace ℝ S₂] {ι₁ : S₁ →L[ℝ] Lp V q stripMeasure} {ι₂ : S₂ →L[ℝ] Lp V q stripMeasure}
    {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0)
    {Q₁ : Lp V q stripMeasure →L[ℝ] W1p V q × S₁} {Q₂ : Lp V q stripMeasure →L[ℝ] W1p V q × S₂}
    (hQ₁ : ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).coprod
      ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    (hQ₂ : ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).coprod
      ι₂).comp Q₂ = ContinuousLinearMap.id ℝ _) :
    ∀ᶠ R in atTop, ∃ Q : Lp V q stripMeasure →L[ℝ] W1p V q × (S₁ × S₂),
      ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R)).coprod (gluedStabilizer ι₁ ι₂ R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧
        ‖Q‖ ≤ 8 * (‖Q₁‖ + ‖Q₂‖) :=
  ω.eventually_exists_rightInverse_coprod_floerSobolevOperator_preglue_of_eventually_eq
    (Jg := fun _ p ↦ J p.2) (Ksg := fun _ _ _ ↦ 0) (Ktg := fun _ p ↦ H p.2)
    hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx
    (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (eventually_cylindricalData_translate J H).1 (eventually_cylindricalData_translate J H).2
    hMu hMv hι₁ hι₂ hQ₁ hQ₂

/-- **Uniformly bounded right inverses along the pre-glued map.** Under the hypotheses of
`TauCeti.SymplecticForm.eventually_forall_norm_floerJetCoeff_preglue_sub_le_of_eventually_eq`,
suppose that the realizations `D_u` and `D_v` of the linearized operators along `u` and `v` for
their data, from `W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)` for an exponent `1 ≤ q`, have bounded
linear right inverses `Q_u` and `Q_v`. Then for every large gluing parameter `R`, the realization
of the linearized operator `D_{w_R}` along the pre-glued map `w_R` for the data
`(J_R, K_s^R, K_t^R)` has a bounded linear right inverse of norm at most `8 (‖Q_u‖ + ‖Q_v‖)`,
independent of `R`. -/
theorem eventually_exists_rightInverse_floerSobolevOperator_preglue_of_eventually_eq
    (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q Ju Ksu Ktu u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q Jv Ksv Ktv v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∀ᶠ R in atTop, ∃ Q : Lp V q stripMeasure →L[ℝ] W1p V q,
      (ω.floerSobolevOperator q (Jg R) (Ksg R) (Ktg R) (preglue x u v R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧
        ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) := by
  -- If `L^q` is trivial, so is every operator into it.
  rcases subsingleton_or_nontrivial (Lp V q stripMeasure) with hL | hL
  · exact Eventually.of_forall fun R ↦ ⟨0, ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _,
      (norm_zero (E := Lp V q stripMeasure →L[ℝ] W1p V q)).trans_le (by positivity)⟩
  -- This is the case of the zero stabilizers on the zero space.
  exact (ω.eventually_exists_rightInverse_coprod_floerSobolevOperator_preglue_of_eventually_eq
    hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx hdu hdv hgu hgv
    (memLp_floerJetCoeff_of_comp_eq_id ω hQu) (memLp_floerJetCoeff_of_comp_eq_id ω hQv) (T := 0)
    (ι₁ := (0 : Unit →L[ℝ] Lp V q stripMeasure)) (ι₂ := (0 : Unit →L[ℝ] Lp V q stripMeasure))
    StripSobolev.ae_zero_apply_eq_zero StripSobolev.ae_zero_apply_eq_zero
    (Q₁ := Qu.prod 0) (Q₂ := Qv.prod 0) (by rw [coprod_zero_comp_prod_zero, hQu])
    (by rw [coprod_zero_comp_prod_zero, hQv])).mono fun _ ↦
      StripSobolev.exists_rightInverse_of_coprod_gluedStabilizer_zero

/-- **Uniformly bounded right inverses along the pre-glued map.** Let `J` be a `C¹` family of
endomorphisms and `H` a `C²` Hamiltonian, both of period one in `t`, and let `x` be an orbit of
`X_{H_t}` of period one. Let `u` and `v` be `C¹` maps converging to `x` in `C¹`, uniformly in `t`,
as `s → +∞` and as `s → -∞` respectively. Suppose that the realizations of the linearized operators
`D_u` and `D_v` of the datum `K = H_t dt`, from `W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)` for an
exponent `1 ≤ q`, have bounded linear right inverses `Q_u` and `Q_v`, as they do when `u` and `v`
are regular Floer trajectories. Then for every large gluing parameter `R`, the realization of the
linearized operator `D_{w_R}` along the pre-glued map `w_R` has a bounded linear right inverse of
norm at most `8 (‖Q_u‖ + ‖Q_v‖)`, independent of `R`. For `q > 2`, where `W^{1,q}` sections are
continuous, this is the linear estimate of the Newton iteration that glues broken trajectories. -/
theorem eventually_exists_rightInverse_floerSobolevOperator_preglue (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _) :
    ∀ᶠ R in atTop, ∃ Q : Lp V q stripMeasure →L[ℝ] W1p V q,
      (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
        ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) :=
  ω.eventually_exists_rightInverse_floerSobolevOperator_preglue_of_eventually_eq
    (Jg := fun _ p ↦ J p.2) (Ksg := fun _ _ _ ↦ 0) (Ktg := fun _ p ↦ H p.2)
    hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx
    (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (eventually_cylindricalData_translate J H).1 (eventually_cylindricalData_translate J H).2
    hQu hQv

/-- **The linearized operator along the pre-glued map is onto.** Under the hypotheses of
`eventually_exists_rightInverse_floerSobolevOperator_preglue_of_eventually_eq`, for every large
gluing parameter `R` the realization `W^{1,q}(ℝ × S¹, V) → L^q(ℝ × S¹, V)` of the
linearized operator along the pre-glued map `w_R` for the data `(J_R, K_s^R, K_t^R)` is onto. -/
theorem eventually_surjective_floerSobolevOperator_preglue_of_eventually_eq
    (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q Ju Ksu Ktu u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q Jv Ksv Ktv v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∀ᶠ R in atTop,
      Surjective (ω.floerSobolevOperator q (Jg R) (Ksg R) (Ktg R) (preglue x u v R)) := by
  filter_upwards [ω.eventually_exists_rightInverse_floerSobolevOperator_preglue_of_eventually_eq
    hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx hdu hdv hgu hgv hQu hQv] with R ⟨Q, hQ, _⟩
  exact surjective_of_comp_eq_id hQ

/-- **The linearized operator along the pre-glued map is onto.** Under the hypotheses of
`TauCeti.SymplecticForm.eventually_exists_rightInverse_floerSobolevOperator_preglue`, for every
large gluing parameter `R` the realization `W^{1,q}(ℝ × S¹, V) → L^q(ℝ × S¹, V)` of the linearized
operator along the pre-glued map `w_R` is onto. -/
theorem eventually_surjective_floerSobolevOperator_preglue (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _) :
    ∀ᶠ R in atTop, Surjective
      (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
        (preglue x u v R)) :=
  ω.eventually_surjective_floerSobolevOperator_preglue_of_eventually_eq
    (Jg := fun _ p ↦ J p.2) (Ksg := fun _ _ _ ↦ 0) (Ktg := fun _ p ↦ H p.2)
    hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx
    (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (eventually_cylindricalData_translate J H).1 (eventually_cylindricalData_translate J H).2
    hQu hQv

/-- **The index along the pre-glued map is additive.** Under the hypotheses of
`TauCeti.SymplecticForm.eventually_memLp_floerJetCoeff_preglue_of_eventually_eq`, if the
realizations `D_u` and `D_v` of the linearized operators along `u` and `v` for their data, from
`W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)` for a finite exponent `1 ≤ q`, are Fredholm, then for
every large gluing parameter `R` the realization `D_{w_R}` along the pre-glued map `w_R` for the
data `(J_R, K_s^R, K_t^R)` is Fredholm, and `ind D_{w_R} = ind D_u + ind D_v`. -/
theorem eventually_isFredholm_and_index_floerSobolevOperator_preglue_of_eventually_eq
    (ω : SymplecticForm V) (hq : q ≠ ∞)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (hMu : MemLp (ω.floerJetCoeff Ju Ksu Ktu u) ∞ stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff Jv Ksv Ktv v) ∞ stripMeasure)
    (hDu : (ω.floerSobolevOperator q Ju Ksu Ktu u).IsFredholm)
    (hDv : (ω.floerSobolevOperator q Jv Ksv Ktv v).IsFredholm) :
    ∀ᶠ R in atTop,
      (ω.floerSobolevOperator q (Jg R) (Ksg R) (Ktg R) (preglue x u v R)).IsFredholm ∧
        (ω.floerSobolevOperator q (Jg R) (Ksg R) (Ktg R) (preglue x u v R)).index =
          (ω.floerSobolevOperator q Ju Ksu Ktu u).index +
            (ω.floerSobolevOperator q Jv Ksv Ktv v).index := by
  rw [floerSobolevOperator_def] at hDu hDv
  -- Every operator within `ε` of the glued operators has the sum of the indices, for long necks.
  obtain ⟨ε, hε, R₀, hR₀⟩ :=
    exists_pos_exists_forall_ge_isFredholm_and_index_eq_of_norm_sub_jetOperator_gluedCoeff_le
      hq hMu hMv
      (tendstoUniformlyOn_curry_floerJetCoeff_of_eventually_eq hJ hH hJp hHp hx hxp hux hdux hdu)
      (tendstoUniformlyOn_curry_floerJetCoeff_of_eventually_eq hJ hH hJp hHp hx hxp hvx hdvx hdv)
      hDu hDv
  filter_upwards [eventually_ge_atTop R₀,
    ω.eventually_norm_floerSobolevOperator_preglue_sub_le_of_eventually_eq (q := q)
      hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx hdu hdv hgu hgv hMu hMv hε] with R hR hS
  simpa only [floerSobolevOperator_def] using hR₀ R hR _ hS

/-- **The index along the pre-glued map is additive.** Let `J` be a `C¹` family of endomorphisms and
`H` a `C²` Hamiltonian, both of period one in `t`, and let `x` be an orbit of `X_{H_t}` of period
one. Let `u` and `v` be `C¹` maps converging to `x` in `C¹`, uniformly in `t`, as `s → +∞` and as
`s → -∞` respectively, along which the coefficients of the linearized operators of the datum
`K = H_t dt` are essentially bounded. If the realizations `D_u` and `D_v` of these operators, from
`W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)` for a finite exponent `1 ≤ q`, are Fredholm, then for
every large gluing parameter `R` the realization `D_{w_R}` along the pre-glued map `w_R` is
Fredholm, and `ind D_{w_R} = ind D_u + ind D_v`. -/
theorem eventually_isFredholm_and_index_floerSobolevOperator_preglue (ω : SymplecticForm V)
    (hq : q ≠ ∞) (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H))
    (hJp : Periodic J 1) (hHp : Periodic H 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hMu : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u) ∞
      stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v) ∞
      stripMeasure)
    (hDu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).IsFredholm)
    (hDv : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).IsFredholm) :
    ∀ᶠ R in atTop,
      (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
          (preglue x u v R)).IsFredholm ∧
        (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
            (preglue x u v R)).index =
          (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).index +
            (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).index :=
  ω.eventually_isFredholm_and_index_floerSobolevOperator_preglue_of_eventually_eq
    hq (Jg := fun _ p ↦ J p.2) (Ksg := fun _ _ _ ↦ 0) (Ktg := fun _ p ↦ H p.2)
    hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx
    (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (eventually_cylindricalData_translate J H).1 (eventually_cylindricalData_translate J H).2
    hMu hMv hDu hDv

/-- **The kernel along the pre-glued map of regular pieces.** Under the hypotheses of
`TauCeti.SymplecticForm.eventually_forall_norm_floerJetCoeff_preglue_sub_le_of_eventually_eq`,
suppose that the realizations `D_u` and `D_v` of the linearized operators along `u` and `v` for
their data, from `W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)` for a finite exponent `1 ≤ q`, have
bounded linear right inverses and finite-dimensional kernels. Then for every large gluing parameter
`R` the kernel of the realization `D_{w_R}` along the pre-glued map `w_R` for the data
`(J_R, K_s^R, K_t^R)` is finite-dimensional, and `dim ker D_{w_R} = dim ker D_u + dim ker D_v`. -/
theorem eventually_finiteDimensional_and_finrank_ker_floerSobolevOperator_preglue_of_eventually_eq
    (ω : SymplecticForm V) (hq : q ≠ ∞)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (hMu : MemLp (ω.floerJetCoeff Ju Ksu Ktu u) ∞ stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff Jv Ksv Ktv v) ∞ stripMeasure)
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q Ju Ksu Ktu u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q Jv Ksv Ktv v).comp Qv = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerSobolevOperator q Ju Ksu Ktu u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator q Jv Ksv Ktv v).ker] :
    ∀ᶠ R in atTop,
      FiniteDimensional ℝ
          (ω.floerSobolevOperator q (Jg R) (Ksg R) (Ktg R) (preglue x u v R)).ker ∧
        Module.finrank ℝ
            (ω.floerSobolevOperator q (Jg R) (Ksg R) (Ktg R) (preglue x u v R)).ker =
          Module.finrank ℝ (ω.floerSobolevOperator q Ju Ksu Ktu u).ker +
            Module.finrank ℝ (ω.floerSobolevOperator q Jv Ksv Ktv v).ker := by
  -- A right inverse makes each piece onto, hence Fredholm of index the dimension of its kernel.
  have hsu : Surjective (ω.floerSobolevOperator q Ju Ksu Ktu u) := surjective_of_comp_eq_id hQu
  have hsv : Surjective (ω.floerSobolevOperator q Jv Ksv Ktv v) := surjective_of_comp_eq_id hQv
  filter_upwards [ω.eventually_isFredholm_and_index_floerSobolevOperator_preglue_of_eventually_eq
    hq hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx hdu hdv hgu hgv hMu hMv
    (IsFredholm.of_surjective hsu) (IsFredholm.of_surjective hsv),
    ω.eventually_surjective_floerSobolevOperator_preglue_of_eventually_eq
      hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx hdu hdv hgu hgv hQu hQv]
    with R ⟨hF, hind⟩ hs
  -- The index of the onto operator along `w_R` is the dimension of its kernel.
  have := hF.finite_ker
  refine ⟨this, ?_⟩
  rw [index_of_surjective _ hs, index_of_surjective _ hsu, index_of_surjective _ hsv] at hind
  exact_mod_cast hind

/-- **The kernel along the pre-glued map of a regular broken trajectory.** Let `J` be a `C¹` family
of endomorphisms and `H` a `C²` Hamiltonian, both of period one in `t`, and let `x` be an orbit of
`X_{H_t}` of period one. Let `u` and `v` be `C¹` maps converging to `x` in `C¹`, uniformly in `t`,
as `s → +∞` and as `s → -∞` respectively, along which the coefficients of the linearized operators
of the datum `K = H_t dt` are essentially bounded. Suppose that the realizations `D_u` and `D_v` of
these operators, from `W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)` for a finite exponent `1 ≤ q`, have
bounded linear right inverses and finite-dimensional kernels, as they do along regular Floer
trajectories between nondegenerate orbits. Then for every large gluing parameter `R` the kernel of
the realization `D_{w_R}` along the pre-glued map `w_R` is finite-dimensional, and
`dim ker D_{w_R} = dim ker D_u + dim ker D_v`. The operator `D_{w_R}` is then onto
(`TauCeti.SymplecticForm.eventually_surjective_floerSobolevOperator_preglue`), so its kernel is the
tangent space that the glued solutions near `w_R` are modelled on. -/
theorem eventually_finiteDimensional_and_finrank_ker_floerSobolevOperator_preglue
    (ω : SymplecticForm V) (hq : q ≠ ∞) (hJ : ContDiff ℝ 1 (uncurry J))
    (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1) (hHp : Periodic H 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hMu : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u) ∞
      stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v) ∞
      stripMeasure)
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ
      (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).ker]
    [FiniteDimensional ℝ
      (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).ker] :
    ∀ᶠ R in atTop,
      FiniteDimensional ℝ (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0)
          (fun p ↦ H p.2) (preglue x u v R)).ker ∧
        Module.finrank ℝ (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
            (preglue x u v R)).ker =
          Module.finrank ℝ (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
              u).ker +
            Module.finrank ℝ (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
              v).ker :=
  ω.eventually_finiteDimensional_and_finrank_ker_floerSobolevOperator_preglue_of_eventually_eq
    hq (Jg := fun _ p ↦ J p.2) (Ksg := fun _ _ _ ↦ 0) (Ktg := fun _ p ↦ H p.2)
    hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx
    (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (eventually_cylindricalData_translate J H).1 (eventually_cylindricalData_translate J H).2
    hMu hMv hQu hQv

section Kernel

variable {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂]
  [NormedSpace ℝ S₂]

/-- **The kernel along the pre-glued map.** Under the hypotheses of
`eventually_exists_rightInverse_coprod_floerSobolevOperator_preglue_of_eventually_eq`
on `W^{1,q}`, for a finite exponent `1 ≤ q`, suppose that the stabilized operators
`(ξ, σ) ↦ D_u ξ + ι₁ σ` and `(ξ, σ) ↦ D_v ξ + ι₂ σ` of the linearized operators along `u` and `v`
for their data have finite-dimensional kernels `E₁` and `E₂`; for regular pieces the stabilizers
can be the zero maps on the zero space (`Sᵢ = Unit`), and then `Eᵢ` is a copy of the kernel of
`D_u` or `D_v`. Let `A_R` be the stabilized operator of the glued coefficient field and
`A'_R (ξ, σ₁, σ₂) = D_{w_R} ξ + j_R (σ₁, σ₂)` the stabilized operator along the pre-glued map
`w_R` for the data `(J_R, K_s^R, K_t^R)`. Then for every bound `C` and every large gluing parameter
`R`, the kernel of `A'_R` is a copy of `E₁ × E₂`: for right inverses `Q` of `A_R` and `Q'` of
`A'_R`, both of norm at most `C`, the linear map sending `k ∈ E₁ × E₂` to `p - Q' (A'_R p)`, where
`p` is the element of the kernel of `A_R` that the gluing map
`TauCeti.StripSobolev.gluingKerMap` attaches to `k`, is a bijection onto the kernel of `A'_R`.
Right inverses of `A_R` and `A'_R` with norms bounded independently of `R` exist
(`TauCeti.StripSobolev.exists_forall_ge_exists_rightInverse_coprod_jetOperator_gluedCoeff`,
`eventually_exists_rightInverse_coprod_floerSobolevOperator_preglue_of_eventually_eq`).

The gluing map is a bijection onto the kernel of `A_R` for long necks
(`TauCeti.StripSobolev.exists_forall_ge_forall_gluingKerMap_bijective`). The operators `A_R`
and `A'_R` are close for long necks, so each kernel embeds into the other along the range of a right
inverse (`ContinuousLinearMap.projKerOfRightInverse_comp_ker_subtypeL_bijective`). -/
theorem eventually_forall_projKerOfRightInverse_gluingKerMap_bijective_preglue_of_eventually_eq
    (ω : SymplecticForm V) (hq : q ≠ ∞)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hgu : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jg R z = Ju (z + (R, 0)) ∧ Ksg R z = Ksu (z + (R, 0)) ∧ Ktg R z = Ktu (z + (R, 0)))
    (hgv : ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Jg R z = Jv (z - (R, 0)) ∧ Ksg R z = Ksv (z - (R, 0)) ∧ Ktg R z = Ktv (z - (R, 0)))
    (hMu : MemLp (ω.floerJetCoeff Ju Ksu Ktu u) ∞ stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff Jv Ksv Ktv v) ∞ stripMeasure)
    {ι₁ : S₁ →L[ℝ] Lp V q stripMeasure} {ι₂ : S₂ →L[ℝ] Lp V q stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0)
    {Q₁ : Lp V q stripMeasure →L[ℝ] W1p V q × S₁} {Q₂ : Lp V q stripMeasure →L[ℝ] W1p V q × S₂}
    (hQ₁ : ((ω.floerSobolevOperator q Ju Ksu Ktu u).coprod ι₁).comp Q₁ =
      ContinuousLinearMap.id ℝ _)
    (hQ₂ : ((ω.floerSobolevOperator q Jv Ksv Ktv v).coprod ι₂).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ ((ω.floerSobolevOperator q Ju Ksu Ktu u).coprod ι₁).ker]
    [FiniteDimensional ℝ ((ω.floerSobolevOperator q Jv Ksv Ktv v).coprod ι₂).ker]
    (C : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q : Lp V q stripMeasure →L[ℝ] W1p V q × (S₁ × S₂))
        (hQ : Function.RightInverse Q (((jetOperator q stripMeasure (uncurry (gluedCoeff
          (curry (ω.floerJetCoeff Ju Ksu Ktu u)) (curry (ω.floerJetCoeff Jv Ksv Ktv v)) R))).comp
            (W1p V q).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
        (Q' : Lp V q stripMeasure →L[ℝ] W1p V q × (S₁ × S₂))
        (hQ' : Function.RightInverse Q' ((ω.floerSobolevOperator q (Jg R) (Ksg R) (Ktg R)
          (preglue x u v R)).coprod (gluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C → ‖Q'‖ ≤ C →
        Function.Bijective fun k ↦ ((ω.floerSobolevOperator q (Jg R) (Ksg R) (Ktg R)
          (preglue x u v R)).coprod (gluedStabilizer ι₁ ι₂ R)).projKerOfRightInverse
            Q' hQ' (gluingKerMap hQ k : W1p V q × (S₁ × S₂)) := by
  -- For long necks the gluing map of the glued coefficient field is a bijection.
  have : FiniteDimensional ℝ (((jetOperator q stripMeasure
      (ω.floerJetCoeff Ju Ksu Ktu u)).comp (W1p V q).subtypeL).coprod ι₁).ker := by
    rw [← floerSobolevOperator_def ω q]
    infer_instance
  have : FiniteDimensional ℝ (((jetOperator q stripMeasure
      (ω.floerJetCoeff Jv Ksv Ktv v)).comp (W1p V q).subtypeL).coprod ι₂).ker := by
    rw [← floerSobolevOperator_def ω q]
    infer_instance
  obtain ⟨R₀, hR₀⟩ := exists_forall_ge_forall_gluingKerMap_bijective hq hMu hMv
    (tendstoUniformlyOn_curry_floerJetCoeff_of_eventually_eq hJ hH hJp hHp hx hxp hux hdux hdu)
    (tendstoUniformlyOn_curry_floerJetCoeff_of_eventually_eq hJ hH hJp hHp hx hxp hvx hdvx hdv)
    hι₁ hι₂ (by rw [← floerSobolevOperator_def ω q]; exact hQ₁)
    (by rw [← floerSobolevOperator_def ω q]; exact hQ₂) C
  -- The stabilized operators along `w_R` and of the glued coefficient field are within
  -- `1 / (2 (|C| + 1))`, which is small against the bound `C` on the right inverses.
  filter_upwards [eventually_ge_atTop R₀,
    ω.eventually_norm_floerSobolevOperator_preglue_sub_le_of_eventually_eq (q := q)
      hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx hdu hdv hgu hgv hMu hMv
      (by positivity : 0 < 1 / (2 * (|C| + 1)))] with R hR hS Q hQ Q' hQ' hQn hQ'n
  have hδ := (norm_sub_rev (E := W1p V q × (S₁ × S₂) →L[ℝ] Lp V q stripMeasure) _ _).trans_le
    ((opNorm_coprod_sub_coprod_le _ _ (gluedStabilizer ι₁ ι₂ R)).trans hS)
  have hsmall {c δ : ℝ} (hc : c ≤ C) (hδ0 : 0 ≤ δ) (hδC : δ ≤ 1 / (2 * (|C| + 1))) :
      c * δ < 1 :=
    (mul_le_mul (hc.trans (le_abs_self C)) hδC hδ0 (abs_nonneg C)).trans_lt (by
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith [abs_nonneg C])
  -- The kernel of the stabilized glued operator is finite-dimensional, as the image of `E₁ × E₂`.
  have hg := (hR₀ R hR).2 Q hQ hQn
  have := Module.Finite.of_surjective (gluingKerMap hQ).toLinearMap hg.2
  exact (projKerOfRightInverse_comp_ker_subtypeL_bijective hQ' hQ
    (hsmall hQ'n (norm_nonneg _) hδ) (hsmall hQn (norm_nonneg _) hδ)).comp hg

/-- **The kernel along the pre-glued map.** Let `J` be a `C¹` family of endomorphisms and `H` a
`C²` Hamiltonian, both of period one in `t`, and let `x` be an orbit of `X_{H_t}` of period one.
Let `u` and `v` be `C¹` maps converging to `x` in `C¹`, uniformly in `t`, as `s → +∞` and as
`s → -∞` respectively, along which the coefficients of the linearized operators of the datum
`K = H_t dt` are essentially bounded. On `W^{1,q}`, for a finite exponent `1 ≤ q`, stabilize the
realizations `D_u` and `D_v` by maps `ιᵢ : Sᵢ → L^q` whose sections vanish for `s > T` and for
`s < -T` respectively, so that the stabilized operators `(ξ, σ) ↦ D_u ξ + ι₁ σ` and
`(ξ, σ) ↦ D_v ξ + ι₂ σ` have bounded linear right inverses and finite-dimensional kernels `E₁` and
`E₂`. Then for every bound `C` and every large gluing parameter `R`, the kernel of the stabilized
operator `A'_R` along the pre-glued map `w_R` is a copy of `E₁ × E₂`, through the gluing map
`TauCeti.StripSobolev.gluingKerMap` of a right inverse `Q` of the stabilized operator `A_R` of the
glued coefficient field followed by the projection `ξ ↦ ξ - Q' (A'_R ξ)` for a right inverse `Q'`
of `A'_R`, both of norm at most `C`. This is the case of the cylindrical datum of
`eventually_forall_projKerOfRightInverse_gluingKerMap_bijective_preglue_of_eventually_eq`. -/
theorem eventually_forall_projKerOfRightInverse_gluingKerMap_bijective_preglue
    (ω : SymplecticForm V) (hq : q ≠ ∞)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hMu : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u) ∞
      stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v) ∞
      stripMeasure)
    {ι₁ : S₁ →L[ℝ] Lp V q stripMeasure} {ι₂ : S₂ →L[ℝ] Lp V q stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0)
    {Q₁ : Lp V q stripMeasure →L[ℝ] W1p V q × S₁} {Q₂ : Lp V q stripMeasure →L[ℝ] W1p V q × S₂}
    (hQ₁ : ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).coprod
      ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    (hQ₂ : ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).coprod
      ι₂).comp Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ
      ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).coprod ι₁).ker]
    [FiniteDimensional ℝ
      ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).coprod ι₂).ker]
    (C : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q : Lp V q stripMeasure →L[ℝ] W1p V q × (S₁ × S₂))
        (hQ : Function.RightInverse Q (((jetOperator q stripMeasure (uncurry (gluedCoeff
          (curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u))
          (curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v)) R))).comp
            (W1p V q).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
        (Q' : Lp V q stripMeasure →L[ℝ] W1p V q × (S₁ × S₂))
        (hQ' : Function.RightInverse Q' ((ω.floerSobolevOperator q (fun p ↦ J p.2)
          (fun _ _ ↦ 0) (fun p ↦ H p.2) (preglue x u v R)).coprod (gluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C → ‖Q'‖ ≤ C →
        Function.Bijective fun k ↦ ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0)
          (fun p ↦ H p.2) (preglue x u v R)).coprod (gluedStabilizer ι₁ ι₂ R)).projKerOfRightInverse
            Q' hQ' (gluingKerMap hQ k : W1p V q × (S₁ × S₂)) :=
  ω.eventually_forall_projKerOfRightInverse_gluingKerMap_bijective_preglue_of_eventually_eq hq
    (Jg := fun _ p ↦ J p.2) (Ksg := fun _ _ _ ↦ 0) (Ktg := fun _ p ↦ H p.2)
    hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx
    (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) (.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (eventually_cylindricalData_translate J H).1 (eventually_cylindricalData_translate J H).2
    hMu hMv hι₁ hι₂ hQ₁ hQ₂ C

end Kernel

end Exponent

/-! ### A Floer cylinder glued to the negative end of domain-dependent data -/

omit [FiniteDimensional ℝ V] in
/-- The data `D(s - R, t)` of `v` translated by `-R` are, on `s < 0` and for large `R`, the
cylindrical data `(J_t, 0, H_t)` when `D` is cylindrical for large `-s`. -/
theorem eventually_forall_lt_zero_comp_sub_eq
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t) :
    ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, z.1 < 0 →
      Jv (z - (R, 0)) = J (z + (R, 0)).2 ∧ Ksv (z - (R, 0)) = 0 ∧
        Ktv (z - (R, 0)) = H (z + (R, 0)).2 := by
  obtain ⟨Sv, hSv⟩ := eventually_atBot.1 hdv
  filter_upwards [eventually_ge_atTop (-Sv)] with R hR ⟨s, t⟩ hs
  simpa using hSv (s - R) (by linarith) t

/-- **Uniformly bounded right inverses along a Floer cylinder glued to domain-dependent data.** Let
`u` be a map of the cylinder converging to the orbit `x` at `+∞`, with the cylindrical datum
`K = H_t dt`, and `v` a map converging to `x` at `-∞`, with data `(J_v, K_s^v, K_t^v)` that are the
cylindrical data `(J_t, 0, H_t)` for large `-s`, such as a continuation cylinder or the capped pair
of pants read on the cylinder. If the realizations `D_u` and `D_v` from `W^{1,q}(ℝ × S¹, V)` to
`L^q(ℝ × S¹, V)` have bounded linear right inverses `Q_u` and `Q_v`, then for every large `R` the
realization along the pre-glued map `w_R` for the translated data `(J_v, K_s^v, K_t^v)(s - R, t)`
has a bounded linear right inverse of norm at most `8 (‖Q_u‖ + ‖Q_v‖)`. -/
theorem eventually_exists_rightInverse_floerSobolevOperator_preglue_comp_sub
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q Jv Ksv Ktv v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∀ᶠ R in atTop, ∃ Q : Lp V q stripMeasure →L[ℝ] W1p V q,
      (ω.floerSobolevOperator q (fun z ↦ Jv (z - (R, 0))) (fun z ↦ Ksv (z - (R, 0)))
          (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
        ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) :=
  ω.eventually_exists_rightInverse_floerSobolevOperator_preglue_of_eventually_eq
    (Ju := fun p ↦ J p.2) (Ksu := fun _ _ ↦ 0) (Ktu := fun p ↦ H p.2)
    hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx
    (Eventually.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) hdv (eventually_forall_lt_zero_comp_sub_eq hdv)
    (Eventually.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩) hQu hQv

/-- **The index of a Floer cylinder glued to domain-dependent data is additive.** Under the
hypotheses of `eventually_exists_rightInverse_floerSobolevOperator_preglue_comp_sub` on `u` and `v`,
if the coefficients of the linearized operators along `u` and `v` are essentially bounded and their
realizations `D_u` and `D_v` from `W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)`, for a finite exponent
`1 ≤ q`, are Fredholm, then for every large `R` the realization along the pre-glued map `w_R` for
the translated data `(J_v, K_s^v, K_t^v)(s - R, t)` is Fredholm of index `ind D_u + ind D_v`. -/
theorem eventually_isFredholm_and_index_floerSobolevOperator_preglue_comp_sub
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (ω : SymplecticForm V) (hq : q ≠ ∞)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hMu : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u) ∞
      stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff Jv Ksv Ktv v) ∞ stripMeasure)
    (hDu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).IsFredholm)
    (hDv : (ω.floerSobolevOperator q Jv Ksv Ktv v).IsFredholm) :
    ∀ᶠ R in atTop,
      (ω.floerSobolevOperator q (fun z ↦ Jv (z - (R, 0))) (fun z ↦ Ksv (z - (R, 0)))
          (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R)).IsFredholm ∧
        (ω.floerSobolevOperator q (fun z ↦ Jv (z - (R, 0))) (fun z ↦ Ksv (z - (R, 0)))
            (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R)).index =
          (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).index +
            (ω.floerSobolevOperator q Jv Ksv Ktv v).index :=
  ω.eventually_isFredholm_and_index_floerSobolevOperator_preglue_of_eventually_eq hq
    (Ju := fun p ↦ J p.2) (Ksu := fun _ _ ↦ 0) (Ktu := fun p ↦ H p.2)
    hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx
    (Eventually.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) hdv (eventually_forall_lt_zero_comp_sub_eq hdv)
    (Eventually.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩) hMu hMv hDu hDv

/-- **The kernel along a Floer cylinder glued to domain-dependent data.** Under the hypotheses of
`eventually_exists_rightInverse_floerSobolevOperator_preglue_comp_sub` on `u` and `v`, for a
finite exponent `1 ≤ q`, suppose that the coefficients of the linearized operators along `u` and `v`
are essentially bounded and that the realizations `D_u` and `D_v` also have finite-dimensional
kernels. Then for every large `R` the kernel of the realization along the pre-glued map `w_R` for
the translated data `(J_v, K_s^v, K_t^v)(s - R, t)` is finite-dimensional, and
`dim ker D_{w_R} = dim ker D_u + dim ker D_v`. -/
theorem eventually_finiteDimensional_and_finrank_ker_floerSobolevOperator_preglue_comp_sub
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (ω : SymplecticForm V) (hq : q ≠ ∞)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hMu : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u) ∞
      stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff Jv Ksv Ktv v) ∞ stripMeasure)
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).comp Qu =
      ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q Jv Ksv Ktv v).comp Qv = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ
      (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator q Jv Ksv Ktv v).ker] :
    ∀ᶠ R in atTop,
      FiniteDimensional ℝ (ω.floerSobolevOperator q (fun z ↦ Jv (z - (R, 0)))
          (fun z ↦ Ksv (z - (R, 0))) (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R)).ker ∧
        Module.finrank ℝ (ω.floerSobolevOperator q (fun z ↦ Jv (z - (R, 0)))
            (fun z ↦ Ksv (z - (R, 0))) (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R)).ker =
          Module.finrank ℝ (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
              u).ker +
            Module.finrank ℝ (ω.floerSobolevOperator q Jv Ksv Ktv v).ker :=
  ω.eventually_finiteDimensional_and_finrank_ker_floerSobolevOperator_preglue_of_eventually_eq hq
    (Ju := fun p ↦ J p.2) (Ksu := fun _ _ ↦ 0) (Ktu := fun p ↦ H p.2)
    hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx
    (Eventually.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) hdv (eventually_forall_lt_zero_comp_sub_eq hdv)
    (Eventually.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩) hMu hMv hQu hQv

/-- **The kernel along a Floer cylinder glued to domain-dependent data, from the kernels of the
pieces.** Under the hypotheses of
`eventually_exists_rightInverse_floerSobolevOperator_preglue_comp_sub` on `u` and `v`, for a finite
exponent `1 ≤ q`, if the coefficients of the linearized operators along `u` and `v` are essentially
bounded, stabilize `D_u` and `D_v` by maps `ιᵢ : Sᵢ → L^q` whose sections vanish for
`s > T` and for `s < -T` respectively, so that the stabilized operators `(ξ, σ) ↦ D_u ξ + ι₁ σ` and
`(ξ, σ) ↦ D_v ξ + ι₂ σ` have bounded linear right inverses and finite-dimensional kernels `E₁` and
`E₂`. Then for every bound `C` and every large gluing parameter `R`, the kernel of the stabilized
operator `A'_R` along the pre-glued map `w_R`, for the translated data
`(J_v, K_s^v, K_t^v)(s - R, t)`, is a copy of `E₁ × E₂`: through the gluing map
`TauCeti.StripSobolev.gluingKerMap` of a right inverse `Q` of the stabilized operator `A_R` of the
glued coefficient field, followed by the projection `ξ ↦ ξ - Q' (A'_R ξ)` for a right inverse `Q'`
of `A'_R`, both of norm at most `C`. -/
theorem eventually_forall_projKerOfRightInverse_gluingKerMap_bijective_preglue_comp_sub
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (ω : SymplecticForm V) (hq : q ≠ ∞)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdv : ∀ᶠ s in atBot, ∀ t, Jv (s, t) = J t ∧ Ksv (s, t) = 0 ∧ Ktv (s, t) = H t)
    (hMu : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u) ∞
      stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff Jv Ksv Ktv v) ∞ stripMeasure)
    {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂]
    [NormedSpace ℝ S₂] {ι₁ : S₁ →L[ℝ] Lp V q stripMeasure} {ι₂ : S₂ →L[ℝ] Lp V q stripMeasure}
    {T : ℝ} (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0)
    {Q₁ : Lp V q stripMeasure →L[ℝ] W1p V q × S₁} {Q₂ : Lp V q stripMeasure →L[ℝ] W1p V q × S₂}
    (hQ₁ : ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).coprod
      ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    (hQ₂ : ((ω.floerSobolevOperator q Jv Ksv Ktv v).coprod ι₂).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ
      ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u).coprod ι₁).ker]
    [FiniteDimensional ℝ ((ω.floerSobolevOperator q Jv Ksv Ktv v).coprod ι₂).ker]
    (C : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q : Lp V q stripMeasure →L[ℝ] W1p V q × (S₁ × S₂))
        (hQ : Function.RightInverse Q (((jetOperator q stripMeasure (uncurry (gluedCoeff
          (curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u))
          (curry (ω.floerJetCoeff Jv Ksv Ktv v)) R))).comp
            (W1p V q).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
        (Q' : Lp V q stripMeasure →L[ℝ] W1p V q × (S₁ × S₂))
        (hQ' : Function.RightInverse Q' ((ω.floerSobolevOperator q (fun z ↦ Jv (z - (R, 0)))
          (fun z ↦ Ksv (z - (R, 0))) (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R)).coprod
            (gluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C → ‖Q'‖ ≤ C →
        Function.Bijective fun k ↦ ((ω.floerSobolevOperator q (fun z ↦ Jv (z - (R, 0)))
          (fun z ↦ Ksv (z - (R, 0))) (fun z ↦ Ktv (z - (R, 0))) (preglue x u v R)).coprod
            (gluedStabilizer ι₁ ι₂ R)).projKerOfRightInverse Q' hQ'
              (gluingKerMap hQ k : W1p V q × (S₁ × S₂)) :=
  ω.eventually_forall_projKerOfRightInverse_gluingKerMap_bijective_preglue_of_eventually_eq hq
    (Ju := fun p ↦ J p.2) (Ksu := fun _ _ ↦ 0) (Ktu := fun p ↦ H p.2)
    hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx
    (Eventually.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩) hdv (eventually_forall_lt_zero_comp_sub_eq hdv)
    (Eventually.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩) hMu hMv hι₁ hι₂ hQ₁ hQ₂ C

/-! ### A Floer cylinder glued to the positive end of domain-dependent data -/

omit [FiniteDimensional ℝ V] in
/-- The data `D(s + R, t)` of `u` translated by `R` are, on `s ≥ 0` and for large `R`, the
cylindrical data `(J_t, 0, H_t)` when `D` is cylindrical for large `s`. -/
theorem eventually_forall_nonneg_comp_add_eq
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t) :
    ∀ᶠ R in atTop, ∀ z : ℝ × ℝ, 0 ≤ z.1 →
      Ju (z + (R, 0)) = J (z - (R, 0)).2 ∧ Ksu (z + (R, 0)) = 0 ∧
        Ktu (z + (R, 0)) = H (z - (R, 0)).2 := by
  obtain ⟨Su, hSu⟩ := eventually_atTop.1 hdu
  filter_upwards [eventually_ge_atTop Su] with R hR ⟨s, t⟩ hs
  simpa using hSu (s + R) (by linarith) t

/-- **Uniformly bounded right inverses along a Floer cylinder glued to the positive end of
domain-dependent data.** Let `u` be a map of the cylinder converging to the orbit `x` at `+∞`, with
data `(J_u, K_s^u, K_t^u)` that are the cylindrical data `(J_t, 0, H_t)` for large `s`, such as a
continuation cylinder or the capped pair of pants read on the cylinder, and `v` a map converging to
`x` at `-∞`, with the cylindrical datum `K = H_t dt`. If the realizations `D_u` and `D_v` from
`W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)` have bounded linear right inverses `Q_u` and `Q_v`, then
for every large `R` the realization along the pre-glued map `w_R` for the translated data
`(J_u, K_s^u, K_t^u)(s + R, t)` has a bounded linear right inverse of norm at most
`8 (‖Q_u‖ + ‖Q_v‖)`. -/
theorem eventually_exists_rightInverse_floerSobolevOperator_preglue_comp_add
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (ω : SymplecticForm V)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q Ju Ksu Ktu u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _) :
    ∀ᶠ R in atTop, ∃ Q : Lp V q stripMeasure →L[ℝ] W1p V q,
      (ω.floerSobolevOperator q (fun z ↦ Ju (z + (R, 0))) (fun z ↦ Ksu (z + (R, 0)))
          (fun z ↦ Ktu (z + (R, 0))) (preglue x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
        ‖Q‖ ≤ 8 * (‖Qu‖ + ‖Qv‖) :=
  ω.eventually_exists_rightInverse_floerSobolevOperator_preglue_of_eventually_eq
    (Jv := fun p ↦ J p.2) (Ksv := fun _ _ ↦ 0) (Ktv := fun p ↦ H p.2)
    hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx
    hdu (Eventually.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (Eventually.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩) (eventually_forall_nonneg_comp_add_eq hdu)
    hQu hQv

/-- **The index of a Floer cylinder glued to the positive end of domain-dependent data is
additive.** Under the hypotheses of
`eventually_exists_rightInverse_floerSobolevOperator_preglue_comp_add` on `u` and `v`, if the
coefficients of the linearized operators along `u` and `v` are essentially bounded and their
realizations `D_u` and `D_v` from `W^{1,q}(ℝ × S¹, V)` to `L^q(ℝ × S¹, V)`, for a finite exponent
`1 ≤ q`, are Fredholm, then for every large `R` the realization along the pre-glued map `w_R` for
the translated data `(J_u, K_s^u, K_t^u)(s + R, t)` is Fredholm of index `ind D_u + ind D_v`. -/
theorem eventually_isFredholm_and_index_floerSobolevOperator_preglue_comp_add
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (ω : SymplecticForm V) (hq : q ≠ ∞)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hMu : MemLp (ω.floerJetCoeff Ju Ksu Ktu u) ∞ stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v) ∞
      stripMeasure)
    (hDu : (ω.floerSobolevOperator q Ju Ksu Ktu u).IsFredholm)
    (hDv : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).IsFredholm) :
    ∀ᶠ R in atTop,
      (ω.floerSobolevOperator q (fun z ↦ Ju (z + (R, 0))) (fun z ↦ Ksu (z + (R, 0)))
          (fun z ↦ Ktu (z + (R, 0))) (preglue x u v R)).IsFredholm ∧
        (ω.floerSobolevOperator q (fun z ↦ Ju (z + (R, 0))) (fun z ↦ Ksu (z + (R, 0)))
            (fun z ↦ Ktu (z + (R, 0))) (preglue x u v R)).index =
          (ω.floerSobolevOperator q Ju Ksu Ktu u).index +
            (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).index :=
  ω.eventually_isFredholm_and_index_floerSobolevOperator_preglue_of_eventually_eq hq
    (Jv := fun p ↦ J p.2) (Ksv := fun _ _ ↦ 0) (Ktv := fun p ↦ H p.2)
    hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx
    hdu (Eventually.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (Eventually.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩) (eventually_forall_nonneg_comp_add_eq hdu)
    hMu hMv hDu hDv

/-- **The kernel along a Floer cylinder glued to the positive end of domain-dependent data.** Under
the hypotheses of `eventually_exists_rightInverse_floerSobolevOperator_preglue_comp_add` on `u` and
`v`, for a finite exponent `1 ≤ q`, suppose that the coefficients of the linearized operators along
`u` and `v` are essentially bounded and that the realizations `D_u` and `D_v` also have
finite-dimensional kernels. Then for every large `R` the kernel of the realization along the
pre-glued map `w_R` for the translated data `(J_u, K_s^u, K_t^u)(s + R, t)` is finite-dimensional,
and `dim ker D_{w_R} = dim ker D_u + dim ker D_v`. -/
theorem eventually_finiteDimensional_and_finrank_ker_floerSobolevOperator_preglue_comp_add
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (ω : SymplecticForm V) (hq : q ≠ ∞)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hMu : MemLp (ω.floerJetCoeff Ju Ksu Ktu u) ∞ stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v) ∞
      stripMeasure)
    {Qu Qv : Lp V q stripMeasure →L[ℝ] W1p V q}
    (hQu : (ω.floerSobolevOperator q Ju Ksu Ktu u).comp Qu = ContinuousLinearMap.id ℝ _)
    (hQv : (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
      ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerSobolevOperator q Ju Ksu Ktu u).ker]
    [FiniteDimensional ℝ
      (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).ker] :
    ∀ᶠ R in atTop,
      FiniteDimensional ℝ (ω.floerSobolevOperator q (fun z ↦ Ju (z + (R, 0)))
          (fun z ↦ Ksu (z + (R, 0))) (fun z ↦ Ktu (z + (R, 0))) (preglue x u v R)).ker ∧
        Module.finrank ℝ (ω.floerSobolevOperator q (fun z ↦ Ju (z + (R, 0)))
            (fun z ↦ Ksu (z + (R, 0))) (fun z ↦ Ktu (z + (R, 0))) (preglue x u v R)).ker =
          Module.finrank ℝ (ω.floerSobolevOperator q Ju Ksu Ktu u).ker +
            Module.finrank ℝ (ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0)
              (fun p ↦ H p.2) v).ker :=
  ω.eventually_finiteDimensional_and_finrank_ker_floerSobolevOperator_preglue_of_eventually_eq hq
    (Jv := fun p ↦ J p.2) (Ksv := fun _ _ ↦ 0) (Ktv := fun p ↦ H p.2)
    hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx
    hdu (Eventually.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (Eventually.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩) (eventually_forall_nonneg_comp_add_eq hdu)
    hMu hMv hQu hQv

/-- **The kernel along a Floer cylinder glued to the positive end of domain-dependent data, from
the kernels of the pieces.** Under the hypotheses of
`eventually_exists_rightInverse_floerSobolevOperator_preglue_comp_add` on `u` and `v`, for a finite
exponent `1 ≤ q`, if the coefficients of the linearized operators along `u` and `v` are essentially
bounded, stabilize `D_u` and `D_v` by maps `ιᵢ : Sᵢ → L^q` whose sections vanish for `s > T` and
for `s < -T` respectively, so that the stabilized operators `(ξ, σ) ↦ D_u ξ + ι₁ σ` and
`(ξ, σ) ↦ D_v ξ + ι₂ σ` have bounded linear right inverses and finite-dimensional kernels `E₁` and
`E₂`. Then for every bound `C` and every large gluing parameter `R`, the kernel of the stabilized
operator `A'_R` along the pre-glued map `w_R`, for the translated data
`(J_u, K_s^u, K_t^u)(s + R, t)`, is a copy of `E₁ × E₂`: through the gluing map
`TauCeti.StripSobolev.gluingKerMap` of a right inverse `Q` of the stabilized operator `A_R` of the
glued coefficient field, followed by the projection `ξ ↦ ξ - Q' (A'_R ξ)` for a right inverse `Q'`
of `A'_R`, both of norm at most `C`. -/
theorem eventually_forall_projKerOfRightInverse_gluingKerMap_bijective_preglue_comp_add
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (ω : SymplecticForm V) (hq : q ≠ ∞)
    (hJ : ContDiff ℝ 1 (uncurry J)) (hH : ContDiff ℝ 2 (uncurry H)) (hJp : Periodic J 1)
    (hHp : Periodic H 1) (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hux : TendstoUniformly (fun s t ↦ u (s, t)) x atTop)
    (hdux : TendstoUniformly (fun s t ↦ fderiv ℝ u (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atTop)
    (hvx : TendstoUniformly (fun s t ↦ v (s, t)) x atBot)
    (hdvx : TendstoUniformly (fun s t ↦ fderiv ℝ v (s, t))
      (fun t ↦ (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))) atBot)
    (hdu : ∀ᶠ s in atTop, ∀ t, Ju (s, t) = J t ∧ Ksu (s, t) = 0 ∧ Ktu (s, t) = H t)
    (hMu : MemLp (ω.floerJetCoeff Ju Ksu Ktu u) ∞ stripMeasure)
    (hMv : MemLp (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v) ∞
      stripMeasure)
    {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂]
    [NormedSpace ℝ S₂] {ι₁ : S₁ →L[ℝ] Lp V q stripMeasure} {ι₂ : S₂ →L[ℝ] Lp V q stripMeasure}
    {T : ℝ} (hι₁ : ∀ σ, ∀ᵐ z ∂stripMeasure, T < z.1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ z ∂stripMeasure, z.1 < -T → ι₂ σ z = 0)
    {Q₁ : Lp V q stripMeasure →L[ℝ] W1p V q × S₁} {Q₂ : Lp V q stripMeasure →L[ℝ] W1p V q × S₂}
    (hQ₁ : ((ω.floerSobolevOperator q Ju Ksu Ktu u).coprod ι₁).comp Q₁ =
      ContinuousLinearMap.id ℝ _)
    (hQ₂ : ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).coprod
      ι₂).comp Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ ((ω.floerSobolevOperator q Ju Ksu Ktu u).coprod ι₁).ker]
    [FiniteDimensional ℝ
      ((ω.floerSobolevOperator q (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v).coprod ι₂).ker]
    (C : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q : Lp V q stripMeasure →L[ℝ] W1p V q × (S₁ × S₂))
        (hQ : Function.RightInverse Q (((jetOperator q stripMeasure (uncurry (gluedCoeff
          (curry (ω.floerJetCoeff Ju Ksu Ktu u))
          (curry (ω.floerJetCoeff (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v)) R))).comp
            (W1p V q).subtypeL).coprod (gluedStabilizer ι₁ ι₂ R)))
        (Q' : Lp V q stripMeasure →L[ℝ] W1p V q × (S₁ × S₂))
        (hQ' : Function.RightInverse Q' ((ω.floerSobolevOperator q (fun z ↦ Ju (z + (R, 0)))
          (fun z ↦ Ksu (z + (R, 0))) (fun z ↦ Ktu (z + (R, 0))) (preglue x u v R)).coprod
            (gluedStabilizer ι₁ ι₂ R))),
        ‖Q‖ ≤ C → ‖Q'‖ ≤ C →
        Function.Bijective fun k ↦ ((ω.floerSobolevOperator q (fun z ↦ Ju (z + (R, 0)))
          (fun z ↦ Ksu (z + (R, 0))) (fun z ↦ Ktu (z + (R, 0))) (preglue x u v R)).coprod
            (gluedStabilizer ι₁ ι₂ R)).projKerOfRightInverse Q' hQ'
              (gluingKerMap hQ k : W1p V q × (S₁ × S₂)) :=
  ω.eventually_forall_projKerOfRightInverse_gluingKerMap_bijective_preglue_of_eventually_eq hq
    (Jv := fun p ↦ J p.2) (Ksv := fun _ _ ↦ 0) (Ktv := fun p ↦ H p.2)
    hJ hH hJp hHp hx hxp hu hv hux hdux hvx hdvx
    hdu (Eventually.of_forall fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
    (Eventually.of_forall fun _ _ _ ↦ ⟨rfl, rfl, rfl⟩) (eventually_forall_nonneg_comp_add_eq hdu)
    hMu hMv hι₁ hι₂ hQ₁ hQ₂ C

end TauCeti.SymplecticForm
