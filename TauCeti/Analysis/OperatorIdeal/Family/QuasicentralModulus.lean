/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Positive.Basic
public import TauCeti.Analysis.OperatorIdeal.Family.Lorentz
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.Normed.Operator.FiniteDimensional

/-!
# Voiculescu's quasicentral modulus

Let `Φ` be an operator-ideal family and `t = (t_j)` a family of bounded operators on a Hilbert
space `H`. The finite-rank positive contractions `0 ≤ B ≤ 1` on `H` form a directed set for the
Loewner order: two of them lie below the orthogonal projection onto the sum of their ranges. The
**quasicentral modulus** of `t` with respect to `Φ` is the liminf, along this directed set,

`k_Φ(t) = liminf_B sup_j Φ([B, t_j])`.

For the Lorentz ideal `Φ = L^(p,1)` and a finite tuple of self-adjoint operators this is
Voiculescu's modulus `k_(p,1)(t)`, which measures the obstruction to diagonalizing `t` modulo
`L^(p,1)`: his multiplicity formula expresses `k_(p,1)(t)^p` through the absolutely continuous
part of the joint spectral measure of a commuting tuple, and Connes uses it to bound spectral
multiplicities in the reconstruction of a manifold from a commutative spectral triple. The
liminf is taken along the order filter, not as an infimum: the infimum over all cutoffs would be
`0` for every tuple, attained at `B = 0`.

## Main definitions

* `TauCeti.finiteRankPositiveContractions 𝕜 H`: the finite-rank `B` with `0 ≤ B ≤ 1`.
* `TauCeti.finiteRankCutoffFilter 𝕜 H`: the order filter of the finite-rank positive
  contractions, the image of `atTop` on the directed set.
* `TauCeti.quasicentralModulus Φ t`: the quasicentral modulus `k_Φ(t)`.

## Main results

* `TauCeti.directedOn_finiteRankPositiveContractions`: the finite-rank positive contractions are
  directed, with the orthogonal projections onto finite-dimensional subspaces cofinal
  (`TauCeti.starProjection_mem_finiteRankPositiveContractions`).
* `TauCeti.mem_finiteRankCutoffFilter_iff`: the sets of the order filter are those containing
  every cutoff above some cutoff `B₀`.
* `TauCeti.quasicentralModulus_le_of_forall_exists`,
  `TauCeti.le_quasicentralModulus_of_exists_forall`: upper and lower bounds for `k_Φ(t)` from
  estimates on the cutoffs above a given cutoff.
* `TauCeti.quasicentralModulus_eq_zero_of_finiteDimensional`: on a finite-dimensional space the
  cutoff `1` is admissible and `k_Φ(t) = 0`.
* `TauCeti.quasicentralModulus_conjStarAlgEquiv`: unitary invariance, `k_Φ(U t U⁻¹) = k_Φ(t)` for
  every isometric isomorphism `U` of Hilbert spaces.
* `TauCeti.quasicentralModulus_mono`: a larger gauge gives a larger modulus.
* `TauCeti.quasicentralModulus_le_liminf_of_tendsto`: if `Φ` is finite on finite-rank operators
  and finite-rank positive contractions `R_a` converge strongly to `1` along any filter, then
  `k_Φ(t) ≤ liminf_a sup_j Φ([R_a, t_j])` for a finite family `t`. Strong convergence alone does
  not make `R_a` cofinal in the order filter; the proof replaces `R_a` by
  `P + (1 - P) R_a (1 - P)`, which lies above a given finite-rank projection `P` and differs
  from `R_a` by an operator of gauge at most `2 Φ(P) ‖(1 - R_a) P‖ → 0`.
* `TauCeti.quasicentralModulus_lorentz_le_liminf_of_tendsto`: the same bound for `k_(p,1)`.

## References

* D. Voiculescu, *Some results on norm-ideal perturbations of Hilbert space operators*,
  J. Operator Theory 2 (1979), §1.
* A. Connes, *On the spectral characterization of manifolds*, J. Noncommut. Geom. 7 (2013), §9.
-/

public section

open ContinuousLinearMap Filter Topology
open scoped ENNReal

universe u v w

namespace TauCeti

variable {𝕜 : Type u} [RCLike 𝕜]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

variable (𝕜 H) in
/-- The finite-rank positive contractions `0 ≤ B ≤ 1` (in the Loewner order) on a Hilbert
space `H`. -/
def finiteRankPositiveContractions : Set (H →L[𝕜] H) :=
  {B | B ∈ finiteRankOperators 𝕜 H ∧ 0 ≤ B ∧ B ≤ 1}

/-- Membership in the finite-rank positive contractions. -/
@[simp]
theorem mem_finiteRankPositiveContractions {B : H →L[𝕜] H} :
    B ∈ finiteRankPositiveContractions 𝕜 H ↔ B ∈ finiteRankOperators 𝕜 H ∧ 0 ≤ B ∧ B ≤ 1 :=
  Iff.rfl

/-- The zero operator is a finite-rank positive contraction. -/
theorem zero_mem_finiteRankPositiveContractions :
    (0 : H →L[𝕜] H) ∈ finiteRankPositiveContractions 𝕜 H :=
  ⟨zero_mem _, le_rfl, nonneg_iff_isPositive.2 isPositive_one⟩

/-- The orthogonal projection onto a finite-dimensional subspace is a finite-rank positive
contraction. -/
theorem starProjection_mem_finiteRankPositiveContractions (K : Submodule 𝕜 H)
    [FiniteDimensional 𝕜 K] : K.starProjection ∈ finiteRankPositiveContractions 𝕜 H := by
  refine ⟨?_, nonneg_iff_isPositive.2 (.of_isStarProjection isStarProjection_starProjection), ?_⟩
  · rw [mem_finiteRankOperators, LinearMap.HasFiniteRange]
    rw [K.range_starProjection]
    exact Module.Finite.iff_fg.1 inferInstance
  · simpa [Submodule.starProjection_top'] using
      (Submodule.starProjection_le_starProjection_iff (U := K) (V := ⊤)).2 le_top

/-- **Directedness of the cutoffs.** Two finite-rank positive contractions lie below the orthogonal
projection onto the sum of their ranges. -/
theorem directedOn_finiteRankPositiveContractions :
    DirectedOn (· ≤ ·) (finiteRankPositiveContractions 𝕜 H) := by
  intro B₁ hB₁ B₂ hB₂
  set K := LinearMap.range (B₁ : H →ₗ[𝕜] H) ⊔ LinearMap.range (B₂ : H →ₗ[𝕜] H)
  have : FiniteDimensional 𝕜 K := Module.Finite.iff_fg.2
    ((mem_finiteRankOperators.1 hB₁.1).sup (mem_finiteRankOperators.1 hB₂.1))
  exact ⟨K.starProjection, starProjection_mem_finiteRankPositiveContractions K,
    le_starProjection_of_range_le hB₁.2.2 K le_sup_left,
    le_starProjection_of_range_le hB₂.2.2 K le_sup_right⟩

instance : Nonempty (finiteRankPositiveContractions 𝕜 H) :=
  ⟨⟨0, zero_mem_finiteRankPositiveContractions⟩⟩

instance : IsDirectedOrder (finiteRankPositiveContractions 𝕜 H) where
  directed B₁ B₂ :=
    let ⟨B, hB, h₁, h₂⟩ := directedOn_finiteRankPositiveContractions B₁.val B₁.property B₂.val
      B₂.property
    ⟨⟨B, hB⟩, h₁, h₂⟩

variable (𝕜 H) in
/-- The order filter of the finite-rank positive contractions on `H`: the image of `atTop` on
the directed set `TauCeti.finiteRankPositiveContractions 𝕜 H`. Its sets are those containing every
cutoff above some cutoff (`TauCeti.mem_finiteRankCutoffFilter_iff`). -/
def finiteRankCutoffFilter : Filter (H →L[𝕜] H) :=
  map Subtype.val (atTop : Filter (finiteRankPositiveContractions 𝕜 H))

/-- A set belongs to the order filter of cutoffs exactly when it contains every finite-rank positive
contraction above some finite-rank positive contraction `B₀`. -/
theorem mem_finiteRankCutoffFilter_iff {s : Set (H →L[𝕜] H)} :
    s ∈ finiteRankCutoffFilter 𝕜 H ↔ ∃ B₀ ∈ finiteRankPositiveContractions 𝕜 H,
      ∀ B ∈ finiteRankPositiveContractions 𝕜 H, B₀ ≤ B → B ∈ s := by
  simp [finiteRankCutoffFilter, mem_atTop_sets]

instance : (finiteRankCutoffFilter 𝕜 H).NeBot :=
  map_neBot

/-- On a finite-dimensional space the identity is the largest cutoff, so the order filter is the
principal filter at `1`. -/
theorem finiteRankCutoffFilter_eq_pure_one [FiniteDimensional 𝕜 H] :
    finiteRankCutoffFilter 𝕜 H = pure 1 := by
  have h1 : (1 : H →L[𝕜] H) ∈ finiteRankPositiveContractions 𝕜 H :=
    ⟨mem_finiteRankOperators.2 .of_finite_dom, nonneg_iff_isPositive.2 isPositive_one, le_rfl⟩
  ext s
  rw [mem_finiteRankCutoffFilter_iff, mem_pure]
  exact ⟨fun ⟨B₀, hB₀, h⟩ ↦ h 1 h1 hB₀.2.2,
    fun hs ↦ ⟨1, h1, fun B hB h1B ↦ le_antisymm hB.2.2 h1B ▸ hs⟩⟩

/-- The **quasicentral modulus** `k_Φ(t) = liminf_B sup_j Φ([B, t_j])` of a family `t` of bounded
operators on `H`, for an operator-ideal family `Φ`, where `B` runs through the finite-rank positive
contractions ordered by the Loewner order (`TauCeti.finiteRankCutoffFilter`). For the Lorentz
family `L^(p,1)` and a finite tuple of self-adjoint operators this is Voiculescu's `k_(p,1)(t)`. -/
noncomputable def quasicentralModulus (Φ : OperatorIdealFamily.{u, v, v} 𝕜) {ι : Type*}
    (t : ι → H →L[𝕜] H) : ℝ≥0∞ :=
  liminf (fun B ↦ ⨆ j, Φ.gauge ⁅B, t j⁆) (finiteRankCutoffFilter 𝕜 H)

/-- Unfolding lemma for `TauCeti.quasicentralModulus`. -/
theorem quasicentralModulus_def (Φ : OperatorIdealFamily.{u, v, v} 𝕜) {ι : Type*}
    (t : ι → H →L[𝕜] H) :
    quasicentralModulus Φ t =
      liminf (fun B ↦ ⨆ j, Φ.gauge ⁅B, t j⁆) (finiteRankCutoffFilter 𝕜 H) :=
  (rfl)

/-- **Upper bound from cutoff estimates.** If above every cutoff `B₀` there is a cutoff `B` with
`sup_j Φ([B, t_j]) ≤ c`, then `k_Φ(t) ≤ c`. -/
theorem quasicentralModulus_le_of_forall_exists {Φ : OperatorIdealFamily.{u, v, v} 𝕜} {ι : Type*}
    {t : ι → H →L[𝕜] H} {c : ℝ≥0∞}
    (h : ∀ B₀ ∈ finiteRankPositiveContractions 𝕜 H, ∃ B ∈ finiteRankPositiveContractions 𝕜 H,
      B₀ ≤ B ∧ ⨆ j, Φ.gauge ⁅B, t j⁆ ≤ c) :
    quasicentralModulus Φ t ≤ c := by
  refine liminf_le_of_frequently_le' (frequently_iff.2 fun {U} hU ↦ ?_)
  obtain ⟨B₀, hB₀, hU⟩ := mem_finiteRankCutoffFilter_iff.1 hU
  obtain ⟨B, hB, hB₀B, hBc⟩ := h B₀ hB₀
  exact ⟨B, hU B hB hB₀B, hBc⟩

/-- **Lower bound from cutoff estimates.** If `c ≤ sup_j Φ([B, t_j])` for every cutoff `B` above
some cutoff `B₀`, then `c ≤ k_Φ(t)`. -/
theorem le_quasicentralModulus_of_exists_forall {Φ : OperatorIdealFamily.{u, v, v} 𝕜} {ι : Type*}
    {t : ι → H →L[𝕜] H} {c : ℝ≥0∞}
    (h : ∃ B₀ ∈ finiteRankPositiveContractions 𝕜 H, ∀ B ∈ finiteRankPositiveContractions 𝕜 H,
      B₀ ≤ B → c ≤ ⨆ j, Φ.gauge ⁅B, t j⁆) :
    c ≤ quasicentralModulus Φ t :=
  le_liminf_of_le (by isBoundedDefault) (mem_finiteRankCutoffFilter_iff.2 h)

/-- On a finite-dimensional space the cutoff `1` is admissible and commutes with everything, so
the quasicentral modulus vanishes. -/
@[simp]
theorem quasicentralModulus_eq_zero_of_finiteDimensional [FiniteDimensional 𝕜 H]
    (Φ : OperatorIdealFamily.{u, v, v} 𝕜) {ι : Type*} (t : ι → H →L[𝕜] H) :
    quasicentralModulus Φ t = 0 := by
  rw [quasicentralModulus_def, finiteRankCutoffFilter_eq_pure_one, liminf_pure]
  simp [Ring.lie_def]

/-- The quasicentral modulus is monotone in the gauge. -/
theorem quasicentralModulus_mono {Φ Ψ : OperatorIdealFamily.{u, v, v} 𝕜}
    (h : ∀ T : H →L[𝕜] H, Φ.gauge T ≤ Ψ.gauge T) {ι : Type*} (t : ι → H →L[𝕜] H) :
    quasicentralModulus Φ t ≤ quasicentralModulus Ψ t :=
  liminf_le_liminf (.of_forall fun _ ↦ iSup_mono fun _ ↦ h _)

section Conj

variable {K : Type v} [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- Conjugation by an isometric isomorphism of Hilbert spaces preserves the finite-rank positive
contractions. -/
theorem conjStarAlgEquiv_mem_finiteRankPositiveContractions_iff (e : H ≃ₗᵢ[𝕜] K)
    {B : H →L[𝕜] H} :
    e.conjStarAlgEquiv B ∈ finiteRankPositiveContractions 𝕜 K ↔
      B ∈ finiteRankPositiveContractions 𝕜 H := by
  have hrank : e.conjStarAlgEquiv B ∈ finiteRankOperators 𝕜 K ↔ B ∈ finiteRankOperators 𝕜 H := by
    simp only [mem_finiteRankOperators, LinearMap.HasFiniteRange, ← Module.Finite.iff_fg]
    exact e.finiteDimensional_range_conjStarAlgEquiv_iff B
  simp only [mem_finiteRankPositiveContractions, hrank]
  rw [← map_zero e.conjStarAlgEquiv, ← map_one e.conjStarAlgEquiv,
    e.conjStarAlgEquiv_le_conjStarAlgEquiv_iff, e.conjStarAlgEquiv_le_conjStarAlgEquiv_iff]

/-- Conjugation by an isometric isomorphism of Hilbert spaces carries the order filter of cutoffs
on `H` to the order filter of cutoffs on `K`. -/
theorem map_conjStarAlgEquiv_finiteRankCutoffFilter (e : H ≃ₗᵢ[𝕜] K) :
    map e.conjStarAlgEquiv (finiteRankCutoffFilter 𝕜 H) = finiteRankCutoffFilter 𝕜 K := by
  ext s
  rw [mem_map, mem_finiteRankCutoffFilter_iff, mem_finiteRankCutoffFilter_iff]
  constructor
  · rintro ⟨B₀, hB₀, h⟩
    refine ⟨e.conjStarAlgEquiv B₀,
      (conjStarAlgEquiv_mem_finiteRankPositiveContractions_iff e).2 hB₀, fun C hC hC₀ ↦ ?_⟩
    obtain ⟨B, rfl⟩ := e.conjStarAlgEquiv.surjective C
    exact h B ((conjStarAlgEquiv_mem_finiteRankPositiveContractions_iff e).1 hC)
      (e.conjStarAlgEquiv_le_conjStarAlgEquiv_iff.1 hC₀)
  · rintro ⟨C₀, hC₀, h⟩
    obtain ⟨B₀, rfl⟩ := e.conjStarAlgEquiv.surjective C₀
    exact ⟨B₀, (conjStarAlgEquiv_mem_finiteRankPositiveContractions_iff e).1 hC₀,
      fun B hB hB₀ ↦ h _ ((conjStarAlgEquiv_mem_finiteRankPositiveContractions_iff e).2 hB)
        (e.conjStarAlgEquiv_le_conjStarAlgEquiv_iff.2 hB₀)⟩

/-- **Unitary invariance.** Conjugating every operator of the family by an isometric isomorphism
of Hilbert spaces does not change the quasicentral modulus. -/
@[simp]
theorem quasicentralModulus_conjStarAlgEquiv (Φ : OperatorIdealFamily.{u, v, v} 𝕜)
    (e : H ≃ₗᵢ[𝕜] K) {ι : Type*} (t : ι → H →L[𝕜] H) :
    quasicentralModulus Φ (fun j ↦ e.conjStarAlgEquiv (t j)) = quasicentralModulus Φ t := by
  rw [quasicentralModulus_def, quasicentralModulus_def,
    ← map_conjStarAlgEquiv_finiteRankCutoffFilter e, ← liminf_comp]
  congr 1
  ext B
  simp only [Function.comp_apply, Ring.lie_def, ← map_mul, ← map_sub, Φ.gauge_conjStarAlgEquiv]

end Conj

section Cutoff

variable (K : Submodule 𝕜 H) [FiniteDimensional 𝕜 K] {R : H →L[𝕜] H}

/-- The modified cutoff `P + (1 - P) R (1 - P)` is again a finite-rank positive contraction. -/
private theorem starProjection_add_mem_finiteRankPositiveContractions
    (hR : R ∈ finiteRankPositiveContractions 𝕜 H) :
    K.starProjection + (1 - K.starProjection) * R * (1 - K.starProjection) ∈
      finiteRankPositiveContractions 𝕜 H := by
  have hP := starProjection_mem_finiteRankPositiveContractions K
  obtain ⟨hRr, hR0, hR1⟩ := hR
  have hQ := (Submodule.starProjection_orthogonal' K).symm
  refine ⟨add_mem hP.1 (mem_finiteRankOperators.2 ?_), ?_, ?_⟩
  · exact ((mem_finiteRankOperators.1 hRr).comp_left _).comp_right _
  · refine add_nonneg hP.2.1 (nonneg_iff_isPositive.2 ?_)
    have := (nonneg_iff_isPositive.1 hR0).conj_starProjection Kᗮ
    rw [← hQ] at this
    simpa only [← mul_def, mul_assoc] using this
  · rw [ContinuousLinearMap.le_def]
    have := (ContinuousLinearMap.le_def.1 hR1).conj_starProjection Kᗮ
    rw [← hQ] at this
    convert this using 1
    have hPP : K.starProjection * K.starProjection = K.starProjection :=
      isStarProjection_starProjection.isIdempotentElem.eq
    simp only [← mul_def, mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, hPP]
    abel

private theorem starProjection_le_starProjection_add
    (hR : R ∈ finiteRankPositiveContractions 𝕜 H) :
    K.starProjection ≤ K.starProjection + (1 - K.starProjection) * R * (1 - K.starProjection) := by
  rw [ContinuousLinearMap.le_def, add_sub_cancel_left, ← Submodule.starProjection_orthogonal' K]
  simpa only [← mul_def, mul_assoc] using
    (nonneg_iff_isPositive.1 hR.2.1).conj_starProjection Kᗮ

/-- Replacing `R` by `P + (1 - P) R (1 - P)` changes the gauge by at most
`2 Φ(P) ‖(1 - R) P‖`. -/
private theorem gauge_starProjection_add_sub_le (Φ : OperatorIdealFamily.{u, v, v} 𝕜)
    (hR : R ∈ finiteRankPositiveContractions 𝕜 H) :
    Φ.gauge (K.starProjection + (1 - K.starProjection) * R * (1 - K.starProjection) - R) ≤
      2 * Φ.gauge K.starProjection * ‖(1 - R) * K.starProjection‖ₑ := by
  set P := K.starProjection
  have hP : P * P = P := isStarProjection_starProjection.isIdempotentElem.eq
  have hPsa : star P = P := isStarProjection_starProjection.isSelfAdjoint.star_eq
  have hRsa : star R = R := (nonneg_iff_isPositive.1 hR.2.1).isSelfAdjoint.star_eq
  have hdecomp : P + (1 - P) * R * (1 - P) - R = P * (1 - R) + (1 - P) * ((1 - R) * P) := by
    simp only [mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, hP]
    abel
  have h₁ : P * (1 - R) = P * (P * (1 - R)) := by rw [← mul_assoc, hP]
  have hnorm : ‖P * (1 - R)‖ₑ = ‖(1 - R) * P‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm, show P * (1 - R) = adjoint ((1 - R) * P) by
      rw [← star_eq_adjoint, star_mul, star_sub, star_one, hPsa, hRsa], adjoint.norm_map]
  have hQ : ‖(1 - P : H →L[𝕜] H)‖ ≤ 1 := by
    rw [← Submodule.starProjection_orthogonal']
    exact Submodule.starProjection_norm_le _
  rw [hdecomp]
  calc Φ.gauge (P * (1 - R) + (1 - P) * ((1 - R) * P))
      ≤ Φ.gauge (P * (1 - R)) + Φ.gauge ((1 - P) * ((1 - R) * P)) := Φ.gauge_add_le _ _
    _ ≤ Φ.gauge P * ‖(1 - R) * P‖ₑ + ‖(1 - R) * P‖ₑ * Φ.gauge P := by
        gcongr
        · rw [h₁, ← hnorm]
          exact Φ.gauge_comp_right_le P (P * (1 - R))
        · calc Φ.gauge ((1 - P) * ((1 - R) * P)) ≤ Φ.gauge ((1 - R) * P) :=
                Φ.gauge_comp_left_le_self hQ ((1 - R) * P)
            _ = Φ.gauge ((1 - R) * P * P) := by rw [mul_assoc, hP]
            _ ≤ ‖(1 - R) * P‖ₑ * Φ.gauge P := Φ.gauge_comp_left_le ((1 - R) * P) P
    _ = 2 * Φ.gauge P * ‖(1 - R) * P‖ₑ := by ring

omit [CompleteSpace H] in
/-- Strong convergence `R a → 1` is uniform on a finite-dimensional subspace:
`‖(1 - R a) P‖ → 0`. -/
private theorem tendsto_enorm_one_sub_mul_starProjection {α : Type*}
    {l : Filter α} {R : α → H →L[𝕜] H} (hRx : ∀ x, Tendsto (fun a ↦ R a x) l (𝓝 x)) :
    Tendsto (fun a ↦ ‖(1 - R a) * K.starProjection‖ₑ) l (𝓝 0) := by
  have : FiniteDimensional 𝕜 (LinearMap.range (K.starProjection : H →ₗ[𝕜] H)) := by
    rw [K.range_starProjection]
    infer_instance
  have h := tendsto_comp_of_tendsto_apply (T₀ := 1) hRx K.starProjection
  have h' := ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.1 h)
  rw [ENNReal.ofReal_zero] at h'
  exact h'.congr fun a ↦ by rw [ofReal_norm, ← eNorm_neg, neg_sub, sub_mul, mul_def, mul_def]

end Cutoff

/-- **Upper bound from strongly convergent cutoffs.** Let `Φ` be finite on finite-rank operators
and `t` a finite family. If finite-rank positive contractions `R a` converge strongly to `1` along
a filter `l`, then `k_Φ(t) ≤ liminf_a sup_j Φ([R a, t_j])`, although strong convergence does not
make the `R a` cofinal among the cutoffs. -/
theorem quasicentralModulus_le_liminf_of_tendsto {Φ : OperatorIdealFamily.{u, v, v} 𝕜}
    (hΦ : ∀ T ∈ finiteRankOperators 𝕜 H, Φ.gauge T ≠ ∞) {ι : Type*} [Finite ι]
    (t : ι → H →L[𝕜] H) {α : Type*} {l : Filter α} {R : α → H →L[𝕜] H}
    (hR : ∀ᶠ a in l, R a ∈ finiteRankPositiveContractions 𝕜 H)
    (hRx : ∀ x, Tendsto (fun a ↦ R a x) l (𝓝 x)) :
    quasicentralModulus Φ t ≤ liminf (fun a ↦ ⨆ j, Φ.gauge ⁅R a, t j⁆) l := by
  cases nonempty_fintype ι
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  -- For each finite-rank projection `P`, the cutoff `P + (1 - P) R a (1 - P)` lies above `P` and
  -- differs from `R a` by an operator of gauge at most `2 Φ(P) ‖(1 - R a) P‖ → 0`.
  -- Above a cutoff `B₀` lies the projection `P` onto the range of `B₀`.
  refine quasicentralModulus_le_of_forall_exists fun B₀ hB₀ ↦ ?_
  set K := LinearMap.range (B₀ : H →ₗ[𝕜] H)
  have : FiniteDimensional 𝕜 K := Module.Finite.iff_fg.2 (mem_finiteRankOperators.1 hB₀.1)
  set P := K.starProjection
  have hB₀P : B₀ ≤ P := le_starProjection_of_range_le hB₀.2.2 K le_rfl
  -- Frequently along `l` the cutoff `R a` beats `b' < b`, and eventually the error made by
  -- replacing `R a` with `P + (1 - P) R a (1 - P)` is below `b - b'`.
  obtain ⟨b', hb', hb'b⟩ := exists_between hb
  have hfreq : ∃ᶠ a in l, ⨆ j, Φ.gauge ⁅R a, t j⁆ < b' := frequently_lt_of_liminf_lt (by
    isBoundedDefault) hb'
  set c : ℝ≥0∞ := 2 * (∑ j, ‖t j‖ₑ) * (2 * Φ.gauge P) with hc_def
  have hc : c ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.sum_ne_top.2 fun j _ ↦ eNorm_ne_top))
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (hΦ P (starProjection_mem_finiteRankPositiveContractions K).1))
  have herr : Tendsto (fun a ↦ c * ‖(1 - R a) * P‖ₑ) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (tendsto_enorm_one_sub_mul_starProjection K hRx)
      (.inr hc)
  have hev := herr.eventually (gt_mem_nhds (tsub_pos_of_lt hb'b))
  obtain ⟨a, hfa, hRa, hea⟩ := (hfreq.and_eventually (hR.and hev)).exists
  set R' := P + (1 - P) * R a * (1 - P)
  refine ⟨R', starProjection_add_mem_finiteRankPositiveContractions K hRa,
    hB₀P.trans (starProjection_le_starProjection_add K hRa), ?_⟩
  have hD := gauge_starProjection_add_sub_le K Φ hRa
  calc ⨆ j, Φ.gauge ⁅R', t j⁆ ≤ b' + c * ‖(1 - R a) * P‖ₑ := iSup_le fun j ↦ ?_
    _ ≤ b' + (b - b') := by gcongr
    _ = b := add_tsub_cancel_of_le hb'b.le
  calc Φ.gauge ⁅R', t j⁆ = Φ.gauge (⁅R a, t j⁆ + ⁅R' - R a, t j⁆) := by
        congr 1
        simp only [Ring.lie_def]
        noncomm_ring
    _ ≤ Φ.gauge ⁅R a, t j⁆ + 2 * ‖t j‖ₑ * Φ.gauge (R' - R a) :=
        (Φ.gauge_add_le _ _).trans (by gcongr; exact Φ.gauge_lie_le _ _)
    _ ≤ b' + 2 * (∑ j, ‖t j‖ₑ) * (2 * Φ.gauge P * ‖(1 - R a) * P‖ₑ) := by
        gcongr
        · exact (le_iSup (fun j ↦ Φ.gauge ⁅R a, t j⁆) j).trans hfa.le
        · exact Finset.single_le_sum (f := fun j ↦ ‖t j‖ₑ) (fun _ _ ↦ zero_le)
            (Finset.mem_univ j)
    _ = b' + c * ‖(1 - R a) * P‖ₑ := by rw [hc_def]; ring

/-- **Upper bound for `k_(p,1)` from strongly convergent cutoffs.** If finite-rank positive
contractions `R a` converge strongly to `1`, then for a finite family `t`,
`k_(p,1)(t) ≤ liminf_a sup_j ‖[R a, t_j]‖_(p,1)`. -/
theorem quasicentralModulus_lorentz_le_liminf_of_tendsto (p : ℝ) (hp : 1 ≤ p) {ι : Type*}
    [Finite ι] (t : ι → H →L[𝕜] H) {α : Type*} {l : Filter α} {R : α → H →L[𝕜] H}
    (hR : ∀ᶠ a in l, R a ∈ finiteRankPositiveContractions 𝕜 H)
    (hRx : ∀ x, Tendsto (fun a ↦ R a x) l (𝓝 x)) :
    quasicentralModulus (OperatorIdealFamily.lorentz 𝕜 p hp) t ≤
      liminf (fun a ↦ ⨆ j, (OperatorIdealFamily.lorentz 𝕜 p hp).gauge ⁅R a, t j⁆) l :=
  quasicentralModulus_le_liminf_of_tendsto
    (fun _ hT ↦ (OperatorIdealFamily.gauge_lorentz_lt_top_of_hasFiniteRange p hp
      (mem_finiteRankOperators.1 hT)).ne) t hR hRx

end TauCeti
