/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Positive.Basic
public import TauCeti.Analysis.InnerProductSpace.Projection.ExtendByZero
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
  (`Submodule.starProjection_mem_finiteRankPositiveContractions`).
* `TauCeti.mem_finiteRankCutoffFilter_iff`: the sets of the order filter are those containing
  every cutoff above some cutoff `B₀`.
* `TauCeti.quasicentralModulus_le_of_forall_exists`,
  `TauCeti.le_quasicentralModulus_of_exists_forall`: upper and lower bounds for `k_Φ(t)` from
  estimates on the cutoffs above a given cutoff; conversely
  `TauCeti.exists_le_lt_of_quasicentralModulus_lt` finds, above every cutoff, a cutoff whose
  estimate is below any `b > k_Φ(t)`.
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
* `TauCeti.OperatorIdealFamily.gauge_orthogonalProjectionOnto_comp_comp_subtypeL_le`,
  `TauCeti.OperatorIdealFamily.gauge_extendByZero`: compression to complete subspaces does not
  increase an operator-ideal gauge, and extension by zero from a complete subspace preserves it.
* `TauCeti.quasicentralModulus_orthogonalProjectionOnto_comp_comp_subtypeL_le`: if a complete
  subspace `U` reduces every `t_j`, that is, every `t_j` commutes with the orthogonal projection
  onto `U`, then the restrictions `t_j|_U = U.orthogonalProjectionOnto ∘L t_j ∘L U.subtypeL`
  satisfy `k_Φ(t|_U) ≤ k_Φ(t)`. A cutoff on `U` extends by zero to a cutoff on `H`, and a cutoff
  on `H` compresses to a cutoff on `U` with no larger commutator gauges.
* `TauCeti.quasicentralModulus_le_orthogonalProjectionOnto_comp_comp_subtypeL_add_orthogonal`:
  for such `U`, the direct sum `t = t|_U ⊕ t|_Uᗮ` satisfies
  `k_Φ(t) ≤ k_Φ(t|_U) + k_Φ(t|_Uᗮ)`. The cutoffs that are block diagonal for `H = U ⊕ Uᗮ` are
  cofinal: a cutoff lies below the sum of the projections onto the images of its range in `U` and
  in `Uᗮ` (`Submodule.exists_le_extendByZero_add_extendByZero_orthogonal`).
* `quasicentralModulus_orthogonalProjectionOnto_comp_comp_subtypeL_of_finiteDimensional_orthogonal`:
  a finite-dimensional reducing summand does not change the modulus.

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
theorem _root_.Submodule.starProjection_mem_finiteRankPositiveContractions
    (K : Submodule 𝕜 H) [FiniteDimensional 𝕜 K] :
    K.starProjection ∈ finiteRankPositiveContractions 𝕜 H := by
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
  exact ⟨K.starProjection, K.starProjection_mem_finiteRankPositiveContractions,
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

/-- If `k_Φ(t) < b`, then above every cutoff `B₀` lies a cutoff `B` with
`sup_j Φ([B, t_j]) < b`. -/
theorem exists_le_lt_of_quasicentralModulus_lt {Φ : OperatorIdealFamily.{u, v, v} 𝕜} {ι : Type*}
    {t : ι → H →L[𝕜] H} {b : ℝ≥0∞} (h : quasicentralModulus Φ t < b) {B₀ : H →L[𝕜] H}
    (hB₀ : B₀ ∈ finiteRankPositiveContractions 𝕜 H) :
    ∃ B ∈ finiteRankPositiveContractions 𝕜 H, B₀ ≤ B ∧ ⨆ j, Φ.gauge ⁅B, t j⁆ < b := by
  rw [quasicentralModulus_def] at h
  obtain ⟨B, ⟨hB, hB₀B⟩, hBb⟩ := frequently_iff.1
    (frequently_lt_of_liminf_lt (by isBoundedDefault) h)
    (mem_finiteRankCutoffFilter_iff (s := {B | B ∈ finiteRankPositiveContractions 𝕜 H ∧ B₀ ≤ B}).2
      ⟨B₀, hB₀, fun B hB h ↦ ⟨hB, h⟩⟩)
  exact ⟨B, hB, hB₀B, hBb⟩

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
theorem _root_.LinearIsometryEquiv.conjStarAlgEquiv_mem_finiteRankPositiveContractions_iff
    (e : H ≃ₗᵢ[𝕜] K) {B : H →L[𝕜] H} :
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
theorem _root_.LinearIsometryEquiv.map_conjStarAlgEquiv_finiteRankCutoffFilter
    (e : H ≃ₗᵢ[𝕜] K) :
    map e.conjStarAlgEquiv (finiteRankCutoffFilter 𝕜 H) = finiteRankCutoffFilter 𝕜 K := by
  ext s
  rw [mem_map, mem_finiteRankCutoffFilter_iff, mem_finiteRankCutoffFilter_iff]
  constructor
  · rintro ⟨B₀, hB₀, h⟩
    refine ⟨e.conjStarAlgEquiv B₀,
      e.conjStarAlgEquiv_mem_finiteRankPositiveContractions_iff.2 hB₀, fun C hC hC₀ ↦ ?_⟩
    obtain ⟨B, rfl⟩ := e.conjStarAlgEquiv.surjective C
    exact h B (e.conjStarAlgEquiv_mem_finiteRankPositiveContractions_iff.1 hC)
      (e.conjStarAlgEquiv_le_conjStarAlgEquiv_iff.1 hC₀)
  · rintro ⟨C₀, hC₀, h⟩
    obtain ⟨B₀, rfl⟩ := e.conjStarAlgEquiv.surjective C₀
    exact ⟨B₀, e.conjStarAlgEquiv_mem_finiteRankPositiveContractions_iff.1 hC₀,
      fun B hB hB₀ ↦ h _ (e.conjStarAlgEquiv_mem_finiteRankPositiveContractions_iff.2 hB)
        (e.conjStarAlgEquiv_le_conjStarAlgEquiv_iff.2 hB₀)⟩

/-- **Unitary invariance.** Conjugating every operator of the family by an isometric isomorphism
of Hilbert spaces does not change the quasicentral modulus. -/
@[simp]
theorem quasicentralModulus_conjStarAlgEquiv (Φ : OperatorIdealFamily.{u, v, v} 𝕜)
    (e : H ≃ₗᵢ[𝕜] K) {ι : Type*} (t : ι → H →L[𝕜] H) :
    quasicentralModulus Φ (fun j ↦ e.conjStarAlgEquiv (t j)) = quasicentralModulus Φ t := by
  rw [quasicentralModulus_def, quasicentralModulus_def,
    ← e.map_conjStarAlgEquiv_finiteRankCutoffFilter, ← liminf_comp]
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
  have hP := K.starProjection_mem_finiteRankPositiveContractions
  obtain ⟨hRr, hR0, hR1⟩ := hR
  have hQ := (Submodule.starProjection_orthogonal' K).symm
  refine ⟨add_mem hP.1 (mem_finiteRankOperators.2 ?_), ?_, ?_⟩
  · exact ((mem_finiteRankOperators.1 hRr).comp_left _).comp_right _
  · exact add_nonneg hP.2.1 (one_sub_starProjection_mul_mul_nonneg K hR0)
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
    K.starProjection ≤ K.starProjection + (1 - K.starProjection) * R * (1 - K.starProjection) :=
  le_add_of_nonneg_right (one_sub_starProjection_mul_mul_nonneg K hR.2.1)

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
      (hΦ P K.starProjection_mem_finiteRankPositiveContractions.1))
  -- Strong convergence `R a → 1` is uniform on the finite-dimensional range of `P`.
  have : FiniteDimensional 𝕜 (LinearMap.range (P : H →ₗ[𝕜] H)) :=
    K.range_starProjection ▸ inferInstance
  have herr : Tendsto (fun a ↦ c * ‖(1 - R a) * P‖ₑ) l (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.1
      (tendsto_comp_of_tendsto_apply (T₀ := 1) hRx P))
    simpa using ENNReal.Tendsto.const_mul (h.congr fun a ↦ by
      rw [ofReal_norm, ← eNorm_neg, neg_sub, sub_mul, mul_def, mul_def]) (.inr hc)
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

namespace OperatorIdealFamily

section Compression

variable {E : Type v} {F : Type w}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- Compressing a bounded operator `T : E →L[𝕜] F` to complete subspaces `V` of `E` and `W` of
`F`, that is, passing to `W.orthogonalProjectionOnto ∘L T ∘L V.subtypeL`, does not increase an
operator-ideal gauge. -/
theorem gauge_orthogonalProjectionOnto_comp_comp_subtypeL_le
    (Φ : OperatorIdealFamily.{u, v, w} 𝕜) (W : Submodule 𝕜 F) [CompleteSpace W]
    (V : Submodule 𝕜 E) [CompleteSpace V] (T : E →L[𝕜] F) :
    Φ.gauge (W.orthogonalProjectionOnto ∘L T ∘L V.subtypeL) ≤ Φ.gauge T :=
  (Φ.gauge_comp_left_le_self W.orthogonalProjectionOnto_norm_le _).trans
    (Φ.gauge_comp_right_le_self _ (Submodule.norm_subtypeL_le V))

end Compression

/-- Extending an operator on a complete subspace `U` by zero on `Uᗮ` does not change its
operator-ideal gauge: `Φ(U.extendByZero S) = Φ(S)`. -/
@[simp]
theorem gauge_extendByZero (Φ : OperatorIdealFamily.{u, v, v} 𝕜) (U : Submodule 𝕜 H)
    [CompleteSpace U] (S : U →L[𝕜] U) : Φ.gauge (U.extendByZero S) = Φ.gauge S := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.extendByZero_def]
    exact (Φ.gauge_comp_left_le_self (Submodule.norm_subtypeL_le U) _).trans
      (Φ.gauge_comp_right_le_self S U.orthogonalProjectionOnto_norm_le)
  · simpa using Φ.gauge_orthogonalProjectionOnto_comp_comp_subtypeL_le U U (U.extendByZero S)

end OperatorIdealFamily

section Reducing

variable (Φ : OperatorIdealFamily.{u, v, v} 𝕜) {ι : Type*} {t : ι → H →L[𝕜] H}
variable {U : Submodule 𝕜 H} [CompleteSpace U]

/-- Extending a finite-rank positive contraction on a complete subspace `U` by zero on `Uᗮ` gives
a finite-rank positive contraction. -/
theorem _root_.Submodule.extendByZero_mem_finiteRankPositiveContractions {S : U →L[𝕜] U}
    (hS : S ∈ finiteRankPositiveContractions 𝕜 U) :
    U.extendByZero S ∈ finiteRankPositiveContractions 𝕜 H := by
  obtain ⟨hSr, hS0, hS1⟩ := hS
  refine ⟨mem_finiteRankOperators.2 ?_, by simpa using U.monotone_extendByZero hS0, ?_⟩
  · rw [Submodule.extendByZero_def]
    exact ((mem_finiteRankOperators.1 hSr).comp_right _).comp_left _
  · calc U.extendByZero S ≤ U.extendByZero 1 := U.monotone_extendByZero hS1
      _ = U.starProjection := U.extendByZero_one
      _ ≤ 1 := by
        simpa [Submodule.starProjection_top'] using
          (Submodule.starProjection_le_starProjection_iff (U := U) (V := ⊤)).2 le_top

/-- The compression of a finite-rank positive contraction to a complete subspace `U` is a
finite-rank positive contraction on `U`. -/
theorem
    _root_.Submodule.orthogonalProjectionOnto_comp_comp_subtypeL_mem_finiteRankPositiveContractions
    {B : H →L[𝕜] H} (hB : B ∈ finiteRankPositiveContractions 𝕜 H) :
    U.orthogonalProjectionOnto ∘L B ∘L U.subtypeL ∈ finiteRankPositiveContractions 𝕜 U := by
  obtain ⟨hBr, hB0, hB1⟩ := hB
  refine ⟨mem_finiteRankOperators.2 (((mem_finiteRankOperators.1 hBr).comp_right _).comp_left _),
    nonneg_iff_isPositive.2 ((nonneg_iff_isPositive.1 hB0).orthogonalProjectionOnto_comp U), ?_⟩
  simpa [one_def, U.orthogonalProjectionOnto_comp_subtypeL] using
    Submodule.orthogonalProjectionOnto_comp_comp_subtypeL_mono (U := U) hB1

variable (U) in
/-- **Cofinality of block-diagonal cutoffs.** Every finite-rank positive contraction on `H` lies
below the sum of the zero extensions of a finite-rank positive contraction on `U` and one on
`Uᗮ`: the cutoffs that are block diagonal for `H = U ⊕ Uᗮ` are cofinal. -/
theorem _root_.Submodule.exists_le_extendByZero_add_extendByZero_orthogonal {B₀ : H →L[𝕜] H}
    (hB₀ : B₀ ∈ finiteRankPositiveContractions 𝕜 H) :
    ∃ S₁ ∈ finiteRankPositiveContractions 𝕜 U, ∃ S₂ ∈ finiteRankPositiveContractions 𝕜 Uᗮ,
      B₀ ≤ U.extendByZero S₁ + Uᗮ.extendByZero S₂ := by
  -- Project the range of `B₀` onto `U` and onto `Uᗮ`; the two projections onto these
  -- finite-dimensional ranges extend by zero to orthogonal projections with sum fixing the
  -- range of `B₀`.
  set L₁ := LinearMap.range ((U.orthogonalProjectionOnto ∘L B₀ : H →L[𝕜] U) : H →ₗ[𝕜] U)
  set L₂ := LinearMap.range ((Uᗮ.orthogonalProjectionOnto ∘L B₀ : H →L[𝕜] Uᗮ) : H →ₗ[𝕜] Uᗮ)
  have : FiniteDimensional 𝕜 L₁ := Module.Finite.iff_fg.2
    ((mem_finiteRankOperators.1 hB₀.1).comp_left _)
  have : FiniteDimensional 𝕜 L₂ := Module.Finite.iff_fg.2
    ((mem_finiteRankOperators.1 hB₀.1).comp_left _)
  refine ⟨L₁.starProjection, L₁.starProjection_mem_finiteRankPositiveContractions,
    L₂.starProjection, L₂.starProjection_mem_finiteRankPositiveContractions, ?_⟩
  set R := U.extendByZero L₁.starProjection + Uᗮ.extendByZero L₂.starProjection
  have hR : IsStarProjection R :=
    (isStarProjection_starProjection.map U.extendByZero).add
      (isStarProjection_starProjection.map Uᗮ.extendByZero)
      (U.extendByZero_mul_extendByZero_orthogonal _ _)
  obtain ⟨_, hRR⟩ := isStarProjection_iff_eq_starProjection_range.1 hR
  rw [hRR]
  refine le_starProjection_of_range_le hB₀.2.2 _ ?_
  rintro _ ⟨y, rfl⟩
  refine ⟨B₀ y, ?_⟩
  have h₁ : (U.orthogonalProjectionOnto (B₀ y) : U) ∈ L₁ := ⟨y, rfl⟩
  have h₂ : (Uᗮ.orthogonalProjectionOnto (B₀ y) : Uᗮ) ∈ L₂ := ⟨y, rfl⟩
  -- `R x = P_{L₁} (π_U x) + P_{L₂} (π_{Uᗮ} x) = π_U x + π_{Uᗮ} x = x` for `x = B₀ y`.
  simp [R, L₁.starProjection_eq_self_iff.2 h₁, L₂.starProjection_eq_self_iff.2 h₂]

variable (U) in
/-- **Restriction to a reducing subspace.** If every `t_j` commutes with the orthogonal projection
onto a complete subspace `U`, the compressions `t_j|_U` have quasicentral modulus at most that of
`t`. Applied to `Uᗮ`, the same bound holds for the restriction to the orthogonal complement. -/
theorem quasicentralModulus_orthogonalProjectionOnto_comp_comp_subtypeL_le
    (ht : ∀ j, Commute U.starProjection (t j)) :
    quasicentralModulus Φ (fun j ↦ U.orthogonalProjectionOnto ∘L t j ∘L U.subtypeL) ≤
      quasicentralModulus Φ t := by
  -- A cutoff `S₀` on `U` extends by zero to a cutoff on `H`; a good cutoff `B` above it
  -- compresses to a good cutoff above `S₀`.
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦
    quasicentralModulus_le_of_forall_exists fun S₀ hS₀ ↦ ?_
  obtain ⟨B, hB, hB₀B, hBb⟩ := exists_le_lt_of_quasicentralModulus_lt hb
    (U.extendByZero_mem_finiteRankPositiveContractions hS₀)
  refine ⟨_, U.orthogonalProjectionOnto_comp_comp_subtypeL_mem_finiteRankPositiveContractions hB,
    by simpa using Submodule.orthogonalProjectionOnto_comp_comp_subtypeL_mono (U := U) hB₀B,
    (iSup_mono fun j ↦ ?_).trans hBb.le⟩
  rw [← U.orthogonalProjectionOnto_comp_lie_comp_subtypeL_of_commute (ht j)]
  exact Φ.gauge_orthogonalProjectionOnto_comp_comp_subtypeL_le U U _

variable (U) in
/-- Block-diagonal cutoffs `S₁ ⊕ S₂` for `H = U ⊕ Uᗮ` with `sup_j Φ([S₁, t_j|_U]) < a` and
`sup_j Φ([S₂, t_j|_Uᗮ]) < b` above any given cutoff give `k_Φ(t) ≤ a + b`. -/
private theorem quasicentralModulus_le_add_of_lt (ht : ∀ j, Commute U.starProjection (t j))
    {a b : ℝ≥0∞}
    (ha : quasicentralModulus Φ (fun j ↦ U.orthogonalProjectionOnto ∘L t j ∘L U.subtypeL) < a)
    (hb : quasicentralModulus Φ (fun j ↦ Uᗮ.orthogonalProjectionOnto ∘L t j ∘L Uᗮ.subtypeL) < b) :
    quasicentralModulus Φ t ≤ a + b := by
  have ht' j : Commute Uᗮ.starProjection (t j) :=
    Submodule.commute_starProjection_orthogonal_iff.2 (ht j)
  refine quasicentralModulus_le_of_forall_exists fun B₀ hB₀ ↦ ?_
  obtain ⟨T₁, hT₁, T₂, hT₂, hB₀S⟩ := U.exists_le_extendByZero_add_extendByZero_orthogonal hB₀
  obtain ⟨S₁, hS₁, h₁, h₁a⟩ := exists_le_lt_of_quasicentralModulus_lt ha hT₁
  obtain ⟨S₂, hS₂, h₂, h₂b⟩ := exists_le_lt_of_quasicentralModulus_lt hb hT₂
  have e₁ := U.extendByZero_mem_finiteRankPositiveContractions hS₁
  have e₂ := Uᗮ.extendByZero_mem_finiteRankPositiveContractions hS₂
  refine ⟨U.extendByZero S₁ + Uᗮ.extendByZero S₂, ⟨add_mem e₁.1 e₂.1, add_nonneg e₁.2.1 e₂.2.1, ?_⟩,
    hB₀S.trans (add_le_add (U.monotone_extendByZero h₁) (Uᗮ.monotone_extendByZero h₂)),
    iSup_le fun j ↦ ?_⟩
  · calc U.extendByZero S₁ + Uᗮ.extendByZero S₂ ≤ U.extendByZero 1 + Uᗮ.extendByZero 1 :=
          add_le_add (U.monotone_extendByZero hS₁.2.2) (Uᗮ.monotone_extendByZero hS₂.2.2)
      _ = 1 := by
          rw [U.extendByZero_one, Uᗮ.extendByZero_one, U.starProjection_orthogonal',
            add_sub_cancel]
  · rw [Ring.lie_def, add_mul, mul_add, add_sub_add_comm, ← Ring.lie_def, ← Ring.lie_def,
      U.extendByZero_lie_of_commute (ht j), Uᗮ.extendByZero_lie_of_commute (ht' j)]
    exact (Φ.gauge_add_le _ _).trans (add_le_add
      ((Φ.gauge_extendByZero U _).trans_le ((le_iSup_of_le j le_rfl).trans h₁a.le))
      ((Φ.gauge_extendByZero Uᗮ _).trans_le ((le_iSup_of_le j le_rfl).trans h₂b.le)))

variable (U) in
/-- **Reducing direct sums.** If every `t_j` commutes with the orthogonal projection onto a
complete subspace `U`, so that `t_j = t_j|_U ⊕ t_j|_Uᗮ` for `H = U ⊕ Uᗮ`, then
`k_Φ(t) ≤ k_Φ(t|_U) + k_Φ(t|_Uᗮ)`. -/
theorem quasicentralModulus_le_orthogonalProjectionOnto_comp_comp_subtypeL_add_orthogonal
    (ht : ∀ j, Commute U.starProjection (t j)) :
    quasicentralModulus Φ t ≤
      quasicentralModulus Φ (fun j ↦ U.orthogonalProjectionOnto ∘L t j ∘L U.subtypeL) +
        quasicentralModulus Φ (fun j ↦ Uᗮ.orthogonalProjectionOnto ∘L t j ∘L Uᗮ.subtypeL) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin ↦ ?_
  have hε2 : (ε / 2 : ℝ≥0∞) ≠ 0 := (ENNReal.half_pos (by exact_mod_cast hε.ne')).ne'
  calc quasicentralModulus Φ t
      ≤ (quasicentralModulus Φ (fun j ↦ U.orthogonalProjectionOnto ∘L t j ∘L U.subtypeL) + ε / 2) +
        (quasicentralModulus Φ (fun j ↦ Uᗮ.orthogonalProjectionOnto ∘L t j ∘L Uᗮ.subtypeL) +
          ε / 2) :=
        quasicentralModulus_le_add_of_lt Φ U ht
          (ENNReal.lt_add_right (ENNReal.add_lt_top.1 hfin).1.ne hε2)
          (ENNReal.lt_add_right (ENNReal.add_lt_top.1 hfin).2.ne hε2)
    _ = _ := by rw [add_add_add_comm, ENNReal.add_halves]

variable (U) in
/-- Discarding a finite-dimensional reducing summand does not change the quasicentral modulus: if
every `t_j` commutes with the orthogonal projection onto `U` and `Uᗮ` is finite-dimensional, then
`k_Φ(t|_U) = k_Φ(t)`. -/
theorem
    quasicentralModulus_orthogonalProjectionOnto_comp_comp_subtypeL_of_finiteDimensional_orthogonal
    [FiniteDimensional 𝕜 Uᗮ] (ht : ∀ j, Commute U.starProjection (t j)) :
    quasicentralModulus Φ (fun j ↦ U.orthogonalProjectionOnto ∘L t j ∘L U.subtypeL) =
      quasicentralModulus Φ t :=
  le_antisymm (quasicentralModulus_orthogonalProjectionOnto_comp_comp_subtypeL_le Φ U ht)
    (by simpa using
      quasicentralModulus_le_orthogonalProjectionOnto_comp_comp_subtypeL_add_orthogonal Φ U ht)

end Reducing

end TauCeti
