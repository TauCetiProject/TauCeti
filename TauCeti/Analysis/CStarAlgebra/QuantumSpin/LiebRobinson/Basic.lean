/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.Interaction
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.ODE.DysonSeries
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.Matrix.Trace.Partial

/-!
# Spatially weighted norms, localization, and time-dependent evolution of quantum spin systems

This file lays the groundwork for finite-volume Lieb–Robinson bounds on a finite region `Λ` of a
pseudometric site set `L`, with single-site basis `S` and local matrix algebras
`A_Λ = Matrix (Λ → S) (Λ → S) ℂ` carrying the Euclidean (`ℓ²`) operator norm:

* **Conditional-expectation localization.** The normalized partial trace
  `QuantumSpin.expectation h : A_Λ' → A_Λ` is norm-contractive
  (`QuantumSpin.norm_expectation_le`). If `X ∈ A_Λ'` satisfies `‖[X, ι_{Λ' \ Λ} U]‖ ≤ ε` for every
  unitary `U` supported on `Λ' \ Λ`, then `‖X - ι_Λ (expectation h X)‖ ≤ ε`
  (`QuantumSpin.norm_sub_inclusion_expectation_le`).
* **Interaction algebra and restriction.** Pointwise `0`, `+`, `-`, `•` (over `ℝ` for `ℂ`), and
  restriction `Interaction.restrict` to a subregion `Λ₀`, with their `localHamiltonian` identities.
* **Spatially weighted interaction norm.** For a decay rate `μ : ℝ`,
  `N_μ(Φ) = max_{u ∈ Λ} ∑_{Z ⊆ Λ, u ∈ Z} ‖Φ Z‖ |Z| exp(μ diam Z)`
  (`QuantumSpin.Interaction.weightedNorm`), with monotonicity, subadditivity, scaling, and
  restriction bounds.
* **Time-dependent Heisenberg evolution.** For a continuous path `Φ : ℝ → Interaction ℂ L S`,
  `QuantumSpin.Interaction.timeEvolution Φ Λ s t` is unitary conjugation by the left Dyson series
  `timeEvolutionPropagator Φ Λ s t` of `-i H_{Φ(r)}(Λ)`. For constant `Φ`, it agrees with
  `Φ.localDynamics Λ`.

## References

* S. Bravyi, M. B. Hastings, and S. Michalakis, *Topological quantum order: stability under local
  perturbations*, arXiv:1001.0344v1, (7.12)–(7.13), p. 37.
* B. Nachtergaele and R. Sims, *Lieb–Robinson bounds and the exponential clustering theorem*, Comm.
  Math. Phys. **265** (2006), 119–130.
-/

public section

noncomputable section

open Matrix Complex NormedSpace
open scoped Matrix.Norms.L2Operator Kronecker

attribute [local instance] Matrix.l2OpNormedSpaceReal Matrix.l2OpNormedAlgebraReal

namespace TauCeti.QuantumSpin

section Localization

variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S] {Λ Λ' : Finset L}

omit [DecidableEq S] in
private theorem partialTrace_eq_partialTraceRight (h : Λ ⊆ Λ')
    (X : Matrix (Λ' → S) (Λ' → S) ℂ) :
    partialTrace h X =
      partialTraceRight (X.submatrix (configurationEquiv h).symm (configurationEquiv h).symm) := by
  ext σ τ
  simp [partialTrace_apply, partialTraceRight_apply]

/-- An observable supported on the empty region is a scalar multiple of the identity and commutes
with every observable on `Λ`. -/
theorem commute_inclusion_empty (h : (∅ : Finset L) ⊆ Λ)
    (x : Matrix ((∅ : Finset L) → S) ((∅ : Finset L) → S) ℂ) (Y : Matrix (Λ → S) (Λ → S) ℂ) :
    Commute (inclusion h x) Y := by
  let f₀ : ↥(∅ : Finset L) → S := fun i => (Finset.notMem_empty i.val i.property).elim
  let c : ℂ := x f₀ f₀
  have hscalar : inclusion h x = c • (1 : Matrix (Λ → S) (Λ → S) ℂ) := by
    ext σ τ
    simp only [inclusion_apply, Finset.notMem_empty, not_false_eq_true, forall_const,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [if_congr funext_iff.symm rfl rfl]
    split_ifs
    · simp only [c]
      congr 1 <;> ext i <;> exact (Finset.notMem_empty i.val i.property).elim
    · rfl
  rw [hscalar]
  exact (Commute.one_left Y).smul_left c

private def complSdiffEquiv (Λ Λ' : Finset L) : {i : Λ' // (i : L) ∉ Λ} ≃ ↥(Λ' \ Λ) where
  toFun i := ⟨i.val.val, Finset.mem_sdiff.2 ⟨i.val.property, i.property⟩⟩
  invFun i := ⟨⟨i.val, (Finset.mem_sdiff.1 i.property).1⟩, (Finset.mem_sdiff.1 i.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem submatrix_inclusion_sdiff (h : Λ ⊆ Λ')
    (U : Matrix (↥(Λ' \ Λ) → S) (↥(Λ' \ Λ) → S) ℂ) :
    (inclusion Finset.sdiff_subset U).submatrix (configurationEquiv h).symm
        (configurationEquiv h).symm =
      (1 : Matrix (Λ → S) (Λ → S) ℂ) ⊗ₖ
        U.submatrix (Equiv.arrowCongr (complSdiffEquiv Λ Λ') (.refl S))
          (Equiv.arrowCongr (complSdiffEquiv Λ Λ') (.refl S)) := by
  ext ⟨σ₀, ζ⟩ ⟨τ₀, η⟩
  simp only [submatrix_apply, inclusion_apply, kronecker_apply, Matrix.one_apply]
  have hagree : (∀ i : Λ', (i : L) ∉ Λ' \ Λ →
      (configurationEquiv h).symm (σ₀, ζ) i = (configurationEquiv h).symm (τ₀, η) i) ↔
      σ₀ = τ₀ := by
    refine ⟨fun H => funext fun i => ?_, fun H i hi => ?_⟩
    · have := H ⟨i.val, h i.property⟩ (by simp [i.property])
      rwa [configurationEquiv_symm_apply_of_mem h (σ₀, ζ) i.property,
        configurationEquiv_symm_apply_of_mem h (τ₀, η) i.property] at this
    · subst H
      have hiΛ : (i : L) ∈ Λ := by
        by_contra hnot; exact hi (Finset.mem_sdiff.2 ⟨i.property, hnot⟩)
      rw [configurationEquiv_symm_apply_of_mem h (σ₀, ζ) hiΛ,
        configurationEquiv_symm_apply_of_mem h (σ₀, η) hiΛ]
  rw [if_congr hagree rfl rfl]
  split_ifs with hστ
  · subst hστ
    rw [one_mul]
    congr 1 <;> ext i
    · simpa [complSdiffEquiv] using configurationEquiv_symm_apply_of_notMem h (σ₀, ζ)
        (i := ⟨i.val, (Finset.mem_sdiff.1 i.property).1⟩) (Finset.mem_sdiff.1 i.property).2
    · simpa [complSdiffEquiv] using configurationEquiv_symm_apply_of_notMem h (σ₀, η)
        (i := ⟨i.val, (Finset.mem_sdiff.1 i.property).1⟩) (Finset.mem_sdiff.1 i.property).2
  · simp

/-- The normalized partial trace `QuantumSpin.expectation` is contractive in the Euclidean (`ℓ²`)
operator norm: `‖E X‖ ≤ ‖X‖`. -/
theorem norm_expectation_le (h : Λ ⊆ Λ') (X : Matrix (Λ' → S) (Λ' → S) ℂ) :
    ‖expectation h X‖ ≤ ‖X‖ := by
  rw [expectation_apply, partialTrace_eq_partialTraceRight h X]
  exact (Matrix.l2_opNorm_inv_card_smul_partialTraceRight_le _).trans_eq
    (Matrix.l2_opNorm_submatrix_equiv X (configurationEquiv h).symm (configurationEquiv h).symm)

/-- **Conditional-expectation localization.** If an observable `X` on `Λ'` satisfies
`‖[X, ι_{Λ' \ Λ} U]‖ ≤ ε` for every unitary `U` supported on `Λ' \ Λ`, then `X` lies within `ε`
of its conditional expectation `ι_Λ (expectation h X)` in the Euclidean (`ℓ²`) operator norm. -/
theorem norm_sub_inclusion_expectation_le (h : Λ ⊆ Λ') (X : Matrix (Λ' → S) (Λ' → S) ℂ) {ε : ℝ}
    (hε : ∀ U : unitary (Matrix (↥(Λ' \ Λ) → S) (↥(Λ' \ Λ) → S) ℂ),
      ‖X * inclusion Finset.sdiff_subset (U : Matrix (↥(Λ' \ Λ) → S) (↥(Λ' \ Λ) → S) ℂ) -
        inclusion Finset.sdiff_subset (U : Matrix (↥(Λ' \ Λ) → S) (↥(Λ' \ Λ) → S) ℂ) * X‖ ≤ ε) :
    ‖X - inclusion h (expectation h X)‖ ≤ ε := by
  let ec := Equiv.arrowCongr (complSdiffEquiv Λ Λ') (.refl S)
  let Y := X.submatrix (configurationEquiv h).symm (configurationEquiv h).symm
  have hsub : (X - inclusion h (expectation h X)).submatrix
      (configurationEquiv h).symm (configurationEquiv h).symm =
      Y - ((Fintype.card ({i : Λ' // (i : L) ∉ Λ} → S) : ℂ)⁻¹ • partialTraceRight Y) ⊗ₖ
        (1 : Matrix ({i : Λ' // (i : L) ∉ Λ} → S) _ ℂ) := by
    rw [show (X - inclusion h (expectation h X)).submatrix (configurationEquiv h).symm
        (configurationEquiv h).symm = Y - (inclusion h (expectation h X)).submatrix
        (configurationEquiv h).symm (configurationEquiv h).symm from rfl,
      submatrix_inclusion, expectation_apply, partialTrace_eq_partialTraceRight h X]
  rw [← Matrix.l2_opNorm_submatrix_equiv _ (configurationEquiv h).symm (configurationEquiv h).symm,
    hsub]
  refine Matrix.l2_opNorm_sub_inv_card_smul_partialTraceRight_kronecker_one_le Y fun V => ?_
  let U : Matrix (↥(Λ' \ Λ) → S) (↥(Λ' \ Λ) → S) ℂ := V.val.submatrix ec.symm ec.symm
  have hUmem : U ∈ unitary (Matrix (↥(Λ' \ Λ) → S) (↥(Λ' \ Λ) → S) ℂ) := by
    obtain ⟨h1, h2⟩ := Unitary.mem_iff.1 V.property
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩
    · simpa [U, star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv] using
        congrArg (fun M => M.submatrix ec.symm ec.symm) h1
    · simpa [U, star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv] using
        congrArg (fun M => M.submatrix ec.symm ec.symm) h2
  have hinc := submatrix_inclusion_sdiff (S := S) h U
  rw [show U.submatrix ec ec = (V : Matrix _ _ ℂ) by
    ext σ τ; simp only [submatrix_apply, U]; rw [ec.symm_apply_apply, ec.symm_apply_apply]] at hinc
  have hcomm :
      Y * ((1 : Matrix (Λ → S) (Λ → S) ℂ) ⊗ₖ (V : Matrix _ _ ℂ)) -
        ((1 : Matrix (Λ → S) (Λ → S) ℂ) ⊗ₖ (V : Matrix _ _ ℂ)) * Y =
      (X * inclusion Finset.sdiff_subset U - inclusion Finset.sdiff_subset U * X).submatrix
        (configurationEquiv h).symm (configurationEquiv h).symm := by
    rw [show (X * inclusion Finset.sdiff_subset U - inclusion Finset.sdiff_subset U * X).submatrix
        (configurationEquiv h).symm (configurationEquiv h).symm =
        (X * inclusion Finset.sdiff_subset U).submatrix (configurationEquiv h).symm
          (configurationEquiv h).symm -
        (inclusion Finset.sdiff_subset U * X).submatrix (configurationEquiv h).symm
          (configurationEquiv h).symm from rfl,
      ← submatrix_mul_equiv _ _ _ (configurationEquiv h).symm,
      ← submatrix_mul_equiv _ _ _ (configurationEquiv h).symm, hinc]
  rw [hcomm, Matrix.l2_opNorm_submatrix_equiv _ (configurationEquiv h).symm
    (configurationEquiv h).symm]
  exact hε ⟨U, hUmem⟩

end Localization

namespace Interaction

section Algebra

variable {R L S : Type*}

instance [AddCommMonoid R] [StarAddMonoid R] : Zero (Interaction R L S) :=
  ⟨⟨fun _ => 0, fun _ => isHermitian_zero, rfl⟩⟩

@[simp]
theorem zero_apply [AddCommMonoid R] [StarAddMonoid R] (X : Finset L) :
    (0 : Interaction R L S) X = 0 :=
  (rfl)

instance [AddCommMonoid R] [StarAddMonoid R] : Add (Interaction R L S) :=
  ⟨fun Φ Ψ => ⟨fun X => Φ X + Ψ X, fun X => (Φ.isHermitian X).add (Ψ.isHermitian X), by simp⟩⟩

@[simp]
theorem add_apply [AddCommMonoid R] [StarAddMonoid R] (Φ Ψ : Interaction R L S) (X : Finset L) :
    (Φ + Ψ) X = Φ X + Ψ X :=
  (rfl)

instance [AddCommGroup R] [StarAddMonoid R] : Neg (Interaction R L S) :=
  ⟨fun Φ => ⟨fun X => -Φ X, fun X => (Φ.isHermitian X).neg, by simp⟩⟩

@[simp]
theorem neg_apply [AddCommGroup R] [StarAddMonoid R] (Φ : Interaction R L S) (X : Finset L) :
    (-Φ) X = -Φ X :=
  (rfl)

instance [AddCommGroup R] [StarAddMonoid R] : Sub (Interaction R L S) :=
  ⟨fun Φ Ψ => ⟨fun X => Φ X - Ψ X, fun X => (Φ.isHermitian X).sub (Ψ.isHermitian X), by simp⟩⟩

@[simp]
theorem sub_apply [AddCommGroup R] [StarAddMonoid R] (Φ Ψ : Interaction R L S) (X : Finset L) :
    (Φ - Ψ) X = Φ X - Ψ X :=
  (rfl)

instance : SMul ℝ (Interaction ℂ L S) :=
  ⟨fun c Φ => ⟨fun X => c • Φ X, fun X => (Φ.isHermitian X).smul (IsSelfAdjoint.all c), by simp⟩⟩

@[simp]
theorem smul_apply (c : ℝ) (Φ : Interaction ℂ L S) (X : Finset L) :
    (c • Φ) X = c • Φ X :=
  (rfl)

/-- The **restriction** of an interaction `Φ` to a region `Λ₀`: it keeps terms supported in
subregions of `Λ₀` and sets all other terms to `0`. -/
def restrict [DecidableEq L] [AddCommMonoid R] [StarAddMonoid R]
    (Φ : Interaction R L S) (Λ₀ : Finset L) : Interaction R L S where
  toFun Z := if Z ⊆ Λ₀ then Φ Z else 0
  isHermitian' Z := by
    split_ifs
    · exact Φ.isHermitian Z
    · exact isHermitian_zero
  apply_empty' := by simp

@[simp]
theorem restrict_apply [DecidableEq L] [AddCommMonoid R] [StarAddMonoid R]
    (Φ : Interaction R L S) (Λ₀ Z : Finset L) :
    Φ.restrict Λ₀ Z = if Z ⊆ Λ₀ then Φ Z else 0 :=
  (rfl)

variable [DecidableEq L] [Fintype S] [DecidableEq S]

@[simp]
theorem localHamiltonian_zero [CommSemiring R] [StarRing R] (Λ : Finset L) :
    (0 : Interaction R L S).localHamiltonian Λ = 0 := by
  simp [localHamiltonian_def]

@[simp]
theorem localHamiltonian_add [CommSemiring R] [StarRing R] (Φ Ψ : Interaction R L S)
    (Λ : Finset L) :
    (Φ + Ψ).localHamiltonian Λ = Φ.localHamiltonian Λ + Ψ.localHamiltonian Λ := by
  simp [localHamiltonian_def, Finset.sum_add_distrib]

@[simp]
theorem localHamiltonian_neg [CommRing R] [StarRing R] (Φ : Interaction R L S) (Λ : Finset L) :
    (-Φ).localHamiltonian Λ = -Φ.localHamiltonian Λ := by
  simp [localHamiltonian_def]

@[simp]
theorem localHamiltonian_sub [CommRing R] [StarRing R] (Φ Ψ : Interaction R L S) (Λ : Finset L) :
    (Φ - Ψ).localHamiltonian Λ = Φ.localHamiltonian Λ - Ψ.localHamiltonian Λ := by
  simp [localHamiltonian_def, Finset.sum_sub_distrib]

@[simp]
theorem localHamiltonian_smul (c : ℝ) (Φ : Interaction ℂ L S) (Λ : Finset L) :
    (c • Φ).localHamiltonian Λ = c • Φ.localHamiltonian Λ := by
  rw [localHamiltonian_def, localHamiltonian_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
    RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]

/-- For `Λ₁ ⊆ Λ₂`, the local Hamiltonian of `Φ.restrict Λ₁` on `Λ₂` is the inclusion of the local
Hamiltonian of `Φ` on `Λ₁`. -/
@[simp]
theorem localHamiltonian_restrict [CommSemiring R] [StarRing R] (Φ : Interaction R L S)
    {Λ₁ Λ₂ : Finset L} (h : Λ₁ ⊆ Λ₂) :
    (Φ.restrict Λ₁).localHamiltonian Λ₂ = inclusion h (Φ.localHamiltonian Λ₁) := by
  rw [inclusion_localHamiltonian, localHamiltonian_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun Z _ => ?_
  by_cases hZ : Z.val ⊆ Λ₁ <;> simp [hZ]

end Algebra

section WeightedNorm

variable {L S : Type*} [PseudoMetricSpace L] [DecidableEq L] [Fintype S] [DecidableEq S]

/-- The **per-site spatially weighted interaction norm** at site `u` in region `Λ` with decay rate
`μ`: `∑_{Z ⊆ Λ, u ∈ Z} ‖Φ Z‖ |Z| exp(μ diam Z)`. -/
def siteWeightedNorm (Φ : Interaction ℂ L S) (Λ : Finset L) (μ : ℝ) (u : L) : ℝ :=
  ∑ Z ∈ Λ.powerset.filter (u ∈ ·), ‖Φ Z‖ * Z.card * Real.exp (μ * Metric.diam (Z : Set L))

theorem siteWeightedNorm_def (Φ : Interaction ℂ L S) (Λ : Finset L) (μ : ℝ) (u : L) :
    Φ.siteWeightedNorm Λ μ u =
      ∑ Z ∈ Λ.powerset.filter (u ∈ ·), ‖Φ Z‖ * Z.card * Real.exp (μ * Metric.diam (Z : Set L)) :=
  (rfl)

/-- The **spatially weighted interaction norm** on a finite region `Λ` with decay rate `μ`:
`N_μ(Φ) = max_{u ∈ Λ} ∑_{Z ⊆ Λ, u ∈ Z} ‖Φ Z‖ |Z| exp(μ diam Z)` (and `0` when `Λ` is empty). -/
def weightedNorm (Φ : Interaction ℂ L S) (Λ : Finset L) (μ : ℝ) : ℝ :=
  if h : Λ.Nonempty then Λ.sup' h (Φ.siteWeightedNorm Λ μ) else 0

theorem weightedNorm_def (Φ : Interaction ℂ L S) (Λ : Finset L) (μ : ℝ) :
    Φ.weightedNorm Λ μ = if h : Λ.Nonempty then Λ.sup' h (Φ.siteWeightedNorm Λ μ) else 0 :=
  (rfl)

theorem siteWeightedNorm_nonneg (Φ : Interaction ℂ L S) (Λ : Finset L) (μ : ℝ) (u : L) :
    0 ≤ Φ.siteWeightedNorm Λ μ u :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem weightedNorm_nonneg (Φ : Interaction ℂ L S) (Λ : Finset L) (μ : ℝ) :
    0 ≤ Φ.weightedNorm Λ μ := by
  rw [weightedNorm_def]
  split_ifs with h
  · obtain ⟨u, hu⟩ := h
    exact (Φ.siteWeightedNorm_nonneg Λ μ u).trans (Finset.le_sup' _ hu)
  · exact le_rfl

@[simp]
theorem weightedNorm_empty (Φ : Interaction ℂ L S) (μ : ℝ) : Φ.weightedNorm ∅ μ = 0 := by
  simp [weightedNorm_def]

theorem siteWeightedNorm_le_weightedNorm (Φ : Interaction ℂ L S) {Λ : Finset L} (μ : ℝ) {u : L}
    (hu : u ∈ Λ) : Φ.siteWeightedNorm Λ μ u ≤ Φ.weightedNorm Λ μ := by
  have hne : Λ.Nonempty := ⟨u, hu⟩
  rw [weightedNorm_def, dite_eq_left hne]
  exact Finset.le_sup' (Φ.siteWeightedNorm Λ μ) hu

theorem weightedNorm_le_iff (Φ : Interaction ℂ L S) (Λ : Finset L) (μ : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    Φ.weightedNorm Λ μ ≤ a ↔ ∀ u ∈ Λ, Φ.siteWeightedNorm Λ μ u ≤ a := by
  rw [weightedNorm_def]
  split_ifs with h
  · exact Finset.sup'_le_iff h _
  · simp [Finset.not_nonempty_iff_eq_empty.1 h, ha]

theorem weightedNorm_mono_region (Φ : Interaction ℂ L S) {Λ₁ Λ₂ : Finset L} (h : Λ₁ ⊆ Λ₂)
    (μ : ℝ) : Φ.weightedNorm Λ₁ μ ≤ Φ.weightedNorm Λ₂ μ := by
  refine (Φ.weightedNorm_le_iff Λ₁ μ (Φ.weightedNorm_nonneg Λ₂ μ)).2 fun u hu => ?_
  refine le_trans ?_ (Φ.siteWeightedNorm_le_weightedNorm μ (h hu))
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset_filter _ (Finset.powerset_mono.2 h)) fun _ _ _ => by positivity

theorem weightedNorm_mono_rate (Φ : Interaction ℂ L S) (Λ : Finset L) {μ₁ μ₂ : ℝ}
    (hμ : μ₁ ≤ μ₂) : Φ.weightedNorm Λ μ₁ ≤ Φ.weightedNorm Λ μ₂ := by
  refine (Φ.weightedNorm_le_iff Λ μ₁ (Φ.weightedNorm_nonneg Λ μ₂)).2 fun u hu => ?_
  refine le_trans ?_ (Φ.siteWeightedNorm_le_weightedNorm μ₂ hu)
  refine Finset.sum_le_sum fun Z _ => ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right hμ Metric.diam_nonneg

@[simp]
theorem weightedNorm_zero (Λ : Finset L) (μ : ℝ) : (0 : Interaction ℂ L S).weightedNorm Λ μ = 0 :=
  le_antisymm ((weightedNorm_le_iff _ _ _ le_rfl).2 fun _ _ => by simp [siteWeightedNorm_def])
    (weightedNorm_nonneg _ _ _)

@[simp]
theorem weightedNorm_neg (Φ : Interaction ℂ L S) (Λ : Finset L) (μ : ℝ) :
    (-Φ).weightedNorm Λ μ = Φ.weightedNorm Λ μ := by
  simp only [weightedNorm_def, siteWeightedNorm_def, neg_apply, norm_neg]

theorem weightedNorm_add_le (Φ Ψ : Interaction ℂ L S) (Λ : Finset L) (μ : ℝ) :
    (Φ + Ψ).weightedNorm Λ μ ≤ Φ.weightedNorm Λ μ + Ψ.weightedNorm Λ μ := by
  refine ((Φ + Ψ).weightedNorm_le_iff Λ μ
    (add_nonneg (Φ.weightedNorm_nonneg Λ μ) (Ψ.weightedNorm_nonneg Λ μ))).2 fun u hu => ?_
  have hsite : (Φ + Ψ).siteWeightedNorm Λ μ u ≤
      Φ.siteWeightedNorm Λ μ u + Ψ.siteWeightedNorm Λ μ u := by
    rw [siteWeightedNorm_def, siteWeightedNorm_def, siteWeightedNorm_def, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun Z _ => ?_
    have htri := norm_add_le (Φ Z) (Ψ Z)
    have hfac : 0 ≤ (Z.card : ℝ) * Real.exp (μ * Metric.diam (Z : Set L)) := by positivity
    rw [add_apply, mul_assoc, mul_assoc, mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right htri hfac
  exact hsite.trans (add_le_add (Φ.siteWeightedNorm_le_weightedNorm μ hu)
    (Ψ.siteWeightedNorm_le_weightedNorm μ hu))

@[simp]
theorem weightedNorm_smul (c : ℝ) (Φ : Interaction ℂ L S) (Λ : Finset L) (μ : ℝ) :
    (c • Φ).weightedNorm Λ μ = |c| * Φ.weightedNorm Λ μ := by
  have hsite (u : L) : (c • Φ).siteWeightedNorm Λ μ u = |c| * Φ.siteWeightedNorm Λ μ u := by
    simp only [siteWeightedNorm_def, smul_apply, norm_smul, Real.norm_eq_abs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun Z _ => by ring
  rw [weightedNorm_def, weightedNorm_def]
  split_ifs with h
  · refine le_antisymm ?_ ?_
    · refine Finset.sup'_le h _ fun u hu => ?_
      rw [hsite]
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' _ hu) (abs_nonneg c)
    · rcases eq_or_lt_of_le (abs_nonneg c) with hc0 | hcpos
      · rw [← hc0, zero_mul]
        obtain ⟨u, hu⟩ := h
        exact ((c • Φ).siteWeightedNorm_nonneg Λ μ u).trans (Finset.le_sup' _ hu)
      · rw [← le_div_iff₀' hcpos]
        refine Finset.sup'_le h _ fun u hu => ?_
        rw [le_div_iff₀' hcpos, ← hsite]
        exact Finset.le_sup' _ hu
  · simp

theorem weightedNorm_restrict_le (Φ : Interaction ℂ L S) (Λ₀ Λ : Finset L) (μ : ℝ) :
    (Φ.restrict Λ₀).weightedNorm Λ μ ≤ Φ.weightedNorm Λ μ := by
  refine ((Φ.restrict Λ₀).weightedNorm_le_iff Λ μ (Φ.weightedNorm_nonneg Λ μ)).2 fun u hu => ?_
  refine le_trans ?_ (Φ.siteWeightedNorm_le_weightedNorm μ hu)
  refine Finset.sum_le_sum fun Z _ => ?_
  rw [restrict_apply]
  split_ifs
  · exact le_rfl
  · simp only [norm_zero, zero_mul]; positivity

end WeightedNorm

section TimeEvolution

variable {L S : Type*} [DecidableEq L] [Fintype S] [DecidableEq S]

/-- The unitary propagator `U(s, t)` solving `∂_t U(s, t) = -i H_{Φ(t)}(Λ) U(s, t)` with
`U(s, s) = 1`. -/
def timeEvolutionPropagator (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L) (s t : ℝ) :
    Matrix (Λ → S) (Λ → S) ℂ :=
  dysonSeriesLeft (fun r => (-Complex.I) • (Φ (s + r)).localHamiltonian Λ) (t - s)

/-- The finite-volume Heisenberg evolution `τ_{s,t}(X) = U(s, t)ᴴ X U(s, t)` generated by a
time-dependent interaction `Φ`. For constant `Φ`, this is `Φ.localDynamics Λ (ofAdd (t - s))`. -/
def timeEvolution (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L) (s t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) : Matrix (Λ → S) (Λ → S) ℂ :=
  (timeEvolutionPropagator Φ Λ s t)ᴴ * X * timeEvolutionPropagator Φ Λ s t

theorem timeEvolution_def (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L) (s t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolution Φ Λ s t X =
      (timeEvolutionPropagator Φ Λ s t)ᴴ * X * timeEvolutionPropagator Φ Λ s t :=
  (rfl)

@[simp]
theorem timeEvolution_zero (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L) (s t : ℝ) :
    timeEvolution Φ Λ s t 0 = 0 := by
  simp [timeEvolution_def]

theorem timeEvolution_sum {ι : Type*} (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L) (s t : ℝ)
    (I : Finset ι) (f : ι → Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolution Φ Λ s t (∑ i ∈ I, f i) = ∑ i ∈ I, timeEvolution Φ Λ s t (f i) := by
  simp [timeEvolution_def, Finset.mul_sum, Finset.sum_mul]

private theorem continuous_neg_I_smul_localHamiltonian {Φ : ℝ → Interaction ℂ L S}
    {Λ : Finset L} (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s : ℝ) :
    Continuous fun r => (-Complex.I) • (Φ (s + r)).localHamiltonian Λ :=
  (hΦ.comp (continuous_const_add s)).const_smul (-Complex.I)

private theorem star_neg_I_smul_localHamiltonian (Φ : Interaction ℂ L S) (Λ : Finset L) :
    star ((-Complex.I) • Φ.localHamiltonian Λ) = Complex.I • Φ.localHamiltonian Λ := by
  rw [star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
    (Φ.isHermitian_localHamiltonian Λ).isSelfAdjoint.star_eq]

private theorem star_neg_I_smul_localHamiltonian_skew (Φ : Interaction ℂ L S) (Λ : Finset L) :
    star ((-Complex.I) • Φ.localHamiltonian Λ) = -((-Complex.I) • Φ.localHamiltonian Λ) := by
  rw [star_neg_I_smul_localHamiltonian, neg_smul, neg_neg]

private theorem timeEvolution_deriv_alg {A : Type*} [Ring A] [Algebra ℂ A]
    (u u' H x : A) :
    (u' * (Complex.I • H)) * x * u + u' * x * ((-Complex.I) • H * u) =
      Complex.I • (u' * (H * x - x * H) * u) := by
  simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, neg_smul, mul_neg, neg_mul,
    smul_sub, mul_assoc]
  abel

@[simp]
theorem timeEvolutionPropagator_self (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L) (s : ℝ) :
    timeEvolutionPropagator Φ Λ s s = 1 := by
  simp [timeEvolutionPropagator]

@[simp]
theorem timeEvolution_self (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L) (s : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) : timeEvolution Φ Λ s s X = X := by
  simp [timeEvolution]

theorem timeEvolutionPropagator_mem_unitary {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s t : ℝ) :
    timeEvolutionPropagator Φ Λ s t ∈ unitary (Matrix (Λ → S) (Λ → S) ℂ) :=
  dysonSeriesLeft_mem_unitary (continuous_neg_I_smul_localHamiltonian hΦ s)
    (fun _ => star_neg_I_smul_localHamiltonian_skew _ _) (t - s)

theorem hasDerivAt_timeEvolutionPropagator {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s t : ℝ) :
    HasDerivAt (fun r => timeEvolutionPropagator Φ Λ s r)
      (((-Complex.I) • (Φ t).localHamiltonian Λ) * timeEvolutionPropagator Φ Λ s t) t := by
  have hd := hasDerivAt_dysonSeriesLeft (continuous_neg_I_smul_localHamiltonian hΦ s) (t - s)
  have h := hd.scomp t ((hasDerivAt_id t).sub_const s)
  simpa [timeEvolutionPropagator, add_sub_cancel] using! h

theorem hasDerivAt_conjTranspose_timeEvolutionPropagator {Φ : ℝ → Interaction ℂ L S}
    {Λ : Finset L} (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s t : ℝ) :
    HasDerivAt (fun r => (timeEvolutionPropagator Φ Λ s r)ᴴ)
      ((timeEvolutionPropagator Φ Λ s t)ᴴ * (Complex.I • (Φ t).localHamiltonian Λ)) t := by
  have h := (hasDerivAt_timeEvolutionPropagator hΦ s t).star
  rw [star_mul, star_neg_I_smul_localHamiltonian] at h
  simpa [star_eq_conjTranspose] using! h

theorem continuous_timeEvolutionPropagator {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s : ℝ) :
    Continuous fun t => timeEvolutionPropagator Φ Λ s t :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_timeEvolutionPropagator hΦ s t).continuousAt

theorem timeEvolutionPropagator_comp {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s r t : ℝ) :
    timeEvolutionPropagator Φ Λ r t * timeEvolutionPropagator Φ Λ s r =
      timeEvolutionPropagator Φ Λ s t := by
  have h := dysonSeriesLeft_add (continuous_neg_I_smul_localHamiltonian hΦ s) (r - s) (t - r)
  have h1 : (r - s) + (t - r) = t - s := by ring
  have h2 : (fun u => (-Complex.I) • (Φ (s + (r - s + u))).localHamiltonian Λ) =
      fun u => (-Complex.I) • (Φ (r + u)).localHamiltonian Λ := by
    ext u; ring_nf
  rw [h1, h2] at h
  exact h.symm

theorem timeEvolution_comp {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s r t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolution Φ Λ s r (timeEvolution Φ Λ r t X) = timeEvolution Φ Λ s t X := by
  simp only [timeEvolution, ← timeEvolutionPropagator_comp hΦ s r t, conjTranspose_mul,
    Matrix.mul_assoc]

theorem timeEvolution_const (Φ : Interaction ℂ L S) (Λ : Finset L) (s t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolution (fun _ => Φ) Λ s t X = Φ.localDynamics Λ (Multiplicative.ofAdd (t - s)) X := by
  simp only [timeEvolution, timeEvolutionPropagator, dysonSeriesLeft_const, localDynamics_apply,
    toAdd_ofAdd]
  have hsmul : (t - s) • ((-Complex.I) • Φ.localHamiltonian Λ) =
      -(Complex.I * ((t - s : ℝ) : ℂ)) • Φ.localHamiltonian Λ := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]; congr 1
    simp [mul_comm]
  have hconj : (exp (-(Complex.I * ((t - s : ℝ) : ℂ)) • Φ.localHamiltonian Λ))ᴴ =
      exp ((Complex.I * ((t - s : ℝ) : ℂ)) • Φ.localHamiltonian Λ) := by
    rw [← star_eq_conjTranspose, star_exp, star_smul,
      (Φ.isHermitian_localHamiltonian Λ).isSelfAdjoint.star_eq]
    congr 1; simp
  rw [hsmul, hconj]

theorem timeEvolution_zero_const (Φ : Interaction ℂ L S) (Λ : Finset L) (t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolution (fun _ => Φ) Λ 0 t X = Φ.localDynamics Λ (Multiplicative.ofAdd t) X := by
  simpa using timeEvolution_const Φ Λ 0 t X

theorem timeEvolution_shift (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L) (s t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolution Φ Λ s t X = timeEvolution (fun r => Φ (s + r)) Λ 0 (t - s) X := by
  simp [timeEvolution, timeEvolutionPropagator]

theorem timeEvolution_neg_comp_neg {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolution (fun r => -(Φ (-r))) Λ 0 (-t) X = timeEvolution Φ Λ 0 t X := by
  have hp := dysonSeriesLeft_neg_comp_neg (continuous_neg_I_smul_localHamiltonian hΦ 0) (-t)
  simp only [zero_add, neg_neg] at hp
  simp only [timeEvolution, timeEvolutionPropagator, zero_add, sub_zero, localHamiltonian_neg,
    smul_neg, hp]

theorem norm_timeEvolution {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) :
    ‖timeEvolution Φ Λ s t X‖ = ‖X‖ := by
  have hU := timeEvolutionPropagator_mem_unitary hΦ s t
  rw [timeEvolution, ← star_eq_conjTranspose]
  exact (CStarRing.norm_mul_coe_unitary _ ⟨_, hU⟩).trans
    (CStarRing.norm_coe_unitary_mul ⟨_, Unitary.star_mem hU⟩ _)

theorem timeEvolution_mul {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s t : ℝ)
    (X Y : Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolution Φ Λ s t (X * Y) = timeEvolution Φ Λ s t X * timeEvolution Φ Λ s t Y := by
  have hU := timeEvolutionPropagator_mem_unitary hΦ s t
  have hmul : timeEvolutionPropagator Φ Λ s t * (timeEvolutionPropagator Φ Λ s t)ᴴ = 1 := by
    rw [← star_eq_conjTranspose]; exact (Unitary.mem_iff.1 hU).2
  simp only [timeEvolution]
  calc
    (timeEvolutionPropagator Φ Λ s t)ᴴ * (X * Y) * timeEvolutionPropagator Φ Λ s t
        = (timeEvolutionPropagator Φ Λ s t)ᴴ * X *
            (timeEvolutionPropagator Φ Λ s t * (timeEvolutionPropagator Φ Λ s t)ᴴ) * Y *
            timeEvolutionPropagator Φ Λ s t := by simp only [hmul, Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem timeEvolution_add (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L) (s t : ℝ)
    (X Y : Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolution Φ Λ s t (X + Y) = timeEvolution Φ Λ s t X + timeEvolution Φ Λ s t Y := by
  simp only [timeEvolution, Matrix.mul_add, Matrix.add_mul]

theorem timeEvolution_sub (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L) (s t : ℝ)
    (X Y : Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolution Φ Λ s t (X - Y) = timeEvolution Φ Λ s t X - timeEvolution Φ Λ s t Y := by
  simp only [timeEvolution, Matrix.mul_sub, Matrix.sub_mul]

theorem timeEvolution_smul (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L) (s t : ℝ)
    (c : ℂ) (X : Matrix (Λ → S) (Λ → S) ℂ) :
    timeEvolution Φ Λ s t (c • X) = c • timeEvolution Φ Λ s t X := by
  simp only [timeEvolution, Matrix.mul_smul, Matrix.smul_mul]

theorem timeEvolution_conjTranspose (Φ : ℝ → Interaction ℂ L S) (Λ : Finset L) (s t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) :
    (timeEvolution Φ Λ s t X)ᴴ = timeEvolution Φ Λ s t Xᴴ := by
  simp only [timeEvolution, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem hasDerivAt_timeEvolution {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ) (s t : ℝ)
    (X : Matrix (Λ → S) (Λ → S) ℂ) :
    HasDerivAt (fun r => timeEvolution Φ Λ s r X)
      (Complex.I • timeEvolution Φ Λ s t
        ((Φ t).localHamiltonian Λ * X - X * (Φ t).localHamiltonian Λ)) t := by
  have hd := hasDerivAt_timeEvolutionPropagator hΦ s t
  have hds := hasDerivAt_conjTranspose_timeEvolutionPropagator hΦ s t
  refine ((hds.mul_const X).mul hd).congr_deriv ?_
  simpa [timeEvolution] using! timeEvolution_deriv_alg
    (timeEvolutionPropagator Φ Λ s t) (timeEvolutionPropagator Φ Λ s t)ᴴ
    ((Φ t).localHamiltonian Λ) X

theorem timeEvolution_restrict {Φ : ℝ → Interaction ℂ L S} {Λ₁ Λ₂ : Finset L}
    (hΦ : Continuous fun r => (Φ r).localHamiltonian Λ₁) (h : Λ₁ ⊆ Λ₂) (s t : ℝ)
    (X : Matrix (Λ₁ → S) (Λ₁ → S) ℂ) :
    timeEvolution (fun r => (Φ r).restrict Λ₁) Λ₂ s t (inclusion h X) =
      inclusion h (timeEvolution Φ Λ₁ s t X) := by
  have hΦ₂ : Continuous fun r => ((Φ r).restrict Λ₁).localHamiltonian Λ₂ := by
    simp_rw [localHamiltonian_restrict _ h]
    exact (continuous_inclusion h).comp hΦ
  have hprop : timeEvolutionPropagator (fun r => (Φ r).restrict Λ₁) Λ₂ s t =
      inclusion h (timeEvolutionPropagator Φ Λ₁ s t) := by
    let incL : Matrix (Λ₁ → S) (Λ₁ → S) ℂ →L[ℝ] Matrix (Λ₂ → S) (Λ₂ → S) ℂ :=
      ((inclusion (S := S) (R := ℂ) h).toLinearMap.restrictScalars ℝ).toContinuousLinearMap
    have hf : ∀ r, HasDerivAt (fun u => inclusion h (timeEvolutionPropagator Φ Λ₁ s (s + u)))
        (((-Complex.I) • ((Φ (s + r)).restrict Λ₁).localHamiltonian Λ₂) *
          inclusion h (timeEvolutionPropagator Φ Λ₁ s (s + r))) r := fun r => by
      have hd := (hasDerivAt_timeEvolutionPropagator hΦ s (s + r)).comp_const_add s r
      have hc := incL.hasFDerivAt.comp_hasDerivAt r hd
      refine hc.congr_deriv ?_
      change inclusion h (((-Complex.I) • (Φ (s + r)).localHamiltonian Λ₁) * _) = _
      rw [map_mul, localHamiltonian_restrict _ h, ← map_smul]
    have heq := eq_dysonSeriesLeft_mul (continuous_neg_I_smul_localHamiltonian hΦ₂ s) hf (t - s)
    simpa [timeEvolutionPropagator, add_sub_cancel] using heq.symm
  simp only [timeEvolution, hprop, ← star_eq_conjTranspose, ← map_star, ← map_mul]

/-- If every interaction term `r ↦ Φ r Z` supported in `Λ` is continuous, then the local
Hamiltonian `r ↦ (Φ r).localHamiltonian Λ` is continuous. -/
theorem continuous_localHamiltonian {Φ : ℝ → Interaction ℂ L S} {Λ : Finset L}
    (hΦterm : ∀ Z ∈ Λ.powerset, Continuous fun r => Φ r Z) :
    Continuous fun r => (Φ r).localHamiltonian Λ := by
  simp_rw [localHamiltonian_def]
  exact continuous_finsetSum _ fun Z _ => (continuous_inclusion _).comp (hΦterm Z.val Z.property)

end TimeEvolution

end Interaction

end TauCeti.QuantumSpin
