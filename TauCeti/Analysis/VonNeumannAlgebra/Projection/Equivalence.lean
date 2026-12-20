/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.VonNeumannAlgebra.Polar
public import TauCeti.Analysis.VonNeumannAlgebra.Projection.CentralSupport
import TauCeti.Analysis.VonNeumannAlgebra.Projection.StrongConvergence

/-!
# Murray–von Neumann equivalence and Kaplansky's parallelogram law

We define Murray–von Neumann equivalence `VonNeumannAlgebra.ProjectionEquivalent M p q` of
projections in a concrete von Neumann algebra `M`, prove that it is an equivalence relation on star
projections in `M` preserving central supports, show that the initial and final projections of any
operator in `M` are equivalent via its polar factor
(`VonNeumannAlgebra.projectionEquivalent_orthogonal_ker_topologicalClosure_range`), and establish
**Kaplansky's parallelogram law** (`VonNeumannAlgebra.parallelogram_projectionEquivalent`,
`VonNeumannAlgebra.parallelogram_projectionEquivalent'`):
`ProjectionEquivalent M ((p ⊔ q : M.Projection) - p) (q - (p ⊓ q : M.Projection))`.

Murray–von Neumann subequivalence `VonNeumannAlgebra.ProjectionSubequivalent M p q`, written
`p ≼ q`, says that `p` is equivalent to a projection under `q`. It is a preorder on the
projections of `M` that is compatible with cutting down by central projections; the comparison
theorem in `TauCeti.Analysis.VonNeumannAlgebra.Projection.Comparison` is stated with it.

## Main declarations

* `VonNeumannAlgebra.ProjectionEquivalent`, `VonNeumannAlgebra.projectionEquivalent_iff`,
  `VonNeumannAlgebra.ProjectionEquivalent.of_isPartialIsometry`: Murray–von Neumann equivalence
  of projections in `M`, witnessed by a partial isometry in `M`.
* `VonNeumannAlgebra.ProjectionEquivalent.mono`: monotonicity of Murray–von Neumann equivalence
  along inclusions `M ≤ N`.
* `VonNeumannAlgebra.ProjectionEquivalent.refl`, `VonNeumannAlgebra.ProjectionEquivalent.symm`,
  `VonNeumannAlgebra.ProjectionEquivalent.trans`, `VonNeumannAlgebra.ProjectionEquivalent.add`,
  `VonNeumannAlgebra.ProjectionEquivalent.centralSupport_eq`: equivalence-relation properties,
  orthogonal additivity, and central-support invariance.
* `VonNeumannAlgebra.ProjectionEquivalent.iSup`: orthogonal additivity over arbitrary families,
  through strong limits of finite sums of partial isometries.
* `VonNeumannAlgebra.ProjectionEquivalent.mul_left`,
  `VonNeumannAlgebra.ProjectionEquivalent.exists_le_projectionEquivalent_of_le`: cutting down by a
  central projection, and restriction of an equivalence to subprojections.
* `VonNeumannAlgebra.ProjectionSubequivalent`,
  `VonNeumannAlgebra.projectionSubequivalent_iff_exists_projectionEquivalent`,
  `VonNeumannAlgebra.projectionSubequivalent_iff`: Murray–von Neumann subequivalence, its
  unfolding, and its characterization by a partial isometry.
* `VonNeumannAlgebra.ProjectionSubequivalent.refl`,
  `VonNeumannAlgebra.ProjectionSubequivalent.trans`,
  `VonNeumannAlgebra.ProjectionSubequivalent.mul_left`: reflexivity, transitivity and cutting down
  by a central projection.
* `VonNeumannAlgebra.projectionEquivalent_orthogonal_ker_topologicalClosure_range`: equivalence of
  initial and final projections via `x.polarFactor`.
* `VonNeumannAlgebra.parallelogram_projectionEquivalent`,
  `VonNeumannAlgebra.parallelogram_projectionEquivalent'`: Kaplansky's parallelogram law.

## References

* R. V. Kadison, J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras I*,
  Proposition 6.1.8 and Theorem 6.1.7.
* M. Takesaki, *Theory of Operator Algebras I*, Proposition V.1.6.
-/

public section

open scoped InnerProduct

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Murray–von Neumann equivalence `p ∼ q` in `M`, oriented from initial to final projection:
some partial isometry `v ∈ M` has `star v * v = p` and `v * star v = q`. -/
def ProjectionEquivalent (M : VonNeumannAlgebra H) (p q : H →L[ℂ] H) : Prop :=
  ∃ v : H →L[ℂ] H, v ∈ M ∧ v.IsPartialIsometry ∧ star v * v = p ∧ v * star v = q

namespace ProjectionEquivalent

variable {M N : VonNeumannAlgebra H} {p q r : H →L[ℂ] H}

/-- Introduce Murray–von Neumann equivalence from a partial isometry `v ∈ M` whose initial and
final projections are `p` and `q`. -/
theorem of_isPartialIsometry {v : H →L[ℂ] H} (hvM : v ∈ M) (hv : v.IsPartialIsometry)
    (hvp : star v * v = p) (hvq : v * star v = q) : ProjectionEquivalent M p q :=
  ⟨v, hvM, hv, hvp, hvq⟩

theorem isStarProjection_left (h : ProjectionEquivalent M p q) : IsStarProjection p :=
  let ⟨_, _, hv, hvp, _⟩ := h
  hvp ▸ (ContinuousLinearMap.isPartialIsometry_iff_isStarPartialIsometry.1
    hv).isStarProjection_star_mul_self

theorem isStarProjection_right (h : ProjectionEquivalent M p q) : IsStarProjection q :=
  let ⟨_, _, hv, _, hvq⟩ := h
  hvq ▸ (ContinuousLinearMap.isPartialIsometry_iff_isStarPartialIsometry.1
    hv).isStarProjection_mul_star_self

theorem mem_left (h : ProjectionEquivalent M p q) : p ∈ M :=
  let ⟨_, hvM, _, hvp, _⟩ := h
  hvp ▸ mul_mem (star_mem hvM) hvM

theorem mem_right (h : ProjectionEquivalent M p q) : q ∈ M :=
  let ⟨_, hvM, _, _, hvq⟩ := h
  hvq ▸ mul_mem hvM (star_mem hvM)

/-- Recover an implementing operator `v ∈ M` for a Murray–von Neumann equivalence
`ProjectionEquivalent M p q`. -/
theorem exists_mem (h : ProjectionEquivalent M p q) :
    ∃ v : H →L[ℂ] H, v ∈ M ∧ star v * v = p ∧ v * star v = q :=
  let ⟨v, hvM, _, hvp, hvq⟩ := h
  ⟨v, hvM, hvp, hvq⟩

/-- Murray–von Neumann equivalence is monotone in the ambient von Neumann algebra: if `M ≤ N`,
then projections equivalent in `M` are equivalent in `N`. -/
theorem mono (hMN : M ≤ N) (h : ProjectionEquivalent M p q) : ProjectionEquivalent N p q :=
  let ⟨v, hvM, hv, hvp, hvq⟩ := h
  ⟨v, hMN hvM, hv, hvp, hvq⟩

/-- Reflexivity of Murray–von Neumann equivalence on star projections in `M`. -/
theorem refl (hp : IsStarProjection p) (hpM : p ∈ M) : ProjectionEquivalent M p p :=
  ⟨p, hpM,
    ContinuousLinearMap.isPartialIsometry_iff_isStarPartialIsometry.2 hp.isStarPartialIsometry,
    by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq],
    by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]⟩

/-- Symmetry of Murray–von Neumann equivalence. -/
theorem symm (h : ProjectionEquivalent M p q) : ProjectionEquivalent M q p := by
  obtain ⟨v, hvM, hv, hvp, hvq⟩ := h
  exact ⟨star v, star_mem hvM,
    by simpa only [ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.isPartialIsometry_adjoint_iff] using hv,
    by rwa [star_star], by rwa [star_star]⟩

/-- Transitivity of Murray–von Neumann equivalence. -/
theorem trans (hpq : ProjectionEquivalent M p q) (hqr : ProjectionEquivalent M q r) :
    ProjectionEquivalent M p r := by
  have hp := hpq.isStarProjection_left
  have hr := hqr.isStarProjection_right
  obtain ⟨v, hvM, _, hvp, hvq⟩ := hpq
  obtain ⟨w, hwM, _, hwq, hwr⟩ := hqr
  have hwvp : star (w * v) * (w * v) = p := by
    calc star (w * v) * (w * v)
      _ = star v * (star w * w) * v := by simp only [star_mul, mul_assoc]
      _ = star v * (v * star v) * v := by rw [hwq, ← hvq]
      _ = (star v * v) * (star v * v) := by simp only [mul_assoc]
      _ = p := by rw [hvp, hp.isIdempotentElem.eq]
  have hwvr : (w * v) * star (w * v) = r := by
    calc w * v * star (w * v)
      _ = w * (v * star v) * star w := by simp only [star_mul, mul_assoc]
      _ = w * (star w * w) * star w := by rw [hvq, ← hwq]
      _ = (w * star w) * (w * star w) := by simp only [mul_assoc]
      _ = r := by rw [hwr, hr.isIdempotentElem.eq]
  exact ⟨w * v, mul_mem hwM hvM, ContinuousLinearMap.isPartialIsometry_iff_isStarPartialIsometry.2
    (isStarPartialIsometry_iff_isStarProjection_star_mul_self.2 (hwvp ▸ hp)), hwvp, hwvr⟩

/-- Equivalent projections vanish simultaneously. -/
theorem eq_zero_iff (h : ProjectionEquivalent M p q) : p = 0 ↔ q = 0 := by
  suffices key : ∀ {e₁ e₂ : H →L[ℂ] H}, ProjectionEquivalent M e₁ e₂ → e₁ = 0 → e₂ = 0
    from ⟨key h, key h.symm⟩
  rintro e₁ e₂ ⟨v, -, -, hv₁, hv₂⟩ rfl
  have hv₀ : v = 0 := by
    rwa [star_mul_self_eq_zero] at hv₁
  rw [← hv₂, hv₀, zero_mul]

/-- Orthogonal sums of pairwise Murray–von Neumann equivalent projections in `M` are equivalent. -/
theorem add {p₁ p₂ q₁ q₂ : H →L[ℂ] H} (hp₁₂ : p₁ * p₂ = 0) (hq₁₂ : q₁ * q₂ = 0)
    (h₁ : ProjectionEquivalent M p₁ q₁) (h₂ : ProjectionEquivalent M p₂ q₂) :
    ProjectionEquivalent M (p₁ + p₂) (q₁ + q₂) := by
  have hp₁ := h₁.isStarProjection_left
  have hp₂ := h₂.isStarProjection_left
  obtain ⟨v₁, hv₁M, hv₁, hv₁p, hv₁q⟩ := h₁
  obtain ⟨v₂, hv₂M, hv₂, hv₂p, hv₂q⟩ := h₂
  have hv₁' : IsStarPartialIsometry v₁ :=
    ContinuousLinearMap.isPartialIsometry_iff_isStarPartialIsometry.1 hv₁
  have hv₂' : IsStarPartialIsometry v₂ :=
    ContinuousLinearMap.isPartialIsometry_iff_isStarPartialIsometry.1 hv₂
  have hstar_mul : star v₁ * v₂ = 0 :=
    (hv₁'.star_mul_eq_zero_iff hv₂').mpr (by rwa [hv₁q, hv₂q])
  have hortho : IsStarOrtho v₁ v₂ := by
    refine ⟨?_, by simpa only [star_mul, star_star, star_zero] using congrArg star hstar_mul⟩
    simpa only [star_star] using (hv₁'.star.star_mul_eq_zero_iff hv₂'.star).mpr
      (by simpa only [star_star, hv₁p, hv₂p] using hp₁₂)
  have hadd_p : star (v₁ + v₂) * (v₁ + v₂) = p₁ + p₂ := by
    rw [hortho.star_add_mul_add, hv₁p, hv₂p]
  have hadd_q : (v₁ + v₂) * star (v₁ + v₂) = q₁ + q₂ := by
    rw [hortho.add_mul_star_add, hv₁q, hv₂q]
  exact ⟨v₁ + v₂, add_mem hv₁M hv₂M,
    ContinuousLinearMap.isPartialIsometry_iff_isStarPartialIsometry.2
      (isStarPartialIsometry_iff_isStarProjection_star_mul_self.2
        (hadd_p ▸ hp₁.add hp₂ hp₁₂)), hadd_p, hadd_q⟩

/-- Equivalent projections in `M` have the same central support. -/
theorem centralSupport_eq (h : ProjectionEquivalent M p q) :
    M.centralSupport p = M.centralSupport q := by
  suffices key : ∀ {e₁ e₂ : H →L[ℂ] H},
      ProjectionEquivalent M e₁ e₂ → M.centralSupportProjection e₁ ≤ M.centralSupportProjection e₂
    from by
      simpa only [coe_centralSupportProjection] using
        congrArg Projection.val (le_antisymm (key h) (key h.symm))
  intro e₁ e₂ he
  obtain ⟨v, hvM, hv, hv₁, hv₂⟩ := he
  rw [centralSupportProjection_le_iff, coe_centralSupportProjection]
  set z := M.centralSupport e₂
  have hqv : e₂ * v = v := by
    rw [← hv₂]
    exact (ContinuousLinearMap.isPartialIsometry_iff_isStarPartialIsometry.1 hv).mul_star_mul_self
  have hzv : z * star v = star v * z :=
    (mem_commutant_iff.1 (M.centralSupport_mem_commutant e₂) (star v) (star_mem hvM)).symm
  calc z * e₁
    _ = (z * star v) * v := by rw [← hv₁, mul_assoc]
    _ = star v * (z * (e₂ * v)) := by rw [hzv, hqv, mul_assoc]
    _ = star v * ((z * e₂) * v) := by rw [mul_assoc]
    _ = star v * (e₂ * v) := by rw [M.centralSupport_mul_self e₂]
    _ = e₁ := by rw [hqv, hv₁]

/-- An operator `u ∈ M` whose initial projection `star u * u` is a star projection is a partial
isometry, so it implements an equivalence between its initial and final projections. -/
theorem of_isStarProjection_star_mul_self {u : H →L[ℂ] H} (hu : u ∈ M)
    (h : IsStarProjection (star u * u)) : ProjectionEquivalent M (star u * u) (u * star u) :=
  ⟨u, hu, ContinuousLinearMap.isPartialIsometry_iff_isStarPartialIsometry.2
    (isStarPartialIsometry_iff_isStarProjection_star_mul_self.2 h), rfl, rfl⟩

/-- Cutting down by a central projection `z` preserves Murray–von Neumann equivalence:
`p ∼ q` implies `z * p ∼ z * q`. -/
theorem mul_left {z : H →L[ℂ] H} (hz : M.IsCentralProjection z) (h : ProjectionEquivalent M p q) :
    ProjectionEquivalent M (z * p) (z * q) := by
  have hp := h.isStarProjection_left
  have hpM := h.mem_left
  obtain ⟨v, hvM, -, hvp, hvq⟩ := h
  have hzz : z * z = z := hz.isStarProjection.isIdempotentElem.eq
  have hzs : star z = z := hz.isStarProjection.isSelfAdjoint.star_eq
  have hinit : star (z * v) * (z * v) = z * p := by
    calc star (z * v) * (z * v)
      _ = star v * (z * z) * v := by simp only [star_mul, hzs, mul_assoc]
      _ = z * p := by rw [hzz, ← (hz.commute (star_mem hvM)).eq, mul_assoc, hvp]
  have hfinal : (z * v) * star (z * v) = z * q := by
    calc z * v * star (z * v)
      _ = z * (v * star v) * z := by simp only [star_mul, hzs, mul_assoc]
      _ = z * q := by
        rw [mul_assoc, ← (hz.commute (mul_mem hvM (star_mem hvM))).eq, ← mul_assoc, hzz, hvq]
  have hu := of_isStarProjection_star_mul_self (mul_mem hz.mem hvM)
    (hinit ▸ hz.isStarProjection.mul hp (hz.commute hpM))
  rwa [hinit, hfinal] at hu

/-- Murray–von Neumann equivalence restricts to subprojections: if `p ∼ q` and `e ≤ p` is a
projection of `M`, then `e` is equivalent to some projection `f ≤ q`. -/
theorem exists_le_projectionEquivalent_of_le (h : ProjectionEquivalent M p q) {e : H →L[ℂ] H}
    (he : IsStarProjection e) (heM : e ∈ M) (hep : e ≤ p) :
    ∃ f, f ≤ q ∧ ProjectionEquivalent M e f := by
  have hp := h.isStarProjection_left
  have hq := h.isStarProjection_right
  obtain ⟨v, hvM, hv, hvp, hvq⟩ := h
  have hinit : star (v * e) * (v * e) = e := by
    calc star (v * e) * (v * e)
      _ = e * (star v * v) * e := by simp only [star_mul, he.isSelfAdjoint.star_eq, mul_assoc]
      _ = e := by rw [hvp, (he.le_iff_mul_eq_left hp).1 hep, he.isIdempotentElem.eq]
  have hu := of_isStarProjection_star_mul_self (mul_mem hvM heM) (hinit.symm ▸ he)
  rw [hinit] at hu
  refine ⟨_, ?_, hu⟩
  have hqv : q * v = v := by
    rw [← hvq]
    exact (ContinuousLinearMap.isPartialIsometry_iff_isStarPartialIsometry.1 hv).mul_star_mul_self
  rw [hu.isStarProjection_right.le_iff_mul_eq_right hq, ← mul_assoc, ← mul_assoc, hqv]

open Filter Topology in
/-- Partial isometries `v i ∈ M` with initial projections `p i` and final projections `q i`, where
the `p i` have mutually orthogonal ranges and so do the `q i`, have finite sums converging strongly
to a partial isometry `w ∈ M` with `w * p i = v i` for every `i`. -/
private theorem exists_tendsto_sum_of_pairwise {ι : Type*} {p q : ι → M.Projection}
    (hp : Pairwise fun i j ↦ (p i : H →L[ℂ] H) * p j = 0)
    (hq : Pairwise fun i j ↦ (q i : H →L[ℂ] H) * q j = 0) {v : ι → H →L[ℂ] H}
    (hvM : ∀ i, v i ∈ M) (hv : ∀ i, IsStarPartialIsometry (v i))
    (hvp : ∀ i, star (v i) * v i = p i) (hvq : ∀ i, v i * star (v i) = q i) :
    ∃ w ∈ M, IsStarPartialIsometry w ∧ (∀ i, w * p i = v i) ∧
      ∀ ξ, Tendsto (fun s : Finset ι ↦ (∑ i ∈ s, v i) ξ) atTop (𝓝 (w ξ)) := by
  have hvpi (i : ι) : v i * p i = v i := by rw [← hvp i, (hv i).mul_star_mul_self_assoc]
  have hqvi (i : ι) : (q i : H →L[ℂ] H) * v i = v i := by rw [← hvq i, (hv i).mul_star_mul_self]
  -- Distinct `v i` have orthogonal initial and final projections.
  have hortho : Pairwise fun i j ↦ IsStarOrtho (v i) (v j) := fun i j hij ↦ by
    refine ⟨?_, ?_⟩
    · rw [← hvpi i, ← hvpi j, star_mul, (p j).star_coe, mul_assoc, ← mul_assoc (p i : H →L[ℂ] H),
        hp hij, zero_mul, mul_zero]
    · rw [← hqvi i, ← hqvi j, star_mul, (q j).star_coe, mul_assoc, ← mul_assoc (q j : H →L[ℂ] H),
        hq hij.symm, zero_mul, mul_zero]
  -- The finite partial sums are partial isometries with initial projection `∑ i ∈ s, p i`, each
  -- extending the earlier ones.
  have hVV (s : Finset ι) :
      star (∑ i ∈ s, v i) * ∑ i ∈ s, v i = ∑ i ∈ s, (p i : H →L[ℂ] H) := by
    simp only [(hortho.set_pairwise _).star_sum_mul_sum_of_isStarOrtho, hvp]
  have hP (s : Finset ι) : IsStarProjection (∑ i ∈ s, (p i : H →L[ℂ] H)) :=
    IsStarProjection.sum (fun i _ ↦ (p i).isStarProjection) fun i _ j _ hij ↦
      ((p i).isStarProjection.isSelfAdjoint.isStarOrtho_iff_mul_eq_zero
        (p j).isStarProjection.isSelfAdjoint).2 (hp hij)
  have hext ⦃s t : Finset ι⦄ (hst : s ≤ t) :
      (∑ i ∈ t, v i) * (star (∑ i ∈ s, v i) * ∑ i ∈ s, v i) = ∑ i ∈ s, v i := by
    simp only [hVV, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single_of_mem i (hst hi) fun j _ hji ↦ ?_, hvpi]
    rw [← hvpi j, mul_assoc, hp hji, mul_zero]
  obtain ⟨w, hwM, hw, hwV, hlim⟩ := exists_partialIsometry_tendsto_of_extends (ι := Finset ι)
    (fun s ↦ sum_mem fun i _ ↦ hvM i) (fun s ↦ hVV s ▸ hP s) hext
  exact ⟨w, hwM, isStarPartialIsometry_iff_isStarProjection_star_mul_self.2 hw,
    fun i ↦ by simpa only [Finset.sum_singleton, hvp] using hwV {i}, hlim⟩

/-- **Orthogonal additivity of Murray–von Neumann equivalence.** If `p i ∼ q i` for every `i`, where
the projections `p i` have mutually orthogonal ranges and so do the `q i`, then
`⨆ i, p i ∼ ⨆ i, q i`. The implementing partial isometry is the strong limit of the finite sums of
the implementing partial isometries of the summands. -/
theorem iSup {ι : Type*} {p q : ι → M.Projection}
    (hp : Pairwise fun i j ↦ (p i : H →L[ℂ] H) * p j = 0)
    (hq : Pairwise fun i j ↦ (q i : H →L[ℂ] H) * q j = 0)
    (h : ∀ i, ProjectionEquivalent M (p i) (q i)) :
    ProjectionEquivalent M (⨆ i, p i : M.Projection) (⨆ i, q i : M.Projection) := by
  choose v hvM hv hvp hvq using h
  have hvi (i : ι) : IsStarPartialIsometry (v i) :=
    ContinuousLinearMap.isPartialIsometry_iff_isStarPartialIsometry.1 (hv i)
  obtain ⟨w, hwM, hwi, hwv, hlim⟩ := exists_tendsto_sum_of_pairwise hp hq hvM hvi hvp hvq
  set P : M.Projection := ⨆ i, p i
  set Q : M.Projection := ⨆ i, q i
  -- `w` vanishes off `P` and takes values in `Q`, since each partial sum does.
  have hwP : w * P = w := by
    have hVP (s : Finset ι) : (∑ i ∈ s, v i) * P = ∑ i ∈ s, v i := by
      refine (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [← hwv i, mul_assoc, Projection.le_iff_mul_eq_left.1 (le_iSup p i)]
    ext ξ
    refine tendsto_nhds_unique (hlim _) ((hlim ξ).congr fun s ↦ ?_)
    have h := congr($(hVP s) ξ)
    rw [mul_apply_eq_comp] at h
    exact h.symm
  have hQw : (Q : H →L[ℂ] H) * w = w := by
    have hQV (s : Finset ι) : (Q : H →L[ℂ] H) * ∑ i ∈ s, v i = ∑ i ∈ s, v i := by
      refine (Finset.mul_sum _ _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      have hqv : (q i : H →L[ℂ] H) * v i = v i := by rw [← hvq i, (hvi i).mul_star_mul_self]
      rw [← hqv, ← mul_assoc, Projection.le_iff_mul_eq_right.1 (le_iSup q i)]
    ext ξ
    rw [mul_apply_eq_comp]
    refine tendsto_nhds_unique (((Q : H →L[ℂ] H).continuous.tendsto _).comp (hlim ξ))
      ((hlim ξ).congr fun s ↦ ?_)
    have h := congr($(hQV s) ξ)
    rw [mul_apply_eq_comp] at h
    exact h.symm
  refine ⟨w, hwM, ContinuousLinearMap.isPartialIsometry_iff_isStarPartialIsometry.2 hwi, ?_, ?_⟩
  · -- The initial projection of `w` lies under `P` and above every `p i`.
    let E : M.Projection := ⟨star w * w, hwi.isStarProjection_star_mul_self,
      mul_mem (star_mem hwM) hwM⟩
    suffices E = P from congrArg Projection.val this
    refine le_antisymm (Projection.coe_le_coe.1 (hwi.star_mul_self_le_of_mul_eq_self
      P.isStarProjection hwP)) (iSup_le fun i ↦ Projection.le_iff_mul_eq_right.2 ?_)
    have := (hvi i).star_mul_self_mul_star_mul_self_of_mul_eq hwi (by rw [hvp i, hwv i])
    rwa [hvp i] at this
  · -- The final projection of `w` lies under `Q` and above every `q i = w p i w⋆`.
    let F : M.Projection :=
      ⟨w * star w, hwi.isStarProjection_mul_star_self, mul_mem hwM (star_mem hwM)⟩
    suffices F = Q from congrArg Projection.val this
    refine le_antisymm (Projection.coe_le_coe.1 (hwi.mul_star_self_le_of_mul_eq_self
      Q.isStarProjection hQw)) (iSup_le fun i ↦ Projection.coe_le_coe.1 ?_)
    calc (q i : H →L[ℂ] H) = w * p i * star w := by
          rw [← hvq i, ← hwv i, star_mul, (p i).star_coe, mul_assoc, ← mul_assoc (p i : H →L[ℂ] H),
            (p i).mul_self, ← mul_assoc]
      _ ≤ w * 1 * star w := star_right_conjugate_le_conjugate (p i).isStarProjection.le_one w
      _ = w * star w := by rw [mul_one]

end ProjectionEquivalent

/-- Murray–von Neumann subequivalence `p ≼ q` in `M`: `q` is a projection of `M`, and `p` is
Murray–von Neumann equivalent in `M` to a projection below `q`. -/
def ProjectionSubequivalent (M : VonNeumannAlgebra H) (p q : H →L[ℂ] H) : Prop :=
  IsStarProjection q ∧ q ∈ M ∧ ∃ e, e ≤ q ∧ ProjectionEquivalent M p e

/-- Unfolding of `VonNeumannAlgebra.ProjectionSubequivalent`: `p` is Murray–von Neumann equivalent
in `M` to a projection `e ≤ q`, where `q` is a projection of `M`. -/
theorem projectionSubequivalent_iff_exists_projectionEquivalent {M : VonNeumannAlgebra H}
    {p q : H →L[ℂ] H} :
    ProjectionSubequivalent M p q ↔
      IsStarProjection q ∧ q ∈ M ∧ ∃ e, e ≤ q ∧ ProjectionEquivalent M p e :=
  Iff.rfl

/-- Characterization of `VonNeumannAlgebra.ProjectionSubequivalent` by an implementing partial
isometry `v ∈ M` with initial projection `p` and final projection below `q`. -/
theorem projectionSubequivalent_iff {M : VonNeumannAlgebra H} {p q : H →L[ℂ] H} :
    ProjectionSubequivalent M p q ↔ IsStarProjection q ∧ q ∈ M ∧
      ∃ v : H →L[ℂ] H, v ∈ M ∧ v.IsPartialIsometry ∧ star v * v = p ∧ v * star v ≤ q :=
  ⟨fun ⟨hq, hqM, _, he, v, hvM, hv, hvp, hve⟩ => ⟨hq, hqM, v, hvM, hv, hvp, hve ▸ he⟩,
    fun ⟨hq, hqM, v, hvM, hv, hvp, hvq⟩ => ⟨hq, hqM, _, hvq, v, hvM, hv, hvp, rfl⟩⟩

/-- Equivalent projections are subequivalent. -/
theorem ProjectionEquivalent.projectionSubequivalent {M : VonNeumannAlgebra H} {p q : H →L[ℂ] H}
    (h : ProjectionEquivalent M p q) : ProjectionSubequivalent M p q :=
  ⟨h.isStarProjection_right, h.mem_right, q, le_rfl, h⟩

/-- A projection of `M` is subequivalent to every larger projection of `M`. -/
theorem projectionSubequivalent_of_le {M : VonNeumannAlgebra H} {p q : H →L[ℂ] H}
    (hp : IsStarProjection p) (hpM : p ∈ M) (hq : IsStarProjection q) (hqM : q ∈ M)
    (hpq : p ≤ q) : ProjectionSubequivalent M p q :=
  ⟨hq, hqM, p, hpq, .refl hp hpM⟩

namespace ProjectionSubequivalent

variable {M N : VonNeumannAlgebra H} {p q r : H →L[ℂ] H}

theorem isStarProjection_left (h : ProjectionSubequivalent M p q) : IsStarProjection p :=
  let ⟨_, _, _, _, he⟩ := h
  he.isStarProjection_left

theorem isStarProjection_right (h : ProjectionSubequivalent M p q) : IsStarProjection q :=
  h.1

theorem mem_left (h : ProjectionSubequivalent M p q) : p ∈ M :=
  let ⟨_, _, _, _, he⟩ := h
  he.mem_left

theorem mem_right (h : ProjectionSubequivalent M p q) : q ∈ M :=
  h.2.1

/-- Reflexivity of Murray–von Neumann subequivalence on star projections in `M`. -/
theorem refl (hp : IsStarProjection p) (hpM : p ∈ M) : ProjectionSubequivalent M p p :=
  (ProjectionEquivalent.refl hp hpM).projectionSubequivalent

/-- Murray–von Neumann subequivalence is monotone in the ambient von Neumann algebra. -/
theorem mono (hMN : M ≤ N) (h : ProjectionSubequivalent M p q) : ProjectionSubequivalent N p q :=
  let ⟨hq, hqM, e, he, hpe⟩ := h
  ⟨hq, hMN hqM, e, he, hpe.mono hMN⟩

/-- Transitivity of Murray–von Neumann subequivalence. -/
theorem trans (hpq : ProjectionSubequivalent M p q) (hqr : ProjectionSubequivalent M q r) :
    ProjectionSubequivalent M p r := by
  obtain ⟨-, -, e, heq, hpe⟩ := hpq
  obtain ⟨hr, hrM, f, hfr, hqf⟩ := hqr
  obtain ⟨g, hgf, heg⟩ :=
    hqf.exists_le_projectionEquivalent_of_le hpe.isStarProjection_right hpe.mem_right heq
  exact ⟨hr, hrM, g, hgf.trans hfr, hpe.trans heg⟩

/-- Cutting down by a central projection `z` preserves Murray–von Neumann subequivalence:
`p ≼ q` implies `z * p ≼ z * q`. -/
theorem mul_left {z : H →L[ℂ] H} (hz : M.IsCentralProjection z)
    (h : ProjectionSubequivalent M p q) : ProjectionSubequivalent M (z * p) (z * q) := by
  obtain ⟨hq, hqM, e, heq, hpe⟩ := h
  have he := hpe.isStarProjection_right
  have hzq := hz.isStarProjection.mul hq (hz.commute hqM)
  have hqe : q * e = e := (he.le_iff_mul_eq_right hq).1 heq
  refine ⟨hzq, mul_mem hz.mem hqM, z * e, ?_, hpe.mul_left hz⟩
  rw [(hz.isStarProjection.mul he (hz.commute hpe.mem_right)).le_iff_mul_eq_right hzq]
  -- `z` commutes with `q`, so `z * q * (z * e) = z * z * (q * e) = z * e`.
  calc z * q * (z * e)
    _ = z * (q * z) * e := by simp only [mul_assoc]
    _ = z * (z * q) * e := by rw [← (hz.commute hqM).eq]
    _ = z * e := by rw [← mul_assoc, hz.isStarProjection.isIdempotentElem.eq, mul_assoc, hqe]

end ProjectionSubequivalent

/-- Characterization of Murray–von Neumann equivalence `VonNeumannAlgebra.ProjectionEquivalent` in
terms of an implementing partial isometry in `M`. -/
theorem projectionEquivalent_iff {M : VonNeumannAlgebra H} {p q : H →L[ℂ] H} :
    ProjectionEquivalent M p q ↔
      ∃ v : H →L[ℂ] H, v ∈ M ∧ v.IsPartialIsometry ∧ star v * v = p ∧ v * star v = q :=
  Iff.rfl

/-- For any operator `x ∈ M`, its initial projection `x.kerᗮ.starProjection` and its final
projection `x.range.topologicalClosure.starProjection` are Murray–von Neumann equivalent in `M`,
witnessed by `x.polarFactor`. -/
theorem projectionEquivalent_orthogonal_ker_topologicalClosure_range {M : VonNeumannAlgebra H}
    {x : H →L[ℂ] H} (hx : x ∈ M) :
    ProjectionEquivalent M x.kerᗮ.starProjection x.range.topologicalClosure.starProjection :=
  ProjectionEquivalent.of_isPartialIsometry (polarFactor_mem hx) x.isPartialIsometry_polarFactor
    x.star_polarFactor_mul_polarFactor x.polarFactor_mul_star_polarFactor

/-- **Kaplansky's parallelogram law.** For any two projections `p, q : M.Projection` in a von
Neumann algebra `M`, `(p ⊔ q) - p` and `q - (p ⊓ q)` are Murray–von Neumann equivalent in `M`. -/
theorem parallelogram_projectionEquivalent {M : VonNeumannAlgebra H} (p q : M.Projection) :
    ProjectionEquivalent M ((p ⊔ q : M.Projection) - p) (q - (p ⊓ q : M.Projection)) := by
  set x : H →L[ℂ] H := (1 - (p : H →L[ℂ] H)) * q
  have hx : x ∈ M := mul_mem (sub_mem (one_mem M) p.coe_mem) q.coe_mem
  have hinit : x.kerᗮ.starProjection = (q : H →L[ℂ] H) - (p ⊓ q : M.Projection) :=
    Projection.starProjection_orthogonal_ker_one_sub_mul p q
  -- Pass to complements `qᶜ, pᶜ` via `star x = (1 - qᶜ) * pᶜ` and De Morgan's law.
  have hstar_x : star x = (1 - ((qᶜ : M.Projection) : H →L[ℂ] H)) * (pᶜ : M.Projection) := by
    simp only [x, star_mul, star_sub, star_one, Projection.star_coe, Projection.coe_compl,
      sub_sub_cancel]
  have hfinal : x.range.topologicalClosure.starProjection =
      (p ⊔ q : M.Projection) - (p : H →L[ℂ] H) := by
    have hrange : x.range.topologicalClosure = (star x).kerᗮ := by
      simpa only [ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.star_eq_adjoint] using
        (ContinuousLinearMap.orthogonal_ker (x†)).symm
    rw [Submodule.starProjection_inj.2 hrange, hstar_x,
      Projection.starProjection_orthogonal_ker_one_sub_mul qᶜ pᶜ,
      inf_comm, ← Projection.compl_sup, Projection.coe_compl, Projection.coe_compl]
    abel
  rw [← hfinal, ← hinit]
  exact (projectionEquivalent_orthogonal_ker_topologicalClosure_range hx).symm

/-- Symmetric form of **Kaplansky's parallelogram law** with `p` and `q` interchanged:
`(p ⊔ q) - q` and `p - (p ⊓ q)` are Murray–von Neumann equivalent in `M`. -/
theorem parallelogram_projectionEquivalent' {M : VonNeumannAlgebra H} (p q : M.Projection) :
    ProjectionEquivalent M ((p ⊔ q : M.Projection) - q) (p - (p ⊓ q : M.Projection)) := by
  rw [sup_comm, inf_comm]
  exact parallelogram_projectionEquivalent q p

end VonNeumannAlgebra
