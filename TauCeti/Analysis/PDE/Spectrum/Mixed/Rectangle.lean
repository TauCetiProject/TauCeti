/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Spectrum.Box
public import TauCeti.Analysis.PDE.Spectrum.Mixed.MinMax
import TauCeti.Analysis.PDE.Spectrum.Operator.Box
import TauCeti.Analysis.PDE.Spectrum.Rectangle
import TauCeti.Analysis.Sobolev.LipschitzDomain.Examples.BoxDomain

/-!
# The mixed eigenvalues of `-Δ` on a rectangle, listed by min–max

On the rectangle `R = (a 0, b 0) × (a 1, b 1)` of the Euclidean plane (`TauCeti.PDE.boxDomain` on
`Fin 2`), take the Dirichlet condition on the left side `Γ = {a 0} × (a 1, b 1)` and the Neumann
condition on the other three sides. This file identifies the first two min–max mixed eigenvalues
`λ₀(Γ) ≤ λ₁(Γ)` of `-Δ` (`TauCeti.PDE.mixedEigenvalue`, counted from `k = 0` with multiplicity)
when `R` has the Rellich property, which the unit square has
(`TauCeti.W1p.isCompactOperator_value_boxDomain_zero_one`). With `L₀ = b 0 - a 0` and
`L₁ = b 1 - a 1`:

* the min–max values are exactly the separated eigenvalues
  `((2k + 1) π / (2 L₀))² + (l π / L₁)²`, `k, l ≥ 0`;
* `λ₀(Γ) = (π / (2 L₀))²`, which holds on every box with a Dirichlet face;
* `λ₁(Γ) = min ((3 π / (2 L₀))²) ((π / (2 L₀))² + (π / L₁)²)`.

On the unit square `λ₀(Γ) = π² / 4` and `λ₁(Γ) = 5 π² / 4`, not `9 π² / 4`: the second mode
`sin (π x / 2) cos (π y)` oscillates in the Neumann direction, and its eigenvalue lies below that
of the second mode `sin (3 π x / 2)` of the interval with one Dirichlet endpoint.

The separated modes `sin ((2k + 1) π (x 0 - a 0) / (2 L₀)) cos (l π (x 1 - a 1) / L₁)` are
complete in `L²(R)` and are the only weak eigenfunctions
(`TauCeti.PDE.exists_ne_zero_forall_inner_gradient_eq_iff_boxDomain_left`), and the min–max values
are the weak mixed eigenvalues (`TauCeti.PDE.isMixedEigenvalue_iff_exists_mixedEigenvalue_eq`).
The list `λ₀(Γ) ≤ λ₁(Γ) ≤ ⋯` repeats each eigenvalue as often as its multiplicity, so `λ₁(Γ)` is
the second least eigenvalue only because the least one is simple
(`TauCeti.PDE.exists_value_ae_eq_mul_sin_of_forall_inner_gradient_eq_boxDomain_left`): two
orthonormal eigenfunctions for `λ₀(Γ)` cannot both be multiples of the same sine.

## Main declarations

* `TauCeti.PDE.range_mixedEigenvalue_laplacian_boxDomain_left`: the min–max values are the
  separated eigenvalues.
* `TauCeti.PDE.mixedEigenvalue_laplacian_boxDomain_zero`: `λ₀(Γ) = (π / (2 L₀))²` on a box with a
  Dirichlet face.
* `TauCeti.PDE.mixedEigenvalue_laplacian_boxDomain_left_zero_lt_one`: `λ₀(Γ) < λ₁(Γ)`.
* `TauCeti.PDE.mixedEigenvalue_laplacian_boxDomain_left_one`: the value of `λ₁(Γ)`.
* `TauCeti.PDE.mixedEigenvalue_laplacian_boxDomain_zero_one_left_zero` and
  `TauCeti.PDE.mixedEigenvalue_laplacian_boxDomain_zero_one_left_one`: `λ₀(Γ) = π² / 4` and
  `λ₁(Γ) = 5 π² / 4` on the unit square.

## References

* R. Courant and D. Hilbert, *Methods of Mathematical Physics*, Vol. I, Chapter VI, §1–§2 and §4
  (the min–max characterization with natural boundary conditions, and the eigenvalues of
  rectangles by separation of variables).
-/

public section

namespace TauCeti.PDE

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Real

attribute [local instance] W1pVanishingOn.instNormedAddCommGroup
  W1pVanishingOn.instInnerProductSpace

/-- **The least mixed eigenvalue of `-Δ` on a box with a Dirichlet face.** Let `Γ` be a part of
the hyperplane `xᵢ = aᵢ` whose closure contains the open face `xᵢ = aᵢ` of the box
`Ω = ∏ⱼ (aⱼ, bⱼ)`. If `Ω` has the Rellich property, the least min–max mixed eigenvalue `λ₀(Γ)` of
`-Δ` is `(π / (2 (bᵢ - aᵢ)))²`. -/
theorem mixedEigenvalue_laplacian_boxDomain_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure] {a b : ι → ℝ} {i : ι}
    {Γ : Set (EuclideanSpace ℝ ι)} (hab : ∀ j, a j < b j) (hΓ : ∀ x ∈ Γ, x i = a i)
    (hface : ∀ x : EuclideanSpace ℝ ι, x i = a i → (∀ j ≠ i, x j ∈ Ioo (a j) (b j)) →
      x ∈ closure Γ)
    (hK : IsCompactOperator (W1p.value (mu := mu) (Omega := boxDomain a b) (p := 2))) :
    mixedEigenvalue mu (boxDomain a b) Γ (fun _ ↦ 1) 0 0 0 = (π / (2 * (b i - a i))) ^ 2 := by
  have : Nonempty ι := ⟨i⟩
  have hmono := monotone_mixedEigenvalue_laplacian (disjoint_boxDomain_of_forall_apply_eq_left hΓ)
    hK (nonempty_boxDomain hab)
  have h := isLeast_spectrum_mixedOperator_laplacian_boxDomain hab hΓ hface hK
  rw [spectrum_mixedOperator_laplacian_eq_range (disjoint_boxDomain_of_forall_apply_eq_left hΓ) hK
    (nonempty_boxDomain hab)] at h
  exact IsLeast.unique ⟨mem_range_self 0, forall_mem_range.2 fun k ↦ hmono k.zero_le⟩ h

variable {a b : Fin 2 → ℝ}

/-- The left side `{a 0} × (a 1, b 1)` of a rectangle misses the rectangle. -/
private theorem disjoint_left_boxDomain :
    Disjoint {x : EuclideanSpace ℝ (Fin 2) | x 0 = a 0 ∧ x 1 ∈ Ioo (a 1) (b 1)}
      (boxDomain a b : Set (EuclideanSpace ℝ (Fin 2))) :=
  disjoint_boxDomain_of_forall_apply_eq_left (i := 0) fun _ hx ↦ hx.1

/-- `TauCeti.PDE.mixedEigenvalue_laplacian_boxDomain_zero` for the left side of a rectangle. -/
private theorem mixedEigenvalue_laplacian_boxDomain_left_zero (hab : ∀ i, a i < b i)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := boxDomain a b) (p := 2))) :
    mixedEigenvalue volume (boxDomain a b)
        {x : EuclideanSpace ℝ (Fin 2) | x 0 = a 0 ∧ x 1 ∈ Ioo (a 1) (b 1)} (fun _ ↦ 1) 0 0 0 =
      (π / (2 * (b 0 - a 0))) ^ 2 :=
  mixedEigenvalue_laplacian_boxDomain_zero (i := 0) hab (fun _ hx ↦ hx.1)
    (fun _ hx0 hx1 ↦ subset_closure ⟨hx0, hx1 1 (by decide)⟩) hK

/-- **The min–max mixed eigenvalues of a rectangle with one Dirichlet side.** On the rectangle
`(a 0, b 0) × (a 1, b 1)` with the Rellich property, with a Dirichlet condition on the left side
`Γ = {a 0} × (a 1, b 1)` and a Neumann condition on the other three sides, the values `λₖ(Γ)` of the
min–max principle are exactly the numbers
`((2k + 1) π / (2 (b 0 - a 0)))² + (l π / (b 1 - a 1))²`, `k, l ∈ ℕ`. -/
theorem range_mixedEigenvalue_laplacian_boxDomain_left (hab : ∀ i, a i < b i)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := boxDomain a b) (p := 2))) :
    range (mixedEigenvalue volume (boxDomain a b)
        {x : EuclideanSpace ℝ (Fin 2) | x 0 = a 0 ∧ x 1 ∈ Ioo (a 1) (b 1)} (fun _ ↦ 1) 0 0) =
      {kappa | ∃ k l : ℕ,
        kappa = ((2 * k + 1) * π / (2 * (b 0 - a 0))) ^ 2 + (l * π / (b 1 - a 1)) ^ 2} := by
  ext kappa
  rw [mem_range, mem_ofPred_eq, ← exists_ne_zero_forall_inner_gradient_eq_iff_boxDomain_left hab,
    ← isMixedEigenvalue_iff_exists_mixedEigenvalue_eq _ isCoercive_mixedForm_laplacian_one
      disjoint_left_boxDomain
      (fun _ _ ↦ energyFormH1_one_zero_zero_comm _ _) hK (nonempty_boxDomain hab),
    isMixedEigenvalue_iff]
  simp only [energyFormH1_one_zero_zero_eq_inner]

/-- **The least mixed eigenvalue of the rectangle occurs once in the min–max list**:
`λ₀(Γ) < λ₁(Γ)` for the left side `Γ = {a 0} × (a 1, b 1)` of a rectangle with the Rellich
property, since `λ₀(Γ)` is a simple eigenvalue. -/
theorem mixedEigenvalue_laplacian_boxDomain_left_zero_lt_one (hab : ∀ i, a i < b i)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := boxDomain a b) (p := 2))) :
    mixedEigenvalue volume (boxDomain a b)
        {x : EuclideanSpace ℝ (Fin 2) | x 0 = a 0 ∧ x 1 ∈ Ioo (a 1) (b 1)} (fun _ ↦ 1) 0 0 0 <
      mixedEigenvalue volume (boxDomain a b)
        {x : EuclideanSpace ℝ (Fin 2) | x 0 = a 0 ∧ x 1 ∈ Ioo (a 1) (b 1)} (fun _ ↦ 1) 0 0 1 := by
  have hΓ := disjoint_left_boxDomain (a := a) (b := b)
  have h0 := mixedEigenvalue_laplacian_boxDomain_left_zero hab hK
  obtain ⟨basis, u, hvalue, heq⟩ :=
    exists_hilbertBasis_mixedEigenvalue_laplacian hΓ hK (nonempty_boxDomain hab)
  refine (monotone_mixedEigenvalue_laplacian hΓ hK (nonempty_boxDomain hab)
    zero_le_one).lt_of_ne fun h01 ↦ ?_
  -- Both `e₀` and `e₁` are eigenfunctions for `λ₀(Γ)`, hence multiples of the same sine.
  obtain ⟨r₀, hr₀⟩ := exists_value_ae_eq_mul_sin_of_forall_inner_gradient_eq_boxDomain_left hab
    (u := u 0) fun v ↦ by rw [heq, h0]
  obtain ⟨r₁, hr₁⟩ := exists_value_ae_eq_mul_sin_of_forall_inner_gradient_eq_boxDomain_left hab
    (u := u 1) fun v ↦ by rw [heq, ← h01, h0]
  rw [hvalue] at hr₀ hr₁
  have he : r₁ • basis 0 = r₀ • basis 1 := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_smul r₁ (basis 0), Lp.coeFn_smul r₀ (basis 1), hr₀, hr₁]
      with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, Pi.smul_apply, Pi.smul_apply, h₃, h₄, smul_eq_mul, smul_eq_mul]
    ring
  -- Pairing with `e₀` gives `r₁ = 0`, so `e₁ = 0`, which is not a basis vector.
  have hr : r₁ = 0 := by
    have h := congrArg (fun f ↦ ⟪basis 0, f⟫_ℝ) he
    simp only [real_inner_smul_right, basis.orthonormal.inner_eq_zero zero_ne_one,
      real_inner_self_eq_norm_sq, basis.orthonormal.1 0] at h
    simpa using h
  refine basis.orthonormal.ne_zero 1 (Lp.ext (hr₁.trans ?_))
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (boxDomain a b :
    Set (EuclideanSpace ℝ (Fin 2))))] with x hx
  rw [hx, hr, zero_mul, Pi.zero_apply]

/-- Among the numbers `(2k + 1)² c² + l² d²`, `k, l ∈ ℕ`, those above `c²` are at least
`min (9 c²) (c² + d²)`: either `l ≥ 1`, or `l = 0` and `k ≥ 1`. -/
private theorem min_le_of_sq_lt_sq_mul_add_sq_mul {c d : ℝ} (k l : ℕ)
    (h : c ^ 2 < (2 * k + 1) ^ 2 * c ^ 2 + l ^ 2 * d ^ 2) :
    min (9 * c ^ 2) (c ^ 2 + d ^ 2) ≤ (2 * k + 1) ^ 2 * c ^ 2 + l ^ 2 * d ^ 2 := by
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hk1 : (1 : ℝ) ≤ (2 * k + 1) ^ 2 := by nlinarith
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at h
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h9 : (9 : ℝ) ≤ (2 * k + 1) ^ 2 := by nlinarith
      refine (min_le_left _ _).trans ?_
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right h9 (sq_nonneg c)]
  · have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    have hl2 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
    refine (min_le_right _ _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hk1 (sq_nonneg c),
      mul_le_mul_of_nonneg_right hl2 (sq_nonneg d)]

/-- **The second mixed eigenvalue of a rectangle with one Dirichlet side.** On the rectangle
`(a 0, b 0) × (a 1, b 1)` with the Rellich property, with a Dirichlet condition on the left side
`Γ = {a 0} × (a 1, b 1)` and a Neumann condition on the other three sides, the min–max value
`λ₁(Γ)` is the smaller of `(3 π / (2 (b 0 - a 0)))²`, the eigenvalue of
`sin (3 π (x 0 - a 0) / (2 (b 0 - a 0)))`, and `(π / (2 (b 0 - a 0)))² + (π / (b 1 - a 1))²`, the
eigenvalue of `sin (π (x 0 - a 0) / (2 (b 0 - a 0))) cos (π (x 1 - a 1) / (b 1 - a 1))`. -/
theorem mixedEigenvalue_laplacian_boxDomain_left_one (hab : ∀ i, a i < b i)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := boxDomain a b) (p := 2))) :
    mixedEigenvalue volume (boxDomain a b)
        {x : EuclideanSpace ℝ (Fin 2) | x 0 = a 0 ∧ x 1 ∈ Ioo (a 1) (b 1)} (fun _ ↦ 1) 0 0 1 =
      min ((3 * π / (2 * (b 0 - a 0))) ^ 2)
        ((π / (2 * (b 0 - a 0))) ^ 2 + (π / (b 1 - a 1)) ^ 2) := by
  have hrange := range_mixedEigenvalue_laplacian_boxDomain_left hab hK
  have h0 := mixedEigenvalue_laplacian_boxDomain_left_zero hab hK
  have h01 := mixedEigenvalue_laplacian_boxDomain_left_zero_lt_one hab hK
  have hmono := monotone_mixedEigenvalue_laplacian disjoint_left_boxDomain hK
    (nonempty_boxDomain hab)
  -- In terms of `c = π / (2 L₀)` and `d = π / L₁`, the eigenvalues are `(2k + 1)² c² + l² d²`.
  set c := π / (2 * (b 0 - a 0)) with hc_def
  set d := π / (b 1 - a 1) with hd_def
  have hc : 0 < c := div_pos Real.pi_pos (by linarith [hab 0])
  have hd : 0 < d := div_pos Real.pi_pos (by linarith [hab 1])
  have hform (k l : ℕ) : ((2 * k + 1) * π / (2 * (b 0 - a 0))) ^ 2 + (l * π / (b 1 - a 1)) ^ 2 =
      (2 * k + 1) ^ 2 * c ^ 2 + l ^ 2 * d ^ 2 := by
    rw [hc_def, hd_def]
    ring
  have h3 : (3 * π / (2 * (b 0 - a 0))) ^ 2 = 9 * c ^ 2 := by
    rw [hc_def]
    ring
  rw [h3]
  rw [h0] at h01
  have hmin : c ^ 2 < min (9 * c ^ 2) (c ^ 2 + d ^ 2) :=
    lt_min (by nlinarith [mul_pos hc hc]) (by nlinarith [mul_pos hd hd])
  refine (le_antisymm ?_ ?_).symm
  · -- `λ₁(Γ) > λ₀(Γ)` is the least eigenvalue above `c²`.
    obtain ⟨k, l, hkl⟩ : mixedEigenvalue volume (boxDomain a b)
        {x : EuclideanSpace ℝ (Fin 2) | x 0 = a 0 ∧ x 1 ∈ Ioo (a 1) (b 1)} (fun _ ↦ 1) 0 0 1 ∈
        {kappa | ∃ k l : ℕ,
          kappa = ((2 * k + 1) * π / (2 * (b 0 - a 0))) ^ 2 + (l * π / (b 1 - a 1)) ^ 2} :=
      hrange ▸ mem_range_self 1
    rw [hkl, hform] at h01 ⊢
    exact min_le_of_sq_lt_sq_mul_add_sq_mul k l h01
  · -- The minimum is an eigenvalue above `λ₀(Γ)`, so it is `λⱼ(Γ)` for some `j ≥ 1`.
    obtain ⟨j, hj⟩ : min (9 * c ^ 2) (c ^ 2 + d ^ 2) ∈ range (mixedEigenvalue volume
        (boxDomain a b) {x : EuclideanSpace ℝ (Fin 2) | x 0 = a 0 ∧ x 1 ∈ Ioo (a 1) (b 1)}
        (fun _ ↦ 1) 0 0) := by
      rw [hrange]
      rcases min_choice (9 * c ^ 2) (c ^ 2 + d ^ 2) with h | h <;> rw [h]
      · exact ⟨1, 0, by rw [hform]; push_cast; ring⟩
      · exact ⟨0, 1, by rw [hform]; push_cast; ring⟩
    have hj0 : j ≠ 0 := by
      rintro rfl
      rw [h0] at hj
      exact hmin.ne hj
    rw [← hj]
    exact hmono (Nat.one_le_iff_ne_zero.2 hj0)

/-- **The least mixed eigenvalue of the unit square with one Dirichlet side** is `λ₀(Γ) = π² / 4`,
for `Γ = {0} × (0, 1)` with the Neumann condition on the other three sides. -/
theorem mixedEigenvalue_laplacian_boxDomain_zero_one_left_zero :
    mixedEigenvalue volume (boxDomain (0 : Fin 2 → ℝ) 1)
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ x 1 ∈ Ioo 0 1} (fun _ ↦ 1) 0 0 0 = π ^ 2 / 4 := by
  have h := mixedEigenvalue_laplacian_boxDomain_left_zero (a := 0) (b := 1)
    (fun _ ↦ zero_lt_one) W1p.isCompactOperator_value_boxDomain_zero_one
  simp only [Pi.one_apply, Pi.zero_apply, sub_zero, mul_one] at h
  rw [h]
  ring

/-- **The second mixed eigenvalue of the unit square with one Dirichlet side** is
`λ₁(Γ) = 5 π² / 4 = (π / 2)² + π²`, with eigenfunction `sin (π x / 2) cos (π y)`, for
`Γ = {0} × (0, 1)` with the Neumann condition on the other three sides. It is not `9 π² / 4`, the
second eigenvalue `(3 π / 2)²` of the interval `(0, 1)` with a Dirichlet condition at `0`. -/
theorem mixedEigenvalue_laplacian_boxDomain_zero_one_left_one :
    mixedEigenvalue volume (boxDomain (0 : Fin 2 → ℝ) 1)
      {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ x 1 ∈ Ioo 0 1} (fun _ ↦ 1) 0 0 1 =
      5 * π ^ 2 / 4 := by
  have h := mixedEigenvalue_laplacian_boxDomain_left_one (a := 0) (b := 1)
    (fun _ ↦ zero_lt_one) W1p.isCompactOperator_value_boxDomain_zero_one
  simp only [Pi.one_apply, Pi.zero_apply, sub_zero, mul_one, div_one] at h
  rw [h, min_eq_right (by nlinarith [Real.pi_pos])]
  ring

end TauCeti.PDE
