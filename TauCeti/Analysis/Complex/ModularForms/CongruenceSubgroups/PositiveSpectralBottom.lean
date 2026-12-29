/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ModularForms.CongruenceSubgroups.MeanZero
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.RayleighBottom
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SemiboundedForm.Representation

/-!
# The positive spectral bottom of `Γ \ ℍ`

Let `Γ ≤ SL(2, ℤ)` have finite index, let `Δ = Subgroup.friedrichsLaplacian Γ` be the nonnegative
self-adjoint hyperbolic Laplacian on `H = L²(Γ \ ℍ, μ_Γ)`, and let `H⁰ = (ker Δ)ᗮ` be the subspace
of the `u` with `∫ u dμ_Γ = 0`. The **positive spectral bottom** of `Γ \ ℍ`
(`Subgroup.positiveSpectralBottom Γ`) is the infimum of the Rayleigh quotients

`λ′₁(Γ) = inf {re ⟪Δ u, u⟫ / ‖u‖² : u ∈ dom Δ ∩ H⁰, u ≠ 0}`.

Removing the constants, which span the kernel of `Δ`, makes this the bottom of the spectrum of `Δ`
on the orthogonal complement of its kernel: the Rayleigh infimum over all nonzero vectors is `0`,
attained by the constant `1`. For congruence subgroups `Γ`, this is the number that Selberg's
eigenvalue conjecture bounds below by `1/4` and that Luo, Rudnick and Sarnak bound below by
`21/100`; neither bound is asserted for general finite-index `Γ`.

The set of Rayleigh quotients is nonempty, since `H⁰` contains a vector of the domain of `Δ` on
which `Δ` does not vanish (`Subgroup.exists_mem_meanZeroL2_friedrichsLaplacian_ne_zero`), and it is
bounded below by `0`, so `λ′₁(Γ)` is its greatest lower bound
(`Subgroup.isGLB_positiveSpectralBottom`) and `0 ≤ λ′₁(Γ)`. Equivalently, `λ′₁(Γ)` is the largest
constant `c` with `c ‖u‖² ≤ re ⟪Δ u, u⟫` for every mean-zero `u` in the domain
(`Subgroup.le_positiveSpectralBottom_iff`). A nonzero eigenvector for a real eigenvalue `μ ≠ 0` is
mean-zero, being orthogonal to the kernel, so `λ′₁(Γ) ≤ μ`; when moreover `μ` bounds the form below
on `H⁰`, `λ′₁(Γ) = μ`.

The infimum is the same over the domain of the closed Dirichlet form `q = Subgroup.dirichletForm Γ`,
that is over the mean-zero vectors of finite energy
(`Subgroup.isGLB_positiveSpectralBottom_dirichletForm`):

`λ′₁(Γ) = inf {re q(u, u) / ‖u‖² : u ∈ dom q ∩ H⁰, u ≠ 0}`.

Indeed `Δ` is the operator of the closed form `q`, and since `H⁰` reduces `Δ`
(`Subgroup.isReducing_meanZeroL2_friedrichsLaplacian`), the mean-zero vectors of the domain of `Δ`
approximate every mean-zero vector of finite energy together with its energy
(`TauCeti.SemiboundedForm.exists_seq_mem_tendsto_inner_operator`), so the two infima agree
(`TauCeti.SemiboundedForm.isGLB_rayleigh_form_iff`). In particular
`λ′₁(Γ) ‖u‖² ≤ re q(u, u)` for every mean-zero `u` of finite energy
(`Subgroup.positiveSpectralBottom_mul_norm_sq_le_re_dirichletForm`), which is the form in which a
lower bound for `λ′₁(Γ)` becomes an inequality for the Dirichlet energy.

## Main declarations

* `Subgroup.positiveSpectralBottom`: the positive spectral bottom `λ′₁(Γ)`, the Rayleigh infimum
  `LinearPMap.rayleighBottom` of `Δ` on `H⁰`.
* `Subgroup.isGLB_positiveSpectralBottom`: it is the infimum of the Rayleigh quotients of `Δ` over
  the nonzero mean-zero vectors of its domain.
* `Subgroup.positiveSpectralBottom_nonneg`: `0 ≤ λ′₁(Γ)`.
* `Subgroup.positiveSpectralBottom_le_re_inner_div`,
  `Subgroup.positiveSpectralBottom_mul_norm_sq_le_re_inner`: `λ′₁(Γ)` bounds the Rayleigh quotient
  of every nonzero mean-zero vector of the domain.
* `Subgroup.le_positiveSpectralBottom_iff`: `c ≤ λ′₁(Γ)` iff `c ‖u‖² ≤ re ⟪Δ u, u⟫` on
  `dom Δ ∩ H⁰`.
* `Subgroup.positiveSpectralBottom_le_of_apply_eq_smul`,
  `Subgroup.positiveSpectralBottom_eq_of_apply_eq_smul`: comparison with an eigenvalue.
* `Subgroup.isGLB_positiveSpectralBottom_dirichletForm`,
  `Subgroup.le_positiveSpectralBottom_iff_dirichletForm`,
  `Subgroup.positiveSpectralBottom_mul_norm_sq_le_re_dirichletForm`: the same infimum over the form
  domain.

## References

* W. Luo, Z. Rudnick and P. Sarnak, *On Selberg's eigenvalue conjecture*, Geom. Funct. Anal. 5
  (1995), 387–401.
* H. Iwaniec, *Spectral Methods of Automorphic Forms*, second edition, Graduate Studies in
  Mathematics 53, American Mathematical Society, 2002, §4.1 and §11.1.
* G. Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS (2014), §4.3, Theorem 4.10.
-/

public section

noncomputable section

open MeasureTheory
open scoped MatrixGroups InnerProductSpace

namespace Subgroup

variable (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]

/-! ### The definition -/

/-- **The positive spectral bottom** `λ′₁(Γ)` of `Γ \ ℍ`, for `Γ` of finite index: the infimum of
the Rayleigh quotients `re ⟪Δ u, u⟫ / ‖u‖²` of the hyperbolic Laplacian `Δ` over the nonzero vectors
`u` of its domain with `∫ u dμ_Γ = 0`. -/
def positiveSpectralBottom : ℝ :=
  Γ.friedrichsLaplacian.rayleighBottom (Γ.quotientVolume.meanZeroL2 ℂ)

/-- `λ′₁(Γ)` is the Rayleigh infimum `LinearPMap.rayleighBottom` of the hyperbolic Laplacian of
`Γ \ ℍ` on the mean-zero subspace. -/
theorem positiveSpectralBottom_eq_rayleighBottom :
    Γ.positiveSpectralBottom =
      Γ.friedrichsLaplacian.rayleighBottom (Γ.quotientVolume.meanZeroL2 ℂ) :=
  (rfl)

/-- `λ′₁(Γ)` is the infimum of the Rayleigh quotients of the hyperbolic Laplacian of `Γ \ ℍ` over
the nonzero mean-zero vectors of its domain. -/
theorem positiveSpectralBottom_def :
    Γ.positiveSpectralBottom =
      sInf ((fun u : Γ.friedrichsLaplacian.domain ↦
          RCLike.re ⟪Γ.friedrichsLaplacian u, (u : Lp ℂ 2 Γ.quotientVolume)⟫_ℂ /
            ‖(u : Lp ℂ 2 Γ.quotientVolume)‖ ^ 2) ''
        {u | (u : Lp ℂ 2 Γ.quotientVolume) ∈ Γ.quotientVolume.meanZeroL2 ℂ ∧
          (u : Lp ℂ 2 Γ.quotientVolume) ≠ 0}) :=
  LinearPMap.rayleighBottom_def _ _

/-- The form of the hyperbolic Laplacian is bounded below by `0` on the mean-zero subspace, in the
shape used by the `LinearPMap.rayleighBottom` API. -/
private theorem zero_mul_norm_sq_le_re_inner (u : Γ.friedrichsLaplacian.domain)
    (_ : (u : Lp ℂ 2 Γ.quotientVolume) ∈ Γ.quotientVolume.meanZeroL2 ℂ) :
    0 * ‖(u : Lp ℂ 2 Γ.quotientVolume)‖ ^ 2 ≤
      RCLike.re ⟪Γ.friedrichsLaplacian u, (u : Lp ℂ 2 Γ.quotientVolume)⟫_ℂ := by
  simpa only [zero_mul] using Γ.re_inner_friedrichsLaplacian_self_nonneg u

/-- The domain of the hyperbolic Laplacian contains a nonzero mean-zero vector: one on which the
Laplacian does not vanish. -/
private theorem exists_mem_meanZeroL2_ne_zero : ∃ u : Γ.friedrichsLaplacian.domain,
    (u : Lp ℂ 2 Γ.quotientVolume) ∈ Γ.quotientVolume.meanZeroL2 ℂ ∧
      (u : Lp ℂ 2 Γ.quotientVolume) ≠ 0 := by
  obtain ⟨u, hu, hΔu⟩ := Γ.exists_mem_meanZeroL2_friedrichsLaplacian_ne_zero
  refine ⟨u, hu, fun h0 ↦ hΔu ?_⟩
  rw [show u = 0 from Subtype.ext h0, LinearPMap.map_zero]

/-- **The positive spectral bottom is the greatest lower bound of the mean-zero Rayleigh
quotients.** The set of Rayleigh quotients `re ⟪Δ u, u⟫ / ‖u‖²` over the nonzero mean-zero vectors
`u` of the domain of the hyperbolic Laplacian of `Γ \ ℍ` is nonempty and bounded below by `0`, and
`λ′₁(Γ)` is its greatest lower bound. -/
theorem isGLB_positiveSpectralBottom :
    IsGLB ((fun u : Γ.friedrichsLaplacian.domain ↦
        RCLike.re ⟪Γ.friedrichsLaplacian u, (u : Lp ℂ 2 Γ.quotientVolume)⟫_ℂ /
          ‖(u : Lp ℂ 2 Γ.quotientVolume)‖ ^ 2) ''
      {u | (u : Lp ℂ 2 Γ.quotientVolume) ∈ Γ.quotientVolume.meanZeroL2 ℂ ∧
        (u : Lp ℂ 2 Γ.quotientVolume) ≠ 0}) Γ.positiveSpectralBottom :=
  LinearPMap.isGLB_rayleighBottom Γ.zero_mul_norm_sq_le_re_inner Γ.exists_mem_meanZeroL2_ne_zero

/-- **The Rayleigh quotient bound.** The positive spectral bottom of `Γ \ ℍ` is at most the
Rayleigh quotient `re ⟪Δ u, u⟫ / ‖u‖²` of every nonzero vector `u` of the domain of the hyperbolic
Laplacian with `∫ u dμ_Γ = 0`. -/
theorem positiveSpectralBottom_le_re_inner_div {u : Γ.friedrichsLaplacian.domain}
    (hu : (u : Lp ℂ 2 Γ.quotientVolume) ∈ Γ.quotientVolume.meanZeroL2 ℂ)
    (hu0 : (u : Lp ℂ 2 Γ.quotientVolume) ≠ 0) :
    Γ.positiveSpectralBottom ≤
      RCLike.re ⟪Γ.friedrichsLaplacian u, (u : Lp ℂ 2 Γ.quotientVolume)⟫_ℂ /
        ‖(u : Lp ℂ 2 Γ.quotientVolume)‖ ^ 2 :=
  LinearPMap.rayleighBottom_le_re_inner_div Γ.zero_mul_norm_sq_le_re_inner hu hu0

/-- **The positive spectral bottom of `Γ \ ℍ` is nonnegative.** -/
theorem positiveSpectralBottom_nonneg : 0 ≤ Γ.positiveSpectralBottom :=
  LinearPMap.rayleighBottom_nonneg fun u _ ↦ Γ.re_inner_friedrichsLaplacian_self_nonneg u

/-! ### The variational characterization -/

/-- **The spectral gap of the quadratic form.** For every vector `u` of the domain of the
hyperbolic Laplacian of `Γ \ ℍ` with `∫ u dμ_Γ = 0`, including `u = 0`,
`λ′₁(Γ) ‖u‖² ≤ re ⟪Δ u, u⟫`. -/
theorem positiveSpectralBottom_mul_norm_sq_le_re_inner (u : Γ.friedrichsLaplacian.domain)
    (hu : (u : Lp ℂ 2 Γ.quotientVolume) ∈ Γ.quotientVolume.meanZeroL2 ℂ) :
    Γ.positiveSpectralBottom * ‖(u : Lp ℂ 2 Γ.quotientVolume)‖ ^ 2 ≤
      RCLike.re ⟪Γ.friedrichsLaplacian u, (u : Lp ℂ 2 Γ.quotientVolume)⟫_ℂ :=
  LinearPMap.rayleighBottom_mul_norm_sq_le_re_inner Γ.zero_mul_norm_sq_le_re_inner u hu

/-- **The variational characterization of the positive spectral bottom.** A real number `c` is at
most `λ′₁(Γ)` exactly when `c ‖u‖² ≤ re ⟪Δ u, u⟫` for every vector `u` of the domain of the
hyperbolic Laplacian of `Γ \ ℍ` with `∫ u dμ_Γ = 0`. -/
theorem le_positiveSpectralBottom_iff {c : ℝ} :
    c ≤ Γ.positiveSpectralBottom ↔
      ∀ u : Γ.friedrichsLaplacian.domain,
        (u : Lp ℂ 2 Γ.quotientVolume) ∈ Γ.quotientVolume.meanZeroL2 ℂ →
          c * ‖(u : Lp ℂ 2 Γ.quotientVolume)‖ ^ 2 ≤
            RCLike.re ⟪Γ.friedrichsLaplacian u, (u : Lp ℂ 2 Γ.quotientVolume)⟫_ℂ :=
  LinearPMap.le_rayleighBottom_iff Γ.zero_mul_norm_sq_le_re_inner Γ.exists_mem_meanZeroL2_ne_zero

/-! ### Comparison with eigenvalues -/

/-- **An eigenvalue bounds the positive spectral bottom.** If a nonzero vector `u` of the domain of
the hyperbolic Laplacian of `Γ \ ℍ` satisfies `Δ u = μ u` for a real `μ ≠ 0`, then
`λ′₁(Γ) ≤ μ`. Such a `u` is orthogonal to the kernel of `Δ`, so it has `∫ u dμ_Γ = 0`. -/
theorem positiveSpectralBottom_le_of_apply_eq_smul {u : Γ.friedrichsLaplacian.domain} {μ : ℝ}
    (hu0 : (u : Lp ℂ 2 Γ.quotientVolume) ≠ 0) (hμ : μ ≠ 0)
    (h : Γ.friedrichsLaplacian u = (μ : ℂ) • (u : Lp ℂ 2 Γ.quotientVolume)) :
    Γ.positiveSpectralBottom ≤ μ := by
  have hu : (u : Lp ℂ 2 Γ.quotientVolume) ∈ Γ.quotientVolume.meanZeroL2 ℂ := by
    rw [meanZeroL2_eq_orthogonal_ker_friedrichsLaplacian]
    exact Γ.isSelfAdjoint_friedrichsLaplacian.isFormalAdjoint.mem_orthogonal_ker_of_apply_eq_smul u
      (Complex.ofReal_ne_zero.2 hμ) h
  exact LinearPMap.rayleighBottom_le_of_apply_eq_smul Γ.zero_mul_norm_sq_le_re_inner hu hu0 h

/-- **An eigenvalue that bounds the form is the positive spectral bottom.** If a nonzero vector
`u` of the domain of the hyperbolic Laplacian of `Γ \ ℍ` satisfies `Δ u = μ u` for a real `μ ≠ 0`,
and `μ ‖v‖² ≤ re ⟪Δ v, v⟫` for every `v` of the domain with `∫ v dμ_Γ = 0`, then `λ′₁(Γ) = μ`. -/
theorem positiveSpectralBottom_eq_of_apply_eq_smul {u : Γ.friedrichsLaplacian.domain} {μ : ℝ}
    (hu0 : (u : Lp ℂ 2 Γ.quotientVolume) ≠ 0) (hμ : μ ≠ 0)
    (h : Γ.friedrichsLaplacian u = (μ : ℂ) • (u : Lp ℂ 2 Γ.quotientVolume))
    (hle : ∀ v : Γ.friedrichsLaplacian.domain,
      (v : Lp ℂ 2 Γ.quotientVolume) ∈ Γ.quotientVolume.meanZeroL2 ℂ →
        μ * ‖(v : Lp ℂ 2 Γ.quotientVolume)‖ ^ 2 ≤
          RCLike.re ⟪Γ.friedrichsLaplacian v, (v : Lp ℂ 2 Γ.quotientVolume)⟫_ℂ) :
    Γ.positiveSpectralBottom = μ :=
  le_antisymm (Γ.positiveSpectralBottom_le_of_apply_eq_smul hu0 hμ h)
    ((Γ.le_positiveSpectralBottom_iff).2 hle)

/-! ### The form domain -/

/-- **The variational characterization over the form domain.** A real number `c` is at most
`λ′₁(Γ)` exactly when `c ‖u‖² ≤ re q(u, u)` for every vector `u` of finite energy with
`∫ u dμ_Γ = 0`, where `q` is the closed Dirichlet form of `Γ \ ℍ`. -/
theorem le_positiveSpectralBottom_iff_dirichletForm {c : ℝ} :
    c ≤ Γ.positiveSpectralBottom ↔
      ∀ u : Γ.dirichletForm.domain,
        (u : Lp ℂ 2 Γ.quotientVolume) ∈ Γ.quotientVolume.meanZeroL2 ℂ →
          c * ‖(u : Lp ℂ 2 Γ.quotientVolume)‖ ^ 2 ≤ RCLike.re (Γ.dirichletForm.form u u) := by
  have key := Γ.dirichletForm.forall_mem_mul_norm_sq_le_re_form_iff Γ.isClosed_dirichletForm
    Γ.dense_domain_dirichletForm (U := Γ.quotientVolume.meanZeroL2 ℂ) (c := c)
  rw [operator_dirichletForm] at key
  exact Γ.le_positiveSpectralBottom_iff.trans
    (key Γ.isReducing_meanZeroL2_friedrichsLaplacian).symm

/-- **The energy bound.** For every vector `u` of finite energy with `∫ u dμ_Γ = 0`, including
`u = 0`, `λ′₁(Γ) ‖u‖² ≤ re q(u, u)`, where `q` is the closed Dirichlet form of `Γ \ ℍ`. -/
theorem positiveSpectralBottom_mul_norm_sq_le_re_dirichletForm (u : Γ.dirichletForm.domain)
    (hu : (u : Lp ℂ 2 Γ.quotientVolume) ∈ Γ.quotientVolume.meanZeroL2 ℂ) :
    Γ.positiveSpectralBottom * ‖(u : Lp ℂ 2 Γ.quotientVolume)‖ ^ 2 ≤
      RCLike.re (Γ.dirichletForm.form u u) :=
  (Γ.le_positiveSpectralBottom_iff_dirichletForm).1 le_rfl u hu

/-- **The positive spectral bottom over the form domain.** `λ′₁(Γ)` is also the greatest lower
bound of the Rayleigh quotients `re q(u, u) / ‖u‖²` of the closed Dirichlet form `q` of `Γ \ ℍ` over
the nonzero vectors `u` of finite energy with `∫ u dμ_Γ = 0`. -/
theorem isGLB_positiveSpectralBottom_dirichletForm :
    IsGLB ((fun u : Γ.dirichletForm.domain ↦
        RCLike.re (Γ.dirichletForm.form u u) / ‖(u : Lp ℂ 2 Γ.quotientVolume)‖ ^ 2) ''
      {u | (u : Lp ℂ 2 Γ.quotientVolume) ∈ Γ.quotientVolume.meanZeroL2 ℂ ∧
        (u : Lp ℂ 2 Γ.quotientVolume) ≠ 0}) Γ.positiveSpectralBottom := by
  have key := Γ.dirichletForm.isGLB_rayleigh_form_iff Γ.isClosed_dirichletForm
    Γ.dense_domain_dirichletForm (U := Γ.quotientVolume.meanZeroL2 ℂ)
    (m := Γ.positiveSpectralBottom)
  rw [operator_dirichletForm] at key
  exact (key Γ.isReducing_meanZeroL2_friedrichsLaplacian).2 Γ.isGLB_positiveSpectralBottom

end Subgroup
