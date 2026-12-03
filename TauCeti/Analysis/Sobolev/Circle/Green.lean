/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Green
public import TauCeti.Analysis.Sobolev.Circle.SpectralPower
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# The self-adjoint Laplacian on the circle and its Green operator

On the circle `AddCircle T`, `T ≠ 0`, the Laplacian `Δ = -∂²` multiplies the Fourier monomial
`e^{2πinx/T}` by `(2πn/T)²`. This file realizes it as an unbounded operator on the
Fourier-coefficient space `H⁰` with domain `H²` (`TauCeti.CircleSobolev.laplacianRealization`),
next to the realization `L = 1 - ∂²` of `TauCeti.CircleSobolev.oneAddLaplacian`: the two have
the same domain and `Δ = L - 1` (`TauCeti.CircleSobolev.laplacianRealization_apply_eq_sub`).

* `Δ` is self-adjoint (`TauCeti.CircleSobolev.isSelfAdjoint_laplacianRealization`) and has
  compact resolvent when the values lie in a finite-dimensional space
  (`TauCeti.CircleSobolev.hasCompactResolvent_laplacianRealization`, by Rellich's theorem for
  `H² → H⁰`). Its kernel consists of the constants
  (`TauCeti.CircleSobolev.ker_laplacianRealization`).
* So the abstract **Green operator** `G` of `LinearPMap.greenOperator` is defined: the bounded
  operator vanishing on the kernel and inverting `Δ` on its orthogonal complement. It is the
  Fourier multiplier of `TauCeti.CircleSobolev.greenOperator`, with symbol `(T/(2πn))²` for
  `n ≠ 0` and `0` for `n = 0` (`TauCeti.CircleSobolev.greenOperator_laplacianRealization_eq`).
  Thus `Δ G f = f - Π f`, where `Π f` is the constant term of `f`
  (`TauCeti.CircleSobolev.laplacianRealization_greenOperator`).

On the circle of length `2π` the Green operator multiplies `e^{ikx}` by `1 / k²`, read as `0` at
`k = 0` (`TauCeti.CircleSobolev.greenOperator_laplacianRealization_two_pi_single`).

## Main definitions

* `TauCeti.CircleSobolev.laplacianRealization T`: the operator `-∂²` on `H⁰` with domain `H²`.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Springer GTM 94,
  §§6.8–6.10 (the Green operator of an elliptic self-adjoint operator).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4 (Sobolev
  spaces of the torus through Fourier series).
-/

public section

noncomputable section

open Complex Real

open scoped InnerProductSpace

namespace TauCeti.CircleSobolev

variable {T : ℝ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-! ### The operator `-∂²` on `H⁰` -/

variable (F) in
/-- **The Laplacian `Δ = -∂²` on `H⁰`**, an unbounded operator with domain `H²`: the Fourier
coefficients of `Δ u` are those of `u` multiplied by `(2πn/T)²`
(`CircleSobolev.coeff_laplacianRealization_apply`). It is the bounded operator `Δ : H² → H⁰`
read through the inclusion `H² → H⁰`. -/
def laplacianRealization (T : ℝ) : CircleSobolev 0 F →ₗ.[ℂ] CircleSobolev 0 F :=
  LinearMap.domainOperator (inclusion (E := F) (zero_le_two : (0 : ℝ) ≤ 2)).toLinearMap
    (laplacian T (by norm_num : (0 : ℝ) + 2 ≤ 2)).toLinearMap (inclusion_injective zero_le_two)

/-- `-∂²` on `H⁰` is the bounded operator `Δ : H² → H⁰` read through the inclusion `H² → H⁰`. -/
theorem laplacianRealization_def :
    laplacianRealization F T =
      LinearMap.domainOperator (inclusion (E := F) (zero_le_two : (0 : ℝ) ≤ 2)).toLinearMap
        (laplacian T (by norm_num : (0 : ℝ) + 2 ≤ 2)).toLinearMap
        (inclusion_injective zero_le_two) :=
  (rfl)

/-- The domain of `-∂²` is `H²`. -/
theorem mem_domain_laplacianRealization_iff {f : CircleSobolev 0 F} :
    f ∈ (laplacianRealization F T).domain ↔ ∃ a : CircleSobolev 2 F, inclusion zero_le_two a = f :=
  LinearMap.mem_domain_domainOperator_iff _ _ _

/-- `-∂²` and `1 - ∂²` have the same domain `H²`. -/
theorem domain_laplacianRealization :
    (laplacianRealization F T).domain = (oneAddLaplacian F T).domain := by
  rw [laplacianRealization_def, oneAddLaplacian_def, LinearMap.domain_domainOperator,
    LinearMap.domain_domainOperator]

/-- Every element of `H²` lies in the domain of `-∂²`. -/
theorem inclusion_mem_domain_laplacianRealization (a : CircleSobolev 2 F) :
    inclusion zero_le_two a ∈ (laplacianRealization F T).domain :=
  mem_domain_laplacianRealization_iff.2 ⟨a, rfl⟩

/-- On `H²`, `-∂²` is the Laplacian `Δ : H² → H⁰`. -/
@[simp]
theorem laplacianRealization_apply_inclusion (a : CircleSobolev 2 F)
    (ha : inclusion zero_le_two a ∈ (laplacianRealization F T).domain) :
    laplacianRealization F T ⟨inclusion zero_le_two a, ha⟩ = laplacian T (by norm_num) a :=
  LinearMap.domainOperator_apply_mk _ _ _ a ha

/-- `-∂²` multiplies the `n`-th Fourier coefficient by `(2πn/T)²`. -/
@[simp]
theorem coeff_laplacianRealization_apply (u : (laplacianRealization F T).domain) (n : ℤ) :
    (laplacianRealization F T u).coeff n =
      (((2 * π * n / T) ^ 2 : ℝ) : ℂ) • (u : CircleSobolev 0 F).coeff n := by
  obtain ⟨u, hu⟩ := u
  obtain ⟨a, rfl⟩ := mem_domain_laplacianRealization_iff.1 hu
  simp

/-- **`Δ = L - 1`**: on their common domain `H²`, `-∂²` is `(1 - ∂²) - 1`. -/
theorem laplacianRealization_apply_eq_sub (u : (laplacianRealization F T).domain) :
    laplacianRealization F T u =
      oneAddLaplacian F T ⟨u, domain_laplacianRealization (F := F) (T := T) ▸ u.property⟩ -
        (u : CircleSobolev 0 F) :=
  CircleSobolev.ext (funext fun n ↦ by simp [add_smul])

/-- Every Fourier monomial lies in the domain of `-∂²`. -/
theorem single_mem_domain_laplacianRealization (n : ℤ) (x : F) :
    single n x ∈ (laplacianRealization F T).domain := by
  simpa using inclusion_mem_domain_laplacianRealization (T := T) (single n x)

/-- The Fourier monomial `x e^{2πinx/T}` is an eigenvector of `-∂²` for the eigenvalue
`(2πn/T)²`. -/
theorem laplacianRealization_single (n : ℤ) (x : F) :
    laplacianRealization F T ⟨single n x, single_mem_domain_laplacianRealization n x⟩ =
      (((2 * π * n / T) ^ 2 : ℝ) : ℂ) • single n x :=
  CircleSobolev.ext (funext fun m ↦ by
    rcases eq_or_ne m n with rfl | hm
    · simp
    · simp [hm])

/-- **The kernel of `-∂²` consists of the constants**: for `T ≠ 0`, the elements of `H⁰` killed by
`-∂²` are the constant Fourier monomials `single 0 x`. -/
theorem ker_laplacianRealization (hT : T ≠ 0) :
    (laplacianRealization F T).ker = LinearMap.range (single (s := 0) (E := F) 0).toLinearMap := by
  ext f
  rw [LinearPMap.mem_ker_iff, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨u, hu⟩, rfl, hu0⟩
    obtain ⟨a, rfl⟩ := mem_domain_laplacianRealization_iff.1 hu
    rw [laplacianRealization_apply_inclusion, laplacian_eq_zero_iff hT] at hu0
    refine ⟨a.coeff 0, ?_⟩
    rw [ContinuousLinearMap.coe_coe, ← inclusion_single zero_le_two, ← hu0]
  · rintro ⟨x, rfl⟩
    refine ⟨⟨single 0 x, single_mem_domain_laplacianRealization 0 x⟩, rfl, ?_⟩
    rw [laplacianRealization_single]
    simp

/-- `-∂²` is symmetric on `H²` for the inner product of `H⁰`. -/
private theorem inner_laplacian_inclusion_comm (T : ℝ) (a b : CircleSobolev 2 F) :
    ⟪laplacian T (by norm_num : (0 : ℝ) + 2 ≤ 2) a, inclusion zero_le_two b⟫_ℂ =
      ⟪inclusion zero_le_two a, laplacian T (by norm_num : (0 : ℝ) + 2 ≤ 2) b⟫_ℂ := by
  rw [inner_eq_tsum, inner_eq_tsum]
  congr 1
  ext n
  simp only [coeff_laplacian, coeff_inclusion, inner_smul_left, inner_smul_right, conj_ofReal]

/-- For `T ≠ 0`, the shift `-1 - Δ : H² → H⁰` is invertible: it is `-(1 + Δ)`. -/
private theorem isInvertible_neg_one_smul_inclusion_sub_laplacian (hT : T ≠ 0) :
    ((-1 : ℂ) • inclusion (E := F) (zero_le_two : (0 : ℝ) ≤ 2) -
      laplacian T (by norm_num : (0 : ℝ) + 2 ≤ 2)).IsInvertible := by
  have h : (-1 : ℂ) • inclusion (E := F) (zero_le_two : (0 : ℝ) ≤ 2) -
      laplacian T (by norm_num : (0 : ℝ) + 2 ≤ 2) =
        -((laplacianAddInclusionEquiv (E := F) T hT (by norm_num : (0 : ℝ) + 2 = 2) :
          CircleSobolev 2 F →L[ℂ] CircleSobolev 0 F)) := by
    ext1 a
    simp only [sub_apply, neg_apply, ContinuousLinearEquiv.coe_coe,
      laplacianAddInclusionEquiv_apply, neg_one_smul]
    abel
  rw [h, ContinuousLinearMap.isInvertible_neg_iff]
  exact ⟨_, rfl⟩

/-- **`-∂²` is self-adjoint** on `H⁰` with domain `H²`, for `T ≠ 0`. -/
theorem isSelfAdjoint_laplacianRealization [CompleteSpace F] (hT : T ≠ 0) :
    IsSelfAdjoint (laplacianRealization F T) := by
  rw [laplacianRealization_def]
  exact ContinuousLinearMap.isSelfAdjoint_domainOperator (inner_laplacian_inclusion_comm T)
    (c := -1) (by simp) (isInvertible_neg_one_smul_inclusion_sub_laplacian hT).surjective

/-- **`-∂²` has compact resolvent** on `H⁰` with domain `H²`, for `T ≠ 0` and finite-dimensional
values: its resolvent at `-1` is `-(1 - ∂²)⁻¹ : H⁰ → H²` followed by the compact inclusion
`H² → H⁰`. -/
theorem hasCompactResolvent_laplacianRealization [FiniteDimensional ℂ F] (hT : T ≠ 0) :
    (laplacianRealization F T).HasCompactResolvent := by
  rw [laplacianRealization_def]
  exact ContinuousLinearMap.hasCompactResolvent_domainOperator
    (isCompactOperator_inclusion (E := F) (by norm_num : (0 : ℝ) < 2))
    (isInvertible_neg_one_smul_inclusion_sub_laplacian hT)

/-! ### The Green operator -/

section Green

variable [CompleteSpace F] {hA : IsSelfAdjoint (laplacianRealization F T)}
  {h : (laplacianRealization F T).HasCompactResolvent}

/-- The Green operator of `-∂²` multiplies the Fourier monomial `x e^{2πinx/T}` by the inverse
`(2πn/T)⁻²` of its eigenvalue, read as `0` when the eigenvalue is `0`. -/
theorem greenOperator_laplacianRealization_single (n : ℤ) (x : F) :
    (laplacianRealization F T).greenOperator hA h (single n x) =
      (((2 * π * n / T) ^ 2 : ℝ) : ℂ)⁻¹ • single n x := by
  rcases eq_or_ne (((2 * π * n / T) ^ 2 : ℝ) : ℂ) 0 with hμ | hμ
  · -- A zero eigenvalue: the monomial lies in the kernel, on which the Green operator vanishes.
    rw [hμ, inv_zero, zero_smul]
    refine (laplacianRealization F T).greenOperator_apply_of_mem_ker hA h ?_
    refine LinearPMap.mem_ker_iff.2 ⟨⟨single n x, single_mem_domain_laplacianRealization n x⟩,
      rfl, ?_⟩
    rw [laplacianRealization_single, hμ, zero_smul]
  · exact (laplacianRealization F T).greenOperator_apply_of_apply_eq_smul hA h
      ⟨single n x, single_mem_domain_laplacianRealization n x⟩ hμ (laplacianRealization_single n x)

/-- **The Green operator of `-∂²` is the circle Green operator.** The abstract Green operator of
the self-adjoint operator `-∂²`, vanishing on its kernel and inverting it on the orthogonal
complement, is the Fourier multiplier `CircleSobolev.greenOperator T : H⁰ → H²` with symbol
`(T/(2πn))²` for `n ≠ 0` and `0` for `n = 0`, followed by the inclusion `H² → H⁰`. -/
theorem greenOperator_laplacianRealization_eq :
    (laplacianRealization F T).greenOperator hA h =
      (inclusion (by norm_num : (0 : ℝ) ≤ 0 + 2)).comp (greenOperator T) := by
  refine continuousLinearMap_ext_single fun n x ↦ ?_
  rw [greenOperator_laplacianRealization_single, ContinuousLinearMap.comp_apply,
    greenOperator_single, inclusion_single, map_smul, ← ofReal_inv, ← inv_pow, inv_div]

/-- The Green operator of `-∂²` multiplies the `n`-th Fourier coefficient by `(T/(2πn))²`, which
is `0` for `n = 0`. -/
@[simp]
theorem coeff_greenOperator_laplacianRealization (f : CircleSobolev 0 F) (n : ℤ) :
    ((laplacianRealization F T).greenOperator hA h f).coeff n =
      (((T / (2 * π * n)) ^ 2 : ℝ) : ℂ) • f.coeff n := by
  rw [greenOperator_laplacianRealization_eq, ContinuousLinearMap.comp_apply, coeff_inclusion,
    coeff_greenOperator]

/-- **`Δ G = 1 - Π`** on the circle, with the projection `Π` onto the kernel of `-∂²` given
explicitly as the constant term: for `T ≠ 0`, `Δ G f = f - single 0 (f.coeff 0)`. -/
theorem laplacianRealization_greenOperator (hT : T ≠ 0) (f : CircleSobolev 0 F) :
    laplacianRealization F T
        ⟨(laplacianRealization F T).greenOperator hA h f,
          (laplacianRealization F T).greenOperator_mem_domain hA h f⟩ =
      f - single 0 (f.coeff 0) := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  rw [coeff_laplacianRealization_apply, coeff_greenOperator_laplacianRealization, smul_smul,
    ← ofReal_mul, ← mul_pow, coeff_sub, Pi.sub_apply, coeff_single]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have : (2 * π * n : ℝ) ≠ 0 := by simp [hn, Real.pi_ne_zero]
    have h1 : 2 * π * n / T * (T / (2 * π * n)) = 1 := by field_simp
    rw [h1, one_pow, ofReal_one, one_smul, Pi.single_eq_of_ne hn, sub_zero]

/-- On the circle of length `2π`, the Green operator of `-∂²` multiplies `x e^{ikx}` by `1 / k²`,
read as `0` at the constant mode `k = 0`. -/
theorem greenOperator_laplacianRealization_two_pi_single
    {hA : IsSelfAdjoint (laplacianRealization F (2 * π))}
    {h : (laplacianRealization F (2 * π)).HasCompactResolvent} (k : ℤ) (x : F) :
    (laplacianRealization F (2 * π)).greenOperator hA h (single k x) =
      ((k : ℂ) ^ 2)⁻¹ • single k x := by
  rw [greenOperator_laplacianRealization_single, mul_div_cancel_left₀ _ two_pi_pos.ne',
    ofReal_pow, ofReal_intCast]

end Green

end TauCeti.CircleSobolev
