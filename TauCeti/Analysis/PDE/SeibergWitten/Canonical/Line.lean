/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.SelfDualSplitting
public import TauCeti.LinearAlgebra.CliffordAlgebra.Kahler
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection
import TauCeti.Analysis.InnerProductSpace.Trace.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Hermitian.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Module.Pairing
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthonormalBasis

/-!
# Clifford multiplication on the canonical line of an almost Hermitian four-space

Let `V` be an oriented real inner product space of dimension four with an orthogonal complex
structure `J`, and let `ω` be its Kähler form. Let `W` be a Hermitian Clifford module,
`c(v) = ρ (ι Q v)` with `Q v = -‖v‖²`, and `W⁺` its positive half-spinors. Taubes writes a positive
spinor as `ψ = α u₀ + β`, where `u₀` spans the `-2i`-eigenspace of `c₂(ω)` in `W⁺`, the range of
the projection `P_α` (`TauCeti.SeibergWitten.cliffordProjection`), and `β` lies in the
complementary `2i`-eigenspace. When `W` is a spin module, so that `W⁺` has complex dimension two,
both eigenspaces are lines: the canonical line and its complement. The results below hold on the
eigenspaces of any Hermitian Clifford module, without assuming that `J` induces the orientation `o`.

On the `-2i`-eigenspace, Clifford multiplication turns `J` into multiplication by `i`: if
`P_α ψ = ψ` then `c(J v) ψ = i c(v) ψ`, while on the complementary eigenspace
`c(J v) β = -i c(v) β`. Conversely, these relations cut out the two eigenspaces
(`TauCeti.SeibergWitten.cliffordProjection_kahlerForm_apply_eq_self_iff`,
`TauCeti.SeibergWitten.cliffordProjection_kahlerForm_apply_eq_zero_iff`): both directions follow
algebraically from `c₂(ω) = c(e₀) c(e₁) + c(e₂) c(e₃)` in any unitary frame `(e₀, e₁, e₂, e₃)`
with `J e₀ = e₁` and `J e₂ = e₃`
(`TauCeti.AlmostComplexStructure.two_smul_ι_apply_apply_of_bivectorExterior_apply_eq_smul`).
Consequently, when the Clifford generators are skew-adjoint,
`⟪c(v) ψ, c(w) ψ⟫ = (⟪v, w⟫ - i ⟪v, J w⟫) ‖ψ‖²`, so `v ↦ c(v) ψ` is a complex-linear map from
`(V, J)` to the negative half-spinors, isometric up to the factor `‖ψ‖`.

This is the pointwise symbol of Taubes's identity `D_A(α u₀) = √2 ∂bar_a α + α D_A u₀`. Write the
symbol of the Dirac operator on a complex-valued covector with components `x_k`, such as the
covariant derivative `x_k = (∇_a α)(e_k)`, as `∑ₖ x_k c(e_k) ψ`. In a unitary frame,

`∑ₖ x_k c(e_k) ψ = (x₀ + i x₁) c(e₀) ψ + (x₂ + i x₃) c(e₂) ψ`,
`‖∑ₖ x_k c(e_k) ψ‖² = (|x₀ + i x₁|² + |x₂ + i x₃|²) ‖ψ‖²`.

The factors `x₀ + i x₁` and `x₂ + i x₃` are twice the `∂bar`-derivatives in the complex
coordinates of the planes `⟨e₀, e₁⟩` and `⟨e₂, e₃⟩`. In particular, for `ψ ≠ 0` the symbol
vanishes exactly when the real-linear covector `L` with `x_k = L e_k` is complex linear,
`L (J v) = i L v`, for any orthonormal basis `e` and without skew-adjointness of `ρ`: Clifford
multiplication of `α u₀` sees only `∂bar_a α`. This is the pointwise algebra by which, for fields
on `ℂ × ℂ` that depend only on the normal factor `⟨e₂, e₃⟩`, the Dirac equation on the canonical
line becomes the holomorphicity equation `∂bar_a α = 0` of the plane vortex equations, in the
convention `∂bar_a α = (∇₁ α + i ∇₂ α) / 2` of `TauCeti.Vortex.equation`. No differential operator
is constructed here.

Two Clifford multiplications carry the canonical eigenspace back to `W⁺`. These formulas hold for
every `ψ ∈ W` with `c₂(ω) ψ = -2i ψ`, with no chirality or orientation assumption: there
`c(e₀) c(e₁)` and `c(e₂) c(e₃)` both act by `-i`. In the basis `(e₀, e₂)` of the complex vector
space `(V, J)`, with coordinates `z₀(v) = ⟪e₀, v⟫ + i ⟪e₁, v⟫` and `z₂(v) = ⟪e₂, v⟫ + i ⟪e₃, v⟫`,
one has `c(v) ψ = z₀(v) c(e₀) ψ + z₂(v) c(e₂) ψ` and

`c(v) c(w) ψ = (z₀(v) z₂(w) - z₂(v) z₀(w)) c(e₀) c(e₂) ψ - (⟪v, w⟫ - i ⟪v, J w⟫) ψ`,

where `c(e₀) c(e₂) ψ` lies in the complementary eigenspace. So the component of `c(v) c(w) ψ` in the
complementary eigenspace is the complex determinant of `v, w`, a complex bilinear alternating form
of `(V, J)`, and its component along `ψ` is minus the Hermitian product of `v, w`. This is the
Clifford algebra behind the splitting `W⁺ = Λ⁰'⁰ ⊕ Λ⁰'²` of the canonical `Spinᶜ` structure.

The **paired spinor** `β₀ = c(e₂) c(e₀) u₀` of a canonical spinor `u₀` is orthogonal to `u₀` and
has its norm, so `(u₀, β₀)` is a unitary frame of `W⁺` when `W⁺` has rank two. Clifford
multiplication of a complex covector on `β₀` sees only its `∂`-components,

`∑ₖ y_k c(e_k) β₀ = (y₀ - i y₁) c(e₂) u₀ - (y₂ - i y₃) c(e₀) u₀`,

and the Clifford map sends `u₀` to `u₀`, `-i β₀` and `β₀` along `e₀ ∧ e₁`, `e₀ ∧ e₂` and
`e₀ ∧ e₃`.

On a manifold the canonical line is a real bundle of its own, which enters through an isometric
inclusion into the Clifford module bundle and the adjoint projection. In a fibre this is a real
inner product space `Y` with maps `i : Y → X` and `q : X → Y`, `q i = 1`, where `X` is a real inner
product space identified with `W` by a real isometry `κ` that carries an endomorphism `J` of `X` to
multiplication by `i`, and `i q` corresponds to the projection `P_α`. Then `q J i` is an orthogonal
complex structure on `Y`, the projection `i q` is complex linear, and `Y` has real rank two when
`W⁺` has complex rank two.

## Main results

The formulas for Clifford multiplication on any eigenvector of `c₂(ω)`, in particular
`TauCeti.AlmostComplexStructure.ι_apply_apply_of_bivectorExterior_apply` (`c(J v) ψ = i c(v) ψ`),
`TauCeti.AlmostComplexStructure.sum_smul_ι_apply_of_bivectorExterior_apply` (the Dirac symbol) and
`TauCeti.AlmostComplexStructure.ι_apply_ι_apply_of_bivectorExterior_apply` (`c(v) c(w) ψ`), are in
`TauCeti.LinearAlgebra.CliffordAlgebra.Kahler`. This file applies them to the eigenspaces of
`P_α` in `W⁺`.

* `TauCeti.SeibergWitten.exists_orthonormalBasis_of_cliffordProjection_apply_eq_self` gives a
  positively oriented unitary frame whenever the canonical eigenspace is nonzero.
* `TauCeti.SeibergWitten.cliffordProjection_kahlerForm_apply_eq_self_iff` and
  `TauCeti.SeibergWitten.cliffordProjection_kahlerForm_apply_eq_zero_iff`: `P_α ψ = ψ` iff
  `c(J v) ψ = i c(v) ψ` for all `v`, and `P_α β = 0` iff `c(J v) β = -i c(v) β` for all `v`,
  with forward implications
  `TauCeti.SeibergWitten.ι_apply_apply_of_cliffordProjection_apply_eq_self` and
  `TauCeti.SeibergWitten.ι_apply_apply_of_cliffordProjection_apply_eq_zero`.
* `TauCeti.SeibergWitten.inner_ι_apply_ι_apply_of_cliffordProjection_apply_eq_self`:
  `⟪c(v) ψ, c(w) ψ⟫ = (⟪v, w⟫ - i ⟪v, J w⟫) ‖ψ‖²`.
* `TauCeti.SeibergWitten.norm_sum_smul_ι_apply_sq_of_cliffordProjection_apply_eq_self`: the
  norm of the Dirac symbol on the canonical eigenspace.
* `TauCeti.SeibergWitten.sum_smul_ι_apply_eq_zero_iff_of_cliffordProjection_apply_eq_self` and
  `TauCeti.SeibergWitten.sum_apply_smul_ι_apply_eq_zero_iff_of_cliffordProjection_apply_eq_self`:
  it vanishes exactly when both `∂bar`-components vanish, that is when the covector is complex
  linear.
* `TauCeti.SeibergWitten.pairedSpinor`, `TauCeti.SeibergWitten.norm_pairedSpinor`,
  `TauCeti.SeibergWitten.inner_pairedSpinor_pairedSpinor` and
  `TauCeti.SeibergWitten.inner_pairedSpinor_eq_zero_of_cliffordProjection_apply_eq_self`: the
  paired spinor completes `u₀` to a unitary frame.
* `orthonormal_pairedSpinor_of_cliffordProjection_apply_eq_self` and
  `inner_smul_add_inner_smul_pairedSpinor_of_cliffordProjection_apply_eq_self` (both in
  `TauCeti.SeibergWitten`): for a unit `u₀` the frame `(u₀, β₀)` is orthonormal, and when `W⁺` has
  rank two every positive spinor is expanded in it.
* `TauCeti.SeibergWitten.sum_smul_ι_apply_pairedSpinor_of_cliffordProjection_apply_eq_self`: the
  Dirac symbol on the paired spinor in terms of the two `∂`-components.
* `cliffordRestriction_ιMulti_zero_one_apply_of_cliffordProjection_apply_eq_self`,
  `cliffordRestriction_ιMulti_zero_two_apply` and
  `cliffordRestriction_ιMulti_zero_three_apply_of_cliffordProjection_apply_eq_self` (all in
  `TauCeti.SeibergWitten`): the Clifford map along `e₀ ∧ e₁`, `e₀ ∧ e₂`, `e₀ ∧ e₃` on the frame
  `(u₀, β₀)`.
* `TauCeti.SeibergWitten.canonicalLine_inner_apply_eq_neg_inner_apply`,
  `TauCeti.SeibergWitten.canonicalLine_apply_apply_eq_neg` and
  `TauCeti.SeibergWitten.canonicalLine_projection_comp_comm`: `q J i` is skew-adjoint with square
  `-1`, and `i q` commutes with `J`.
* `TauCeti.SeibergWitten.finrank_canonicalLine_eq_two`: the canonical line has real rank two.

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.4.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module
open AlmostComplexStructure
  (exists_orthonormalBasis_toBasis_orientation_eq_symplecticForm_orientation)
open scoped RealInnerProductSpace InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

/-! ### `J` acts by `±i` on the two eigenspaces -/

section Orthogonal

variable {J : AlmostComplexStructure V} (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
include hQ hJ

/-- A nonzero canonical spinor forces the complex orientation. In particular there is a
unitary frame with orientation `o`, without a rank assumption on the half-spinors. -/
theorem exists_orthonormalBasis_of_cliffordProjection_apply_eq_self
    {ψ : positiveHalfSpinors o ρ} (hψ : cliffordProjection o ρ J.kahlerForm ψ = ψ)
    (hψ₀ : ψ ≠ 0) :
    ∃ e : OrthonormalBasis (Fin 4) ℝ V,
      e.toBasis.orientation = o ∧ J (e 0) = e 1 ∧ J (e 2) = e 3 := by
  obtain ⟨e, -, h₀, h₂⟩ := exists_orthonormalBasis_toBasis_orientation_eq_symplecticForm_orientation
    (ω := J.symplecticForm hJ) (fun v w ↦ by rw [J.symplecticForm_apply hJ, hJ])
  refine ⟨e, ?_, h₀, h₂⟩
  rcases e.toBasis.orientation_eq_or_eq_neg o with h | h
  · exact h.symm
  · -- In the opposite orientation the Kähler action vanishes on all positive spinors.
    have hmem : (ψ : W) ∈ End.eigenspace (ρ (chirality Q o)) 1 := by
      rw [← positiveHalfSpinors_eq_eigenspace]
      exact ψ.property
    exfalso
    apply hψ₀
    exact Subtype.ext
      (AlmostComplexStructure.eq_zero_of_bivectorExterior_apply_of_orientation_eq_neg
        hQ h₀ h₂ h (ρ := ρ) (μ := -2 * Complex.I) (by simp) (ψ := ⟨_, hmem⟩)
        (bivectorExterior_apply_of_cliffordProjection_apply_eq_self o ρ hψ))

/-- **The canonical eigenspace is cut out by `J`**: a positive half-spinor `ψ` is fixed by `P_α`
exactly when Clifford multiplication turns `J` into `i` on it, `c(J v) ψ = i c(v) ψ` for every
`v`. -/
theorem cliffordProjection_kahlerForm_apply_eq_self_iff {ψ : positiveHalfSpinors o ρ} :
    cliffordProjection o ρ J.kahlerForm ψ = ψ ↔
      ∀ v, ρ (ι Q (J v)) ψ = Complex.I • ρ (ι Q v) ψ := by
  obtain ⟨e, -, h₀, h₂⟩ := exists_orthonormalBasis_toBasis_orientation_eq_symplecticForm_orientation
    (ω := J.symplecticForm hJ) (fun v w ↦ by rw [J.symplecticForm_apply hJ, hJ])
  refine ⟨fun hψ ↦ AlmostComplexStructure.ι_apply_apply_of_bivectorExterior_apply hQ h₀ h₂
    (bivectorExterior_apply_of_cliffordProjection_apply_eq_self o ρ hψ), fun h ↦
    cliffordProjection_apply_eq_self_of_bivectorExterior_apply o ρ
      (AlmostComplexStructure.bivectorExterior_apply_eq_smul_of_ι_one_apply_of_ι_three_apply
        hQ h₀ h₂ (h₀ ▸ h (e 0)) (h₂ ▸ h (e 2)))⟩

/-- **On the canonical eigenspace, Clifford multiplication turns `J` into `i`**: if
`P_α ψ = ψ`, then `c(J v) ψ = i c(v) ψ`
(`AlmostComplexStructure.ι_apply_apply_of_bivectorExterior_apply`). -/
theorem ι_apply_apply_of_cliffordProjection_apply_eq_self {ψ : positiveHalfSpinors o ρ}
    (hψ : cliffordProjection o ρ J.kahlerForm ψ = ψ) (v : V) :
    ρ (ι Q (J v)) ψ = Complex.I • ρ (ι Q v) ψ :=
  (cliffordProjection_kahlerForm_apply_eq_self_iff hQ hJ).1 hψ v

/-- **The complementary eigenspace is cut out by `J`**: a positive half-spinor `β` is killed by
`P_α` exactly when Clifford multiplication turns `J` into `-i` on it, `c(J v) β = -i c(v) β` for
every `v`. -/
theorem cliffordProjection_kahlerForm_apply_eq_zero_iff {β : positiveHalfSpinors o ρ} :
    cliffordProjection o ρ J.kahlerForm β = 0 ↔
      ∀ v, ρ (ι Q (J v)) β = -Complex.I • ρ (ι Q v) β := by
  obtain ⟨e, -, h₀, h₂⟩ := exists_orthonormalBasis_toBasis_orientation_eq_symplecticForm_orientation
    (ω := J.symplecticForm hJ) (fun v w ↦ by rw [J.symplecticForm_apply hJ, hJ])
  refine ⟨fun hβ v ↦ ?_, fun h ↦ ?_⟩
  · have h := AlmostComplexStructure.two_smul_ι_apply_apply_of_bivectorExterior_apply_eq_smul
      hQ h₀ h₂ (by simp) (bivectorExterior_apply_of_cliffordProjection_apply_eq_zero o ρ hβ) v
    linear_combination (norm := module) (2⁻¹ : ℂ) • h
  · have hβ := AlmostComplexStructure.bivectorExterior_apply_eq_smul_of_ι_one_apply_of_ι_three_apply
      hQ h₀ h₂ (h₀ ▸ h (e 0)) (h₂ ▸ h (e 2))
    rw [neg_mul_neg] at hβ
    exact cliffordProjection_apply_eq_zero_of_bivectorExterior_apply o ρ hβ

/-- On the complementary eigenspace, Clifford multiplication turns `J` into `-i`: if
`P_α β = 0`, then `c(J v) β = -i c(v) β`
(`AlmostComplexStructure.two_smul_ι_apply_apply_of_bivectorExterior_apply_eq_smul`). -/
theorem ι_apply_apply_of_cliffordProjection_apply_eq_zero {β : positiveHalfSpinors o ρ}
    (hβ : cliffordProjection o ρ J.kahlerForm β = 0) (v : V) :
    ρ (ι Q (J v)) β = -Complex.I • ρ (ι Q v) β :=
  (cliffordProjection_kahlerForm_apply_eq_zero_iff hQ hJ).1 hβ v

/-! ### The Hermitian structure of `v ↦ c(v) ψ` -/

/-- On the canonical eigenspace, `v ↦ c(v) ψ` is a complex-linear isometric map from `(V, J)` up
to the factor `‖ψ‖`: `⟪c(v) ψ, c(w) ψ⟫ = (⟪v, w⟫ - i ⟪v, J w⟫) ‖ψ‖²`. -/
theorem inner_ι_apply_ι_apply_of_cliffordProjection_apply_eq_self
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {ψ : positiveHalfSpinors o ρ}
    (hψ : cliffordProjection o ρ J.kahlerForm ψ = ψ) (v w : V) :
    ⟪ρ (ι Q v) ψ, ρ (ι Q w) ψ⟫_ℂ = ((⟪v, w⟫ : ℂ) - ⟪v, J w⟫ * Complex.I) * ‖(ψ : W)‖ ^ 2 := by
  have hre (v w : V) : (⟪ρ (ι Q v) ψ, ρ (ι Q w) ψ⟫_ℂ).re = ⟪v, w⟫ * ‖(ψ : W)‖ ^ 2 := by
    rw [re_inner_map_ι_apply_map_ι_apply hρ, QuadraticMap.polar_eq_neg_two_inner hQ]
    ring
  -- The imaginary part is the real part for `J w`, since `c(J w) ψ = i c(w) ψ`.
  have him : (⟪ρ (ι Q v) ψ, ρ (ι Q w) ψ⟫_ℂ).im = -⟪v, J w⟫ * ‖(ψ : W)‖ ^ 2 := by
    have h := hre v (J w)
    rw [ι_apply_apply_of_cliffordProjection_apply_eq_self hQ hJ hψ, inner_smul_right,
      Complex.mul_re, Complex.I_re, Complex.I_im] at h
    linarith
  apply Complex.ext <;> simp [hre, him, ← Complex.ofReal_pow]

end Orthogonal

/-! ### The Dirac symbol on the canonical eigenspace -/

section DiracSymbol

variable {e : OrthonormalBasis (Fin 4) ℝ V} {J : AlmostComplexStructure V}
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
include hQ h₀ h₂

/-- The norm of the Dirac symbol on the canonical eigenspace
(`AlmostComplexStructure.sum_smul_ι_apply_of_bivectorExterior_apply`):
`‖∑ₖ x_k c(e_k) ψ‖² = (|x₀ + i x₁|² + |x₂ + i x₃|²) ‖ψ‖²`. -/
theorem norm_sum_smul_ι_apply_sq_of_cliffordProjection_apply_eq_self
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {ψ : positiveHalfSpinors o ρ}
    (hψ : cliffordProjection o ρ J.kahlerForm ψ = ψ) (x : Fin 4 → ℂ) :
    ‖∑ k, x k • ρ (ι Q (e k)) ψ‖ ^ 2 =
      (‖x 0 + Complex.I * x 1‖ ^ 2 + ‖x 2 + Complex.I * x 3‖ ^ 2) * ‖(ψ : W)‖ ^ 2 := by
  -- `c(e₀) ψ` and `c(e₂) ψ` are orthogonal of norm `‖ψ‖`.
  have horth : ⟪ρ (ι Q (e 0)) ψ, ρ (ι Q (e 2)) ψ⟫_ℂ = 0 := by
    rw [inner_ι_apply_ι_apply_of_cliffordProjection_apply_eq_self hQ
        (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂) hρ hψ, h₂,
      e.orthonormal.2 (by decide), e.orthonormal.2 (by decide)]
    simp
  have hnorm (k : Fin 4) : ‖ρ (ι Q (e k)) ψ‖ = ‖(ψ : W)‖ := by
    rw [norm_map_ι_apply hQ hρ, e.orthonormal.1 k, one_mul]
  rw [AlmostComplexStructure.sum_smul_ι_apply_of_bivectorExterior_apply hQ h₀ h₂
      (bivectorExterior_apply_of_cliffordProjection_apply_eq_self o ρ hψ),
    norm_add_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right, horth]
  simp only [mul_zero, RCLike.zero_re, add_zero, norm_smul, hnorm]
  ring

/-- **The Dirac symbol on the canonical eigenspace vanishes exactly on `∂bar`-closed
covectors**: for `P_α ψ = ψ`, `∑ₖ x_k c(e_k) ψ = 0` if and only if `ψ = 0` or
`x₀ + i x₁ = x₂ + i x₃ = 0`
(`AlmostComplexStructure.sum_smul_ι_apply_eq_zero_iff_of_bivectorExterior_apply`). -/
theorem sum_smul_ι_apply_eq_zero_iff_of_cliffordProjection_apply_eq_self
    {ψ : positiveHalfSpinors o ρ} (hψ : cliffordProjection o ρ J.kahlerForm ψ = ψ)
    (x : Fin 4 → ℂ) :
    ∑ k, x k • ρ (ι Q (e k)) ψ = 0 ↔
      (ψ : W) = 0 ∨ (x 0 + Complex.I * x 1 = 0 ∧ x 2 + Complex.I * x 3 = 0) :=
  AlmostComplexStructure.sum_smul_ι_apply_eq_zero_iff_of_bivectorExterior_apply hQ h₀ h₂
    (bivectorExterior_apply_of_cliffordProjection_apply_eq_self o ρ hψ) x

end DiracSymbol

/-- **The Dirac symbol on the canonical eigenspace sees only `∂bar`**: for `P_α ψ = ψ`, any
orthonormal basis `e` of `V`, and a real-linear complex covector `L`, such as a covariant
derivative `∇_a α` at a point, `∑ₖ L(e_k) c(e_k) ψ = 0` if and only if `ψ = 0` or `L` is complex
linear for `J`, `L (J v) = i L v`. -/
theorem sum_apply_smul_ι_apply_eq_zero_iff_of_cliffordProjection_apply_eq_self
    {J : AlmostComplexStructure V} (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W} {κ : Type*} [Fintype κ]
    {e : OrthonormalBasis κ ℝ V} {ψ : positiveHalfSpinors o ρ}
    (hψ : cliffordProjection o ρ J.kahlerForm ψ = ψ) (L : V →ₗ[ℝ] ℂ) :
    ∑ k, L (e k) • ρ (ι Q (e k)) ψ = 0 ↔ (ψ : W) = 0 ∨ ∀ v, L (J v) = Complex.I * L v := by
  obtain ⟨b, -, h₀, h₂⟩ := exists_orthonormalBasis_toBasis_orientation_eq_symplecticForm_orientation
    (ω := J.symplecticForm hJ) (fun v w ↦ by rw [J.symplecticForm_apply hJ, hJ])
  -- The contraction `∑ₖ L(eₖ) c(eₖ) ψ` is the metric trace of `ρ.cliffordPairing (v ↦ L v • ψ)`,
  -- hence independent of the orthonormal basis `e`.
  have hsum : ∑ k, L (e k) • ρ (ι Q (e k)) ψ = ∑ j, L (b j) • ρ (ι Q (b j)) ψ := by
    let B : LinearMap.BilinMap ℝ V W :=
      ρ.cliffordPairing (((LinearMap.toSpanSingleton ℂ W (ψ : W)).restrictScalars ℝ).comp L)
    simpa only [B, AlgHom.cliffordPairing_apply, LinearMap.comp_apply,
      LinearMap.coe_restrictScalars, LinearMap.toSpanSingleton_apply, map_smul] using
      (B.metricTrace_eq_sum e).symm.trans (B.metricTrace_eq_sum b)
  have h₁ : J (b 1) = -b 0 := by rw [← h₀, J.apply_apply]
  have h₃ : J (b 3) = -b 2 := by rw [← h₂, J.apply_apply]
  rw [hsum, sum_smul_ι_apply_eq_zero_iff_of_cliffordProjection_apply_eq_self hQ h₀ h₂ hψ
    (fun k ↦ L (b k))]
  refine or_congr_right ⟨fun ⟨h01, h23⟩ v ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
  · -- `L` commutes with `J` on the frame, hence everywhere.
    have key (i : Fin 4) : L (J (b i)) = Complex.I * L (b i) := by
      fin_cases i
      · simp only [Fin.zero_eta, h₀]
        linear_combination (-Complex.I) * h01 + L (b 1) * Complex.I_sq
      · simp only [Fin.mk_one, h₁, map_neg]
        linear_combination -h01
      · simp only [Fin.reduceFinMk, h₂]
        linear_combination (-Complex.I) * h23 + L (b 3) * Complex.I_sq
      · simp only [Fin.reduceFinMk, h₃, map_neg]
        linear_combination -h23
    exact LinearMap.congr_fun
      (b.toBasis.ext (f₁ := L.comp J.toLinearMap) (f₂ := (LinearMap.mulLeft ℝ Complex.I).comp L)
        fun i ↦ by simpa using key i) v
  · have h0 := h (b 0)
    rw [h₀] at h0
    linear_combination Complex.I * h0 + L (b 0) * Complex.I_sq
  · have h2 := h (b 2)
    rw [h₂] at h2
    linear_combination Complex.I * h2 + L (b 2) * Complex.I_sq

/-! ### The paired spinor -/

section PairedSpinor

open Complex _root_.exteriorPower

section Algebraic

variable {K W : Type*} [CommRing K] [Algebra ℝ K] [AddCommGroup W] [Module K W] [Module ℝ W]
  [IsScalarTower ℝ K W] {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End K W}
  {e : OrthonormalBasis (Fin 4) ℝ V}

variable (e) in
/-- The **paired spinor** `c(e₂) c(e₀) u₀` of a positive spinor `u₀`, for an orthonormal frame
`e`. When `u₀` spans the canonical eigenspace, it spans the complementary eigenspace of `W⁺`, and
together with `u₀` it gives a unitary frame of `W⁺` when `W⁺` has rank two (`norm_pairedSpinor`,
`inner_pairedSpinor_eq_zero_of_cliffordProjection_apply_eq_self`). -/
def pairedSpinor (u₀ : positiveHalfSpinors o ρ) : positiveHalfSpinors o ρ :=
  ⟨ρ (ι Q (e 2)) (ρ (ι Q (e 0)) u₀), by
    simpa [map_mul, mul_apply_eq_comp] using
      mapsTo_positiveHalfSpinors o ρ
        (commute_chirality_of_mem_even o (ι_mul_ι_mem_evenOdd_zero Q (e 2) (e 0))) u₀ u₀.property⟩

/-- The paired spinor as a vector of `W`. -/
@[simp]
theorem coe_pairedSpinor (u₀ : positiveHalfSpinors o ρ) :
    (pairedSpinor e u₀ : W) = ρ (ι Q (e 2)) (ρ (ι Q (e 0)) u₀) :=
  (rfl)

/-- `c(e₀) β₀ = c(e₂) u₀` for the paired spinor `β₀ = c(e₂) c(e₀) u₀`. -/
theorem ι_zero_apply_pairedSpinor (hQ : ∀ v, Q v = -‖v‖ ^ 2) (u₀ : positiveHalfSpinors o ρ) :
    ρ (ι Q (e 0)) (pairedSpinor e u₀ : W) = ρ (ι Q (e 2)) u₀ := by
  rw [coe_pairedSpinor, e.map_ι_apply_map_ι_apply_comm hQ ρ (by decide),
    e.map_ι_apply_map_ι_apply hQ ρ, map_neg, neg_neg]

/-- `c(e₂) β₀ = -c(e₀) u₀` for the paired spinor `β₀ = c(e₂) c(e₀) u₀`. -/
theorem ι_two_apply_pairedSpinor (hQ : ∀ v, Q v = -‖v‖ ^ 2) (u₀ : positiveHalfSpinors o ρ) :
    ρ (ι Q (e 2)) (pairedSpinor e u₀ : W) = -ρ (ι Q (e 0)) u₀ := by
  rw [coe_pairedSpinor, e.map_ι_apply_map_ι_apply hQ ρ]

end Algebraic

section Hermitian

variable {e : OrthonormalBasis (Fin 4) ℝ V} (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
include hQ

/-- `C(i e₀ ∧ e₂) ψ = -i β` for a positive spinor `ψ` and its paired spinor `β`. -/
theorem cliffordRestriction_ιMulti_zero_two_apply (ψ : positiveHalfSpinors o ρ) :
    cliffordRestriction o ρ (ιMulti ℝ 2 ![e 0, e 2]) ψ = -I • pairedSpinor e ψ := by
  apply Subtype.ext
  rw [coe_cliffordRestriction_ιMulti_apply_of_inner_eq_zero o ρ hQ (e.orthonormal.2 (by decide)),
    map_mul, mul_apply_eq_comp, Submodule.coe_smul, coe_pairedSpinor,
    e.map_ι_apply_map_ι_apply_comm hQ ρ (by decide), smul_neg, neg_smul]

/-- The paired spinor has the norm of `u₀`. -/
theorem norm_pairedSpinor (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (u₀ : positiveHalfSpinors o ρ) : ‖pairedSpinor e u₀‖ = ‖u₀‖ := by
  rw [← Submodule.norm_coe, coe_pairedSpinor, norm_map_ι_apply hQ hρ, norm_map_ι_apply hQ hρ,
    e.orthonormal.1 2, e.orthonormal.1 0, one_mul, one_mul, Submodule.norm_coe]

/-- The paired spinor has the self inner product of `u₀`. -/
theorem inner_pairedSpinor_pairedSpinor (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (u₀ : positiveHalfSpinors o ρ) : ⟪pairedSpinor e u₀, pairedSpinor e u₀⟫_ℂ = ⟪u₀, u₀⟫_ℂ := by
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, norm_pairedSpinor hQ hρ]

section Canonical

variable {J : AlmostComplexStructure V} (h₀ : J (e 0) = e 1) (h₂ : J (e 2) = e 3)
include h₀ h₂

/-- The paired spinor of a canonical spinor `u₀` is orthogonal to `u₀`. -/
theorem inner_pairedSpinor_eq_zero_of_cliffordProjection_apply_eq_self
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {u₀ : positiveHalfSpinors o ρ}
    (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀) :
    ⟪u₀, pairedSpinor e u₀⟫_ℂ = 0 := by
  rw [Submodule.coe_inner, coe_pairedSpinor, ← LinearMap.adjoint_inner_left, hρ,
    LinearMap.neg_apply, inner_neg_left,
    inner_ι_apply_ι_apply_of_cliffordProjection_apply_eq_self hQ
      (AlmostComplexStructure.inner_apply_apply_of_orthonormalBasis h₀ h₂) hρ hu₀, h₀,
    e.orthonormal.2 (by decide : (2 : Fin 4) ≠ 0), e.orthonormal.2 (by decide : (2 : Fin 4) ≠ 1)]
  simp

variable {u₀ : positiveHalfSpinors o ρ} (hu₀ : cliffordProjection o ρ J.kahlerForm u₀ = u₀)
include hu₀

/-- **The unitary frame `(u₀, β₀)`**: a unit canonical spinor `u₀` and its paired spinor
`β₀ = c(e₂) c(e₀) u₀` are orthonormal. -/
theorem orthonormal_pairedSpinor_of_cliffordProjection_apply_eq_self
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) (hu₀₁ : ‖u₀‖ = 1) :
    Orthonormal ℂ ![u₀, pairedSpinor e u₀] := by
  have h0 := inner_pairedSpinor_eq_zero_of_cliffordProjection_apply_eq_self hQ h₀ h₂ hρ hu₀
  have h1 : ‖pairedSpinor e u₀‖ = 1 := by rw [norm_pairedSpinor hQ hρ, hu₀₁]
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [inner_self_eq_norm_sq_to_K, hu₀₁, h1, h0, ← inner_conj_symm (pairedSpinor e u₀)]

/-- **Coordinates in the unitary frame `(u₀, β₀)`**: when `W⁺` has rank two, every positive spinor
is `ζ = ⟪u₀, ζ⟫ u₀ + ⟪β₀, ζ⟫ β₀` for a unit canonical spinor `u₀` and its paired spinor `β₀`. -/
theorem inner_smul_add_inner_smul_pairedSpinor_of_cliffordProjection_apply_eq_self
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2) (hu₀₁ : ‖u₀‖ = 1)
    (ζ : positiveHalfSpinors o ρ) :
    ⟪u₀, ζ⟫_ℂ • u₀ + ⟪pairedSpinor e u₀, ζ⟫_ℂ • pairedSpinor e u₀ = ζ := by
  have hon := orthonormal_pairedSpinor_of_cliffordProjection_apply_eq_self hQ h₀ h₂ hu₀ hρ hu₀₁
  have hsp := (hon.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [hW])).ge
  simpa [Fin.sum_univ_two] using (OrthonormalBasis.mk hon hsp).sum_repr' ζ

/-- `c(e₁) β₀ = -i c(e₂) u₀` for the paired spinor `β₀ = c(e₂) c(e₀) u₀`
(`AlmostComplexStructure.ι_apply_ι_zero_apply_ι_two_apply_of_bivectorExterior_apply`). -/
theorem ι_one_apply_pairedSpinor_of_cliffordProjection_apply_eq_self :
    ρ (ι Q (e 1)) (pairedSpinor e u₀ : W) = -I • ρ (ι Q (e 2)) u₀ := by
  rw [coe_pairedSpinor, e.map_ι_apply_map_ι_apply_comm hQ ρ (i := 2) (j := 0) (by decide),
    map_neg,
    (AlmostComplexStructure.ι_apply_ι_zero_apply_ι_two_apply_of_bivectorExterior_apply hQ h₀ h₂
      (bivectorExterior_apply_of_cliffordProjection_apply_eq_self o ρ hu₀)).1, neg_smul]

/-- `c(e₃) β₀ = i c(e₀) u₀` for the paired spinor `β₀ = c(e₂) c(e₀) u₀`
(`AlmostComplexStructure.ι_apply_ι_zero_apply_ι_two_apply_of_bivectorExterior_apply`). -/
theorem ι_three_apply_pairedSpinor_of_cliffordProjection_apply_eq_self :
    ρ (ι Q (e 3)) (pairedSpinor e u₀ : W) = I • ρ (ι Q (e 0)) u₀ := by
  rw [coe_pairedSpinor, e.map_ι_apply_map_ι_apply_comm hQ ρ (i := 2) (j := 0) (by decide),
    map_neg,
    (AlmostComplexStructure.ι_apply_ι_zero_apply_ι_two_apply_of_bivectorExterior_apply hQ h₀ h₂
      (bivectorExterior_apply_of_cliffordProjection_apply_eq_self o ρ hu₀)).2, neg_smul, neg_neg]

/-- **The Dirac symbol on the paired spinor**: for the paired spinor `β₀ = c(e₂) c(e₀) u₀` of a
canonical spinor `u₀`,
`∑ₖ y_k c(e_k) β₀ = (y₀ - i y₁) c(e₂) u₀ - (y₂ - i y₃) c(e₀) u₀`. Only the two `∂`-components
`y₀ - i y₁` and `y₂ - i y₃` survive, and they land on the two frame vectors `c(e₂) u₀` and
`c(e₀) u₀` of `W⁻` in the opposite order from the canonical eigenspace
(`AlmostComplexStructure.sum_smul_ι_apply_of_bivectorExterior_apply`). -/
theorem sum_smul_ι_apply_pairedSpinor_of_cliffordProjection_apply_eq_self (y : Fin 4 → ℂ) :
    ∑ k, y k • ρ (ι Q (e k)) (pairedSpinor e u₀ : W) =
      (y 0 - I * y 1) • ρ (ι Q (e 2)) u₀ - (y 2 - I * y 3) • ρ (ι Q (e 0)) u₀ := by
  rw [Fin.sum_univ_four, ι_zero_apply_pairedSpinor hQ,
    ι_one_apply_pairedSpinor_of_cliffordProjection_apply_eq_self hQ h₀ h₂ hu₀,
    ι_two_apply_pairedSpinor hQ,
    ι_three_apply_pairedSpinor_of_cliffordProjection_apply_eq_self hQ h₀ h₂ hu₀]
  module

/-- `C(i e₀ ∧ e₁) u₀ = u₀` for a canonical spinor `u₀`. -/
theorem cliffordRestriction_ιMulti_zero_one_apply_of_cliffordProjection_apply_eq_self :
    cliffordRestriction o ρ (ιMulti ℝ 2 ![e 0, e 1]) u₀ = u₀ := by
  apply Subtype.ext
  obtain ⟨h₁, -⟩ := AlmostComplexStructure.ι_one_apply_and_ι_three_apply_of_bivectorExterior_apply
    hQ h₀ h₂ (bivectorExterior_apply_of_cliffordProjection_apply_eq_self o ρ hu₀)
  rw [coe_cliffordRestriction_ιMulti_apply_of_inner_eq_zero o ρ hQ (e.orthonormal.2 (by decide)),
    map_mul, mul_apply_eq_comp, h₁, map_smul, smul_smul, I_mul_I]
  simp [hQ, e.orthonormal.1 0]

/-- `C(i e₀ ∧ e₃) u₀ = β₀` for a canonical spinor `u₀` and its paired spinor `β₀`. -/
theorem cliffordRestriction_ιMulti_zero_three_apply_of_cliffordProjection_apply_eq_self :
    cliffordRestriction o ρ (ιMulti ℝ 2 ![e 0, e 3]) u₀ = pairedSpinor e u₀ := by
  apply Subtype.ext
  obtain ⟨-, h₃⟩ := AlmostComplexStructure.ι_one_apply_and_ι_three_apply_of_bivectorExterior_apply
    hQ h₀ h₂ (bivectorExterior_apply_of_cliffordProjection_apply_eq_self o ρ hu₀)
  rw [coe_cliffordRestriction_ιMulti_apply_of_inner_eq_zero o ρ hQ (e.orthonormal.2 (by decide)),
    map_mul, mul_apply_eq_comp, h₃, map_smul, smul_smul, I_mul_I,
    coe_pairedSpinor, e.map_ι_apply_map_ι_apply_comm hQ ρ (by decide),
    neg_smul, one_smul, neg_neg]

end Canonical

end Hermitian

end PairedSpinor

/-! ### The canonical line as a direct summand -/

section Summand

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {J : X →L[ℝ] X} {i : Y →L[ℝ] X} {q : X →L[ℝ] Y} {κ : X ≃ₗᵢ[ℝ] W} {Ω : ⋀[ℝ]^2 V}
  (hκJ : ∀ s, κ (J s) = Complex.I • κ s) (hqi : ∀ a, q (i a) = a)
  (hadj : ∀ a b, ⟪i a, b⟫_ℝ = ⟪a, q b⟫_ℝ) (hiκ : ∀ a, κ (i a) ∈ positiveHalfSpinors o ρ)
  (hPκ : ∀ (s : X) (ψ : positiveHalfSpinors o ρ), κ s = ψ →
    κ (i (q s)) = cliffordProjection o ρ Ω ψ)

include hqi hPκ in
/-- The image of the canonical line consists of eigenvectors of the Clifford projection. -/
theorem cliffordProjection_canonicalLine_apply_eq_self (a : Y) :
    cliffordProjection o ρ Ω ⟨κ (i a), hiκ a⟩ = ⟨κ (i a), hiκ a⟩ :=
  Subtype.ext (by rw [← hPκ (i a) ⟨κ (i a), hiκ a⟩ rfl, hqi])

include hκJ hqi hiκ hPκ in
/-- The image of the canonical line is a complex subspace of the spinors: the projection `i q`
fixes `J (i a)`. -/
theorem canonicalLine_projection_apply_eq_self (a : Y) : i (q (J (i a))) = J (i a) := by
  apply κ.injective
  rw [hPκ (J (i a)) (Complex.I • ⟨κ (i a), hiκ a⟩) (by rw [hκJ, Submodule.coe_smul]), map_smul,
    cliffordProjection_canonicalLine_apply_eq_self hqi hiκ hPκ, hκJ, Submodule.coe_smul]

include hκJ hqi hadj hiκ hPκ in
/-- The projection to the canonical line is complex linear. -/
theorem canonicalLine_projection_comp_comm : (i.comp q).comp J = J.comp (i.comp q) := by
  have hadj' := ContinuousLinearMap.inner_apply_apply_eq_of_adjoint hadj
  have hJ := inner_apply_eq_neg_inner_apply_of_isometry κ.toLinearIsometry hκJ
  refine ContinuousLinearMap.ext fun s ↦ ext_inner_right ℝ fun t ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [hadj', hJ, ← canonicalLine_projection_apply_eq_self hκJ hqi hiκ hPκ (q t), ← hadj' s, ← hJ,
    ← hadj' (J (i (q s))) t, canonicalLine_projection_apply_eq_self hκJ hqi hiκ hPκ (q s)]

omit [FiniteDimensional ℂ W] in
include hκJ hadj in
/-- Multiplication by `i` on the canonical line is skew-adjoint. -/
theorem canonicalLine_inner_apply_eq_neg_inner_apply (a b : Y) :
    ⟪q (J (i a)), b⟫_ℝ = -⟪a, q (J (i b))⟫_ℝ := by
  rw [← hadj a, ← inner_apply_eq_neg_inner_apply_of_isometry κ.toLinearIsometry hκJ,
    real_inner_comm, ← hadj, real_inner_comm]

include hκJ hqi hiκ hPκ in
/-- Multiplication by `i` on the canonical line squares to `-1`. -/
theorem canonicalLine_apply_apply_eq_neg (a : Y) : q (J (i (q (J (i a))))) = -a := by
  rw [canonicalLine_projection_apply_eq_self hκJ hqi hiκ hPκ,
    apply_apply_eq_neg_of_isometry κ.toLinearIsometry hκJ, map_neg, hqi]

include hqi hiκ hPκ in
/-- **The canonical line has real rank two** when `W⁺` has complex dimension two and `Ω` is
self-dual of norm `√2`. -/
theorem finrank_canonicalLine_eq_two (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    (h₂ : finrank ℂ (positiveHalfSpinors o ρ) = 2)
    (hΩ : o.hodgeStar (Fact.out : finrank ℝ V = 4).symm Ω = Ω) (hΩ₂ : ‖Ω‖ ^ 2 = 2) :
    finrank ℝ Y = 2 := by
  obtain ⟨ψ, hψ₀, hψ, hspan⟩ := exists_ne_zero_cliffordProjection_apply_eq_self_forall_eq_smul o ρ
    hQ _ hΩ hΩ₂ h₂
  -- The line is the preimage of the eigenline of the Clifford projection.
  let f : ℂ →ₗ[ℝ] Y := q.toLinearMap ∘ₗ κ.symm.toLinearEquiv.toLinearMap ∘ₗ
    (LinearMap.toSpanSingleton ℂ W (ψ : W)).restrictScalars ℝ
  have hf (z : ℂ) : κ (i (f z)) = z • (ψ : W) :=
    (hPκ _ (z • ψ) (κ.apply_symm_apply _)).trans (by rw [map_smul, hψ, Submodule.coe_smul])
  have hinj : Function.Injective f := fun z w h ↦
    smul_left_injective ℂ (fun h ↦ hψ₀ (Subtype.ext h) : (ψ : W) ≠ 0) (by
      simpa only [hf] using congrArg (fun a ↦ κ (i a)) h)
  have hsurj : Function.Surjective f := fun a ↦ by
    obtain ⟨z, hz⟩ := hspan _ (cliffordProjection_canonicalLine_apply_eq_self hqi hiκ hPκ a)
    have h : i (f z) = i a := κ.injective ((hf z).trans (congrArg Subtype.val hz).symm)
    exact ⟨z, by rw [← hqi (f z), h, hqi]⟩
  rw [← (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq, Complex.finrank_real_complex]

end Summand

end TauCeti.SeibergWitten
