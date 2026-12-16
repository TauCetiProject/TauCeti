/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Canonical.Connection
public import TauCeti.Analysis.PDE.SeibergWitten.Canonical.ProjectedDirac
public import TauCeti.Analysis.PDE.SeibergWitten.FlatWeitzenbock
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthonormalBasis

/-!
# The projected Dirac equation for fields in a flat chart

Let `ψ = α u₀ + β` be a positive spinor field on a flat chart of an oriented four-space `V`, where
`u₀` is a unit field of canonical spinors, `P_α(ω) u₀ = u₀` for a field `ω` of self-dual Kähler
two-vectors, and the spinor bundle carries the connection `d + i b`. Taubes reads the Dirac
equation `D_b ψ = 0` as `√2 ∂bar_a α = -D_A β`, with `α` differentiated for the sum of `b` and the
**canonical connection** of `u₀`, the connection of the line `ℂ u₀` for which the covariant
derivative of `u₀` has no component along `u₀`. The pointwise algebra of this reading, with the
covariant derivatives taken as data, is
`TauCeti.Analysis.PDE.SeibergWitten.Canonical.ProjectedDirac`; this file derives it for fields,
from their derivatives at a point `x`.

**The canonical connection.** If `‖u₀‖ = 1` near `x`, then `⟪u₀, dᵥu₀⟫` is purely imaginary, so
`⟪u₀, dᵥu₀⟫ = i b₀(v)` for the real one-form `b₀ = Im ⟪u₀, du₀⟫`, the canonical connection form. For
any connection form `c` with `c(x) = b(x) + b₀(x)`, the Leibniz rule
(`TauCeti.SeibergWitten.covariantDeriv_smul`) splits the covariant derivative of `α u₀` along the
line `ℂ u₀` and its orthogonal complement:

`∇_v (α u₀) = (∇_c α)(v) u₀ + α (dᵥu₀ - ⟪u₀, dᵥu₀⟫ u₀)`

(`TauCeti.SeibergWitten.covariantDeriv_smul_apply_eq_of_eventually_norm_eq`, which needs only `‖u₀‖`
constant near `x`). The second term is `α` times the covariant derivative of `u₀` for the
canonical connection.

**The Dirac operator.** When `dω = 0` at `x`, the Clifford trace of that second term vanishes,
`D_{A₀} u₀ = 0` (`TauCeti.SeibergWitten.sum_ι_apply_sub_inner_smul_eq_zero_of_hasFDerivAt`), and

`D_b (α u₀ + β) = D_c (α u₀(x)) + D_b β`  at `x`

(`TauCeti.SeibergWitten.flatDirac_smul_add_eq`): the Dirac operator of `α u₀` is that of `α` times
the frozen spinor `u₀(x)`, for the connection `c`. On the canonical line the Dirac symbol is
Clifford multiplication by `2 ∂bar`, so a solution of the Dirac equation satisfies

`c(v) u₀ = -D_b β`  whenever `v` is dual to the real part of `2 ∂bar_c α`

(`TauCeti.SeibergWitten.ι_apply_eq_neg_flatDirac_of_flatDirac_eq_zero`). This applies in
particular when `v♭ = 2 ∂bar_c α` for the orthogonal complex structure with Kähler form `ω(x)`.
This is Taubes's equation `√2 ∂bar_a α = -D_A β`. Taking norms,

`‖∂bar_c α‖ ≤ |∇_b β|`,  `|∇_b β|² = ∑ₖ ‖∇_{eₖ} β‖²`,

in every orthonormal basis `(eₖ)`
(`TauCeti.SeibergWitten.norm_covariantDBar_le_of_flatDirac_eq_zero`). This is the pointwise bound
on `∂bar_a α` by the covariant derivative of `β` that the coarse bounds, the `L²` bounds on `β`
and `∂bar_a α`, and the bounds on the negative part of the slice measures of the cutoff current
take as a hypothesis.

## Main results

All in the namespace `TauCeti.SeibergWitten`:

* `covariantDeriv_smul_apply_eq_of_eventually_norm_eq`: the covariant derivative of `α u₀` along a
  field `u₀` of constant norm.
* `flatDirac_smul_add_eq`: `D_b (α u₀ + β) = D_c (α u₀(x)) + D_b β` when `dω = 0`.
* `ι_apply_eq_neg_flatDirac_of_flatDirac_eq_zero`: Taubes's equation `√2 ∂bar_a α = -D_A β`.
* `norm_covariantDBar_le_of_flatDirac_eq_zero`: `‖∂bar_c α‖ ≤ |∇_b β|`.

## References

* C. H. Taubes, *The Seiberg–Witten invariants and symplectic forms*, Math. Res. Lett. 1 (1994),
  809–822.
* C. H. Taubes, *SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves*,
  J. Amer. Math. Soc. 9 (1996), 845–918, §1(c)–(d) and Section 2.
-/

public section

noncomputable section

namespace TauCeti.SeibergWitten

open CliffordAlgebra Module Complex Filter
open scoped RealInnerProductSpace InnerProductSpace Topology

/-! ### The covariant derivative along a unit field -/

section UnitField

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {b c : V → V [⋀^Fin 1]→L[ℝ] ℝ} {α : V → ℂ} {u : V → W} {u' : V →L[ℝ] W} {x : V}

/-- **The covariant derivative of `α u` along a field `u` of constant norm.** Let `‖u‖` be
constant near `x`, and let the connection form `c` of `α` be, at `x`, the sum of `b` and the
canonical connection form `Im ⟪u, du⟫`. Then

`∇_v (α u) = (∇_c α)(v) u + α (dᵥu - ⟪u, dᵥu⟫ u)`.

For a unit field `u` this is the splitting of `∇_v (α u)` along the line `ℂ u x` and its orthogonal
complement, and `dᵥu - ⟪u, dᵥu⟫ u` is the covariant derivative of `u` for the canonical
connection. -/
theorem covariantDeriv_smul_apply_eq_of_eventually_norm_eq (hα : DifferentiableAt ℝ α x)
    (hu : HasFDerivAt u u' x) (hu₁ : ∀ᶠ y in 𝓝 x, ‖u y‖ = ‖u x‖)
    (hc : ∀ v, c x (fun _ ↦ v) = b x (fun _ ↦ v) + (⟪u x, u' v⟫_ℂ).im) (v : V) :
    covariantDeriv b (fun y ↦ α y • u y) x v =
      covariantDeriv c α x v • u x + α x • (u' v - ⟪u x, u' v⟫_ℂ • u x) := by
  -- `x` is a local extremum of the norm of `u`, so `⟪u, dᵥu⟫` is purely imaginary.
  have hre : (⟪u x, u' v⟫_ℂ).re = 0 := by
    let := InnerProductSpace.rclikeToReal ℂ W
    have hext : IsLocalExtr (fun y ↦ ‖u y‖) x :=
      IsMinFilter.isExtrFilter (hu₁.mono fun y hy ↦ hy.ge)
    have h := hext.inner_fderiv_eq_zero v
    rw [hu.fderiv] at h
    simpa using (real_inner_eq_re_inner ℂ (u x) (u' v)).symm.trans h
  have hinner : ⟪u x, u' v⟫_ℂ = ((⟪u x, u' v⟫_ℂ).im : ℂ) * I := by
    conv_lhs => rw [← re_add_im ⟪u x, u' v⟫_ℂ]
    rw [hre, ofReal_zero, zero_add]
  -- The connection `c` adds `⟪u, dᵥu⟫ α` to the covariant derivative of `α` for `b`.
  have hcα : covariantDeriv c α x v = covariantDeriv b α x v + ⟪u x, u' v⟫_ℂ * α x := by
    rw [covariantDeriv_apply, covariantDeriv_apply, hc]
    simp only [real_smul, smul_eq_mul, ofReal_add]
    linear_combination (-α x) * hinner
  rw [covariantDeriv_smul hα hu.differentiableAt, hu.fderiv, hcα]
  module

end UnitField

/-! ### The Dirac operator of `α u₀ + β` -/

section Dirac

-- The dimension `Fact` makes the oriented four-space finite-dimensional.
attribute [local instance] finiteDimensional_of_finrank_four

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 4)]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hkl : 2 + 2 = finrank ℝ V)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
  (hW : finrank ℂ (positiveHalfSpinors o ρ) = 2)
  {ω : V → ⋀[ℝ]^2 V} {ω' : V →L[ℝ] ⋀[ℝ]^2 V} {u : V → positiveHalfSpinors o ρ}
  {u' : V →L[ℝ] positiveHalfSpinors o ρ} {α : V → ℂ} {β : V → W}
  {b c : V → V [⋀^Fin 1]→L[ℝ] ℝ} {x : V}
  (hω : HasFDerivAt ω ω' x) (hu : HasFDerivAt u u' x)
  (hsd : ∀ᶠ y in 𝓝 x, o.hodgeStar hkl (ω y) = ω y)
  (hP : ∀ᶠ y in 𝓝 x, cliffordProjection o ρ (ω y) (u y) = u y)
  (hu₁ : ∀ᶠ y in 𝓝 x, ‖u y‖ = 1) (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x)
  (hc : ∀ v, c x (fun _ ↦ v) = b x (fun _ ↦ v) + (⟪u x, u' v⟫_ℂ).im)
  {κ : Type*} [Fintype κ] (e : OrthonormalBasis κ ℝ V)
  (hdω : ∑ k, ExteriorAlgebra.wedgeLeft (e k) 2 (ω' (e k)) = 0)

include hQ hρ hW hω hu hsd hP hu₁ hα hβ hc hdω in
/-- **The Dirac operator of `α u₀ + β`.** Let `ω` be a field of self-dual two-vectors near `x`,
closed at `x` (`∑ₖ eₖ ∧ ∂_{eₖ} ω = 0` in an orthonormal basis `(eₖ)`), `u` a field of canonical
spinors, `P_α(ω) u = u`, of unit norm near `x`, and `c` the connection form of `α`, equal at `x`
to the sum of `b` and the canonical connection form `Im ⟪u, du⟫`. Then at `x`

`D_b (α u + β) = D_c (α u(x)) + D_b β`:

the canonical spinor `u` contributes to the Dirac operator of `α u` only through its value at
`x`, since `D_{A₀} u = 0`. -/
theorem flatDirac_smul_add_eq :
    flatDirac ρ b (fun y ↦ α y • (u y : W) + β y) x =
      flatDirac ρ c (fun y ↦ α y • (u x : W)) x + flatDirac ρ b β x := by
  -- The field `u`, read in `W`, and its derivative.
  have hU : HasFDerivAt (fun y ↦ (u y : W))
      (((positiveHalfSpinors o ρ).subtypeL.restrictScalars ℝ).comp u') x :=
    ((positiveHalfSpinors o ρ).subtypeL.restrictScalars ℝ).hasFDerivAt.comp x hu
  have hU₁ : ∀ᶠ y in 𝓝 x, ‖(u y : W)‖ = ‖(u x : W)‖ :=
    hu₁.mono fun y hy ↦ by simp only [Submodule.norm_coe, hy, hu₁.self_of_nhds]
  calc flatDirac ρ b (fun y ↦ α y • (u y : W) + β y) x
      = flatDirac ρ b (fun y ↦ α y • (u y : W)) x + flatDirac ρ b β x :=
        flatDirac_add ρ (hα.smul hU.differentiableAt) hβ
    _ = flatDirac ρ c (fun y ↦ α y • (u x : W)) x + flatDirac ρ b β x := by
      congr 1
      -- Split `∇(α u)` along `ℂ u` and its complement; the Clifford trace of the complement is
      -- `α D_{A₀} u = 0`.
      have h0 := sum_ι_apply_sub_inner_smul_eq_zero_of_hasFDerivAt hQ hkl hρ hW hω hu hsd hP
        hu₁.self_of_nhds (s := Finset.univ) e hdω
      rw [flatDirac_eq_sum ρ e, flatDirac_smul_const ρ hα _ e]
      simp only [covariantDeriv_smul_apply_eq_of_eventually_norm_eq hα hU hU₁
          (by simpa using hc),
        map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      simp only [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_inner, map_sub, map_smul,
        Finset.sum_sub_distrib] at h0
      simp [h0]

variable (J : AlmostComplexStructure V) (hJ : ∀ v w, ⟪J v, J w⟫ = ⟪v, w⟫)

include hQ hρ hW hω hu hsd hP hu₁ hα hβ hc hdω hJ in
/-- **Taubes's equation `√2 ∂bar_a α = -D_A β`.** Under the hypotheses of
`TauCeti.SeibergWitten.flatDirac_smul_add_eq`, let `J` be an orthogonal complex structure whose
canonical line contains `u(x)`, as happens when `J.kahlerForm = ω x`. If `α u + β` solves the
Dirac equation at `x`, then

`c(v) u(x) = -D_b β`  at `x`

for every `v` dual to the real part of `2 ∂bar_c α`, in particular if `v♭ = 2 ∂bar_c α`. -/
theorem ι_apply_eq_neg_flatDirac_of_flatDirac_eq_zero
    (hψ : cliffordProjection o ρ J.kahlerForm (u x) = u x)
    (hD : flatDirac ρ b (fun y ↦ α y • (u y : W) + β y) x = 0) {v : V}
    (hv : ∀ w, ⟪v, w⟫ = (2 * covariantDBar J c α x w).re) :
    ρ (ι Q v) (u x : W) = -flatDirac ρ b β x := by
  rw [flatDirac_smul_add_eq hQ hkl hρ hW hω hu hsd hP hu₁ hα hβ hc e hdω,
    flatDirac_smul_const ρ hα _ e,
    sum_smul_ι_apply_eq_ι_apply_of_inner_eq_re hQ hJ e hψ (covariantDeriv c α x)
      (fun w ↦ by rw [hv, covariantDBar_apply, mul_div_cancel₀ _ two_ne_zero])] at hD
  exact eq_neg_of_add_eq_zero_left hD

variable (hJω : J.kahlerForm = ω x) in
include hQ hρ hW hω hu hsd hP hu₁ hα hβ hc hdω hJ hJω in
/-- **The projected Dirac equation bounds `∂bar_a α`.** Under the hypotheses of
`TauCeti.SeibergWitten.flatDirac_smul_add_eq`, let `J` be an orthogonal complex structure with
Kähler form `ω(x)`. If `α u + β` solves the Dirac equation at `x`, then the `J`-antilinear part of
the covariant derivative of `α` for the connection `c` is bounded by the covariant derivative of
`β`:

`‖∂bar_c α‖ ≤ √(∑ₖ ‖∇_{eₖ} β‖²)`  at `x`. -/
theorem norm_covariantDBar_le_of_flatDirac_eq_zero
    (hD : flatDirac ρ b (fun y ↦ α y • (u y : W) + β y) x = 0) :
    ‖covariantDBar J c α x‖ ≤ √(∑ k, ‖covariantDeriv b β x (e k)‖ ^ 2) := by
  have hψ : cliffordProjection o ρ J.kahlerForm (u x) = u x := hJω ▸ hP.self_of_nhds
  -- The Dirac equation, as a Clifford sum over the basis.
  have hdirac : ∑ k, ρ (ι Q (e k))
      (covariantDeriv c α x (e k) • (u x : W) + covariantDeriv b β x (e k)) = 0 := by
    rw [flatDirac_smul_add_eq hQ hkl hρ hW hω hu hsd hP hu₁ hα hβ hc e hdω,
      flatDirac_smul_const ρ hα _ e, flatDirac_eq_sum ρ e] at hD
    rw [← hD]
    simp only [map_add, map_smul, Finset.sum_add_distrib]
  -- `2 ‖∂bar_c α‖ ‖u x‖ = ‖∑ₖ c(eₖ) ∇_{eₖ} β‖ ≤ 2 |∇_b β|`, and `‖u x‖ = 1`.
  have heq := two_mul_norm_mul_norm_eq_norm_sum_ι_apply_of_sum_ι_apply_eq_zero hQ hJ e
    (g₁ := (InnerProductSpace.toDual ℝ V).symm (reCLM.comp (covariantDeriv c α x)))
    (p := (InnerProductSpace.toDual ℝ V).symm (imCLM.comp (covariantDeriv c α x)))
    (fun w ↦ by
      rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, reCLM_apply])
    (fun w ↦ by
      rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply, imCLM_apply])
    hρ hψ (covariantDBar_apply J c α x) hdirac
  have h1 : ‖(u x : W)‖ = 1 := by simpa using hu₁.self_of_nhds
  have hle := heq.trans_le (norm_sum_ι_apply_le_sqrt_card_mul_sqrt hQ hρ e _)
  rw [h1, mul_one, ← finrank_eq_card_basis e.toBasis, Fact.out (p := finrank ℝ V = 4),
    Nat.cast_ofNat, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le] at hle
  linarith

end Dirac

end TauCeti.SeibergWitten
