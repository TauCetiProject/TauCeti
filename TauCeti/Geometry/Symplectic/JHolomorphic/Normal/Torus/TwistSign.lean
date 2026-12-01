/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.DeterminantSign
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.FrameChange
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Index
public import TauCeti.Geometry.Symplectic.JHolomorphic.SignCharacter
import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Pair

/-!
# The twisted determinant signs of the normal operator of a torus

Let `Λ` be a full lattice in `ℂ`, `C = ℂ ⧸ Λ` the torus, and `D = ∂bar + ν + μ conj` a normal
Cauchy–Riemann operator on the trivial line over `C`, with smooth coefficients `ν μ : C → ℂ`. In
Taubes's count of pseudoholomorphic curves an embedded square-zero torus enters with a label
`(σ, i)` read from the determinant signs of `D` twisted by the four real flat sign lines of `C`,
that is by the sign characters `χ : Λ → ℤ/2`: `σ` is the sign of the untwisted operator and `i` the
number of negative signs among the three nontrivial twists (`TauCeti.twistIndex`). This file
defines these signs and reads off the label at regular data.

**The twisted operators.** A real linear form `c` lifts the sign character `χ` when
`exp (2π i c ω) = (-1) ^ χ ω` for every `ω ∈ Λ`. Every sign character of a full lattice has such
a lift (`TauCeti.exists_cexp_eq_hilbertSign`): half the dual basis of a basis of `Λ`, weighted by
the values of `χ`. In the phase frame `e_c (z) = exp (2π i c z)` (`TauCeti.phaseKernelEquiv`) the
operator `D` twisted by `χ` is the operator on `C` with coefficients `ν + π i (c 1 + i c i)` and
`μ e_(-2c)`. With the lift `TauCeti.signCharacterLift χ` chosen once for every `χ`, and `0` for the
trivial character, the **twisted determinant sign** `TauCeti.torusTwistSign` is the determinant
sign (`Module.Ray.detLineSign`) of the canonical orientation of the realization of this operator
(`TauCeti.torusCanonicalDetLineOrientation`). For the trivial character it is the sign of `D`
itself (`TauCeti.torusTwistSign_zero`). Two lifts of `χ` give operators that differ by the change
of trivialization by a smooth periodic phase
(`TauCeti.torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv_torusLinearPhase`).

**Regular data.** The sign vanishes exactly when the twisted operator is degenerate, that is when
`∂bar v + ν v + μ conj v = 0` has a nonzero `C¹` solution on `ℂ` twisted by `χ`
(`TauCeti.torusTwistSign_eq_zero_iff`). This holds for every lift
(`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_zero_iff_of_signTwisted`): by the
Riemann–Roch theorem the realization has index `0`
(`TauCeti.index_torusCauchyRiemannSobolevL_eq_zero`), so it is bijective exactly when it is
injective, and its kernel is the space of twisted `C¹` solutions
(`TauCeti.kerTorusCauchyRiemannSobolevLEquivSignTwisted`). So at regular data, where the four
twisted operators are nondegenerate, the signs are `±1` and `(σ, i)` is the label of the torus.

**Complex-linear operators.** When `μ = 0` the operator is complex linear, and so is each of its
twists. The canonical orientation of a complex-linear operator is its complex orientation, so its
determinant sign is never `-1`
(`TauCeti.detLineSign_torusCanonicalDetLineOrientation_ne_neg_one`). Hence a torus with
complex-linear normal operator has twist index `0`
(`TauCeti.twistIndex_torusTwistSign_eq_zero`), and when its untwisted operator is nondegenerate its
label is `(+, 0)` (`TauCeti.torusTwistSign_zero_eq_one_iff`), with local series `1 / (1 - t)`.

## Main definitions

* `TauCeti.signCharacterLift`: a real linear form lifting a sign character of a full lattice.
* `TauCeti.torusTwistSign`: the determinant sign of the normal operator of a torus twisted by a
  sign character.

## Main results

* `TauCeti.exists_cexp_eq_hilbertSign`: every sign character of a full lattice has a lift.
* `TauCeti.torusTwistSign_eq_zero_iff`: the twisted sign vanishes exactly when the twisted
  operator has a nonzero twisted solution.
* `TauCeti.twistIndex_torusTwistSign_eq_zero`: a complex-linear normal operator has twist index
  `0`.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
* D. McDuff, *Lectures on Gromov invariants for symplectic 4-manifolds*, arXiv:dg-ga/9606005,
  Section 5.2 (the labels of tori and their series).
-/

public section

noncomputable section

open Bundle Set MeasureTheory Complex
open scoped Manifold ContDiff ENNReal Real

namespace TauCeti

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ]

/-! ### Lifts of sign characters -/

section Lift

variable [IsZLattice ℝ Λ.toIntSubmodule]

/-- **Every sign character of a full lattice lifts to a real linear form.** For a full lattice
`Λ ⊆ ℂ` and a sign character `χ : Λ → ℤ/2` there is a real linear form `c` with
`exp (2π i c ω) = (-1) ^ χ ω` for every `ω ∈ Λ`. Its phase `exp (2π i c z)` is then a unitary
frame of the flat real line of `χ` (`TauCeti.linearPhase_mem_signTwisted`). -/
theorem exists_cexp_eq_hilbertSign (χ : Λ →+ ZMod 2) :
    ∃ c : ℂ →L[ℝ] ℝ, ∀ g, cexp (2 * π * I * c (Λ.subtype g)) = ((hilbertSign (χ g) : ℤ) : ℂ) := by
  obtain ⟨L, hL⟩ := Submodule.exists_periodPair_lattice_eq_of_isZLattice Λ.toIntSubmodule
  have hmem {x : ℂ} : x ∈ Λ ↔ ∃ m n : ℤ, m * L.ω₁ + n * L.ω₂ = x := by
    rw [← PeriodPair.mem_lattice, hL, ← Submodule.mem_toAddSubgroup,
      AddSubgroup.toIntSubmodule_toAddSubgroup]
  set ω₁ : Λ := ⟨L.ω₁, hmem.2 ⟨1, 0, by simp⟩⟩
  set ω₂ : Λ := ⟨L.ω₂, hmem.2 ⟨0, 1, by simp⟩⟩
  have e₁ : L.basis.repr L.ω₁ = Finsupp.single 0 1 := by
    rw [← PeriodPair.basis_zero, Module.Basis.repr_self]
  have e₂ : L.basis.repr L.ω₂ = Finsupp.single 1 1 := by
    rw [← PeriodPair.basis_one, Module.Basis.repr_self]
  set c : ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((((χ ω₁).val : ℝ) / 2) • L.basis.coord 0 + (((χ ω₂).val : ℝ) / 2) • L.basis.coord 1)
  have hc₁ : c L.ω₁ = ((χ ω₁).val : ℝ) / 2 := by simp [c, e₁]
  have hc₂ : c L.ω₂ = ((χ ω₂).val : ℝ) / 2 := by simp [c, e₂]
  refine ⟨c, fun g ↦ ?_⟩
  obtain ⟨m, n, hg⟩ := hmem.1 g.property
  have hg' : g = m • ω₁ + n • ω₂ := Subtype.ext (by simp [ω₁, ω₂, ← hg, zsmul_eq_mul])
  -- In the basis, `c g = N / 2` and `χ g = N mod 2` for the integer `N = m χ ω₁ + n χ ω₂`.
  set N : ℤ := m * (χ ω₁).val + n * (χ ω₂).val
  have hc : c (Λ.subtype g) = (N : ℝ) / 2 := by
    rw [hg', map_add, map_zsmul, map_zsmul, map_add, map_zsmul, map_zsmul]
    simp only [AddSubgroup.subtype_apply, ω₁, ω₂, hc₁, hc₂, N, zsmul_eq_mul]
    push_cast
    ring
  have hχ : χ g = (N : ZMod 2) := by
    simp [hg', N]
  rw [hc, hχ, hilbertSign_intCast, Int.cast_negOnePow, ← Complex.exp_pi_mul_I,
    ← Complex.exp_intCast_mul]
  congr 1
  push_cast
  ring

/-- A **lift of a sign character** `χ` of a full lattice `Λ ⊆ ℂ`: a real linear form `c` with
`exp (2π i c ω) = (-1) ^ χ ω` for every `ω ∈ Λ` (`TauCeti.cexp_signCharacterLift`), chosen once for
every `χ`. The trivial character gets the lift `0` (`TauCeti.signCharacterLift_zero`), so that
its phase frame is the given trivialization. -/
def signCharacterLift (χ : Λ →+ ZMod 2) : ℂ →L[ℝ] ℝ :=
  open Classical in if χ = 0 then 0 else (exists_cexp_eq_hilbertSign χ).choose

theorem cexp_signCharacterLift (χ : Λ →+ ZMod 2) (g : Λ) :
    cexp (2 * π * I * signCharacterLift χ (Λ.subtype g)) = ((hilbertSign (χ g) : ℤ) : ℂ) := by
  by_cases hχ : χ = 0
  · simp [signCharacterLift, hχ]
  · simpa [signCharacterLift, hχ] using (exists_cexp_eq_hilbertSign χ).choose_spec g

@[simp]
theorem signCharacterLift_zero : signCharacterLift (0 : Λ →+ ZMod 2) = 0 := by
  simp [signCharacterLift]

/-- The phase of `-2` times a lift is periodic: `exp (2π i (-2 c) ω) = 1` for every `ω ∈ Λ`. -/
theorem cexp_neg_two_smul_signCharacterLift (χ : Λ →+ ZMod 2) (g : Λ) :
    cexp (2 * π * I * (-2 • signCharacterLift χ) g) = 1 := by
  have h := linearPhase_neg_two_smul_periodic (signCharacterLift χ) (cexp_signCharacterLift χ) g 0
  rwa [zero_add, linearPhase_apply, linearPhase_apply, map_zero, ofReal_zero, mul_zero,
    Complex.exp_zero] at h

end Lift

/-! ### The determinant sign at regular data -/

section Sobolev

variable (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)) {ν μ : ℂ ⧸ Λ → ℂ}
  (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable [IsZLattice ℝ Λ.toIntSubmodule]

/-- **The determinant sign vanishes exactly at degenerate operators.** Let `c` lift the sign
character `χ`, and let `ν`, `μ` be the coefficients on `ℂ ⧸ Λ` of `∂bar + ν₀ + μ₀ conj` in the
phase frame `e_c`: `ν = ν₀ + π i (c 1 + i c i)` and `μ = μ₀ e_(-2c)` on `ℂ`. For `1 < p < ∞` the
determinant sign of the realization `W^{1,p} → Lᵖ` is `0` exactly when
`∂bar v + ν₀ v + μ₀ conj v = 0` has a nonzero `C¹` solution twisted by `χ`. -/
theorem detLineSign_torusCanonicalDetLineOrientation_eq_zero_iff_of_signTwisted
    (c : ℂ →L[ℝ] ℝ) {χ : Λ →+ ZMod 2}
    (hc : ∀ g, cexp (2 * π * I * c (Λ.subtype g)) = ((hilbertSign (χ g) : ℤ) : ℂ))
    {ν₀ μ₀ : ℂ → ℂ} (hν₀ : ∀ z : ℂ, ν z = ν₀ z + π * I * (c 1 + I * c I))
    (hμ₀ : ∀ z : ℂ, μ z = μ₀ z * linearPhase (-2 • c) z) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign = 0 ↔
      signTwisted ℝ Λ.subtype χ ⊓ contDiffCauchyRiemannKernel ν₀ μ₀ ≠ ⊥ := by
  rw [Module.Ray.detLineSign_eq_zero_iff, not_iff_comm, ne_eq, not_not]
  -- Both sides say that the kernel of the realization is zero, since its index is `0`.
  have hker : (torusCauchyRiemannSobolevL A hν hμ p).ker = ⊥ ↔
      signTwisted ℝ Λ.subtype χ ⊓ contDiffCauchyRiemannKernel ν₀ μ₀ = ⊥ := by
    rw [← Submodule.subsingleton_iff_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
    exact (kerTorusCauchyRiemannSobolevLEquivSignTwisted A hν hμ c hc hν₀ hμ₀ hp).toEquiv
      |>.subsingleton_congr
  rw [← hker]
  exact ⟨bijective_torusCauchyRiemannSobolevL_of_ker_eq_bot A hν hμ hp hp_top,
    fun h ↦ LinearMap.ker_eq_bot.2 h.injective⟩

/-- **The periodic case.** The determinant sign of the realization of `∂bar + ν + μ conj` on
`ℂ ⧸ Λ`, `1 < p < ∞`, is `0` exactly when the operator has a nonzero `C¹` `Λ`-periodic solution
on `ℂ`. -/
theorem detLineSign_torusCanonicalDetLineOrientation_eq_zero_iff (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign = 0 ↔
      signTwisted ℝ Λ.subtype 0 ⊓
        contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z) ≠ ⊥ :=
  detLineSign_torusCanonicalDetLineOrientation_eq_zero_iff_of_signTwisted A hν hμ 0
    (fun g ↦ by simp) (fun z ↦ by simp) (fun z ↦ by simp [linearPhase_apply]) hp hp_top

/-! ### The twisted determinant signs -/

/-- The **determinant sign of the normal operator of a torus twisted by a sign character** `χ`.
For smooth coefficients `ν μ : ℂ ⧸ Λ → ℂ`, a full lattice `Λ` and `1 < p < ∞`, the operator
`∂bar + ν + μ conj` twisted by `χ` reads, in the phase frame of the lift
`c = TauCeti.signCharacterLift χ`, as the operator on `ℂ ⧸ Λ` with coefficients
`ν + π i (c 1 + i c i)` and `μ e_(-2c)`; this is the determinant sign
(`Module.Ray.detLineSign`) of the canonical orientation of its realization
(`TauCeti.torusCanonicalDetLineOrientation`). It is `0` exactly when the twisted operator is
degenerate (`TauCeti.torusTwistSign_eq_zero_iff`). Taubes's label `(σ, i)` of the torus has
`σ = torusTwistSign A hν hμ hp hp_top 0` and
`i = TauCeti.twistIndex (torusTwistSign A hν hμ hp hp_top)`. -/
def torusTwistSign (hp : 1 < p) (hp_top : p ≠ ⊤) (χ : Λ →+ ZMod 2) : SignType :=
  (torusCanonicalDetLineOrientation A
    (ν := fun x ↦ ν x + π * I * (signCharacterLift χ 1 + I * signCharacterLift χ I))
    (μ := fun x ↦ μ x * torusLinearPhase Λ (-2 • signCharacterLift χ)
      (cexp_neg_two_smul_signCharacterLift χ) x)
    (hν.add contMDiff_const)
    (contDiff_mul.comp_contMDiff
      (hμ.prodMk_space (contMDiff_torusLinearPhase (cexp_neg_two_smul_signCharacterLift χ))))
    hp hp_top).detLineSign

theorem torusTwistSign_def (hp : 1 < p) (hp_top : p ≠ ⊤) (χ : Λ →+ ZMod 2) :
    torusTwistSign A hν hμ hp hp_top χ =
      (torusCanonicalDetLineOrientation A
        (ν := fun x ↦ ν x + π * I * (signCharacterLift χ 1 + I * signCharacterLift χ I))
        (μ := fun x ↦ μ x * torusLinearPhase Λ (-2 • signCharacterLift χ)
          (cexp_neg_two_smul_signCharacterLift χ) x)
        (hν.add contMDiff_const)
        (contDiff_mul.comp_contMDiff
          (hμ.prodMk_space (contMDiff_torusLinearPhase (cexp_neg_two_smul_signCharacterLift χ))))
        hp hp_top).detLineSign :=
  (rfl)

/-- The twisted sign at the trivial character is the determinant sign of the operator itself. -/
@[simp]
theorem torusTwistSign_zero (hp : 1 < p) (hp_top : p ≠ ⊤) :
    torusTwistSign A hν hμ hp hp_top 0 =
      (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign := by
  rw [torusTwistSign_def]
  refine detLineSign_torusCanonicalDetLineOrientation_congr hν hμ ?_ ?_ hp hp_top <;>
    funext x
  · simp
  · obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
    simp [linearPhase_apply]

/-- **The twisted sign vanishes exactly at degenerate twists.** The determinant sign of the normal
operator `∂bar + ν + μ conj` of `ℂ ⧸ Λ` twisted by `χ` is `0` exactly when
`∂bar v + ν v + μ conj v = 0` has a nonzero `C¹` solution on `ℂ` twisted by `χ`. -/
theorem torusTwistSign_eq_zero_iff (hp : 1 < p) (hp_top : p ≠ ⊤) (χ : Λ →+ ZMod 2) :
    torusTwistSign A hν hμ hp hp_top χ = 0 ↔
      signTwisted ℝ Λ.subtype χ ⊓
        contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z) ≠ ⊥ :=
  detLineSign_torusCanonicalDetLineOrientation_eq_zero_iff_of_signTwisted A _ _
    (signCharacterLift χ) (cexp_signCharacterLift χ) (fun z ↦ rfl)
    (fun z ↦ by rw [torusLinearPhase_mk]) hp hp_top

/-- **Complex-linear operators have no negative twisted sign.** If `μ = 0`, every twist of the
normal operator is complex linear, so its determinant sign is never `-1`. -/
theorem torusTwistSign_ne_neg_one (h : ∀ x, μ x = 0) (hp : 1 < p) (hp_top : p ≠ ⊤)
    (χ : Λ →+ ZMod 2) : torusTwistSign A hν hμ hp hp_top χ ≠ -1 :=
  detLineSign_torusCanonicalDetLineOrientation_ne_neg_one (fun x ↦ by simp [h]) hp hp_top

/-- **A complex-linear normal operator has twist index `0`.** If `μ = 0`, no twist of the normal
operator of `ℂ ⧸ Λ` has determinant sign `-1`, so the index `i` of the label `(σ, i)` is `0`. -/
theorem twistIndex_torusTwistSign_eq_zero (h : ∀ x, μ x = 0) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    twistIndex (torusTwistSign A hν hμ hp hp_top) = 0 := by
  rw [twistIndex_def, Nat.card_eq_zero]
  exact Or.inl ⟨fun χ ↦ torusTwistSign_ne_neg_one A hν hμ h hp hp_top χ χ.property.2⟩

/-- **The label of a complex-linear normal operator.** If `μ = 0`, the untwisted sign `σ` is `1`
exactly when `∂bar v + ν v = 0` has no nonzero `C¹` `Λ`-periodic solution on `ℂ`. With
`TauCeti.twistIndex_torusTwistSign_eq_zero`, a torus with nondegenerate complex-linear normal
operator has label `(+, 0)`. -/
theorem torusTwistSign_zero_eq_one_iff (h : ∀ x, μ x = 0) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    torusTwistSign A hν hμ hp hp_top 0 = 1 ↔
      signTwisted ℝ Λ.subtype 0 ⊓
        contDiffCauchyRiemannKernel (fun z : ℂ ↦ ν z) (fun z : ℂ ↦ μ z) = ⊥ := by
  have h₀ := torusTwistSign_eq_zero_iff A hν hμ hp hp_top 0
  have h₁ := torusTwistSign_ne_neg_one A hν hμ h hp hp_top 0
  generalize torusTwistSign A hν hμ hp hp_top 0 = s at h₀ h₁ ⊢
  cases s <;> simp_all

end Sobolev

end TauCeti
