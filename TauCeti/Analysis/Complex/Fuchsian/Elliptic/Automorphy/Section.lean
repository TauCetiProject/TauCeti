/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Fuchsian.Elliptic.Automorphy.Basic
import TauCeti.Analysis.Complex.RootsOfUnity.TwistedDescent

/-!
# Local sections of the automorphy sheaf from functions of the quotient coordinate

Let `ψ` be a local linearizing coordinate at a point `z` of the upper half-plane for a subgroup `Γ`
of `PSL(2, ℝ)`, with coordinate `u`, local quotient coordinate `w = u ^ m`
(`m = Nat.card (stabilizer Γ z)`) and frame
`Subgroup.LinearizingCoordinate.automorphyFrame ψ k r τ = (τ - conj z) ^ (-k) * u ^ r`.
The file `TauCeti.Analysis.Complex.Fuchsian.Elliptic.Automorphy.Basic` writes every local section
`f` of the weight-`k` automorphy sheaf on the invariant disc as the frame times a holomorphic
function of `w`, its coefficient `Subgroup.LinearizingCoordinate.automorphyDescent ψ k r f`. This
file proves the converse, so that the local sections at an elliptic point are *exactly* the frame
times the holomorphic functions of the quotient coordinate: this is the local description, by
invariant sections in the linearizing coordinate, of the invertible sheaf on the coarse quotient
that the weight-`k` transformation data induces (Diamond–Shurman §§3.5–3.6).

For a function `G` of the quotient coordinate, `Subgroup.LinearizingCoordinate.automorphySection
ψ k r G` is the function `τ ↦ (τ - conj z) ^ (-k) * u ^ r * G (u ^ m)` on the upper half-plane.

* The section is additive and `ℂ`-linear in `G`
  (`Subgroup.LinearizingCoordinate.automorphySection_add`,
  `Subgroup.LinearizingCoordinate.automorphySection_const_smul`).
* If `G` is holomorphic on the set of quotient-coordinate values, this function is holomorphic on
  the invariant disc (`Subgroup.LinearizingCoordinate.mdifferentiableOn_automorphySection`).
* It satisfies the weight-`k` transformation law on the invariant disc for every `g ∈ SL(2, ℝ)`
  fixing `z` that lifts an element of `Γ` and satisfies `denom g z ^ (2 * r + k) = 1`
  (`Subgroup.LinearizingCoordinate.automorphySection_smul`).
* If `r ≤ m` and `G` is continuous at zero, descent recovers `G`
  (`Subgroup.LinearizingCoordinate.eqOn_automorphyDescent_automorphySection`). Conversely, every
  local section is the section of its coefficient: rewriting with
  `Subgroup.LinearizingCoordinate.automorphySection_coe`, this is
  `Subgroup.LinearizingCoordinate.automorphyFrame_mul_automorphyDescent`.
* Multiplying sections with exponents `r`, `t` and coefficients `G`, `H` gives a section with
  exponent `(r + t) % m` and coefficient `w ↦ w ^ ((r + t) / m) * (G w * H w)`
  (`Subgroup.LinearizingCoordinate.automorphySection_mul_automorphySection`). The same formula
  for frames takes both coefficients equal to one
  (`Subgroup.LinearizingCoordinate.automorphyFrame_mul_automorphyFrame`).
* For coefficients analytic at zero, their orders add with the correction `(r + t) / m`
  (`analyticOrderAt_automorphyDescent_automorphySection_mul_automorphySection`).
  In particular, for `r, t < m` the correction is one exactly when `m ≤ r + t`.

## References

* Fred Diamond and Jerry Shurman, *A First Course in Modular Forms*, Graduate Texts in
  Mathematics 228, Springer, 2005, §§2.3, 3.5–3.6.
-/

public section

noncomputable section

open Filter Metric MulAction Set UpperHalfPlane TauCeti

open scoped ComplexConjugate Manifold MatrixGroups Topology

namespace Subgroup

variable {Γ : Subgroup PSL(2, ℝ)} {z : ℍ} {ε : ℝ}

namespace LinearizingCoordinate

variable [Finite (stabilizer Γ z)] (ψ : Γ.LinearizingCoordinate z ε)

/-- **The local section of the weight-`k` automorphy sheaf with coefficient `G`**: the function
`τ ↦ (τ - conj z) ^ (-k) * u ^ r * G (u ^ m)` on the upper half-plane, for `u` the coordinate of
`ψ` and `m = Nat.card (stabilizer Γ z)`. On the invariant disc it is the frame
`Subgroup.LinearizingCoordinate.automorphyFrame ψ k r` times `G` of the local quotient coordinate
(`Subgroup.LinearizingCoordinate.automorphySection_coe`). -/
def automorphySection (k : ℤ) (r : ℕ) (G : ℂ → ℂ) (τ : ℍ) : ℂ :=
  ((τ : ℂ) - conj (z : ℂ)) ^ (-k) * ψ.toEquiv (UpperHalfPlane.discCoordinate z τ) ^ r *
    G (ψ.toEquiv (UpperHalfPlane.discCoordinate z τ) ^ Nat.card (stabilizer Γ z))

theorem automorphySection_def (k : ℤ) (r : ℕ) (G : ℂ → ℂ) (τ : ℍ) :
    ψ.automorphySection k r G τ =
      ((τ : ℂ) - conj (z : ℂ)) ^ (-k) * ψ.toEquiv (UpperHalfPlane.discCoordinate z τ) ^ r *
        G (ψ.toEquiv (UpperHalfPlane.discCoordinate z τ) ^ Nat.card (stabilizer Γ z)) :=
  (rfl)

/-- On the invariant disc, the local section with coefficient `G` is the frame times `G` of the
local quotient coordinate. -/
theorem automorphySection_coe (k : ℤ) (r : ℕ) (G : ℂ → ℂ) (τ : stabilizerBall Γ z ε) :
    ψ.automorphySection k r G τ = ψ.automorphyFrame k r τ * G (ψ.quotientCoordinate τ) := by
  rw [automorphySection_def, automorphyFrame_eq_toEquiv_discCoordinate, quotientCoordinate_def,
    coordinate_def]

/-- The local section with zero coefficient is zero. -/
@[simp]
theorem automorphySection_zero (k : ℤ) (r : ℕ) : ψ.automorphySection k r 0 = 0 := by
  ext τ
  simp [automorphySection_def]

/-- The local section is additive in its coefficient. -/
theorem automorphySection_add (k : ℤ) (r : ℕ) (G H : ℂ → ℂ) :
    ψ.automorphySection k r (G + H) = ψ.automorphySection k r G + ψ.automorphySection k r H := by
  ext τ
  simp [automorphySection_def, mul_add]

/-- The local section commutes with scaling its coefficient by a constant. -/
theorem automorphySection_const_smul (k : ℤ) (r : ℕ) (c : ℂ) (G : ℂ → ℂ) :
    ψ.automorphySection k r (c • G) = c • ψ.automorphySection k r G := by
  ext τ
  simp only [automorphySection_def, Pi.smul_apply, smul_eq_mul]
  ring

/-- The weight and the exponents add under multiplication. Reducing the exponent modulo the
stabilizer order transfers one factor of the quotient coordinate to the coefficient for each
full multiple of that order. -/
theorem automorphySection_mul_automorphySection (k l : ℤ) (r t : ℕ) (G H : ℂ → ℂ) :
    ψ.automorphySection k r G * ψ.automorphySection l t H =
      ψ.automorphySection (k + l) ((r + t) % Nat.card (stabilizer Γ z))
        (id ^ ((r + t) / Nat.card (stabilizer Γ z)) * (G * H)) := by
  funext τ
  let m := Nat.card (stabilizer Γ z)
  let u := ψ.toEquiv (UpperHalfPlane.discCoordinate z τ)
  have hu : u ^ (r + t) = u ^ ((r + t) % m) * (u ^ m) ^ ((r + t) / m) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  simp only [Pi.mul_apply, automorphySection_def, Pi.pow_apply, id_eq, neg_add,
    zpow_add₀ (coe_sub_conj_ne_zero z τ)]
  rw [mul_mul_mul_comm, mul_mul_mul_comm _ (u ^ r), ← pow_add, hu]
  simp only [mul_assoc, m, u]

/-- In the reduced frame for the sum of the weights the product of two frames has coefficient
a power of the quotient coordinate. -/
theorem automorphyFrame_mul_automorphyFrame (k l : ℤ) (r t : ℕ) (τ : stabilizerBall Γ z ε) :
    ψ.automorphyFrame k r τ * ψ.automorphyFrame l t τ =
      ψ.automorphyFrame (k + l) ((r + t) % Nat.card (stabilizer Γ z)) τ *
        ψ.quotientCoordinate τ ^ ((r + t) / Nat.card (stabilizer Γ z)) := by
  simpa only [Pi.mul_apply, automorphySection_coe, Pi.one_apply, Pi.pow_apply, id_eq, mul_one]
    using congrFun (ψ.automorphySection_mul_automorphySection k l r t 1 1) τ

variable {k : ℤ} {r : ℕ} {G : ℂ → ℂ}

/-- **The local section with a holomorphic coefficient is holomorphic** on the invariant disc. -/
theorem mdifferentiableOn_automorphySection (hG : DifferentiableOn ℂ G ψ.quotientImage) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (ψ.automorphySection k r G) (ball z ε) := fun τ hτ ↦ by
  let w : ℍ → ℂ := fun τ ↦ ψ.toEquiv (UpperHalfPlane.discCoordinate z τ) ^ Nat.card (stabilizer Γ z)
  have hw : w τ ∈ ψ.quotientImage :=
    (ψ.mem_quotientImage_iff _).mpr ⟨⟨τ, (mem_stabilizerBall Γ z ε).2 (mem_ball.mp hτ)⟩, by
      rw [quotientCoordinate_def, coordinate_def]⟩
  have hGw : MDiffAt (G ∘ w) τ :=
    ((hG _ hw).differentiableAt (ψ.isOpen_quotientImage.mem_nhds hw)).comp_mdifferentiableAt
      ((ψ.mdifferentiableOn_quotientCoordinate τ hτ).mdifferentiableAt (isOpen_ball.mem_nhds hτ))
  exact ((((ψ.mdifferentiableOn_automorphyFrame k r) τ hτ).mdifferentiableAt
    (isOpen_ball.mem_nhds hτ)).mul hGw).mdifferentiableWithinAt

/-- **The transformation law of the local section with coefficient `G`.** If `g ∈ SL(2, ℝ)` fixes
`z`, lifts an element of `Γ` and satisfies `denom g z ^ (2 * r + k) = 1`, then the local section
with any coefficient satisfies the weight-`k` transformation law for `g` on the invariant disc. -/
theorem automorphySection_smul {g : SL(2, ℝ)} (hg : (g : PSL(2, ℝ)) ∈ Γ) (hgz : g • z = z)
    (hk : denom (Matrix.SpecialLinearGroup.mapGL ℝ g) z ^ (2 * r + k) = 1) {τ : ℍ}
    (hτ : τ ∈ ball z ε) :
    ψ.automorphySection k r G (g • τ) =
      denom (Matrix.SpecialLinearGroup.mapGL ℝ g) τ ^ k * ψ.automorphySection k r G τ := by
  let q : stabilizer Γ z :=
    ⟨⟨g, hg⟩, by rw [mem_stabilizer_iff, Subgroup.smul_def, pslMk_smul, hgz]⟩
  obtain ⟨σ, rfl⟩ : ∃ σ : stabilizerBall Γ z ε, (σ : ℍ) = τ :=
    ⟨⟨τ, (mem_stabilizerBall Γ z ε).2 (mem_ball.mp hτ)⟩, rfl⟩
  rw [← coe_smul_stabilizerBall_of_coe_eq q rfl σ, automorphySection_coe, automorphySection_coe,
    ψ.automorphyFrame_smul k r q rfl hk, quotientCoordinate_smul, mul_assoc]

private theorem quotientImage_mem_nhds : ψ.quotientImage ∈ 𝓝 (0 : ℂ) := by
  let c : stabilizerBall Γ z ε := ⟨z, (mem_stabilizerBall Γ z ε).2 (by
    rw [dist_self]
    exact ψ.ε_pos)⟩
  refine ψ.isOpen_quotientImage.mem_nhds ((ψ.mem_quotientImage_iff 0).mpr ⟨c, ?_⟩)
  rw [quotientCoordinate_def, (ψ.coordinate_eq_zero_iff c).mpr rfl, zero_pow Nat.card_pos.ne']

/-- **The coefficient of the local section with coefficient `G` is `G`** on the set of local
quotient-coordinate values, when `r ≤ m` and `G` is continuous at zero. -/
theorem eqOn_automorphyDescent_automorphySection (hr : r ≤ Nat.card (stabilizer Γ z))
    (hG : ContinuousAt G 0) :
    EqOn G (ψ.automorphyDescent k r (ψ.automorphySection k r G)) ψ.quotientImage := by
  have : NeZero (Nat.card (stabilizer Γ z)) := ⟨Nat.card_pos.ne'⟩
  rw [automorphyDescent_def]
  refine eqOn_descendPowTwist_of_pow_mem ψ.quotientImage_mem_nhds hr hG ?_
  intro u hu
  obtain ⟨τ, hτ⟩ := (ψ.mem_quotientImage_iff _).mp hu
  rw [quotientCoordinate_def] at hτ
  obtain ⟨ζ, hζ⟩ := (pow_eq_pow_iff_exists_rootsOfUnity_smul Nat.card_pos.ne').mp hτ.symm
  let q := (stabilizerRotationEquiv Γ z).symm ζ
  have hq : stabilizerRotation Γ z q = ζ := by
    rw [← coe_stabilizerRotationEquiv]
    exact (stabilizerRotationEquiv Γ z).apply_symm_apply ζ
  have hu' : ψ.coordinate (q • τ) = u := by
    rw [coordinate_smul, hq, ← rootsOfUnity.smul_eq_mul]
    exact hζ
  rw [← hu', automorphyUntwist_coordinate, automorphySection_coe, ← mul_assoc,
    zpow_mul_automorphyFrame, quotientCoordinate_def, smul_eq_mul]

/-- The order of the coefficient of a product in the reduced frame is the sum of the orders of
the coefficients plus the integer part of the sum of the exponents divided by the stabilizer
order. The formula includes coefficients vanishing identically near the centre. -/
theorem analyticOrderAt_automorphyDescent_automorphySection_mul_automorphySection
    (k l : ℤ) (r t : ℕ) {H : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (hH : AnalyticAt ℂ H 0) :
    analyticOrderAt (ψ.automorphyDescent (k + l) ((r + t) % Nat.card (stabilizer Γ z))
      (ψ.automorphySection k r G * ψ.automorphySection l t H)) 0 =
        ((r + t) / Nat.card (stabilizer Γ z) : ℕ) +
          (analyticOrderAt G 0 + analyticOrderAt H 0) := by
  have h := (analyticAt_id.pow ((r + t) / Nat.card (stabilizer Γ z))).mul (hG.mul hH)
  have heq := ψ.eqOn_automorphyDescent_automorphySection (k := k + l)
    (Nat.mod_lt (r + t) Nat.card_pos).le h.continuousAt
  rw [automorphySection_mul_automorphySection,
    analyticOrderAt_congr (heq.symm.eventuallyEq_of_mem ψ.quotientImage_mem_nhds),
    analyticOrderAt_mul (analyticAt_id.pow _) (hG.mul hH), analyticOrderAt_pow analyticAt_id,
    analyticOrderAt_id, nsmul_eq_mul, mul_one, analyticOrderAt_mul hG hH]

end LinearizingCoordinate

end Subgroup
