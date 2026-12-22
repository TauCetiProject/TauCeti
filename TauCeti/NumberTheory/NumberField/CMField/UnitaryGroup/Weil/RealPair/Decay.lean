/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Decay
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.RealPair

/-!
# Decay of the Fock coefficients of the real Weil action of a pair

For a polynomial `P` on `ℂ^{Φ × n′ × n}` homogeneous of degree `d` under real scalings, with Fock
vector `v_P`, the Heisenberg coefficients of `v_P` against its image under the real Weil action
`Ω(x, y)` of a pair decay: `‖Y‖^{2N} |⟨v_P, ϱ(Y) Ω(x, y) v_P⟩|` is at most
`(4(A + N))^N ‖σ‖^{#(Φ × n′ × n) + 2N} ⟨v_P, v_P⟩` for `A ≥ d + #(Φ × n′ × n)`, where `σ` is the
unitary of `z ↦ y_w z x_w⁻¹`
(`TauCeti.norm_toLp_pow_mul_norm_innerSL_heisenbergRep_realPairWeil_le`). This is main's decay of
Fock coefficients under the Weil representation
(`TauCeti.Fock.norm_toLp_pow_mul_norm_innerSL_heisenbergRep_weilRep_le`), the character of the
pair having modulus `1`.

## Attribution

Adapted from the use of `New.Fock.norm_fockInner_realHeisenbergOp_le` in the proof of
`New.Rows.norm_mean_theta_sub_fockInner_le` in
`src/New/OneLift/ComparisonOperator/ThetaKernelEstimates.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`,
Apache 2.0; it descends from https://github.com/lsernau/grh-lean).
-/

public noncomputable section

open NumberField Matrix TauCeti.Fock
open scoped Matrix.Norms.L2Operator

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {Φ : CMType E} {s : n → ℤˣ} {s' : n' → ℤˣ} {γ γ' : InfinitePlace E → ℤ}

/-- **Decay of the Fock coefficients of the real Weil action of a pair**: for `P` homogeneous of
degree `d`, `A ≥ d + #(Φ × n′ × n)` and any `N`, `‖Y‖^{2N} |⟨v_P, ϱ(Y) Ω(x, y) v_P⟩|` is at most
`(4(A + N))^N ‖σ‖^{#(Φ × n′ × n) + 2N} ⟨v_P, v_P⟩`, where `σ` is the unitary of
`z ↦ y_w z x_w⁻¹`. -/
theorem norm_toLp_pow_mul_norm_innerSL_heisenbergRep_realPairWeil_le
    {P : MvPolynomial (InfinitePlace E × n' × n) ℂ} {d : ℕ} (hP : P.IsHomogeneous d)
    (x : infiniteAdelicUnitaryGroup E s) (y : infiniteAdelicUnitaryGroup E s')
    (Y : InfinitePlace E × n' × n → ℂ) {A : ℕ}
    (hA : d + Fintype.card (InfinitePlace E × n' × n) ≤ A) (N : ℕ) :
    ‖WithLp.toLp 2 Y‖ ^ (2 * N) *
        ‖ReproducingModel.innerSL (polyVector (blockSign (InfinitePlace E) (pairSigns s' s)) P)
          (ReproducingModel.heisenbergRep Y (realPairWeil Φ s s' γ γ' (x, y)
            (polyVector (blockSign (InfinitePlace E) (pairSigns s' s)) P)))‖ ≤
      (4 * (A + N)) ^ N * ‖((piPairHom s' s (InfinitePlace E)
          (fun w ↦ fockUnitaryAt Φ w s' y, fun w ↦ fockUnitaryAt Φ w s x) :
            GL (InfinitePlace E × n' × n) ℂ) :
              Matrix (InfinitePlace E × n' × n) (InfinitePlace E × n' × n) ℂ)‖ ^
          (Fintype.card (InfinitePlace E × n' × n) + 2 * N) *
        (ReproducingModel.innerSL (polyVector (blockSign (InfinitePlace E) (pairSigns s' s)) P)
          (polyVector (blockSign (InfinitePlace E) (pairSigns s' s)) P)).re := by
  have hc : ‖(piPairCharacter s' s (InfinitePlace E) γ (-γ')
      (fun w ↦ fockUnitaryAt Φ w s' y, fun w ↦ fockUnitaryAt Φ w s x) : ℂ)‖ = 1 := by
    simp [piPairCharacter_apply]
  rw [realPairWeil_apply, piPairWeil_def, _root_.smul_apply, map_smul,
    map_smul, norm_smul, hc, one_mul]
  exact norm_toLp_pow_mul_norm_innerSL_heisenbergRep_weilRep_le hP _ Y hA N

end TauCeti
