/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Matrix.NegTranspose
public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.Highest
public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.PlaceProduct
public import TauCeti.RepresentationTheory.DiscreteSeries.HighestVectorExtension
public import TauCeti.RepresentationTheory.DiscreteSeries.JointHarmonic.Basic

/-!
# Holomorphic coefficients of highest vectors of a unitary dual pair

Let `R`, `C` be finite types, `ε'` a sign vector on `C`, and let `U(1_R) × U(ε')` act on the Fock
space of `R × C` by the determinant-twisted Weil action (`TauCeti.Fock.pairWeil`). This file proves
that products of polynomials which are highest for the columns and killed by the Laplacians of the
columns have holomorphic matrix coefficients on `U(ε')`.

* The action of the column group `U(ε')` on polynomial vectors has as derivative the `𝔤𝔩_C`-module
  `TauCeti.Fock.pairColHom` on polynomials, `Z ↦ -fockColHom Zᵀ + (γ' + |R| / 2) tr Z`. This holds
  for every sign vector on the rows.
* Let `o` be a positive-first order of `C`. For definite rows, the matrix unit `E c d` of a positive
  column `c` and a negative column `d` acts through `TauCeti.fockColHom` of `E d c`, which has no
  degree-raising part, so it is a Laplacian. Hence a polynomial that is `K`-highest for the columns
  and killed by these Laplacians is killed by every `E c d` with `o c < o d`, not only by the
  compact ones.
* By `TauCeti.DiscreteSeries.isHolOfWeight_coeffMap`, the coefficients of external products of such
  vectors extend holomorphically and transform by the weight under the triangular group.

## Main definitions

* `TauCeti.Fock.pairColHom`: the action of `𝔤𝔩_C` on polynomials derived from the column action.

## Main results

* `TauCeti.Fock.isDerivedAction_pairWeil_right`: it is the derivative of the column action.
* `TauCeti.Fock.isKHighest_pairColHom`: highest vectors for all of `U(ε')`, for definite rows.
* `TauCeti.Fock.isHolOfWeight_piPairWeil_right`: the coefficients of products over a finite set of
  places are holomorphic, with an explicit weight.
* `TauCeti.Fock.isHolOfWeight_piPairWeil_right_of_isJointHarmonic`: the case of joint harmonics,
  whose weight is given by the lowest `K`-type.

## References

* M. Kashiwara and M. Vergne, *On the Segal–Shale–Weil representations and harmonic
  polynomials*, Invent. Math. 44 (1978), 1--47.

## Attribution

Adapted from `New.Rows.prod_mem_holomorphicData` and the private lemma
`isKHighest_swap_oscRows_of_isJointHighest` before it, in
`src/Lib/Weil/DualPair/HolomorphicData.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). There the
polynomials are joint highest vectors of both groups; here only the conditions on the columns are
assumed, and the finite set of places is any finite type.
-/

public section
noncomputable section

open Matrix MvPolynomial TauCeti.DiscreteSeries

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.Fock

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

/-- The action of `𝔤𝔩_C` on polynomials derived from the action `TauCeti.Fock.pairWeil` of the
column group: `Z` acts by `-fockColHom Zᵀ + (γ' + |R| / 2) tr Z`. The column group acts by
`x ↦ x g⁻¹`, hence the negative transpose. -/
def pairColHom (ε : R → ℤˣ) (ε' : C → ℤˣ) (γ' : ℤ) :
    Matrix C C ℂ →ₗ⁅ℂ⁆ Module.End ℂ (MvPolynomial (R × C) ℂ) :=
  glTraceTwistHom ((fockColHom ℂ (fun r ↦ decide (ε r = 1)) (fun c ↦ decide (ε' c = 1))).comp
    (negTransposeLieEquiv C ℂ ℂ).toLieHom) (γ' + Fintype.card R / 2)

variable {ε : R → ℤˣ} {ε' : C → ℤˣ}

/-- The formula for the derived column action. -/
theorem pairColHom_apply (γ' : ℤ) (Z : Matrix C C ℂ) (P : MvPolynomial (R × C) ℂ) :
    pairColHom ε ε' γ' Z P =
      -fockColHom ℂ (fun r ↦ decide (ε r = 1)) (fun c ↦ decide (ε' c = 1)) Zᵀ P +
        (((γ' : ℂ) + Fintype.card R / 2) * Z.trace) • P := by
  simp [pairColHom, glTraceTwistHom_apply]

/-- **The derivative of the column action** of `U(ε')` on polynomial vectors is
`TauCeti.Fock.pairColHom`. -/
theorem isDerivedAction_pairWeil_right (γ γ' : ℤ) :
    IsDerivedAction ((pairWeil ε ε' γ γ').comp (MonoidHom.inr _ _))
      (polyVector (pairSigns ε ε')) (pairColHom ε ε' γ') := by
  refine isDerivedAction_iff.2 fun Z P ↦ ?_
  have hg : HasDerivAt (fun t : ℝ ↦ ((expU (t • Z) : GL C ℂ) : Matrix C C ℂ)) Z 0 := by
    simpa using hasDerivAt_const_mul_expU_smul_const Z 1 0
  simpa [pairColHom_apply] using
    hasDerivAt_pairWeil_right_polyVector_fockColHom (ε := ε) γ γ' (by simp) hg P

/-- **Highest vectors of the column group.** Let the rows be definite and let `o` be a
positive-first order of the columns. Let `P` be `K`-highest of weight `ν` for the columns, in the
order of some `m` that is increasing in `o` on the columns of each sign, and killed by the
Laplacians `fockColLower c d` for `c` negative and `d` positive. Then `P` is a highest vector, for
the order `-o` and a single block, of the derived column action, of weight `γ' + |R| / 2 - ν`. -/
theorem isKHighest_pairColHom {o m : C → ℤ} (ho : IsPosFirstOrder ε' o)
    (hm : ∀ c d, ε' c = ε' d → o c < o d → m c < m d) (γ' : ℤ) {ν : C → ℂ}
    {P : MvPolynomial (R × C) ℂ}
    (hP : IsKHighest (fockColHom ℂ (fun _ : R ↦ true) fun c ↦ decide (ε' c = 1))
      (fun c ↦ decide (ε' c = 1)) m ν P)
    (hlow : ∀ c d, ε' c = -1 → ε' d = 1 →
      fockColLower ℂ (fun _ : R ↦ true) (fun c ↦ decide (ε' c = 1)) c d P = 0) :
    IsKHighest (pairColHom (1 : R → ℤˣ) ε' γ') (fun _ ↦ true) (-o)
      (fun c ↦ γ' + Fintype.card R / 2 - ν c) P := by
  refine isKHighest_iff.2 ⟨fun c ↦ ?_, fun c d _ hcd ↦ ?_⟩
  · simp only [pairColHom_apply, Pi.one_apply, decide_true, transpose_single,
      hP.map_single_self_apply, trace_single_eq_same]
    module
  have hlt : o c < o d := neg_lt_neg_iff.1 hcd
  have hne : c ≠ d := ne_of_apply_ne o hlt.ne
  suffices h : fockColHom ℂ (fun _ : R ↦ true) (fun c ↦ decide (ε' c = 1)) (single d c 1) P = 0 by
    simp [pairColHom_apply, trace_single_eq_of_ne _ _ _ hne, h]
  by_cases hs : ε' c = ε' d
  · exact hP.map_single_apply_eq_zero (by simp [hs]) (hm c d hs hlt)
  -- The positive columns come first, so `c` is positive and `d` negative.
  obtain ⟨hc, hd⟩ : ε' c = 1 ∧ ε' d = -1 := by
    rcases Int.units_eq_one_or (ε' c) with hc | hc <;>
      rcases Int.units_eq_one_or (ε' d) with hd | hd
    · exact absurd (hc.trans hd.symm) hs
    · exact ⟨hc, hd⟩
    · exact absurd ((isPosFirstOrder_iff.1 ho).2 d c hd hc) hlt.asymm
    · exact absurd (hc.trans hd.symm) hs
  rw [fockColHom_single_of_ne (by simp [hc, hd]), hlow d c hd hc]
  simp [fockColRaise_def, hd]

/-- **Products of highest vectors have holomorphic coefficients.** Let the rows be definite and let
`o` be a positive-first order of the columns. At each place `τ` of a finite type `T` let `P τ` be
`K`-highest of weight `ν τ` for the columns, in the order of some `m τ` that is increasing in `o` on
the columns of each sign, and killed by the Laplacians of a negative and a positive column. Then
for the vector `v` of the product of the `P τ`, in disjoint sets of variables, and every bounded
linear form `ℓ`, the function `x ↦ ℓ(ω(1, x) v)` on `U(ε')^T` is holomorphic of weight
`u τ c = γ' τ + |R| / 2 - ν τ c`. -/
theorem isHolOfWeight_piPairWeil_right {T : Type*} [Fintype T] [DecidableEq T] {γ γ' : T → ℤ}
    {o : C → ℤ} (ho : IsPosFirstOrder ε' o) {m : T → C → ℤ}
    (hm : ∀ τ c d, ε' c = ε' d → o c < o d → m τ c < m τ d) {ν : T → C → ℂ} {u : T → C → ℤ}
    (hu : ∀ τ c, (u τ c : ℂ) = γ' τ + Fintype.card R / 2 - ν τ c)
    {P : T → MvPolynomial (R × C) ℂ}
    (hP : ∀ τ, IsKHighest (fockColHom ℂ (fun _ : R ↦ true) fun c ↦ decide (ε' c = 1))
      (fun c ↦ decide (ε' c = 1)) (m τ) (ν τ) (P τ))
    (hlow : ∀ τ c d, ε' c = -1 → ε' d = 1 →
      fockColLower ℂ (fun _ : R ↦ true) (fun c ↦ decide (ε' c = 1)) c d (P τ) = 0)
    (ℓ : FockSpace (blockSign T (pairSigns (1 : R → ℤˣ) ε')) →L[ℂ] ℂ) :
    IsHolOfWeight ε' o u fun x : T → unitaryGroup ε' ↦
      ℓ (piPairWeil (1 : R → ℤˣ) ε' T γ γ' (1, x)
        (polyVector _ (∏ τ, rename (fun i ↦ (τ, i)) (P τ)))) := by
  simp only [← piTensor_polyVector, piPairWeil_piTensor]
  refine isHolOfWeight_coeffMap (ρ := fun τ ↦ pairColHom (1 : R → ℤˣ) ε' (γ' τ)) (x := P)
    (c := fun τ g ↦ ContinuousLinearMap.toLinearMap
      ((pairWeil (1 : R → ℤˣ) ε' (γ τ) (γ' τ)).comp (MonoidHom.inr _ _) g) ∘ₗ
        polyVector (pairSigns (1 : R → ℤˣ) ε'))
    (isPosFirstOrder_iff.1 ho).1 (fun τ ↦ ?_) (fun τ ↦ ?_) (fun τ Q ↦ ?_)
    (ℓ.compContinuousMultilinearMap (piTensor _ T))
  · simpa [hu] using isKHighest_pairColHom ho (hm τ) (γ' τ) (hP τ) (hlow τ)
  · simpa using (isDerivedAction_pairWeil_right (ε := (1 : R → ℤˣ)) (γ τ) (γ' τ)).isCoeffMap
      (.id ℂ _)
  · exact (continuous_pairWeil (ε := (1 : R → ℤˣ)) (ε' := ε') (γ τ) (γ' τ)).comp
      (f := fun g ↦ ((1, g), polyVector _ Q)) (by fun_prop)

/-- **Products of joint harmonics have holomorphic coefficients**: the case of
`TauCeti.Fock.isHolOfWeight_piPairWeil_right` where each `P τ` is a joint harmonic
(`TauCeti.IsJointHarmonic`) for the column parameter `m τ` and the column shift `κ' τ`. The weight
is `γ' τ + κ' τ - Λ(m τ)`, with `Λ` the lowest `K`-type. -/
theorem isHolOfWeight_piPairWeil_right_of_isJointHarmonic {T : Type*} [Fintype T] [DecidableEq T]
    {γ γ' κ κ' : T → ℤ} {o : C → ℤ} (ho : IsPosFirstOrder ε' o) {l : T → R → ℤ} {m : T → C → ℤ}
    (hm : ∀ τ c d, ε' c = ε' d → o c < o d → m τ c < m τ d) {P : T → MvPolynomial (R × C) ℂ}
    (hP : ∀ τ, IsJointHarmonic ℂ (fun _ : R ↦ true) (fun c ↦ decide (ε' c = 1)) (κ τ) (κ' τ)
      (l τ) (m τ) (P τ))
    (ℓ : FockSpace (blockSign T (pairSigns (1 : R → ℤˣ) ε')) →L[ℂ] ℂ) :
    IsHolOfWeight ε' o
      (fun τ c ↦ γ' τ + κ' τ - lowestKType (fun c ↦ decide (ε' c = 1)) (m τ) c)
      (fun x : T → unitaryGroup ε' ↦ ℓ (piPairWeil (1 : R → ℤˣ) ε' T γ γ' (1, x)
        (polyVector _ (∏ τ, rename (fun i ↦ (τ, i)) (P τ))))) :=
  isHolOfWeight_piPairWeil_right ho hm (fun τ c ↦ by push_cast; ring)
    (fun τ ↦ (hP τ).isKHighest_fockColHom)
    (fun τ c d hc hd ↦ (hP τ).isColTermwiseHarmonic.fockColLower_eq_zero _ (by simp [hc, hd])) ℓ

end TauCeti.Fock
