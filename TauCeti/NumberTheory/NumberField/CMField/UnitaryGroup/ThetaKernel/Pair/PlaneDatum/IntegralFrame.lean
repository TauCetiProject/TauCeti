/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair.PlaneDatum
public import TauCeti.NumberTheory.ThetaLift.StandardData.IntegralFrame

/-!
# The plane row datum in two integral frames

Let `D` be a base-adapted isotropic splitting of a framed hermitian space `S′` over `S` along a
line, with adapted frame `P_A = (K_A | I_A | L_A)` and dual frame `Q_A = (K_A^∨; I_A^∨; L_A^∨)`,
let `σ : b ⊕ m′ ≃ n′` be coordinates of `S′`, `y` an integral `b × n` matrix and `π : 𝔸_f → F` a
map reading a set `A` of finite places. Let `P_X = (K | I | L)` be an integral frame of `O^{m′}`
along a line, with core `m`, and `σ_X : b ⊕ m ≃ n` coordinates of `S`.

This file evaluates the plane row datum of `y` at the matrices
`K α K_A^∨ + (K r + I Y) I_A^∨ + (K c₂ + I v + L c₃) L_A^∨`, the points at which the terms along a
line read it: it is a constant `χ⁻¹(u)`, independent of `α, c₂, c₃, r, Y, v`, times
`χ⁻¹(α) χ⁻¹(c₃)`, times the standard row datum of `y` at `Y`, when `r`, `c₂` and `v` are
integral, and `0` otherwise. Here `χ⁻¹` is extended by zero off `O`, so the value also vanishes
unless `α` and `c₃` are units of `O`.

## Main results

* `TauCeti.IsotropicSplitting.exists_planeRowDatum_apply_integralFrame_eq`: the plane row datum in
  two integral frames.

## References

A step of the proof of `New.Exchange.exists_lineTerm_localDatum` in
`src/Lib/SiegelWeil/Tower/LineGaussSums.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean), where it is stated
(`New.Exchange.stdRowDatum_frameAt_lineTermSplitting`) for the frame of one composite splitting
`New.Exchange.lineTermSplitting`; here it is stated for any integral frame `P_X` along a line.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {F : Type*} [CommRing F]
  [TopologicalSpace F] {O : Subring F} {A : Set (HeightOneSpectrum (𝓞 E))} {π : 𝔸ᶠ[E] →+* F}
  {n n' b m m' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype b]
  [DecidableEq b] [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m'] {s : n → ℤˣ}
  {s' : n' → ℤˣ} {S : FramedHermitianSpace E s} {S' : FramedHermitianSpace E s'}
  {D : IsotropicSplitting S'.gram S.gram Unit} (hD : IsBaseAdapted S' S D) (h : ReadsAt O A π)
  (σ : b ⊕ m' ≃ n') (y : Matrix b n O) (χ : MulChar O ℂ) (hχ : IsLocallyConstant χ)

open scoped Classical in
/-- **The plane row datum in two integral frames.** Let `D` split `S′` over `S` along a line, with
adapted frame `P_A = (K_A | I_A | L_A)` and dual frame `Q_A = (K_A^∨; I_A^∨; L_A^∨)`, and let
`P_X = (K | I | L)` be an integral frame of `O^{m′}` along a line, with core `m`. For coordinates
`σ_X : b ⊕ m ≃ n` of `S` there is a unit `u` of `O` such that the plane row datum of `y` at the
matrix `K α K_A^∨ + (K r + I Y) I_A^∨ + (K c₂ + I v + L c₃) L_A^∨` is
`χ⁻¹(u) χ⁻¹(α) χ⁻¹(c₃)` times the standard row datum of `y` at `Y` (both read in the coordinates
`σ_X`) if `r`, `c₂` and `v` are integral, and `0` otherwise. Here `χ⁻¹` is extended by zero off
`O`, so the value also vanishes unless `α` and `c₃` are units of `O`. -/
theorem exists_planeRowDatum_apply_integralFrame_eq (PX : IntegralFrame O m' m Unit)
    (σX : b ⊕ m ≃ n) :
    ∃ u : Oˣ, ∀ (α c₂ c₃ : F) (r : n → F) (Y : Matrix m n F) (v : m → F),
      (planeRowDatum hD h σ y χ hχ : LocallyConstant (m' × n' → F) ℂ)
          (fun q ↦ (PX.K * of (fun _ _ ↦ α) * (adaptedFrame hD h).dualK +
            (PX.K * of (fun _ j ↦ r j) + PX.I * Y) * (adaptedFrame hD h).dualI +
              (PX.K * of (fun _ _ ↦ c₂) + PX.I * of (fun i _ ↦ v i) + PX.L * of (fun _ _ ↦ c₃)) *
                (adaptedFrame hD h).dualL : Matrix m' n' F) q.1 q.2) =
        (χ u)⁻¹ * ((if (∀ j, r j ∈ O) ∧ c₂ ∈ O ∧ ∀ i, v i ∈ O then 1 else 0) *
          O.invExtend χ α * O.invExtend χ c₃ *
            O.standardRowDatum χ (of fun i j ↦ y i (σX j)) (of fun i j ↦ Y i (σX j))) := by
  obtain ⟨u, hu⟩ :=
    O.exists_standardRowDatum_integralFrame_triangular_eq χ (adaptedFrame hD h) PX σ σX y
  -- The plane row datum is the standard row datum of `y I_A^∨`, read in the coordinates `σ`.
  refine ⟨u, fun α c₂ c₃ r Y v ↦ ?_⟩
  rw [planeRowDatum_apply, ← hu α c₂ c₃ r Y v]
  congr 1
  exact Matrix.ext fun i j ↦ Subtype.ext (coe_planeRow_apply hD h σ y i j)

end IsotropicSplitting

end TauCeti
