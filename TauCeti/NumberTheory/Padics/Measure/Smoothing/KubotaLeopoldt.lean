/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Measure.CompletedGroupAlgebra.Basic
public import TauCeti.NumberTheory.Padics.Measure.Smoothing.ZetaPseudomeasure
public import TauCeti.RingTheory.Idempotents.SquareRootOne

/-!
# Comparison results for the Kubota–Leopoldt zeta pseudomeasure

We transport the clearing equation for `AbstractMeasure.kubotaLeopoldtPseudomeasure` to the
completed group algebra. The reflection identity gives invariance under the plus projector
when 2 is invertible, and scalar odd-character vanishing specializes to integral characters
at every prime.
-/

public noncomputable section

open scoped AbstractMeasure
open AbstractMeasure PadicInt

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

/-- Over `ℤ_p` with 2 invertible, the plus projector `(1 + δ₋₁) / 2` fixes the zeta
pseudomeasure. -/
@[simp]
theorem halfOneAdd_dirac_neg_one_smul_kubotaLeopoldtPseudomeasure [Invertible (2 : ℤ_[p])] :
    halfOneAdd ℤ_[p] (dirac ℤ_[p] (-1 : ℤ_[p]ˣ)) • kubotaLeopoldtPseudomeasure p =
      kubotaLeopoldtPseudomeasure p :=
  (halfOneAdd_smul_eq_self_iff ℤ_[p] (ω := dirac ℤ_[p] (-1 : ℤ_[p]ˣ))
    (m := kubotaLeopoldtPseudomeasure p)).mpr dirac_neg_one_smul_kubotaLeopoldtPseudomeasure

local notation "Λ" => completedGroupAlgebra ℤ_[p] ℤ_[p]ˣ

/-- Under the canonical identification with the completed group algebra, clearing the zeta
pseudomeasure by `[u] - 1` gives the completed group algebra image of the intrinsic numerator. -/
theorem _root_.Units.completedGroupAlgebra_mul_kubotaLeopoldtPseudomeasure (u : ℤ_[p]ˣ) :
    let f : Λ →+* FractionRing Λ := algebraMap Λ (FractionRing Λ)
    let e : FractionRing D(ℤ_[p]ˣ, ℤ_[p]) ≃+* FractionRing Λ :=
      IsFractionRing.ringEquivOfRingEquiv (A := D(ℤ_[p]ˣ, ℤ_[p])) (B := Λ)
        (K := FractionRing D(ℤ_[p]ˣ, ℤ_[p])) (L := FractionRing Λ)
        (completedGroupAlgebraEquiv (Γ := ℤ_[p]ˣ) (p := p)).toRingEquiv
    f (completedGroupAlgebra.of ℤ_[p] ℤ_[p]ˣ u - 1) * e (kubotaLeopoldtPseudomeasure p) =
      f (toCompletedGroupAlgebra u.padicIntrinsicNumerator) := by
  intro f e
  simpa only [e, f, map_mul, IsFractionRing.ringEquivOfRingEquiv_algebraMap, map_sub, map_one,
    AlgEquiv.coe_toRingEquiv, completedGroupAlgebraEquiv_apply, toCompletedGroupAlgebra_dirac] using
    congrArg e (algebraMap_dirac_sub_one_mul_kubotaLeopoldtPseudomeasure u)

/-- The zeta pseudomeasure vanishes at odd integral-valued characters, also at the prime 2. -/
theorem unitCharacterEval_kubotaLeopoldtPseudomeasure_eq_zero_of_odd
    {κ : ℤ_[p]ˣ →ₜ* ℤ_[p]} (hκ : κ ≠ 1) (hodd : κ (-1) = -1) :
    κ.unitCharacterEval hκ (kubotaLeopoldtPseudomeasure p) = 0 := by
  let coeHom : ℤ_[p] →ₜ* ℚ_[p] :=
    ⟨PadicInt.Coe.ringHom.toMonoidHom, PadicInt.isEmbedding_coe_ringHom.continuous⟩
  let χ := coeHom.comp κ
  have hodd' : χ (-1) ≠ 1 := by
    change ((κ (-1) : ℤ_[p]) : ℚ_[p]) ≠ 1
    norm_num [hodd]
  have hχ : χ ≠ 1 := fun h => hodd' (by simp [h])
  rw [← χ.extendedPseudoCharacterEval_eq_unitCharacterEval κ hχ hκ (fun _ => rfl)]
  exact χ.extendedPseudoCharacterEval_kubotaLeopoldtPseudomeasure_eq_zero _ _ hχ hodd'

end TauCeti
