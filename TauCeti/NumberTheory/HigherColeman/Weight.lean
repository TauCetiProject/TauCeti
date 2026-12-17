/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.Parabolic
import TauCeti.GroupTheory.Coxeter.LongestElement
import TauCeti.LinearAlgebra.RootSystem.Weyl.Chamber

/-!
# The cohomological weight dictionary of higher Coleman theory

Let `G` be a reductive group with a Borel subgroup `B ⊆ P` inside the parabolic subgroup `P` of a
Hodge cocharacter, with Levi subgroup `M` and Weyl group `W_M ⊆ W`, and let `w₀,M` be the longest
element of `W_M`. The strata of the flag variety relevant to higher Hida and Coleman theory are
indexed by Kostant's representatives `^MW`, the minimal elements of the cosets `W_M w`. To an
automorphic vector bundle of `M`-dominant weight `κ` and a stratum `w`, Boxer and Pilloni attach a
weight `ν_w(κ)` of the torus, and conversely; and coherent Serre duality replaces `κ` by a dual
weight `κ^∨`. In the root datum of `G`, with `ρ` the half-sum of the positive roots and `2ρ_nc`
the sum of the roots of the unipotent radical of `P`:

* `ν_w(κ) = -w⁻¹ w₀,M (κ + ρ) - ρ` (`TauCeti.stratumTorusWeight`);
* `κ_w(ν) = -w₀,M w (ν + ρ) - ρ` (`TauCeti.stratumBundleWeight`);
* `κ^∨ = -w₀,M κ - 2ρ_nc` (`TauCeti.serreDualWeight`);
* the strata compatible with `κ` for the two cohomology theories with supports,
  `C_κ⁺ = {w ∈ ^MW | -w⁻¹ w₀,M (κ + ρ) is dominant}` (`TauCeti.plusCompatibleStrata`) and
  `C_κ⁻ = {w ∈ ^MW | w⁻¹ (κ + ρ) is dominant}` (`TauCeti.minusCompatibleStrata`).

The parabolic is encoded by its set `J` of simple roots and `W_M` by the standard parabolic
subgroup `(weylCoxeterSystem P b).parabolic J`; Kostant's representatives `w` of the cosets
`W_M w` are the `w` with `IsMinimalCosetRep J w⁻¹`.

The main results are:

* `ν_w` and `κ_w` are mutually inverse (`TauCeti.stratumTorusWeight_stratumBundleWeight`,
  `TauCeti.stratumBundleWeight_stratumTorusWeight`), and `w ∈ C_κ⁺` exactly when
  `ν_w(κ) + ρ` is dominant (`TauCeti.mem_plusCompatibleStrata_iff_stratumTorusWeight`). For two
  strata, `ν_w(κ) - ν_{w'}(κ) = x - w'⁻¹ w x` with `x = -w⁻¹ w₀,M (κ + ρ)`
  (`TauCeti.stratumTorusWeight_sub_stratumTorusWeight`).
* `κ^∨ + ρ = -w₀,M (κ + ρ)` (`TauCeti.serreDualWeight_add_weylVector`), because `w₀,M` negates
  the positive roots of `M` and permutes the others, so `w₀,M ρ = 2ρ_nc - ρ`
  (`TauCeti.smul_weylVector_eq_twoParabolicWeylVector_sub`). Hence **Serre duality is an
  involution exchanging the two theories**: `(κ^∨)^∨ = κ`
  (`TauCeti.serreDualWeight_serreDualWeight`,
  `TauCeti.serreDualWeight_serreDualWeight_of_forall_length_le`), and `C_{κ^∨}⁺ = C_κ⁻`,
  `C_{κ^∨}⁻ = C_κ⁺`
  (`TauCeti.plusCompatibleStrata_serreDualWeight`,
  `TauCeti.minusCompatibleStrata_serreDualWeight`).
* **A regular `κ + ρ` has at most one compatible stratum** for each theory
  (`TauCeti.plusCompatibleStrata_subsingleton`, `TauCeti.minusCompatibleStrata_subsingleton`),
  since the Weyl group acts freely on regular weights; a singular one may have several.

The formulas are stated on the real (or rational) weight space `M` of the root datum, where `ρ`
lives; on the character lattice they agree with the lattice formulas of Boxer–Pilloni, the
differences `w ρ - ρ` and `2ρ_nc` being sums of roots.

## References

* G. Boxer and V. Pilloni, *Higher Coleman theory*, §§1.1–1.3, §4.1, §5.11 and §6.5.4.
* G. Boxer and V. Pilloni, *Higher Hida theory for Siegel modular forms*, §1.3.
-/

public section

namespace TauCeti

open RootPairing

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [CharZero R] (b : P.Base)

/-! ### The weights of a stratum -/

section Weights

variable [Invertible (2 : R)]

/-- The torus weight `ν_w(κ) = -w⁻¹ w₀,M (κ + ρ) - ρ` attached to a bundle weight `κ` on the
stratum `w`, for `w₀` the longest element of the Levi Weyl group. -/
noncomputable def stratumTorusWeight (w₀ w : P.weylGroup) (κ : M) : M :=
  -((w⁻¹ * w₀) • (κ + weylVector P b)) - weylVector P b

/-- The bundle weight `κ_w(ν) = -w₀,M w (ν + ρ) - ρ` attached to a torus weight `ν` on the
stratum `w`, for `w₀` the longest element of the Levi Weyl group. -/
noncomputable def stratumBundleWeight (w₀ w : P.weylGroup) (ν : M) : M :=
  -((w₀ * w) • (ν + weylVector P b)) - weylVector P b

variable {P b} {w₀ w : P.weylGroup}

lemma stratumTorusWeight_def (κ : M) :
    stratumTorusWeight P b w₀ w κ = -((w⁻¹ * w₀) • (κ + weylVector P b)) - weylVector P b :=
  (rfl)

lemma stratumBundleWeight_def (ν : M) :
    stratumBundleWeight P b w₀ w ν = -((w₀ * w) • (ν + weylVector P b)) - weylVector P b :=
  (rfl)

/-- The `ρ`-shift of `ν_w(κ)` is `-w⁻¹ w₀,M (κ + ρ)`. -/
@[simp]
theorem stratumTorusWeight_add_weylVector (κ : M) :
    stratumTorusWeight P b w₀ w κ + weylVector P b = -((w⁻¹ * w₀) • (κ + weylVector P b)) := by
  rw [stratumTorusWeight_def, sub_add_cancel]

/-- **The difference of the torus weights of two strata** is `x - w'⁻¹ w x` for
`x = -w⁻¹ w₀,M (κ + ρ)`, the `ρ`-shift of `ν_w(κ)`. -/
theorem stratumTorusWeight_sub_stratumTorusWeight (w' : P.weylGroup) (κ : M) :
    stratumTorusWeight P b w₀ w κ - stratumTorusWeight P b w₀ w' κ =
      -((w⁻¹ * w₀) • (κ + weylVector P b)) -
        (w'⁻¹ * w) • -((w⁻¹ * w₀) • (κ + weylVector P b)) := by
  rw [← add_sub_add_right_eq_sub _ _ (weylVector P b), stratumTorusWeight_add_weylVector,
    stratumTorusWeight_add_weylVector, smul_neg, smul_smul, mul_assoc, mul_inv_cancel_left]

/-- The `ρ`-shift of `κ_w(ν)` is `-w₀,M w (ν + ρ)`. -/
@[simp]
theorem stratumBundleWeight_add_weylVector (ν : M) :
    stratumBundleWeight P b w₀ w ν + weylVector P b = -((w₀ * w) • (ν + weylVector P b)) := by
  rw [stratumBundleWeight_def, sub_add_cancel]

/-- **`ν_w` inverts `κ_w`**, for an involution `w₀`. -/
@[simp]
theorem stratumTorusWeight_stratumBundleWeight (h₀ : w₀ * w₀ = 1) (ν : M) :
    stratumTorusWeight P b w₀ w (stratumBundleWeight P b w₀ w ν) = ν := by
  have h₀' (v : P.weylGroup) : w₀ * (w₀ * v) = v := by rw [← mul_assoc, h₀, one_mul]
  simp [stratumTorusWeight_def, smul_smul, mul_assoc, h₀']

/-- **`κ_w` inverts `ν_w`**, for an involution `w₀`. -/
@[simp]
theorem stratumBundleWeight_stratumTorusWeight (h₀ : w₀ * w₀ = 1) (κ : M) :
    stratumBundleWeight P b w₀ w (stratumTorusWeight P b w₀ w κ) = κ := by
  simp [stratumBundleWeight_def, smul_smul, ← mul_assoc, h₀]

end Weights

/-! ### Serre duality -/

section SerreDual

variable (J : Set b.support)

/-- The **Serre dual weight** `κ^∨ = -w₀,M κ - 2ρ_nc` of a bundle weight `κ`, for `w₀` the longest
element of the Weyl group of the Levi subgroup of `J`. On a Shimura variety with Hodge parabolic
`P_J`, whose canonical bundle has weight `-2ρ_nc`, coherent Serre duality pairs the cohomology of
the automorphic bundle of weight `κ` with that of weight `κ^∨`. -/
noncomputable def serreDualWeight (w₀ : P.weylGroup) (κ : M) : M :=
  -(w₀ • κ) - twoParabolicWeylVector P b J

variable {P b J} {w₀ : P.weylGroup}

lemma serreDualWeight_def (κ : M) :
    serreDualWeight P b J w₀ κ = -(w₀ • κ) - twoParabolicWeylVector P b J :=
  (rfl)

variable [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- **Serre duality is an involution**: `(κ^∨)^∨ = κ`. -/
@[simp]
theorem serreDualWeight_serreDualWeight (hw₀ : w₀ ∈ (weylCoxeterSystem P b).parabolic J)
    (h₀ : w₀ * w₀ = 1) (κ : M) :
    serreDualWeight P b J w₀ (serreDualWeight P b J w₀ κ) = κ := by
  simp [serreDualWeight_def, smul_sub, smul_smul, h₀, smul_twoParabolicWeylVector P b J hw₀]

variable (hw₀ : w₀ ∈ (weylCoxeterSystem P b).parabolic J)
  (hmax : ∀ v ∈ (weylCoxeterSystem P b).parabolic J,
    (weylCoxeterSystem P b).length v ≤ (weylCoxeterSystem P b).length w₀)

include hw₀ hmax in
/-- **Serre duality is an involution** when `w₀` is the longest element of the Levi Weyl group
`W_M`: `(κ^∨)^∨ = κ`. -/
theorem serreDualWeight_serreDualWeight_of_forall_length_le (κ : M) :
    serreDualWeight P b J w₀ (serreDualWeight P b J w₀ κ) = κ :=
  serreDualWeight_serreDualWeight hw₀
    ((weylCoxeterSystem P b).mul_self_of_forall_length_le hw₀ hmax) κ

variable [Invertible (2 : R)]

include hw₀ hmax in
/-- **The `ρ`-shift of the Serre dual weight** is `κ^∨ + ρ = -w₀,M (κ + ρ)`. -/
theorem serreDualWeight_add_weylVector (κ : M) :
    serreDualWeight P b J w₀ κ + weylVector P b = -(w₀ • (κ + weylVector P b)) := by
  rw [serreDualWeight_def, smul_add, smul_weylVector_eq_twoParabolicWeylVector_sub hw₀ hmax]
  abel

include hw₀ hmax in
/-- The torus weight of the Serre dual weight on a stratum `w` is `w⁻¹ (κ + ρ) - ρ`. -/
theorem stratumTorusWeight_serreDualWeight (w : P.weylGroup) (κ : M) :
    stratumTorusWeight P b w₀ w (serreDualWeight P b J w₀ κ) =
      w⁻¹ • (κ + weylVector P b) - weylVector P b := by
  rw [stratumTorusWeight_def, serreDualWeight_add_weylVector hw₀ hmax, smul_neg, neg_neg,
    smul_smul, (weylCoxeterSystem P b).mul_mul_cancel_right_of_forall_length_le hw₀ hmax]

end SerreDual

/-! ### Compatible strata -/

section Compatible

variable [Invertible (2 : R)] [LinearOrder R] [IsStrictOrderedRing R] [P.IsCrystallographic]
  [P.IsReduced] (J : Set b.support)

/-- The strata `C_κ⁺ = {w ∈ ^MW | -w⁻¹ w₀,M (κ + ρ) is dominant}` **compatible with `κ`** for
cohomology with the `+` supports, where `^MW` is the set of minimal representatives `w` of the
cosets `W_M w` of the Weyl group of the Levi subgroup of `J`. -/
def plusCompatibleStrata (w₀ : P.weylGroup) (κ : M) : Set P.weylGroup :=
  {w | (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ ∧
    -((w⁻¹ * w₀) • (κ + weylVector P b)) ∈ dominantChamber P b}

/-- The strata `C_κ⁻ = {w ∈ ^MW | w⁻¹ (κ + ρ) is dominant}` **compatible with `κ`** for cohomology
with the `-` supports, where `^MW` is the set of minimal representatives `w` of the cosets `W_M w`
of the Weyl group of the Levi subgroup of `J`. -/
def minusCompatibleStrata (κ : M) : Set P.weylGroup :=
  {w | (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ ∧
    w⁻¹ • (κ + weylVector P b) ∈ dominantChamber P b}

variable {P b J} {w₀ w : P.weylGroup} {κ : M}

@[simp]
lemma mem_plusCompatibleStrata :
    w ∈ plusCompatibleStrata P b J w₀ κ ↔ (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ ∧
      -((w⁻¹ * w₀) • (κ + weylVector P b)) ∈ dominantChamber P b :=
  Iff.rfl

@[simp]
lemma mem_minusCompatibleStrata :
    w ∈ minusCompatibleStrata P b J κ ↔ (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ ∧
      w⁻¹ • (κ + weylVector P b) ∈ dominantChamber P b :=
  Iff.rfl

/-- **The compatibility test reads off the torus weight**: `w ∈ C_κ⁺` exactly when `w ∈ ^MW` and
`ν_w(κ) + ρ` is dominant. -/
theorem mem_plusCompatibleStrata_iff_stratumTorusWeight :
    w ∈ plusCompatibleStrata P b J w₀ κ ↔ (weylCoxeterSystem P b).IsMinimalCosetRep J w⁻¹ ∧
      stratumTorusWeight P b w₀ w κ + weylVector P b ∈ dominantChamber P b := by
  rw [stratumTorusWeight_add_weylVector, mem_plusCompatibleStrata]

/-- **A regular `κ + ρ` has at most one stratum compatible with `κ` for the `-` supports.** -/
theorem minusCompatibleStrata_subsingleton [P.flip.IsReduced]
    (hκ : IsRegularWeight P (κ + weylVector P b)) :
    (minusCompatibleStrata P b J κ).Subsingleton := fun _ hw _ hw' ↦
  inv_injective (eq_of_smul_mem_dominantChamber_of_isRegularWeight P b hκ hw.2 hw'.2)

/-- **A regular `κ + ρ` has at most one stratum compatible with `κ` for the `+` supports.** -/
theorem plusCompatibleStrata_subsingleton [P.flip.IsReduced]
    (hκ : IsRegularWeight P (κ + weylVector P b)) :
    (plusCompatibleStrata P b J w₀ κ).Subsingleton := by
  intro w hw w' hw'
  have hreg : IsRegularWeight P (-(w₀ • (κ + weylVector P b))) := by
    rwa [isRegularWeight_neg, isRegularWeight_smul]
  rw [mem_plusCompatibleStrata, mul_smul, ← smul_neg] at hw hw'
  exact inv_injective (eq_of_smul_mem_dominantChamber_of_isRegularWeight P b hreg hw.2 hw'.2)

variable (hw₀ : w₀ ∈ (weylCoxeterSystem P b).parabolic J)
  (hmax : ∀ v ∈ (weylCoxeterSystem P b).parabolic J,
    (weylCoxeterSystem P b).length v ≤ (weylCoxeterSystem P b).length w₀)

include hw₀ hmax in
/-- **Serre duality exchanges the two theories**: the strata compatible with `κ^∨` for the `+`
supports are those compatible with `κ` for the `-` supports. -/
theorem plusCompatibleStrata_serreDualWeight (κ : M) :
    plusCompatibleStrata P b J w₀ (serreDualWeight P b J w₀ κ) = minusCompatibleStrata P b J κ := by
  ext w
  simp [serreDualWeight_add_weylVector hw₀ hmax, smul_smul, mul_assoc,
    (weylCoxeterSystem P b).mul_self_of_forall_length_le hw₀ hmax]

include hw₀ hmax in
/-- **Serre duality exchanges the two theories**: the strata compatible with `κ^∨` for the `-`
supports are those compatible with `κ` for the `+` supports. -/
theorem minusCompatibleStrata_serreDualWeight (κ : M) :
    minusCompatibleStrata P b J (serreDualWeight P b J w₀ κ) = plusCompatibleStrata P b J w₀ κ := by
  ext w
  rw [mem_plusCompatibleStrata, mem_minusCompatibleStrata,
    serreDualWeight_add_weylVector hw₀ hmax, smul_neg, smul_smul]

end Compatible

end TauCeti
