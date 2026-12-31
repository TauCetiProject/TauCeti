/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.Parabolic
import TauCeti.GroupTheory.Coxeter.LongestElement
import TauCeti.LinearAlgebra.RootSystem.Weyl.Chamber
import TauCeti.LinearAlgebra.RootSystem.Weyl.ParabolicQuotient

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
* **The Kostant involution `w ↦ w₀,M w w₀` exchanges the two theories at a fixed weight**, for `w₀`
  the longest element of `W`: `w₀,M w w₀ ∈ C_κ⁺` exactly when `w ∈ C_κ⁻`
  (`TauCeti.mul_mul_longestElement_mem_plusCompatibleStrata_iff`). It sends `ℓ(w)` to
  `d - ℓ(w)` (`TauCeti.length_mul_mul_longestElement_add_length`), where `d = |Φ_u|` is the
  dimension of the flag variety `G / P`, so for a regular
  `κ + ρ` the compatible strata `w⁺ ∈ C_κ⁺` and `w⁻ ∈ C_κ⁻` have `ℓ(w⁺) + ℓ(w⁻) = d`
  (`TauCeti.length_add_length_eq_ncard_unipotentRoots`): the degree `ℓ⁺(w⁺) = ℓ(w⁺)` of the `+`
  theory equals the degree `ℓ⁻(w⁻) = d - ℓ(w⁻)` of the `-` theory.
* **Compatible strata exist** when `κ + ρ` is strictly dominant for `M`, in particular when `κ` is
  `M`-dominant: then the minimality condition in `C_κ^±` is automatic
  (`TauCeti.mem_minusCompatibleStrata_iff_of_forall_coroot'_pos`,
  `TauCeti.mem_plusCompatibleStrata_iff_of_forall_coroot'_pos`), and moving `κ + ρ` into the
  dominant chamber produces a compatible stratum (`TauCeti.minusCompatibleStrata_nonempty`,
  `TauCeti.plusCompatibleStrata_nonempty`). If moreover `κ + ρ` is regular, there is exactly one
  (`TauCeti.exists_minusCompatibleStrata_eq_singleton`,
  `TauCeti.exists_plusCompatibleStrata_eq_singleton`).
* **Twisting by a character of `G`**, a weight `η` killed by every coroot and so fixed by the Weyl
  group, gives `ν_w(κ + η) = ν_w(κ) - η`, `κ_w(ν + η) = κ_w(ν) - η` and `(κ + η)^∨ = κ^∨ - η`
  (`TauCeti.stratumTorusWeight_add_of_mem_corootKer`,
  `TauCeti.stratumBundleWeight_add_of_mem_corootKer`,
  `TauCeti.serreDualWeight_add_of_mem_corootKer`), and leaves the compatible strata unchanged
  (`TauCeti.plusCompatibleStrata_add_of_mem_corootKer`,
  `TauCeti.minusCompatibleStrata_add_of_mem_corootKer`).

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

/-! ### The Kostant involution -/

variable [P.flip.IsReduced]

include hw₀ hmax in
/-- **The Kostant involution exchanges the two theories at a fixed weight**: `w₀,M w w₀` is
compatible with `κ` for the `+` supports exactly when `w` is compatible with `κ` for the `-`
supports, where `w₀` is the longest element of `W`. -/
theorem mul_mul_longestElement_mem_plusCompatibleStrata_iff :
    w₀ * w * longestElement P b ∈ plusCompatibleStrata P b J w₀ κ ↔
      w ∈ minusCompatibleStrata P b J κ := by
  have hlong := isLongest_longestElement P b
  have hinv : (w₀ * w * longestElement P b)⁻¹ * w₀ = longestElement P b * w⁻¹ := by
    rw [hlong.mul_mul_inv hw₀ hmax, mul_assoc,
      (weylCoxeterSystem P b).mul_self_of_forall_length_le hw₀ hmax, mul_one]
  rw [mem_plusCompatibleStrata, mem_minusCompatibleStrata, hinv, mul_smul]
  refine and_congr ⟨fun h ↦ ?_, hlong.isMinimalCosetRep_inv_mul_mul hw₀ hmax⟩
    ⟨fun h ↦ ?_, neg_smul_mem_dominantChamber_longestElement⟩
  · have := hlong.isMinimalCosetRep_inv_mul_mul hw₀ hmax h
    rwa [hlong.mul_mul_mul_mul_cancel hw₀ hmax] at this
  · simpa [smul_smul_longestElement] using neg_smul_mem_dominantChamber_longestElement h

include hw₀ hmax in
/-- **The Kostant involution exchanges the two theories at a fixed weight**: `w₀,M w w₀` is
compatible with `κ` for the `-` supports exactly when `w` is compatible with `κ` for the `+`
supports, where `w₀` is the longest element of `W`. -/
theorem mul_mul_longestElement_mem_minusCompatibleStrata_iff :
    w₀ * w * longestElement P b ∈ minusCompatibleStrata P b J κ ↔
      w ∈ plusCompatibleStrata P b J w₀ κ := by
  rw [← mul_mul_longestElement_mem_plusCompatibleStrata_iff hw₀ hmax,
    (isLongest_longestElement P b).mul_mul_mul_mul_cancel hw₀ hmax]

include hw₀ hmax in
/-- **The strata compatible with a regular weight for the two theories have complementary
lengths.** If `κ + ρ` is regular, `w ∈ C_κ⁺` and `w' ∈ C_κ⁻`, then `ℓ(w) + ℓ(w') = d`, where
`d = |Φ_u|` is the dimension of `G / P`: the degree `ℓ⁺(w) = ℓ(w)` attached to `w` equals the
degree `ℓ⁻(w') = d - ℓ(w')` attached to `w'`. -/
theorem length_add_length_eq_ncard_unipotentRoots (hreg : IsRegularWeight P (κ + weylVector P b))
    {w' : P.weylGroup} (hw : w ∈ plusCompatibleStrata P b J w₀ κ)
    (hw' : w' ∈ minusCompatibleStrata P b J κ) :
    (weylCoxeterSystem P b).length w + (weylCoxeterSystem P b).length w' =
      (unipotentRoots P b J).ncard := by
  obtain rfl := plusCompatibleStrata_subsingleton hreg hw
    ((mul_mul_longestElement_mem_plusCompatibleStrata_iff hw₀ hmax).mpr hw')
  exact length_mul_mul_longestElement_add_length hw₀ hmax hw'.1

/-! ### Existence of compatible strata -/

/-- **The minimality condition in `C_κ⁻` is automatic** when every simple coroot of `M` is positive
on `κ + ρ`, as it is for an `M`-dominant `κ`: then `w ∈ C_κ⁻` exactly when `w⁻¹ (κ + ρ)` is
dominant. -/
theorem mem_minusCompatibleStrata_iff_of_forall_coroot'_pos
    (hκ : ∀ j ∈ J, 0 < P.coroot' j (κ + weylVector P b)) :
    w ∈ minusCompatibleStrata P b J κ ↔ w⁻¹ • (κ + weylVector P b) ∈ dominantChamber P b :=
  ⟨And.right, fun h ↦ ⟨isMinimalCosetRep_of_smul_mem_dominantChamber hκ h, h⟩⟩

include hw₀ hmax in
/-- **The minimality condition in `C_κ⁺` is automatic** when every simple coroot of `M` is positive
on `κ + ρ`, as it is for an `M`-dominant `κ`: then `w ∈ C_κ⁺` exactly when `-w⁻¹ w₀,M (κ + ρ)` is
dominant. -/
theorem mem_plusCompatibleStrata_iff_of_forall_coroot'_pos
    (hκ : ∀ j ∈ J, 0 < P.coroot' j (κ + weylVector P b)) :
    w ∈ plusCompatibleStrata P b J w₀ κ ↔
      -((w⁻¹ * w₀) • (κ + weylVector P b)) ∈ dominantChamber P b := by
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  -- The Kostant image `w₀,M w w₀` moves `κ + ρ` to `-w₀ (-w⁻¹ w₀,M (κ + ρ))`, which is dominant.
  have hmem : w₀ * w * longestElement P b ∈ minusCompatibleStrata P b J κ := by
    rw [mem_minusCompatibleStrata_iff_of_forall_coroot'_pos hκ,
      (isLongest_longestElement P b).mul_mul_inv hw₀ hmax, mul_assoc, mul_smul]
    simpa using neg_smul_mem_dominantChamber_longestElement h
  exact ((mul_mul_longestElement_mem_minusCompatibleStrata_iff hw₀ hmax).mp hmem).1

/-- **A stratum compatible with `κ` for the `-` supports exists** when every simple coroot of `M` is
positive on `κ + ρ`, as it is for an `M`-dominant `κ`. -/
theorem minusCompatibleStrata_nonempty (hκ : ∀ j ∈ J, 0 < P.coroot' j (κ + weylVector P b)) :
    (minusCompatibleStrata P b J κ).Nonempty := by
  have := P.finite_weylGroup_of_base b
  obtain ⟨u, hu⟩ := exists_mem_dominantChamber_of_finite_weylGroup P b (κ + weylVector P b)
  exact ⟨u⁻¹, (mem_minusCompatibleStrata_iff_of_forall_coroot'_pos hκ).mpr (by rwa [inv_inv])⟩

include hw₀ hmax in
/-- **A stratum compatible with `κ` for the `+` supports exists** when every simple coroot of `M` is
positive on `κ + ρ`, as it is for an `M`-dominant `κ`. -/
theorem plusCompatibleStrata_nonempty (hκ : ∀ j ∈ J, 0 < P.coroot' j (κ + weylVector P b)) :
    (plusCompatibleStrata P b J w₀ κ).Nonempty :=
  let ⟨_, hw⟩ := minusCompatibleStrata_nonempty hκ
  ⟨_, (mul_mul_longestElement_mem_plusCompatibleStrata_iff hw₀ hmax).mpr hw⟩

/-- **A regular `κ + ρ` has exactly one stratum compatible with `κ` for the `-` supports**, when
every simple coroot of `M` is positive on `κ + ρ`. -/
theorem exists_minusCompatibleStrata_eq_singleton
    (hκ : ∀ j ∈ J, 0 < P.coroot' j (κ + weylVector P b))
    (hreg : IsRegularWeight P (κ + weylVector P b)) :
    ∃ w, minusCompatibleStrata P b J κ = {w} :=
  Set.exists_eq_singleton_iff_nonempty_subsingleton.mpr
    ⟨minusCompatibleStrata_nonempty hκ, minusCompatibleStrata_subsingleton hreg⟩

include hw₀ hmax in
/-- **A regular `κ + ρ` has exactly one stratum compatible with `κ` for the `+` supports**, when
every simple coroot of `M` is positive on `κ + ρ`. -/
theorem exists_plusCompatibleStrata_eq_singleton
    (hκ : ∀ j ∈ J, 0 < P.coroot' j (κ + weylVector P b))
    (hreg : IsRegularWeight P (κ + weylVector P b)) :
    ∃ w, plusCompatibleStrata P b J w₀ κ = {w} :=
  Set.exists_eq_singleton_iff_nonempty_subsingleton.mpr
    ⟨plusCompatibleStrata_nonempty hw₀ hmax hκ, plusCompatibleStrata_subsingleton hreg⟩

end Compatible

/-! ### Twisting by a character of `G`

A character `η` of `G` restricts to a weight of the torus killed by every coroot, so it is fixed by
the Weyl group. Twisting a bundle weight `κ` by `η` moves its torus weights `ν_w(κ)` and its Serre
dual `κ^∨` by `-η` and leaves the compatible strata unchanged; twisting a torus weight `ν` by `η`
likewise moves its bundle weights `κ_w(ν)` by `-η`. -/

section Twist

variable {P b} {η : M}

/-- **Twisting the bundle weight by a character of `G`**: for `η` killed by every coroot,
`ν_w(κ + η) = ν_w(κ) - η`. -/
theorem stratumTorusWeight_add_of_mem_corootKer [Invertible (2 : R)] (hη : η ∈ P.corootKer)
    (w₀ w : P.weylGroup) (κ : M) :
    stratumTorusWeight P b w₀ w (κ + η) = stratumTorusWeight P b w₀ w κ - η := by
  rw [stratumTorusWeight_def, stratumTorusWeight_def, add_right_comm, smul_add,
    weylGroup_smul_eq_self_of_mem_corootKer hη]
  abel

/-- **Twisting the torus weight by a character of `G`**: for `η` killed by every coroot,
`κ_w(ν + η) = κ_w(ν) - η`. -/
theorem stratumBundleWeight_add_of_mem_corootKer [Invertible (2 : R)] (hη : η ∈ P.corootKer)
    (w₀ w : P.weylGroup) (ν : M) :
    stratumBundleWeight P b w₀ w (ν + η) = stratumBundleWeight P b w₀ w ν - η := by
  rw [stratumBundleWeight_def, stratumBundleWeight_def, add_right_comm, smul_add,
    weylGroup_smul_eq_self_of_mem_corootKer hη]
  abel

/-- **Serre duality reverses a twist by a character of `G`**: for `η` killed by every coroot,
`(κ + η)^∨ = κ^∨ - η`. -/
theorem serreDualWeight_add_of_mem_corootKer (J : Set b.support) (hη : η ∈ P.corootKer)
    (w₀ : P.weylGroup) (κ : M) :
    serreDualWeight P b J w₀ (κ + η) = serreDualWeight P b J w₀ κ - η := by
  rw [serreDualWeight_def, serreDualWeight_def, smul_add,
    weylGroup_smul_eq_self_of_mem_corootKer hη]
  abel

variable [Invertible (2 : R)] [LinearOrder R] [IsStrictOrderedRing R] [P.IsCrystallographic]
  [P.IsReduced] (J : Set b.support)

/-- **Twisting by a character of `G` keeps the compatible strata for the `+` supports**:
`C_{κ + η}⁺ = C_κ⁺` for `η` killed by every coroot. -/
theorem plusCompatibleStrata_add_of_mem_corootKer (hη : η ∈ P.corootKer) (w₀ : P.weylGroup)
    (κ : M) : plusCompatibleStrata P b J w₀ (κ + η) = plusCompatibleStrata P b J w₀ κ := by
  ext w
  rw [mem_plusCompatibleStrata, mem_plusCompatibleStrata, add_right_comm, smul_add,
    weylGroup_smul_eq_self_of_mem_corootKer hη, neg_add,
    P.add_mem_dominantChamber_iff_of_forall_coroot'_eq_zero b
      fun i _ ↦ mem_corootKer.mp (P.corootKer.neg_mem hη) i]

/-- **Twisting by a character of `G` keeps the compatible strata for the `-` supports**:
`C_{κ + η}⁻ = C_κ⁻` for `η` killed by every coroot. -/
theorem minusCompatibleStrata_add_of_mem_corootKer (hη : η ∈ P.corootKer) (κ : M) :
    minusCompatibleStrata P b J (κ + η) = minusCompatibleStrata P b J κ := by
  ext w
  rw [mem_minusCompatibleStrata, mem_minusCompatibleStrata, add_right_comm, smul_add,
    weylGroup_smul_eq_self_of_mem_corootKer hη,
    P.add_mem_dominantChamber_iff_of_forall_coroot'_eq_zero b fun i _ ↦ mem_corootKer.mp hη i]

end Twist

end TauCeti
