/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Dominance
public import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction
public import TauCeti.NumberTheory.HigherColeman.Weight
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector.Dominance
import TauCeti.NumberTheory.HigherColeman.BundleWeight

/-!
# Analytic slope bounds and the BGG exclusion region

In higher Coleman theory with analytic coefficients, Boxer and Pilloni bound the slopes of the
finite-slope cohomology of a stratum `w ∈ ^MW` by weights which do not depend on the analytic
weight `ν` of the coefficients. Writing `ρ` for the Weyl vector, `w₀,M` for the longest element of
the Levi Weyl group `W_M` and `2ρ_nc` for the sum of the unipotent roots, the valuation `λ` of a
finite-slope eigencharacter satisfies, in the cone order of the simple roots,

* `λ ≥ a_an(w)` and `λ ≥ a_an(w) + w⁻¹ 2ρ_nc` with `+` supports, where
  `a_an(w) = -w⁻¹ w₀,M ρ - ρ` (`TauCeti.analyticPlusSlopeBound`);
* `λ ≤ b_an(w)` and `λ ≤ b_an(w) + w⁻¹ 2ρ_nc` with `-` supports, where
  `b_an(w) = -w⁻¹ ρ + ρ` (`TauCeti.analyticMinusSlopeBound`).

This file develops the root-datum side of these bounds: the weights `a_an(w)` and `b_an(w)`, their
relation to the bounds `a_w(κ) = w⁻¹ w₀,M κ` of algebraic coefficients, and the region of slopes on
which they exclude every nonidentity column of the Bernstein–Gelfand–Gelfand (BGG) spectral
sequence comparing algebraic with analytic coefficients.

## The BGG characters

For a bundle weight `κ` on the stratum `w`, with torus weight `ν = ν_w(κ)`
(`TauCeti.stratumTorusWeight`) and `u = w₀,M w`, the column of the BGG spectral sequence indexed by
`v ∈ W_M` has analytic coefficients of weight `ν_v = (u⁻¹ v u) · ν` (`TauCeti.bggCharacter`), for
the dot action `x ↦ x (η + ρ) - ρ` (`TauCeti.dotAction`). The bundle weight of `ν_v` is the dot
translate `v · κ` (`TauCeti.stratumBundleWeight_bggCharacter`), which is in general not
`M`-dominant, so `ν_v` is not the weight of an algebraic coefficient. Twisted by `-ν_v`, the two `+`
analytic bounds for `ν_v` become the algebraic bounds `a_w(v · κ)` and `a_w(v · κ) + w⁻¹ 2ρ_nc` at
the dot translate (`TauCeti.analyticPlusSlopeBound_sub_bggCharacter`).

## The BGG exclusion region

The **BGG exclusion region** of `w` and `κ` for the `+` supports
(`TauCeti.plusBGGSafeRegion`) consists of the slopes `λ` such that, for every `v ≠ 1` in `W_M`,
at least one of `λ ≥ a_an(w) - ν_v` and `λ ≥ a_an(w) + w⁻¹ 2ρ_nc - ν_v` fails. By the analytic
slope bounds for the weight `ν_v`, both inequalities hold for the slope of an eigencharacter of the
column `v` twisted by `-ν_v`, so on this region every nonidentity column is excluded. The region
for the `-` supports (`TauCeti.minusBGGSafeRegion`) uses the twisted `-` bounds `b_an(w) + ν_v`
and `b_an(w) + w⁻¹ 2ρ_nc + ν_v`; indexed by `κ`, it is the `-` test for the comparison whose target
is the Serre dual weight `κ^∨`.

The main results are:

* **The two bounds are exchanged by `2ρ_nc`**: `a_an(w) + w⁻¹ 2ρ_nc = -b_an(w)` and
  `b_an(w) + w⁻¹ 2ρ_nc = -a_an(w)`
  (`TauCeti.analyticPlusSlopeBound_add_smul_twoParabolicWeylVector`,
  `TauCeti.analyticMinusSlopeBound_add_smul_twoParabolicWeylVector`), since
  `w₀,M ρ = 2ρ_nc - ρ`.
* **The analytic bounds are the algebraic bounds twisted by the weight**: for `κ = κ_w(ν)`,
  `a_w(κ) = a_an(w) - ν` and `w⁻¹ κ^∨ = b_an(w) + ν`
  (`TauCeti.inv_mul_smul_stratumBundleWeight`,
  `TauCeti.inv_smul_serreDualWeight_stratumBundleWeight`).
* `a_an(w) ≤ 0 ≤ b_an(w)` (`TauCeti.rootLE_analyticPlusSlopeBound_zero`,
  `TauCeti.rootLE_zero_analyticMinusSlopeBound`): the conjectural bounds `λ ≥ 0` and `λ ≤ 0` are
  sharper.
* **The `+` region in algebraic form**: `λ` lies in the `+` BGG exclusion region exactly when, for
  every `v ≠ 1` in `W_M`, at least one of `λ ≥ a_w(v · κ)` and `λ ≥ a_w(v · κ) + w⁻¹ 2ρ_nc` fails
  (`TauCeti.mem_plusBGGSafeRegion_iff_smul_dotAction`).
* **The `-` region is the negative of the `+` region** (`TauCeti.minusBGGSafeRegion_eq_neg`): for
  the same `κ`, the `-` exclusion at `λ` is the `+` exclusion at `-λ`.
* **Twisting by a character of `G`**: for a weight `η` killed by every coroot, the BGG characters
  satisfy `(ν + η)_v = ν_v + η` (`TauCeti.bggCharacter_add_of_mem_corootKer`), so the `+` region of
  `κ + η` is the `+` region of `κ` translated by `η` and the `-` region, the test for the target
  `(κ + η)^∨ = κ^∨ - η`, is translated by `-η` (`TauCeti.plusBGGSafeRegion_add_of_mem_corootKer`,
  `TauCeti.minusBGGSafeRegion_add_of_mem_corootKer`).
* If `W_M` is trivial, both regions are everything (`TauCeti.plusBGGSafeRegion_eq_univ`,
  `TauCeti.minusBGGSafeRegion_eq_univ`). The `+` region is closed downwards and the `-` region
  upwards in cone dominance (`TauCeti.mem_plusBGGSafeRegion_of_rootConeLE`,
  `TauCeti.mem_minusBGGSafeRegion_of_rootConeLE`).

As in `TauCeti.NumberTheory.HigherColeman.Slope`, everything is stated on the weight space `M` of an
abstract root datum, with the parabolic encoded by its set `J` of simple roots and `w₀,M` given as
an element `w₀` of the Weyl group; the theorems that need `w₀` to be the longest element of `W_M`
assume it explicitly.

## References

* G. Boxer and V. Pilloni, *Higher Coleman theory*, Theorem 6.5.5, Theorem 6.8.3 and
  Corollary 6.8.4.
-/

public section

namespace TauCeti

open RootPairing Pointwise

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [CharZero R] (b : P.Base) [Invertible (2 : R)]

/-! ### The analytic slope bounds -/

section Bounds

/-- The **analytic slope bound** `a_an(w) = -w⁻¹ w₀,M ρ - ρ` of the stratum `w` for cohomology with
the `+` supports, for `w₀` the longest element of the Levi Weyl group: by Boxer and Pilloni, with
analytic coefficients of any weight, the valuation `λ` of a finite-slope eigencharacter satisfies
`λ ≥ a_an(w)` and `λ ≥ a_an(w) + w⁻¹ 2ρ_nc`. It is the torus weight `ν_w(0)` of the trivial
bundle weight (`TauCeti.stratumTorusWeight_zero`). -/
noncomputable def analyticPlusSlopeBound (w₀ w : P.weylGroup) : M :=
  -((w⁻¹ * w₀) • weylVector P b) - weylVector P b

/-- The **analytic slope bound** `b_an(w) = -w⁻¹ ρ + ρ` of the stratum `w` for cohomology with the
`-` supports: by Boxer and Pilloni, with analytic coefficients of any weight, the valuation `λ` of
a finite-slope eigencharacter satisfies `λ ≤ b_an(w)` and `λ ≤ b_an(w) + w⁻¹ 2ρ_nc`. -/
noncomputable def analyticMinusSlopeBound (w : P.weylGroup) : M :=
  -(w⁻¹ • weylVector P b) + weylVector P b

variable {P b} {w₀ w : P.weylGroup}

lemma analyticPlusSlopeBound_def :
    analyticPlusSlopeBound P b w₀ w = -((w⁻¹ * w₀) • weylVector P b) - weylVector P b :=
  (rfl)

lemma analyticMinusSlopeBound_def :
    analyticMinusSlopeBound P b w = -(w⁻¹ • weylVector P b) + weylVector P b :=
  (rfl)

/-- The analytic `+` bound `a_an(w)` is the torus weight `ν_w(0)` of the trivial bundle weight. -/
@[simp]
theorem stratumTorusWeight_zero :
    stratumTorusWeight P b w₀ w 0 = analyticPlusSlopeBound P b w₀ w := by
  rw [stratumTorusWeight_def, zero_add, analyticPlusSlopeBound_def]

/-- **`a_an(w) ≤ 0`**: the conjectural `+` bound `λ ≥ 0` is sharper than `λ ≥ a_an(w)`, since
`ρ + w⁻¹ w₀,M ρ` is a sum of positive roots. -/
theorem rootLE_analyticPlusSlopeBound_zero : P.rootLE b (analyticPlusSlopeBound P b w₀ w) 0 := by
  rw [← P.rootLE_add_right_iff b _ _ (weylVector P b), analyticPlusSlopeBound_def, sub_add_cancel,
    zero_add]
  exact rootLE_neg_smul_weylVector P b (w⁻¹ * w₀)

/-- **`0 ≤ b_an(w)`**: the conjectural `-` bound `λ ≤ 0` is sharper than `λ ≤ b_an(w)`, since
`ρ - w⁻¹ ρ` is a sum of positive roots. -/
theorem rootLE_zero_analyticMinusSlopeBound : P.rootLE b 0 (analyticMinusSlopeBound P b w) := by
  rw [← P.rootLE_add_left_iff b _ _ (w⁻¹ • weylVector P b), analyticMinusSlopeBound_def,
    add_zero, add_neg_cancel_left]
  exact rootLE_smul_weylVector P b w⁻¹

/-- **The `+` algebraic bound of `κ_w(ν)` is the analytic one twisted by `-ν`**:
`a_w(κ_w(ν)) = w⁻¹ w₀,M κ_w(ν) = a_an(w) - ν`, for an involution `w₀`. -/
theorem inv_mul_smul_stratumBundleWeight (h₀ : w₀ * w₀ = 1) (ν : M) :
    (w⁻¹ * w₀) • stratumBundleWeight P b w₀ w ν = analyticPlusSlopeBound P b w₀ w - ν := by
  have h : w⁻¹ * w₀ * (w₀ * w) = 1 := by
    rw [mul_assoc, ← mul_assoc w₀, h₀, one_mul, inv_mul_cancel]
  rw [stratumBundleWeight_def, smul_sub, smul_neg, smul_smul, h, one_smul,
    analyticPlusSlopeBound_def]
  abel

variable [IsDomain R] [P.IsCrystallographic] [P.IsReduced] (J : Set b.support)
  (hw₀ : w₀ ∈ (weylCoxeterSystem P b).parabolic J)
  (hmax : ∀ v ∈ (weylCoxeterSystem P b).parabolic J,
    (weylCoxeterSystem P b).length v ≤ (weylCoxeterSystem P b).length w₀)

include hw₀ hmax in
/-- **The transposed `+` bound is the negated `-` bound**: `a_an(w) + w⁻¹ 2ρ_nc = -b_an(w)`, since
`w₀,M ρ = 2ρ_nc - ρ`. -/
theorem analyticPlusSlopeBound_add_smul_twoParabolicWeylVector :
    analyticPlusSlopeBound P b w₀ w + w⁻¹ • twoParabolicWeylVector P b J =
      -analyticMinusSlopeBound P b w := by
  rw [analyticPlusSlopeBound_def, analyticMinusSlopeBound_def, mul_smul,
    smul_weylVector_eq_twoParabolicWeylVector_sub hw₀ hmax, smul_sub]
  abel

include hw₀ hmax in
/-- **The transposed `-` bound is the negated `+` bound**: `b_an(w) + w⁻¹ 2ρ_nc = -a_an(w)`. -/
theorem analyticMinusSlopeBound_add_smul_twoParabolicWeylVector :
    analyticMinusSlopeBound P b w + w⁻¹ • twoParabolicWeylVector P b J =
      -analyticPlusSlopeBound P b w₀ w := by
  rw [← neg_neg (analyticMinusSlopeBound P b w),
    ← analyticPlusSlopeBound_add_smul_twoParabolicWeylVector J hw₀ hmax]
  abel

include hw₀ hmax in
/-- **The `-` algebraic bound of the Serre dual of `κ_w(ν)` is the analytic one twisted by `ν`**:
`w⁻¹ κ_w(ν)^∨ = b_an(w) + ν`. -/
theorem inv_smul_serreDualWeight_stratumBundleWeight (ν : M) :
    w⁻¹ • serreDualWeight P b J w₀ (stratumBundleWeight P b w₀ w ν) =
      analyticMinusSlopeBound P b w + ν := by
  rw [serreDualWeight_stratumBundleWeight hw₀ hmax, dotAction_def, smul_sub, inv_smul_smul,
    analyticMinusSlopeBound_def]
  abel

end Bounds

/-! ### The BGG characters -/

section Characters

/-- The **BGG character** `ν_v = (u⁻¹ v u) · ν` of `v ∈ W_M` on the stratum `w`, where
`u = w₀,M w` and `·` is the dot action. It is the weight of the analytic coefficients in the column
of the BGG spectral sequence indexed by `v`, for analytic coefficients of weight `ν`. Its bundle
weight is the dot translate `v · κ_w(ν)` (`TauCeti.stratumBundleWeight_bggCharacter`). -/
noncomputable def bggCharacter (w₀ w v : P.weylGroup) (ν : M) : M :=
  dotAction P b ((w₀ * w)⁻¹ * v * (w₀ * w)) ν

variable {P b} {w₀ w : P.weylGroup}

lemma bggCharacter_def (v : P.weylGroup) (ν : M) :
    bggCharacter P b w₀ w v ν = dotAction P b ((w₀ * w)⁻¹ * v * (w₀ * w)) ν :=
  (rfl)

/-- The identity column of the BGG spectral sequence has the weight itself. -/
@[simp]
theorem bggCharacter_one (ν : M) : bggCharacter P b w₀ w 1 ν = ν := by
  rw [bggCharacter_def, mul_one, inv_mul_cancel, dotAction_one]

/-- The BGG characters turn multiplication into composition: `ν_{v v'}` is the BGG character of
`v` at `ν_{v'}`. -/
@[simp]
theorem bggCharacter_mul (v v' : P.weylGroup) (ν : M) :
    bggCharacter P b w₀ w (v * v') ν = bggCharacter P b w₀ w v (bggCharacter P b w₀ w v' ν) := by
  rw [bggCharacter_def, bggCharacter_def, bggCharacter_def, ← dotAction_mul]
  congr 1
  group

/-- **The bundle weight of a BGG character is the dot translate**: `κ_w(ν_v) = v · κ_w(ν)`. -/
@[simp]
theorem stratumBundleWeight_bggCharacter (v : P.weylGroup) (ν : M) :
    stratumBundleWeight P b w₀ w (bggCharacter P b w₀ w v ν) =
      dotAction P b v (stratumBundleWeight P b w₀ w ν) := by
  have h : w₀ * w * ((w₀ * w)⁻¹ * v * (w₀ * w)) = v * (w₀ * w) := by group
  rw [stratumBundleWeight_def, bggCharacter_def, dotAction_add_weylVector, smul_smul, h,
    dotAction_def, stratumBundleWeight_add_weylVector, smul_neg, mul_smul]

/-- **The BGG characters of a bundle weight**: for an involution `w₀`, the BGG character of `v` at
the torus weight `ν_w(κ)` is the torus weight `ν_w(v · κ)` of the dot translate. -/
theorem bggCharacter_stratumTorusWeight (h₀ : w₀ * w₀ = 1) (v : P.weylGroup) (κ : M) :
    bggCharacter P b w₀ w v (stratumTorusWeight P b w₀ w κ) =
      stratumTorusWeight P b w₀ w (dotAction P b v κ) := by
  rw [← stratumTorusWeight_stratumBundleWeight h₀
      (bggCharacter P b w₀ w v (stratumTorusWeight P b w₀ w κ)),
    stratumBundleWeight_bggCharacter, stratumBundleWeight_stratumTorusWeight h₀]

/-- **The twisted analytic `+` bound of a BGG column is an algebraic bound at the dot translate**:
`a_an(w) - ν_v = a_w(v · κ) = w⁻¹ w₀,M (v · κ)` for `ν_v` the BGG character at `ν_w(κ)`, for an
involution `w₀`. -/
theorem analyticPlusSlopeBound_sub_bggCharacter (h₀ : w₀ * w₀ = 1) (v : P.weylGroup) (κ : M) :
    analyticPlusSlopeBound P b w₀ w - bggCharacter P b w₀ w v (stratumTorusWeight P b w₀ w κ) =
      (w⁻¹ * w₀) • dotAction P b v κ := by
  rw [← inv_mul_smul_stratumBundleWeight h₀, stratumBundleWeight_bggCharacter,
    stratumBundleWeight_stratumTorusWeight h₀]

/-- **The BGG characters commute with a twist by a character of `G`**: for `η` killed by every
coroot, `(ν + η)_v = ν_v + η`, since the Weyl group fixes `η`. -/
theorem bggCharacter_add_of_mem_corootKer {η : M} (hη : η ∈ P.corootKer) (v : P.weylGroup)
    (ν : M) : bggCharacter P b w₀ w v (ν + η) = bggCharacter P b w₀ w v ν + η := by
  rw [bggCharacter_def, dotAction_add, weylGroup_smul_eq_self_of_mem_corootKer hη, bggCharacter_def]

/-- Twisting `κ` by a character `η` of `G` lowers every BGG character of its torus weight by `η`,
since `ν_w(κ + η) = ν_w(κ) - η` and the BGG characters commute with the twist. -/
private theorem bggCharacter_stratumTorusWeight_add_of_mem_corootKer {η : M}
    (hη : η ∈ P.corootKer) (v : P.weylGroup) (κ : M) :
    bggCharacter P b w₀ w v (stratumTorusWeight P b w₀ w (κ + η)) =
      bggCharacter P b w₀ w v (stratumTorusWeight P b w₀ w κ) - η := by
  rw [stratumTorusWeight_add_of_mem_corootKer hη, sub_eq_add_neg,
    bggCharacter_add_of_mem_corootKer (P.corootKer.neg_mem hη), ← sub_eq_add_neg]

end Characters

/-! ### The BGG exclusion regions -/

section Regions

variable [IsDomain R] [P.IsCrystallographic] [P.IsReduced] [PartialOrder R] [IsOrderedRing R]
  (J : Set b.support)

/-- The **BGG exclusion region** of the stratum `w` and the bundle weight `κ` for cohomology with
the `+` supports: the slopes `λ` such that, for every `v ≠ 1` in the Levi Weyl group `W_M`, at
least one of the cone inequalities `λ ≥ a_an(w) - ν_v` and `λ ≥ a_an(w) + w⁻¹ 2ρ_nc - ν_v` fails,
where `ν_v` is the BGG character of `v` at `ν_w(κ)`. By the analytic slope bounds for the weight
`ν_v`, both inequalities hold for the slope of an eigencharacter of the column `v` of the BGG
spectral sequence twisted by `-ν_v`, so on this region that column has no eigencharacter of slope
`λ`. -/
def plusBGGSafeRegion (w₀ w : P.weylGroup) (κ : M) : Set M :=
  {s | ∀ v ∈ (weylCoxeterSystem P b).parabolic J, v ≠ 1 →
    ¬ (P.rootConeLE b (analyticPlusSlopeBound P b w₀ w -
          bggCharacter P b w₀ w v (stratumTorusWeight P b w₀ w κ)) s ∧
        P.rootConeLE b (analyticPlusSlopeBound P b w₀ w + w⁻¹ • twoParabolicWeylVector P b J -
          bggCharacter P b w₀ w v (stratumTorusWeight P b w₀ w κ)) s)}

/-- The **BGG exclusion region** of the stratum `w` for cohomology with the `-` supports, indexed by
the bundle weight `κ` whose Serre dual `κ^∨` is the target weight of the `-` comparison being
tested: the slopes `λ` such that, for every `v ≠ 1` in `W_M`, at least one of the cone
inequalities `λ ≤ b_an(w) + ν_v` and `λ ≤ b_an(w) + w⁻¹ 2ρ_nc + ν_v` fails, where `ν_v` is the BGG
character of `v` at `ν_w(κ)`. These are the two `-` analytic bounds twisted by `+ν_v`; for
`v = 1` and `w₀` the longest element of `W_M`, `b_an(w) + ν_w(κ) = w⁻¹ κ^∨` is the `-` algebraic
bound of `κ^∨` (`TauCeti.inv_smul_serreDualWeight_stratumBundleWeight`). It is the negative of
the `+` region of the same `κ` (`TauCeti.minusBGGSafeRegion_eq_neg`). -/
def minusBGGSafeRegion (w₀ w : P.weylGroup) (κ : M) : Set M :=
  {s | ∀ v ∈ (weylCoxeterSystem P b).parabolic J, v ≠ 1 →
    ¬ (P.rootConeLE b s (analyticMinusSlopeBound P b w +
          bggCharacter P b w₀ w v (stratumTorusWeight P b w₀ w κ)) ∧
        P.rootConeLE b s (analyticMinusSlopeBound P b w + w⁻¹ • twoParabolicWeylVector P b J +
          bggCharacter P b w₀ w v (stratumTorusWeight P b w₀ w κ)))}

variable {P b J} {w₀ w : P.weylGroup} {κ s t : M}

@[simp]
lemma mem_plusBGGSafeRegion :
    s ∈ plusBGGSafeRegion P b J w₀ w κ ↔
      ∀ v ∈ (weylCoxeterSystem P b).parabolic J, v ≠ 1 →
        ¬ (P.rootConeLE b (analyticPlusSlopeBound P b w₀ w -
              bggCharacter P b w₀ w v (stratumTorusWeight P b w₀ w κ)) s ∧
            P.rootConeLE b (analyticPlusSlopeBound P b w₀ w + w⁻¹ • twoParabolicWeylVector P b J -
              bggCharacter P b w₀ w v (stratumTorusWeight P b w₀ w κ)) s) :=
  Iff.rfl

@[simp]
lemma mem_minusBGGSafeRegion :
    s ∈ minusBGGSafeRegion P b J w₀ w κ ↔
      ∀ v ∈ (weylCoxeterSystem P b).parabolic J, v ≠ 1 →
        ¬ (P.rootConeLE b s (analyticMinusSlopeBound P b w +
              bggCharacter P b w₀ w v (stratumTorusWeight P b w₀ w κ)) ∧
            P.rootConeLE b s (analyticMinusSlopeBound P b w + w⁻¹ • twoParabolicWeylVector P b J +
              bggCharacter P b w₀ w v (stratumTorusWeight P b w₀ w κ))) :=
  Iff.rfl

/-- **The `+` BGG exclusion region in algebraic form**: for an involution `w₀`, a slope `λ` lies in
it exactly when, for every `v ≠ 1` in `W_M`, at least one of the algebraic bounds
`λ ≥ a_w(v · κ) = w⁻¹ w₀,M (v · κ)` and `λ ≥ a_w(v · κ) + w⁻¹ 2ρ_nc` at the dot translate fails. -/
theorem mem_plusBGGSafeRegion_iff_smul_dotAction (h₀ : w₀ * w₀ = 1) :
    s ∈ plusBGGSafeRegion P b J w₀ w κ ↔
      ∀ v ∈ (weylCoxeterSystem P b).parabolic J, v ≠ 1 →
        ¬ (P.rootConeLE b ((w⁻¹ * w₀) • dotAction P b v κ) s ∧
            P.rootConeLE b
              ((w⁻¹ * w₀) • dotAction P b v κ + w⁻¹ • twoParabolicWeylVector P b J) s) := by
  refine forall₃_congr fun v _ _ ↦ ?_
  rw [← analyticPlusSlopeBound_sub_bggCharacter h₀, sub_add_eq_add_sub]

/-- A slope below a slope of the `+` BGG exclusion region lies in it. -/
theorem mem_plusBGGSafeRegion_of_rootConeLE (hs : s ∈ plusBGGSafeRegion P b J w₀ w κ)
    (h : P.rootConeLE b t s) : t ∈ plusBGGSafeRegion P b J w₀ w κ :=
  fun v hv hv1 ha ↦ hs v hv hv1
    ⟨P.rootConeLE_trans b ha.1 h, P.rootConeLE_trans b ha.2 h⟩

/-- A slope above a slope of the `-` BGG exclusion region lies in it. -/
theorem mem_minusBGGSafeRegion_of_rootConeLE (hs : s ∈ minusBGGSafeRegion P b J w₀ w κ)
    (h : P.rootConeLE b s t) : t ∈ minusBGGSafeRegion P b J w₀ w κ :=
  fun v hv hv1 hb ↦ hs v hv hv1
    ⟨P.rootConeLE_trans b h hb.1, P.rootConeLE_trans b h hb.2⟩

/-- **The `+` BGG exclusion condition is vacuous when `W_M` is trivial**: the BGG spectral sequence
then has only its identity column. -/
theorem plusBGGSafeRegion_eq_univ (hJ : (weylCoxeterSystem P b).parabolic J = ⊥) :
    plusBGGSafeRegion P b J w₀ w κ = Set.univ :=
  Set.eq_univ_of_forall fun _ v hv hv1 ↦ (hv1 (by rwa [hJ, Subgroup.mem_bot] at hv)).elim

/-- **The `-` BGG exclusion condition is vacuous when `W_M` is trivial.** -/
theorem minusBGGSafeRegion_eq_univ (hJ : (weylCoxeterSystem P b).parabolic J = ⊥) :
    minusBGGSafeRegion P b J w₀ w κ = Set.univ :=
  Set.eq_univ_of_forall fun _ v hv hv1 ↦ (hv1 (by rwa [hJ, Subgroup.mem_bot] at hv)).elim

variable (hw₀ : w₀ ∈ (weylCoxeterSystem P b).parabolic J)
  (hmax : ∀ v ∈ (weylCoxeterSystem P b).parabolic J,
    (weylCoxeterSystem P b).length v ≤ (weylCoxeterSystem P b).length w₀)

include hw₀ hmax in
/-- **The `-` BGG exclusion region is the negative of the `+` one**: for the same `κ`, `λ` lies in
the `-` region exactly when `-λ` lies in the `+` region, since
`-(a_an(w) - ν_v) = b_an(w) + w⁻¹ 2ρ_nc + ν_v` and
`-(a_an(w) + w⁻¹ 2ρ_nc - ν_v) = b_an(w) + ν_v`. -/
theorem minusBGGSafeRegion_eq_neg :
    minusBGGSafeRegion P b J w₀ w κ = -plusBGGSafeRegion P b J w₀ w κ := by
  ext s
  simp only [mem_minusBGGSafeRegion, Set.mem_neg, mem_plusBGGSafeRegion]
  refine forall₃_congr fun v _ _ ↦ not_congr ?_
  set ν := bggCharacter P b w₀ w v (stratumTorusWeight P b w₀ w κ)
  have h₁ : analyticPlusSlopeBound P b w₀ w - ν =
      -(analyticMinusSlopeBound P b w + w⁻¹ • twoParabolicWeylVector P b J + ν) := by
    rw [analyticMinusSlopeBound_add_smul_twoParabolicWeylVector J hw₀ hmax]
    abel
  have h₂ : analyticPlusSlopeBound P b w₀ w + w⁻¹ • twoParabolicWeylVector P b J - ν =
      -(analyticMinusSlopeBound P b w + ν) := by
    rw [analyticPlusSlopeBound_add_smul_twoParabolicWeylVector J hw₀ hmax]
    abel
  rw [h₁, h₂, P.rootConeLE_neg_iff, P.rootConeLE_neg_iff, and_comm]

/-! ### Twisting by a character of `G` -/

/-- **Twisting by a character of `G` translates the `+` BGG exclusion region**: for `η` killed by
every coroot, the region of `κ + η` is that of `κ` translated by `η`, since
`ν_w(κ + η) = ν_w(κ) - η` lowers every BGG character by `η`. -/
theorem plusBGGSafeRegion_add_of_mem_corootKer {η : M} (hη : η ∈ P.corootKer) (κ : M) :
    plusBGGSafeRegion P b J w₀ w (κ + η) = η +ᵥ plusBGGSafeRegion P b J w₀ w κ := by
  ext s
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub, mem_plusBGGSafeRegion,
    mem_plusBGGSafeRegion]
  refine forall₃_congr fun v _ _ ↦ not_congr ?_
  rw [bggCharacter_stratumTorusWeight_add_of_mem_corootKer hη, ← sub_add, ← sub_add,
    ← P.rootConeLE_add_right_iff b _ (s - η) η, ← P.rootConeLE_add_right_iff b _ (s - η) η,
    sub_add_cancel]

/-- **Twisting by a character of `G` translates the `-` BGG exclusion region by its negative**: for
`η` killed by every coroot, the region of `κ + η` is that of `κ` translated by `-η`, as befits the
`-` test for the comparison with target `(κ + η)^∨ = κ^∨ - η`. -/
theorem minusBGGSafeRegion_add_of_mem_corootKer {η : M} (hη : η ∈ P.corootKer) (κ : M) :
    minusBGGSafeRegion P b J w₀ w (κ + η) = -η +ᵥ minusBGGSafeRegion P b J w₀ w κ := by
  ext s
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, add_comm η s,
    mem_minusBGGSafeRegion, mem_minusBGGSafeRegion]
  refine forall₃_congr fun v _ _ ↦ not_congr ?_
  rw [bggCharacter_stratumTorusWeight_add_of_mem_corootKer hη, ← add_sub_assoc, ← add_sub_assoc,
    ← P.rootConeLE_add_right_iff b s _ η, ← P.rootConeLE_add_right_iff b s _ η, sub_add_cancel,
    sub_add_cancel]

end Regions

end TauCeti
