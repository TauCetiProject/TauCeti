/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Congruence
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FrameFor
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel

import TauCeti.Data.Rat.EqOneOrNegOnePair
import TauCeti.GroupTheory.Commensurable

/-!
# Unitary similitudes with rational multipliers over the finite adeles of a CM field

Let `E` be a CM field, `𝔸_f` its finite adeles, `Ô` the integral ones, `Ô_ℚ` the integral finite
adeles of `ℚ` and `n` a finite type. Complex conjugation makes `𝔸_f` a star ring
(`NumberField.IsCMField.instStarRingFiniteAdeleRing`), and `g* = star g` is the conjugate
transpose of a matrix `g` over `𝔸_f`. The units `Ô_ℚ^×` map to `𝔸_f^×` along `ℚ ⊆ E`
(`NumberField.zhatUnitsMap`).

* The *unitary similitudes* `GU ⊆ GL_n(𝔸_f)` of this file are the `g` with `c·g*g = ε·1` for
  some rational `c > 0` and some `ε ∈ Ô_ℚ^×`: the similitudes of the standard hermitian form whose
  multiplier `ε/c` is a rational finite idele. The full group of unitary similitudes allows any
  multiplier in the finite ideles of the maximal totally real subfield `E⁺`, so for `E⁺ ≠ ℚ` this
  subgroup can be strictly smaller. They form a subgroup by the closure properties of twisted
  similitudes (`Matrix.smul_transpose_map_mul_mul_mul_eq`,
  `Matrix.smul_transpose_map_mul_mul_eq_of_mul_eq_one`) for complex conjugation and the Gram
  matrix `1`, and contain the finite adelic unitary group `U(1_n)(𝔸_f)`
  (`TauCeti.finiteAdelicUnitaryGroup`).
* `GU⁺ ⊆ GU` is the monoid of those `g` with `g⁻¹ ∈ M_n(Ô)`.
* For an ideal `𝔑` of `𝓞 E`, the *principal level* is
  `K(𝔑) = GU ∩ {g ∈ GL_n(Ô) : g ≡ 1 mod 𝔑Ô}`, the intersection of `GU` with the principal
  congruence level `IsDedekindDomain.FiniteAdeleRing.principalLevel` of `GL_n(𝔸_f)`. Its trace on
  the unitary group is the principal level `TauCeti.principalUnitaryLevel` of `U(1_n)(𝔸_f)`.
* A frame for `β` multiplied by `g ∈ GU` is a frame for a positive rational multiple of `β`.
* Every element of `K(𝔑)` is a frame for `1`: if `c·g*g = ε·1` with `g` and `g⁻¹` integral, then
  `c⁻¹` and `c` are both integers, so `c = 1`.
* `GU¹ ⊆ GU` is the subgroup of the frames for `1`, the `g` with `g*g = ε·1` for some
  `ε ∈ Ô_ℚ^×`; it contains `K(𝔑)`.

## Main definitions

* `TauCeti.unitarySimilitudes`: the subgroup `GU`.
* `TauCeti.unitarySimilitudesPlus`: the submonoid `GU⁺`.
* `TauCeti.similitudePrincipalLevel`: the subgroup `K(𝔑)`.
* `TauCeti.unitarySimilitudesOne`: the subgroup `GU¹`.

## Main results

* `TauCeti.finiteAdelicUnitaryGroup_le_unitarySimilitudes`: `U(1_n)(𝔸_f) ⊆ GU`.
* `TauCeti.mem_similitudePrincipalLevel_iff_forall`: the entrywise description of `K(𝔑)`;
  `TauCeti.similitudePrincipalLevel_mono`, `TauCeti.similitudePrincipalLevel_bot`.
* `TauCeti.inverseTranspose_map_proj_mem_range_of_mem_similitudePrincipalLevel`: `K(𝔑)` is
  integral at every finite place.
* `TauCeti.similitudePrincipalLevel_le_unitarySimilitudesPlus`: `K(𝔑) ⊆ GU⁺`.
* `TauCeti.unitarySimilitudes_le_commensurator_similitudePrincipalLevel`: `GU` commensurates
  `K(𝔑)`; `TauCeti.commensurator_subgroupOf_similitudePrincipalLevel_eq_top`: `GU` commensurates
  the trace of `K(𝔑)` on `GU`.
* `TauCeti.principalUnitaryLevel_eq_subgroupOf`: the unitary principal level is the trace of
  `K(𝔑)` on `U(1_n)(𝔸_f)`.
* `TauCeti.IsFrameFor.exists_pos_isFrameFor_mul`: frames under `GU`.
* `TauCeti.IsFrameFor.inv_mul_mul_mem_unitarySimilitudes_iff`: for a frame `x` for `β`, `x⁻¹ g x`
  lies in `GU` exactly when `c·g* β g = ε·β` with `c > 0` rational and `ε ∈ Ô_ℚ^×`.
* `TauCeti.smul_star_mul_self_inv_eq`: if `c·g*g = ε·1`, then `c⁻¹·(g⁻¹)*g⁻¹ = ε⁻¹·1`.
* `TauCeti.inv_mem_range_of_smul_star_mul_self_eq`: for nonempty `n`, if `G` is integral and
  `c·G*G = ε·1`, then `c⁻¹` is an integer.
* `TauCeti.isFrameFor_one_of_mem_similitudePrincipalLevel`: elements of `K(𝔑)` are frames for `1`.
* `TauCeti.IsFrameFor.unitarySimilitudesOneHom`: the conjugation by a frame into `GU¹`.
* `TauCeti.unitarySimilitudesOne_le_unitarySimilitudes`: `GU¹ ⊆ GU`;
  `TauCeti.similitudePrincipalLevel_le_unitarySimilitudesOne`: `K(𝔑) ⊆ GU¹`.

## References

* the folder `grh` of https://github.com/lsernau/grh-lean at commit
  72fead102f663d5c7a407964a13dc0cf9d977207 (`New.Variety.GU`, `New.Variety.GUPlus`,
  `New.Variety.levelGU`).
* https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, file
  `src/Lib/Shimura/HeckeTower/HeckeData.lean` (the proof of `New.Variety.eventually_isNeat`, for
  the frames for `1`, and `New.Variety.mem_GUPlus_of_mem_levelGU`, for `K(𝔑) ⊆ GU⁺`); Apache 2.0,
  descended from https://github.com/lsernau/grh-lean.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n : Type*} [Fintype n]
  [DecidableEq n]

/-- `g* g` as the twisted congruence of the Gram matrix `1` by `g`, for complex conjugation. -/
private theorem star_mul_self_eq (g : Matrix n n 𝔸ᶠ[E]) :
    star g * g = (g.map (finiteAdeleConj E : 𝔸ᶠ[E] →+* 𝔸ᶠ[E]))ᵀ * 1 * g := by
  rw [Matrix.mul_one, star_eq_transpose_map_finiteAdeleConj]

/-- **Similitudes under inversion**: if `c·g*g = ε·1` for a rational `c` and `ε ∈ Ô_ℚ^×`, then
`c⁻¹·(g⁻¹)*g⁻¹ = ε⁻¹·1`. -/
theorem smul_star_mul_self_inv_eq {g : GL n 𝔸ᶠ[E]} {c : ℚ} {ε : (integralAdeles ℤ ℚ)ˣ}
    (hg : algebraMap E 𝔸ᶠ[E] c • (star (g : Matrix n n 𝔸ᶠ[E]) * g) =
      (zhatUnitsMap E ε : 𝔸ᶠ[E]) • 1) :
    algebraMap E 𝔸ᶠ[E] (c⁻¹ : ℚ) •
        (star (↑g⁻¹ : Matrix n n 𝔸ᶠ[E]) * (↑g⁻¹ : Matrix n n 𝔸ᶠ[E])) =
      (zhatUnitsMap E ε⁻¹ : 𝔸ᶠ[E]) • 1 := by
  -- for `c = 0` the hypothesis says `0 = ε·1`, which only holds for empty `n`
  rcases eq_or_ne c 0 with rfl | hc
  · rcases isEmpty_or_nonempty n with hn | ⟨⟨i⟩⟩
    · exact Subsingleton.elim _ _
    · have h0 : (0 : 𝔸ᶠ[E]) = zhatUnitsMap E ε := by
        simpa [-coe_zhatUnitsMap] using congr_fun₂ hg i i
      have : Nontrivial 𝔸ᶠ[E] :=
        (FiniteAdeleRing.algebraMap_injective E (RingOfIntegers.not_isField E)).nontrivial
      exact absurd h0.symm (zhatUnitsMap E ε).ne_zero
  set g' : Matrix n n 𝔸ᶠ[E] := ↑g⁻¹
  -- conjugating `c·g*g = ε·1` by `g' = g⁻¹` gives `ε·g'*g' = c·1`
  have h : (zhatUnitsMap E ε : 𝔸ᶠ[E]) • (star g' * g') = algebraMap E 𝔸ᶠ[E] c • 1 := by
    rw [star_mul_self_eq] at hg ⊢
    exact smul_transpose_map_mul_mul_eq_of_mul_eq_one _ g.mul_inv hg
  -- the scalars `c⁻¹ c` and `ε⁻¹ ε` are both `1`
  have hca : algebraMap E 𝔸ᶠ[E] (c⁻¹ : ℚ) * algebraMap E 𝔸ᶠ[E] c = 1 := by
    simp [← map_mul, hc]
  have hε : (zhatUnitsMap E ε⁻¹ : 𝔸ᶠ[E]) * zhatUnitsMap E ε = 1 := by
    rw [map_inv, Units.inv_mul]
  calc algebraMap E 𝔸ᶠ[E] (c⁻¹ : ℚ) • (star g' * g')
      = (algebraMap E 𝔸ᶠ[E] (c⁻¹ : ℚ) * zhatUnitsMap E ε⁻¹) •
          ((zhatUnitsMap E ε : 𝔸ᶠ[E]) • (star g' * g')) := by
        simp only [smul_smul, mul_assoc, hε, mul_one]
    _ = (zhatUnitsMap E ε⁻¹ : 𝔸ᶠ[E]) • 1 := by
        simp only [h, smul_smul, mul_right_comm _ _ (algebraMap E 𝔸ᶠ[E] c), hca, one_mul]

variable (E n) in
/-- The **unitary similitudes with rational multipliers** `GU ⊆ GL_n(𝔸_f)`: the `g` with
`c·g*g = ε·1` for some rational `c > 0` and some `ε ∈ Ô_ℚ^×`. This is the subgroup of the unitary
similitudes whose multiplier is a rational finite idele, which can be strictly smaller than the
group of all unitary similitudes, whose multipliers are finite ideles of `E⁺`. -/
def unitarySimilitudes : Subgroup (GL n 𝔸ᶠ[E]) where
  carrier := {g | ∃ c : ℚ, 0 < c ∧ ∃ ε : (integralAdeles ℤ ℚ)ˣ,
    algebraMap E 𝔸ᶠ[E] c • (star (g : Matrix n n 𝔸ᶠ[E]) * g) = (zhatUnitsMap E ε : 𝔸ᶠ[E]) • 1}
  one_mem' := ⟨1, one_pos, 1, by simp⟩
  mul_mem' := by
    rintro g h ⟨c, hc, ε, hg⟩ ⟨c', hc', ε', hh⟩
    refine ⟨c * c', mul_pos hc hc', ε * ε', ?_⟩
    rw [star_mul_self_eq] at hg hh ⊢
    simpa only [GeneralLinearGroup.coe_mul, Units.val_mul, Rat.cast_mul, map_mul] using
      smul_transpose_map_mul_mul_mul_eq _ hg hh
  inv_mem' := by
    rintro g ⟨c, hc, ε, hg⟩
    exact ⟨c⁻¹, inv_pos.mpr hc, ε⁻¹, smul_star_mul_self_inv_eq hg⟩

theorem mem_unitarySimilitudes_iff {g : GL n 𝔸ᶠ[E]} :
    g ∈ unitarySimilitudes E n ↔ ∃ c : ℚ, 0 < c ∧ ∃ ε : (integralAdeles ℤ ℚ)ˣ,
      algebraMap E 𝔸ᶠ[E] c • (star (g : Matrix n n 𝔸ᶠ[E]) * g) =
        (zhatUnitsMap E ε : 𝔸ᶠ[E]) • 1 :=
  Iff.rfl

/-- The finite adelic unitary group `U(1_n)(𝔸_f)` consists of unitary similitudes, with `c = 1`
and `ε = 1`. -/
theorem finiteAdelicUnitaryGroup_le_unitarySimilitudes :
    finiteAdelicUnitaryGroup E n ≤ unitarySimilitudes E n := fun g hg ↦
  ⟨1, one_pos, 1, by
    simp [mem_unitaryGroup_iff'.1 (mem_unitarySubgroup_GL_iff_mem_unitaryGroup.1 hg)]⟩

/-- **Frames under unitary similitudes**: if `x` is a frame for `β` and `g ∈ GU`, then `x g` is a
frame for `c β` for some rational `c > 0`. -/
theorem IsFrameFor.exists_pos_isFrameFor_mul {β : Matrix n n E} {x g : GL n 𝔸ᶠ[E]}
    (hx : IsFrameFor E β x) (hg : g ∈ unitarySimilitudes E n) :
    ∃ c : ℚ, 0 < c ∧ IsFrameFor E ((c : E) • β) (x * g) :=
  let ⟨c, hc, _, h⟩ := hg
  ⟨c, hc, hx.mul_of_smul_star_mul_self_eq h⟩

/-- **Conjugates of unitary similitudes by a frame**: if `x` is a frame for `β`, then `x⁻¹ g x`
is a unitary similitude exactly when `c·g* β g = ε·β` for some rational `c > 0` and some
`ε ∈ Ô_ℚ^×`. So `x·GU·x⁻¹` is the group of the similitudes of the form of `β` whose multiplier is
a finite idele of `ℚ`. -/
theorem IsFrameFor.inv_mul_mul_mem_unitarySimilitudes_iff {β : Matrix n n E}
    {x g : GL n 𝔸ᶠ[E]} (hx : IsFrameFor E β x) :
    x⁻¹ * g * x ∈ unitarySimilitudes E n ↔ ∃ c : ℚ, 0 < c ∧ ∃ ε : (integralAdeles ℤ ℚ)ˣ,
      algebraMap E 𝔸ᶠ[E] c • (star (g : Matrix n n 𝔸ᶠ[E]) * β.map (algebraMap E 𝔸ᶠ[E]) * g) =
        (zhatUnitsMap E ε : 𝔸ᶠ[E]) • β.map (algebraMap E 𝔸ᶠ[E]) := by
  -- `c·y* y = ε·1` says that `y` is a frame for `c·1`
  have hframe (c : ℚ) (y : GL n 𝔸ᶠ[E]) : IsFrameFor E ((c : E) • 1) y ↔
      ∃ ε : (integralAdeles ℤ ℚ)ˣ, algebraMap E 𝔸ᶠ[E] c • (star (y : Matrix n n 𝔸ᶠ[E]) * y) =
        (zhatUnitsMap E ε : 𝔸ᶠ[E]) • 1 := by
    simp only [isFrameFor_iff, Matrix.map_smul' _ _ _ (map_mul _),
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hxy : x * (x⁻¹ * g * x) = g * x := by group
  rw [mem_unitarySimilitudes_iff]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  rw [← hframe, ← hx.mul_iff, hxy, hx.isFrameFor_mul_iff]
  simp only [Matrix.map_smul' _ _ _ (map_mul _), Matrix.mul_smul, Matrix.smul_mul]

variable (E n) in
/-- The monoid `GU⁺ ⊆ GU` of unitary similitudes `g` with integral inverse `g⁻¹ ∈ M_n(Ô)`. -/
def unitarySimilitudesPlus : Submonoid (GL n 𝔸ᶠ[E]) where
  carrier := {g | g ∈ unitarySimilitudes E n ∧
    ∀ i j, (↑g⁻¹ : Matrix n n 𝔸ᶠ[E]) i j ∈ integralAdeles (𝓞 E) E}
  one_mem' := ⟨one_mem _, fun i j ↦ by
    rw [inv_one, Units.val_one, Matrix.one_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]⟩
  mul_mem' := by
    rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    refine ⟨mul_mem hg hh, fun i j ↦ ?_⟩
    rw [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_apply]
    exact sum_mem fun k _ ↦ mul_mem (hh' i k) (hg' k j)

theorem mem_unitarySimilitudesPlus_iff {g : GL n 𝔸ᶠ[E]} :
    g ∈ unitarySimilitudesPlus E n ↔ g ∈ unitarySimilitudes E n ∧
      ∀ i j, (↑g⁻¹ : Matrix n n 𝔸ᶠ[E]) i j ∈ integralAdeles (𝓞 E) E :=
  Iff.rfl

theorem unitarySimilitudesPlus_le :
    unitarySimilitudesPlus E n ≤ (unitarySimilitudes E n).toSubmonoid :=
  fun _ hg ↦ hg.1

variable (E n) in
/-- The **principal level** `K(𝔑) = GU ∩ {g ∈ GL_n(Ô) : g ≡ 1 mod 𝔑Ô}` of an ideal `𝔑` of `𝓞 E`:
the intersection of `GU` with the principal congruence level `principalLevel E n 𝔑` of
`GL_n(𝔸_f)`. For `𝔑 = 0` it is trivial. -/
def similitudePrincipalLevel (𝔑 : Ideal (𝓞 E)) : Subgroup (GL n 𝔸ᶠ[E]) :=
  unitarySimilitudes E n ⊓ principalLevel E n 𝔑

variable (E n) in
/-- The principal level `K(𝔑)` is, by definition, `GU ⊓ principalLevel E n 𝔑`. -/
theorem similitudePrincipalLevel_def (𝔑 : Ideal (𝓞 E)) :
    similitudePrincipalLevel E n 𝔑 = unitarySimilitudes E n ⊓ principalLevel E n 𝔑 :=
  (rfl)

theorem mem_similitudePrincipalLevel_iff {𝔑 : Ideal (𝓞 E)} {g : GL n 𝔸ᶠ[E]} :
    g ∈ similitudePrincipalLevel E n 𝔑 ↔
      g ∈ unitarySimilitudes E n ∧ g ∈ principalLevel E n 𝔑 :=
  Subgroup.mem_inf

/-- **Entrywise description of the principal level**: `g ∈ K(𝔑)` exactly when `g ∈ GU`, the
entries of `g` and of `g⁻¹` are integral, and every entry of `g - 1` lies in `𝔑Ô`. -/
theorem mem_similitudePrincipalLevel_iff_forall {𝔑 : Ideal (𝓞 E)} {g : GL n 𝔸ᶠ[E]} :
    g ∈ similitudePrincipalLevel E n 𝔑 ↔ g ∈ unitarySimilitudes E n ∧
      ∃ (hg : ∀ i j, (g : Matrix n n 𝔸ᶠ[E]) i j ∈ integralAdeles (𝓞 E) E),
        (∀ i j, (↑g⁻¹ : Matrix n n 𝔸ᶠ[E]) i j ∈ integralAdeles (𝓞 E) E) ∧
          ∀ i j, (⟨_, hg i j⟩ - (1 : Matrix n n (integralAdeles (𝓞 E) E)) i j :
            integralAdeles (𝓞 E) E) ∈ completedIdeal E 𝔑 := by
  rw [mem_similitudePrincipalLevel_iff, mem_principalLevel_iff]

/-- **`K(𝔑)` is integral at every finite place**: for `κ ∈ K(𝔑)` and a finite place `w` of `E`,
the inverse transpose `(κ_wᵀ)⁻¹` of the component of `κ` at `w` lies in `GL_n(𝒪_w)`, the image of
`GL_n(𝒪_w) → GL_n(E_w)`. -/
theorem inverseTranspose_map_proj_mem_range_of_mem_similitudePrincipalLevel {𝔑 : Ideal (𝓞 E)}
    {κ : GL n 𝔸ᶠ[E]} (hκ : κ ∈ similitudePrincipalLevel E n 𝔑) {w : HeightOneSpectrum (𝓞 E)} :
    GeneralLinearGroup.inverseTranspose
        (GeneralLinearGroup.map (FiniteAdeleRing.proj E w : 𝔸ᶠ[E] →+* w.adicCompletion E) κ) ∈
      (GeneralLinearGroup.map (n := n)
        (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E))).range := by
  have hκ₀ : κ ∈ (FiniteAdeleRing.integralGL E n (R := 𝓞 E)).range := by
    rw [← principalLevel_top]
    exact principalLevel_mono E _ le_top (mem_similitudePrincipalLevel_iff.1 hκ).2
  exact (GeneralLinearGroup.inverseTranspose_mem_range_map_subtype_iff
    (w.adicCompletionIntegers E).toSubring).2 (mem_range_integralGL_iff_forall_place.1 hκ₀ w)

theorem similitudePrincipalLevel_le (𝔑 : Ideal (𝓞 E)) :
    similitudePrincipalLevel E n 𝔑 ≤ unitarySimilitudes E n :=
  inf_le_left

/-- The principal level lies in `GU⁺`: an element of `K(𝔑)` has integral inverse. -/
theorem similitudePrincipalLevel_le_unitarySimilitudesPlus (𝔑 : Ideal (𝓞 E)) :
    (similitudePrincipalLevel E n 𝔑).toSubmonoid ≤ unitarySimilitudesPlus E n := fun _ hg ↦
  let ⟨hGU, _, hinv, _⟩ :=
    mem_similitudePrincipalLevel_iff_forall.mp ((Subgroup.mem_toSubmonoid _ _).mp hg)
  mem_unitarySimilitudesPlus_iff.mpr ⟨hGU, hinv⟩

variable (E n) in
/-- `K(𝔐) ≤ K(𝔑)` whenever `𝔐 ⊆ 𝔑`. -/
theorem similitudePrincipalLevel_mono : Monotone (similitudePrincipalLevel E n) :=
  fun _ _ h ↦ inf_le_inf_left _ (principalLevel_mono E n h)

variable (E n) in
/-- At the zero ideal the principal level is trivial. -/
@[simp]
theorem similitudePrincipalLevel_bot : similitudePrincipalLevel E n ⊥ = ⊥ := by
  rw [similitudePrincipalLevel, principalLevel_bot, inf_bot_eq]

open Subgroup.Commensurable in
/-- **Unitary similitudes commensurate the principal level**: every `g ∈ GU` commensurates
`K(𝔑)`. The whole of `GL_n(𝔸_f)` commensurates `principalLevel E n 𝔑`
(`IsDedekindDomain.FiniteAdeleRing.commensurator_principalLevel_eq_top`), and an element of `GU`
commensurates `GU` itself, hence the intersection. -/
theorem unitarySimilitudes_le_commensurator_similitudePrincipalLevel (𝔑 : Ideal (𝓞 E)) :
    unitarySimilitudes E n ≤ commensurator (similitudePrincipalLevel E n 𝔑) := by
  rw [similitudePrincipalLevel_def]
  refine (le_inf (Subgroup.le_commensurator _) ?_).trans
    (Subgroup.commensurator_inf_commensurator_le_commensurator_inf _ _)
  rw [commensurator_principalLevel_eq_top]
  exact le_top

open Subgroup.Commensurable in
/-- **`GU` commensurates the principal level inside `GU`**: every element of `GU` commensurates the
trace `K(𝔑) ∩ GU` of `K(𝔑)` on `GU`, as a subgroup of `GU`. -/
@[simp]
theorem commensurator_subgroupOf_similitudePrincipalLevel_eq_top (𝔑 : Ideal (𝓞 E)) :
    commensurator ((similitudePrincipalLevel E n 𝔑).subgroupOf (unitarySimilitudes E n)) = ⊤ := by
  rw [← comap_commensurator_map (unitarySimilitudes E n).subtype_injective,
    Subgroup.subgroupOf_map_subtype, inf_of_le_left (similitudePrincipalLevel_le 𝔑), eq_top_iff]
  exact fun g _ ↦ Subgroup.mem_comap.mpr
    (unitarySimilitudes_le_commensurator_similitudePrincipalLevel 𝔑 g.property)

variable (E n) in
/-- The principal level `principalUnitaryLevel E n 𝔑` of the finite adelic unitary group is the
trace of `similitudePrincipalLevel E n 𝔑` on `U(1_n)(𝔸_f) ⊆ GU`. -/
theorem principalUnitaryLevel_eq_subgroupOf (𝔑 : Ideal (𝓞 E)) :
    principalUnitaryLevel E n 𝔑 =
      (similitudePrincipalLevel E n 𝔑).subgroupOf (finiteAdelicUnitaryGroup E n) := by
  ext g
  rw [principalUnitaryLevel_def, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf,
    similitudePrincipalLevel, Subgroup.mem_inf, principalLevel_eq_map_ker,
    and_iff_right (finiteAdelicUnitaryGroup_le_unitarySimilitudes g.property)]

/-- For nonempty `n`, if `G` has integral entries and `c G* G = ε·1` with `c ∈ ℚ` and
`ε ∈ Ô_ℚ^×`, then `c⁻¹` is an integer. -/
theorem inv_mem_range_of_smul_star_mul_self_eq [Nonempty n] {G : Matrix n n 𝔸ᶠ[E]}
    (hG : ∀ i j, G i j ∈ integralAdeles (𝓞 E) E) {c : ℚ} {ε : (integralAdeles ℤ ℚ)ˣ}
    (h : algebraMap E 𝔸ᶠ[E] c • (star G * G) = (zhatUnitsMap E ε : 𝔸ᶠ[E]) • 1) :
    c⁻¹ ∈ (algebraMap ℤ ℚ).range := by
  -- for `c = 0` the conclusion holds as `0⁻¹ = 0`
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨0, by simp⟩
  let i := Classical.arbitrary n
  have hd : algebraMap E 𝔸ᶠ[E] c * (star G * G) i i = zhatUnitsMap E ε := by
    simpa using congr_fun₂ h i i
  have hii : (star G * G) i i ∈ integralAdeles (𝓞 E) E := by
    rw [Matrix.mul_apply]
    exact sum_mem fun k _ ↦
      mul_mem (by rw [star_apply]; exact star_mem_integralAdeles_iff.2 (hG k i)) (hG k i)
  -- `c⁻¹ = (G* G)ᵢᵢ ε⁻¹` is integral
  have hc' : algebraMap E 𝔸ᶠ[E] ((c⁻¹ : ℚ) : E) = (star G * G) i i * zhatUnitsMap E ε⁻¹ := by
    rw [map_inv, Units.eq_mul_inv_iff_mul_eq, ← hd]
    simp [← mul_assoc, ← map_mul, hc]
  obtain ⟨z, hz⟩ := (algebraMap_mem_integralAdeles_iff _).1
    (by rw [hc']; exact mul_mem hii (zhatUnitsMap_mem_integralAdeles _))
  have hint : IsIntegral ℤ ((c⁻¹ : ℚ) : E) := by
    rw [← hz]
    exact RingOfIntegers.isIntegral_coe z
  exact IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_ratCast_iff.1 hint)

/-- **Elements of the principal level are frames for `1`**: every `g ∈ K(𝔑)` satisfies
`g*g = ε·1` for some `ε ∈ Ô_ℚ^×`. -/
theorem isFrameFor_one_of_mem_similitudePrincipalLevel {𝔑 : Ideal (𝓞 E)} {g : GL n 𝔸ᶠ[E]}
    (hg : g ∈ similitudePrincipalLevel E n 𝔑) : IsFrameFor E 1 g := by
  rw [isFrameFor_iff, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  rcases isEmpty_or_nonempty n with hn | hn
  · exact ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨hGU, hG, hG', -⟩ := mem_similitudePrincipalLevel_iff_forall.1 hg
  obtain ⟨c, hc, ε, h⟩ := mem_unitarySimilitudes_iff.1 hGU
  -- as `g` and `g⁻¹` are integral, `c⁻¹` and `c = (c⁻¹)⁻¹` are integers, and `c > 0` gives `c = 1`
  obtain ⟨k, hk⟩ := inv_mem_range_of_smul_star_mul_self_eq hG h
  obtain ⟨m, hm⟩ := inv_mem_range_of_smul_star_mul_self_eq hG' (smul_star_mul_self_inv_eq h)
  have hc1 : c⁻¹ = 1 := by
    rcases Rat.eq_one_or_neg_one_pair_of_mul_eq_one ⟨k, by simpa using hk⟩ ⟨m, by simpa using hm⟩
      (mul_inv_cancel₀ (inv_ne_zero hc.ne')) with h1 | h1 <;> linarith [inv_pos.2 hc, h1.1]
  refine ⟨ε, ?_⟩
  rwa [inv_eq_one.1 hc1, Rat.cast_one, map_one, one_smul] at h

variable (E n) in
/-- The subgroup `GU¹ ⊆ GL_n(𝔸_f)` of the `g` with `g* g = ε·1` for some `ε ∈ Ô_ℚ^×`: the frames
for the identity matrix. -/
def unitarySimilitudesOne : Subgroup (GL n 𝔸ᶠ[E]) where
  carrier := {g | IsFrameFor E 1 g}
  one_mem' := isFrameFor_one
  mul_mem' {x g} hx hg := by
    simpa using (IsFrameFor.mul_iff (c := 1) (g := g) hx).2 (by simpa using hg)
  inv_mem' {g} hg := by
    simpa using IsFrameFor.inv_mul hg isFrameFor_one

theorem mem_unitarySimilitudesOne_iff {g : GL n 𝔸ᶠ[E]} :
    g ∈ unitarySimilitudesOne E n ↔ IsFrameFor E 1 g :=
  Iff.rfl

/-- Conjugation by a frame `x` for `β` sends `u ∈ U(β)` to `x⁻¹ u x ∈ GU¹`, using the
diagonal embedding of `E` in its finite adeles. -/
def IsFrameFor.unitarySimilitudesOneHom {β : Matrix n n E} {x : GL n 𝔸ᶠ[E]}
    (hx : IsFrameFor E β x) : unitaryGroupOf β →* unitarySimilitudesOne E n :=
  (((MulAut.conj x)⁻¹.toMonoidHom).comp
    ((GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E])).comp (unitaryGroupOf β).subtype)).codRestrict
    _ fun u ↦ by
      have hxu : IsFrameFor E (star (u.val : Matrix n n E) * β * (u.val : Matrix n n E)) x := by
        rwa [mem_unitaryGroupOf_iff.1 u.property]
      simpa only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
        Subgroup.coe_subtype, MulAut.conj_inv_apply, mem_unitarySimilitudesOne_iff, mul_assoc]
        using hx.inv_mul_map_mul hxu

/-- On underlying elements the frame homomorphism sends `u` to `x⁻¹ u x`. -/
@[simp]
theorem IsFrameFor.coe_unitarySimilitudesOneHom {β : Matrix n n E} {x : GL n 𝔸ᶠ[E]}
    (hx : IsFrameFor E β x) (u : unitaryGroupOf β) :
    (hx.unitarySimilitudesOneHom u).val = x⁻¹ * GeneralLinearGroup.map (algebraMap E 𝔸ᶠ[E]) u.val *
      x :=
  (rfl)

/-- An element `g` of `GU¹` has `g* g = ε·1` with `ε ∈ Ô_ℚ^×`. -/
theorem exists_star_mul_self_eq_of_mem_unitarySimilitudesOne {g : GL n 𝔸ᶠ[E]}
    (hg : g ∈ unitarySimilitudesOne E n) :
    ∃ ε : (integralAdeles ℤ ℚ)ˣ, star (g : Matrix n n 𝔸ᶠ[E]) * g = (zhatUnitsMap E ε : 𝔸ᶠ[E]) • 1 :=
  let ⟨ε, hε⟩ := isFrameFor_iff.1 (mem_unitarySimilitudesOne_iff.1 hg)
  ⟨ε, by simpa using hε⟩

/-- **`GU¹ ⊆ GU`**: an element of `GU¹` is a unitary similitude with multiplier `1`. -/
theorem unitarySimilitudesOne_le_unitarySimilitudes :
    unitarySimilitudesOne E n ≤ unitarySimilitudes E n := fun _ hg ↦
  let ⟨ε, hε⟩ := exists_star_mul_self_eq_of_mem_unitarySimilitudesOne hg
  mem_unitarySimilitudes_iff.2 ⟨1, one_pos, ε, by simpa using hε⟩

/-- **`K(𝔑) ⊆ GU¹`**: the principal level consists of frames for `1`. -/
theorem similitudePrincipalLevel_le_unitarySimilitudesOne (𝔑 : Ideal (𝓞 E)) :
    similitudePrincipalLevel E n 𝔑 ≤ unitarySimilitudesOne E n :=
  fun _ hg ↦ isFrameFor_one_of_mem_similitudePrincipalLevel hg

end TauCeti
