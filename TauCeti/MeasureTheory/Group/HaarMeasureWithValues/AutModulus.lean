/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Module
public import TauCeti.MeasureTheory.Measure.CompactOpensAddContent.Integral
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Character
public import TauCeti.Topology.Algebra.Group.ContinuousAut.CompactOpenSubgroup
import TauCeti.MeasureTheory.Measure.CompactOpensAddContent.Translation

/-!
# The modulus of an automorphism with values in a ring of coefficients

Let `G` be a locally profinite group with a compact open subgroup `U₀` whose pro-order is invertible
in a semiring `A`. A continuous automorphism `φ` of `G` multiplies all `A`-valued Haar measures by
the same unit `mod_A(φ)` of `A`: `μ(φ(K)) = mod_A(φ) μ(K)` for every compact open set `K`. This is
the version with coefficients in `A` of the rational modulus `TauCeti.ContinuousAut.modulus`. If
that is `n / m`, then `mod_A(φ) m = n` in `A`.

Let `N` be a locally profinite subgroup of a topological group which has a compact open subgroup of
pro-order invertible in `A`, and let `P` be a subgroup of the normalizer of `N`. Then the modulus of
`u ↦ p u p⁻¹` on `N` is a smooth character `P →* Aˣ`. In contrast to
`Subgroup.modulusChar`, no integer `q` is chosen of which all moduli are powers. If all rational
moduli are powers of an integer `q > 1`, and `u` is a unit of `A` whose value is `q`, then the two
characters agree, where `Subgroup.modulusChar` is formed with `q` and `u`.

## Main definitions

* `TauCeti.HaarMeasureWithValues.autModulus`: the modulus `mod_A`, a homomorphism from the
  continuous automorphisms of `G` to `Aˣ`.
* `TauCeti.HaarMeasureWithValues.conjModulus`: the modulus of conjugation on a subgroup.

## Main results

* `TauCeti.HaarMeasureWithValues.apply_map`: `μ(φ(K)) = mod_A(φ) μ(K)`.
* `TauCeti.HaarMeasureWithValues.integral_congrLeftₗ`: the same as a change of variables,
  `∫ f(φ⁻¹ x) dμ(x) = mod_A(φ) ∫ f dμ`.
* `TauCeti.HaarMeasureWithValues.autModulus_conj`: on the inner automorphisms, the modulus is the
  inverse of the character of right translation.
* `TauCeti.HaarMeasureWithValues.autModulus_eq`, `TauCeti.HaarMeasureWithValues.conjModulus_eq`: the
  moduli do not depend on `U₀`.
* `TauCeti.HaarMeasureWithValues.autModulus_mul_natCast`: comparison with the rational modulus.
* `TauCeti.HaarMeasureWithValues.conjModulus_apply_of_mem`: on `N` itself, the modulus of
  conjugation is the inverse of the character of right translation.
* `TauCeti.HaarMeasureWithValues.conjModulus_apply_eq_one_of_mem`: the modulus of conjugation is
  trivial on the compact open subgroups of `N`.
* `TauCeti.HaarMeasureWithValues.isSmoothCharacter_conjModulus`: the modulus of conjugation on a
  subgroup of a topological group is a smooth character.
* `TauCeti.HaarMeasureWithValues.conjModulus_eq_modulusChar`: comparison with
  `Subgroup.modulusChar`.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, §3.1 and §3.3.
-/

public section

open TopologicalSpace
open scoped Pointwise

namespace TauCeti.HaarMeasureWithValues

variable {A G : Type*} [Group G] [TopologicalSpace G]

section Pullback

variable [AddCommMonoid A] [ContinuousConstSMul G G]

/-- The pullback `K ↦ μ(φ(K))` of a Haar measure `μ` along a continuous automorphism `φ`. -/
private def pullback (φ : ContinuousAut G) (μ : HaarMeasureWithValues A G) :
    HaarMeasureWithValues A G where
  toCompactOpensAddContent :=
    compactOpensAddContentRep ℕ (ContinuousAut G) A G φ⁻¹ μ.toCompactOpensAddContent
  map_smul' g K := by
    have h : φ • g • K = φ g • φ • K := CompactOpens.ext <| by
      simpa only [CompactOpens.coe_smul, ← Set.image_smul (a := φ), ContinuousAut.smul_def] using
        Set.image_smul_distrib φ g K
    refine (compactOpensAddContentRep_apply_apply _ _ _).trans <|
      .trans ?_ (compactOpensAddContentRep_apply_apply _ _ _).symm
    rw [inv_inv, h, μ.apply_smul]

private theorem pullback_apply (φ : ContinuousAut G) (μ : HaarMeasureWithValues A G)
    (K : CompactOpens G) :
    pullback φ μ K = μ (K.map φ φ.continuous φ.toHomeomorph.isOpenMap) := by
  rw [pullback, compactOpensAddContentRep_apply_apply, inv_inv,
    ContinuousAut.compactOpens_map_eq_smul]

end Pullback

section Aut

variable [IsTopologicalGroup G] [Semiring A] {U₀ : OpenSubgroup G}
  (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder A U₀)

/-- Pulling back along `φ` multiplies every Haar measure by the normalised volume of `φ(U₀)`. -/
private theorem pullback_eq_smul (φ : ContinuousAut G) (μ : HaarMeasureWithValues A G) :
    pullback φ μ = normalized A U₀ hU₀ h
      ((U₀.toCompactOpens hU₀).map φ φ.continuous φ.toHomeomorph.isOpenMap) • μ :=
  ext_of_apply_toCompactOpens_eq hU₀ h <| by
    rw [pullback_apply, toCompactOpensAddContent_smul, CompactOpensAddContent.smul_apply,
      smul_eq_mul, μ.apply_eq_normalized_mul hU₀ h]

variable (A) in
/-- The **modulus with coefficients** `mod_A : ContinuousAut G →* Aˣ`: a continuous automorphism `φ`
multiplies the volumes of all `A`-valued Haar measures by `mod_A(φ)` (`apply_map`). It is computed
as the volume of `φ(U₀)` for the measure normalised on a compact open subgroup `U₀` of invertible
pro-order, and does not depend on that choice (`autModulus_eq`). -/
noncomputable def autModulus : ContinuousAut G →* Aˣ :=
  MonoidHom.toHomUnits
    { toFun φ := normalized A U₀ hU₀ h
        ((U₀.toCompactOpens hU₀).map φ φ.continuous φ.toHomeomorph.isOpenMap)
      map_one' := by
        rw [ContinuousAut.compactOpens_map_eq_smul, one_smul, normalized_apply_self]
      map_mul' φ ψ := by
        have key := congr($(pullback_eq_smul hU₀ h φ (normalized A U₀ hU₀ h))
          ((U₀.toCompactOpens hU₀).map ψ ψ.continuous ψ.toHomeomorph.isOpenMap))
        rw [pullback_apply, toCompactOpensAddContent_smul, CompactOpensAddContent.smul_apply,
          smul_eq_mul] at key
        rw [← key]
        simp only [ContinuousAut.compactOpens_map_eq_smul, mul_smul] }

/-- The modulus of `φ` is the normalised volume of `φ(U₀)`. -/
theorem coe_autModulus_apply (φ : ContinuousAut G) :
    (autModulus A hU₀ h φ : A) = normalized A U₀ hU₀ h
      ((U₀.toCompactOpens hU₀).map φ φ.continuous φ.toHomeomorph.isOpenMap) :=
  (rfl)

/-- **The modulus scales Haar measures**: `μ(φ(K)) = mod_A(φ) μ(K)`. -/
theorem apply_map (φ : ContinuousAut G) (μ : HaarMeasureWithValues A G) (K : CompactOpens G) :
    μ (K.map φ φ.continuous φ.toHomeomorph.isOpenMap) = autModulus A hU₀ h φ * μ K := by
  rw [← pullback_apply, pullback_eq_smul hU₀ h, toCompactOpensAddContent_smul,
    CompactOpensAddContent.smul_apply, smul_eq_mul, coe_autModulus_apply]

/-- The modulus scales the volumes of compact open subgroups: `μ(φ(U)) = mod_A(φ) μ(U)`. -/
theorem apply_smul_toCompactOpens (φ : ContinuousAut G) (μ : HaarMeasureWithValues A G)
    (U : CompactOpenSubgroup G) :
    μ ((φ • U).toOpenSubgroup.toCompactOpens (φ • U).isCompact) =
      autModulus A hU₀ h φ * μ (U.toOpenSubgroup.toCompactOpens U.isCompact) := by
  rw [← apply_map]
  refine congrArg _ (CompactOpens.ext ?_)
  rw [CompactOpens.coe_map, OpenSubgroup.coe_toCompactOpens, OpenSubgroup.coe_toCompactOpens]
  exact ContinuousAut.coe_smul_compactOpenSubgroup φ U

open LocallyConstant in
/-- **Change of variables along an automorphism**: `∫ f(φ⁻¹ x) dμ(x) = mod_A(φ) ∫ f dμ`. -/
theorem integral_congrLeftₗ [T2Space G] {A : Type*} [CommSemiring A] {M : Type*}
    [AddCommMonoid M] [Module A M] (h : HasUnitProOrder A U₀) (φ : ContinuousAut G)
    (μ : HaarMeasureWithValues A G) (f : compactlySupported A G M) :
    μ.integral (compactlySupported.congrLeftₗ A M φ.toHomeomorph f) =
      autModulus A hU₀ h φ • μ.integral f := by
  have key := CompactOpensAddContent.eq_integral_of_apply_compactOpenIndicator
    ((autModulus A hU₀ h φ : A) • μ.toCompactOpensAddContent)
    (μ.integral ∘ₗ (compactlySupported.congrLeftₗ A M φ.toHomeomorph).toLinearMap) fun K m ↦ ?_
  · rw [Units.smul_def, ← CompactOpensAddContent.integral_smul_measure, ← key]
    rfl
  · have hK : compactlySupported.congrLeftₗ A M φ.toHomeomorph
        ⟨compactOpenIndicator K m, compactOpenIndicator_mem_compactlySupported K m⟩ =
          ⟨compactOpenIndicator (K.map φ φ.continuous φ.toHomeomorph.isOpenMap) m,
            compactOpenIndicator_mem_compactlySupported _ m⟩ := by
      ext x
      have hmem : x ∈ K.map φ φ.continuous φ.toHomeomorph.isOpenMap ↔
          φ.toHomeomorph.symm x ∈ K := by
        rw [← SetLike.mem_coe, CompactOpens.coe_map]
        exact φ.toHomeomorph.toEquiv.image_eq_preimage_symm K ▸ .rfl
      rw [compactlySupported.congrLeftₗ_apply]
      by_cases hx : φ.toHomeomorph.symm x ∈ K
      · rw [compactOpenIndicator_of_mem hx, compactOpenIndicator_of_mem (hmem.2 hx)]
      · rw [compactOpenIndicator_of_notMem hx, compactOpenIndicator_of_notMem (mt hmem.1 hx)]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hK,
      CompactOpensAddContent.integral_compactOpenIndicator, apply_map hU₀ h,
      CompactOpensAddContent.smul_apply, smul_eq_mul]

/-- The modulus does not depend on the compact open subgroup of invertible pro-order used to compute
it. -/
theorem autModulus_eq {U₁ : OpenSubgroup G} (hU₁ : IsCompact (U₁ : Set G))
    (h₁ : HasUnitProOrder A U₁) : autModulus A hU₀ h = autModulus A hU₁ h₁ := by
  ext φ
  rw [coe_autModulus_apply hU₁, apply_map hU₀ h, normalized_apply_self, mul_one]

/-- **The modulus of an inner automorphism**: conjugation by `g` scales volumes by the inverse of
the character of right translation at `g`. -/
theorem autModulus_conj (g : G) : autModulus A hU₀ h (ContinuousAut.conj g) =
    (rightTranslationCharacter A hU₀ h g)⁻¹ := by
  have key := apply_smul_toCompactOpens hU₀ h (ContinuousAut.conj g) (normalized A U₀ hU₀ h)
    ⟨U₀, hU₀⟩
  rw [ContinuousAut.toCompactOpens_conj_smul_compactOpenSubgroup, apply_op_smul hU₀ h, apply_smul,
    normalized_apply_self, mul_one, mul_one] at key
  rw [← map_inv]
  exact Units.ext key.symm

end Aut

section Rational

variable [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] [Semiring A] {U₀ : OpenSubgroup G}
  (hU₀ : IsCompact (U₀ : Set G)) (h : HasUnitProOrder A U₀)

/-- **Comparison with the rational modulus.** If the rational modulus of `φ` is `n / m`, then the
modulus with coefficients satisfies `mod_A(φ) m = n`. -/
theorem autModulus_mul_natCast {φ : ContinuousAut G} {m n : ℕ}
    (hφ : ContinuousAut.modulus G φ = n / m) : (autModulus A hU₀ h φ : A) * m = n := by
  -- the rational modulus is positive, so `m` is not zero
  have hm : m ≠ 0 := by
    rintro rfl
    exact (ContinuousAut.modulus_apply_pos φ).ne' (by rw [hφ, Nat.cast_zero, div_zero])
  let U : CompactOpenSubgroup G := ⟨U₀, hU₀⟩
  have hcomm := Subgroup.Commensurable.of_isCompact_of_isOpen (φ • U).isCompact (φ • U).isOpen
    U.isCompact U.isOpen
  have hb : ((φ • U).toSubgroup.relIndex U.toSubgroup : ℚ≥0) ≠ 0 :=
    Nat.cast_ne_zero.2 hcomm.1.relIndex_ne_zero
  rw [ContinuousAut.modulus_apply_eq_indexRatio φ U.isOpen U.isCompact,
    ← ContinuousAut.smul_compactOpenSubgroup_toSubgroup, Subgroup.indexRatio_def,
    div_eq_div_iff hb (Nat.cast_ne_zero.2 hm)] at hφ
  have key : U.toSubgroup.relIndex (φ • U).toSubgroup * m =
      n * (φ • U).toSubgroup.relIndex U.toSubgroup := by exact_mod_cast hφ
  have hunit : IsUnit ((φ • U).toSubgroup.relIndex U.toSubgroup : A) :=
    h.isUnit_relIndex_openSubgroup hU₀ (φ • U).toOpenSubgroup
  have hmod := apply_smul_toCompactOpens hU₀ h φ (normalized A U₀ hU₀ h) U
  rw [normalized_apply_self, mul_one] at hmod
  rw [← hmod, normalized_apply_toCompactOpens]
  refine hunit.mul_right_cancel ?_
  rw [mul_assoc, (Nat.cast_commute m _).eq, ← mul_assoc, mul_assoc (_ : A) (Ring.inverse _),
    Ring.inverse_mul_cancel _ hunit, mul_one]
  exact_mod_cast congrArg (Nat.cast (R := A)) key

/-- An automorphism with rational modulus `1` has modulus `1` with any coefficients. -/
theorem autModulus_apply_eq_one {φ : ContinuousAut G} (hφ : ContinuousAut.modulus G φ = 1) :
    autModulus A hU₀ h φ = 1 :=
  Units.ext <| by simpa using autModulus_mul_natCast hU₀ h (m := 1) (n := 1) (by simpa)

/-- If the rational modulus of `φ` is `q ^ k` for a natural number `q` whose image in `A` is the
unit `u`, then the modulus with coefficients is `u ^ k`. -/
theorem autModulus_apply_eq_zpow {φ : ContinuousAut G} {q : ℕ} {u : Aˣ}
    (hu : (u : A) = q) {k : ℤ} (hφ : ContinuousAut.modulus G φ = (q : ℚ≥0) ^ k) :
    autModulus A hU₀ h φ = u ^ k := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · refine Units.ext ?_
    simpa [hu] using autModulus_mul_natCast hU₀ h (m := 1) (n := q ^ n) (by simpa)
  · rw [zpow_neg, eq_inv_iff_mul_eq_one]
    refine Units.ext ?_
    simpa [hu] using
      autModulus_mul_natCast hU₀ h (m := q ^ n) (n := 1) (by simpa using hφ)

end Rational

/-! ### Conjugation on a subgroup -/

section Conj

variable [SeparatelyContinuousMul G] [Semiring A] {N P : Subgroup G} [IsTopologicalGroup N]
  (hP : P ≤ Subgroup.normalizer (N : Set G)) {U₀ : OpenSubgroup N}
  (hU₀ : IsCompact (U₀ : Set N)) (h : HasUnitProOrder A U₀)

variable (A) in
/-- The **conjugation modulus with coefficients** of a subgroup `N` of `G` with a compact open
subgroup `U₀` of invertible pro-order, as a character of a subgroup `P` of the normalizer of `N`:
the modulus of `u ↦ p u p⁻¹` on `N`. -/
noncomputable def conjModulus : P →* Aˣ :=
  (autModulus A hU₀ h).comp (N.normalizerConjHom.comp (Subgroup.inclusion hP))

/-- The conjugation modulus is the modulus of conjugation. -/
theorem conjModulus_apply (p : P) :
    conjModulus A hP hU₀ h p =
      autModulus A hU₀ h (N.normalizerConj (Subgroup.inclusion hP p)) := by
  rw [conjModulus, MonoidHom.comp_apply, MonoidHom.comp_apply, N.normalizerConjHom_apply]

/-- The conjugation modulus does not depend on the compact open subgroup of invertible pro-order
used to compute it. -/
theorem conjModulus_eq {U₁ : OpenSubgroup N} (hU₁ : IsCompact (U₁ : Set N))
    (h₁ : HasUnitProOrder A U₁) : conjModulus A hP hU₀ h = conjModulus A hP hU₁ h₁ := by
  rw [conjModulus, conjModulus, autModulus_eq hU₀ h hU₁ h₁]

/-- On the elements of `N`, the conjugation modulus is the inverse of the character of right
translation of `N`. -/
theorem conjModulus_apply_of_mem {p : P} (hp : (p : G) ∈ N) :
    conjModulus A hP hU₀ h p = (rightTranslationCharacter A hU₀ h ⟨p, hp⟩)⁻¹ := by
  rw [conjModulus_apply, N.normalizerConj_eq_conj (g := Subgroup.inclusion hP p) hp,
    autModulus_conj]
  -- `Subgroup.inclusion hP p` has by definition the same underlying element as `p`
  rfl

/-- The conjugation modulus with coefficients is trivial on the elements of `N` that lie in a
compact open subgroup of `N`. The pro-order of that subgroup need not be invertible. -/
theorem conjModulus_apply_eq_one_of_mem {U : CompactOpenSubgroup N} {p : P} (hp : (p : G) ∈ N)
    (hpU : ⟨p, hp⟩ ∈ U) : conjModulus A hP hU₀ h p = 1 := by
  rw [conjModulus_apply_of_mem hP hU₀ h hp, inv_eq_one]
  exact rightTranslationCharacter_apply_of_mem hU₀ h (U₁ := U.toOpenSubgroup) U.isCompact hpU

end Conj

section ConjSmooth

variable [IsTopologicalGroup G] [Semiring A] {N P : Subgroup G}
  (hP : P ≤ Subgroup.normalizer (N : Set G)) {U₀ : OpenSubgroup N}
  (hU₀ : IsCompact (U₀ : Set N)) (h : HasUnitProOrder A U₀)

/-- The conjugation modulus with coefficients is a smooth character: the elements of `P` close to
`1` normalize `U₀`. -/
theorem isSmoothCharacter_conjModulus : IsSmoothCharacter (conjModulus A hP hU₀ h) := by
  let U : CompactOpenSubgroup N := ⟨U₀, hU₀⟩
  refine isSmoothCharacter_iff.2 (Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_)
  have hc : Continuous (Subgroup.inclusion hP) := continuous_inclusion hP
  filter_upwards [(hc.tendsto' 1 1 (map_one _)).eventually
    U.eventually_normalizerConj_smul_eq] with p hp
  have key := apply_smul_toCompactOpens hU₀ h (N.normalizerConj (Subgroup.inclusion hP p))
    (normalized A U₀ hU₀ h) U
  simp only [hp] at key
  rw [normalized_apply_self, mul_one] at key
  rw [SetLike.mem_coe, MonoidHom.mem_ker, conjModulus_apply]
  exact Units.ext key.symm

end ConjSmooth

section ConjRational

variable [SeparatelyContinuousMul G] [Semiring A] {N P : Subgroup G} [NonarchimedeanGroup N]
  [WeaklyLocallyCompactSpace N] (hP : P ≤ Subgroup.normalizer (N : Set G)) {U₀ : OpenSubgroup N}
  (hU₀ : IsCompact (U₀ : Set N)) (h : HasUnitProOrder A U₀)

/-- The conjugation modulus with coefficients is trivial where the rational one is. -/
theorem conjModulus_apply_eq_one {p : P} (hp : N.conjModulus (Subgroup.inclusion hP p) = 1) :
    conjModulus A hP hU₀ h p = 1 := by
  rw [conjModulus_apply]
  exact autModulus_apply_eq_one hU₀ h (by rwa [← Subgroup.conjModulus_apply])

/-- If the rational conjugation modulus takes values in the powers of `q`, and the image of `q` in
`A` is the unit `u`, then the conjugation modulus with coefficients is `Subgroup.modulusChar`. -/
theorem conjModulus_eq_modulusChar {q : ℕ} (hq : 1 < q)
    (hN : ∀ p : P, ∃ k : ℤ, N.conjModulus (Subgroup.inclusion hP p) = (q : ℚ≥0) ^ k) {u : Aˣ}
    (hu : (u : A) = q) : conjModulus A hP hU₀ h = N.modulusChar hP hq hN u :=
  MonoidHom.ext fun p ↦ by
    obtain ⟨k, hk⟩ := hN p
    rw [Subgroup.modulusChar_apply_of_conjModulus_eq hP hq hN u hk, conjModulus_apply]
    exact autModulus_apply_eq_zpow hU₀ h hu (by rwa [← Subgroup.conjModulus_apply])

end ConjRational

end TauCeti.HaarMeasureWithValues
