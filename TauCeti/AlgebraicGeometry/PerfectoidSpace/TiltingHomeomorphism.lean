/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PerfectoidSpace.SpaTilt
import TauCeti.RingTheory.Perfectoid.Integral.ValuationLift
import TauCeti.RingTheory.Perfectoid.Pair
import TauCeti.RingTheory.Perfectoid.UniformTilt.Pair.Theta.Basic
import TauCeti.RingTheory.Perfectoid.UniformTilt.Tate
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent

/-!
# The tilting homeomorphism of adic spectra

Let `B` be a perfectoid Tate ring and `P = (B, B⁺)` a Huber pair with tilt `P♭ = (B♭, B♭⁺)`. The
tilting map `spaTilt P : Spa(B, B⁺) → Spa(B♭, B♭⁺)`, which sends `x` to `x ∘ ♯`, is a topological
embedding (`TauCeti.PerfectoidSpace.isEmbedding_spaTilt`). This file proves that it is surjective.
Hence it is a homeomorphism, and it identifies the rational subsets on both sides. There is no
perfectoid base field, and `p` can be zero, invertible or neither in `B`.

A point `y` of `Spa(B♭, B♭⁺)` restricts to a valuation `≤ 1` on `B♭⁺`, the tilt of the integral
perfectoid ring `B⁺`. It lifts to a valuation on `B⁺`
(`TauCeti.Perfectoid.exists_valuation_preTilt_isEquiv`). The lift extends to `B`, because `B` is a
localisation of `B⁺`, and the extension is continuous, because the powers of a pseudouniformiser
tend to zero for `y`.

## Main results

* `TauCeti.PerfectoidSpace.surjective_spaTilt`: the tilting map is surjective.
* `TauCeti.PerfectoidSpace.isHomeomorph_spaTilt`: the tilting map is a homeomorphism.
* `TauCeti.PerfectoidSpace.image_spaTilt_mem_spaRationalFamily_iff`: a subset of `Spa(B, B⁺)` is
  rational if and only if its image in `Spa(B♭, B♭⁺)` is rational.

## References

* P. Scholze, *Perfectoid spaces*, Publ. Math. IHÉS 116 (2012), §6, Theorem 6.3, Corollary 6.7.
* P. Scholze, *Étale cohomology of diamonds*, §3, Theorem 3.12.
-/

public section

open Filter Topology TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum

namespace TauCeti.PerfectoidSpace

/-- A valuation `v ≤ 1` on the plus ring of a Tate pair for which the powers of a pseudouniformiser
`ϖ` tend to zero extends to a continuous valuation of the ambient ring. -/
private theorem exists_isContinuous_extension {B : Type*} [CommRing B]
    [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B] (P : Pair B) {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] (v : Valuation P.plus Γ) (hle : ∀ a, v a ≤ 1) {ϖ : P.plus}
    (hϖ : IsPseudoUniformizer (ϖ : B)) (h0 : v ϖ ≠ 0)
    (hv : ∀ a, v a ≠ 0 → ∃ n : ℕ, v ϖ ^ n < v a) :
    ∃ w : Valuation B Γ, w.IsContinuous ∧ ∀ a : P.plus, w a = v a := by
  have hnhds : (P.plus : Set B) ∈ 𝓝 0 := P.isRingOfIntegralElements.isOpen.mem_nhds P.plus.zero_mem
  have := P.isRingOfIntegralElements.isLocalization
  have hS : (IsUnit.submonoid B).comap P.plus.subtype ≤ v.supp.primeCompl := by
    intro s hs h
    obtain ⟨u, hu⟩ := IsUnit.exists_right_inv (Submonoid.mem_comap.mp hs)
    obtain ⟨n, hn⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent hϖ.isTopologicallyNilpotent
      hnhds u
    have hmul : s * ⟨_, hn⟩ = ϖ ^ n := Subtype.ext (by
      simpa [mul_assoc] using congrArg (· * (ϖ : B) ^ n) hu)
    refine pow_ne_zero n h0 ?_
    rw [← map_pow, ← hmul, map_mul, (v.mem_supp_iff s).mp h, zero_mul]
  let w := v.extendToLocalization hS B
  have hw (a : P.plus) : w a = v a := v.extendToLocalization_apply_map_apply hS B a
  refine ⟨w, (Valuation.isContinuous_iff_forall_ne_zero w).mpr fun b hb ↦ ?_, hw⟩
  obtain ⟨k, hk⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent hϖ.isTopologicallyNilpotent
    hnhds b
  have hbk : v ⟨_, hk⟩ = w b * v ϖ ^ k := by rw [← hw, map_mul, map_pow, hw]
  obtain ⟨n, hn⟩ := hv ⟨_, hk⟩ (by rw [hbk]; exact mul_ne_zero hb (pow_ne_zero k h0))
  have hlt : v ϖ ^ n < w b :=
    hn.trans_le (hbk.trans_le (mul_le_of_le_one_right' (pow_le_one₀ zero_le (hle ϖ))))
  -- the open set `ϖ ^ n * B⁺` lies in the additive subgroup of elements of value `< w b`
  refine AddSubgroup.isOpen_of_mem_nhds (w.ltAddSubgroup (Units.mk0 _ hb)) (g := 0)
    (Filter.mem_of_superset
      (((hϖ.isUnit.pow n).isOpenMap_smul _ P.isRingOfIntegralElements.isOpen).mem_nhds
        ⟨0, P.plus.zero_mem, mul_zero _⟩) ?_)
  rintro _ ⟨a, ha, rfl⟩
  change w ((ϖ : B) ^ n * a) < w b
  rw [map_mul, map_pow, hw, hw ⟨a, ha⟩]
  exact (mul_le_of_le_one_right' (hle _)).trans_lt hlt

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [UniformSpace B]
  [IsUniformAddGroup B] [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
  [IsUniform B] [Fact (IsTopologicallyNilpotent (p : B))] [IsTateRing (uniformTilt p B)]
  [IsPerfectoidTateRing p B]

/-- The first coordinate of a generator of the kernel of `θ` has cofinal powers at every point of
the tilt: some power of it is divisible by a given pseudouniformiser. -/
private theorem exists_pow_eq_mul_of_ker_fontaineTheta [Nontrivial B] (P : Pair B)
    {ξ : WittVector p (PreTilt P.plus p)} (hξ : WittVector.fontaineTheta P.plus p ξ = 0)
    {ϖ : uniformTilt p B} (hϖ : IsPseudoUniformizer ϖ) :
    ∃ n : ℕ, ∃ z ∈ (P.tilt (p := p)).plus,
      (((Pair.tiltPlusEquivPreTilt p P).symm (ξ.coeff 0) : (P.tilt (p := p)).plus) :
        uniformTilt p B) ^ n = ϖ * z := by
  have hdvd : (p : P.plus) ∣ (ξ.coeff 0).untilt := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem,
      PreTilt.mk_untilt_eq_coeff_zero, ← WittVector.mk_fontaineTheta, hξ, map_zero]
  obtain ⟨c, hc⟩ := hdvd
  set x := (Pair.tiltPlusEquivPreTilt p P).symm (ξ.coeff 0) with hx
  have hx0 : uniformTilt.coeff p B 0 x = p * c := by
    rw [← Pair.untilt_tiltPlusEquivPreTilt, hx, RingEquiv.apply_symm_apply, hc]
    simp
  obtain ⟨u, hu⟩ := hϖ.isUnit.exists_right_inv
  obtain ⟨n, hn⟩ := exists_mul_pow_mem_of_isTopologicallyNilpotent
    (Fact.out : IsTopologicallyNilpotent (p : B))
    (P.isRingOfIntegralElements.isOpen.mem_nhds P.plus.zero_mem) (uniformTilt.coeff p B 0 u)
  refine ⟨n, u * (x : uniformTilt p B) ^ n, ?_, by rw [← mul_assoc, hu, one_mul]⟩
  have hmem {z : uniformTilt p B} (h : uniformTilt.coeff p B 0 z ∈ P.plus) :
      z ∈ (P.tilt (p := p)).plus := by
    rw [Pair.tilt_plus]
    exact uniformTilt.mem_plusSubring_iff_coeff_zero.mpr h
  refine hmem ?_
  rw [map_mul, map_pow, hx0, mul_pow, ← mul_assoc]
  exact P.plus.mul_mem hn (pow_mem c.property n)

/-- At a point of the tilt, the powers of the first coordinate of a generator of the kernel of `θ`
tend to zero. -/
private theorem exists_valuation_coeff_zero_pow_lt [Nontrivial B] (P : Pair B)
    (y : spa (P.tilt (p := p)).plus) {ξ : WittVector p (PreTilt P.plus p)}
    (hξ : WittVector.fontaineTheta P.plus p ξ = 0) {x : uniformTilt p B}
    (hx : y.val.valuation x ≠ 0) :
    ∃ n : ℕ, y.val.valuation ((Pair.tiltPlusEquivPreTilt p P).symm (ξ.coeff 0)) ^ n <
      y.val.valuation x := by
  have hy := (isContinuous_def y.val).mp ((mem_spa_iff _ _).mp y.property).1
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := uniformTilt p B)
  obtain ⟨k, z, hz, hkz⟩ := exists_pow_eq_mul_of_ker_fontaineTheta P hξ hϖ
  obtain ⟨n, hn⟩ := Valuation.exists_pow_lt_of_isTopologicallyNilpotent
    ((Valuation.isContinuous_def.mp hy x).mem_nhds (by
      rw [Set.mem_ofPred_eq, map_zero]
      exact pos_iff_ne_zero.mpr hx))
    hϖ.isTopologicallyNilpotent
  refine ⟨k * n, (?_ : _ ≤ _).trans_lt hn⟩
  rw [pow_mul]
  refine pow_le_pow_left₀ zero_le ?_ n
  rw [← map_pow, hkz, map_mul]
  exact mul_le_of_le_one_right' (valuation_le_one_of_mem_spa y.property hz)

/-- A point of `Spa(B♭, B♭⁺)` comes from a point of `Spa(B, B⁺)` on the elements of `B♭⁺`. -/
private theorem exists_valuation_coeff_zero_le_iff [Nontrivial B] (P : Pair B)
    (y : spa (P.tilt (p := p)).plus) :
    ∃ x : spa P.plus, ∀ a b : (P.tilt (p := p)).plus,
      x.val.valuation (uniformTilt.coeff p B 0 a) ≤ x.val.valuation (uniformTilt.coeff p B 0 b) ↔
        y.val.valuation a ≤ y.val.valuation b := by
  have hy := (isContinuous_def y.val).mp ((mem_spa_iff _ _).mp y.property).1
  obtain ⟨ξ, -, -, hξ⟩ :=
    P.isRingOfIntegralElements.exists_isDistinguished_mem_nonZeroDivisors_ker_fontaineTheta (p := p)
  have hξ0 : WittVector.fontaineTheta P.plus p ξ = 0 := by
    rw [← RingHom.mem_ker, hξ]
    exact Ideal.mem_span_singleton_self ξ
  let e := Pair.tiltPlusEquivPreTilt p P
  let w := y.val.valuation.comap ((P.tilt (p := p)).plus.subtype.comp
    (e.symm : PreTilt P.plus p →+* (P.tilt (p := p)).plus))
  obtain ⟨Γ, _, v, hv, hv1, heq, hbound⟩ := exists_valuation_preTilt_isEquiv hξ w
    (fun x ↦ valuation_le_one_of_mem_spa y.property (e.symm x).property)
    fun x hx ↦ exists_valuation_coeff_zero_pow_lt P y hξ0 hx
  have hvy (a b : (P.tilt (p := p)).plus) :
      v (e a).untilt ≤ v (e b).untilt ↔ y.val.valuation a ≤ y.val.valuation b := by
    simpa [w] using heq (e a) (e b)
  obtain ⟨ϖ, hϖ⟩ := (P.tilt (p := p)).isRingOfIntegralElements.exists_isPseudoUniformizer
  have hϖ' : IsPseudoUniformizer ((e ϖ).untilt : B) := by
    rw [Pair.untilt_tiltPlusEquivPreTilt]
    exact uniformTilt.isPseudoUniformizer_iff_coeff_zero.mp hϖ
  have h0 : v (e ϖ).untilt ≠ 0 := fun h ↦ (hϖ.isUnit.map y.val.valuation).ne_zero (by
    simpa using (hvy ϖ 0).mp (by rw [h]; exact zero_le))
  obtain ⟨u, huc, hu⟩ := exists_isContinuous_extension P v hv1 hϖ' h0 fun a ha ↦ by
    obtain ⟨x, hx, hxa⟩ := hbound a ha
    obtain ⟨b, rfl⟩ := e.surjective x
    replace hx : y.val.valuation b ≠ 0 := by simpa [w] using hx
    obtain ⟨n, hn⟩ := Valuation.exists_pow_lt_of_isTopologicallyNilpotent
      ((Valuation.isContinuous_def.mp hy b).mem_nhds (by
      rw [Set.mem_ofPred_eq, map_zero]
      exact pos_iff_ne_zero.mpr hx))
      hϖ.isTopologicallyNilpotent
    have h := (hvy b (ϖ ^ n)).not.mpr (by rwa [not_le, SubmonoidClass.coe_pow, map_pow])
    exact ⟨n, lt_of_lt_of_le (by simpa using h) hxa⟩
  refine ⟨⟨ofValuation u, (mem_spa_iff _ _).mpr ⟨(isContinuous_ofValuation_iff _).mpr huc,
    fun a ha ↦ ?_⟩⟩, fun a b ↦ ?_⟩
  · rw [vle_ofValuation, map_one, hu ⟨a, ha⟩]
    exact hv1 _
  · rw [valuation_le_iff, vle_ofValuation, ← hvy, ← hu, ← hu, Pair.untilt_tiltPlusEquivPreTilt,
      Pair.untilt_tiltPlusEquivPreTilt]

/-- **The tilting map is surjective** (Scholze, *Perfectoid spaces*, Corollary 6.7 (iii)): for a
perfectoid Tate ring `B`, every point of `Spa(B♭, B♭⁺)` is the tilt of a point of `Spa(B, B⁺)`. -/
theorem surjective_spaTilt (P : Pair B) : Function.Surjective (spaTilt (p := p) P) := by
  intro y
  rcases subsingleton_or_nontrivial B with hB | hB
  · have h : (1 : uniformTilt p B) = 0 := uniformTilt.ext fun n ↦ Subsingleton.elim _ _
    exact absurd ((map_one y.val.valuation).symm.trans (h ▸ map_zero _)) one_ne_zero
  obtain ⟨x, hx⟩ := exists_valuation_coeff_zero_le_iff P y
  refine ⟨x, spaTilt_eq_of_vle_iff P fun f g ↦ ?_⟩
  -- multiply `f` and `g` by a power of a pseudouniformiser to reach the plus ring of the tilt
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := uniformTilt p B)
  have hnhds := (P.tilt (p := p)).isRingOfIntegralElements.isOpen.mem_nhds
    (P.tilt (p := p)).plus.zero_mem
  obtain ⟨m, hf, hg⟩ := ((eventually_mul_pow_mem_of_isTopologicallyNilpotent
    hϖ.isTopologicallyNilpotent hnhds f).and (eventually_mul_pow_mem_of_isTopologicallyNilpotent
      hϖ.isTopologicallyNilpotent hnhds g)).exists
  have h := hx ⟨_, hf⟩ ⟨_, hg⟩
  have hxϖ : 0 < x.val.valuation (uniformTilt.coeff p B 0 ϖ) ^ m := pow_pos (pos_iff_ne_zero.mpr
    ((uniformTilt.isPseudoUniformizer_iff_coeff_zero.mp hϖ).isUnit.map x.val.valuation).ne_zero) m
  have hyϖ : 0 < y.val.valuation ϖ ^ m :=
    pow_pos (pos_iff_ne_zero.mpr (hϖ.isUnit.map y.val.valuation).ne_zero) m
  simp only [map_mul, map_pow, mul_le_mul_iff_left₀ hxϖ, mul_le_mul_iff_left₀ hyϖ] at h
  rw [← valuation_le_iff, ← valuation_le_iff]
  exact h.symm

/-- **The tilting homeomorphism** (Scholze, *Perfectoid spaces*, Corollary 6.7 (iii)) -/
theorem isHomeomorph_spaTilt (P : Pair B) : IsHomeomorph (spaTilt (p := p) P) :=
  isHomeomorph_iff_isEmbedding_surjective.mpr ⟨isEmbedding_spaTilt P, surjective_spaTilt P⟩

/-- A subset of `Spa(B, B⁺)` is rational if and only if its image under the tilting map is. -/
theorem image_spaTilt_mem_spaRationalFamily_iff (P : Pair B) {U : Set (spa P.plus)} :
    spaTilt (p := p) P '' U ∈ spaRationalFamily (P.tilt (p := p)).plus ↔
      U ∈ spaRationalFamily P.plus := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa only [(isEmbedding_spaTilt P).injective.preimage_image] using
      spaTilt_preimage_mem_spaRationalFamily P h
  · rw [← image_preimage_spaTilt_spaRationalFamily (p := p)] at h
    obtain ⟨V, hV, rfl⟩ := h
    rwa [(surjective_spaTilt P).image_preimage]

end TauCeti.PerfectoidSpace
