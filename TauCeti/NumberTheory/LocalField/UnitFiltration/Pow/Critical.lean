/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.UnitFiltration.Pow.Basic
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Uniformizer
import TauCeti.NumberTheory.LocalField.IntegerRing.Quotient
import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
import TauCeti.RingTheory.RootsOfUnity.Basic
import TauCeti.RingTheory.Valuation.PowSubPow

/-!
# Power maps at the critical depth of the unit filtration

Write `Uᵢ` for the units congruent to one modulo the `i`th power of the maximal ideal.
At the critical depth `v_K(p) = (p - 1)i > 0`, the two terms `px` and `x^p` in
`(1 + x)^p - 1` can have equal valuation. The image of `Uᵢ` under the power map lies in
`U_{pi}` and contains `U_{pi+1}`, but can miss classes in between.

`relIndex_map_powMonoidHom_unitFiltration_of_natCastValuation_eq` computes the index as
the number of `p`th roots of unity in the field. The source and target graded pieces have
the same size, and the kernel on the graded pieces comes entirely from roots of unity
because powering is bijective one step deeper. For `p = 3` and absolute ramification
index two, this bounds the last possible inertia image in an elementary abelian extension.
The cube criterion below identifies the obstruction explicitly in residue coordinates.

The proof uses `Valuation.map_pow_sub_one_sub_pow_le` for the binomial error and
`map_powMonoidHom_unitFiltration_of_prime` for lifting beyond the critical depth.

## References

* I. Fesenko and S. Vostokov, *Local Fields and Their Extensions*, second edition,
  Chapter I, (5.7)–(5.8).
-/

public section

open ValuativeRel IsNonarchimedeanLocalField IsLocalRing

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p i : ℕ}

/-- If `p ∈ 𝓂[K] ^ ((p - 1) * i)`, a `p`th power belongs to `U_{pi}` precisely when
its base belongs to `Uᵢ`. In characteristic `p` this holds at every depth. -/
theorem comap_powMonoidHom_unitFiltration_mul_of_prime_of_mem (hp : p.Prime)
    (hi : (p : 𝒪[K]) ∈ 𝓂[K] ^ ((p - 1) * i)) :
    (unitFiltration K (p * i)).comap (powMonoidHom p) = unitFiltration K i := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  set γ := valuation K (π : K) ^ i
  have hγ : valuation K (p : K) ≤ γ ^ (p - 1) := by
    rw [← pow_mul, mul_comm i]
    simpa using (mem_maximalIdeal_pow_iff_valuation_le hπ _).mp hi
  ext z
  suffices valuation K (z : K) = 1 →
      (valuation K ((z : K) ^ p - 1) ≤ γ ^ p ↔ valuation K ((z : K) - 1) ≤ γ) by
    simpa [mem_unitFiltration_iff_valuation_le hπ, hp.ne_zero, mul_comm p i, pow_mul, γ]
  intro hz
  have hle := (valuation K).map_sub_le hz.le (map_one _).le
  have h := (valuation K).map_pow_sub_one_sub_pow_le hp hle
  constructor
  · intro hzpow
    by_contra! hgt
    have hlt : valuation K (p : K) < valuation K ((z : K) - 1) ^ (p - 1) :=
      hγ.trans_lt (pow_lt_pow_left₀ hgt zero_le (Nat.sub_ne_zero_of_lt hp.one_lt))
    have heq := (valuation K).map_eq_of_sub_lt (h.trans_lt (by
      rw [map_pow, ← pow_sub_one_mul hp.ne_zero]
      exact mul_lt_mul_of_pos_right hlt (zero_le.trans_lt hgt)))
    rw [heq, map_pow] at hzpow
    exact hzpow.not_gt (pow_lt_pow_left₀ hgt zero_le hp.ne_zero)
  · intro hz'
    have herr := h.trans (mul_le_mul' hγ hz')
    rw [pow_sub_one_mul hp.ne_zero] at herr
    have hpow : valuation K (((z : K) - 1) ^ p) ≤ γ ^ p := by
      rw [map_pow]
      exact pow_le_pow_left₀ zero_le hz' p
    simpa only [sub_add_cancel] using (valuation K).map_add_le herr hpow

/-- At or below the critical depth, a `p`th power belongs to `U_{pi}` precisely when
its base belongs to `Uᵢ`. This includes arbitrary elements of `Kˣ`. -/
theorem comap_powMonoidHom_unitFiltration_mul_of_prime (hp : p.Prime) (hpK : (p : K) ≠ 0)
    (hi : (p - 1) * i ≤ natCastValuation K p hpK) :
    (unitFiltration K (p * i)).comap (powMonoidHom p) = unitFiltration K i := by
  apply comap_powMonoidHom_unitFiltration_mul_of_prime_of_mem hp
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  rw [mem_maximalIdeal_pow_iff_valuation_le hπ, Subring.coe_natCast,
    valuation_natCast_eq_pow hπ p hpK]
  exact pow_le_pow_right_of_le_one (Valuation.integer.v_irreducible_lt_one hπ).le hi

/-- One step after the critical depth, the image fills the next target step. -/
theorem map_powMonoidHom_unitFiltration_succ_of_natCastValuation_eq
    (hp : p.Prime) (hpK : (p : K) ≠ 0) (hi : natCastValuation K p hpK = (p - 1) * i) :
    (unitFiltration K (i + 1)).map (powMonoidHom p) = unitFiltration K (p * i + 1) := by
  have hlt : natCastValuation K p hpK < (p - 1) * (i + 1) := by
    rw [hi, Nat.mul_succ]
    exact Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt hp.one_lt)
  rw [map_powMonoidHom_unitFiltration_of_prime hp hpK hlt, hi, add_right_comm,
    ← one_add_mul, Nat.add_sub_cancel' hp.one_le]

/-- At critical depth the index of the `p`th powers of `Uᵢ` in `U_{pi}` is
exactly the number of `p`th roots of unity in `K`. -/
theorem relIndex_map_powMonoidHom_unitFiltration_of_natCastValuation_eq
    (hp : p.Prime) (hpK : (p : K) ≠ 0) (hi : natCastValuation K p hpK = (p - 1) * i) :
    ((unitFiltration K i).map (powMonoidHom p)).relIndex (unitFiltration K (p * i)) =
      Nat.card (rootsOfUnity p K) := by
  let f : Kˣ →* Kˣ := powMonoidHom p
  have hpre := comap_powMonoidHom_unitFiltration_mul_of_prime hp hpK hi.ge
  have hker : f.ker ≤ unitFiltration K i := by
    rw [← hpre]
    exact MonoidHom.ker_le_comap _ _
  have hdis : Disjoint (unitFiltration K (i + 1)) f.ker := by
    rw [← rootsOfUnity_eq_ker]
    apply Disjoint.symm
    apply disjoint_rootsOfUnity_unitFiltration_of_prime hp hpK
    rw [hi, Nat.mul_succ]
    exact Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt hp.one_lt)
  have hcard := Subgroup.relIndex_mul_card (unitFiltration K (i + 1)) f.ker
  rw [hdis.eq_bot, Subgroup.card_bot, mul_one] at hcard
  have hpos : (unitFiltration K (i + 1)).relIndex (unitFiltration K i) ≠ 0 := by
    cases i <;> exact Subgroup.relIndex_ne_zero
  -- Compare the indices through the image in the target and through the kernel in the source.
  have hle : unitFiltration K (i + 1) ≤ unitFiltration K i := unitFiltration_antitone i.le_succ
  have hmap : (unitFiltration K i).map f ≤ unitFiltration K (p * i) :=
    Subgroup.map_le_iff_le_comap.mpr hpre.ge
  have heq := Subgroup.relIndex_mul_relIndex _ _ _ (Subgroup.map_mono (f := f) hle) hmap
  have htarget : ((unitFiltration K (i + 1)).map f).relIndex (unitFiltration K (p * i)) =
      (unitFiltration K (i + 1)).relIndex (unitFiltration K i) := by
    rw [map_powMonoidHom_unitFiltration_succ_of_natCastValuation_eq hp hpK hi]
    -- At depth zero both quotients have size q - 1. At positive depths each has size q.
    rcases Nat.eq_zero_or_pos i with rfl | hi₀
    · rw [Nat.mul_zero]
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hp.pos hi₀).ne'
    rw [hj]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi₀.ne'
    rw [relIndex_unitFiltration_succ_succ, relIndex_unitFiltration_succ_succ]
  rw [htarget, Subgroup.relIndex_map_map, sup_eq_left.mpr hker] at heq
  have hsource := Subgroup.relIndex_mul_relIndex _ _ _ le_sup_left (sup_le hle hker)
  rw [Subgroup.relIndex_sup_left, hcard, mul_comm] at hsource
  rw [rootsOfUnity_eq_ker]
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero fun hz ↦
    hpos (heq.symm.trans (by rw [hz, zero_mul]))) (heq.trans hsource.symm)

/-- At the critical depth `v_K(p) = (p - 1)i`, if the image of `Uᵢ` has exponent dividing
`p`, the image of `U_{pi}` has order dividing `p`. This applies in particular to unit
reciprocity in an elementary abelian extension. -/
theorem natCard_map_unitFiltration_dvd_of_pow_eq_one {G : Type*} [Group G]
    (hp : p.Prime) (hpK : (p : K) ≠ 0) (hi : natCastValuation K p hpK = (p - 1) * i)
    {φ : Kˣ →* G} (hφ : ∀ x ∈ unitFiltration K i, φ x ^ p = 1) :
    Nat.card ((unitFiltration K (p * i)).map φ) ∣ p := by
  have hle : (unitFiltration K i).map (powMonoidHom p) ≤ φ.ker := by
    rintro _ ⟨x, hx, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow]
    exact hφ x hx
  rw [← Subgroup.relIndex_ker]
  refine (Subgroup.relIndex_dvd_of_le_left _ hle).trans ?_
  rw [relIndex_map_powMonoidHom_unitFiltration_of_natCastValuation_eq hp hpK hi]
  exact card_rootsOfUnity_dvd p

/-! ### The cubic obstruction in residue coordinates -/

/-- If `3 = θπ²`, cubing induces a map from the first to the third graded piece
by the additive polynomial `a ↦ a³ + residue(θ) a` in the coordinates given by `π`. -/
theorem unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_cube
    {π θ : 𝒪[K]} (hπ : Irreducible π) (hθ : 3 = θ * π ^ 2)
    (u : unitFiltration K 1) (w : unitFiltration K 3) (hw : (w : Kˣ) = (u : Kˣ) ^ 3) :
    let a := unitFiltrationGradedSuccEquivResidueFieldOfUniformizer (K := K) 0 π hπ
      (Additive.ofMul (QuotientGroup.mk u))
    unitFiltrationGradedSuccEquivResidueFieldOfUniformizer (K := K) 2 π hπ
      (Additive.ofMul (QuotientGroup.mk w)) = a ^ 3 + residue 𝒪[K] θ * a := by
  have hu : (unitFiltrationToIntegerUnits 1 u : 𝒪[K]) - 1 ∈ 𝓂[K] ^ 1 := by
    simpa only [coe_unitFiltrationEquivInteger] using
      TauCeti.IsLocalRing.mem_unitFiltration_iff.mp (unitFiltrationEquivInteger 1 u).property
  rw [pow_one, hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hu
  obtain ⟨b, hb⟩ := hu
  rw [mul_comm] at hb
  have hw' : (unitFiltrationToIntegerUnits 3 w : 𝒪[K]) =
      (unitFiltrationToIntegerUnits 1 u : 𝒪[K]) ^ 3 := by
    apply Subtype.ext
    simp [hw]
  have hcube : (unitFiltrationToIntegerUnits 3 w : 𝒪[K]) - 1 =
      (b ^ 3 + θ * b + θ * b ^ 2 * π) * π ^ 3 := by
    rw [hw', sub_eq_iff_eq_add.mp hb]
    linear_combination (b * π + b ^ 2 * π ^ 2) * hθ
  have hzero : residue 𝒪[K] π = 0 := (hπ.residue_eq_zero_iff_dvd π).2 dvd_rfl
  dsimp only
  rw [unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_ofMul_mk_eq_residue
    2 π hπ w _ hcube,
    unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_ofMul_mk_eq_residue
      0 π hπ u b (by simpa using hb)]
  simp [hzero]

/-- **Cube criterion at depth three.** When `v_K(3) = 2`, a unit of depth three is a cube
in `Kˣ` if and only if its third residue coordinate lies in the image of `a ↦ a³ + residue(θ) a`,
where `θ = 3/π²`. -/
theorem mem_range_powMonoidHom_three_iff_of_natCastValuation_eq_two
    (h3 : (3 : K) ≠ 0) (he : natCastValuation K 3 h3 = 2)
    {π θ : 𝒪[K]} (hπ : Irreducible π) (hθ : 3 = θ * π ^ 2) (w : unitFiltration K 3) :
    (w : Kˣ) ∈ (powMonoidHom 3 : Kˣ →* Kˣ).range ↔
      unitFiltrationGradedSuccEquivResidueFieldOfUniformizer (K := K) 2 π hπ
        (Additive.ofMul (QuotientGroup.mk w)) ∈
          Set.range (fun a : 𝓀[K] ↦ a ^ 3 + residue 𝒪[K] θ * a) := by
  have hpre : (unitFiltration K 3).comap (powMonoidHom 3) = unitFiltration K 1 :=
    comap_powMonoidHom_unitFiltration_mul_of_prime Nat.prime_three h3 (i := 1) he.ge
  constructor
  · rintro ⟨x, hx⟩
    have hx' : x ∈ unitFiltration K 1 := by
      rw [← hpre, Subgroup.mem_comap, hx]
      exact w.property
    exact ⟨_, (unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_cube
      hπ hθ ⟨x, hx'⟩ w hx.symm).symm⟩
  · -- Lift the residue solution to a principal unit, then correct its cube by a deep cube.
    rintro ⟨a, ha⟩
    obtain ⟨q, rfl⟩ :=
      (unitFiltrationGradedSuccEquivResidueFieldOfUniformizer (K := K) 0 π hπ).surjective a
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective q.toMul
    rw [← ofMul_toMul q, ← hu] at ha
    have hx : (u : Kˣ) ^ 3 ∈ unitFiltration K 3 :=
      (Subgroup.map_le_iff_le_comap.mpr hpre.ge) (Subgroup.apply_coe_mem_map _ _ u)
    let x : unitFiltration K 3 := ⟨_, hx⟩
    have heq := (unitFiltrationGradedSuccEquivResidueFieldOfUniformizer (K := K) 2 π hπ).injective
      ((unitFiltrationGradedSuccEquivResidueFieldOfUniformizer_cube hπ hθ u x rfl).trans ha)
    have hquot := QuotientGroup.eq.mp (congrArg Additive.toMul heq)
    have hd : (x : Kˣ)⁻¹ * w ∈ unitFiltration K 4 := by
      simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] using hquot
    have hdeep : (unitFiltration K 2).map (powMonoidHom 3) = unitFiltration K 4 :=
      map_powMonoidHom_unitFiltration_succ_of_natCastValuation_eq Nat.prime_three h3 (i := 1) he
    rw [← hdeep] at hd
    have hx' : (x : Kˣ) ∈ (powMonoidHom 3 : Kˣ →* Kˣ).range := ⟨u, rfl⟩
    exact (mul_mem_cancel_left (inv_mem hx')).mp (Subgroup.map_le_range _ _ hd)

end TauCeti
