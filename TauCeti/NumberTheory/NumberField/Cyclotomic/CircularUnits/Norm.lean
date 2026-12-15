/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Norm
public import TauCeti.NumberTheory.NumberField.Cyclotomic.CircularUnits.Basic
import TauCeti.Data.Int.LinearCongruence
import TauCeti.NumberTheory.Cyclotomic.Basic
import TauCeti.NumberTheory.Cyclotomic.DistributionRelation
import TauCeti.RingTheory.Norm.Basic

/-!
# Norms of circular numbers and circular units

Let `K = F(μ_m) ⊆ L = F(μ_{mℓ})` be cyclotomic extensions of a field `F` over which `Φ_{mℓ}` is
irreducible (for instance `F = ℚ`), with `ℓ ∣ m`. Let `ζ ∈ L` be a primitive `mℓ`-th root of
unity and `η = ζ ^ ℓ ∈ K`. This file shows that the relative norm `N_{L/K}` carries the circular
numbers and circular units of level `mℓ` to those of level `m`, generator by generator:

* the cyclotomic ratio goes to the cyclotomic ratio with the same exponent,
  `N_{L/K}((ζ ^ b - 1) / (ζ - 1)) = (η ^ b - 1) / (η - 1)` for `b` prime to `ℓ`;
* for odd `mℓ`, the smoothed circular unit goes to the smoothed circular unit with the same
  exponent, `N_{L/K}(γ_{ζ, mℓ}(b)) = γ_{η, m}(b)`.

For a prime `ℓ ∣ m` the norm maps the circular numbers of level `mℓ` into those of level `m`, and
the circular units into the circular units. At an odd prime-power level `p ^ (a + 1) → p ^ a` with
`a ≥ 1` both maps are onto: every generator of level `p ^ a` is the norm of the generator with the
same exponent one level up. These are the norm relations that make the circular units of the
tower `F(μ_{p ^ ∞})` a norm-coherent system.

## Main results

* `TauCeti.norm_cyclotomicRatio_of_dvd`: the norm of the cyclotomic ratio.
* `TauCeti.norm_smoothedCyclotomicUnit_of_dvd`: the norm of the smoothed circular unit.
* `TauCeti.map_norm_cyclotomicNumbers_le`, `TauCeti.map_norm_cyclotomicUnits_le`: for a prime
  `ℓ ∣ m`, the norm maps circular numbers and circular units of level `mℓ` into those of level
  `m`.
* `TauCeti.map_norm_cyclotomicNumbers`, `TauCeti.map_norm_cyclotomicUnits`: for an odd prime `p`
  and `a ≥ 1`, the norm maps the circular numbers, and in characteristic zero the circular units,
  of level `p ^ (a + 1)` onto those of level `p ^ a`.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*,
  arXiv:2309.15692v2, §10.2 and §§12.3–12.4.
* L. C. Washington, *Introduction to Cyclotomic Fields*, §8.1.
-/

public section

open NumberField Polynomial

namespace TauCeti

variable {F K L : Type*} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
  [IsScalarTower F K L]

/-- A unit of `K` that is the norm of an element of `L` lying in a subgroup `H` of `Lˣ` lies in
the image of `H` under the norm. -/
private theorem mem_map_norm_of_norm_eq [FiniteDimensional K L] {H : Subgroup Lˣ} {x : L}
    (hx : ∀ v : Lˣ, (v : L) = x → v ∈ H) {u : Kˣ} (hu : Algebra.norm K x = u) :
    u ∈ H.map (Units.map (Algebra.norm K : L →* K)) := by
  have hx0 : x ≠ 0 := Algebra.norm_ne_zero_iff.1 (hu ▸ u.ne_zero)
  exact ⟨Units.mk0 x hx0, hx _ rfl, Units.ext (by simp [hu])⟩

section Dvd

variable {m ℓ : ℕ} [NeZero m] [IsCyclotomicExtension {m} F K] [IsCyclotomicExtension {m * ℓ} F L]
  {ζ : L} {η : K}

/-- **The norm of the cyclotomic ratio.** For `K = F(μ_m) ⊆ L = F(μ_{mℓ})` with `ℓ ∣ m`, a
primitive `mℓ`-th root of unity `ζ ∈ L` and `η = ζ ^ ℓ`,
`N_{L/K}((ζ ^ b - 1) / (ζ - 1)) = (η ^ b - 1) / (η - 1)` for every `b` prime to `ℓ`. -/
theorem norm_cyclotomicRatio_of_dvd (hirr : Irreducible (cyclotomic (m * ℓ) F))
    (hζ : IsPrimitiveRoot ζ (m * ℓ)) (hη : algebraMap K L η = ζ ^ ℓ) (hdvd : ℓ ∣ m) {b : ℕ}
    (hb : b.Coprime ℓ) : Algebra.norm K (cyclotomicRatio ζ b) = cyclotomicRatio η b := by
  have : IsCyclotomicExtension {m * ℓ} K L := IsCyclotomicExtension.tower_top F K L
  have := IsCyclotomicExtension.finiteDimensional {m * ℓ} K L
  rw [cyclotomicRatio_def, cyclotomicRatio_def, ← neg_div_neg_eq, neg_sub, neg_sub,
    div_eq_mul_inv, map_mul, Algebra.norm_inv, hζ.norm_one_sub_pow_of_dvd hirr hη hdvd hb,
    hζ.norm_one_sub_of_dvd hirr hη hdvd, ← div_eq_mul_inv, ← neg_div_neg_eq, neg_sub, neg_sub]

/-- **The norm of the smoothed circular unit.** For `K = F(μ_m) ⊆ L = F(μ_{mℓ})` with `ℓ ∣ m` and
`mℓ` odd, a primitive `mℓ`-th root of unity `ζ ∈ L` and `η = ζ ^ ℓ`, the norm of the smoothed
circular unit `γ_{ζ, mℓ}(b)` is `γ_{η, m}(b)` for every `b` prime to `ℓ`. -/
theorem norm_smoothedCyclotomicUnit_of_dvd (hirr : Irreducible (cyclotomic (m * ℓ) F))
    (hζ : IsPrimitiveRoot ζ (m * ℓ)) (hη : algebraMap K L η = ζ ^ ℓ) (hdvd : ℓ ∣ m)
    (hodd : Odd (m * ℓ)) {b : ℕ} (hb : b.Coprime ℓ) :
    Algebra.norm K (smoothedCyclotomicUnit ζ (m * ℓ) b) = smoothedCyclotomicUnit η m b := by
  have : IsCyclotomicExtension {m * ℓ} K L := IsCyclotomicExtension.tower_top F K L
  have := IsCyclotomicExtension.finiteDimensional {m * ℓ} K L
  have hηm : η ^ m = 1 := (algebraMap K L).injective (by
    rw [map_pow, hη, ← pow_mul, mul_comm, hζ.pow_eq_one, map_one])
  have hh := Int.two_mul_add_one_ediv_two_modEq hodd.natCast
  have hhm : 2 * (((m * ℓ : ℕ) + 1) / 2 : ℤ) ≡ 1 [ZMOD m] :=
    Int.ModEq.of_mul_right ℓ (by rwa [Nat.cast_mul] at hh)
  -- The norm of the phase `ζ` is `η`, since `ℓ` is odd.
  have hnorm : Algebra.norm K ζ = η := by
    simpa [(Nat.odd_mul.1 hodd).2.add_one.neg_one_pow] using
      hζ.norm_of_dvd hirr hη hdvd
  rw [smoothedCyclotomicUnit_eq_zpow_mul hζ.pow_eq_one hh,
    smoothedCyclotomicUnit_eq_zpow_mul hηm hhm, map_mul, Algebra.norm_zpow, hnorm,
    norm_cyclotomicRatio_of_dvd hirr hζ hη hdvd hb]

/-- **The norm maps circular numbers to circular numbers.** For `K = F(μ_m) ⊆ L = F(μ_{mℓ})` with
`ℓ` a prime dividing `m`, a primitive `mℓ`-th root of unity `ζ ∈ L` and `η = ζ ^ ℓ`, the norm
`N_{L/K}` maps the circular numbers of `ζ` into those of `η`. -/
theorem map_norm_cyclotomicNumbers_le [hℓ : Fact ℓ.Prime]
    (hirr : Irreducible (cyclotomic (m * ℓ) F)) (hζ : IsPrimitiveRoot ζ (m * ℓ))
    (hη : algebraMap K L η = ζ ^ ℓ) (hdvd : ℓ ∣ m) :
    (cyclotomicNumbers ζ (m * ℓ)).map (Units.map (Algebra.norm K : L →* K)) ≤
      cyclotomicNumbers η m := by
  have : IsCyclotomicExtension {m * ℓ} K L := IsCyclotomicExtension.tower_top F K L
  have := IsCyclotomicExtension.finiteDimensional {m * ℓ} K L
  have hfin := IsCyclotomicExtension.finrank_eq_of_dvd K L hirr hdvd
  have hηm : η ^ m = 1 := (algebraMap K L).injective (by
    rw [map_pow, hη, ← pow_mul, mul_comm, hζ.pow_eq_one, map_one])
  have hη0 : η ≠ 0 := fun h ↦ by simp [h, NeZero.ne m] at hηm
  rw [Subgroup.map_le_iff_le_comap]
  refine cyclotomicNumbers_le ?_ (fun u hu ↦ ?_) (fun u b _ _ hu ↦ ?_) <;> rw [Subgroup.mem_comap]
  · -- `N(-1) = (-1) ^ ℓ`.
    rw [show Units.map (Algebra.norm K : L →* K) (-1) = (-1) ^ ℓ from
      Units.ext (by simp [Algebra.norm_neg, hfin])]
    exact pow_mem (neg_one_mem_cyclotomicNumbers η m) ℓ
  · -- `N(ζ) = (-1) ^ (ℓ + 1) * η`.
    rw [show Units.map (Algebra.norm K : L →* K) u = (-1) ^ (ℓ + 1) * Units.mk0 η hη0 from
      Units.ext (by simpa [hu] using hζ.norm_of_dvd hirr hη hdvd)]
    exact mul_mem (pow_mem (neg_one_mem_cyclotomicNumbers η m) _)
      (mem_cyclotomicNumbers_of_val_eq_pow m (k := 1) (by simp))
  · by_cases hℓb : ℓ ∣ b
    · -- If `b = ℓ * c`, then `1 - ζ ^ b = 1 - η ^ c` lies in `K`, and its norm is its `ℓ`-th power.
      obtain ⟨c, rfl⟩ := hℓb
      have hval : (u : L) = algebraMap K L (1 - η ^ c) := by
        rw [hu, map_sub, map_one, map_pow, hη, ← pow_mul]
      have h0 : 1 - η ^ c ≠ 0 := fun h ↦ u.ne_zero (by rw [hval, h, map_zero])
      rw [show Units.map (Algebra.norm K : L →* K) u = Units.mk0 _ h0 ^ ℓ from
        Units.ext (by
          rw [Units.coe_map, hval, Algebra.norm_algebraMap, hfin, Units.val_pow_eq_pow_val,
            Units.val_mk0])]
      exact pow_mem (mem_cyclotomicNumbers_of_val_eq_one_sub_pow hηm rfl) ℓ
    · -- Otherwise `b` is prime to `ℓ` and the norm of `1 - ζ ^ b` is `1 - η ^ b`.
      have hb : b.Coprime ℓ := Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hℓ.out).2 hℓb)
      exact mem_cyclotomicNumbers_of_val_eq_one_sub_pow hηm (b := b)
        (by simp [hu, hζ.norm_one_sub_pow_of_dvd hirr hη hdvd hb])

/-- **The norm maps circular units to circular units.** For `K = F(μ_m) ⊆ L = F(μ_{mℓ})` with
`ℓ` a prime dividing `m`, a primitive `mℓ`-th root of unity `ζ ∈ L` and `η = ζ ^ ℓ`, the norm
`𝓞 L → 𝓞 K` maps the circular units of `ζ` into those of `η`. -/
theorem map_norm_cyclotomicUnits_le [Fact ℓ.Prime]
    (hirr : Irreducible (cyclotomic (m * ℓ) F)) (hζ : IsPrimitiveRoot ζ (m * ℓ))
    (hη : algebraMap K L η = ζ ^ ℓ) (hdvd : ℓ ∣ m) :
    (cyclotomicUnits L ζ (m * ℓ)).map (Units.map (NumberField.RingOfIntegers.norm K)) ≤
      cyclotomicUnits K η m := by
  rintro _ ⟨v, hv, rfl⟩
  rw [mem_cyclotomicUnits_iff]
  exact map_norm_cyclotomicNumbers_le hirr hζ hη hdvd
    ⟨Units.map (algebraMap (𝓞 L) L).toMonoidHom v, mem_cyclotomicUnits_iff.1 hv,
      Units.ext (by simp)⟩

end Dvd

section PrimePow

variable {p a : ℕ} [hp : Fact p.Prime] [IsCyclotomicExtension {p ^ a} F K]
  [IsCyclotomicExtension {p ^ (a + 1)} F L] {ζ : L} {η : K}

/-- **Norm surjectivity onto the circular numbers of odd prime-power level.** For an odd prime `p`,
`a ≥ 1`, `K = F(μ_{p ^ a}) ⊆ L = F(μ_{p ^ (a + 1)})`, a primitive `p ^ (a + 1)`-th root of unity
`ζ ∈ L` and `η = ζ ^ p`, the norm `N_{L/K}` maps the circular numbers of `ζ` onto those of `η`. -/
theorem map_norm_cyclotomicNumbers (hirr : Irreducible (cyclotomic (p ^ (a + 1)) F))
    (hζ : IsPrimitiveRoot ζ (p ^ (a + 1))) (hη : algebraMap K L η = ζ ^ p) (hp2 : p ≠ 2)
    (ha : a ≠ 0) :
    (cyclotomicNumbers ζ (p ^ (a + 1))).map (Units.map (Algebra.norm K : L →* K)) =
      cyclotomicNumbers η (p ^ a) := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : IsCyclotomicExtension {p ^ a * p} F L := by rwa [← pow_succ]
  rw [pow_succ] at hirr hζ ⊢
  have : IsCyclotomicExtension {p ^ a * p} K L := IsCyclotomicExtension.tower_top F K L
  have := IsCyclotomicExtension.finiteDimensional {p ^ a * p} K L
  have hdvd : p ∣ p ^ a := dvd_pow_self p ha
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have hηp : IsPrimitiveRoot η (p ^ a) := IsPrimitiveRoot.of_map_of_injective
    (f := algebraMap K L) (by rw [hη]; exact hζ.pow (NeZero.pos _) (mul_comm _ _))
    (algebraMap K L).injective
  refine le_antisymm (map_norm_cyclotomicNumbers_le hirr hζ hη hdvd) ?_
  rw [cyclotomicNumbers_eq_closure_sup_closure hηp, sup_le_iff, Subgroup.closure_le,
    Subgroup.closure_le]
  refine ⟨?_, fun u (hu : (u : K) = 1 - η) ↦ ?_⟩
  · rintro u (hu | hu | ⟨c, hc, hu⟩)
    · -- `-1 = N(-1)`, since `[L : K] = p` is odd.
      refine mem_map_norm_of_norm_eq (x := -1) (fun v hv ↦ ?_) ?_
      · rw [show v = -1 from Units.ext (by simp [hv])]
        exact neg_one_mem_cyclotomicNumbers ζ _
      · rw [Algebra.norm_neg, map_one, IsCyclotomicExtension.finrank_eq_of_dvd K L hirr hdvd,
          hodd.neg_one_pow, mul_one, hu]
    · -- `η = N(ζ)`.
      refine mem_map_norm_of_norm_eq (x := ζ)
        (fun v hv ↦ mem_cyclotomicNumbers_of_val_eq_pow _ (k := 1) (by simp [hv])) ?_
      simpa [hodd.add_one.neg_one_pow, hu] using hζ.norm_of_dvd hirr hη hdvd
    · -- The ratio for `η` is the norm of the ratio for `ζ` with the same exponent.
      refine mem_map_norm_of_norm_eq (x := cyclotomicRatio ζ c)
        (fun v hv ↦ mem_cyclotomicNumbers_of_val_eq_cyclotomicRatio hζ.pow_eq_one hv) ?_
      rw [norm_cyclotomicRatio_of_dvd hirr hζ hη hdvd hc, hu]
  · -- `1 - η = N(1 - ζ)`.
    refine mem_map_norm_of_norm_eq (x := 1 - ζ) (fun v hv ↦
      mem_cyclotomicNumbers_of_val_eq_one_sub_pow hζ.pow_eq_one (b := 1) (by simp [hv])) ?_
    rw [hζ.norm_one_sub_of_dvd hirr hη hdvd, hu]

/-- **Norm surjectivity onto the circular units of odd prime-power level.** For an odd prime `p`,
`a ≥ 1`, `K = F(μ_{p ^ a}) ⊆ L = F(μ_{p ^ (a + 1)})` of characteristic zero, a primitive
`p ^ (a + 1)`-th root of unity `ζ ∈ L` and `η = ζ ^ p`, the norm `𝓞 L → 𝓞 K` maps the circular
units of `ζ` onto those of `η`. -/
theorem map_norm_cyclotomicUnits [CharZero K] (hirr : Irreducible (cyclotomic (p ^ (a + 1)) F))
    (hζ : IsPrimitiveRoot ζ (p ^ (a + 1))) (hη : algebraMap K L η = ζ ^ p) (hp2 : p ≠ 2)
    (ha : a ≠ 0) :
    (cyclotomicUnits L ζ (p ^ (a + 1))).map (Units.map (NumberField.RingOfIntegers.norm K)) =
      cyclotomicUnits K η (p ^ a) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : IsCyclotomicExtension {p ^ a * p} F L := by rwa [← pow_succ]
  have : IsCyclotomicExtension {p ^ a * p} K L := IsCyclotomicExtension.tower_top F K L
  have := IsCyclotomicExtension.finiteDimensional {p ^ a * p} K L
  have hdvd : p ∣ p ^ a := dvd_pow_self p ha
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have hirr' : Irreducible (cyclotomic (p ^ a * p) F) := by rwa [← pow_succ]
  have hζ' : IsPrimitiveRoot ζ (p ^ a * p) := by rwa [← pow_succ]
  have hηp : IsPrimitiveRoot η (p ^ a) := IsPrimitiveRoot.of_map_of_injective
    (f := algebraMap K L) (by rw [hη]; exact hζ'.pow (NeZero.pos _) (mul_comm _ _))
    (algebraMap K L).injective
  have := map_norm_cyclotomicUnits_le hirr' hζ' hη hdvd
  rw [← pow_succ] at this
  refine le_antisymm this ?_
  -- Compare values in `K`: the norm on integral units is the field norm on their values.
  let φK : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom
  let φL : (𝓞 L)ˣ →* Lˣ := Units.map (algebraMap (𝓞 L) L).toMonoidHom
  have hφK : Function.Injective φK :=
    Units.map_injective (f := (algebraMap (𝓞 K) K).toMonoidHom) RingOfIntegers.coe_injective
  have hcomm : φK.comp (Units.map (NumberField.RingOfIntegers.norm K)) =
      (Units.map (Algebra.norm K : L →* K)).comp φL := by
    ext; simp [φK, φL]
  rw [← Subgroup.map_le_map_iff_of_injective hφK, Subgroup.map_map, hcomm, ← Subgroup.map_map,
    map_cyclotomicUnits_eq_closure_cyclotomicRatio hζ,
    map_cyclotomicUnits_eq_closure_cyclotomicRatio hηp, Subgroup.closure_le]
  rintro u (hu | hu | ⟨c, hc, hu⟩)
  · -- `-1 = N(-1)`, since `[L : K] = p` is odd.
    refine mem_map_norm_of_norm_eq (fun v hv ↦ Subgroup.subset_closure (Or.inl hv)) ?_
    rw [Algebra.norm_neg, map_one, IsCyclotomicExtension.finrank_eq_of_dvd K L hirr' hdvd,
      hodd.neg_one_pow, mul_one, hu]
  · -- `η = N(ζ)`.
    refine mem_map_norm_of_norm_eq (fun v hv ↦ Subgroup.subset_closure (Or.inr (Or.inl hv))) ?_
    simpa [hodd.add_one.neg_one_pow, hu] using hζ'.norm_of_dvd hirr' hη hdvd
  · -- The ratio for `η` is the norm of the ratio for `ζ` with the same exponent.
    refine mem_map_norm_of_norm_eq
      (fun v hv ↦ Subgroup.subset_closure (Or.inr (Or.inr ⟨c, hc, hv⟩))) ?_
    rw [norm_cyclotomicRatio_of_dvd hirr' hζ' hη hdvd hc, hu]

end PrimePow

end TauCeti
