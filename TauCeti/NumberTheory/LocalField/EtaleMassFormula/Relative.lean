/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.GaloisSet.Relative
public import TauCeti.NumberTheory.LocalField.EtaleMassFormula.Main

/-!
# Bhargava's mass formula over a finite subextension

Let `K` be a nonarchimedean local field with `q` residue classes and `L` a finite subextension of
`SeparableClosure K` with residue degree `f`. A Galois set `χ` of size `m` over `L`
(`TauCeti.RelativeGaloisSet L m`) is weighed over `K`: its discriminant exponent
`d_K(χ)` (`TauCeti.RelativeGaloisSet.discriminantExponent`) is the sum, over its orbits, of the
discriminant exponents over `K` of the fields fixed by point stabilizers. This is the weight that a
fibre of a tower `M / L / K` of étale algebras contributes to the discriminant of `M / K`.

By the tower law for discriminants, each orbit with fixed field `M ⊇ L` has
`d(M / K) = [M : L] · d(L / K) + f · d(M / L)`, and the degrees `[M : L]` add up to `m`. Read as a
Galois set of the field `L` through `TauCeti.RelativeGaloisSet.equivGaloisSet`, `χ` therefore has
`d_K(χ) = m · d(L / K) + f · d_L(χ)` (`TauCeti.RelativeGaloisSet.discriminantExponent_eq`). The
residue field of `L` has `q ^ f` elements, so Bhargava's mass formula over `L`
(`TauCeti.etaleMass_eq`) becomes, read over `K`,
`(1 / m!) ∑_χ q ^ (-(d_K(χ) - m · d(L / K))) = ∑_{k ≤ m} q(k, m - k) · q ^ (-f k)`
(`TauCeti.tsum_relativeGaloisSet`), where `q(k, j)` is the number of partitions of `k` into at most
`j` parts. This is the fibre sum in the mass formulas for towers of étale algebras, that is, for
Galois sets with values in a wreath product `S_m ≀ S_n`.

## Main definitions and results

* `TauCeti.RelativeGaloisSet.discriminantExponent`: the discriminant exponent over `K` of a Galois
  set over `L`.
* `TauCeti.RelativeGaloisSet.discriminantExponent_fixedField_map_stabilizer`: the tower law for
  the field fixed by a point stabilizer.
* `TauCeti.RelativeGaloisSet.discriminantExponent_eq`: `d_K(χ) = m · d(L / K) + f · d_L(χ)`.
* `TauCeti.tsum_relativeGaloisSet`: Bhargava's mass formula over `L`, read over `K`.

## References

* M. Bhargava, *Mass formulae for extensions of local fields, and conjectures on the density of
  number field discriminants*, IMRN **2007**, rnm052, Thm. 1.1.
* K. S. Kedlaya, *Mass formulas for local Galois representations*, IMRN **2007**, rnm021, §8.
* M. M. Wood, *Mass formulas for local Galois representations to wreath products and cross
  products*, Algebra & Number Theory **2** (2008), 391–405, §2.
-/

public section

noncomputable section

open ValuativeRel
open scoped ENNReal Nat

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {L : IntermediateField K (SeparableClosure K)} {m : ℕ}

namespace RelativeGaloisSet

/-- The **discriminant exponent over `K`** of a Galois set `χ` over `L`: the sum over its orbits of
the discriminant exponents over `K` of the fields fixed by point stabilizers. -/
def discriminantExponent (χ : RelativeGaloisSet L m) : ℕ :=
  letI := χ.mulAction
  subgroupOrbitDiscriminantExponent K L.fixingSubgroup (Fin m)

/-- The discriminant exponent over `K` of a Galois set over `L` is the subgroup orbit discriminant
exponent of its action. -/
theorem discriminantExponent_def (χ : RelativeGaloisSet L m) :
    χ.discriminantExponent =
      (letI := χ.mulAction; subgroupOrbitDiscriminantExponent K L.fixingSubgroup (Fin m)) :=
  (rfl)

variable [FiniteDimensional K L]

/-- **The tower law for the field fixed by a point stabilizer**: for a Galois set `χ` over a finite
subextension `L`, the field `M` fixed by the stabilizer of `i` satisfies
`d(M / K) = [M : L] · d(L / K) + f(L / K) · d(M / L)`, where `[M : L]` is the size of the orbit of
`i` and `d(M / L)` is the discriminant exponent of the field fixed by the stabilizer of `i` for the
corresponding Galois set `equivGaloisSet χ` of `L`. -/
theorem discriminantExponent_fixedField_map_stabilizer (χ : RelativeGaloisSet L m) (i : Fin m) :
    (letI := χ.mulAction
    (IntermediateField.fixedField ((MulAction.stabilizer L.fixingSubgroup i).map
      L.fixingSubgroup.subtype)).discriminantExponent) =
      (letI := χ.mulAction; Nat.card (MulAction.orbit L.fixingSubgroup i)) *
          L.discriminantExponent +
        L.inertiaDegree *
          (letI := finiteIntermediateFieldValuativeRel K (SeparableClosure K) L
          letI := finiteIntermediateFieldTopology K (SeparableClosure K) L
          haveI := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) L
          letI := (equivGaloisSet χ).mulAction
          (IntermediateField.fixedField (MulAction.stabilizer
            (SeparableClosure L ≃ₐ[L] SeparableClosure L) i)).discriminantExponent) := by
  let := finiteIntermediateFieldValuativeRel K (SeparableClosure K) L
  let := finiteIntermediateFieldTopology K (SeparableClosure K) L
  have := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) L
  have := finiteIntermediateField_valuativeExtension K (SeparableClosure K) L
  let := χ.mulAction
  let := (equivGaloisSet χ).mulAction
  rw [fixedField_map_stabilizer,
    discriminantExponent_restrictScalars_map L L.separableClosureAlgEquiv,
    (equivGaloisSet χ).finrank_fixedField_stabilizer, orbit_equivGaloisSet,
    IntermediateField.discriminantExponent_eq L, IntermediateField.inertiaDegree_eq]

/-- **The discriminant exponent of a Galois set over a finite subextension, by the tower law**: for
`L` finite over `K` with residue degree `f`, a Galois set `χ` of size `m` over `L` has
`d_K(χ) = m · d(L / K) + f · d_L(χ)`, where `d_L(χ)` is the discriminant exponent of the
corresponding Galois set `equivGaloisSet χ` of the field `L`. -/
theorem discriminantExponent_eq (χ : RelativeGaloisSet L m) :
    χ.discriminantExponent =
      m * L.discriminantExponent + L.inertiaDegree *
        (letI := finiteIntermediateFieldValuativeRel K (SeparableClosure K) L
        letI := finiteIntermediateFieldTopology K (SeparableClosure K) L
        haveI := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) L
        (equivGaloisSet χ).discriminantExponent) := by
  classical
  let := finiteIntermediateFieldValuativeRel K (SeparableClosure K) L
  let := finiteIntermediateFieldTopology K (SeparableClosure K) L
  have := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) L
  let := χ.mulAction
  let := (equivGaloisSet χ).mulAction
  let := Fintype.ofFinite (MulAction.orbitRel.Quotient L.fixingSubgroup (Fin m))
  -- The orbits of `χ` are those of `equivGaloisSet χ`.
  let ε := MulAction.orbitRelQuotientCongr
    L.fixingSubgroupEquivAbsoluteGaloisGroup.symm.toMulEquiv (Equiv.refl (Fin m))
    fun σ j ↦ by simp
  have hε (ω) : (Quotient.mk'' (ε ω).out :
      MulAction.orbitRel.Quotient (SeparableClosure L ≃ₐ[L] SeparableClosure L) (Fin m)) = ω :=
    ε.injective (by rw [MulAction.orbitRelQuotientCongr_mk]; exact Quotient.out_eq' _)
  -- The orbit sizes add up to `m`.
  have hcard : m * L.discriminantExponent =
      ∑ ω : MulAction.orbitRel.Quotient L.fixingSubgroup (Fin m),
        Nat.card (MulAction.orbit L.fixingSubgroup ω.out) * L.discriminantExponent := by
    rw [← Finset.sum_mul, ← Nat.card_sigma,
      ← Nat.card_congr (MulAction.selfEquivSigmaOrbits _ _), Nat.card_fin]
  rw [discriminantExponent_def, subgroupOrbitDiscriminantExponent_def,
    GaloisSet.discriminantExponent_def, orbitDiscriminantExponent_eq_finsum L _ hε,
    finsum_comp_equiv ε (f := fun ω ↦ (IntermediateField.fixedField
      (MulAction.stabilizer (SeparableClosure L ≃ₐ[L] SeparableClosure L)
        ω.out)).discriminantExponent),
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum, hcard,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ ↦ χ.discriminantExponent_fixedField_map_stabilizer ω.out

end RelativeGaloisSet

/-- **Bhargava's mass formula over a finite subextension, read over `K`** ([Bhargava 2007,
Thm. 1.1] over `L`): for `L` finite over `K` with residue degree `f`, the Galois sets `χ` of size
`m` over `L`, weighted by `q ^ (-(d_K(χ) - m · d(L / K)))`, have mass
`∑_{k ≤ m} q(k, m - k) · q ^ (-f k)`, where `q` is the residue cardinality of `K` and `q(k, j)` is
the number of partitions of `k` into at most `j` parts. The weight is `q_L ^ (-d_L(χ))` for the
residue cardinality `q_L = q ^ f` of `L`. -/
theorem tsum_relativeGaloisSet (L : IntermediateField K (SeparableClosure K))
    [FiniteDimensional K L] (m : ℕ) :
    (m ! : ℝ≥0∞)⁻¹ *
        ∑' χ : RelativeGaloisSet L m,
          1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ (χ.discriminantExponent - m * L.discriminantExponent) =
      ∑ k ∈ Finset.range (m + 1),
        (((Finset.univ : Finset k.Partition).filter fun π ↦ π.parts.card ≤ m - k).card :
            ℝ≥0∞) / (Nat.card 𝓀[K] : ℝ≥0∞) ^ (L.inertiaDegree * k) := by
  let := finiteIntermediateFieldValuativeRel K (SeparableClosure K) L
  let := finiteIntermediateFieldTopology K (SeparableClosure K) L
  have := finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) L
  have := finiteIntermediateField_valuativeExtension K (SeparableClosure K) L
  -- The residue field of `L` has `q ^ f` elements.
  have hq : (Nat.card 𝓀[L] : ℝ≥0∞) = (Nat.card 𝓀[K] : ℝ≥0∞) ^ L.inertiaDegree := by
    rw [natCard_residueField K L, IntermediateField.inertiaDegree_eq, Nat.cast_pow]
  have hw (χ : RelativeGaloisSet L m) :
      1 / (Nat.card 𝓀[K] : ℝ≥0∞) ^ (χ.discriminantExponent - m * L.discriminantExponent) =
        1 / (Nat.card 𝓀[L] : ℝ≥0∞) ^ (RelativeGaloisSet.equivGaloisSet χ).discriminantExponent := by
    rw [χ.discriminantExponent_eq, Nat.add_sub_cancel_left, hq, pow_mul]
  rw [tsum_congr hw, RelativeGaloisSet.equivGaloisSet.tsum_eq
    (fun ρ ↦ 1 / (Nat.card 𝓀[L] : ℝ≥0∞) ^ ρ.discriminantExponent), ← etaleMass_def,
    etaleMass_eq, hq]
  simp_rw [pow_mul]

end TauCeti
