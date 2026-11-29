/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.Cyclic.Basic
public import TauCeti.Algebra.CrossedProduct.Cohomology
public import TauCeti.FieldTheory.GaloisCohomology.Cyclic

/-!
# Galois cohomology classes of cyclic `2`-cocycles

Let `L/K` be a finite Galois extension whose automorphism group `Aut_K(L)` is cyclic, generated
by `g`. This file identifies the cohomology class of the cyclic carry cocycle
`TauCeti.TwoCocycle.cyclic hg a` in `H²(Aut_K(L), Lˣ)` with the periodicity class
`TauCeti.cyclicClass hg (Additive.ofMul a)` via `TauCeti.H2π_eq_cyclicClass`
(`TauCeti.TwoCocycle.cohomologyClass_cyclic`).

From `TauCeti.cyclicClass_eq_zero_iff` and `TauCeti.cyclicClass_surjective` (originally derived from
`Rep.FiniteCyclicGroup.carryCocycle`), it deduces that `TwoCocycle.cyclic hg a` is trivial in
`H²(Aut_K(L), Lˣ)` exactly when `a` is a norm from `L` and that every `2`-cocycle of `Aut_K(L)` is
cohomologous to `TwoCocycle.cyclic hg a` for some `a ∈ Kˣ`.

## Main results

* `TauCeti.TwoCocycle.cohomologyClass_cyclic`: the cohomology class of `cyclic hg a` is
  `TauCeti.cyclicClass hg (Additive.ofMul a)`.
* `TauCeti.TwoCocycle.cohomologyClass_cyclic_eq_zero_iff`: the cohomology class of `cyclic hg a`
  vanishes exactly when `a` is a norm from `L`.
* `TauCeti.TwoCocycle.cohomologyClass_cyclic_eq_iff`: the cohomology classes of `cyclic hg a` and
  `cyclic hg b` agree exactly when `a / b` is a norm from `L`.
* `TauCeti.TwoCocycle.exists_cohomologous_cyclic`: every `2`-cocycle of a finite cyclic Galois
  extension is cohomologous to `cyclic hg a` for some `a ∈ Kˣ`.

## References

* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), §§4.4, 4.7.
* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter XIV,
  §§1–2.
-/

public section

noncomputable section

namespace TauCeti

namespace TwoCocycle

section Finite

variable {K L : Type} [Field K] [Field L] [Algebra K L] [Finite (L ≃ₐ[K] L)]
  {g : L ≃ₐ[K] L} (hg : ∀ σ, σ ∈ Subgroup.zpowers g)

/-- **The cyclic cocycle is the carry cocycle.** Its cohomology class in `H²(Aut_K(L), Lˣ)` is
`TauCeti.cyclicClass hg (Additive.ofMul a)`. -/
theorem cohomologyClass_cyclic (a : Kˣ) :
    (cyclic hg a).cohomologyClass = cyclicClass hg (Additive.ofMul a) := by
  rw [cohomologyClass_def]
  exact H2π_eq_cyclicClass hg _ a fun i j hi hj ↦ by
    simp only [coe_toCocycles₂, cyclic_toFun_pow hg a hi hj]
    rfl

end Finite

section FiniteDimensional

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  {g : L ≃ₐ[K] L} (hg : ∀ σ, σ ∈ Subgroup.zpowers g)

/-- The cohomology class of `TwoCocycle.cyclic hg a` vanishes exactly when `a` is a norm from
`L`. -/
@[simp]
theorem cohomologyClass_cyclic_eq_zero_iff (a : Kˣ) :
    (cyclic hg a).cohomologyClass = 0 ↔ a ∈ normGroup K L := by
  rw [cohomologyClass_cyclic, cyclicClass_eq_zero_iff]

/-- The cohomology classes of `TwoCocycle.cyclic hg a` and `TwoCocycle.cyclic hg b` agree
exactly when `a / b` is a norm from `L`. -/
@[simp]
theorem cohomologyClass_cyclic_eq_iff (a b : Kˣ) :
    (cyclic hg a).cohomologyClass = (cyclic hg b).cohomologyClass ↔ a / b ∈ normGroup K L := by
  rw [cohomologyClass_cyclic, cohomologyClass_cyclic, cyclicClass_eq_iff]

end FiniteDimensional

section CyclicRepresentative

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {g : L ≃ₐ[K] L} (hg : ∀ σ, σ ∈ Subgroup.zpowers g)

/-- The unit coefficient of `CrossedProduct.basis z g ^ k` relative to
`CrossedProduct.basis z (g ^ k)`. -/
private def cyclicPowCoeff (z : TwoCocycle K L) (g : L ≃ₐ[K] L) : ℕ → Lˣ
  | 0 => (z.toFun 1 1)⁻¹
  | k + 1 => cyclicPowCoeff z g k * z.toFun (g ^ k) g

private theorem pow_basis_eq_smul_basis (z : TwoCocycle K L) (g : L ≃ₐ[K] L) (k : ℕ) :
    CrossedProduct.basis z g ^ k =
      (cyclicPowCoeff z g k : L) • CrossedProduct.basis z (g ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, cyclicPowCoeff, CrossedProduct.basis_one,
      CrossedProduct.smul_def, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  | succ k ih =>
    rw [pow_succ, ih, CrossedProduct.smul_def, mul_assoc, CrossedProduct.basis_mul_basis,
      ← mul_assoc, ← map_mul, ← Units.val_mul, ← pow_succ, cyclicPowCoeff, CrossedProduct.smul_def]

include hg in
private theorem exists_pow_orderOf_basis_eq_inc [IsGalois K L] (z : TwoCocycle K L) :
    ∃ a : Kˣ, CrossedProduct.basis z g ^ orderOf g =
      CrossedProduct.inc z ((Units.map (algebraMap K L : K →* L) a : Lˣ) : L) := by
  let aL : Lˣ := cyclicPowCoeff z g (orderOf g) * z.toFun 1 1
  have haL : CrossedProduct.basis z g ^ orderOf g = CrossedProduct.inc z (aL : L) := by
    rw [pow_basis_eq_smul_basis, pow_orderOf_eq_one, CrossedProduct.basis_one,
      CrossedProduct.smul_def, ← map_mul, ← Units.val_mul]
  have hcomm : CrossedProduct.basis z g * CrossedProduct.inc z (aL : L) =
      CrossedProduct.inc z (aL : L) * CrossedProduct.basis z g := by
    rw [← haL, ← pow_succ', ← pow_succ]
  rw [CrossedProduct.basis_mul_inc] at hcomm
  have hinc : CrossedProduct.inc z (g (aL : L)) = CrossedProduct.inc z (aL : L) :=
    (CrossedProduct.isUnit_basis z g).mul_left_inj.1 hcomm
  have hfix_g : g • aL = aL := Units.ext ((CrossedProduct.inc z).toRingHom.injective hinc)
  obtain ⟨a, ha⟩ := exists_unitsMap_eq_of_forall_apply_eq (F := K) (E := L) fun σ ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg σ)
    exact congrArg Units.val ((MulAction.stabilizer (L ≃ₐ[K] L) aL).zpow_mem hfix_g k)
  exact ⟨a, by rw [ha, haL]⟩

private theorem cyclicPowCoeff_mul [Finite (L ≃ₐ[K] L)] (z : TwoCocycle K L) {a : Kˣ}
    (ha : CrossedProduct.basis z g ^ orderOf g =
      CrossedProduct.inc z ((Units.map (algebraMap K L : K →* L) a : Lˣ) : L))
    {i j : ℕ} (hi : i < orderOf g) (hj : j < orderOf g) :
    (cyclic hg a).toFun (g ^ i) (g ^ j) * cyclicPowCoeff z g ((i + j) % orderOf g) =
      cyclicPowCoeff z g i * ((g ^ i) • cyclicPowCoeff z g j) * z.toFun (g ^ i) (g ^ j) := by
  have hlhs : CrossedProduct.basis z g ^ (i + j) =
      (((cyclic hg a).toFun (g ^ i) (g ^ j) * cyclicPowCoeff z g ((i + j) % orderOf g) : Lˣ) : L) •
        CrossedProduct.basis z (g ^ ((i + j) % orderOf g)) := by
    by_cases hlt : i + j < orderOf g
    · rw [cyclic_toFun_pow hg a hi hj]
      split_ifs with hle
      · omega
      · rw [one_mul, Nat.mod_eq_of_lt hlt, pow_basis_eq_smul_basis]
    · have hle : orderOf g ≤ i + j := Nat.le_of_not_lt hlt
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
      have hr_lt : r < orderOf g := by omega
      rw [cyclic_toFun_pow hg a hi hj]
      split_ifs with hle'
      · rw [hr, Nat.add_mod_left, Nat.mod_eq_of_lt hr_lt,
          pow_add, ha, pow_basis_eq_smul_basis, ← CrossedProduct.smul_def, smul_smul,
          ← Units.val_mul]
      · omega
  have hrhs : CrossedProduct.basis z g ^ (i + j) =
      ((cyclicPowCoeff z g i * ((g ^ i) • cyclicPowCoeff z g j) * z.toFun (g ^ i) (g ^ j) :
        Lˣ) : L) • CrossedProduct.basis z (g ^ ((i + j) % orderOf g)) := by
    rw [pow_add, pow_basis_eq_smul_basis, pow_basis_eq_smul_basis, CrossedProduct.smul_def,
      CrossedProduct.smul_def, mul_assoc, ← mul_assoc (CrossedProduct.basis z (g ^ i)),
      CrossedProduct.basis_mul_inc, mul_assoc, CrossedProduct.basis_mul_basis, ← pow_add,
      pow_mod_orderOf g (i + j), ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    simp only [CrossedProduct.smul_def, Units.val_mul, AlgEquiv.smul_units_def,
      Units.coe_map, MonoidHom.coe_ofClass]
  have heq := congrArg (fun v ↦ (CrossedProduct.basis z).repr v (g ^ ((i + j) % orderOf g)))
    (hlhs.symm.trans hrhs)
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
    smul_eq_mul, mul_one, Units.val_inj] at heq
  exact heq

/-- **Every `2`-cocycle of a finite cyclic Galois extension is cohomologous to a cyclic cocycle.**
-/
theorem exists_cohomologous_cyclic [IsGalois K L] [Finite (L ≃ₐ[K] L)] (z : TwoCocycle K L) :
    ∃ a : Kˣ, z.Cohomologous (cyclic hg a) := by
  obtain ⟨a, ha⟩ := exists_pow_orderOf_basis_eq_inc hg z
  refine ⟨a, cohomologous_iff.2 ⟨fun σ ↦ cyclicPowCoeff z g (cyclicLog g hg σ), fun σ τ ↦ ?_⟩⟩
  have hmul := cyclicPowCoeff_mul hg z ha (cyclicLog_lt g hg σ) (cyclicLog_lt g hg τ)
  rw [pow_cyclicLog, pow_cyclicLog, ← cyclicLog_mul g hg σ τ] at hmul
  have hmul' := congrArg (fun u : Lˣ ↦ ((u * (cyclicPowCoeff z g (cyclicLog g hg (σ * τ)))⁻¹ :
    Lˣ) : L)) hmul
  simp only [Units.val_mul] at hmul'
  calc
    ((cyclic hg a).toFun σ τ : L) =
        ((cyclic hg a).toFun σ τ : L) * (cyclicPowCoeff z g (cyclicLog g hg (σ * τ)) : L) *
          (((cyclicPowCoeff z g (cyclicLog g hg (σ * τ)))⁻¹ : Lˣ) : L) := by
      rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    _ = (z.toFun σ τ : L) * σ (cyclicPowCoeff z g (cyclicLog g hg τ) : L) *
          (((cyclicPowCoeff z g (cyclicLog g hg (σ * τ)))⁻¹ : Lˣ) : L) *
          cyclicPowCoeff z g (cyclicLog g hg σ) := by
      rw [hmul']
      simp only [AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass]
      ring

end CyclicRepresentative

end TwoCocycle

end TauCeti
