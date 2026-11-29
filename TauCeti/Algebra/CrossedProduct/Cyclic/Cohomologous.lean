/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.Cyclic.Basic
public import TauCeti.Algebra.CrossedProduct.Cohomologous
import TauCeti.FieldTheory.Galois.Cyclic

/-!
# Cyclic representatives of Galois `2`-cocycles

Let `L/K` be a Galois extension whose automorphism group `Aut_K(L)` is finite cyclic, generated
by `g`. This file proves by a direct change of basis in the crossed product that every `2`-cocycle
`z` of `Aut_K(L)` with values in `Lˣ` is cohomologous to a cyclic carry cocycle
`TauCeti.TwoCocycle.cyclic hg a` for some `a ∈ Kˣ`
(`TauCeti.TwoCocycle.exists_cohomologous_cyclic`).

The basis element `u_g = CrossedProduct.basis z g` satisfies `u_g ^ orderOf g = inc z aL` for a
`g`-fixed unit `aL ∈ Lˣ` (`CrossedProduct.pow_basis_eq_smul_basis`), which descends to `a ∈ Kˣ`
via `TauCeti.exists_unitsMap_eq_of_smul_eq`. Comparing `u_g ^ (i + j)` against
`TauCeti.TwoCocycle.cyclic hg a` yields the coboundary relation with cochain
`σ ↦ CrossedProduct.powBasisCoeff z g (cyclicLog g hg σ)`.

## Main results

* `TauCeti.TwoCocycle.exists_cohomologous_cyclic`: every `2`-cocycle of a finite cyclic Galois
  extension is cohomologous to `cyclic hg a` for some `a ∈ Kˣ`.

## References

* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), §§2.5, 4.4,
  4.7.
* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter XIV,
  §§1–2.
-/

public section

noncomputable section

namespace TauCeti

namespace TwoCocycle

section CyclicRepresentative

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {g : L ≃ₐ[K] L} (hg : ∀ σ, σ ∈ Subgroup.zpowers g)

include hg in
private theorem exists_pow_orderOf_basis_eq_inc [IsGalois K L] (z : TwoCocycle K L) :
    ∃ a : Kˣ, CrossedProduct.basis z g ^ orderOf g =
      CrossedProduct.inc z ((Units.map (algebraMap K L : K →* L) a : Lˣ) : L) := by
  let aL : Lˣ := CrossedProduct.powBasisCoeff z g (orderOf g) * z.toFun 1 1
  have haL : CrossedProduct.basis z g ^ orderOf g = CrossedProduct.inc z (aL : L) := by
    rw [CrossedProduct.pow_basis_eq_smul_basis, pow_orderOf_eq_one, CrossedProduct.basis_one,
      CrossedProduct.smul_def, ← map_mul, ← Units.val_mul]
  have hcomm : CrossedProduct.basis z g * CrossedProduct.inc z (aL : L) =
      CrossedProduct.inc z (aL : L) * CrossedProduct.basis z g := by
    rw [← haL, ← pow_succ', ← pow_succ]
  rw [CrossedProduct.basis_mul_inc] at hcomm
  have hinc : CrossedProduct.inc z (g (aL : L)) = CrossedProduct.inc z (aL : L) :=
    (CrossedProduct.isUnit_basis z g).mul_left_inj.1 hcomm
  have hfix_g : g • aL = aL := Units.ext ((CrossedProduct.inc z).toRingHom.injective hinc)
  obtain ⟨a, ha⟩ := exists_unitsMap_eq_of_smul_eq hg hfix_g
  exact ⟨a, by rw [ha, haL]⟩

private theorem cyclicPowCoeff_mul [Finite (L ≃ₐ[K] L)] (z : TwoCocycle K L) {a : Kˣ}
    (ha : CrossedProduct.basis z g ^ orderOf g =
      CrossedProduct.inc z ((Units.map (algebraMap K L : K →* L) a : Lˣ) : L))
    {i j : ℕ} (hi : i < orderOf g) (hj : j < orderOf g) :
    (cyclic hg a).toFun (g ^ i) (g ^ j) * CrossedProduct.powBasisCoeff z g ((i + j) % orderOf g) =
      CrossedProduct.powBasisCoeff z g i * ((g ^ i) • CrossedProduct.powBasisCoeff z g j) *
        z.toFun (g ^ i) (g ^ j) := by
  have hlhs : CrossedProduct.basis z g ^ (i + j) =
      (((cyclic hg a).toFun (g ^ i) (g ^ j) *
        CrossedProduct.powBasisCoeff z g ((i + j) % orderOf g) : Lˣ) : L) •
        CrossedProduct.basis z (g ^ ((i + j) % orderOf g)) := by
    by_cases hlt : i + j < orderOf g
    · rw [cyclic_toFun_pow hg a hi hj]
      split_ifs with hle
      · omega
      · rw [one_mul, Nat.mod_eq_of_lt hlt, CrossedProduct.pow_basis_eq_smul_basis]
    · have hle : orderOf g ≤ i + j := Nat.le_of_not_lt hlt
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
      have hr_lt : r < orderOf g := by omega
      rw [cyclic_toFun_pow hg a hi hj]
      split_ifs with hle'
      · rw [hr, Nat.add_mod_left, Nat.mod_eq_of_lt hr_lt,
          pow_add, ha, CrossedProduct.pow_basis_eq_smul_basis, ← CrossedProduct.smul_def,
          smul_smul, ← Units.val_mul]
      · omega
  have hrhs : CrossedProduct.basis z g ^ (i + j) =
      ((CrossedProduct.powBasisCoeff z g i * ((g ^ i) • CrossedProduct.powBasisCoeff z g j) *
        z.toFun (g ^ i) (g ^ j) : Lˣ) : L) •
        CrossedProduct.basis z (g ^ ((i + j) % orderOf g)) := by
    rw [pow_add, CrossedProduct.pow_basis_eq_smul_basis, CrossedProduct.pow_basis_eq_smul_basis,
      CrossedProduct.smul_basis_mul_smul_basis, ← pow_add, pow_mod_orderOf g (i + j)]
    simp [Units.val_mul, AlgEquiv.smul_units_def]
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
  refine ⟨a, cohomologous_iff.2 ⟨fun σ ↦ CrossedProduct.powBasisCoeff z g (cyclicLog g hg σ),
    fun σ τ ↦ ?_⟩⟩
  have hmul := cyclicPowCoeff_mul hg z ha (cyclicLog_lt g hg σ) (cyclicLog_lt g hg τ)
  rw [pow_cyclicLog, pow_cyclicLog, ← cyclicLog_mul g hg σ τ] at hmul
  have hmul' := congrArg (fun u : Lˣ ↦
    ((u * (CrossedProduct.powBasisCoeff z g (cyclicLog g hg (σ * τ)))⁻¹ : Lˣ) : L)) hmul
  simp only [Units.val_mul] at hmul'
  calc
    ((cyclic hg a).toFun σ τ : L) =
        ((cyclic hg a).toFun σ τ : L) *
          (CrossedProduct.powBasisCoeff z g (cyclicLog g hg (σ * τ)) : L) *
          (((CrossedProduct.powBasisCoeff z g (cyclicLog g hg (σ * τ)))⁻¹ : Lˣ) : L) := by
      rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    _ = (z.toFun σ τ : L) * σ (CrossedProduct.powBasisCoeff z g (cyclicLog g hg τ) : L) *
          (((CrossedProduct.powBasisCoeff z g (cyclicLog g hg (σ * τ)))⁻¹ : Lˣ) : L) *
          CrossedProduct.powBasisCoeff z g (cyclicLog g hg σ) := by
      rw [hmul']
      simp only [AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass]
      ring

end CyclicRepresentative

end TwoCocycle

end TauCeti
