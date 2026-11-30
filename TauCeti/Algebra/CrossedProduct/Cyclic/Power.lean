/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.Algebra.CrossedProduct.Basic` is imported publicly: `TwoCocycle`,
-- `CrossedProduct`, `CrossedProduct.basis`, and the `L`-algebra structure appear in the statement.
public import TauCeti.Algebra.CrossedProduct.Basic
-- Non-public: Galois fixed-field descent for units is used only to pull the invariant unit power
-- down from `Lˣ` to `Kˣ`.
import TauCeti.FieldTheory.Galois.FixedField

/-!
# Generator powers in cyclic crossed-product algebras

For an arbitrary `2`-cocycle `z` of a cyclic Galois extension `L/K` with generator `g`, raising the
basis generator `CrossedProduct.basis z g` to `orderOf g` produces an element fixed by `g`, hence
a unit in the base field `Kˣ`
(`TauCeti.CrossedProduct.exists_pow_basis_orderOf_automorphism_eq_algebraMap`).

## Main results

* `TauCeti.CrossedProduct.exists_pow_basis_orderOf_automorphism_eq_algebraMap`: for any
  `2`-cocycle of a cyclic Galois extension, `basis z g ^ orderOf g` lies in `Kˣ`.

## References

* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), §§2.5, 4.4,
  4.7.
* J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter XIV,
  §§1–2.
-/

public section

noncomputable section

namespace TauCeti

namespace CrossedProduct

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]
  {g : L ≃ₐ[K] L} (hg : ∀ σ, σ ∈ Subgroup.zpowers g)

include hg in
/-- **For any `2`-cocycle of a cyclic Galois extension, the `orderOf g`-th power of the
generator basis element is a scalar from `Kˣ`.** -/
theorem exists_pow_basis_orderOf_automorphism_eq_algebraMap (z : TwoCocycle K L) :
    ∃ a : Kˣ, basis z g ^ orderOf g = algebraMap K (CrossedProduct z) (a : K) := by
  let aL : Lˣ := powBasisCoeff z g (orderOf g) * z.toFun 1 1
  have haL : basis z g ^ orderOf g = inc z (aL : L) := by
    rw [pow_basis_eq_smul_basis, pow_orderOf_eq_one, basis_one, smul_def, ← map_mul,
      ← Units.val_mul]
  have hcomm : basis z g * inc z (aL : L) = inc z (aL : L) * basis z g := by
    rw [← haL, ← pow_succ', ← pow_succ]
  rw [basis_mul_inc] at hcomm
  have hinc : inc z (g (aL : L)) = inc z (aL : L) :=
    (isUnit_basis z g).mul_left_inj.1 hcomm
  have hfix : g • aL = aL := Units.ext ((inc z).toRingHom.injective hinc)
  obtain ⟨a, ha⟩ := exists_unitsMap_eq_of_smul_eq hg hfix
  refine ⟨a, haL.trans ?_⟩
  rw [← ha, Units.coe_map, MonoidHom.coe_ofClass, (inc z).commutes]

end CrossedProduct

end TauCeti
