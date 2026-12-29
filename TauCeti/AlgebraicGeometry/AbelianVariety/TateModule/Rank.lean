/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Degree
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.Torsion.Count

/-!
# The rank of the Tate module of an abelian variety

Let `A` be an abelian variety over a field `K` and `ℓ` a prime which is nonzero in `K`. The group
`A(K^sep)[ℓ]` is a vector space over `𝔽_ℓ`, so `deg [ℓ] = ℓ ^ r` for some `r`, and since the
number of points of `A(K^sep)[ℓ ^ n]` is `deg [ℓ ^ n] = deg [ℓ] ^ n`
(`AbelianVariety.natCard_torsionBy_geometricPoints`), it is free of rank `r` over `ℤ/ℓ^n` for
every `n`. Hence the integral Tate module
`T_ℓ A` is free of rank `r` over `ℤ_ℓ`: the rank of `T_ℓ A` is read off from the degree of
multiplication by `ℓ`, `ℓ ^ rank T_ℓ A = deg [ℓ]` (`AbelianVariety.pow_finrank_tateModule`), and
each torsion level is free of that rank over `ℤ/ℓ^n`. By the degree formula
`deg [ℓ] = ℓ ^ (2 dim A)` (`TauCeti.AlgebraicGeometry.AbelianVariety.deg_mulBy_of_dim_eq`), the
rank is the classical value `2 dim A` (`AbelianVariety.finrank_tateModule`).

## Main results

* `AbelianVariety.free_tateModule`, `AbelianVariety.finite_tateModule`: `T_ℓ A` is a free
  `ℤ_ℓ`-module of finite rank.
* `AbelianVariety.pow_finrank_tateModule`: `ℓ ^ rank T_ℓ A = deg [ℓ]`.
* `AbelianVariety.finrank_tateModule`: `rank T_ℓ A = 2 dim A`.
* `AbelianVariety.natCard_tateModuleLevel`: `#A(K^sep)[ℓ ^ n] = (ℓ ^ n) ^ rank T_ℓ A`.
* `AbelianVariety.nonempty_tateModuleLevel_linearEquiv`: `A(K^sep)[ℓ ^ n] ≅ (ℤ/ℓ^n) ^ rank T_ℓ A`
  as `ℤ/ℓ^n`-modules.

## References

* J. S. Milne, *Abelian Varieties* (2008), Chapter I, Remark 7.3, and *Abelian Varieties* (2022),
  Remark 8.4.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] (A : AbelianVariety K) {ℓ : ℕ} [Fact ℓ.Prime]

/-- At a prime `ℓ` nonzero in `K`, `deg [ℓ]` is the order `ℓ ^ r` of the `𝔽_ℓ`-vector space
`A(K^sep)[ℓ]`, and the torsion levels of the Tate module have the sizes `(ℓ ^ n) ^ r` of free
modules of rank `r`. -/
private theorem exists_natCard_tateModuleLevel (hℓ : (ℓ : K) ≠ 0) :
    ∃ r : ℕ, deg (mulBy A ℓ) = ℓ ^ r ∧
      ∀ n, Nat.card (TateModuleLevel ℓ (A.Points (SeparableClosure K)) n) = (ℓ ^ n) ^ r := by
  have hℓ' (n : ℕ) : (((ℓ ^ n : ℕ) : ℤ) : K) ≠ 0 := by
    rw [Int.cast_natCast, Nat.cast_pow]
    exact pow_ne_zero _ hℓ
  let V := AddSubgroup.torsionBy (A.Points (SeparableClosure K)) (ℓ : ℤ)
  let : Module (ZMod ℓ) V := AddSubgroup.torsionBy.zmodModule
  have hcard (n : ℕ) :
      Nat.card (TateModuleLevel ℓ (A.Points (SeparableClosure K)) n) = deg (mulBy A ℓ) ^ n := by
    rw [A.natCard_torsionBy_geometricPoints (SeparableClosure K) (hℓ' n), Nat.cast_pow,
      deg_mulBy_pow]
  have hℓ₁ : ((ℓ : ℤ) : K) ≠ 0 := by rwa [Int.cast_natCast]
  have hcard₁ : Nat.card V = deg (mulBy A ℓ) :=
    A.natCard_torsionBy_geometricPoints (SeparableClosure K) hℓ₁
  have : Finite V := Nat.finite_of_card_ne_zero (by
    rw [hcard₁]
    exact (deg_pos (A.isIsogeny_mulBy (by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero))).ne')
  have hr : deg (mulBy A ℓ) = ℓ ^ Module.finrank (ZMod ℓ) V := by
    rw [← hcard₁, Module.natCard_eq_pow_finrank (K := ZMod ℓ), Nat.card_zmod]
  exact ⟨_, hr, fun n ↦ by rw [hcard, hr, pow_right_comm]⟩

/-- The Tate module at a prime nonzero in the ground field is a free `ℤ_ℓ`-module. -/
theorem free_tateModule (hℓ : (ℓ : K) ≠ 0) : Module.Free ℤ_[ℓ] (A.tateModule ℓ) :=
  TateModule.free_of_natCard (A.exists_natCard_tateModuleLevel hℓ).choose_spec.2

/-- The Tate module at a prime nonzero in the ground field is a finitely generated
`ℤ_ℓ`-module. -/
theorem finite_tateModule (hℓ : (ℓ : K) ≠ 0) : Module.Finite ℤ_[ℓ] (A.tateModule ℓ) :=
  TateModule.finite_of_natCard (A.exists_natCard_tateModuleLevel hℓ).choose_spec.2

/-- **The rank of the Tate module is the exponent of the degree of `[ℓ]`.** At a prime `ℓ` nonzero
in the ground field, `ℓ ^ rank T_ℓ A = deg [ℓ]`. -/
theorem pow_finrank_tateModule (hℓ : (ℓ : K) ≠ 0) :
    ℓ ^ Module.finrank ℤ_[ℓ] (A.tateModule ℓ) = deg (mulBy A ℓ) := by
  obtain ⟨r, hr, hcard⟩ := A.exists_natCard_tateModuleLevel hℓ
  rw [TateModule.finrank_eq_of_natCard hcard, hr]

/-- **The rank of the Tate module.** At a prime `ℓ` nonzero in the ground field, the `ℓ`-adic
Tate module of an abelian variety of dimension `g` has rank `2g` over `ℤ_ℓ`. -/
theorem finrank_tateModule {g : ℕ} (hg : A.dim = g) (hℓ : (ℓ : K) ≠ 0) :
    Module.finrank ℤ_[ℓ] (A.tateModule ℓ) = 2 * g := by
  have h := A.pow_finrank_tateModule hℓ
  rw [A.deg_mulBy_of_dim_eq hg, Int.natAbs_natCast] at h
  exact Nat.pow_right_injective (Fact.out : ℓ.Prime).two_le h

/-- At a prime `ℓ` nonzero in the ground field, the torsion level `A(K^sep)[ℓ ^ n]` has
`(ℓ ^ n) ^ rank T_ℓ A` elements. -/
theorem natCard_tateModuleLevel (hℓ : (ℓ : K) ≠ 0) (n : ℕ) :
    Nat.card (TateModuleLevel ℓ (A.Points (SeparableClosure K)) n) =
      (ℓ ^ n) ^ Module.finrank ℤ_[ℓ] (A.tateModule ℓ) := by
  obtain ⟨r, -, hcard⟩ := A.exists_natCard_tateModuleLevel hℓ
  rw [TateModule.finrank_eq_of_natCard hcard, hcard]

/-- **The torsion levels are free of the rank of the Tate module.** At a prime `ℓ` nonzero in the
ground field, `A(K^sep)[ℓ ^ n]` is a free `ℤ/ℓ^n`-module of rank `rank T_ℓ A` for every `n`. -/
theorem nonempty_tateModuleLevel_linearEquiv (hℓ : (ℓ : K) ≠ 0) (n : ℕ) :
    Nonempty (TateModuleLevel ℓ (A.Points (SeparableClosure K)) n ≃ₗ[ZMod (ℓ ^ n)]
      (Fin (Module.finrank ℤ_[ℓ] (A.tateModule ℓ)) → ZMod (ℓ ^ n))) :=
  TateModule.nonempty_tateModuleLevel_linearEquiv_of_natCard (A.natCard_tateModuleLevel hℓ) n

end TauCeti.AlgebraicGeometry.AbelianVariety
