/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Torsion
public import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Basic
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Etale
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Product
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Torsionless
import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Divisibility
import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Rank
import TauCeti.NumberTheory.Padics.PadicInt.LiftBaseChange
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Homomorphism groups of abelian varieties are free of finite rank

Let `A` and `B` be abelian varieties over a field `K`, of any characteristic. This file proves that
the group `Hom(A, B)` of homomorphisms over `K` is a free `ℤ`-module of finite rank, and that it is
faithfully represented on Tate modules: for a prime `ℓ` nonzero in `K`, the map
`ℤ_ℓ ⊗ Hom(A, B) → Hom_{ℤ_ℓ}(T_ℓ A, T_ℓ B)` is injective with torsion-free cokernel. In particular
the endomorphism ring of `A` is free of finite rank over `ℤ`, and its endomorphism algebra
`End0 A = ℚ ⊗ End A` is finite-dimensional over `ℚ`.

Two facts are combined. A homomorphism is divisible by `ℓ ^ m` as soon as its action on Tate
modules is (`AbelianVariety.exists_pow_eq_iff_exists_smul_eq_tateMap`), and homomorphisms are
separated by additive functionals `Hom(A, B) → ℤ` coming from intersection numbers
(`AbelianVariety.injective_dual_eval_hom`). By the first, the rank of a finitely generated subgroup
of `Hom(A, B)` closed under division is at most the rank of `Hom_{ℤ_ℓ}(T_ℓ A, T_ℓ B)`; by the
second, closing a finitely generated subgroup under division keeps it finitely generated.
The degree function on homomorphisms is not used.

The rank of `Hom(A, B)` is bounded here by `rank T_ℓ A * rank T_ℓ B`, in terms of the ranks of the
Tate modules. The value `2 dim A` of the rank of `T_ℓ A` (`AbelianVariety.finrank_tateModule`)
turns this into the bound `4 dim A dim B`.

## Main results

* `AbelianVariety.Hom.instModuleFinite`: `Hom(A, B)` is a finitely generated `ℤ`-module (a scoped
  instance, as is the group structure itself).
* `AbelianVariety.End.instModuleFinite`: so is `End A`.
* `AbelianVariety.finrank_hom_le_finrank_tateModule_mul`: the rank of `Hom(A, B)` is at most
  `rank T_ℓ A * rank T_ℓ B`.
* `AbelianVariety.finrank_hom_piObj`: the rank of `Hom(A, ∏ S_j)` is the sum of the ranks of the
  `Hom(A, S_j)`.
* `AbelianVariety.injective_liftBaseChange_tateMap` and
  `AbelianVariety.isTorsionFree_quotient_range_liftBaseChange_tateMap`: `ℤ_ℓ ⊗ Hom(A, B)` embeds
  into `Hom_{ℤ_ℓ}(T_ℓ A, T_ℓ B)`, with torsion-free cokernel.
* `AbelianVariety.injective_tateMap`: a homomorphism is determined by its action on `T_ℓ`.

Since `Hom(A, B)` and `End A` are torsion-free, the first two instances make them free `ℤ`-modules,
`Module.Free ℤ (Additive (A ⟶ B))` and `Module.Free ℤ (End A)`. Instance search finds this through
Mathlib's `Module.free_of_finite_type_torsion_free'`, so there is no separate declaration for it.

## References

* D. Mumford, *Abelian Varieties*, §19, Theorem 3 and Corollary 1.
* J. S. Milne, *Abelian Varieties* (2008), Chapter I, Theorem 10.15 and Lemma 10.16.
-/

public section

open CategoryTheory AlgebraicGeometry Limits TensorProduct

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K} {ℓ : ℕ} [Fact ℓ.Prime]

/-- The Tate realization `Hom(A, B) → Hom_{ℤ_ℓ}(T_ℓ A, T_ℓ B)` detects divisibility by powers of a
prime `ℓ` nonzero in the ground field, in the form used for `p`-adic extensions of maps. -/
private theorem exists_eq_pow_smul_of_tateMap_eq (hℓ : (ℓ : K) ≠ 0) (m : ℕ)
    (x : Additive (A ⟶ B)) (t : A.tateModule ℓ →ₗ[ℤ_[ℓ]] B.tateModule ℓ)
    (hx : (tateMapAddMonoidHom ℓ).toIntLinearMap x = (ℓ : ℤ_[ℓ]) ^ m • t) :
    ∃ y, x = (ℓ : ℤ) ^ m • y := by
  have : Etale (Hom.toSchemeHom (mulBy A ℓ)) :=
    A.etale_mulBy_of_intCast_ne_zero (by rwa [Int.cast_natCast])
  obtain ⟨h, hh⟩ := (exists_pow_eq_iff_exists_smul_eq_tateMap ℓ x.toMul m).2
    ⟨t, by simpa using hx.symm⟩
  exact ⟨.ofMul h, by rw [← ofMul_toMul x, ← hh, ofMul_pow, ← natCast_zsmul, Nat.cast_pow]⟩

/-- For a prime `ℓ` nonzero in the ground field, the rank of `Hom(A, B)` is at most the product of
the ranks of the Tate modules `T_ℓ A` and `T_ℓ B`. -/
theorem finrank_hom_le_finrank_tateModule_mul (A B : AbelianVariety K) (hℓ : (ℓ : K) ≠ 0) :
    Module.finrank ℤ (Additive (A ⟶ B)) ≤
      Module.finrank ℤ_[ℓ] (A.tateModule ℓ) * Module.finrank ℤ_[ℓ] (B.tateModule ℓ) := by
  have := A.free_tateModule hℓ
  have := A.finite_tateModule hℓ
  have := B.free_tateModule hℓ
  have := B.finite_tateModule hℓ
  rw [← Module.finrank_linearMap ℤ_[ℓ] ℤ_[ℓ]]
  exact Module.finrank_le_of_rank_le (LinearMap.rank_le_finrank_padicInt _
    (Module.rank_lt_aleph0 _ _) (injective_dual_eval_hom A B) (exists_eq_pow_smul_of_tateMap_eq hℓ))

namespace Hom

/-- **Homomorphism groups of abelian varieties are finitely generated**, over any field. As they are
torsion-free, they are free `ℤ`-modules, by instance search. -/
scoped instance instModuleFinite : Module.Finite ℤ (Additive (A ⟶ B)) := by
  obtain ⟨ℓ, hp, hℓ⟩ := exists_prime_natCast_ne_zero K
  have : Fact ℓ.Prime := ⟨hp⟩
  have := A.free_tateModule hℓ
  have := A.finite_tateModule hℓ
  have := B.finite_tateModule hℓ
  exact LinearMap.finite_int_of_padicInt _ (Module.rank_lt_aleph0 _ _)
    (injective_dual_eval_hom A B) (exists_eq_pow_smul_of_tateMap_eq hℓ)

end Hom

namespace End

/-- The endomorphism ring of an abelian variety is a finitely generated `ℤ`-module, hence free, as
it is torsion-free. In particular `End0 A` is a finite-dimensional `ℚ`-algebra, by base change. -/
instance instModuleFinite : Module.Finite ℤ (End A) :=
  .of_surjective (compEnd A A (.ofMul (𝟙 A))) fun x ↦ ⟨.ofMul x.toHom, by ext; simp⟩

end End

/-- The rank of the group of homomorphisms into a finite product is the sum of the ranks. -/
theorem finrank_hom_piObj (A : AbelianVariety K) {J : Type*} [Fintype J]
    (S : J → AbelianVariety K) :
    Module.finrank ℤ (Additive (A ⟶ ∏ᶜ S)) =
      ∑ j, Module.finrank ℤ (Additive (A ⟶ S j)) := by
  let e : Additive (A ⟶ ∏ᶜ S) ≃+ ∀ j, Additive (A ⟶ S j) :=
    { toFun f j := .ofMul (f.toMul ≫ Pi.π S j)
      invFun g := .ofMul (Pi.lift fun j ↦ (g j).toMul)
      left_inv f := Additive.toMul.injective (Pi.hom_ext _ _ fun j ↦ by simp)
      right_inv g := funext fun j ↦ Additive.toMul.injective (by simp)
      map_add' f g := funext fun j ↦ Additive.toMul.injective (by simp) }
  rw [e.toIntLinearEquiv.finrank_eq, Module.finrank_pi_fintype]

/-- For a prime `ℓ` nonzero in the ground field, the map
`ℤ_ℓ ⊗ Hom(A, B) → Hom_{ℤ_ℓ}(T_ℓ A, T_ℓ B)` given by the action on Tate modules is injective. -/
theorem injective_liftBaseChange_tateMap (A B : AbelianVariety K) (hℓ : (ℓ : K) ≠ 0) :
    Function.Injective
      ((tateMapAddMonoidHom (A := A) (B := B) ℓ).toIntLinearMap.liftBaseChange ℤ_[ℓ]) :=
  LinearMap.injective_liftBaseChange_padicInt _ (exists_eq_pow_smul_of_tateMap_eq hℓ)

/-- For a prime `ℓ` nonzero in the ground field, the cokernel of
`ℤ_ℓ ⊗ Hom(A, B) → Hom_{ℤ_ℓ}(T_ℓ A, T_ℓ B)` is torsion-free. -/
theorem isTorsionFree_quotient_range_liftBaseChange_tateMap (A B : AbelianVariety K)
    (hℓ : (ℓ : K) ≠ 0) :
    Module.IsTorsionFree ℤ_[ℓ] ((A.tateModule ℓ →ₗ[ℤ_[ℓ]] B.tateModule ℓ) ⧸
      LinearMap.range ((tateMapAddMonoidHom (A := A) (B := B) ℓ).toIntLinearMap.liftBaseChange
        ℤ_[ℓ])) := by
  have := B.free_tateModule hℓ
  refine LinearMap.isTorsionFree_quotient_range_liftBaseChange_padicInt _ (fun t ht ↦ ?_)
    fun x t hx ↦ ?_
  · rw [(smul_eq_zero_iff_right (mod_cast (Fact.out : ℓ.Prime).ne_zero)).1 ht]
    exact zero_mem _
  · simpa using exists_eq_pow_smul_of_tateMap_eq hℓ 1 x t (by simpa using hx)

/-- **The Tate module is faithful.** For a prime `ℓ` nonzero in the ground field, a homomorphism
`f : A ⟶ B` is determined by the induced map `T_ℓ f : T_ℓ A → T_ℓ B`. -/
theorem injective_tateMap (A B : AbelianVariety K) (hℓ : (ℓ : K) ≠ 0) :
    Function.Injective (tateMap ℓ : (A ⟶ B) → _) := fun f g h ↦
  Additive.ofMul.injective <| Module.Flat.tensorProduct_mk_injective (R := ℤ) (S := ℤ_[ℓ]) _ <|
    injective_liftBaseChange_tateMap A B hℓ <| by simpa using h

end TauCeti.AlgebraicGeometry.AbelianVariety
