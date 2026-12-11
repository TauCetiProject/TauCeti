/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Divisibility
public import TauCeti.AlgebraicGeometry.AbelianVariety.TateModule.Basic
import Mathlib.AlgebraicGeometry.Sites.EtalePoint

/-!
# Divisibility of geometric points and of Tate maps

Let `A` be an abelian variety over a field `K` and `ℓ` a prime such that multiplication by `ℓ`
on `A` is surjective and étale; this holds whenever `ℓ` is nonzero in `K`. Then the points of `A`
with values in a separably closed field `Ω` containing `K` form an `ℓ`-divisible group: the fibre
of `[ℓ]` over an `Ω`-valued point is a nonempty étale `Ω`-scheme, so it has an `Ω`-valued point.
Consequently multiplication by `ℓ` maps the `ℓ ^ (n + 1)`-torsion of `A(K^sep)` onto its
`ℓ ^ n`-torsion, every point of `A[ℓ ^ n](K^sep)` is the projection of a point of the Tate module
`T_ℓ A`, and `T_ℓ A / ℓ ^ n T_ℓ A ≅ A[ℓ ^ n](K^sep)` by `TauCeti.TateModule.quotientEquivLevel`.

Divisibility of homomorphisms is detected on Tate modules: a homomorphism `f : A ⟶ B` is `ℓ ^ r`
times a homomorphism exactly when its Tate map `T_ℓ f` is `ℓ ^ r` times a `ℤ_ℓ`-linear map.
Indeed, if `T_ℓ f = ℓ ^ r h`, then `f` kills every point of `A[ℓ ^ r](K^sep)`, since each is the
projection of a point of `T_ℓ A`; as `A[ℓ ^ r]` is étale, `f` then kills the torsion scheme, and
`AbelianVariety.existsUnique_comp_mulBy_eq_iff_of_etale` divides it by `ℓ ^ r`.

## Main results

* `AbelianVariety.exists_zpow_eq_of_isSepClosed`: if `[n]` is surjective and étale, every
  `Ω`-valued point of `A` is the `n`-th multiple of one.
* `AbelianVariety.tateModuleTransition_surjective`: the transition maps of the `ℓ`-power torsion
  tower of `A(K^sep)` are surjective.
* `AbelianVariety.exists_pow_eq_iff_exists_smul_eq_tateMap`: `f` is divisible by `ℓ ^ r` in
  `Hom(A, B)` if and only if `T_ℓ f` is divisible by `ℓ ^ r`.

## References

* J. S. Milne, *Abelian Varieties*, version 2.0 (2008), Theorem 7.2 and Remark 7.3, for the
  `ℓ`-torsion of `A(K^sep)`, and Lemma 10.16, for detecting divisibility on Tate modules.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

variable {K : Type u} [Field K]

/-- **Geometric points are divisible.** If multiplication by `n` on `A` is surjective and étale,
then every point of `A` with values in a separably closed field `Ω` containing `K` is the `n`-th
multiple of such a point, written `z ^ n` for the group law on points. -/
theorem exists_zpow_eq_of_isSepClosed (A : AbelianVariety K) (n : ℤ) {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] [Algebra K Ω] [Surjective (Hom.toSchemeHom (mulBy A n))]
    [Etale (Hom.toSchemeHom (mulBy A n))]
    (y : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶ A.toOver) :
    ∃ z : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⟶ A.toOver, z ^ n = y := by
  obtain ⟨x, hx⟩ := (Hom.toSchemeHom (mulBy A n)).surjective (y.left (default : Spec (.of Ω)))
  -- The fibre of `[n]` over `y` is étale over `Ω`, so it has an `Ω`-valued point.
  obtain ⟨l, hl, -⟩ :=
    Scheme.exists_fac_of_etale_of_isSepClosed (Hom.toSchemeHom (mulBy A n)) y.left x hx
  have hl' : l ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := by
    rw [← Over.w (Hom.toOverHom (mulBy A n)), ← Category.assoc, hl]
    exact Over.w y
  refine ⟨Over.homMk l hl', ?_⟩
  rw [← comp_toOverHom_mulBy]
  ext1
  simpa only [Over.comp_left, Over.homMk_left] using hl

/-- **The `ℓ`-power torsion tower of `A(K^sep)` has surjective transitions.** If multiplication
by `ℓ` on `A` is surjective and étale, then multiplication by `ℓ` maps the `ℓ ^ (n + 1)`-torsion
of the points of `A` over the separable closure of `K` onto the `ℓ ^ n`-torsion. -/
theorem tateModuleTransition_surjective (A : AbelianVariety K) (ℓ : ℕ)
    [Surjective (Hom.toSchemeHom (mulBy A ℓ))] [Etale (Hom.toSchemeHom (mulBy A ℓ))] (n : ℕ) :
    Function.Surjective (tateModuleTransition ℓ A.geometricPoints n) := by
  rintro ⟨x, hx⟩
  obtain ⟨z, hz⟩ := exists_zpow_eq_of_isSepClosed A ℓ x.toMul
  have hz' : ℓ • Additive.ofMul z = x := by
    rw [← ofMul_pow, ← zpow_natCast, hz, ofMul_toMul]
  refine ⟨⟨Additive.ofMul z, ?_⟩, Subtype.ext (by rw [tateModuleTransition_apply]; exact hz')⟩
  rw [AddSubgroup.torsionBy.nsmul_iff, pow_succ', mul_nsmul, hz']
  exact AddSubgroup.torsionBy.nsmul_iff.mp hx

/-- Multiplication by `n ^ r` inherits from multiplication by `n` every property of scheme
morphisms that holds for identities and is stable under composition, such as surjectivity and
étaleness. -/
private theorem toSchemeHom_mulBy_pow_mem (P : MorphismProperty Scheme.{u})
    [P.IsMultiplicative] (A : AbelianVariety K) (n : ℤ)
    (h : P (Hom.toSchemeHom (mulBy A n))) (r : ℕ) : P (Hom.toSchemeHom (mulBy A (n ^ r))) := by
  induction r with
  | zero =>
    rw [pow_zero, mulBy_one, Hom.toSchemeHom_id]
    exact P.id_mem _
  | succ r ih =>
    rw [pow_succ, mulBy_mul, Hom.toSchemeHom_comp]
    exact P.comp_mem _ _ h ih

/-- **Tate maps detect divisibility.** Let `ℓ` be a prime such that multiplication by `ℓ` on `A`
is surjective and étale, as it is when `ℓ` is nonzero in `K`. A homomorphism `f : A ⟶ B` is
`ℓ ^ r` times a homomorphism if and only if its Tate map `T_ℓ f` is `ℓ ^ r` times a `ℤ_ℓ`-linear
map `T_ℓ A → T_ℓ B`. -/
theorem exists_pow_eq_iff_exists_smul_eq_tateMap {A B : AbelianVariety K} (ℓ : ℕ)
    [Fact ℓ.Prime] [Surjective (Hom.toSchemeHom (mulBy A ℓ))]
    [Etale (Hom.toSchemeHom (mulBy A ℓ))] (f : A ⟶ B) (r : ℕ) :
    (∃ h : A ⟶ B, h ^ (ℓ ^ r) = f) ↔
      ∃ h : A.tateModule ℓ →ₗ[ℤ_[ℓ]] B.tateModule ℓ, (ℓ ^ r : ℤ_[ℓ]) • h = tateMap ℓ f := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨tateMap ℓ h, by rw [tateMap_pow, ← Nat.cast_smul_eq_nsmul ℤ_[ℓ], Nat.cast_pow]⟩
  rintro ⟨h, hh⟩
  have : Surjective (Hom.toSchemeHom (mulBy A ((ℓ : ℤ) ^ r))) :=
    toSchemeHom_mulBy_pow_mem @Surjective.{u} A ℓ ‹_› r
  have : Etale (Hom.toSchemeHom (mulBy A ((ℓ : ℤ) ^ r))) :=
    toSchemeHom_mulBy_pow_mem @Etale.{u} A ℓ ‹_› r
  suffices hf : ∃! g : A ⟶ B, g ≫ mulBy B ((ℓ : ℤ) ^ r) = f by
    obtain ⟨g, hg, -⟩ := hf
    refine ⟨g, ?_⟩
    rw [← hg, mulBy_eq_zpow, Hom.comp_zpow, Category.comp_id, ← Nat.cast_pow, zpow_natCast]
  refine (existsUnique_comp_mulBy_eq_iff_of_etale (SeparableClosure K) f).mpr fun x hx ↦ ?_
  -- The `ℓ ^ r`-torsion point `x` is the projection of a point `t` of the Tate module.
  obtain ⟨t, ht⟩ := TateModule.proj_surjective (tateModuleTransition_surjective A ℓ) r
    ⟨Additive.ofMul x, by
      rw [AddSubgroup.torsionBy.nsmul_iff, ← ofMul_pow, ← zpow_natCast, Nat.cast_pow, hx,
        ofMul_one]⟩
  -- The projection of `T_ℓ f t = ℓ ^ r • h t` to the `ℓ ^ r`-torsion level vanishes.
  have h0 : TateModule.proj r (tateMap ℓ f t) = 0 := by
    rw [← hh, LinearMap.smul_apply, TateModule.proj_eq_zero_iff]
    exact ⟨h t, by rw [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], Nat.cast_pow]⟩
  have hft := coe_proj_tateMap ℓ f t r
  rw [h0, ht] at hft
  exact hft.symm

end TauCeti.AlgebraicGeometry.AbelianVariety
