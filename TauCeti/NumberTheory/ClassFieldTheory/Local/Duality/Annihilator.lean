/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.Duality.Cardinality
public import TauCeti.NumberTheory.ClassFieldTheory.Local.EulerCharacteristic.Theorem
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree.Module
public import TauCeti.Topology.Algebra.GroupAction.InternalHom.Module

import TauCeti.Algebra.Module.ZMod.Annihilator
import TauCeti.NumberTheory.ClassFieldTheory.FiniteCohomology.Basic
import TauCeti.RingTheory.Length.Card.Basic

/-!
# Annihilators under local Tate duality

Let `K` be a finite extension of `ℚ_p` (`TauCeti.FinitePadicExtension K p`), `n ≠ 0`, `M` a finite
discrete `G_K`-module killed by `n`, and `M' = Hom(M, μₙ)` its Kummer dual
(`TauCeti.InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n)`). Local Tate duality in degree
one (`TauCeti.ClassFieldTheory.dualityMap1_kummerCoeff_bijective`) identifies `H¹(G_K, M)` with
the characters of `H¹(G_K, M')` valued in `H²(G_K, μₙ) ≃ ℤ/n`. So the annihilator in `H¹(G_K, M)`
of a subgroup `Y ≤ H¹(G_K, M')` has order `#H¹(G_K, M) / #Y`.

Tate's local Euler characteristic formula (`TauCeti.ClassFieldTheory.natCard_H1_eq_mul`) and
`#H²(G_K, M) = #H⁰(G_K, M')` (`TauCeti.ClassFieldTheory.natCard_H2_eq_natCard_H0_internalHom`)
express the order of `H¹(G_K, M)` through invariants:

```text
#H¹(G_K, M) = #H⁰(G_K, M) · #H⁰(G_K, M') · p ^ ([K : ℚ_p] · v_p(#M)).
```

For `M = L/ℓ^m L` with `L` free of rank `d` over `ℤ_ℓ` and `ℓ = p` the residue characteristic
of `K`, the last factor is `p^{m d [K : ℚ_p]}`. For a prime `ℓ ≠ p`, `#M` is prime to `p` and the
last factor is `1`.

The three statements that do not mention the Euler characteristic,
`natCard_ker_compl₂_dualityMap1_mul_natCard`, `eq_ker_compl₂_dualityMap1_iff` and
`natCard_mul_natCard_le_natCard_H1_of_forall_dualityMap1_eq_zero`, hold over every
nonarchimedean local field in which `n` is invertible, of any characteristic.

## Main results

* `TauCeti.ClassFieldTheory.natCard_H1_eq_natCard_H0_mul_natCard_H0_internalHom_mul`: the order of
  `H¹(G_K, M)` through the invariants of `M` and `M'`; for `n` prime to `p` it is
  `#H⁰(G_K, M) · #H⁰(G_K, M')` (`natCard_H1_eq_natCard_H0_mul_natCard_H0_internalHom`), and over a
  local ring `O` acting `G_K`-linearly on `M` this becomes the length equality
  `length_H1_eq_length_H0_add_length_H0_internalHom`.
* `TauCeti.ClassFieldTheory.natCard_ker_compl₂_dualityMap1_mul_natCard`: for every subgroup
  `Y ≤ H¹(G_K, M')`, `#Y^⊥ · #Y = #H¹(G_K, M)`, where `Y^⊥ ≤ H¹(G_K, M)` is its annihilator under
  `dualityMap1`; `natCard_ker_compl₂_dualityMap1_mul_natCard_eq_mul` combines it with the
  Euler characteristic.
* `TauCeti.ClassFieldTheory.natCard_mul_natCard_le_natCard_H1_of_forall_dualityMap1_eq_zero`:
  orthogonal subgroups `U ≤ H¹(G_K, M)` and `Y ≤ H¹(G_K, M')` satisfy `#U · #Y ≤ #H¹(G_K, M)`;
  `natCard_mul_natCard_le_of_forall_dualityMap1_eq_zero` combines it with the Euler
  characteristic, `#U · #Y ≤ #H⁰(G_K, M) · #H⁰(G_K, M') · p ^ ([K : ℚ_p] · v_p(#M))`.
* `TauCeti.ClassFieldTheory.eq_ker_compl₂_dualityMap1_iff`: `U` is the exact annihilator of `Y`
  if and only if `U` is orthogonal to `Y` and `#U · #Y = #H¹(G_K, M)`.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., I, Corollary 2.3 and Theorem 2.8.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (7.2.6) and
  (7.3.1).
-/

public noncomputable section

namespace TauCeti.ClassFieldTheory

open ContCohomology

variable (p : ℕ) [Fact p.Prime]
  {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n : ℕ}
  (M : Type) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
  [Finite M]

/-! ### Annihilators over a nonarchimedean local field in which `n` is invertible -/

section General

/-- **Exact annihilators under local Tate duality, by counting.** Over a nonarchimedean local field
`K` in which `n` is invertible, for a finite discrete `G_K`-module `M` killed by `n`, a subgroup
`U ≤ H¹(G_K, M)` is the annihilator of `Y ≤ H¹(G_K, Hom(M, μₙ))` under `dualityMap1` if and only
if `U` is orthogonal to `Y` and `#U · #Y = #H¹(G_K, M)`. -/
theorem eq_ker_compl₂_dualityMap1_iff (hn : IsUnit (n : K)) (hM : ∀ x : M, n • x = 0)
    (U : AddSubgroup (H1 (AbsoluteGaloisGroup K) M))
    (Y : AddSubgroup (H1 (AbsoluteGaloisGroup K)
      (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n)))) :
    U = ((dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n)).compl₂ Y.subtype).ker ↔
      (∀ x ∈ U, ∀ y ∈ Y, dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n) x y = 0) ∧
        Nat.card U * Nat.card Y = Nat.card (H1 (AbsoluteGaloisGroup K) M) := by
  have : NeZero n := NeZero.of_neZero_natCast K (h := ⟨hn.ne_zero⟩)
  have : Finite (H1 (AbsoluteGaloisGroup K)
      (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n))) :=
    finite_H1_of_nsmul_eq_zero hn.ne_zero _ (InternalHom.nsmul_eq_zero_of_domain hM)
  exact (dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n)
    ).eq_ker_compl₂_subtype_iff_forall_eq_zero_and_natCard_mul_eq_of_addEquiv_zmod
      (explicitH2MuEquivZMod K hn) (dualityMap1_kummerCoeff_bijective hn M hM)
      (nsmul_H1_eq_zero (G := AbsoluteGaloisGroup K) (InternalHom.nsmul_eq_zero_of_domain hM)) U Y

/-- **Order of an annihilator under local Tate duality.** Over a nonarchimedean local field `K` in
which `n` is invertible, for a finite discrete `G_K`-module `M` killed by `n` and every subgroup
`Y` of `H¹(G_K, Hom(M, μₙ))`, the annihilator `Y^⊥ ≤ H¹(G_K, M)` of `Y` under `dualityMap1`
satisfies `#Y^⊥ · #Y = #H¹(G_K, M)`. -/
theorem natCard_ker_compl₂_dualityMap1_mul_natCard (hn : IsUnit (n : K))
    (hM : ∀ x : M, n • x = 0)
    (Y : AddSubgroup (H1 (AbsoluteGaloisGroup K)
      (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n)))) :
    Nat.card ((dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n)).compl₂ Y.subtype).ker *
        Nat.card Y =
      Nat.card (H1 (AbsoluteGaloisGroup K) M) :=
  ((eq_ker_compl₂_dualityMap1_iff M hn hM _ Y).mp rfl).2

/-- **Orthogonal subgroups under local Tate duality.** Over a nonarchimedean local field `K` in
which `n` is invertible, for a finite discrete `G_K`-module `M` killed by `n`, subgroups
`U ≤ H¹(G_K, M)` and `Y ≤ H¹(G_K, Hom(M, μₙ))` orthogonal under `dualityMap1` satisfy
`#U · #Y ≤ #H¹(G_K, M)`. -/
theorem natCard_mul_natCard_le_natCard_H1_of_forall_dualityMap1_eq_zero (hn : IsUnit (n : K))
    (hM : ∀ x : M, n • x = 0) {U : AddSubgroup (H1 (AbsoluteGaloisGroup K) M)}
    {Y : AddSubgroup (H1 (AbsoluteGaloisGroup K)
      (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n)))}
    (horth : ∀ x ∈ U, ∀ y ∈ Y,
      dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n) x y = 0) :
    Nat.card U * Nat.card Y ≤ Nat.card (H1 (AbsoluteGaloisGroup K) M) := by
  have : NeZero n := NeZero.of_neZero_natCast K (h := ⟨hn.ne_zero⟩)
  have : Finite (H1 (AbsoluteGaloisGroup K) M) := finite_H1_of_nsmul_eq_zero hn.ne_zero M hM
  let eC := explicitH2MuEquivZMod K hn
  let d := dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n)
  exact (d.compr₂ eC.toAddMonoidHom).natCard_mul_natCard_le_zmod
    (eC.addMonoidHomCongrRight.bijective.comp (dualityMap1_kummerCoeff_bijective hn M hM))
    (nsmul_H1_eq_zero (G := AbsoluteGaloisGroup K) (InternalHom.nsmul_eq_zero_of_domain hM))
    fun x hx y hy ↦ by simp [d, horth x hx y hy]

end General

/-! ### The Euler characteristic form over finite extensions of `ℚ_p` -/

section Padic

variable [FinitePadicExtension K p] [NeZero n]

/-- **Order of `H¹` through invariants.** Over a finite extension `K` of `ℚ_p`, for a finite
discrete `G_K`-module `M` killed by `n ≠ 0`,
`#H¹(G_K, M) = #H⁰(G_K, M) · #H⁰(G_K, Hom(M, μₙ)) · p ^ ([K : ℚ_p] · v_p(#M))`. -/
theorem natCard_H1_eq_natCard_H0_mul_natCard_H0_internalHom_mul (hM : ∀ x : M, n • x = 0) :
    Nat.card (H1 (AbsoluteGaloisGroup K) M) =
      Nat.card (H0 (AbsoluteGaloisGroup K) M) *
        Nat.card (H0 (AbsoluteGaloisGroup K)
          (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n))) *
        p ^ (Module.finrank ℚ_[p] K * padicValNat p (Nat.card M)) := by
  have := FinitePadicExtension.charZero K p
  rw [natCard_H1_eq_mul p K M,
    natCard_H2_eq_natCard_H0_internalHom (NeZero.ne (n : K)).isUnit M hM]

/-- **Order of an annihilator under local Tate duality, through invariants.** Over a finite
extension `K` of `ℚ_p`, for a finite discrete `G_K`-module `M` killed by `n ≠ 0` and every subgroup
`Y` of `H¹(G_K, Hom(M, μₙ))`, the annihilator `Y^⊥ ≤ H¹(G_K, M)` of `Y` under `dualityMap1`
satisfies `#Y^⊥ · #Y = #H⁰(G_K, M) · #H⁰(G_K, Hom(M, μₙ)) · p ^ ([K : ℚ_p] · v_p(#M))`. -/
theorem natCard_ker_compl₂_dualityMap1_mul_natCard_eq_mul (hM : ∀ x : M, n • x = 0)
    (Y : AddSubgroup (H1 (AbsoluteGaloisGroup K)
      (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n)))) :
    Nat.card ((dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n)).compl₂ Y.subtype).ker *
        Nat.card Y =
      Nat.card (H0 (AbsoluteGaloisGroup K) M) *
        Nat.card (H0 (AbsoluteGaloisGroup K)
          (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n))) *
        p ^ (Module.finrank ℚ_[p] K * padicValNat p (Nat.card M)) := by
  have := FinitePadicExtension.charZero K p
  rw [natCard_ker_compl₂_dualityMap1_mul_natCard M (NeZero.ne (n : K)).isUnit hM Y,
    natCard_H1_eq_natCard_H0_mul_natCard_H0_internalHom_mul p M hM]

/-- **Orthogonal subgroups under local Tate duality.** Over a finite extension `K` of `ℚ_p`, for
a finite discrete `G_K`-module `M` killed by `n ≠ 0`, subgroups `U ≤ H¹(G_K, M)` and
`Y ≤ H¹(G_K, Hom(M, μₙ))` orthogonal under `dualityMap1` satisfy
`#U · #Y ≤ #H⁰(G_K, M) · #H⁰(G_K, Hom(M, μₙ)) · p ^ ([K : ℚ_p] · v_p(#M))`. -/
theorem natCard_mul_natCard_le_of_forall_dualityMap1_eq_zero (hM : ∀ x : M, n • x = 0)
    {U : AddSubgroup (H1 (AbsoluteGaloisGroup K) M)}
    {Y : AddSubgroup (H1 (AbsoluteGaloisGroup K)
      (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n)))}
    (horth : ∀ x ∈ U, ∀ y ∈ Y,
      dualityMap1 (AbsoluteGaloisGroup K) M (KummerCoeff K n) x y = 0) :
    Nat.card U * Nat.card Y ≤
      Nat.card (H0 (AbsoluteGaloisGroup K) M) *
        Nat.card (H0 (AbsoluteGaloisGroup K)
          (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n))) *
        p ^ (Module.finrank ℚ_[p] K * padicValNat p (Nat.card M)) := by
  have := FinitePadicExtension.charZero K p
  rw [← natCard_H1_eq_natCard_H0_mul_natCard_H0_internalHom_mul p M hM]
  exact natCard_mul_natCard_le_natCard_H1_of_forall_dualityMap1_eq_zero M
    (NeZero.ne (n : K)).isUnit hM horth

end Padic

/-- **The order of `H¹` with coefficients prime to `p`.** Over a finite extension `K` of `ℚ_p`,
for a finite discrete `G_K`-module `M` killed by `n` with `p ∤ n`,
`#H¹(G_K, M) = #H⁰(G_K, M) · #H⁰(G_K, Hom(M, μₙ))`: the prime-to-`p` Euler characteristic
formula combined with local duality `#H²(G_K, M) = #H⁰(G_K, Hom(M, μₙ))`. -/
theorem natCard_H1_eq_natCard_H0_mul_natCard_H0_internalHom [FinitePadicExtension K p]
    (hpn : ¬ p ∣ n) (hM : ∀ x : M, n • x = 0) :
    Nat.card (H1 (AbsoluteGaloisGroup K) M) =
      Nat.card (H0 (AbsoluteGaloisGroup K) M) *
        Nat.card (H0 (AbsoluteGaloisGroup K)
          (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n))) := by
  have := FinitePadicExtension.charZero K p
  have : NeZero n := ⟨fun h ↦ hpn (h ▸ dvd_zero p)⟩
  rw [natCard_H1_eq_natCard_H0_mul_natCard_H2_of_not_dvd_of_nsmul_eq_zero p hpn M hM,
    natCard_H2_eq_natCard_H0_internalHom (NeZero.ne (n : K)).isUnit M hM]

/-- **The length of `H¹` with coefficients prime to `p`.** Over a finite extension `K` of `ℚ_p`,
for a finite discrete `G_K`-module `M` over a commutative local ring `O` (with `O`-linear
`G_K`-action) killed by `n` with `p ∤ n`,
`length_O H¹(G_K, M) = length_O H⁰(G_K, M) + length_O H⁰(G_K, Hom(M, μₙ))`, where the dual
invariants carry the domain `O`-module structure `InternalHom.fixedPointsDomainModule`. -/
theorem length_H1_eq_length_H0_add_length_H0_internalHom [FinitePadicExtension K p]
    (O : Type*) [CommRing O] [IsLocalRing O] [Module O M]
    [SMulCommClass (AbsoluteGaloisGroup K) O M] [ContinuousConstSMul O M]
    (hpn : ¬ p ∣ n) (hM : ∀ x : M, n • x = 0) :
    letI := InternalHom.fixedPointsDomainModule O (AbsoluteGaloisGroup K) M (N := KummerCoeff K n)
    Module.length O (H1 (AbsoluteGaloisGroup K) M) =
      Module.length O (H0 (AbsoluteGaloisGroup K) M) +
        Module.length O (H0 (AbsoluteGaloisGroup K)
          (InternalHom (AbsoluteGaloisGroup K) M (KummerCoeff K n))) := by
  let := InternalHom.fixedPointsDomainModule O (AbsoluteGaloisGroup K) M (N := KummerCoeff K n)
  have : NeZero n := ⟨fun h ↦ hpn (h ▸ dvd_zero p)⟩
  exact length_eq_add_of_natCard_eq_mul
    (natCard_H1_eq_natCard_H0_mul_natCard_H0_internalHom p M hpn hM)

end TauCeti.ClassFieldTheory
