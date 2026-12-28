/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.MapAlong
public import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Torsion.IsSepClosed
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Rank
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Surjective
-- Proof-only: the torsion of the nonsingular points of a singular cubic.
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Singular

/-!
# Torsion over a separably closed field

Rationality of geometric torsion over a separably closed field is the hypothesis the counts of
`MulByInt/` take of the base field, so each of them holds here and the algebraically closed
hypothesis they carried weakens to a separably closed one. The rationality theorem itself lives
with the division-polynomial torsion theory in `DivisionPolynomial.Torsion.IsSepClosed`.

## Main results

* `TauCeti.Isogeny.card_ker_mulByIntIsogeny` and `WeierstrassCurve.Affine.natCard_torsionBy`:
  `#E[n] = n ²`, in the kernel and the torsion-subgroup forms.
* `WeierstrassCurve.natCard_torsionBy`: the same count read on `W.toAffine.Point` itself,
  rather than on the trivial base change `W⁄K`; `WeierstrassCurve.natCard_submodule_torsionBy`
  counts Mathlib's submodule `Submodule.torsionBy ℤ` instead of the subgroup.
* `WeierstrassCurve.torsionMapAlong_bijective`: the `N`-torsion does not grow from a separably
  closed field to any field with a field map from it.
* `WeierstrassCurve.torsionMapAlong_bijective_of_natCard`: nor from any field already having all
  `N²` points of `E[N]` to any field with a field map from it.
* `TauCeti.Isogeny.card_ker_mulByPrimeIsogeny`,
  `TauCeti.Isogeny.finrank_ker_mulByPrimeIsogeny` and
  `TauCeti.Isogeny.nonempty_linearEquiv_ker_mulByPrimeIsogeny`: `E[ℓ] ≅ (ZMod ℓ) ²` at a prime.
* `WeierstrassCurve.Affine.zsmulTorsionSqHom_surjective` and
  `WeierstrassCurve.Affine.exists_zsmul_eq_of_zsmul_eq_zero`: `[n]` carries `E[n ²]` onto `E[n]`.
* `WeierstrassCurve.Affine.exists_point_zsmul_eq_of_zsmul_eq_zero` and
  `WeierstrassCurve.Affine.natCard_setOf_zsmul_eq_zero`: the same two facts on the points of `W`
  itself rather than of `W⁄F`.
* `WeierstrassCurve.Affine.infinite_point`: the points of `W` are infinitely many, the torsion
  alone being unbounded.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.6.4(b).
-/

public section

namespace TauCeti.Isogeny

open WeierstrassCurve.Affine

variable {F : Type*} [Field F] [DecidableEq F] [IsSepClosed F] (W : WeierstrassCurve.Affine F)
  [W.IsElliptic]

open scoped Classical in
/-- **`#ker [n] = n ²`** over a separably closed field, for `n` invertible there: the geometric
`n`-torsion is then rational, which is the only thing the count asks of the base field. -/
theorem card_ker_mulByIntIsogeny {n : ℤ} {hn : psiFunctionField W n ≠ 0} (hchar : (n : F) ≠ 0) :
    Nat.card (mulByIntIsogeny W hn).ker = n.natAbs ^ 2 :=
  card_ker_mulByIntIsogeny_of_torsion_rational W
    (fun _ hP ↦ W.mem_range_baseChange_of_zsmul_eq_zero_of_isSepClosed hchar hP) hchar

-- Not `@[simp]`: `mulByPrimeIsogeny` is an `abbrev`, so `simp` sees through it to
-- `card_ker_mulByIntIsogeny` and `simpNF` rejects the pair as duplicates.
/-- **`#E[ℓ] = ℓ ²`**, for a prime `ℓ` invertible in a separably closed base field. -/
theorem card_ker_mulByPrimeIsogeny {l : ℕ} [hl : Fact l.Prime] (hchar : (l : F) ≠ 0) :
    Nat.card (mulByPrimeIsogeny W l).ker = l ^ 2 := by
  rw [card_ker_mulByIntIsogeny W (by simpa using hchar), Int.natAbs_natCast]

open scoped Classical in
/-- **`E[ℓ]` is two-dimensional over `ZMod ℓ`** for a prime `ℓ` invertible in a separably closed
base field, where the geometric `ℓ`-torsion is rational. -/
@[simp]
theorem finrank_ker_mulByPrimeIsogeny {l : ℕ} [hl : Fact l.Prime] (hchar : (l : F) ≠ 0) :
    Module.finrank (ZMod l) (mulByPrimeIsogeny W l).ker = 2 :=
  finrank_ker_mulByPrimeIsogeny_of_torsion_rational W
    (fun _ hP ↦ W.mem_range_baseChange_of_zsmul_eq_zero_of_isSepClosed
      (by simpa using hchar) hP) hchar

open scoped Classical in
/-- **`E[ℓ] ≅ (ZMod ℓ)²`** for a prime `ℓ` invertible in a separably closed base field. -/
theorem nonempty_linearEquiv_ker_mulByPrimeIsogeny {l : ℕ} [hl : Fact l.Prime]
    (hchar : (l : F) ≠ 0) :
    Nonempty ((mulByPrimeIsogeny W l).ker ≃ₗ[ZMod l] (Fin 2 → ZMod l)) :=
  nonempty_linearEquiv_ker_mulByPrimeIsogeny_of_torsion_rational W
    (fun _ hP ↦ W.mem_range_baseChange_of_zsmul_eq_zero_of_isSepClosed
      (by simpa using hchar) hP) hchar

end TauCeti.Isogeny

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] [DecidableEq F] [IsSepClosed F] (W : Affine F) [W.IsElliptic]

open scoped Classical in
/-- **`#E[n] = n ²`** over a separably closed field in which `n` is invertible, read on Mathlib's
intrinsic torsion subgroup. -/
theorem natCard_torsionBy {n : ℤ} (hchar : (n : F) ≠ 0) :
    Nat.card (AddSubgroup.torsionBy ((W⁄F).toAffine.Point) n) = n.natAbs ^ 2 :=
  natCard_torsionBy_of_torsion_rational W
    (fun _ hP ↦ W.mem_range_baseChange_of_zsmul_eq_zero_of_isSepClosed hchar hP) hchar

open scoped Classical in
/-- **`[n]` carries `E[n ²]` onto `E[n]`** over a separably closed field in which `n` is
invertible. -/
theorem zsmulTorsionSqHom_surjective {n : ℤ} (hchar : (n : F) ≠ 0) :
    Function.Surjective (zsmulTorsionSqHom W n) :=
  zsmulTorsionSqHom_surjective_of_torsion_rational W
    (fun _ hP ↦ W.mem_range_baseChange_of_zsmul_eq_zero_of_isSepClosed
      (by push_cast; exact pow_ne_zero 2 hchar) hP) hchar

open scoped Classical in
/-- **Every `n`-torsion point is `n` times an `n ²`-torsion point**, over a separably closed field
in which `n` is invertible. -/
theorem exists_zsmul_eq_of_zsmul_eq_zero {n : ℤ} (hchar : (n : F) ≠ 0)
    {T : (W⁄F).toAffine.Point} (hT : n • T = 0) :
    ∃ P : (W⁄F).toAffine.Point, n • P = T ∧ (n ^ 2 : ℤ) • P = 0 :=
  exists_zsmul_eq_of_zsmul_eq_zero_of_torsion_rational W
    (fun _ hP ↦ W.mem_range_baseChange_of_zsmul_eq_zero_of_isSepClosed
      (by push_cast; exact pow_ne_zero 2 hchar) hP) hchar hT

/-- **Every `n`-torsion point of `W` is `n` times a point of `W`**, over a separably closed field
in which `n` is invertible. -/
theorem exists_point_zsmul_eq_of_zsmul_eq_zero {n : ℤ} (hchar : (n : F) ≠ 0) {T : W.Point}
    (hT : n • T = 0) : ∃ R : W.Point, n • R = T := by
  obtain ⟨P, hP, -⟩ := W.exists_zsmul_eq_of_zsmul_eq_zero hchar
    (T := Point.equivBaseChangeSelf W T) (by rw [← map_zsmul, hT, map_zero])
  exact ⟨(Point.equivBaseChangeSelf W).symm P, by rw [← map_zsmul, hP, AddEquiv.symm_apply_apply]⟩

open scoped Classical in
/-- **`#E[n] = n ²`** over a separably closed field in which `n` is invertible, counted on the
points of `W` themselves. -/
theorem natCard_setOf_zsmul_eq_zero {n : ℤ} (hchar : (n : F) ≠ 0) :
    Nat.card {R : W.Point | n • R = 0} = n.natAbs ^ 2 := by
  rw [← W.natCard_torsionBy hchar]
  refine Nat.card_congr ((Point.equivBaseChangeSelf W).toEquiv.subtypeEquiv fun R ↦ ?_)
  simp only [Set.mem_ofPred_eq, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  refine ⟨fun h ↦ (Submodule.mem_torsionBy_iff _ _).mpr ?_, fun h ↦ ?_⟩
  · rw [← map_zsmul, h, map_zero]
  · have := (Submodule.mem_torsionBy_iff _ _).mp h
    rwa [← map_zsmul, AddEquiv.map_eq_zero_iff] at this

end WeierstrassCurve.Affine

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F] [IsSepClosed F] (W : Affine F) [W.IsElliptic]

/-- **An elliptic curve has infinitely many points over a separably closed field**: for every prime
`ℓ` other than the characteristic, its `ℓ`-torsion alone has `ℓ ²` points. -/
instance infinite_point : Infinite W.Point := by
  classical
  refine not_finite_iff_infinite.mp fun _ ↦ ?_
  obtain ⟨p, hp_le, hp⟩ := Nat.exists_infinite_primes (Nat.card W.Point + ringChar F + 1)
  have hchar : ((p : ℤ) : F) ≠ 0 := fun h0 ↦ by
    rw [Int.cast_natCast] at h0
    have := CharP.ringChar_of_prime_eq_zero hp h0
    omega
  have hle : Nat.card {R : W.Point | (p : ℤ) • R = 0} ≤ Nat.card W.Point :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [W.natCard_setOf_zsmul_eq_zero hchar, Int.natAbs_natCast] at hle
  have := Nat.le_self_pow two_ne_zero p
  omega

end WeierstrassCurve.Affine

namespace WeierstrassCurve

variable {K : Type*} [Field K] [IsSepClosed K] (W : WeierstrassCurve K) [W.IsElliptic]

open scoped Classical in
/-- The `n`-torsion read on `W.toAffine.Point` itself, rather than on the trivial base change
`W⁄K`, has order `n.natAbs ^ 2` when `n` is invertible in `K`. -/
theorem natCard_torsionBy {n : ℤ} (hn : (n : K) ≠ 0) :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point n) = n.natAbs ^ 2 := by
  have h := W.toAffine.natCard_torsionBy hn
  rwa [Affine.baseChange_self] at h

/-- The `n`-torsion of `W`, as a `ℤ`-submodule, has order `n.natAbs ^ 2` when `n` is invertible
in `K`. -/
theorem natCard_submodule_torsionBy [DecidableEq K] {n : ℤ} (hn : (n : K) ≠ 0) :
    Nat.card (Submodule.torsionBy ℤ W.toAffine.Point n) = n.natAbs ^ 2 := by
  -- `natCard_torsionBy` is stated for the group law with classical equality decisions
  cases Subsingleton.elim (inferInstance : DecidableEq K)
    (fun a b ↦ Classical.propDecidable (a = b))
  -- `AddSubgroup.torsionBy` is by definition the subgroup underlying `Submodule.torsionBy ℤ`
  exact W.natCard_torsionBy hn

section MapAlong

variable {F : Type*} [Field F] [DecidableEq F] [DecidableEq K] (W : WeierstrassCurve F)
  [W.IsElliptic] (f : F →+* K)

omit [W.IsElliptic] in
/-- **There are at most `N²` points of order dividing `N`** over any field in which `N` is
invertible: they embed into the `N²` points of order dividing `N` over a separable closure. For a
singular cubic, the number of such nonsingular points even divides `N`. -/
theorem natCard_torsionBy_le_natAbs_sq {N : ℤ} (hN : (N : F) ≠ 0) :
    Nat.card (Submodule.torsionBy ℤ W.toAffine.Point N) ≤ N.natAbs ^ 2 := by
  classical
  have hN0 : N ≠ 0 := by rintro rfl; exact hN Int.cast_zero
  by_cases hΔ : W.Δ = 0
  · have hdvd : Nat.card (AddSubgroup.torsionBy W.toAffine.Point N) ∣ N.natAbs := by
      obtain ⟨n, rfl | rfl⟩ := N.eq_nat_or_neg
      · simpa using Affine.Point.natCard_torsionBy_dvd_of_Δ_eq_zero hΔ (by simpa using hN)
      · rw [AddSubgroup.torsionBy.neg]
        simpa using Affine.Point.natCard_torsionBy_dvd_of_Δ_eq_zero hΔ (by simpa using hN)
    -- `AddSubgroup.torsionBy` is by definition the subgroup underlying `Submodule.torsionBy ℤ`
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hN0) hdvd).trans (Nat.le_self_pow two_ne_zero _)
  have : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  let g : F →+* SeparableClosure F := algebraMap F (SeparableClosure F)
  have hFs : Nat.card (Submodule.torsionBy ℤ (W.map g).toAffine.Point N) = N.natAbs ^ 2 :=
    (W.map g).natCard_submodule_torsionBy (by rwa [← map_intCast g, map_ne_zero])
  have : Finite (Submodule.torsionBy ℤ (W.map g).toAffine.Point N) :=
    (W.map g).finite_torsionBy hN0
  exact hFs ▸ Nat.card_le_card_of_injective _ (W.torsionMapAlong_injective g N)

omit [IsSepClosed K] in
/-- **`E[N](F) → E[N](K)` is bijective once `E(F)` has `N²` points of order dividing `N`**: for
`N` invertible, the map is injective and `E[N](K)` has at most `N²` elements, as it embeds into the
`N²` elements of the torsion over a separable closure of `K`. -/
theorem torsionMapAlong_bijective_of_natCard {N : ℤ} (hN : (N : F) ≠ 0)
    (hF : Nat.card (AddSubgroup.torsionBy W.toAffine.Point N) = N.natAbs ^ 2) :
    Function.Bijective (W.torsionMapAlong f N) := by
  have hNK : (N : K) ≠ 0 := by rwa [← map_intCast f, map_ne_zero]
  have : Finite (Submodule.torsionBy ℤ (W.map f).toAffine.Point N) :=
    (W.map f).finite_torsionBy (by rintro rfl; exact hN Int.cast_zero)
  exact (W.torsionMapAlong_injective f N).bijective_of_nat_card_le
    (((W.map f).natCard_torsionBy_le_natAbs_sq hNK).trans_eq hF.symm)

omit [IsSepClosed K] in
/-- **The `N`-torsion does not grow from a separably closed field `F` to any field `K`**: for `N`
invertible, `E[N](F) → E[N](K)` is bijective, both groups having `N²` elements. -/
theorem torsionMapAlong_bijective [IsSepClosed F] {N : ℤ} (hN : (N : F) ≠ 0) :
    Function.Bijective (W.torsionMapAlong f N) :=
  W.torsionMapAlong_bijective_of_natCard f hN <| by
    convert W.natCard_torsionBy hN

end MapAlong

end WeierstrassCurve

end
