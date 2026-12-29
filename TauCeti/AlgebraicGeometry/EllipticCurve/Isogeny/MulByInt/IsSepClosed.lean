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
import TauCeti.Algebra.Module.Torsion.Basic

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
  rather than on the trivial base change `W⁄K`.
* `WeierstrassCurve.torsionMapAlong_bijective`: the `N`-torsion does not grow from a separably
  closed field to any field with a field map from it.
* `WeierstrassCurve.torsionMapAlong_bijective_of_natCard`: nor from any field already having all
  `N²` points of `E[N]` to any field with a field map from it.
* `WeierstrassCurve.torsionBaseChange`: for a curve over a base ring `k` and a `k`-embedding
  `ψ : F → K`, the map `E[N](F) → E[N](K)` between the torsion of its base changes, with
  `WeierstrassCurve.torsionBaseChange_bijective` when `F` is separably closed and
  `WeierstrassCurve.torsionBaseChange_bijective_of_natCard` when there are `N²` points over `F`.
* `TauCeti.Isogeny.card_ker_mulByPrimeIsogeny`,
  `TauCeti.Isogeny.finrank_ker_mulByPrimeIsogeny` and
  `TauCeti.Isogeny.nonempty_linearEquiv_ker_mulByPrimeIsogeny`: `E[ℓ] ≅ (ZMod ℓ) ²` at a prime.
* `WeierstrassCurve.Affine.zsmulTorsionSqHom_surjective` and
  `WeierstrassCurve.Affine.exists_zsmul_eq_of_zsmul_eq_zero`: `[n]` carries `E[n ²]` onto `E[n]`.
* `WeierstrassCurve.Affine.exists_point_zsmul_eq_of_zsmul_eq_zero` and
  `WeierstrassCurve.Affine.natCard_setOf_zsmul_eq_zero`: the same two facts on the points of `W`
  itself rather than of `W⁄F`.
* `WeierstrassCurve.Affine.natCard_setOf_zsmul_eq_zero_nsmul`: `#E[n] • R = n • (n • R)`.
* `WeierstrassCurve.Affine.infinite_point`: the points of `W` are infinitely many, the torsion
  alone being unbounded.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.6.4(b).
-/

public section

open scoped WeierstrassCurve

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

/-- **`#E[n] • R = n • (n • R)`** over a separably closed field in which `n` is invertible: the sum
of `#E[n]` copies of a point `R` is `n ² • R`. -/
theorem natCard_setOf_zsmul_eq_zero_nsmul {n : ℤ} (hchar : (n : F) ≠ 0)
    (R : W.Point) : Nat.card {S : W.Point | n • S = 0} • R = n • (n • R) := by
  rw [W.natCard_setOf_zsmul_eq_zero hchar, ← natCast_zsmul, Nat.cast_pow, Int.natAbs_sq, sq,
    mul_smul]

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

/-- The `n`-torsion read on `W.toAffine.Point` itself, rather than on the trivial base change
`W⁄K`, has order `n.natAbs ^ 2` when `n` is invertible in `K`. The decidable equality of `K` is an
argument, so that the statement applies to whichever instance the points are built with. -/
theorem natCard_torsionBy [DecidableEq K] {n : ℤ} (hn : (n : K) ≠ 0) :
    Nat.card (AddSubgroup.torsionBy W.toAffine.Point n) = n.natAbs ^ 2 := by
  have h := W.toAffine.natCard_torsionBy hn
  rwa [Affine.baseChange_self] at h

section MapAlong

variable {F : Type*} [Field F] [DecidableEq F] [DecidableEq K] (W : WeierstrassCurve F)
  [W.IsElliptic] (f : F →+* K)

omit [IsSepClosed K] in
/-- **`E[N](F) → E[N](K)` is bijective once `E(F)` has `N²` points of order dividing `N`**: for
`N` invertible, the map is injective and `E[N](K)` has at most `N²` elements. -/
theorem torsionMapAlong_bijective_of_natCard {N : ℤ} (hN : (N : F) ≠ 0)
    (hF : Nat.card (AddSubgroup.torsionBy W.toAffine.Point N) = N.natAbs ^ 2) :
    Function.Bijective (W.torsionMapAlong f N) := by
  have hN₀ : N ≠ 0 := by rintro rfl; exact hN Int.cast_zero
  have hfin := (W.map f).finite_torsionBy hN₀
  have hle := ((W.map f).natCard_torsionBy_le_natAbs_sq hN₀).trans_eq hF.symm
  -- pass from `AddSubgroup.torsionBy` to `Submodule.torsionBy ℤ`
  simp only [Submodule.mem_toAddSubgroup] at hfin hle
  exact (W.torsionMapAlong_injective f N).bijective_of_nat_card_le hle

omit [IsSepClosed K] in
/-- **The `N`-torsion does not grow from a separably closed field `F` to any field `K`**: for `N`
invertible, `E[N](F) → E[N](K)` is bijective, both groups having `N²` elements. -/
theorem torsionMapAlong_bijective [IsSepClosed F] {N : ℤ} (hN : (N : F) ≠ 0) :
    Function.Bijective (W.torsionMapAlong f N) :=
  W.torsionMapAlong_bijective_of_natCard f hN (W.natCard_torsionBy hN)

end MapAlong

end WeierstrassCurve

namespace WeierstrassCurve

/-! ### Base changes of a curve along an embedding -/

variable {k F K : Type*} [CommRing k] [Field F] [Field K] [DecidableEq F] [DecidableEq K]
  [Algebra k F] [Algebra k K] (C : WeierstrassCurve k) (ψ : F →ₐ[k] K)

/-- **The map on `N`-torsion induced by a field embedding.** For a curve `C` over a ring
`k` and a `k`-embedding `ψ : F → K`, this is the map `C[N](F) → C[N](K)` obtained by restricting
`WeierstrassCurve.Affine.Point.map`. It is `WeierstrassCurve.torsionMapAlong` up to the
identification of the base change of `C⁄F` along `ψ` with `C⁄K`. -/
noncomputable def torsionBaseChange (N : ℤ) :
    AddSubgroup.torsionBy (C⁄F).toAffine.Point N →+
      AddSubgroup.torsionBy (C⁄K).toAffine.Point N :=
  -- `torsionMapAlong` is a map of `Submodule.torsionBy ℤ`, of which `AddSubgroup.torsionBy` is by
  -- definition the underlying additive subgroup
  ((AddEquiv.cast (M := fun V ↦ V.toAffine.Point) (C.map_baseChange ψ)).torsionByCongr N
    ).toAddMonoidHom.comp ((C⁄F).torsionMapAlong (ψ : F →+* K) N)

/-- The point underlying the image of a torsion point is its image under the point map. -/
@[simp]
theorem coe_torsionBaseChange_apply (N : ℤ) (P : AddSubgroup.torsionBy (C⁄F).toAffine.Point N) :
    (C.torsionBaseChange ψ N P : (C⁄K).toAffine.Point) = Affine.Point.map ψ P := by
  rw [Affine.Point.map_eq_cast_mapAlong]
  refine (AddEquiv.torsionByCongr_apply_coe _ N _).trans ?_
  rw [AddEquiv.cast_apply]
  exact congrArg _ (coe_torsionMapAlong_apply _ _ N _)

/-- **`C[N](F) → C[N](K)` is bijective once `C(F)` has `N²` points of order dividing `N`**, for `N`
invertible. -/
theorem torsionBaseChange_bijective_of_natCard [(C⁄F).IsElliptic] {N : ℤ} (hN : (N : F) ≠ 0)
    (hF : Nat.card (AddSubgroup.torsionBy (C⁄F).toAffine.Point N) = N.natAbs ^ 2) :
    Function.Bijective (C.torsionBaseChange ψ N) :=
  (((AddEquiv.cast (M := fun V ↦ V.toAffine.Point) (C.map_baseChange ψ)).torsionByCongr
    N).bijective.comp <| torsionMapAlong_bijective_of_natCard (C⁄F) (ψ : F →+* K) hN hF :)

/-- **The `N`-torsion does not grow beyond a separably closed field**, for `N` invertible. -/
theorem torsionBaseChange_bijective [(C⁄F).IsElliptic] [IsSepClosed F] {N : ℤ}
    (hN : (N : F) ≠ 0) : Function.Bijective (C.torsionBaseChange ψ N) :=
  C.torsionBaseChange_bijective_of_natCard ψ hN ((C⁄F).natCard_torsionBy hN)

end WeierstrassCurve

end
