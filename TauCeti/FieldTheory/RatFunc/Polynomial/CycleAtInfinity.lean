/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.FieldTheory.GaloisGroups.CycleTypes.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.FieldTheory.RatFunc.Automorphism
import TauCeti.FieldTheory.RatFunc.Transcendental
import TauCeti.RingTheory.LaurentSeries.Rescale
import TauCeti.RingTheory.LaurentSeries.Transcendence
import TauCeti.RingTheory.PowerSeries.Hensel

/-!
# The cycle at infinity in the monodromy group of a polynomial

Let `f` be a polynomial of degree `n` over a field `L`. The Galois group of `f(Y) - t` over the
field `L(t)` of rational functions, acting on the roots, is the monodromy group of `f`. If `n` is
nonzero in `L`, this group contains a permutation that moves all `n` roots in one cycle. The field
`L` need not be algebraically closed, nor contain the `n`-th roots of unity.

The cycle describes the roots near `t = ∞`. Let `K` be an algebraic closure of `L` and embed `L(t)`
in `K⸨X⸩` by `t ↦ X ^ (-n)`. The equation `f(x) = X ^ (-n)` has a solution `x = X ^ (-1) v` with
`v ∈ K⟦X⟧`, by Hensel's lemma. The substitution `X ↦ ζ X`, for a primitive `n`-th root of unity `ζ`,
fixes `X ^ (-n)` and moves `x` through `n` distinct solutions.

If `n = 0` in `L`, there need not be such a cycle: in characteristic `p` the polynomial `Y ^ p - t`
has a single root.

## Main results

* `Polynomial.exists_aeval_single_mul_powerSeries_eq_single`: the solution of `f(x) = X ^ (-n)` in
  Laurent series with a given leading coefficient.
* `Polynomial.singleton_natDegree_mem_cycleTypes_map_sub_C_X`: if `n` is nonzero in `L`, then `{n}`
  is a cycle type of the Galois group of `f(Y) - t`.
* `Polynomial.exists_isCycle_gal_map_sub_C_X`: if moreover `n ≥ 2`, then some element of the Galois
  group of `f(Y) - t` acts on the roots as a cycle of length `n`.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Encyclopedia of Mathematics and
  its Applications 77, Cambridge University Press, 2000, §1.5, Lemma 6, p. 55.

The argument follows B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>), files
`POLY/Composition/LocalMonodromy.lean` and `POLY/Composition/PowerSeriesRoot.lean`, which treat
algebraically closed fields.
-/

public section

open scoped LaurentSeries PowerSeries

namespace Polynomial

variable {K : Type*} [Field K]

/-- **Inverting a polynomial at infinity.** Let `f` be a polynomial of degree `n` over a field in
which `n` is nonzero, and let `β` satisfy `lc(f) β ^ n = 1`. Then `f(x) = X ^ (-n)` has a solution
`x = X ^ (-1) v` in Laurent series, where `v` is a power series with constant term `β`. -/
theorem exists_aeval_single_mul_powerSeries_eq_single {f : K[X]} (hn : (f.natDegree : K) ≠ 0)
    {β : K} (hβ : f.leadingCoeff * β ^ f.natDegree = 1) :
    ∃ v : K⟦X⟧, PowerSeries.constantCoeff v = β ∧
      aeval (HahnSeries.single (-1) 1 * (v : K⸨X⸩)) f =
        HahnSeries.single (-(f.natDegree : ℤ)) 1 := by
  set n := f.natDegree
  have hn0 : n ≠ 0 := fun h ↦ hn (by rw [h, Nat.cast_zero])
  -- `H = X ^ n f(V / X)` reduces to `lc(f) V ^ n` modulo `X`.
  set H : K⟦X⟧[X] := (f.map PowerSeries.C).scaleRoots PowerSeries.X
  have hH : H.map PowerSeries.constantCoeff = f.leadingCoeff • X ^ n := by
    have hf : (f.map (PowerSeries.C (R := K))).map PowerSeries.constantCoeff = f := by
      rw [Polynomial.map_map, PowerSeries.constantCoeff_comp_C, Polynomial.map_id]
    rw [map_scaleRoots _ _ _ (by simpa using left_ne_zero_of_mul_eq_one hβ), hf,
      PowerSeries.constantCoeff_X, scaleRoots_zero]
  have hmap : (H - 1).map PowerSeries.constantCoeff = f.leadingCoeff • X ^ n - 1 := by
    rw [Polynomial.map_sub, hH, Polynomial.map_one]
  have hβ0 : β ≠ 0 := by
    rintro rfl
    simp [hn0] at hβ
  have hlc : f.leadingCoeff ≠ 0 := left_ne_zero_of_mul_eq_one hβ
  obtain ⟨v, ⟨hv, hvβ⟩, -⟩ := existsUnique_isRoot_constantCoeff_eq (H - 1) (a := β)
    (by simp [hmap, hβ]) (by simp [hmap, derivative_X_pow, hn, hβ0, hlc])
  refine ⟨v, hvβ, ?_⟩
  have hv1 : H.eval v = 1 := by simpa [sub_eq_zero] using hv
  have key := scaleRoots_eval₂_mul (p := f.map PowerSeries.C) (HahnSeries.ofPowerSeries ℤ K)
    (HahnSeries.single (-1) 1 * (v : K⸨X⸩)) PowerSeries.X
  rw [HahnSeries.ofPowerSeries_X, ← mul_assoc, HahnSeries.single_mul_single, add_neg_cancel,
    one_mul, HahnSeries.single_zero_one, one_mul, eval₂_at_apply, hv1, map_one, eval₂_map,
    natDegree_map, HahnSeries.single_pow, one_pow, nsmul_one] at key
  have hC : (HahnSeries.ofPowerSeries ℤ K).comp PowerSeries.C = algebraMap K K⸨X⸩ := by
    rw [← PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_comp_algebraMap]
  have hone : HahnSeries.single (-(n : ℤ)) (1 : K) * HahnSeries.single (n : ℤ) 1 = 1 := by
    rw [HahnSeries.single_mul_single, neg_add_cancel, one_mul, HahnSeries.single_zero_one]
  rw [hC, ← aeval_def] at key
  exact (left_inv_eq_right_inv hone key.symm).symm

/-- Over an algebraically closed field in which `n = deg f` is nonzero, `f(x) = X ^ (-n)` has a
solution in Laurent series with a nonzero coefficient at `X ^ (-1)`. -/
private theorem exists_coeff_neg_one_ne_zero_aeval_eq_single [IsAlgClosed K] {f : K[X]}
    (hn : (f.natDegree : K) ≠ 0) :
    ∃ x : K⸨X⸩, x.coeff (-1) ≠ 0 ∧ aeval x f = HahnSeries.single (-(f.natDegree : ℤ)) 1 := by
  have hn0 : f.natDegree ≠ 0 := fun h ↦ hn (by rw [h, Nat.cast_zero])
  have hlc : f.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hn0))
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq f.leadingCoeff⁻¹ (Nat.pos_of_ne_zero hn0)
  obtain ⟨v, hvβ, hv⟩ := exists_aeval_single_mul_powerSeries_eq_single hn
    (β := β) (by rw [hβ, mul_inv_cancel₀ hlc])
  refine ⟨_, ?_, hv⟩
  have hβ0 : β ≠ 0 := by
    rintro rfl
    exact inv_ne_zero hlc (by rw [← hβ, zero_pow hn0])
  rw [HahnSeries.coeff_single_mul]
  simpa [PowerSeries.coeff_coe, hvβ] using hβ0

variable {L : Type*} [Field L]

/-- **The cycle at infinity**, as a cycle type: if the degree `n` of `f` is nonzero in the field
`L`, then some element of the Galois group of `f(Y) - t` over `L(t)` permutes the roots with the
single cycle length `n`. -/
theorem singleton_natDegree_mem_cycleTypes_map_sub_C_X {f : L[X]} (hn : (f.natDegree : L) ≠ 0) :
    {f.natDegree} ∈ Gal.cycleTypes (f.map (algebraMap L (RatFunc L)) - C RatFunc.X) := by
  let K := AlgebraicClosure L
  set n := f.natDegree
  have hnK : NeZero (n : K) := ⟨by rwa [← map_natCast (algebraMap L K), _root_.map_ne_zero]⟩
  have hn0 : NeZero n := .of_neZero_natCast K
  -- A root `x` of `f(Y) = X ^ (-n)` in the Laurent series over the algebraic closure `K`.
  have hdeg : (f.map (algebraMap L K)).natDegree = n := natDegree_map _
  obtain ⟨x, hx, hxf⟩ := exists_coeff_neg_one_ne_zero_aeval_eq_single (hdeg.symm ▸ hnK.out)
  set τ : K⸨X⸩ := HahnSeries.single (-(n : ℤ)) 1
  rw [hdeg, aeval_map_algebraMap] at hxf
  -- `L(t)` embeds in `K⸨X⸩` by `t ↦ X ^ (-n)`.
  have hτ : Transcendental L τ := .restrictScalars (algebraMap L K).injective <|
    TauCeti.LaurentSeries.transcendental_of_order_ne_zero <| by
      simpa [τ] using hn0.out
  let _ := TauCeti.ratFuncAlgebraOfTranscendental hτ
  have := TauCeti.isScalarTower_ratFuncAlgebraOfTranscendental hτ
  have hX : algebraMap (RatFunc L) K⸨X⸩ RatFunc.X = τ :=
    TauCeti.algebraMap_ratFuncAlgebraOfTranscendental_X hτ
  -- The substitution `X ↦ u X`, for `u` a primitive `n`-th root of unity, fixes `X ^ (-n)`.
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  obtain ⟨u, rfl⟩ := hζ.isUnit hn0.out
  have hu : orderOf u = n := (hζ.eq_orderOf.trans orderOf_units).symm
  have hτu : TauCeti.LaurentSeries.rescale u τ = τ := by
    rw [TauCeti.LaurentSeries.rescale_single, zpow_neg, zpow_natCast,
      orderOf_dvd_iff_pow_eq_one.1 hu.dvd, inv_one, Units.val_one, one_mul]
  have hcomm (r : L) : TauCeti.LaurentSeries.rescale u (algebraMap L K⸨X⸩ r) =
      algebraMap L K⸨X⸩ r := by
    simp [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply]
  let σ : K⸨X⸩ ≃ₐ[RatFunc L] K⸨X⸩ := .ofCommutes (TauCeti.LaurentSeries.rescale u).toRingEquiv <|
    TauCeti.RatFunc.apply_algebraMap_eq_of_apply_X
      { (TauCeti.LaurentSeries.rescale u).toRingEquiv.toRingHom with commutes' := hcomm }
      (hX.symm ▸ hτu)
  have hσ : Function.minimalPeriod σ x = n :=
    (TauCeti.LaurentSeries.minimalPeriod_rescale isCoprime_one_right.neg_right hx).trans hu
  have hP : (f.map (algebraMap L (RatFunc L)) - C RatFunc.X).natDegree = n := by
    rw [natDegree_sub_C, natDegree_map]
  rw [← hP] at hσ ⊢
  refine Gal.singleton_natDegree_mem_cycleTypes
    (ne_zero_of_natDegree_gt (hP.symm ▸ NeZero.pos n)) ?_ hσ
  rw [map_sub, aeval_map_algebraMap, hxf, aeval_C, hX, sub_self]

open scoped Classical in
/-- **The monodromy group of a polynomial contains the cycle at infinity**: if `f` has degree
`n ≥ 2` and `n` is nonzero in the field `L`, then some element of the Galois group of `f(Y) - t`
over `L(t)` acts on the roots as a cycle of length `n`. -/
theorem exists_isCycle_gal_map_sub_C_X {f : L[X]} (hf : 2 ≤ f.natDegree)
    (hn : (f.natDegree : L) ≠ 0) :
    ∃ σ : (f.map (algebraMap L (RatFunc L)) - C RatFunc.X).Gal,
      (MulAction.toPermHom (f.map (algebraMap L (RatFunc L)) - C RatFunc.X).Gal
        ((f.map (algebraMap L (RatFunc L)) - C RatFunc.X).rootSet
          (f.map (algebraMap L (RatFunc L)) - C RatFunc.X).SplittingField) σ).IsCycle ∧
        (MulAction.toPermHom (f.map (algebraMap L (RatFunc L)) - C RatFunc.X).Gal
          ((f.map (algebraMap L (RatFunc L)) - C RatFunc.X).rootSet
            (f.map (algebraMap L (RatFunc L)) - C RatFunc.X).SplittingField) σ).supportFinset.card =
          f.natDegree := by
  obtain ⟨σ, hσ⟩ := (Gal.mem_cycleTypes_iff_exists_toPermHom _).1
    (singleton_natDegree_mem_cycleTypes_map_sub_C_X hn)
  refine ⟨σ, Equiv.Perm.cycleType_eq_singleton_iff.1 ?_⟩
  rw [← Equiv.Perm.filter_fullCycleType_eq_cycleType, hσ, Multiset.filter_singleton, ite_eq_left hf]

end Polynomial
