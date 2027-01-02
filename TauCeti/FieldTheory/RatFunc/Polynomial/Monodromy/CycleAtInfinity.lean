/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisGroups.CycleTypes.Basic
public import TauCeti.FieldTheory.RatFunc.Polynomial.Monodromy.Poly
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.FieldTheory.RatFunc.Automorphism
import TauCeti.RingTheory.LaurentSeries.PolynomialInverse
import TauCeti.RingTheory.LaurentSeries.Rescale
import TauCeti.RingTheory.LaurentSeries.Transcendence

/-!
# The cycle at infinity in the monodromy group of a polynomial

Let `f` be a polynomial of degree `n` over an integral domain `L`. The Galois group of `f(Y) - t`
over the field `L(t)` of rational functions, acting on the roots, is the monodromy group of `f`. If
`n` is nonzero in `L`, this group contains a permutation with the single cycle length `n`; for
`n ≥ 2` it moves all `n` roots in one cycle, and for `n = 1` it fixes the only root. The ring `L`
need not contain the `n`-th roots of unity.

The cycle describes the roots near `t = ∞`. Let `K` be an algebraic closure of the fraction
field of `L` and embed `L(t)` in `K⸨X⸩` by `t ↦ X ^ (-n)`. The equation `f(x) = X ^ (-n)` has a
solution `x = X ^ (-1) v` with `v ∈ K⟦X⟧`, by Hensel's lemma
(`Polynomial.exists_coeff_neg_one_ne_zero_aeval_eq_single`). The substitution `X ↦ ζ X`, for a
primitive `n`-th root of unity `ζ`, fixes `X ^ (-n)` and moves `x` through `n` distinct solutions.

If `n = 0` in `L`, there need not be such a cycle: in characteristic `p` the polynomial `Y ^ p - t`
has a single root.

## Main results

* `Polynomial.singleton_natDegree_mem_cycleTypes_monodromyPoly`: if `n` is nonzero in `L`, then
  `{n}` is a cycle type of the Galois group of `f(Y) - t`.
* `Polynomial.exists_isCycle_gal_monodromyPoly`: if moreover `n ≥ 2`, then some element of the
  Galois group of `f(Y) - t` acts on the roots as a cycle of length `n`.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Encyclopedia of Mathematics and
  its Applications 77, Cambridge University Press, 2000, §1.5, Lemma 6, p. 55.

The argument follows B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>), file
`POLY/Composition/LocalMonodromy.lean`, which treats algebraically closed fields.
-/

public section

open scoped LaurentSeries

namespace Polynomial

variable {L : Type*} [CommRing L] [IsDomain L]

/-- **The cycle at infinity**, as a cycle type: if the degree `n` of `f` is nonzero in the
integral domain `L`, then some element of the Galois group of `f(Y) - t` over `L(t)` permutes the
roots with the single cycle length `n`. -/
theorem singleton_natDegree_mem_cycleTypes_monodromyPoly {f : L[X]} (hn : (f.natDegree : L) ≠ 0) :
    {f.natDegree} ∈ Gal.cycleTypes (monodromyPoly f) := by
  let K := AlgebraicClosure (FractionRing L)
  have hinj : Function.Injective (algebraMap L K) := by
    rw [IsScalarTower.algebraMap_eq L (FractionRing L) K]
    exact (algebraMap (FractionRing L) K).injective.comp (IsFractionRing.injective L _)
  set n := f.natDegree
  have hnK : NeZero (n : K) := ⟨by rwa [← map_natCast (algebraMap L K), map_ne_zero_iff _ hinj]⟩
  have hn0 : NeZero n := .of_neZero_natCast K
  -- A root `x` of `f(Y) = X ^ (-n)` in the Laurent series over the algebraic closure `K`.
  have hdeg : (f.map (algebraMap L K)).natDegree = n := natDegree_map_eq_of_injective hinj f
  obtain ⟨x, hx, hxf⟩ := exists_coeff_neg_one_ne_zero_aeval_eq_single (hdeg.symm ▸ hnK.out)
  set τ : K⸨X⸩ := HahnSeries.single (-(n : ℤ)) 1
  rw [hdeg, aeval_map_algebraMap] at hxf
  -- `L(t)` embeds in `K⸨X⸩` by `t ↦ X ^ (-n)`.
  have hτ : Transcendental L τ := .restrictScalars hinj <|
    TauCeti.LaurentSeries.transcendental_of_order_ne_zero <| by
      simpa [τ] using hn0.out
  have hinjτ := nonZeroDivisors_le_comap_nonZeroDivisors_of_injective (aeval τ : L[X] →ₐ[L] K⸨X⸩)
    (transcendental_iff_injective.1 hτ)
  let ψ : RatFunc L →ₐ[L] K⸨X⸩ := RatFunc.liftAlgHom (aeval τ) hinjτ
  let _ : Algebra (RatFunc L) K⸨X⸩ := ψ.toRingHom.toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := L) (S := RatFunc L) (A := K⸨X⸩)
    fun r ↦ (ψ.commutes r).symm
  have hX : algebraMap (RatFunc L) K⸨X⸩ RatFunc.X = τ := by
    have h := RatFunc.liftAlgHom_apply_div (aeval τ : L[X] →ₐ[L] K⸨X⸩) hinjτ X 1
    rwa [map_one, div_one, RatFunc.algebraMap_X, map_one, div_one, aeval_X] at h
  -- The substitution `X ↦ u X`, for `u` a primitive `n`-th root of unity, fixes `X ^ (-n)`.
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  obtain ⟨u, rfl⟩ := hζ.isUnit hn0.out
  have hu : orderOf u = n := (hζ.eq_orderOf.trans orderOf_units).symm
  have hτu : TauCeti.LaurentSeries.rescale u τ = τ := by
    have hun : u ^ n = 1 := orderOf_dvd_iff_pow_eq_one.1 hu.dvd
    simp [τ, hun]
  -- `rescale u` is linear for `HahnSeries.instAlgebra`, which agrees only propositionally with the
  -- algebra structure `HahnSeries.powerSeriesAlgebra` used here, so linearity is checked again.
  let φ : K⸨X⸩ →ₐ[L] K⸨X⸩ :=
    { (TauCeti.LaurentSeries.rescale u).toRingEquiv.toRingHom with
      commutes' r := by simp [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply] }
  let σ : K⸨X⸩ ≃ₐ[RatFunc L] K⸨X⸩ := .ofCommutes (TauCeti.LaurentSeries.rescale u).toRingEquiv <|
    φ.apply_algebraMap_eq_of_apply_X (hX.symm ▸ hτu)
  have hσ : Function.minimalPeriod σ x = n :=
    (TauCeti.LaurentSeries.minimalPeriod_rescale isCoprime_one_right.neg_right hx).trans hu
  have hP : (monodromyPoly f).natDegree = n := natDegree_monodromyPoly f
  rw [← hP] at hσ ⊢
  refine Gal.singleton_natDegree_mem_cycleTypes (monodromyPoly_ne_zero f) ?_ hσ
  rw [aeval_monodromyPoly, hxf, hX, sub_self]

open scoped Classical in
/-- **The monodromy group of a polynomial contains the cycle at infinity**: if `f` has degree
`n ≥ 2` and `n` is nonzero in the integral domain `L`, then some element of the Galois group of
`f(Y) - t` over `L(t)` acts on the roots as a cycle of length `n`. -/
theorem exists_isCycle_gal_monodromyPoly {f : L[X]} (hf : 2 ≤ f.natDegree)
    (hn : (f.natDegree : L) ≠ 0) :
    ∃ σ : (monodromyPoly f).Gal,
      (MulAction.toPermHom (monodromyPoly f).Gal
        ((monodromyPoly f).rootSet (monodromyPoly f).SplittingField) σ).IsCycle ∧
        (MulAction.toPermHom (monodromyPoly f).Gal
          ((monodromyPoly f).rootSet (monodromyPoly f).SplittingField) σ).supportFinset.card =
          f.natDegree := by
  obtain ⟨σ, hσ⟩ := (Gal.mem_cycleTypes_iff_exists_toPermHom _).1
    (singleton_natDegree_mem_cycleTypes_monodromyPoly hn)
  refine ⟨σ, Equiv.Perm.cycleType_eq_singleton_iff.1 ?_⟩
  rw [← Equiv.Perm.filter_fullCycleType_eq_cycleType, hσ, Multiset.filter_singleton, ite_eq_left hf]

end Polynomial
