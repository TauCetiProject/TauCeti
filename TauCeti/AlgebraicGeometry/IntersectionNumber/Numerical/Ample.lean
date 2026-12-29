/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.Cohomology.Ample
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Power.Growth
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.Topology.Algebra.Order.Polynomial
import TauCeti.Topology.KrullDimension.Basic

/-!
# Positivity of the top self-intersection number of an ample class

Let `X` be a proper scheme of dimension `d` over a field `k` and `a` an ample class of line bundles
on `X`. This file proves that the numerical intersection number `(aᵈ)` is positive
(`TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.eulerIntersectionNumber_pos`). The scheme need
not be reduced, irreducible or equidimensional, and the field is arbitrary.

By Snapper's theorem, `χ(X, aⁿ)` is a polynomial `q(n)` of degree at most `d`, and `(aᵈ)` is `d!`
times its coefficient of `nᵈ`. By Serre vanishing, `χ(X, aⁿ) = dim_k Γ(X, aⁿ)` for all large `n`,
so it suffices to bound `dim_k Γ(X, aⁿ)` below by a positive multiple of `nᵈ`. Some positive power
of `a` is the class of a line bundle `L` with a global section `s` whose nonvanishing locus `X_s` is
affine of dimension `d`
(`TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.exists_le_ringKrullDim_nonvanishingLocus`).
There are `d` algebraically independent functions on `X_s`, and their monomials give linearly
independent global sections of the powers of `L`
(`AlgebraicGeometry.Scheme.Modules.exists_linearIndependent_tensorPow_of_algebraicIndependent`), so
`dim_k Γ(X, Lⁿ) ≥ c nᵈ` with `c > 0` for all `n`
(`AlgebraicGeometry.Scheme.Modules.exists_pos_forall_le_finrank_tensorPow`).
This replaces the induction on the dimension by cutting with effective divisors, and needs no
sections avoiding the associated points of `X`.

The statement is the case of a single ample class of the positivity of ample intersection numbers;
for a closed subscheme `Z` of dimension `d`, apply it on `Z` to the pullback of `a`, which is ample
(`TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.pullback`).

## Main results

* `AlgebraicGeometry.Scheme.Modules.eventually_twistedEulerChar_eq_finrank`: for a coherent sheaf
  `M` and an ample line bundle `L` on a proper scheme over `k`, `χ(X, M ⊗ Lⁿ) = dim_k Γ(X, M ⊗ Lⁿ)`
  for all large `n`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.exists_le_ringKrullDim_nonvanishingLocus`: an
  ample class has a positive power with an affine nonvanishing locus of a global section of full
  dimension.
* `TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple.eulerIntersectionNumber_pos`: on a proper
  scheme of dimension `d`, an ample class has positive self-intersection number `(aᵈ)`.

## References

* [The Stacks Project, Lemma 33.45.9, Tag 0BEV](https://stacks.math.columbia.edu/tag/0BEV), proved
  there by cutting with effective divisors.
* R. Lazarsfeld, *Positivity in Algebraic Geometry I*, Springer, 2004, Example 1.2.33 and
  Theorem 1.2.23, for the asymptotic Riemann–Roch argument.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem III.5.2 (Serre vanishing).
-/

public section

open CategoryTheory MonoidalCategory TopologicalSpace Filter Polynomial
open AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))]

/-- **Euler characteristics of large ample twists count sections.** Let `M` be a coherent sheaf and
`L` an ample line bundle on a proper scheme `X` over a field `k`. For all large `n`, the global
sections of `M ⊗ Lⁿ` form a finite-dimensional `k`-vector space whose dimension is the Euler
characteristic `χ(X, M ⊗ Lⁿ)`, since the higher cohomology of `M ⊗ Lⁿ` vanishes. -/
theorem eventually_twistedEulerChar_eq_finrank (M : X.Modules) [M.IsFinitePresentation]
    (L : InvertibleSheaf X) (hL : (LineBundleClass.mk L).IsAmple) :
    ∀ᶠ n : ℕ in atTop, Module.Finite k Γ(M ⊗ TauCeti.tensorPow L.obj n, ⊤) ∧
      twistedEulerChar k M (LineBundleClass.mk L ^ n) =
        Module.finrank k Γ(M ⊗ TauCeti.tensorPow L.obj n, ⊤) := by
  filter_upwards [InvertibleSheaf.eventually_subsingleton_cohomology_tensor_tensorPow_of_isAmple
    L hL (X ↘ Spec (.of k)) M] with n hn
  have := finite_cohomology_of_isProper k (M ⊗ TauCeti.tensorPow L.obj n) 0
  refine ⟨Module.Finite.equiv (cohomologyZeroBaseLinearEquiv k X _), ?_⟩
  rw [← LineBundleClass.mk_objTensorPow, twistedEulerChar_mk,
    lengthEulerChar_eq_eulerCharBelow k _ (n := 1) fun i hi ↦ hn i hi, eulerCharBelow_succ,
    eulerCharBelow_zero, zero_add, pow_zero, one_mul]
  rw [finrank_cohomology_zero_eq_finrank_globalSections]

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X : Scheme.{u}}

/-- Dimensions are natural numbers, `∞` or `⊥`, so a natural number below a supremum of dimensions
is below one of them. -/
private theorem exists_natCast_le_of_le_iSup {ι : Type*} {f : ι → WithBot ℕ∞} {n : ℕ}
    (h : (n : WithBot ℕ∞) ≤ ⨆ i, f i) : ∃ i, (n : WithBot ℕ∞) ≤ f i := by
  by_contra! hf
  refine h.not_gt ?_
  cases n with
  | zero =>
    simp only [Nat.cast_zero, WithBot.lt_zero_iff_eq_bot] at hf ⊢
    simp [hf]
  | succ n =>
    refine (iSup_le fun i ↦ ENat.WithBot.lt_add_one_iff.mp ?_).trans_lt
      (by exact_mod_cast Nat.lt_succ_self n)
    exact_mod_cast hf i

/-- **An ample class has affine nonvanishing loci of full dimension.** If `a` is ample on a scheme
of dimension at least `d`, some positive power `aᵐ` is the class of a line bundle `L` with a global
section `s` whose nonvanishing locus `X_s` is affine, with ring of functions of Krull dimension at
least `d`. -/
theorem IsAmple.exists_le_ringKrullDim_nonvanishingLocus {a : LineBundleClass X} (ha : a.IsAmple)
    {d : ℕ} (hd : (d : WithBot ℕ∞) ≤ topologicalKrullDim X) :
    ∃ m : ℕ, 0 < m ∧ ∃ (L : InvertibleSheaf X) (_ : LineBundleClass.mk L = a ^ m) (s : Γ(L.obj, ⊤)),
      IsAffineOpen (L.obj.nonvanishingLocus s) ∧
        (d : WithBot ℕ∞) ≤ ringKrullDim Γ(X, L.obj.nonvanishingLocus s) := by
  choose m hm L hL s hx hs using ha.exists_isAffineOpen_nonvanishingLocus
  -- The affine nonvanishing loci cover `X`, so their dimensions have supremum `dim X`.
  rw [TauCeti.topologicalKrullDim_eq_iSup_of_isOpenEmbedding (fun x ↦ (hs x).fromSpec)
    (fun x ↦ (hs x).fromSpec.isOpenEmbedding)
    fun x ↦ ⟨x, (hs x).range_fromSpec.symm ▸ hx x⟩] at hd
  simp only [topologicalKrullDim_Spec] at hd
  obtain ⟨x, hx⟩ := exists_natCast_le_of_le_iSup hd
  exact ⟨m x, hm x, L x, hL x, s x, hs x, hx⟩

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]

/-- **Ample classes have positive top self-intersection.** On a proper scheme `X` of dimension
`d = |ι|` over a field `k`, an ample class `a` has positive numerical intersection number
`(aᵈ) > 0`. -/
@[stacks 0BEV "The case of a single ample class on `X` itself."]
theorem IsAmple.eulerIntersectionNumber_pos {ι : Type*} [Fintype ι] {a : LineBundleClass X}
    (ha : a.IsAmple) (hX : topologicalKrullDim X = Fintype.card ι) :
    0 < eulerIntersectionNumber k fun _ : ι ↦ a := by
  obtain ⟨m, hm, L, hL, s, -, hdim⟩ := ha.exists_le_ringKrullDim_nonvanishingLocus hX.ge
  -- Since `(aᵐ)ᵈ = mᵈ (aᵈ)`, it suffices to treat the class `b = aᵐ` of `L`.
  suffices h : 0 < eulerIntersectionNumber k fun _ : ι ↦ LineBundleClass.mk L by
    simp only [hL, ← zpow_natCast] at h
    rw [eulerIntersectionNumber_zpow k hX.le (fun _ ↦ a) fun _ ↦ (m : ℤ), Finset.prod_const] at h
    exact pos_of_mul_pos_right h (by positivity)
  -- Snapper's polynomial `q(n) = χ(X, bⁿ)` has `(bᵈ) = d! qᵈ`, and `qᵈ ≥ c > 0` since
  -- `q(n) ≥ c nᵈ` for all large `n`.
  obtain ⟨q, hq, hqv⟩ := Scheme.Modules.exists_polynomial_eval_eq_twistedEulerChar k
    (InvertibleSheaf.trivial X).obj (LineBundleClass.mk L)
    ((topologicalKrullDim_subspace_le X _).trans hX.le)
  have hqv' (n : ℕ) : q.eval (n : ℚ) = Scheme.Modules.twistedEulerChar k
      (InvertibleSheaf.trivial X).obj (LineBundleClass.mk L ^ n) := by
    simpa only [Int.cast_natCast, zpow_natCast] using hqv n
  have hb : (LineBundleClass.mk L).IsAmple := hL ▸ ha.pow hm
  obtain ⟨c, hc, hcq⟩ := Scheme.Modules.exists_pos_forall_le_finrank_tensorPow k s hdim
  have hle := coeff_le_coeff_of_eventually_eval_natCast_le (P := C c * Polynomial.X ^ _)
    (natDegree_C_mul_X_pow_le c _) hq ?_
  swap
  -- For large `n`, `q(n) = χ(X, bⁿ) = dim_k Γ(X, 𝒪_X ⊗ Lⁿ) = dim_k Γ(X, Lⁿ)` by Serre vanishing.
  · filter_upwards [Scheme.Modules.eventually_twistedEulerChar_eq_finrank k
      (InvertibleSheaf.trivial X).obj L hb] with n hχ
    rw [eval_mul, eval_C, eval_pow, eval_X, hqv' n, hχ.2,
      ← Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections,
      Scheme.Modules.finrank_cohomology_congr k
        (whiskerRightIso (InvertibleSheaf.trivialObjIsoUnit X) _ ≪≫ λ_ _) 0,
      Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections]
    exact hcq n
  simp only [coeff_C_mul_X_pow, ↓reduceIte] at hle
  have hpos : (0 : ℚ) < eulerIntersectionNumber k fun _ : ι ↦ LineBundleClass.mk L := by
    rw [coe_eulerIntersectionNumber_const_eq_factorial_mul_coeff k hq hqv']
    exact mul_pos (by exact_mod_cast (Fintype.card ι).factorial_pos) (hc.trans_le hle)
  exact_mod_cast hpos

end TauCeti.AlgebraicGeometry.LineBundleClass
