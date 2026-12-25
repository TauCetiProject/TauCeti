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
import TauCeti.RingTheory.KrullDimension.FiniteType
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
There are `d` algebraically independent functions on `X_s`, and the extensions of their monomials
to global sections of the powers of `L` are linearly independent
(`AlgebraicGeometry.Scheme.Modules.exists_linearIndependent_tensorPow_of_algebraicIndependent`).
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
  let e := cohomologyZeroBaseLinearEquiv k X (M ⊗ TauCeti.tensorPow L.obj n)
  have := finite_cohomology_of_isProper k (M ⊗ TauCeti.tensorPow L.obj n) 0
  refine ⟨Module.Finite.equiv e, ?_⟩
  rw [← LineBundleClass.mk_objTensorPow, twistedEulerChar_mk,
    lengthEulerChar_eq_eulerCharBelow k _ (n := 1) fun i hi ↦ hn i hi, eulerCharBelow_succ,
    eulerCharBelow_zero, zero_add, pow_zero, one_mul]
  exact congrArg Nat.cast e.finrank_eq

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable {X : Scheme.{u}}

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
  -- Dimensions are natural numbers, `∞` or `⊥`, so the supremum `≥ d` is attained.
  suffices ∃ x, (d : WithBot ℕ∞) ≤ ringKrullDim Γ(X, (L x).obj.nonvanishingLocus (s x)) by
    obtain ⟨x, hx⟩ := this
    exact ⟨m x, hm x, L x, hL x, s x, hs x, hx⟩
  by_contra! h
  rcases d with _ | d
  · obtain ⟨x⟩ : Nonempty X := by
      by_contra hX
      rw [not_nonempty_iff] at hX
      simp at hd
    have : Nonempty ((L x).obj.nonvanishingLocus (s x)) := ⟨⟨x, hx x⟩⟩
    exact (h x).not_ge (by exact_mod_cast ringKrullDim_nonneg_of_nontrivial)
  · refine (hd.trans (iSup_le fun x ↦ ENat.WithBot.lt_add_one_iff.mp ?_)).not_gt
      (by exact_mod_cast Nat.lt_succ_self d)
    exact_mod_cast h x

end TauCeti.AlgebraicGeometry.LineBundleClass

namespace TauCeti.AlgebraicGeometry.LineBundleClass

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))]

attribute [local instance] Scheme.algebraOfOver in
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
    have := eulerIntersectionNumber_zpow k hX.le (fun _ ↦ a) fun _ ↦ (m : ℤ)
    simp only [zpow_natCast, ← hL, Finset.prod_const, Finset.card_univ] at this
    rw [this] at h
    exact pos_of_mul_pos_right h (by positivity)
  set d := Fintype.card ι
  have hb : (LineBundleClass.mk L).IsAmple := hL ▸ ha.pow hm
  have := ha.compactSpace
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated (X ↘ Spec (.of k))
  -- `d` algebraically independent functions on `X_s` give `(D + 1)ᵈ` independent sections of `Lⁿ`
  -- for `n ≥ e d D`.
  obtain ⟨x, -, hx⟩ := exists_algebraicIndependent_of_le_ringKrullDim k (s := Set.univ)
    (Algebra.adjoin_univ _ _) hdim
  obtain ⟨e, he, H⟩ :=
    Scheme.Modules.exists_linearIndependent_tensorPow_of_algebraicIndependent k s hx
  simp only [Fintype.card_fin] at H
  -- Snapper's polynomial `q(n) = χ(X, bⁿ)` has `(bᵈ) = d! qᵈ`.
  obtain ⟨q, hq, hqv⟩ := Scheme.Modules.exists_polynomial_eval_eq_twistedEulerChar k
    (InvertibleSheaf.trivial X).obj (LineBundleClass.mk L)
    ((topologicalKrullDim_subspace_le X _).trans hX.le)
  have hqv' (n : ℕ) : q.eval (n : ℚ) = Scheme.Modules.twistedEulerChar k
      (InvertibleSheaf.trivial X).obj (LineBundleClass.mk L ^ n) := by
    simpa only [Int.cast_natCast, zpow_natCast] using hqv n
  have hcoeff := coe_eulerIntersectionNumber_const_eq_factorial_mul_coeff k (ι := ι) hq hqv'
  -- `qᵈ ≥ ((e d)ᵈ)⁻¹`, since `q(n) = h⁰(bⁿ) ≥ (n / (e d) + 1)ᵈ` for all large `n`.
  set c : ℚ := ((e * d : ℚ) ^ d)⁻¹ with hc_def
  have hc : 0 < c := by
    rcases Nat.eq_zero_or_pos d with h | h
    · simp [hc_def, h]
    · positivity
  have hle := coeff_le_coeff_of_eventually_eval_natCast_le (P := C c * Polynomial.X ^ d)
    (natDegree_C_mul_X_pow_le c d) hq ?_
  · simp only [coeff_C_mul_X_pow, ↓reduceIte] at hle
    have hpos : (0 : ℚ) < eulerIntersectionNumber k fun _ : ι ↦ LineBundleClass.mk L := by
      rw [hcoeff]
      exact mul_pos (by exact_mod_cast d.factorial_pos) (hc.trans_le hle)
    exact_mod_cast hpos
  filter_upwards [Scheme.Modules.eventually_twistedEulerChar_eq_finrank k
    (InvertibleSheaf.trivial X).obj L hb] with n ⟨hfin, hχ⟩
  -- Sections of `𝒪_X ⊗ Lⁿ` are sections of `Lⁿ`.
  let eT : Γ((InvertibleSheaf.trivial X).obj ⊗ TauCeti.tensorPow L.obj n, ⊤) ≃ₗ[k]
      Γ(TauCeti.tensorPow L.obj n, ⊤) :=
    (Scheme.Modules.cohomologyZeroBaseLinearEquiv k X _).symm.trans <|
      (Scheme.Modules.cohomologyBaseLinearEquivOfIso k
        (whiskerRightIso (InvertibleSheaf.trivialObjIsoUnit X) _ ≪≫ λ_ _) 0).trans
        (Scheme.Modules.cohomologyZeroBaseLinearEquiv k X _)
  have := Module.Finite.equiv eT
  obtain ⟨σ, hσ⟩ := H (n / (e * d)) n (by simpa only [mul_assoc] using Nat.mul_div_le n (e * d))
  have hcard := hσ.fintype_card_le_finrank
  simp only [Fintype.card_fun, Fintype.card_fin] at hcard
  rw [eval_mul, eval_C, eval_pow, eval_X, hqv' n, hχ, eT.finrank_eq]
  calc c * (n : ℚ) ^ d ≤ ((n / (e * d) : ℕ) + 1 : ℚ) ^ d := by
        rcases Nat.eq_zero_or_pos d with h | h
        · simp [hc_def, h]
        have hed : (0 : ℚ) < e * d := by positivity
        rw [hc_def, ← div_eq_inv_mul, ← div_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ d
        rw [div_le_iff₀ hed]
        have : (n : ℚ) < (n / (e * d) : ℕ) * (e * d) + e * d := by
          exact_mod_cast Nat.lt_div_mul_add (a := n) (Nat.mul_pos he h)
        linarith
    _ ≤ _ := by
      have h2 := Nat.cast_le (α := ℚ) |>.mpr hcard
      push_cast at h2 ⊢
      exact h2

end TauCeti.AlgebraicGeometry.LineBundleClass
