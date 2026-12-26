/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Minimal polynomials with coefficients in a subfield

Let `k → F` be a ring map and `x` an element of an `F`-algebra, integral over `F`. If the
coefficients of the minimal polynomial `minpoly F x` all come from `k`, then `x` is already
integral over `k`. For a field extension `k → F`, Mathlib's `minpoly.map_algebraMap` then says
that `minpoly k x` is `minpoly F x` with its coefficients read in `k`, so adjoining `x` to `k` or
to `F` gives extensions of the same degree.

This is how a field generated over `F` by one element is descended to `k`: once the minimal
polynomial of the generator is known to have coefficients in `k`, for instance because it is fixed
by automorphisms whose fixed field is `k`, the field `k⟮x⟯` is a model of `F⟮x⟯` of the same
degree.

The conjugates over `F` of a root of unity `x` are powers of `x`. So the coefficients of
`minpoly F x`, read in the extension ring, lie in every subring that contains `x`.

## Main results

* `IsIntegral.of_minpoly_mem_lifts`: `x` is integral over `k`.
* `IntermediateField.finrank_adjoin_simple_eq_of_minpoly_mem_lifts`: `[k⟮x⟯ : k] = [F⟮x⟯ : F]`.
* `IsOfFinOrder.algebraMap_coeff_minpoly_mem`: the coefficients of the minimal polynomial of a root
  of unity `x` lie in every subring that contains `x`.
-/

public section

open IntermediateField Polynomial

variable {k F E : Type*}

section Ring

variable [CommRing k] [CommRing F] [Algebra k F] [Ring E] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E]

/-- An element integral over `F` whose minimal polynomial over `F` has all its coefficients in
the image of `k` is integral over `k`. -/
theorem IsIntegral.of_minpoly_mem_lifts {x : E} (hx : IsIntegral F x)
    (h : minpoly F x ∈ lifts (algebraMap k F)) : IsIntegral k x := by
  obtain ⟨g, hg, -, hgm⟩ := lifts_and_natDegree_eq_and_monic h (minpoly.monic hx)
  exact ⟨g, hgm, by rw [← aeval_def, ← aeval_map_algebraMap F, hg, minpoly.aeval]⟩

end Ring

/-- The minimal polynomial over a field `F` of a root of unity `x` in a domain has its coefficients
in every subring `s` of the domain that contains `x`: its roots are powers of `x`. -/
theorem IsOfFinOrder.algebraMap_coeff_minpoly_mem {S : Type*} [Field F] [CommRing E] [IsDomain E]
    [Algebra F E] [SetLike S E] [SubringClass S E] {s : S} {x : E} (hx : IsOfFinOrder x)
    (hxs : x ∈ s) (i : ℕ) : algebraMap F E ((minpoly F x).coeff i) ∈ s := by
  have hn := hx.orderOf_pos
  have : NeZero (orderOf x) := ⟨hn.ne'⟩
  have hroot : aeval x (X ^ orderOf x - C 1 : F[X]) = 0 := by simp [pow_orderOf_eq_one]
  have hdvd : (minpoly F x).map (algebraMap F E) ∣ X ^ orderOf x - C 1 := by
    simpa using Polynomial.map_dvd (algebraMap F E) (minpoly.dvd F x hroot)
  have hmonic : (minpoly F x).Monic := minpoly.monic ⟨_, monic_X_pow_sub_C 1 hn.ne', hroot⟩
  have hsplits : (X ^ orderOf x - C 1 : E[X]).Splits := by
    rw [splits_iff_card_roots, ← nthRoots, (IsPrimitiveRoot.orderOf x).card_nthRoots_one,
      natDegree_X_pow_sub_C]
  have hlift : (minpoly F x).map (algebraMap F E) ∈ lifts (SubringClass.subtype s) := by
    refine (hsplits.of_dvd (X_pow_sub_C_ne_zero hn 1) hdvd).mem_lift_of_roots_mem_range
      (hmonic.map _) _ fun y hy ↦ ?_
    have hy' : y ^ orderOf x = 1 := by
      simpa [sub_eq_zero] using (isRoot_of_mem_roots hy).dvd hdvd
    obtain ⟨k, _, rfl⟩ := (IsPrimitiveRoot.orderOf x).eq_pow_of_pow_eq_one hy'
    exact ⟨⟨x ^ k, pow_mem hxs k⟩, rfl⟩
  obtain ⟨y, hy⟩ := (lifts_iff_coeff_lifts _).mp hlift i
  rw [← coeff_map, ← hy]
  exact y.prop

variable [Field k] [Field F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E]

/-- If the minimal polynomial of `x` over `F` has all its coefficients in the subfield `k`, then
adjoining `x` to `k` and to `F` gives extensions of the same degree. When `x` is not integral over
`F` both degrees are `0`. -/
theorem IntermediateField.finrank_adjoin_simple_eq_of_minpoly_mem_lifts {x : E}
    (h : minpoly F x ∈ lifts (algebraMap k F)) :
    Module.finrank k k⟮x⟯ = Module.finrank F F⟮x⟯ := by
  by_cases hx : IsIntegral F x
  · have hxk := hx.of_minpoly_mem_lifts h
    rw [adjoin.finrank hxk, adjoin.finrank hx, ← minpoly.map_algebraMap hxk h, natDegree_map]
  · have hxk : ¬ IsIntegral k x := fun h ↦ hx h.tower_top
    rw [Module.finrank_of_not_finite fun hf ↦
        hxk (by simpa using (IsIntegral.of_finite k (AdjoinSimple.gen k x)).map k⟮x⟯.val),
      Module.finrank_of_not_finite fun hf ↦
        hx (by simpa using (IsIntegral.of_finite F (AdjoinSimple.gen F x)).map F⟮x⟯.val)]
