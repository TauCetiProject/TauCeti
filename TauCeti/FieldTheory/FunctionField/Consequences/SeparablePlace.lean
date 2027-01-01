/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
public import TauCeti.FieldTheory.FunctionField.Place.Extension.IntegralBasis.AlmostEverywhere
public import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
import TauCeti.FieldTheory.FunctionField.Place.Extension.Independence
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Conorm
import TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental
import TauCeti.FieldTheory.Separable.PrimeDegree
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Places with separable residue field

Let `F / k` be an algebraic function field, separable over a rational subfield `k(x)`.  Then `F`
has a place `P` whose residue field is a separable extension of `k` of degree at most `[F : k(x)]`.
Geometrically, a smooth proper curve has a closed point with separable residue field, of degree
bounded by the degree of any separable map to the projective line.

Over a finite, hence perfect, field `k` any place over a rational place of `k(x)` will do.  Over an
infinite field the place is found over a rational place of `k(x)`, of which there are infinitely
many, at which the minimal polynomial of a primitive element of `F / k(x)` has separable
reduction, which holds away from finitely many places.  Kummer's theorem at such a place
(`TauCeti.Place.exists_restrict_eq_relativeDegree_eq_and_isSeparable`) produces, for each
irreducible factor of the reduction, a place of `F` above it whose relative degree is the degree of
the factor and whose residue field is separable over that of the rational place.

**In genus zero the degree bound is two.**  If `F / k` has genus zero, exact constant field and a
separating element, then `F` is separable over some `k(x)` of index at most two.  Indeed, an
anticanonical divisor `B` can be taken effective, of degree two, with `ℓ(B) ≥ 3`, and every
nonconstant function in `L(B)` has index at most two.  Away from characteristic two such an index
is separable.  In characteristic two, if two functions `x, z ∈ L(B)` with `1, x, z` independent
both had inseparable index two, then every square of `F` would lie in `k(x) ∩ k(z)`, so the
separating element would force `k(x) = k(z)`.  But a function of `k(x)` whose poles are bounded by
`(x)_∞` is a polynomial of degree at most one in `x`.  So every genus-zero function field with
exact constant field and a separating element has a place of degree at most two with separable
residue field.  Geometrically, a smooth proper curve of genus zero has a closed point whose residue
field is separable of degree at most two over `k`.  Over that residue field the curve has a
rational point, and a curve of genus zero with a rational point is the projective line
(`TauCeti.nonempty_algEquiv_ratFunc_of_genus_eq_zero_of_divisor_degree_eq_one`); this is the input
for nodal reduction of curves of genus zero over a discrete valuation ring.

## Main results

* `TauCeti.exists_place_degree_le_finrank_and_isSeparable`: a function field separable over
  `k(x)` has a place of degree at most `[F : k(x)]` with residue field
  separable over `k`.
* `TauCeti.exists_finrank_adjoin_le_two_and_isSeparable_of_genus_eq_zero`: a genus-zero function
  field with exact constant field and a separating element is separable over a rational subfield
  of index at most two.
* `TauCeti.exists_place_degree_le_two_and_isSeparable_of_genus_eq_zero`: **a genus-zero function
  field with exact constant field and a separating element has a place of degree at most two
  whose residue field is separable over `k`**.

## References

* [The Stacks Project, Chapter 55, Semistable Reduction](https://stacks.math.columbia.edu/tag/0C2P),
  the case of genus zero.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Theorem 3.3.7 (Kummer's theorem).
-/

public section

open Polynomial

open scoped IntermediateField

namespace TauCeti

open AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-! ### Separable places over a separable rational subfield -/

/-- **A function field separable over a rational subfield `k(x)` has a place of degree at most
`[F : k(x)]` whose residue field is separable over `k`.** -/
theorem exists_place_degree_le_finrank_and_isSeparable (hF : IsFunctionField k F)
    (x : F) [Algebra.IsSeparable k⟮x⟯ F] :
    ∃ P : Place k F, P.degree ≤ Module.finrank k⟮x⟯ F ∧ Algebra.IsSeparable k P.ResidueField := by
  classical
  have : Algebra.Transcendental k F := Algebra.transcendental_def.mpr hF.exists_transcendental
  have hx : Transcendental k x := transcendental_of_isAlgebraic_adjoin
  have : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  have hF₁ : IsFunctionField k k⟮x⟯ := hx.isFunctionField_adjoin
  rcases finite_or_infinite k with hk | hk
  · -- A finite field is perfect, so any place over a rational place of `k(x)` will do.
    obtain ⟨P₁, hP₁⟩ := Place.exists_degree_eq_one_adjoin hx
    obtain ⟨P, rfl⟩ := Place.restrict_surjective_of_finiteDimensional (k' := k) hF₁ hF P₁
    refine ⟨P, ?_, P.isSeparable_residueField_of_perfectField hF⟩
    rw [Place.degree_eq_degree_restrict_mul_relativeDegree k k⟮x⟯ P, hP₁, one_mul]
    exact Place.relativeDegree_le_finrank k k⟮x⟯ P
  obtain ⟨y, hy⟩ := Field.exists_primitive_element k⟮x⟯ F
  -- A rational place of `k(x)` at which the minimal polynomial of `y` has separable reduction.
  obtain ⟨P₁, hP₁, hgood⟩ := ((Place.infinite_setOf_degree_eq_one_adjoin hx).sdiff
    (Place.finite_setOf_not_exists_map_eq_and_separable hF₁ (minpoly k⟮x⟯ y)
      (Algebra.IsSeparable.isSeparable k⟮x⟯ y))).nonempty
  obtain ⟨φ, hmin, hsep⟩ := not_not.mp hgood
  have hφ : φ.Monic := Place.monic_of_map_eq_minpoly hmin
  set res := IsLocalRing.residue P₁.integers
  have hφ0 : φ.map res ≠ 0 := (hφ.map res).ne_zero
  have hdeg : (φ.map res).natDegree = Module.finrank k⟮x⟯ F := by
    rw [hφ.natDegree_map, Place.natDegree_eq_finrank_of_map_eq_minpoly hy hmin]
  -- An irreducible factor `γ` of the reduction, and Kummer's theorem at `P₁`.
  obtain ⟨γ, hirr, hdvd⟩ := Polynomial.exists_irreducible_of_natDegree_pos (f := φ.map res)
    (by rw [hdeg]; exact Module.finrank_pos)
  obtain ⟨g, rfl⟩ := Polynomial.map_surjective res IsLocalRing.residue_surjective γ
  obtain ⟨P, hP, -, hrel, hsepres⟩ := Place.exists_restrict_eq_relativeDegree_eq_and_isSeparable
    (k' := k) hF₁ P₁ hy hmin hsep.squarefree hirr (hsep.of_dvd hdvd) hdvd
  subst hP
  refine ⟨P, ?_, ?_⟩
  · rw [Place.degree_eq_degree_restrict_mul_relativeDegree k k⟮x⟯ P, hP₁, one_mul, hrel, ← hdeg]
    exact natDegree_le_of_dvd hdvd hφ0
  · -- The residue field of the rational place below is `k`, so separability goes up the tower.
    have : Algebra.IsSeparable k (P.restrict k k⟮x⟯).ResidueField :=
      AlgEquiv.Algebra.isSeparable (Place.residueFieldEquivOfDegreeEqOne _ hP₁)
    exact Algebra.IsSeparable.trans k (P.restrict k k⟮x⟯).ResidueField P.ResidueField

/-! ### Genus zero -/

/-- **A genus-zero function field with exact constant field and a separating element is separable
over a rational subfield of index at most two.** -/
theorem exists_finrank_adjoin_le_two_and_isSeparable_of_genus_eq_zero (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 0) (t : F) [Algebra.IsSeparable k⟮t⟯ F] :
    ∃ x : F, Module.finrank k⟮x⟯ F ≤ 2 ∧ Algebra.IsSeparable k⟮x⟯ F := by
  -- Take an effective `B` of degree two with `ℓ(B) ≥ 3`: any nonconstant `x ∈ L(B)` has
  -- `[F : k(x)] = deg (x)_∞ ≤ 2`.  Away from characteristic two `F / k(x)` is then separable; in
  -- characteristic two one of `x` and `z` works, for `x, z ∈ L(B)` with `1, x, z` independent.
  obtain ⟨B, hB, hBdeg, hdimB⟩ := exists_degree_eq_two_and_three_le_dim_of_genus_eq_zero hF hex hg
  -- A nonconstant `u ∈ L(B)` is transcendental, with `(u)_∞ ≤ B`, so `[F : k(u)] ≤ 2`.
  have hindex (u : F) (huB : u ∈ riemannRochSpace B) (hu : u ∉ k ∙ (1 : F)) :
      ∃ hu0 : u ≠ 0, Transcendental k u ∧ Divisor.poles hF (Units.mk0 u hu0) ≤ B ∧
        Module.finrank k⟮u⟯ F ≤ 2 := by
    have hut := hex.transcendental_of_notMem_span_one hu
    refine ⟨hut.ne_zero, hut,
      (poles_le_iff_mem_riemannRochSpace hF hB _).mpr huB, ?_⟩
    have hd := Divisor.finrank_adjoin_le_degree_of_mem_riemannRochSpace hF hB huB
    rw [hBdeg] at hd
    exact_mod_cast hd
  have hfin := finiteDimensional_riemannRochSpace hF B
  rw [Divisor.dim_def] at hdimB
  obtain ⟨x, hxB, hx1, z, hzB, hzx⟩ :=
    Submodule.exists_mem_notMem_span_pair (V := riemannRochSpace B) (1 : F) hdimB
  obtain ⟨hx0, hxt, hxle, hx2⟩ := hindex x hxB hx1
  obtain ⟨-, hzt, -, hz2⟩ := hindex z hzB fun h ↦ hzx (Submodule.span_mono
    (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)) h)
  by_cases hxs : Algebra.IsSeparable k⟮x⟯ F
  · exact ⟨x, hx2, hxs⟩
  by_cases hzs : Algebra.IsSeparable k⟮z⟯ F
  · exact ⟨z, hz2, hzs⟩
  -- Otherwise both indices are two and `k(x) = k(z)`, so `z ∈ k(x)`.
  exfalso
  have := hF.finiteDimensional_adjoin hxt
  have := hF.finiteDimensional_adjoin hzt
  have hx2' := Algebra.finrank_eq_two_of_not_isSeparable hx2 hxs
  have hxz := IntermediateField.eq_of_finrank_eq_of_not_isSeparable t Nat.prime_two hx2' hxs
    (Algebra.finrank_eq_two_of_not_isSeparable hz2 hzs) hzs
  have hzmem : z ∈ k⟮x⟯ := hxz ▸ IntermediateField.mem_adjoin_simple_self k z
  -- But `(x)_∞ = B`, both having degree two, so `z ∈ L((x)_∞)` would lie in `k + k x`.
  have hpoles : Divisor.poles hF (Units.mk0 x hx0) = B := by
    by_contra hne
    have hpos := Divisor.degree_pos hF (sub_nonneg.mpr hxle) (sub_ne_zero.mpr (Ne.symm hne))
    rw [Divisor.degree_sub, hBdeg, Divisor.degree_poles hF (Units.mk0 x hx0) hxt, Units.val_mk0,
      hx2'] at hpos
    simp at hpos
  exact hzx (mem_span_pair_of_mem_adjoin hF hxt hzmem (hpoles ▸ hzB))

/-- **A genus-zero function field with exact constant field and a separating element has a place
of degree at most two whose residue field is separable over `k`.**  Geometrically, a smooth proper
curve of genus zero has a closed point whose residue field is a separable extension of degree at
most two. -/
theorem exists_place_degree_le_two_and_isSeparable_of_genus_eq_zero
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : genus k F = 0) (t : F)
    [Algebra.IsSeparable k⟮t⟯ F] :
    ∃ P : Place k F, P.degree ≤ 2 ∧ Algebra.IsSeparable k P.ResidueField := by
  obtain ⟨x, hx2, hxs⟩ := exists_finrank_adjoin_le_two_and_isSeparable_of_genus_eq_zero hF hex hg t
  obtain ⟨P, hP, hsep⟩ := exists_place_degree_le_finrank_and_isSeparable hF x
  exact ⟨P, hP.trans hx2, hsep⟩

end TauCeti
