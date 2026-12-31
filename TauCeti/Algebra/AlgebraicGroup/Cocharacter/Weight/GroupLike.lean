/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.GroupLikeLine
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.GroupLike
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic

/-!
# The weight filtration of a group-like or trivial comodule

Let `l` be a cocharacter with coordinate map `H →ₐc[R] LaurentPolynomial R`, and let `g` be a
group-like element of `H`. When `H` is the coordinate ring of an affine group, `g` is a character
of the group. If `l` maps `g` to `Tⁿ`, the comodule with coaction `v ↦ v ⊗ g` has weight `n` only
(`BialgHom.cocharacterWeightSpace_groupLike`), so its weight filtration is everything up to the
step `n` and zero after it (`BialgHom.weightFiltration_groupLike`). The weights of the bundled
comodule `GroupLike.line g` are stated separately (`BialgHom.cocharacterWeightSpace_line`).

Over a domain such an `n` exists for every `g` (`BialgHom.exists_apply_groupLike_eq_T`). It is the
pairing of the cocharacter with the character.

For `g = 1` this is the trivial representation, with `n = 0`
(`BialgHom.cocharacterWeightSpace_trivial`, `BialgHom.weightFiltration_trivial`). In particular it
describes the filtration of the tensor unit `R`.

Over a field, the characters of the group are themselves simple representations. So if the simple
representations have nonnegative highest weights and are separated by them, there are no nontrivial
characters (`BialgHom.groupLike_eq_one_of_highestWeight`).

## References

* SGA 3, Exposé I, Proposition 4.7.3 (revised edition, p. 31), for the correspondence between
  representations of a diagonalizable group and graded modules over a ring.
-/

public section

open TauCeti TauCeti.DiagonalizableGroup

universe u v

namespace BialgHom

variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]
  (l : H →ₐc[R] LaurentPolynomial R) (V : Type*) [AddCommMonoid V] [Module R V]

/-- If `l` maps the group-like element `g` to `Tⁿ`, then the comodule with coaction `v ↦ v ⊗ g`
has weight `n` only. -/
theorem cocharacterWeightSpace_groupLike (g : GroupLike R H) {n : ℤ}
    (hg : l g = LaurentPolynomial.T n) (a : ℤ) :
    letI : Comodule R H V := Comodule.groupLike g
    l.cocharacterWeightSpace V a = if a = n then ⊤ else ⊥ := by
  rw [cocharacterWeightSpace_def, weightSpace_groupLike V _ g (x := Multiplicative.ofAdd n)]
  · simp only [EmbeddingLike.apply_eq_iff_eq]
  · simp [hg, LaurentPolynomial.T, -LaurentPolynomial.single_eq_C_mul_T]

/-- If `l` maps the group-like element `g` to `Tⁿ`, then the line of `g` has weight `n` only. -/
theorem cocharacterWeightSpace_line (g : GroupLike R H) {n : ℤ}
    (hg : l g = LaurentPolynomial.T n) (a : ℤ) :
    l.cocharacterWeightSpace g.line a = if a = n then ⊤ else ⊥ :=
  -- The line of `g` is by definition `R` with the comodule structure `Comodule.groupLike g`.
  l.cocharacterWeightSpace_groupLike R g hg a

/-- The line of the group-like element `1` has weight `0` only. -/
@[simp]
theorem cocharacterWeightSpace_line_one (a : ℤ) :
    l.cocharacterWeightSpace (1 : GroupLike R H).line a = if a = 0 then ⊤ else ⊥ :=
  l.cocharacterWeightSpace_line 1 (by simp) a

/-- If `l` maps the group-like element `g` to `Tⁿ`, then the filtration of the comodule with
coaction `v ↦ v ⊗ g` is everything up to the step `n` and zero after it. -/
theorem weightFiltration_groupLike (g : GroupLike R H) {n : ℤ}
    (hg : l g = LaurentPolynomial.T n) (a : ℤ) :
    letI : Comodule R H V := Comodule.groupLike g
    l.weightFiltration V a = if a ≤ n then ⊤ else ⊥ := by
  simp only [weightFiltration_def, l.cocharacterWeightSpace_groupLike V g hg]
  split_ifs with h
  · exact top_unique (le_iSup₂_of_le n h (by simp))
  · simp only [iSup_eq_bot]
    exact fun m hm ↦ ite_eq_right (by omega)

/-- A trivial representation, in particular the tensor unit `R`, has weight `0` only. -/
@[simp]
theorem cocharacterWeightSpace_trivial (a : ℤ) :
    letI : Comodule R H V := Comodule.trivial
    l.cocharacterWeightSpace V a = if a = 0 then ⊤ else ⊥ :=
  l.cocharacterWeightSpace_groupLike V 1 (by simp) a

/-- The filtration of a trivial representation, in particular of the tensor unit `R`, is
everything up to the step `0` and zero after it. -/
@[simp]
theorem weightFiltration_trivial (a : ℤ) :
    letI : Comodule R H V := Comodule.trivial
    l.weightFiltration V a = if a ≤ 0 then ⊤ else ⊥ :=
  l.weightFiltration_groupLike V 1 (by simp) a

/-- Over a domain, a cocharacter maps every group-like element `g`, that is every character of the
group, to some `Tⁿ`. For a cocharacter over an extension `S` and a character over `R`, apply this to
`TauCeti.groupLikeBaseChange g`, whose value is `1 ⊗ₜ g`. -/
theorem exists_apply_groupLike_eq_T {R H : Type*} [CommRing R] [IsDomain R] [Semiring H]
    [Bialgebra R H] (l : H →ₐc[R] LaurentPolynomial R) (g : GroupLike R H) :
    ∃ n : ℤ, l g = LaurentPolynomial.T n := by
  obtain ⟨n, hn⟩ :=
    LaurentPolynomial.isGroupLikeElem_iff_mem_range_T.1 (g.isGroupLikeElem_val.map l)
  exact ⟨n, hn.symm⟩

section Field

variable {k : Type u} [Field k] {H : Type v} [Ring H] [HopfAlgebra k H]

/-- **An affine group whose highest weights are nonnegative and separate the simple representations
has no nontrivial characters.** Let `l` be a cocharacter of a Hopf algebra `H` over a field, so that
its comodules have weights. Suppose that every simple comodule has a weight `n ≥ 0`, and that two
simple comodules with highest weight `0` are isomorphic. Then `1` is the only group-like element. -/
theorem groupLike_eq_one_of_highestWeight (l : H →ₐc[k] LaurentPolynomial k)
    (hpos : ∀ (L : FGComoduleCat.{u, v, u} k H) [IsSimpleOrder (Subcomodule k H L)],
      ∃ n : ℕ, l.cocharacterWeightSpace L n ≠ ⊥)
    (hsep : ∀ (L L' : FGComoduleCat.{u, v, u} k H) [IsSimpleOrder (Subcomodule k H L)]
      [IsSimpleOrder (Subcomodule k H L')],
        IsGreatest {m : ℤ | l.cocharacterWeightSpace L m ≠ ⊥} 0 →
        IsGreatest {m : ℤ | l.cocharacterWeightSpace L' m ≠ ⊥} 0 →
          ∃ f : Comodule.Hom k H L L', Function.Bijective f)
    (g : GroupLike k H) : g = 1 := by
  have hweight {g : GroupLike k H} {n : ℤ}
      (hn : l.mapGroupLike g = MultiplicativeGroup.groupLikeT k ^ n) (m : ℤ) :
      l.cocharacterWeightSpace g.line m ≠ ⊥ ↔ m = n := by
    have hl : l g = LaurentPolynomial.T n := by
      rw [← l.val_mapGroupLike, hn, MultiplicativeGroup.groupLikeT_zpow_val]
    rw [l.cocharacterWeightSpace_line g hl]
    split_ifs with h <;> simp [h]
  obtain ⟨n, hn⟩ := MultiplicativeGroup.exists_eq_groupLikeT_zpow (l.mapGroupLike g)
  -- The weight of `g` is nonnegative, and so is the weight `-n` of `g⁻¹`.
  have hinv : l.mapGroupLike g⁻¹ = MultiplicativeGroup.groupLikeT k ^ (-n) := by
    rw [map_inv, hn, zpow_neg]
  obtain ⟨a, ha⟩ := hpos g.line
  obtain ⟨b, hb⟩ := hpos g⁻¹.line
  rw [hweight hn] at ha
  rw [hweight hinv] at hb
  obtain rfl : n = 0 := by omega
  refine GroupLike.exists_hom_line_bijective_iff.mp (hsep _ _ ?_ ?_)
  · simp [hweight hn]
  · simp

end Field

end BialgHom
