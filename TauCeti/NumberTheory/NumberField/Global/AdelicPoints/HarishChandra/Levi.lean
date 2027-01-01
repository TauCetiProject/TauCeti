/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.RealCharacterSpace
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.HarishChandra.Parabolic

/-!
# The Harish-Chandra map along a parabolic subgroup through its Levi subgroup

Let `λ` be a cocharacter of an affine group scheme `G = Spec H` over a number field `K`, with
dynamic parabolic `P = P(λ)`, dynamic Levi `M = Z(λ)` and dynamic unipotent subgroup `N = U(λ)`, so
that `P = N ⋊ M`. The characters of `P` are those of `M`, which identifies `a_M` with `a_P`
(`BialgHom.leviRealCharacterSpaceEquiv`). Under this identification the Harish-Chandra map of `P`
is that of `M` on `M(𝔸_K)` and trivial on `N(𝔸_K)`. Hence, for a compact subgroup `C` of `G(𝔸_K)`,
```
H_P(n m c) = H_M(m)    (n ∈ N(𝔸_K), m ∈ M(𝔸_K), c ∈ C),
```
which is Arthur's definition of `H_P` when `C` is an admissible maximal compact subgroup.

## Main declarations

* `TauCeti.AdelicPoints.leviRealCharacterSpaceEquiv_symm_harishChandra`: `H_P(p)` corresponds to
  the value of `H_M` at the image of `p` in `M(𝔸_K)`.
* `TauCeti.AdelicPoints.parabolicHarishChandra_unipotent_mul_levi_mul_of_mem`:
  `H_P(n m c) = H_M(m)`.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §4, p. 24.
-/

public section

noncomputable section

open BialgHom NumberField TauCeti.Cocharacter

universe u

namespace TauCeti.AdelicPoints

variable {K H : Type u} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  (l : H →ₐc[K] LaurentPolynomial K)

/-- On the Levi subgroup `M = Z(λ)` of `P = P(λ)`, the Harish-Chandra map of `P` is that of `M`. -/
theorem harishChandra_mapDomain_quotientMapOfLe_leviDefiningHopfIdeal
    (m : AdelicPoints (𝓞 K) K (H ⧸ (leviDefiningHopfIdeal l).toIdeal)) :
    (harishChandra K (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal)
      ((CommHopfAlgCat.quotientMapOfLe (.of K H)
        (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)).hom.mapDomain m)).toAdd =
      l.leviRealCharacterSpaceEquiv (harishChandra K _ m).toAdd := by
  rw [leviRealCharacterSpaceEquiv_apply, harishChandra_mapDomain, toAdd_ofAdd]

/-- The Harish-Chandra map of `P = P(λ)` is trivial on the unipotent subgroup `N = U(λ)`. -/
theorem harishChandra_mapDomain_quotientMapOfLe_unipotentDefiningHopfIdeal_eq_one
    (n : AdelicPoints (𝓞 K) K (H ⧸ (unipotentDefiningHopfIdeal l).toIdeal)) :
    harishChandra K (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal)
      ((CommHopfAlgCat.quotientMapOfLe (.of K H)
        (parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal l)).hom.mapDomain n) = 1 :=
  harishChandra_mapDomain_eq_one
    (mapGroupLike_quotientMapOfLe_unipotentDefiningHopfIdeal_eq_one l) n

/-- **The Harish-Chandra map of `P = P(λ)` factors through the Levi quotient.** The element of `a_M`
corresponding to `H_P(p)` is the value of `H_M` at the image of `p` under the limit morphism
`P → M`. -/
theorem leviRealCharacterSpaceEquiv_symm_harishChandra
    (p : AdelicPoints (𝓞 K) K (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal)) :
    l.leviRealCharacterSpaceEquiv.symm (harishChandra K _ p).toAdd =
      (harishChandra K (H ⧸ (leviDefiningHopfIdeal l).toIdeal)
        ((parabolicLimitToLeviCoordinateMap l).hom.mapDomain p)).toAdd := by
  rw [leviRealCharacterSpaceEquiv_symm_apply, harishChandra_mapDomain, toAdd_ofAdd]

/-- **The map `H_P` in terms of the Levi subgroup.** For `P = P(λ)` with Levi subgroup `M = Z(λ)`
and unipotent subgroup `N = U(λ)`, and a compact subgroup `C` of `G(𝔸_K)`, one has
`H_P(n m c) = H_M(m)` for `n ∈ N(𝔸_K)`, `m ∈ M(𝔸_K)` and `c ∈ C`, under the identification of `a_M`
with `a_P`. -/
theorem parabolicHarishChandra_unipotent_mul_levi_mul_of_mem
    {C : Subgroup (AdelicPoints (𝓞 K) K H)} (hC : IsCompact (C : Set (AdelicPoints (𝓞 K) K H)))
    (n : AdelicPoints (𝓞 K) K (H ⧸ (unipotentDefiningHopfIdeal l).toIdeal))
    (m : AdelicPoints (𝓞 K) K (H ⧸ (leviDefiningHopfIdeal l).toIdeal))
    {c : AdelicPoints (𝓞 K) K H} (hc : c ∈ C) :
    parabolicHarishChandra
        (CommHopfAlgCat.mkQuotient (.of K H) (parabolicDefiningHopfIdeal l)).hom C
        ((CommHopfAlgCat.mkQuotient (.of K H) (unipotentDefiningHopfIdeal l)).hom.mapDomain n *
          (CommHopfAlgCat.mkQuotient (.of K H) (leviDefiningHopfIdeal l)).hom.mapDomain m * c) =
      l.leviRealCharacterSpaceEquiv (harishChandra K _ m).toAdd := by
  -- Both inclusions into `G` factor through `P`.
  have h {J : HopfIdeal K H} (hJ : parabolicDefiningHopfIdeal l ≤ J)
      (x : AdelicPoints (𝓞 K) K (H ⧸ J.toIdeal)) :
      (CommHopfAlgCat.mkQuotient (.of K H) J).hom.mapDomain x =
        (CommHopfAlgCat.mkQuotient (.of K H) (parabolicDefiningHopfIdeal l)).hom.mapDomain
          ((CommHopfAlgCat.quotientMapOfLe (.of K H) hJ).hom.mapDomain x) := by
    rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← _root_.CommHopfAlgCat.hom_comp,
      CommHopfAlgCat.mkQuotient_comp_quotientMapOfLe]
  rw [h (parabolicDefiningHopfIdeal_le_unipotentDefiningHopfIdeal l),
    h (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l), ← map_mul,
    parabolicHarishChandra_mapDomain_mul_of_mem (CommHopfAlgCat.mkQuotient_surjective _ _) hC _ hc,
    map_mul, harishChandra_mapDomain_quotientMapOfLe_unipotentDefiningHopfIdeal_eq_one, one_mul,
    harishChandra_mapDomain_quotientMapOfLe_leviDefiningHopfIdeal]

end TauCeti.AdelicPoints
