/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.BruhatTits.Cartan.Basic
public import TauCeti.GroupTheory.DoubleCoset.Map
public import TauCeti.RingTheory.LaurentSeries.Basic
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Cover
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Cocharacter
import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Polynomial.Presentation
import TauCeti.GroupTheory.DoubleCoset.Identity

/-!
# Polynomial loops in a split semisimple Chevalley group

Let `D` be a Chevalley datum with group scheme `𝒢` over `ℤ` and torus `T`, and let `F` be a field.
This file proves the Cartan decomposition for polynomial loops

`𝒢(F[t, t⁻¹]) = ⨆ 𝒢(F[t]) t^l 𝒢(F[t])`, a disjoint union over the dominant cocharacters
`l ∈ X_*(T)⁺`,

and shows that it is compatible with the Cartan decomposition of `𝒢(F⸨t⸩)` over `F⟦t⟧`. In
particular the inclusion of polynomial loops into formal loops is a bijection on double cosets.

The ring `F[t]` is not a discrete valuation ring and `F[t, t⁻¹]` is not its fraction field, so this
is not a case of `TauCeti.DynkinType.ChevalleyDatum.exists_eq_map_mul_torusPoints_zpow_mul_map`. It
follows from the decomposition over `F⟦t⟧`, because for every commutative ring `R` a polynomial loop
in `𝒢(R⟦t⟧) t^l 𝒢(R⟦t⟧)` is already in `𝒢(R[t]) t^l 𝒢(R[t])`. That holds for all smooth affine
groups (`TauCeti.Cocharacter.mapValue_toLaurentSeriesAlgHom_mem_doubleCoset_loopPoint_iff`).

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.dominantCocharactersEquivPolynomialDoubleCosetQuotient`: the
  bijection `X_*(T)⁺ ≃ 𝒢(F[t]) \ 𝒢(F[t, t⁻¹]) / 𝒢(F[t])`.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.map_toLaurentSeries_mem_doubleCoset_torusPoints_iff`: the
  polynomial and the formal double coset of `t^l` contain the same polynomial loops, over every
  commutative ring.
* `TauCeti.DynkinType.ChevalleyDatum.existsUnique_dominantCocharacters_mem_polynomialDoubleCoset`:
  every polynomial loop over a field lies in the double coset of exactly one dominant cocharacter.
* `TauCeti.DynkinType.ChevalleyDatum.quotientMap_toLaurentSeries_bijective`: polynomial and formal
  loops over a field have the same double cosets.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  IAS/Park City Math. Ser. 24 (2017), Section 2.1.
* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local*, Publ. Math. IHÉS 41 (1972), §4.4, for
  the Cartan decomposition over a valued field.
-/

public section

open CategoryTheory WithConv DoubleCoset TauCeti.LaurentSeries
open scoped LaurentPolynomial LaurentSeries PowerSeries

universe v

-- The coefficientwise `ℤ`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- The inclusion `𝒢(R⟦t⟧) → 𝒢(R⸨t⸩)`. -/
local notation "ι⁺(" R ")" => (GeneralLinear.IntegralPointsPresentation.map
  (D.pointsPresentation _) (D.pointsPresentation _) (algebraMap R⟦X⟧ R⸨X⸩) :
    D.points R⟦X⟧ →* D.points R⸨X⸩)

/-- The inclusion `𝒢(R[t, t⁻¹]) → 𝒢(R⸨t⸩)`. -/
local notation "ιₚ(" R ")" => (GeneralLinear.IntegralPointsPresentation.map
  (D.pointsPresentation _) (D.pointsPresentation _) LaurentPolynomial.toLaurentSeries :
    D.points R[T;T⁻¹] →* D.points R⸨X⸩)

/-- The inclusion `𝒢(R[t]) → 𝒢(R[t, t⁻¹])`. -/
local notation "ιₚ⁺(" R ")" => (GeneralLinear.IntegralPointsPresentation.map
  (D.pointsPresentation _) (D.pointsPresentation _) Polynomial.toLaurent :
    D.points (Polynomial R) →* D.points R[T;T⁻¹])

/-! ### Polynomial and formal double cosets over a commutative ring -/

section CommRing

variable {R : Type v} [CommRing R]

/-- Inside `𝒢(R⸨t⸩)`, the polynomial loops that are positive formal loops are the positive
polynomial loops: `𝒢(R[t, t⁻¹]) ∩ 𝒢(R⟦t⟧) = 𝒢(R[t])`. -/
theorem comap_range_map_laurentSeries : (ι⁺(R)).range.comap ιₚ(R) = (ιₚ⁺(R)).range :=
  (D.pointsPresentation _).comap_range_map_laurentSeries _ _ _

/-- **Polynomial and formal double cosets of `t^l` agree on polynomial loops.** For a cocharacter
`l` of the torus and a commutative ring `R`, a polynomial loop `g ∈ 𝒢(R[t, t⁻¹])` lies in
`𝒢(R⟦t⟧) t^l 𝒢(R⟦t⟧)` exactly when it lies in `𝒢(R[t]) t^l 𝒢(R[t])`. -/
theorem map_toLaurentSeries_mem_doubleCoset_torusPoints_iff (l : Fin t.rank → ℤ)
    {g : D.points R[T;T⁻¹]} :
    ιₚ(R) g ∈
        doubleCoset (D.torusPoints R⸨X⸩ fun i ↦ unitX ^ l i) (ι⁺(R)).range (ι⁺(R)).range ↔
      g ∈ doubleCoset (D.torusPoints R[T;T⁻¹] fun i ↦ LaurentPolynomial.genericUnit R ^ l i)
        (ιₚ⁺(R)).range (ιₚ⁺(R)).range := by
  rw [← mulEquiv_pointsHom_torusCocharacter, ← mulEquiv_pointsHom_torusCocharacter,
    ← Cocharacter.loopPoint_def, ← Cocharacter.genericPoint_eq_pointsHom]
  exact (D.pointsPresentation _).map_toLaurentSeries_mem_doubleCoset_loopPoint_iff _ _ _ _

end CommRing

/-! ### The Cartan decomposition of polynomial loops over a field -/

section Field

variable {F : Type v} [Field F]

/-- **The Cartan decomposition of polynomial loops, by double cosets.** Every point of
`𝒢(F[t, t⁻¹])` lies in the double coset `𝒢(F[t]) t^l 𝒢(F[t])` of exactly one dominant cocharacter
`l`. -/
theorem existsUnique_dominantCocharacters_mem_polynomialDoubleCoset (g : D.points F[T;T⁻¹]) :
    ∃! l : D.dominantCocharacters, g ∈ doubleCoset
      (D.torusPoints F[T;T⁻¹] fun i ↦ LaurentPolynomial.genericUnit F ^ (l : Fin t.rank → ℤ) i)
      (ιₚ⁺(F)).range (ιₚ⁺(F)).range :=
  (existsUnique_congr fun l : D.dominantCocharacters ↦
    D.map_toLaurentSeries_mem_doubleCoset_torusPoints_iff (l : Fin t.rank → ℤ)).mp
    (D.existsUnique_dominantCocharacters_mem_doubleCoset (O := F⟦X⟧) (K := F⸨X⸩)
      PowerSeries.irreducible_X (π := unitX)
      (by rw [_root_.LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X, val_unitX]) _)

variable (F) in
/-- **The Cartan decomposition of polynomial loops.** The dominant cocharacters are in bijection
with the double cosets of `𝒢(F[t])` in `𝒢(F[t, t⁻¹])`, where `l` corresponds to the double coset of
`t^l`. -/
noncomputable def dominantCocharactersEquivPolynomialDoubleCosetQuotient :
    D.dominantCocharacters ≃ DoubleCoset.Quotient
      ((ιₚ⁺(F)).range : Set (D.points F[T;T⁻¹])) ((ιₚ⁺(F)).range : Set (D.points F[T;T⁻¹])) :=
  .ofBijective
    (fun l ↦ DoubleCoset.mk _ _
      (D.torusPoints F[T;T⁻¹] fun i ↦ LaurentPolynomial.genericUnit F ^ (l : Fin t.rank → ℤ) i)) <|
    (Function.bijective_iff_existsUnique _).mpr fun q ↦ q.inductionOn fun g ↦
      (existsUnique_congr fun _ ↦ eq_comm.trans (doubleCosetMk_eq_mk_iff_mem _ _ _ _)).mpr
        (D.existsUnique_dominantCocharacters_mem_polynomialDoubleCoset g)

-- Not a `simp` lemma: the left-hand side is not in simp normal form, since `MonoidHom.coe_range`
-- rewrites the subgroups in its type.
/-- The bijection of the Cartan decomposition of polynomial loops sends `l` to the double coset of
`t^l`. -/
theorem dominantCocharactersEquivPolynomialDoubleCosetQuotient_apply (l : D.dominantCocharacters) :
    D.dominantCocharactersEquivPolynomialDoubleCosetQuotient F l =
      DoubleCoset.mk (ιₚ⁺(F)).range (ιₚ⁺(F)).range
        (D.torusPoints F[T;T⁻¹] fun i ↦
          LaurentPolynomial.genericUnit F ^ (l : Fin t.rank → ℤ) i) :=
  (rfl)

/-- The inverse of the bijection of the Cartan decomposition of polynomial loops sends the double
coset of `g` to the dominant cocharacter `l` with `g ∈ 𝒢(F[t]) t^l 𝒢(F[t])`. -/
theorem dominantCocharactersEquivPolynomialDoubleCosetQuotient_symm_mk_eq_iff
    {g : D.points F[T;T⁻¹]} {l : D.dominantCocharacters} :
    (D.dominantCocharactersEquivPolynomialDoubleCosetQuotient F).symm
        (DoubleCoset.mk (ιₚ⁺(F)).range (ιₚ⁺(F)).range g) = l ↔
      g ∈ doubleCoset
        (D.torusPoints F[T;T⁻¹] fun i ↦ LaurentPolynomial.genericUnit F ^ (l : Fin t.rank → ℤ) i)
        (ιₚ⁺(F)).range (ιₚ⁺(F)).range := by
  rw [Equiv.symm_apply_eq, dominantCocharactersEquivPolynomialDoubleCosetQuotient_apply,
    doubleCosetMk_eq_mk_iff_mem]

/-- **The polynomial and the formal Cartan decompositions are compatible**: the inclusion of
polynomial loops into formal loops sends the double coset of `t^l` to the double coset of `t^l`. -/
theorem quotientMap_dominantCocharactersEquivPolynomialDoubleCosetQuotient
    (l : D.dominantCocharacters) :
    quotientMap ιₚ(F) D.comap_range_map_laurentSeries.ge D.comap_range_map_laurentSeries.ge
        (D.dominantCocharactersEquivPolynomialDoubleCosetQuotient F l) =
      D.dominantCocharactersEquivDoubleCosetQuotient PowerSeries.irreducible_X (π := unitX)
        (by rw [_root_.LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X, val_unitX]) l := by
  rw [dominantCocharactersEquivPolynomialDoubleCosetQuotient_apply, quotientMap_apply_mk,
    dominantCocharactersEquivDoubleCosetQuotient_apply, map_torusPoints]
  refine congrArg _ (congrArg _ (funext fun i ↦ ?_))
  rw [map_zpow]
  exact congrArg (· ^ _) (Units.ext (by simp [LaurentPolynomial.genericUnit_val]))

/-- **Polynomial and formal loops over a field have the same double cosets**: the inclusion of
polynomial loops into formal loops induces a bijection
`𝒢(F[t]) \ 𝒢(F[t, t⁻¹]) / 𝒢(F[t]) ≃ 𝒢(F⟦t⟧) \ 𝒢(F⸨t⸩) / 𝒢(F⟦t⟧)`. -/
theorem quotientMap_toLaurentSeries_bijective :
    Function.Bijective (quotientMap ιₚ(F) D.comap_range_map_laurentSeries.ge
      D.comap_range_map_laurentSeries.ge) := by
  rw [← (D.dominantCocharactersEquivPolynomialDoubleCosetQuotient F).bijective.of_comp_iff]
  rw [funext (f := _ ∘ _) D.quotientMap_dominantCocharactersEquivPolynomialDoubleCosetQuotient]
  exact Equiv.bijective _

end Field

end TauCeti.DynkinType.ChevalleyDatum
