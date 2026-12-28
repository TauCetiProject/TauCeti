/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Padic.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.PadicInt

/-!
# The topology of the pre-adic space of the p-adic integers

`Spa(ℤ_p, ℤ_p)` is a two-point Sierpiński space with open generic point.
`TauCeti.PreAdicSpace.isOpen_spaPadicInt_iff` lists its three opens. This space is the target
of the comparison map from the underlying space of the v-sheaf `Spd ℤ_p`. It is not analytic,
so Proposition 18.2.2 below does not apply directly.

## References

* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics
  Studies 207 (2020), Lecture 18, §18.2, Proposition 18.2.2, p. 162.
* `TauCeti.ValuationSpectrum.spa_padicInt` and
  `TauCeti.IsDiscreteValuationRing.isOpen_iff_of_eq_pair`.
-/

public section

namespace TauCeti.PreAdicSpace

open Huber ValuationSpectrum

variable (p : ℕ) [Fact p.Prime]

/-- The generic point of `Spa(ℤ_p, ℤ_p)` comes from the adic valuation. -/
noncomputable def spaPadicIntGenericPoint : spaPadicInt p :=
  ⟨ofValuation (_root_.IsDiscreteValuationRing.maximalIdeal ℤ_[p]).intValuation,
    by rw [spa_padicInt]; simp⟩

/-- The closed point of `Spa(ℤ_p, ℤ_p)` comes from the trivial valuation at the maximal ideal. -/
noncomputable def spaPadicIntClosedPoint : spaPadicInt p :=
  ⟨trivialSection (⊤ : PrimeSpectrum ℤ_[p]), by rw [spa_padicInt]; simp⟩

/-- The valuation of the generic point is the adic valuation. -/
@[simp]
theorem spaPadicIntGenericPoint_val :
    ((spaPadicIntGenericPoint p).val : Spv ℤ_[p]) =
      ofValuation (_root_.IsDiscreteValuationRing.maximalIdeal ℤ_[p]).intValuation := (rfl)

/-- The valuation of the closed point is the trivial valuation at the maximal ideal. -/
@[simp]
theorem spaPadicIntClosedPoint_val :
    ((spaPadicIntClosedPoint p).val : Spv ℤ_[p]) =
      trivialSection (⊤ : PrimeSpectrum ℤ_[p]) := (rfl)

/-- Every point of `Spa(ℤ_p, ℤ_p)` is either its generic point or its closed point. -/
theorem eq_spaPadicIntGenericPoint_or_eq_spaPadicIntClosedPoint (x : spaPadicInt p) :
    x = spaPadicIntGenericPoint p ∨ x = spaPadicIntClosedPoint p := by
  have hx := (Set.ext_iff.mp (spa_padicInt (powerBoundedSubring ℤ_[p])) x.val).mp x.property
  exact (Set.mem_insert_iff.mp hx).imp Subtype.ext
    (fun h ↦ Subtype.ext (Set.mem_singleton_iff.mp h))

/-- The generic point specializes to the closed point. -/
theorem spaPadicIntGenericPoint_specializes_spaPadicIntClosedPoint :
    spaPadicIntGenericPoint p ⤳ spaPadicIntClosedPoint p :=
  (subtype_specializes_iff _ _).mpr
    IsDiscreteValuationRing.ofValuation_intValuation_specializes_trivialSection_top

/-- The closed point does not specialize to the generic point. -/
theorem not_spaPadicIntClosedPoint_specializes_spaPadicIntGenericPoint :
    ¬ spaPadicIntClosedPoint p ⤳ spaPadicIntGenericPoint p :=
  fun h ↦ IsDiscreteValuationRing.not_trivialSection_top_specializes_ofValuation_intValuation
    ((subtype_specializes_iff _ _).mp h)

/-- The only nonempty proper open of `Spa(ℤ_p, ℤ_p)` is the singleton of its generic point. -/
theorem isOpen_spaPadicInt_iff (U : Set (spaPadicInt p)) :
    IsOpen U ↔ U = ∅ ∨ U = {spaPadicIntGenericPoint p} ∨ U = Set.univ :=
  IsDiscreteValuationRing.isOpen_iff_of_eq_pair (spa_padicInt (powerBoundedSubring ℤ_[p])) U

end TauCeti.PreAdicSpace
