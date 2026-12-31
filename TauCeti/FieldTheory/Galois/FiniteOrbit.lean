/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Invariant.Defs

import TauCeti.FieldTheory.Galois.IsGaloisGroup
import TauCeti.GroupTheory.GroupAction.Orbit.Finset
import TauCeti.RingTheory.IntegralClosure.Action.Basic
import TauCeti.RingTheory.Invariant.Basic

/-!
# Artin's theorem for actions with finite orbits

Let a group `G` act by automorphisms on a field `L`. Suppose the image of a field `K` in `L`
contains every fixed element. If every orbit is finite, then `L / K` is Galois. The image of `K`
may strictly contain the fixed field. The product of `X - y` over an orbit lifts to `K[X]`,
so the minimal polynomial of an element maps to a divisor of this separable, split product.

If the action also fixes the image of `K` pointwise, algebraicity implies finiteness of all
orbits. In this case `TauCeti.RingTheory.Invariant.Minpoly` identifies the mapped minimal
polynomial with the orbit product. Neither finiteness of `G` nor faithfulness is required.

## Main results

* `TauCeti.Algebra.IsInvariant.isGalois_of_finite_orbit`: if the base field contains the fixed
  elements and all orbits are finite, the extension is Galois.
* `TauCeti.Algebra.IsInvariant.isGalois_of_isAlgebraic`: an algebraic extension is Galois if
  the base field is the field of invariants.
* `IntermediateField.isGalois_fixedField_of_isAlgebraic`: if `M` is algebraic over `M^U` (in
  particular whenever `M / K` is algebraic), then `M / M^U` is Galois.

## References

* [S. Lang, *Algebra*][serge_lang_algebra], Chapter VI, §1, Theorem 1.8 (Artin's theorem), whose
  proof bounds degrees by orbit polynomials.
-/

public section

open Polynomial MulAction

namespace TauCeti.Algebra.IsInvariant

variable (K : Type*) {L : Type*} (G : Type*) [Field K] [Field L] [Algebra K L] [Group G]
  [MulSemiringAction G L] [Algebra.IsInvariant K L G]

variable {G} in
/-- **Artin's theorem for finite orbits**. If all orbits are finite, the extension is Galois
over any base field containing the fixed elements. -/
theorem isGalois_of_finite_orbit (h : ∀ x : L, (orbit G x).Finite) : IsGalois K L := by
  classical
  have hdvd (x : L) : (minpoly K x).map (algebraMap K L) ∣
      ∏ y ∈ (h x).toFinset, (X - C y) := by
    obtain ⟨q, hq, -, hroot⟩ :=
      exists_monic_map_eq_prod_of_forall_smul_eq K (h x).toFinset (h x).smul_orbit_toFinset
    rw [← hq]
    have hqx := hroot x ((h x).mem_toFinset.mpr (mem_orbit_self x))
    exact Polynomial.map_dvd _ (minpoly.dvd K x hqx)
  have hsep : Algebra.IsSeparable K L := by
    refine ⟨fun x ↦ ?_⟩
    rw [IsSeparable, ← separable_map (algebraMap K L)]
    refine Separable.of_dvd ?_ (hdvd x)
    exact (separable_prod_X_sub_C_iff' (f := id)).mpr Function.injective_id.injOn
  refine { to_isSeparable := hsep, to_normal := ?_ }
  refine { isAlgebraic := Algebra.IsAlgebraic.isAlgebraic, splits' := fun x ↦ ?_ }
  exact Splits.of_dvd (Splits.prod fun y _ ↦ Splits.X_sub_C y)
    (monic_prod_X_sub_C id (h x).toFinset).ne_zero (hdvd x)

include G in
/-- **Infinite Artin's theorem**. A field algebraic over the field of invariants of a group
action is Galois over it. -/
theorem isGalois_of_isAlgebraic [SMulCommClass G K L] [Algebra.IsAlgebraic K L] : IsGalois K L :=
  isGalois_of_finite_orbit K (G := G) fun x ↦
    (Algebra.IsIntegral.isIntegral (R := K) x).finite_orbit G

end TauCeti.Algebra.IsInvariant

namespace IntermediateField

variable {K M : Type*} [Field K] [Field M] [Algebra K M]

variable (U : Subgroup (M ≃ₐ[K] M)) in
/-- **Infinite Artin's theorem**: if `M` is algebraic over the fixed field `M^U` of a subgroup `U`
of `Aut_K(M)` (in particular whenever `M / K` is algebraic), then `M / M^U` is Galois. Every
element of `M` is integral over `M^U`, so its `U`-orbit is finite and its minimal polynomial over
`M^U` splits as the separable product of `X - y` over that orbit. -/
instance (priority := low) isGalois_fixedField_of_isAlgebraic
    [Algebra.IsAlgebraic (fixedField U) M] : IsGalois (fixedField U) M :=
  TauCeti.Algebra.IsInvariant.isGalois_of_isAlgebraic _ U

end IntermediateField
