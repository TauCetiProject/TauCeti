/-
Copyright (c) 2027 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Colon
public import TauCeti.AlgebraicGeometry.Blowup.Derivative
import TauCeti.AlgebraicGeometry.IdealSheaf.Regular.Stalk
public import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.RegularCenter
public import TauCeti.AlgebraicGeometry.IdealSheaf.MaximalContact
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier
import TauCeti.AlgebraicGeometry.IdealSheaf.Reduced

/-!
# Persistence of a maximal-contact hypersurface

On a smooth scheme over a field of characteristic zero, the strict transform of a
maximal-contact divisor remains of maximal contact relative to the controlled transform
under an admissible blowup along a smooth center in the cosupport at mark `n + 1`.

## References

* E. Bierstone and P. D. Milman, *Canonical desingularization in characteristic zero by
  blowing up the maximum strata of a local invariant*, Invent. Math. 128 (1997),
  Proposition 4.12 and Remarks 4.13.
* J. Kollár, *Lectures on Resolution of Singularities*, Annals of Math. Studies 166,
  §§3.8–3.9.
-/

public section

open CategoryTheory Function TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
  [X.Over (Spec (.of k))] [Smooth (X ↘ Spec (.of k))]

/-- Over a field of characteristic zero, the strict transform of a maximal-contact divisor
on a smooth scheme remains of maximal contact relative to the controlled transform after
blowing up a smooth center contained in the cosupport at mark `n + 1`. -/
theorem IsMaximalContact.isMaximalContact_ker_blowupMap {H I : X.IdealSheafData} {n : ℕ}
    (hH : H.IsMaximalContact k I n) (P : X.IdealSheafData)
    [Smooth (P.subschemeι ≫ X ↘ Spec (.of k))]
    (hP : (P.support : Set X) ⊆ I.cosupport (n + 1)) :
    letI : P.blowup.Over (Spec (.of k)) := ⟨P.blowupToBase ≫ X ↘ Spec (.of k)⟩
    letI : Smooth (P.blowup ↘ Spec (.of k)) :=
      P.smooth_blowupToBase_comp_of_smooth_subscheme (X ↘ Spec (.of k))
    ((P.blowupMap H.subschemeι).ker).IsMaximalContact k (P.blowupTransform I (n + 1)) n := by
  let f := X ↘ Spec (.of k)
  let : P.blowup.Over (Spec (.of k)) := ⟨P.blowupToBase ≫ f⟩
  let : P.blowupToBase.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : Smooth (P.blowup ↘ Spec (.of k)) := P.smooth_blowupToBase_comp_of_smooth_subscheme f
  have : Smooth (H.subschemeι ≫ f) := hH.smooth_subschemeι_comp
  have : IsReduced P.subscheme := (P.subschemeι ≫ f).isReduced_of_smooth
  have hsupport : P.support ≤ H.support := hP.trans (hH.cosupport_subset_support k)
  have hDP : H ≤ P := by
    rw [← P.vanishingIdeal_support_of_isReduced]
    exact le_support_iff_le_vanishingIdeal.mp hsupport
  have hfactor := IsEffectiveCartier.comap_blowupToBase_eq_mul_ker_blowupMap_of_smooth
    f P H hH.isEffectiveCartier hDP
  have hdiv := le_pow_of_support_subset_cosupport f P I (n + 1) hP
  have htr := comap_blowupToBase_eq_pow_mul_blowupTransform hdiv
  refine ⟨hH.isEffectiveCartier.of_comap_blowupToBase_eq_pow_mul (m := 1) (by rwa [pow_one]),
    P.smooth_ker_blowupMap_of_smooth_subscheme f H hDP, ?_⟩
  exact P.le_iterate_derivativeIdeal_of_comap_le_exceptional_mul I H _ _ n htr.le hfactor.ge
    hH.le_iterate_derivativeIdeal


end AlgebraicGeometry.Scheme.IdealSheafData
