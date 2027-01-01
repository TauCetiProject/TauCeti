/-
Copyright (c) 2027 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Derivative.Admissible
public import TauCeti.AlgebraicGeometry.Blowup.StrictTransform.RegularCenter
public import TauCeti.AlgebraicGeometry.IdealSheaf.MaximalContact
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Blowup.EffectiveCartier

/-!
# Persistence of a maximal-contact hypersurface

A smooth effective Cartier divisor with equation in the maximal-contact ideal stays of
maximal contact under an admissible blowup, and under smooth pullback. In particular its
strict transform contains the transformed cosupport.

See Bierstone and Milman, *Canonical desingularization in characteristic zero by blowing
up the maximum strata of a local invariant*, Invent. Math. 128 (1997), Proposition 4.12.
-/

public section

open CategoryTheory Function TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable (k : Type u) [Field k] [CharZero k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Smooth (X ↘ Spec (.of k))]

/-- At mark `n + 1`, a maximal-contact divisor is a smooth effective Cartier divisor with
ideal contained in the `n`th derivative ideal. -/
structure IsMaximalContact (H I : X.IdealSheafData) (n : ℕ) : Prop where
  isEffectiveCartier : H.IsEffectiveCartier
  smooth_subschemeι_comp : Smooth (H.subschemeι ≫ X ↘ Spec (.of k))
  le_iterate_derivativeIdeal : H ≤ (derivativeIdeal k)^[n] I

omit [CharZero k] [X.Over (Spec (.of k))] [Smooth (X ↘ Spec (.of k))] in
/-- The maximal-contact predicate depends only on the structure morphism to the field. -/
theorem isMaximalContact_iff_of_eq {f g : X ⟶ Spec (.of k)} (h : f = g)
    (hf : Smooth f) (hg : Smooth g) (H I : X.IdealSheafData) (n : ℕ) :
    @IsMaximalContact k _ X ⟨f⟩ hf H I n ↔ @IsMaximalContact k _ X ⟨g⟩ hg H I n := by
  subst g
  rfl

/-- A maximal-contact divisor contains the marked cosupport. -/
theorem IsMaximalContact.cosupport_subset_support {H I : X.IdealSheafData} {n : ℕ}
    (hH : H.IsMaximalContact k I n) : I.cosupport (n + 1) ⊆ H.support := by
  rw [I.cosupport_succ_eq_support_iterate_derivativeIdeal (K := k) n]
  exact support_antitone hH.le_iterate_derivativeIdeal

/-- The strict transform of a maximal-contact divisor remains of maximal contact after
an admissible blowup. -/
theorem IsMaximalContact.blowupTransform {H I : X.IdealSheafData} {n : ℕ}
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
  have hDP := P.le_center_of_cosupport_succ I H n hH.le_iterate_derivativeIdeal hP
  have hfactor := IsEffectiveCartier.comap_blowupToBase_eq_mul_ker_blowupMap_of_smooth
    f P H hH.isEffectiveCartier hDP
  have hdiv := le_pow_of_support_subset_cosupport f P I (n + 1) hP
  have htr := comap_blowupToBase_eq_pow_mul_blowupTransform hdiv
  refine ⟨hH.isEffectiveCartier.of_comap_blowupToBase_eq_pow_mul (m := 1) (by rwa [pow_one]),
    P.smooth_ker_blowupMap_of_smooth_subscheme f H hDP, ?_⟩
  exact P.le_iterate_derivativeIdeal_of_comap_eq_exceptional_mul I H _ _ n htr hfactor
    hH.le_iterate_derivativeIdeal

variable [Y.Over (Spec (.of k))] [Smooth (Y ↘ Spec (.of k))]

omit [CharZero k] in
/-- Maximal contact is preserved by smooth pullback, including the affine-line projection. -/
theorem IsMaximalContact.comap_of_smooth {H I : X.IdealSheafData} {n : ℕ}
    (hH : H.IsMaximalContact k I n) (g : Y ⟶ X) [g.IsOver (Spec (.of k))] [Smooth g] :
    (H.comap g).IsMaximalContact k (I.comap g) n := by
  let p := subschemeMap (H.comap g) H g (H.le_map_comap g)
  have : Smooth p := MorphismProperty.of_isPullback (H.isPullback_comap_subschemeι g) inferInstance
  have : Smooth (H.subschemeι ≫ (X ↘ Spec (.of k))) := hH.smooth_subschemeι_comp
  have hp : Smooth (p ≫ H.subschemeι ≫ X ↘ Spec (.of k)) := inferInstance
  have hg := (inferInstance : g.IsOver (Spec (.of k))).comp_over
  have hcomp : p ≫ H.subschemeι ≫ X ↘ Spec (.of k) =
      (H.comap g).subschemeι ≫ Y ↘ Spec (.of k) := by
    simp only [p, subschemeMap_subschemeι_assoc, hg]
  rw [hcomp] at hp
  refine ⟨hH.isEffectiveCartier.comap g, hp, ?_⟩
  rw [iterate_derivativeIdeal_comap]
  exact comap_mono g hH.le_iterate_derivativeIdeal

end AlgebraicGeometry.Scheme.IdealSheafData
