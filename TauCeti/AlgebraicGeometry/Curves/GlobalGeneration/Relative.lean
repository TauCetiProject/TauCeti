/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Relative
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Finiteness
import TauCeti.AlgebraicGeometry.Curves.GlobalGeneration.Family
import TauCeti.AlgebraicGeometry.LineBundle.BaseChange
import TauCeti.AlgebraicGeometry.Scheme.SpecOver

/-!
# Relative global generation on a fixed curve

A line bundle on a constant family of smooth proper geometrically connected curves over a
locally Noetherian scheme is relatively globally generated if its fibre degree is at least
twice the genus at the closed points of each affine open of the base (the maximal ideals of its
ring of sections). The separate theorem
`IsRelativelyGloballyGenerated.epi_counit` in `LineBundle.GlobalGeneration.Evaluation` then
gives the evaluation epimorphism.
-/

public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {k : Type u} [Field k] {C S X : Scheme.{u}}
  [C.Over (Spec (.of k))] [S.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [GeometricallyConnected (C ↘ Spec (.of k))] [IsLocallyNoetherian S]
  {g : X ⟶ C} {f : X ⟶ S}

private theorem isGloballyGenerated_restrict_of_curve_baseChange
    (L : InvertibleSheaf X) (H : IsPullback g f (C ↘ Spec (.of k)) (S ↘ Spec (.of k)))
    {U : S.Opens} (hU : IsAffineOpen U)
    (hL : ∀ p : PrimeSpectrum Γ(S, U), p.asIdeal.IsMaximal →
      let s := hU.fromSpec p
      letI := f.fiberOverSpecResidueField s
      2 * (C.genus k : ℤ) ≤ ((pullback (f.fiberι s)).obj L).eulerDegree (S.residueField s)) :
    ((pullback (f ⁻¹ᵁ U).ι).obj L).IsGloballyGenerated := by
  let R := Γ(S, U)
  let := (S ↘ Spec (.of k)).sectionsAlgebra U
  let := f.preimageOverAffineOpen hU
  let W := (f ⁻¹ᵁ U).toScheme
  let A := (pullback (f ⁻¹ᵁ U).ι).obj L
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : IsProper f := MorphismProperty.of_isPullback H inferInstance
  have H' : IsPullback (f ⁻¹ᵁ U).ι (W ↘ Spec (.of R)) f hU.fromSpec := by
    rw [f.preimageOverAffineOpen_over hU]
    exact hU.isPullback_morphismRestrict_isoSpec f
  have : IsProper (W ↘ Spec (.of R)) := MorphismProperty.of_isPullback H' inferInstance
  have hconst : IsPullback ((f ⁻¹ᵁ U).ι ≫ g) (W ↘ Spec (.of R)) (C ↘ Spec (.of k))
      (Spec.algebraMap k R) := by
    have h := H'.paste_horiz H
    rw [Scheme.Hom.fromSpec_toSpec _ hU] at h
    exact h
  apply A.isGloballyGenerated_of_curve_baseChange hconst
  intro p hp
  have hdegree := (A.eulerDegree_fiber_eq_eulerDegree_residueFiber p).symm.trans
    (H'.eulerDegree_fiber_pullback L p)
  rw [hdegree]
  simpa only [Scheme.genus_def] using hL p hp

/-- On the base change of a smooth proper geometrically connected curve to a locally
Noetherian scheme, a line bundle is relatively globally generated if its residue fibre degree
at each closed point of every affine open of the base is at least twice the genus of the curve. -/
theorem isRelativelyGloballyGenerated_of_curve_baseChange
    (L : InvertibleSheaf X) (H : IsPullback g f (C ↘ Spec (.of k)) (S ↘ Spec (.of k)))
    (hL : ∀ (U : S.Opens) (hU : IsAffineOpen U) (p : PrimeSpectrum Γ(S, U)),
      p.asIdeal.IsMaximal →
      let s := hU.fromSpec p
      letI := f.fiberOverSpecResidueField s
      2 * (C.genus k : ℤ) ≤ ((pullback (f.fiberι s)).obj L).eulerDegree (S.residueField s)) :
    (LineBundleClass.mk L).IsRelativelyGloballyGenerated f := by
  constructor
  intro U hU
  rw [LineBundleClass.pullback_mk, LineBundleClass.isGloballyGenerated_mk_iff]
  exact L.isGloballyGenerated_restrict_of_curve_baseChange H hU (hL U hU)

end TauCeti.AlgebraicGeometry.InvertibleSheaf
