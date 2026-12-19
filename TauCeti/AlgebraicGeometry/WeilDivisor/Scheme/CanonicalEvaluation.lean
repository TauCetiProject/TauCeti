/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.ResidueSequence.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.SerreDuality
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence.FiniteDimensional
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.PointSeparation

/-!
# Canonical divisor evaluation at a rational point

On a proper regular integral curve of positive genus, the global sections of a canonical
divisor sheaf surject onto its fibre at every rational point. By Serre duality, the dimensions
of `H¹(𝒪(K - p))` and `H¹(𝒪(K))` are the dimensions of `H⁰(𝒪(p))` and `H⁰(𝒪)`, respectively.
Both are one, so the surjection between the first cohomology groups is also injective.
The long exact sequence then gives the surjectivity of the evaluation map.

## References

* J. S. Milne, *Jacobian Varieties*, Proposition 2.3.
-/

public section

open CategoryTheory AlgebraicGeometry Order
open Module (finrank)

namespace TauCeti.AlgebraicGeometry.SchemeWeilDivisor

universe u

noncomputable section

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsIntegral X] [IsNoetherian X] [IsProper (X ↘ Spec (.of k))] [X.IsSeparated]
  [∀ p : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (p : X))]
  (hdim : ∀ x : X, coheight x ≤ 1) (hF : IsFunctionField k X.functionField)
  (hk : IsIntegrallyClosedIn k X.functionField)
  (hex : ValuativeCriterion.Existence (X ↘ Spec (.of k)))
  {K : SchemeWeilDivisor X}
  (hK : (Place.orderSystem hF).divisorClass (equivFunctionFieldDivisor hex hdim K) =
    canonicalClass hF hk)

include hF hk hdim hex hK in
/-- The first cohomology dimensions of the canonical divisor sheaf and its twist by the
negative of a rational point agree on a positive-genus curve. -/
private theorem finrank_cohomology_one_sheaf_canonical_sub_ofPoint
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
    {p : CodimensionOnePoint X} (hp : (X ↘ Spec (.of k)).residueDegree p = 1)
    (hgenus : 0 < X.genus k) :
    finrank k (Scheme.Modules.Cohomology (sheaf (K - WeilDivisor.ofPoint p)) 1) =
      finrank k (Scheme.Modules.Cohomology (sheaf K) 1) := by
  have : Fact (∀ x : X, coheight x ≤ 1) := ⟨hdim⟩
  have hdual := finrank_cohomology_one_sheaf_eq_finrank_cohomology_zero_sheaf_sub
    hex hdim hF hk hK
  calc
    finrank k (Scheme.Modules.Cohomology (sheaf (K - WeilDivisor.ofPoint p)) 1) =
        finrank k (Scheme.Modules.Cohomology (sheaf (WeilDivisor.ofPoint p)) 0) := by
      rw [hdual, sub_sub_cancel]
    _ = 1 := finrank_cohomology_zero_sheaf_ofPoint_eq_one_of_genus_pos k hp hgenus
    _ = finrank k (Scheme.Modules.Cohomology (sheaf (0 : SchemeWeilDivisor X)) 0) :=
      (finrank_cohomology_zero_sheaf_zero_eq_one hex hdim hF hk).symm
    _ = finrank k (Scheme.Modules.Cohomology (sheaf K) 1) := by
      rw [hdual, sub_self]

include hF hk hdim hex hK in
/-- The global sections of the canonical divisor sheaf surject onto the residue skyscraper at a
rational point of a positive-genus curve, in any trivialization given by a local multiplier. -/
theorem surjective_toSkyscraperResidueField_app_top_of_canonical
    [FiniteDimensional k (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)]
    {p : CodimensionOnePoint X} (hp : (X ↘ Spec (.of k)).residueDegree p = 1)
    (hgenus : 0 < X.genus k) {g : X.functionFieldˣ}
    (hg : X.ord (g : X.functionField) p = WeilDivisor.coeff (K - WeilDivisor.ofPoint p) p + 1) :
    Function.Surjective ((toSkyscraperResidueField g hg).app ⊤) := by
  let S := residueShortComplex g hg
  have hS : S.ShortExact := residueShortComplex_shortExact
    (isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one hdim p.property) hg
  have hX₁ : S.X₁ = sheaf (K - WeilDivisor.ofPoint p) := residueShortComplex_X₁ hg
  have hX₂ : S.X₂ = sheaf K := (residueShortComplex_X₂ hg).trans
    (congrArg sheaf (sub_add_cancel K (WeilDivisor.ofPoint p)))
  have hX₃ : S.X₃ = Scheme.skyscraperResidueField (p : X) := residueShortComplex_X₃ hg
  have : FiniteDimensional k (Scheme.Modules.Cohomology S.X₁ 1) := by
    rw [hX₁]
    exact finiteDimensional_cohomology_one_sheaf_of_isFunctionField hex hdim hF _
  have : Subsingleton (Scheme.Modules.Cohomology S.X₃ 1) := by
    rw [hX₃]
    infer_instance
  have hf : Function.Exact (Scheme.Modules.cohomologyMapBaseLinear k X S.f 1)
      (Scheme.Modules.cohomologyMapBaseLinear k X S.g 1) := by
    simpa only [Scheme.Modules.coe_cohomologyMapBaseLinear] using
      Scheme.Modules.exact_cohomologyMap_cohomologyMap hS 1
  have hsections := Scheme.Modules.sections_surjective_of_finrank_cohomology_one_eq k hS
    (by
      rw [hX₁, hX₂]
      exact finrank_cohomology_one_sheaf_canonical_sub_ofPoint hdim hF hk hex hK hp hgenus)
    ((LinearMap.surjective_iff_eq_zero_of_exact hf).mpr (Subsingleton.elim _ _))
  exact (congrArg (fun C : ShortComplex X.Modules ↦ Function.Surjective (C.g.app ⊤))
    (residueShortComplex_def hg)).mp hsections

end

end TauCeti.AlgebraicGeometry.SchemeWeilDivisor
