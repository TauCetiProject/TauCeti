/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.HighDegree
import TauCeti.AlgebraicGeometry.Noetherian

/-!
# Degree of a ratio of sections of a line bundle

The rational function obtained by dividing two sections of a line bundle on a regular proper
curve has degree at most the degree of the line bundle. The sections may have common zeros.
-/

public section

open CategoryTheory AlgebraicGeometry Order
open scoped IntermediateField

namespace TauCeti

universe u

namespace AlgebraicGeometry.InvertibleSheaf

attribute [local instance high] Scheme.functionFieldBaseAlgebra

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [IsProper (X ↘ Spec (.of k))]
  [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))]

/-- A quotient of global sections, given by a regular function on any nonempty open, induces
a rational function of degree at most the degree of the line bundle. -/
theorem finrank_adjoin_le_eulerDegree_of_smul_eq
    (hF : IsFunctionField k X.functionField)
    (L : InvertibleSheaf X) {s t : Γ(L.obj, ⊤)} (hs : s ≠ 0)
    {U : X.Opens} [Nonempty U] (r : Γ(X, U))
    (hr : r • L.obj.presheaf.map U.leTop.op s = L.obj.presheaf.map U.leTop.op t) :
    (Module.finrank k⟮X.germToFunctionField U r⟯ X.functionField : ℤ) ≤ L.eulerDegree k := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  have hex := (UniversallyClosed.eq_valuativeCriterion.le _ _ (X ↘ Spec (.of k)) inferInstance).1
  have hX := (isFunctionField_functionField_iff k).mp hF
  have hdim (x : X) : coheight x ≤ 1 := by
    exact_mod_cast (coheight_le_topologicalKrullDim x).trans hX.le
  have := finiteDimensional_cohomology_one_trivial_of_isProper k hX
  obtain ⟨D, ⟨e⟩⟩ := SchemeWeilDivisor.exists_nonempty_iso_sheaf hdim L
  let ψ := e.hom ≫ SchemeWeilDivisor.sheafι D
  let v (w : Γ(L.obj, ⊤)) := Scheme.rationalFunctionsEquiv ⊤ (ψ.app ⊤ w)
  have hv (w : Γ(L.obj, ⊤)) : v w ∈
      riemannRochSpace (SchemeWeilDivisor.equivFunctionFieldDivisor hex hdim D) := by
    simpa only [SchemeWeilDivisor.coe_globalSectionsEquivRiemannRochSpace_apply,
      Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, v, ψ] using
      (SchemeWeilDivisor.globalSectionsEquivRiemannRochSpace hex hdim D (e.hom.app ⊤ w)).property
  have hvs : v s ≠ 0 := by
    intro hz
    apply hs
    apply (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).1
    apply SchemeWeilDivisor.sheafι_app_injective D ⊤
    apply (Scheme.rationalFunctionsEquiv ⊤).injective
    simpa only [v, ψ, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, map_zero] using hz
  have hnat (w : Γ(L.obj, ⊤)) : Scheme.rationalFunctionsEquiv U
      (ψ.app U (L.obj.presheaf.map U.leTop.op w)) = v w := by
    rw [Scheme.Modules.Hom.naturality_apply, Scheme.rationalFunctionsEquiv_map]
  have heq : X.germToFunctionField U r * v s = v t := by
    rw [← hnat s, ← hnat t, ← Scheme.Modules.Hom.rationalFunctionsEquiv_app_smul, hr]
  rw [(eq_div_iff hvs).mpr heq]
  have hdegree : Divisor.degree (SchemeWeilDivisor.equivFunctionFieldDivisor hex hdim D) =
      L.eulerDegree k := by
    rw [SchemeWeilDivisor.degree_equivFunctionFieldDivisor hex hdim, ← eulerDegree_eq_relativeDegree
      k hdim e]
  exact (Divisor.finrank_adjoin_div_le_degree hF (hv t) (hv s) hvs).trans_eq hdegree

end AlgebraicGeometry.InvertibleSheaf

end TauCeti
