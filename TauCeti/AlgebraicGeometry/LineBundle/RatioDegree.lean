/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.HighDegree
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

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

/-- The ratio of two elements of the same Riemann–Roch space has degree at most the degree of
the divisor when the denominator is nonzero. -/
theorem Divisor.finrank_adjoin_div_le_degree {k F : Type*} [Field k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {D : Divisor k F} {a b : F} (ha : a ∈ riemannRochSpace D)
    (hb : b ∈ riemannRochSpace D) (hb₀ : b ≠ 0) :
    (Module.finrank k⟮a / b⟯ F : ℤ) ≤ D.degree := by
  let v := Units.mk0 b hb₀
  have he := (mem_riemannRochSpace_units_iff hF (z := v)).mp hb
  have hm := mul_mem_riemannRochSpace_sub_principal hF v⁻¹ ha
  have hmem : a / b ∈ riemannRochSpace (Divisor.principal hF v + D) := by
    simpa only [Divisor.principal_inv, sub_neg_eq_add, add_comm D, Units.val_inv_eq_inv_val,
      Units.val_mk0, div_eq_inv_mul, v] using hm
  simpa only [Divisor.degree_add, Divisor.degree_principal, zero_add] using
    Divisor.finrank_adjoin_le_degree_of_mem_riemannRochSpace hF he hmem

namespace AlgebraicGeometry.InvertibleSheaf

attribute [local instance high] Scheme.functionFieldBaseAlgebra

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [IsProper (X ↘ Spec (.of k))]
  [∀ x : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (x : X))]

/-- A quotient of global sections, given by a regular function on any nonempty open, induces
a rational function of degree at most the degree of the line bundle. -/
theorem finrank_adjoin_le_eulerDegree_of_smul_eq
    (hdim : ∀ x : X, coheight x ≤ 1) (hF : IsFunctionField k X.functionField)
    (L : InvertibleSheaf X) {s t : Γ(L.obj, ⊤)} (hs : s ≠ 0)
    {U : X.Opens} [Nonempty U] (r : Γ(X, U))
    (hr : r • L.obj.presheaf.map U.leTop.op s = L.obj.presheaf.map U.leTop.op t) :
    (Module.finrank k⟮X.germToFunctionField U r⟯ X.functionField : ℤ) ≤ L.eulerDegree k := by
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have := Scheme.IsSeparated.of_isSeparated (X ↘ Spec (.of k))
  have hex := (UniversallyClosed.eq_valuativeCriterion.le _ _ (X ↘ Spec (.of k)) inferInstance).1
  have := finiteDimensional_cohomology_one_trivial_of_isProper k
    ((isFunctionField_functionField_iff k).mp hF)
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
    have hn : ψ.app U (L.obj.presheaf.map U.leTop.op w) =
        (Scheme.rationalFunctions X).presheaf.map U.leTop.op (ψ.app ⊤ w) :=
      ψ.mapPresheaf.naturality_apply U.leTop.op w
    rw [hn, Scheme.rationalFunctionsEquiv_map]
  have heq : X.germToFunctionField U r * v s = v t := by
    have hh := congrArg (fun w ↦ Scheme.rationalFunctionsEquiv U (ψ.app U w)) hr
    simpa only [Scheme.Modules.Hom.app_smul, map_smul, hnat,
      Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hh
  rw [(eq_div_iff hvs).mpr heq]
  have hdegree : Divisor.degree (SchemeWeilDivisor.equivFunctionFieldDivisor hex hdim D) =
      L.eulerDegree k := by
    rw [SchemeWeilDivisor.degree_equivFunctionFieldDivisor hex hdim, ← eulerDegree_eq_relativeDegree
      k hdim e]
  exact (Divisor.finrank_adjoin_div_le_degree hF (hv t) (hv s) hvs).trans_eq hdegree

end AlgebraicGeometry.InvertibleSheaf

end TauCeti
