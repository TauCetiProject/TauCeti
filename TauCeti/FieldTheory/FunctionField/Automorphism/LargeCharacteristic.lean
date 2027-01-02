/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.GeometricDegree
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import TauCeti.FieldTheory.FunctionField.Automorphism.AlgebraicallyClosed
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Automorphism
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic

/-!
# Finiteness of automorphism groups when the geometric genus is at least two

Let `F / k` be a function field with exact constants over an arbitrary field `k`, let `K` be an
algebraically closed algebraic extension of `k` and let `F' = F · K`. If `F' / K` has genus
`g' ≥ 2`, then `F` has finitely many `k`-automorphisms. Over a perfect field `k` the genus does not
change under the separable extension `K / k`, so a function field with exact constants and genus
`g ≥ 2` over a perfect field has finitely many `k`-automorphisms, in every characteristic. In
particular this holds for function fields with exact constants over every field of characteristic
zero.

Over the algebraically closed `K`, Rosenlicht's theorem applies to `F' / K`
(`TauCeti.finite_algEquiv_of_two_le_genus_of_isAlgClosed`), and the injective extension
homomorphism `Aut(F / k) → Aut(F' / K)` (`AlgEquiv.constantExtensionHom`) carries finiteness down
to `F`. Over imperfect fields the genus can drop under extension of constants; the case
`g' = 1` is `TauCeti.finite_algEquiv_of_two_le_genus_of_genus_constantCompositum_eq_one`.

## Main results

* `TauCeti.finite_algEquiv_of_two_le_genus_constantCompositum`: finiteness over an arbitrary field
  `k` when `F · K` has genus `g' ≥ 2`.
* `TauCeti.finite_algEquiv_of_two_le_genus`: finiteness over a perfect field in genus at least two.
* `TauCeti.finite_algEquiv_of_two_le_genus_of_charZero`: **a function field with exact constants
  and genus at least two over a field of characteristic zero has finitely many automorphisms.**

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §3, p. 5, for the extension of automorphisms to `F · K`.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Theorem 3.6.3, for the genus under separable constant field extensions.
-/

public section

namespace TauCeti

section ConstantCompositum

variable {k K F F' : Type*} [Field k] [Field K] [Field F] [Field F']
  [Algebra k K] [Algebra k F] [Algebra k F'] [Algebra K F'] [Algebra F F']
  [IsScalarTower k K F'] [IsScalarTower k F F'] [Algebra.IsAlgebraic k K] [IsAlgClosed K]

/-- **Finiteness of the automorphism group when the geometric genus is at least two.** Let `F / k`
be a function field with exact constants over an arbitrary field `k`, and let `F' = F · K` for an
algebraically closed algebraic extension `K / k`. If `F' / K` has genus `g' ≥ 2`, then `F` has
finitely many `k`-automorphisms. -/
theorem finite_algEquiv_of_two_le_genus_constantCompositum
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hc : constantCompositum F K F' = ⊤)
    (hg : 2 ≤ genus K F') : Finite (F ≃ₐ[k] F) := by
  have : Finite (F' ≃ₐ[K] F') :=
    finite_algEquiv_of_two_le_genus_of_isAlgClosed (hF.of_constantCompositum_eq_top hc) hg
  exact finite_algEquiv_of_constantCompositum_eq_top hex hc

end ConstantCompositum

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- **Finiteness of the automorphism group in genus at least two over a perfect field.** A function
field `F / k` with exact constants and genus `g ≥ 2` over a perfect field `k` has finitely many
`k`-automorphisms, in every characteristic. -/
theorem finite_algEquiv_of_two_le_genus [PerfectField k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F) : Finite (F ≃ₐ[k] F) := by
  -- the compositum `F' = F · K` of `F` with the algebraic closure `K` of `k` inside that of `F`
  let Ω := AlgebraicClosure F
  let K := algebraicClosure k Ω
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  let F' := constantCompositum F K Ω
  let := constantCompositumAlgebra F K Ω
  have := isScalarTower_constantCompositum F K Ω
  have := isScalarTower_base_constantCompositum k F K Ω
  have hc : constantCompositum F K F' = ⊤ := (constantCompositum_eq_top_iff F K Ω F').2 rfl
  -- `K / k` is separable, so `F' / K` keeps the genus `g`
  have hg' : genus K F' = genus k F := genus_eq_genus_of_constantCompositum_eq_top hF hex hc
  exact finite_algEquiv_of_two_le_genus_constantCompositum hF hex hc (hg'.symm ▸ hg)

/-- **A function field with exact constants and genus at least two over a field of characteristic
zero has finitely many automorphisms.** No condition on `k` beyond characteristic zero is needed:
`k` may be a number field, `ℝ`, or a field of rational functions over one. -/
theorem finite_algEquiv_of_two_le_genus_of_charZero [CharZero k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F) : Finite (F ≃ₐ[k] F) :=
  finite_algEquiv_of_two_le_genus hF hex hg

end TauCeti
