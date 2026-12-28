/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
import TauCeti.Algebra.Module.Equiv.IntLinear
import TauCeti.GroupTheory.FiniteAbelian.IntegralDual

/-!
# Integral classes span the homomorphisms out of homology

Let `X` be a topological space whose integral singular homology `Hₙ(X; ℤ)` is finitely generated,
and `K` a division ring of characteristic zero, such as `ℝ`. Every integral class `v ∈ Hⁿ(X; ℤ)`
gives a homomorphism `Hₙ(X; ℤ) →+ K`, its Kronecker evaluation followed by the cast `ℤ → K`. These
homomorphisms span the `K`-vector space `Hₙ(X; ℤ) →+ K`
(`TopCat.span_range_singularKronecker_eq_top`).

The proof combines two facts. The integer-valued homomorphisms span `Hₙ(X; ℤ) →+ K`, since this
space has a basis of them (`AddCommGroup.exists_basis_addMonoidHom`). Each integer-valued
homomorphism is the evaluation of an integral class, by the surjectivity of the Kronecker map of
the universal coefficient theorem (`TopCat.singularKronecker_surjective`).

## Main results

* `TopCat.span_range_singularKronecker_eq_top`: the Kronecker evaluations of integral classes span
  `Hₙ(X; ℤ) →+ K`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.1, Theorem 3.2.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicTopology TauCeti

namespace TopCat

-- The cohomology of `ModuleCat ℤ` carries two `ℤ`-linear structures, that of a category of modules
-- and that of a preadditive category; the Kronecker map of the callers uses the first.
attribute [local instance 1100] ModuleCat.instLinear

/-- **Integral classes span the homomorphisms out of homology.** If `Hₙ(X; ℤ)` is finitely
generated and `K` is a division ring of characteristic zero, the Kronecker evaluations of the
classes of `Hⁿ(X; ℤ)`, cast to `K`, span the `K`-vector space `Hₙ(X; ℤ) →+ K`. -/
theorem span_range_singularKronecker_eq_top (K : Type*) [DivisionRing K] [CharZero K]
    (X : TopCat.{0}) (n : ℕ) [AddGroup.FG (((singularChains ℤ).obj X).homology n)] :
    Submodule.span K (Set.range fun v : X.singularCohomology (𝟙_ (ModuleCat.{0} ℤ)) ℤ
        (𝟙_ (ModuleCat.{0} ℤ)) n ↦
      ((Int.castAddHom K).comp (X.singularKronecker ℤ n v).hom.toAddMonoidHom :
        ((singularChains ℤ).obj X).homology n →+ K)) = ⊤ := by
  obtain ⟨m, -, b, -, hb⟩ :=
    AddCommGroup.exists_basis_addMonoidHom K (((singularChains ℤ).obj X).homology n)
  refine eq_top_iff.2 (b.span_eq.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨i, rfl⟩
  -- An integer-valued homomorphism is the evaluation of an integral class.
  choose k hk using (hb (b i)).1 (Submodule.subset_span ⟨i, rfl⟩)
  let g : ((singularChains ℤ).obj X).homology n →+ ℤ :=
    AddMonoidHom.mk' k fun x y ↦ by
      have := map_add (b i) x y
      rw [hk, hk, hk] at this
      exact_mod_cast this
  obtain ⟨v, hv⟩ := X.singularKronecker_surjective (k := ℤ)
    (R := 𝟙_ (ModuleCat.{0} ℤ)) (M := 𝟙_ (ModuleCat.{0} ℤ)) n
    (ModuleCat.ofHom (intLinearMapAddEquivAddMonoidHom.symm g))
  refine Submodule.subset_span ⟨v, AddMonoidHom.ext fun x ↦ ?_⟩
  refine (congrArg (fun f ↦ ((f.hom x : ℤ) : K)) hv).trans (Eq.trans ?_ (hk x).symm)
  exact congrArg Int.cast (intLinearMapAddEquivAddMonoidHom_symm_apply_apply g x)

end TopCat
