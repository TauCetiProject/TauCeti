/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.TwistedConj
import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation
import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet

/-!
# Examples of twisted conjugacy and of Kottwitz's set `B(G)`

These examples test `MonoidHom.TwistedConjClasses`, `MonoidHom.TwistedConjGroupoid` and
`TauCeti.MaxUnramifiedCompletion.KottwitzSet`:

* for the identity endomorphism, twisted conjugacy is ordinary conjugacy, and every element of the
  group is an automorphism of the object `1`, so the groupoid is not discrete when the group is
  nontrivial;
* in a noncommutative group the composite of `g : b ⟶ c` and `h : c ⟶ d` has conjugator `h * g`,
  and `g * h` need not give an arrow `b ⟶ d`;
* the class of a Laurent polynomial algebra map corresponds to the class of the image of `T`;
* over a nonarchimedean local field, the uniformizers and `1` have different classes in `B(𝔾ₘ)`;
* for a commutative affine group `G`, the group laws of `B(G)` are computed on representatives.
-/

open CategoryTheory LaurentPolynomial TauCeti TauCeti.MaxUnramifiedCompletion ValuativeRel
open MonoidHom.TwistedConjGroupoid

/-! ### The identity endomorphism -/

example {G : Type*} [Group G] (a b : G) :
    MonoidHom.TwistedConjClasses.mk (MonoidHom.id G) a = .mk (MonoidHom.id G) b ↔ IsConj a b :=
  MonoidHom.TwistedConjClasses.mk_id_eq_mk_id_iff

-- The automorphism group of `1` is the whole group.
example {G : Type*} [Group G] (g : G) :
    ∃ e : Aut (objEquiv (MonoidHom.id G) 1), conjugator e.asIso.hom = g :=
  ⟨fixedSubgroupMulEquivAut _ 1 ⟨g, by simp⟩, conjugator_fixedSubgroupMulEquivAut_hom 1 _⟩

/-! ### The order of composition -/

example {G : Type*} [Group G] {σ : G →* G} {b c d : G} (g h : G) (hg : g * b * (σ g)⁻¹ = c)
    (hh : h * c * (σ h)⁻¹ = d) : conjugator (homMk g hg ≫ homMk h hh) = h * g := by
  simp

-- In `S₃` with the identity endomorphism, `g : b ⟶ c` and `h : c ⟶ d`, but `g * h` does not
-- carry `b` to `d`.
example : ∃ b c d g h : Equiv.Perm (Fin 3),
    g * b * g⁻¹ = c ∧ h * c * h⁻¹ = d ∧ (g * h) * b * (g * h)⁻¹ ≠ d := by
  decide

/-! ### The multiplicative group -/

example {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (σ : A →ₐ[R] A) (u : Aˣ) :
    MultiplicativeGroup.twistedConjClassesEquiv σ (.mk _ (.toConv (laurentEval (R := R) u))) =
      .mk _ u := by
  rw [← MultiplicativeGroup.pointsMulEquiv_symm_apply,
    MultiplicativeGroup.twistedConjClassesEquiv_mk, MulEquiv.apply_symm_apply]

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]

-- A uniformizer and `1` have different classes in `B(𝔾ₘ)`: a unit `x / σ x` has valuation `1`.
example {π : Eˣ} (hπ : IsUniformizer E π) :
    (MonoidHom.TwistedConjClasses.mk _ (MultiplicativeGroup.pointsMulEquiv.symm
        (Units.map (algebraMap E (Breve E) : E →* Breve E) π)) : KottwitzSet E E[T;T⁻¹]) ≠
      .mk _ 1 := by
  intro h
  replace h := congrArg (MultiplicativeGroup.twistedConjClassesEquiv _) h
  rw [MultiplicativeGroup.twistedConjClassesEquiv_mk,
    MultiplicativeGroup.twistedConjClassesEquiv_mk, MulEquiv.apply_symm_apply, map_one] at h
  obtain ⟨x, hx⟩ :=
    (MonoidHom.TwistedConjClasses.mk_eq_mk_iff_div_mem_range (A := (Breve E)ˣ)).mp h
  have hv := congrArg (fun u : (Breve E)ˣ ↦ valuation (Breve E) u) hx
  have hx0 : valuation (Breve E) (x : Breve E) ≠ 0 := by simp
  exact (isUniformizer_algebraMap hπ).val_lt_one.ne' <| by
    simpa [MonoidHom.commutatorMap_apply, frobenius_valuation_eq, hx0] using hv

/-! ### The group structure on `B(G)` for commutative `G` -/

section IsCocomm

variable {H : Type*} [Semiring H] [HopfAlgebra E H] [Coalgebra.IsCocomm E H]

example : (.mk _ 1 : KottwitzSet E H) = 1 := by
  rw [← AlgHom.TwistedConjClasses.mkHom_apply, map_one]

example (a b : WithConv (H →ₐ[E] Breve E)) :
    (.mk _ (a * b) : KottwitzSet E H) = .mk _ a * .mk _ b := by
  simp only [← AlgHom.TwistedConjClasses.mkHom_apply, map_mul]

example (a : WithConv (H →ₐ[E] Breve E)) : (.mk _ a⁻¹ : KottwitzSet E H) = (.mk _ a)⁻¹ := by
  simp only [← AlgHom.TwistedConjClasses.mkHom_apply]
  exact map_inv _ a

end IsCocomm
