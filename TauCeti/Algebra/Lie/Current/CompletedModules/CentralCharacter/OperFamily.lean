/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.LinearlyReductive.Basic
public import TauCeti.Algebra.Lie.Current.AdjointLift.SpecialLinear
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.ActionCategory
public import TauCeti.Algebra.Lie.Current.Sugawara.FeiginFrenkel

/-!
# The critical categories over the space of `PGL₂`-opers

Let `K` be a field of characteristic zero, `𝔤` the Lie algebra of `SL₂` over `K`, and `Φ` an
invariant symmetric form on `𝔤` with central value `a` at the critical level `2 a Φ = κ`. Let `Û` be
the completed enveloping algebra. A `PGL₂`-oper on the punctured disc is given by the Laurent series
`q` of its canonical form `d + [[0, q], [1, 0]] dt`, and has a central character `χ_q`, a character
of the center of `Û` (`TauCeti.CurrentAlgebra.operCentralCharacter`). The *critical category* of `q`
is the category of discrete `Û`-modules on which the center acts through `χ_q`.

The loops `g ∈ SL₂(K⸨t⸩)` and the formal coordinates `φ` act on `Û` by automorphisms. This file
shows how the critical categories move.

* A loop fixes the center, hence preserves every `χ_q`, and twists each critical category.
* A formal coordinate `φ` moves the oper: with `φ • q = q^(φ⁻¹)`, the pullback along the inverse
  coordinate (`TauCeti.ProjectiveGeneralLinear.operCoordMulAction`),
  `χ_(φ • q) = χ_q ∘ a_σ⁻¹`, where `σ` substitutes `φ⁻¹`. So `φ` carries the critical category of
  `q` to that of `φ • q`.

Loops and coordinates do not commute, but satisfy `(1, φ) (g, 1) = (φ • g, 1) (1, φ)` in the
semidirect product `SL₂(K⸨t⸩) ⋊ {φ}`. The critical categories therefore form a pseudofunctor out of
the action groupoid of this semidirect product on the Laurent series `q`, on which it acts through
its quotient of coordinates (`TauCeti.CurrentAlgebra.specialLinearTwoOperDiscreteFamily`).

Loops are taken as points of the affine group `SL₂` preserving `Φ`, which every point does. The
isomorphism of the semidirect product with the one formed from matrices is
`TauCeti.CurrentAlgebra.specialLinearLoopSemidirectEquiv`.

The families are abbreviations for those of
`TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.ActionCategory`. So the results there
apply, in particular the descriptions of the transport functors on underlying modules and the
covariance isomorphism `T_φ ∘ T_g ≅ T_(φ • g) ∘ T_φ`
(`TauCeti.CurrentAlgebra.loopSemidirectCovarianceIso`).

## Main definitions

* `TauCeti.CurrentAlgebra.specialLinearTwoOperCharacter`: the central character `χ_q` for the Lie
  algebra of the affine group `SL₂`, for a Laurent series `q` over any commutative `K`-algebra.
* `TauCeti.CurrentAlgebra.specialLinearTwoOperDiscreteFamily`: the critical categories as a
  pseudofunctor out of the action groupoid of loops and coordinates on opers.
* `TauCeti.CurrentAlgebra.specialLinearTwoOperSmoothFamily`: the same family in terms of smooth
  modules over the enveloping algebra, and
  `TauCeti.CurrentAlgebra.specialLinearTwoOperFamilyEquivalence`: the equivalence of the two.

## Main results

* `TauCeti.CurrentAlgebra.sugawaraMode_smul_of_operCentralCharacter`: on modules with central
  character `χ_q`, for any `L` whose modes generate the critical center, `Sₙ` acts by the scalar
  `(dim L / 6) q_{-n-2}`.
* `TauCeti.CurrentAlgebra.specialLinearTwoOperCharacter_smul`: the coordinate character equation.
* `TauCeti.CurrentAlgebra.sugawaraMode_smul_of_specialLinearTwoOperCharacter`: on modules with
  central character `χ_q`, the Segal--Sugawara mode `Sₙ` acts by the scalar `q_{-n-2} / 2`.
* `TauCeti.CurrentAlgebra.monoidalLeftAction_comp_specialLinearTwoOperDiscreteFamily`: over a fixed
  oper the family is the coherent action of the matrices in `SL₂(K⸨t⸩)` on its critical category.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.4–1.3.6 for the twists of categories of smooth modules by loops and coordinate changes, §3.5
  for the action of coordinate changes on projective connections, and §10.1 for the categories
  attached to opers.
-/

public section

noncomputable section

open CategoryTheory Bicategory MonoidalCategory Matrix
open TauCeti.ProjectiveGeneralLinear TauCeti.SpecialLinear
-- The bicategory of pseudofunctors, strong transformations and modifications.
open scoped Pseudofunctor.StrongTrans LaurentSeries

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

-- Formal coordinates act on opers in canonical form, and the semidirect product acts through them.
attribute [local instance] operCoordMulAction loopSemidirectMulAction

universe v

/-- On a module with the central character `χ_q` of the `PGL₂`-oper with coordinate `q`, the
Segal--Sugawara mode `Sₙ` acts by the scalar `(dim L / 6) q_{-n-2}`. -/
theorem sugawaraMode_smul_of_operCentralCharacter {K L : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.IsKilling K L] [Nontrivial L]
    {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}
    (h : (2 * a) • Φ = killingForm K L)
    (hs : Function.Surjective (sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h)) {q : K⸨X⸩}
    {M : ModuleCat.{v} (CompletedEnveloping Φ hΦ hΦs a)}
    (hM : centralCharacterModules (operCentralCharacter h hs q) M) (n : ℤ) (m : M) :
    sugawaraMode Φ hΦ hΦs a n • m =
      algebraMap K (CompletedEnveloping Φ hΦ hΦs a)
        (Module.finrank K L / 6 * q.coeff (-n - 2)) • m := by
  rw [← smul_eq_mul, ← operCentralCharacter_sugawaraMode h hs]
  exact (centralCharacterModules_iff _ M).1 hM ⟨_, sugawaraMode_mem_center h n⟩ m

variable {K : Type*} [Field K] [CharZero K] {Φ : LinearMap.BilinForm K
    (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))}
  {hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2)))}
  {hΦs : Φ.IsSymm} {a : K}
  (h : (2 * a) • Φ =
    killingForm K (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K 2))))

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "Z" => Subalgebra.center K Û
local notation "LS" =>
  Derivation.adjointFormStabilizer K⸨X⸩ Φ ⋊[MulDistribMulAction.toMulAut _ _] FormalCoordinate K

/-! ### The central characters of opers -/

/-- The Segal--Sugawara modes topologically generate the critical center for the Lie algebra of the
affine group `SL₂`. -/
theorem sugawaraCenterHom_specialLinearTwo_surjective :
    Function.Surjective (sugawaraCenterHom (hΦ := hΦ) (hΦs := hΦs) h) :=
  sugawaraCenterHom_surjective_of_lieEquiv_slTwo (cotangentDualLieEquivSl 2) h

/-- **The central character `χ_q` of the `PGL₂`-oper with coordinate `q`**, for the Lie algebra of
the affine group `SL₂` at the critical level. Here `q` is a Laurent series over a commutative
`K`-algebra `R`, and the character has values in `R`. -/
abbrev specialLinearTwoOperCharacter {R : Type*} [CommRing R] [Algebra K R] (q : R⸨X⸩) :
    Z →ₐ[K] R :=
  operCentralCharacter h (sugawaraCenterHom_specialLinearTwo_surjective h) q

/-- The central character of the oper with coordinate `q` sends `Sₙ` to `q_{-n-2} / 2`. -/
theorem specialLinearTwoOperCharacter_sugawaraMode {R : Type*} [CommRing R] [Algebra K R]
    (q : R⸨X⸩) (n : ℤ) :
    specialLinearTwoOperCharacter (hΦ := hΦ) (hΦs := hΦs) h q ⟨_, sugawaraMode_mem_center h n⟩ =
      (2⁻¹ : K) • q.coeff (-n - 2) := by
  rw [operCentralCharacter_sugawaraMode, finrank_dual_cotangentSpace]
  norm_num

/-- On a module with the central character of the oper with coordinate `q`, the Segal--Sugawara mode
`Sₙ` acts by the scalar `q_{-n-2} / 2`. -/
theorem sugawaraMode_smul_of_specialLinearTwoOperCharacter {q : K⸨X⸩} {M : ModuleCat.{v} Û}
    (hM : centralCharacterModules (specialLinearTwoOperCharacter h q) M) (n : ℤ) (m : M) :
    sugawaraMode Φ hΦ hΦs a n • m = algebraMap K Û (2⁻¹ * q.coeff (-n - 2)) • m := by
  rw [sugawaraMode_smul_of_operCentralCharacter h _ hM, finrank_dual_cotangentSpace]
  norm_num

variable [Invertible (2 : K)]

/-- **The coordinate character equation**: a formal coordinate `φ` moves the oper with coordinate
`q` to the one with coordinate `φ • q = q^(φ⁻¹)`, and its central character by the substitution of
the inverse coordinate `φ⁻¹`. -/
theorem specialLinearTwoOperCharacter_smul (φ : FormalCoordinate K) (q : K⸨X⸩) :
    specialLinearTwoOperCharacter h (φ • q) =
      (specialLinearTwoOperCharacter h q).comp (Subalgebra.centerCongr
        (coordinateCompletedEnvelopingAut Φ hΦ hΦs a φ⁻¹.substAlgEquiv).symm).toAlgHom := by
  rw [operCoordMulAction_smul_def]
  exact operCentralCharacter_operCoordChange h _ φ⁻¹ q

/-! ### The families over the action groupoid -/

/-- **The critical categories over the space of `PGL₂`-opers.** The categories of discrete
`Û`-modules with the central character of the oper with coordinate `q`, as a pseudofunctor out of
the action groupoid of the semidirect product of the loops of `SL₂` and the formal coordinates. A
loop acts on the category of each `q` by twisting, and a formal coordinate `φ` carries the category
of `q` to that of `φ • q`. -/
abbrev specialLinearTwoOperDiscreteFamily : LocallyDiscrete (ActionCategory LS K⸨X⸩) ⥤ᵖ Cat :=
  loopSemidirectDiscreteFamily.{v} (specialLinearTwoOperCharacter (hΦ := hΦ) (hΦs := hΦs) h)
    (fun g _ ↦ comp_centerCongr_completedEnvelopingAut_specialLinear_symm _ g)
    (specialLinearTwoOperCharacter_smul h)

/-- **The critical categories over the space of `PGL₂`-opers, in terms of smooth modules** over the
enveloping algebra `U(ĝ) / (ι K - a)`. -/
abbrev specialLinearTwoOperSmoothFamily : LocallyDiscrete (ActionCategory LS K⸨X⸩) ⥤ᵖ Cat :=
  loopSemidirectSmoothFamily.{v} (specialLinearTwoOperCharacter (hΦ := hΦ) (hΦs := hΦs) h)
    (fun g _ ↦ comp_centerCongr_completedEnvelopingAut_specialLinear_symm _ g)
    (specialLinearTwoOperCharacter_smul h)

/-- The discrete and the smooth critical categories are equivalent, compatibly with loops and
coordinates. -/
abbrev specialLinearTwoOperFamilyEquivalence :
    Bicategory.Equivalence (specialLinearTwoOperDiscreteFamily.{v} (hΦ := hΦ) (hΦs := hΦs) h)
      (specialLinearTwoOperSmoothFamily.{v} (hΦ := hΦ) (hΦs := hΦs) h) :=
  loopSemidirectFamilyEquivalence.{v} (specialLinearTwoOperCharacter (hΦ := hΦ) (hΦs := hΦs) h) _ _

/-! ### The matrices in `SL₂(K⸨t⸩)` over a fixed oper -/

variable (hΦ) in
/-- The matrices in `SL₂(K⸨t⸩)` as automorphisms of the oper with coordinate `q` in the action
groupoid: the functor sending `g` to the arrow `q ⟶ q` labelled `(g, 1)`. -/
abbrev specialLinearTwoMatrixFunctor (q : K⸨X⸩) :
    SingleObj (SpecialLinearGroup (Fin 2) K⸨X⸩) ⥤ ActionCategory LS K⸨X⸩ :=
  ActionCategory.singleObjFunctor
    (SemidirectProduct.inl.comp (specialLinearLoopEquiv K hΦ).toMonoidHom) q fun g ↦ by simp

/-- **The family restricts to the loop group action on each critical category.** Over a fixed oper,
the arrows labelled by the matrices `g ∈ SL₂(K⸨t⸩)` act by the coherent twisting action
`TauCeti.CurrentAlgebra.specialLinearLoopDiscreteCentralCharacterMonoidalLeftAction`. The two
actions agree in all their data: action functors, associators and unitors. -/
theorem monoidalLeftAction_comp_specialLinearTwoOperDiscreteFamily (q : K⸨X⸩) :
    ((specialLinearTwoMatrixFunctor hΦ q).toPseudofunctor.comp
        (specialLinearTwoOperDiscreteFamily.{v} (hΦs := hΦs) h)).monoidalLeftAction =
      specialLinearLoopDiscreteCentralCharacterMonoidalLeftAction.{v}
        (specialLinearTwoOperCharacter (hΦ := hΦ) (hΦs := hΦs) h q) := by
  rw [monoidalLeftAction_comp_discreteCentralCharacterFamily]
  congr 1
  exact MonoidHom.ext fun _ ↦ loopSemidirectCompletedEnvelopingAut_inl _ _ _ _

/-- Over a fixed oper, the arrows labelled by the matrices `g ∈ SL₂(K⸨t⸩)` act on the smooth modules
by the coherent twisting action
`TauCeti.CurrentAlgebra.specialLinearLoopSmoothCentralCharacterMonoidalLeftAction`. -/
theorem monoidalLeftAction_comp_specialLinearTwoOperSmoothFamily (q : K⸨X⸩) :
    ((specialLinearTwoMatrixFunctor hΦ q).toPseudofunctor.comp
        (specialLinearTwoOperSmoothFamily.{v} (hΦs := hΦs) h)).monoidalLeftAction =
      specialLinearLoopSmoothCentralCharacterMonoidalLeftAction.{v}
        (specialLinearTwoOperCharacter (hΦ := hΦ) (hΦs := hΦs) h q) := by
  rw [ModuleTower.monoidalLeftAction_comp_smoothCentralCharacterFamily]
  congr 1
  · exact MonoidHom.ext fun _ ↦ loopSemidirectEnvelopingAut_inl _ _ _ _
  · exact MonoidHom.ext fun _ ↦ loopSemidirectCompletedEnvelopingAut_inl _ _ _ _

end TauCeti.CurrentAlgebra
