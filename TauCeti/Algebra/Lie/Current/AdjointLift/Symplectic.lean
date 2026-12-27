/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Adjoint.Exponential
public import TauCeti.Algebra.Lie.Current.AdjointLift.Basic
public import TauCeti.Algebra.Lie.Current.CompletedModules.CentralCharacter.Twist
import TauCeti.Algebra.AlgebraicGroup.Symplectic.LinearlyReductive
import TauCeti.Algebra.Lie.Current.AdjointLift.Center
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Subalgebra.Center.Basic

/-!
# Loops of `Sp₂ₘ` fix the centre of the completed enveloping algebra

Let `K` be a field of characteristic zero, `𝔤` the Lie algebra of `Sp₂ₘ` over `K`, and `Φ` any
invariant symmetric form on `𝔤`. This file shows that every loop `g ∈ Sp₂ₘ(K⸨t⸩)` preserves `Φ` and
fixes the centre of the completed enveloping algebra `Û` of the residue central extension pointwise,
at every central value `a`.

The points of the root subgroups act on currents by exponentials of some `ad x`. Since `K⸨t⸩` is a
field, the root subgroups generate `Sp₂ₘ(K⸨t⸩)` (`TauCeti.Symplectic.adjointExpSubgroup_eq_top`).
The Lie algebra `𝔤` is perfect, so the results on products of unipotent loops in
`TauCeti.Algebra.Lie.Current.AdjointLift.Center` apply to all loops.

The preservation of invariant forms does not need a field. For every commutative ring `R` and every
commutative `R`-algebra `S` containing `ℚ`, all loops in `Sp₂ₘ(S⸨t⸩)` preserve the invariant forms
on the Lie algebra over `R` (`TauCeti.Symplectic.adjointFormStabilizer_eq_top`).

Consequently `Sp₂ₘ(K⸨t⸩)` preserves every character `χ` of the centre of `Û` and acts coherently on
the discrete `Û`-modules, and on the smooth `U`-modules, with central character `χ`. The equivalence
between the two categories is equivariant. The case of `SLₙ` is
`TauCeti.Algebra.Lie.Current.AdjointLift.SpecialLinear`.

## Main definitions

* `TauCeti.CurrentAlgebra.symplecticLoopEquiv`: the matrices in `Sp₂ₘ(S⸨t⸩)` as loops preserving
  `Φ`.
* `TauCeti.CurrentAlgebra.symplecticLoopDiscreteCentralCharacterMonoidalLeftAction` and
  `TauCeti.CurrentAlgebra.symplecticLoopSmoothCentralCharacterMonoidalLeftAction`: the coherent
  actions of `Sp₂ₘ(K⸨t⸩)` on the discrete `Û`-modules and on the smooth `U`-modules with a given
  central character.

## Main results

* `TauCeti.CurrentAlgebra.completedEnvelopingAut_symplectic_apply_eq_self_of_mem_center`: every loop
  of `Sp₂ₘ` fixes the centre of `Û` pointwise.
* `TauCeti.CurrentAlgebra.comp_centerCongr_completedEnvelopingAut_symplectic_symm`: every loop of
  `Sp₂ₘ` preserves every character of the centre of `Û`.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6, for the action of the loop group on the affine Kac–Moody algebra, and §10.1, for its
  action on the categories of modules with a fixed central character.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct
open CategoryTheory LieAlgebra MonoidalCategory
open TauCeti.Symplectic

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- `R`-algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

universe u v

/-! ### Loops with coefficients in an algebra -/

section Coefficients

variable {R : Type u} [CommRing R] {m : ℕ} (S : Type*) [CommRing S] [Algebra R S] [Algebra ℚ S]
  {Φ : LinearMap.BilinForm R
    (Module.Dual R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R m)))}
  (hΦ : Φ.lieInvariant (Module.Dual R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R m))))

/-- **The matrices in `Sp₂ₘ(S⸨t⸩)` as loops preserving `Φ`**, for a commutative `R`-algebra `S`
containing `ℚ`. -/
def symplecticLoopEquiv :
    GLSymplecticFin m S⸨X⸩ ≃* Derivation.adjointFormStabilizer S⸨X⸩ Φ :=
  (pointsMulEquiv (R := R) (A := S⸨X⸩) m).symm.trans <| Subgroup.topEquiv.symm.trans <|
    MulEquiv.subgroupCongr (adjointFormStabilizer_eq_top hΦ).symm

variable {S}

/-- The loop of a matrix is the corresponding point of `Sp₂ₘ`. -/
@[simp]
theorem coe_symplecticLoopEquiv (g : GLSymplecticFin m S⸨X⸩) :
    (symplecticLoopEquiv S hΦ g : WithConv (coordinateHopfAlgebra R m →ₐ[R] S⸨X⸩)) =
      (pointsMulEquiv (R := R) (A := S⸨X⸩) m).symm g :=
  (rfl)

/-- The matrix of a loop preserving `Φ` is the matrix of the underlying point of `Sp₂ₘ`. -/
@[simp]
theorem symplecticLoopEquiv_symm_apply (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) :
    (symplecticLoopEquiv S hΦ).symm g = pointsMulEquiv (R := R) (A := S⸨X⸩) m g :=
  (rfl)

/-- **Change of coefficients** along a map `φ : S → T` of commutative `R`-algebras containing
`ℚ` is the coefficientwise map on matrices. -/
theorem adjointFormStabilizerMap_symplecticLoopEquiv {T : Type*} [CommRing T] [Algebra R T]
    [Algebra ℚ T] (φ : S →ₐ[R] T) (g : GLSymplecticFin m S⸨X⸩) :
    Derivation.adjointFormStabilizerMap Φ (HahnSeries.mapAlgHom φ) (symplecticLoopEquiv S hΦ g) =
      symplecticLoopEquiv T hΦ (GLSymplecticFin.map m S⸨X⸩
        ((HahnSeries.mapAlgHom φ : S⸨X⸩ →ₐ[R] T⸨X⸩) : S⸨X⸩ →+* T⸨X⸩) g) := by
  apply (symplecticLoopEquiv T hΦ).symm.injective
  rw [MulEquiv.symm_apply_apply, symplecticLoopEquiv_symm_apply,
    Derivation.coe_adjointFormStabilizerMap, pointsMulEquiv_mapValue, coe_symplecticLoopEquiv,
    MulEquiv.apply_symm_apply]

end Coefficients

/-! ### Loops over a field fix the centre -/

variable {K : Type u} [Field K] [CharZero K] {m : ℕ}

-- The local notation `𝔤` does not elaborate in a `variable` binder, so the type is spelled out.
local notation "𝔤" => Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K m))

variable {Φ : LinearMap.BilinForm K
    (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K m)))}

/-- **Every loop of `Sp₂ₘ` fixes the centre of the completed enveloping algebra pointwise**, for
every invariant symmetric form `Φ` and every central value `a`. -/
theorem completedEnvelopingAut_symplectic_apply_eq_self_of_mem_center
    (hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K m))))
    (hΦs : Φ.IsSymm) (a : K)
    (g : Derivation.adjointFormStabilizer K⸨X⸩ Φ) {z : CompletedEnveloping Φ hΦ hΦs a}
    (hz : z ∈ Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a)) :
    (loopMaurerCartanAction K _ Φ).completedEnvelopingAut hΦ hΦs a g z = z := by
  let _ : Module ℚ (currentAlgebra K 𝔤) := Module.compHom _ (algebraMap ℚ K)
  refine completedEnvelopingAut_apply_eq_self_of_mem_adjointExpSubgroup hΦ hΦs a
    (derivedSeries_one_eq_top_of_isKilling K 𝔤) ?_ hz
  rw [Symplectic.adjointExpSubgroup_eq_top _ _ (hasStableRangeLE_one_of_isLocalRing _)]
  exact Subgroup.mem_top _

/-! ### The action on modules with a fixed central character -/

variable {hΦ : Φ.lieInvariant
    (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K m)))}
  {hΦs : Φ.IsSymm} {a : K} (χ : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K] K)

/-- Every loop of `Sp₂ₘ` preserves every character of the centre of the completed enveloping
algebra. -/
theorem comp_centerCongr_completedEnvelopingAut_symplectic_symm
    (g : Derivation.adjointFormStabilizer K⸨X⸩ Φ) :
    χ.comp (Subalgebra.centerCongr
      ((loopMaurerCartanAction K _ Φ).completedEnvelopingAut hΦ hΦs a g).symm).toAlgHom = χ :=
  Subalgebra.comp_centerCongr_symm_of_forall_apply_eq
    (fun z ↦ completedEnvelopingAut_symplectic_apply_eq_self_of_mem_center hΦ hΦs a g z.property) χ

/-- **The loop group action on discrete modules with a fixed central character.** The group
`Sp₂ₘ(K⸨t⸩)` acts coherently on the discrete modules over the completed enveloping algebra on which
the centre acts through `χ`, by twisting. -/
abbrev symplecticLoopDiscreteCentralCharacterMonoidalLeftAction :
    MonoidalLeftAction (Discrete (GLSymplecticFin m K⸨X⸩))
      (discreteCentralCharacterModules.{v} χ).FullSubcategory :=
  (loopMaurerCartanAction K _ Φ).discreteCentralCharacterMonoidalLeftAction χ
    (symplecticLoopEquiv K hΦ).toMonoidHom
    (fun _ ↦ comp_centerCongr_completedEnvelopingAut_symplectic_symm χ _)

/-- **The loop group action on smooth modules with a fixed central character.** The group
`Sp₂ₘ(K⸨t⸩)` acts coherently on the smooth modules over `U(ĝ) / (ι K - a)` on which the centre of
the completed enveloping algebra acts through `χ`, by twisting. -/
abbrev symplecticLoopSmoothCentralCharacterMonoidalLeftAction :
    MonoidalLeftAction (Discrete (GLSymplecticFin m K⸨X⸩))
      (smoothCentralCharacterModules.{v} χ).FullSubcategory :=
  (loopMaurerCartanAction K _ Φ).smoothCentralCharacterMonoidalLeftAction χ
    (symplecticLoopEquiv K hΦ).toMonoidHom
    (fun _ ↦ comp_centerCongr_completedEnvelopingAut_symplectic_symm χ _)

/-- Extension to the completion, from smooth to discrete modules with central character `χ`, is
equivariant for the actions of `Sp₂ₘ(K⸨t⸩)`. -/
abbrev leftLinearSymplecticLoopSmoothCentralCharacterModulesEquivalenceFunctor :
    letI := symplecticLoopSmoothCentralCharacterMonoidalLeftAction.{u, v} χ
    letI := symplecticLoopDiscreteCentralCharacterMonoidalLeftAction.{u, v} χ
    (smoothCentralCharacterModulesEquivalence.{v} χ).functor.LeftLinear
      (Discrete (GLSymplecticFin m K⸨X⸩)) :=
  leftLinearSmoothCentralCharacterModulesEquivalenceFunctor χ _ _
    ((loopMaurerCartanAction K _ Φ).completedEnvelopingAut_comp_toCompletedEnveloping
      (symplecticLoopEquiv K hΦ).toMonoidHom) _ _

/-- Restriction to the enveloping algebra, from discrete to smooth modules with central character
`χ`, is equivariant for the actions of `Sp₂ₘ(K⸨t⸩)`. -/
abbrev leftLinearSymplecticLoopSmoothCentralCharacterModulesEquivalenceInverse :
    letI := symplecticLoopSmoothCentralCharacterMonoidalLeftAction.{u, v} χ
    letI := symplecticLoopDiscreteCentralCharacterMonoidalLeftAction.{u, v} χ
    (smoothCentralCharacterModulesEquivalence.{v} χ).inverse.LeftLinear
      (Discrete (GLSymplecticFin m K⸨X⸩)) :=
  leftLinearSmoothCentralCharacterModulesEquivalenceInverse χ _ _
    ((loopMaurerCartanAction K _ Φ).completedEnvelopingAut_comp_toCompletedEnveloping
      (symplecticLoopEquiv K hΦ).toMonoidHom) _ _

end TauCeti.CurrentAlgebra
