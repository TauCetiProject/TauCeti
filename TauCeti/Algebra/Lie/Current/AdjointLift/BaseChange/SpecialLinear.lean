/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.CentralCharacter.Relative.Twist
public import TauCeti.Algebra.Lie.Current.AdjointLift.BaseChange.Completion
public import TauCeti.Algebra.Lie.Current.AdjointLift.SpecialLinear
public import TauCeti.Algebra.Lie.Derivation.InnerCorrection
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.LinearlyReductive.Basic
import TauCeti.Algebra.Central.TensorProduct
import TauCeti.Algebra.Lie.Current.AdjointLift.BaseChange.Center
import TauCeti.Algebra.Lie.Killing.Perfect

/-!
# Loops of `SLₙ` with coefficients in an algebra fix the centre

Let `K` be a field of characteristic zero, `𝔤` the Lie algebra of `SLₙ` over `K`, `Φ` an invariant
symmetric form on `𝔤`, and `Û` the completed enveloping algebra of the residue central extension of
`𝔤⸨t⸩` at a central value `a`. Let `S` be a finite-dimensional commutative `K`-algebra, for
instance a local Artinian one. The ring `S` may have nilpotent elements, so `S⸨t⸩` need not be a
product of fields.

Every matrix in `SLₙ(S⸨t⸩)` is a loop preserving `Φ`
(`TauCeti.CurrentAlgebra.specialLinearLoopEquiv`), so `SLₙ(S⸨t⸩)` acts on `S ⊗[K] Û` by
automorphisms of `S`-algebras. The action and its naturality in `S` need no field: they are given
over any commutative ring `R`, for `S` a commutative `R`-algebra which contains `ℚ` and is a finite
projective `R`-module. A loop need not preserve `Û` inside `S ⊗[K] Û`. This file shows that
it fixes the centre of `S ⊗[K] Û` pointwise, and in particular `S ⊗ Z` for the centre `Z` of `Û`.
This is because `S⸨t⸩` is an Artinian ring, so that transvections generate `SLₙ(S⸨t⸩)`, and the
products of unipotent loops fix the centre
(`TauCeti.Algebra.Lie.Current.AdjointLift.BaseChange.Center`).

Consequently, for every character `χ : Z → S`, twisting by loops over `S` preserves the modules over
`S ⊗[K] Û` on which `Z` acts through `χ`. At the critical level these characters correspond to
families of opers on the punctured disc parametrised by `S`. That identification is not used here,
and the results hold at every level.

## Main definitions

* `TauCeti.CurrentAlgebra.specialLinearBaseChangeLoopAut`: the action of `SLₙ(S⸨t⸩)` on
  `S ⊗[R] Û`.

## Main results

* `TauCeti.CurrentAlgebra.specialLinearBaseChangeLoopAut_apply_eq_self_of_mem_center`: the action
  fixes the centre of `S ⊗[K] Û` pointwise.
* `TauCeti.CurrentAlgebra.specialLinearBaseChangeLoopAut_tmul_of_mem_center`: the action fixes
  `S ⊗ Z` pointwise.
* `baseChangeLoopCompletedEnvelopingRingAut_specialLinear_tmul_of_mem_center`: every loop of `SLₙ`
  with coefficients in `S` fixes `S ⊗ Z` pointwise. The version
  `baseChangeLoopCompletedEnvelopingRingAut_specialLinear_tmul_of_mem_center_of_charZero`
  assumes that `K` has characteristic zero, instead of a `ℚ`-algebra structure on `S`.
* `TauCeti.CurrentAlgebra.isInnerCorrection_specialLinear_unique`: a derivation of `S ⊗[K] Û` has at
  most one inner correction for the loops of `SLₙ` with coefficients in `S`.
* `TauCeti.CurrentAlgebra.map_specialLinearBaseChangeLoopAut`: the action is natural in `S`.
* `TauCeti.CurrentAlgebra.isStableUnderLeftAction_relativeCentralCharacterModules_specialLinear`:
  the twists preserve the modules with a given `S`-valued central character.

## References

* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Stud. Adv. Math. 103 (2007),
  §1.3.6, for the action of the loop group on the affine Kac–Moody algebra, and §10.1, for its
  action on the categories of modules with a fixed central character.
* E. Frenkel and D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, in *Algebraic Geometry and Number Theory*, Progress in Mathematics 253, Birkhäuser,
  2006, for the categories of modules over a varying commutative base.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct
open CategoryTheory Matrix TauCeti.SpecialLinear

-- The coefficientwise algebra structure matches the module used by the tensor product, and is the
-- `R`-algebra structure on loops of `TauCeti.HopfAlgebra.loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

/-! ### The action on finite projective coefficient extensions -/

section Action

variable {R : Type*} [CommRing R] {n : ℕ}
  (S : Type*) [CommRing S] [Algebra R S] [Algebra ℚ S] [Module.Finite R S] [Module.Projective R S]
  {Φ : LinearMap.BilinForm R
    (Module.Dual R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R n)))}
  (hΦ : Φ.lieInvariant (Module.Dual R (Bialgebra.CotangentSpace R (coordinateHopfAlgebra R n))))
  (hΦs : Φ.IsSymm) (a : R)

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a

/-- **The action of `SLₙ(S⸨t⸩)` on `S ⊗[R] Û`** by automorphisms of `S`-algebras, through
`TauCeti.CurrentAlgebra.baseChangeLoopCompletedEnvelopingAut`. -/
def specialLinearBaseChangeLoopAut :
    SpecialLinearGroup (Fin n) S⸨X⸩ →* (S ⊗[R] Û ≃ₐ[S] S ⊗[R] Û) :=
  (baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a).comp (specialLinearLoopEquiv S hΦ).toMonoidHom

variable {S}

/-- A matrix acts on `S ⊗[R] Û` as the corresponding loop. -/
@[simp]
theorem specialLinearBaseChangeLoopAut_apply (g : SpecialLinearGroup (Fin n) S⸨X⸩) :
    specialLinearBaseChangeLoopAut S hΦ hΦs a g =
      baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a (specialLinearLoopEquiv S hΦ g) :=
  (rfl)

/-- **The action is natural in the coefficients.** For a map `φ : S → T` of
commutative `R`-algebras which contain `ℚ` and are finite projective `R`-modules, `φ ⊗ Û`
intertwines the action of a matrix `g` over `S⸨t⸩` with that of its image over `T⸨t⸩`. -/
theorem map_specialLinearBaseChangeLoopAut {T : Type*} [CommRing T] [Algebra R T]
    [Algebra ℚ T] [Module.Finite R T] [Module.Projective R T] (φ : S →ₐ[R] T)
    (g : SpecialLinearGroup (Fin n) S⸨X⸩) (z : S ⊗[R] Û) :
    Algebra.TensorProduct.map φ (.id R Û) (specialLinearBaseChangeLoopAut S hΦ hΦs a g z) =
      specialLinearBaseChangeLoopAut T hΦ hΦs a
        (SpecialLinearGroup.map (HahnSeries.mapAlgHom φ : S⸨X⸩ →ₐ[R] T⸨X⸩).toRingHom g)
        (Algebra.TensorProduct.map φ (.id R Û) z) := by
  rw [specialLinearBaseChangeLoopAut_apply, specialLinearBaseChangeLoopAut_apply,
    map_baseChangeLoopCompletedEnvelopingAut, adjointFormStabilizerMap_specialLinearLoopEquiv]

/-- **Matrices over `R⸨t⸩` act on `S ⊗[R] Û` through the second factor**, by their action on `Û`. -/
theorem specialLinearBaseChangeLoopAut_map_tmul [Algebra ℚ R]
    (g : SpecialLinearGroup (Fin n) R⸨X⸩) (s : S) (x : Û) :
    specialLinearBaseChangeLoopAut S hΦ hΦs a (SpecialLinearGroup.map
        (HahnSeries.mapAlgHom (Algebra.ofId R S) : R⸨X⸩ →ₐ[R] S⸨X⸩).toRingHom g) (s ⊗ₜ x) =
      s ⊗ₜ specialLinearLoopCompletedEnvelopingAut hΦ hΦs a g x := by
  rw [specialLinearBaseChangeLoopAut_apply, ← adjointFormStabilizerMap_specialLinearLoopEquiv,
    baseChangeLoopCompletedEnvelopingAut_adjointFormStabilizerMap_tmul,
    specialLinearLoopCompletedEnvelopingAut_apply]

end Action

/-! ### Loops over a finite-dimensional algebra over a field fix the centre -/

variable {K : Type*} [Field K] {n : ℕ}
  {S : Type*} [CommRing S] [Algebra K S] [Algebra ℚ S] [Module.Finite K S]
  {Φ : LinearMap.BilinForm K
    (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K n)))}
  (hΦ : Φ.lieInvariant (Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K n))))
  (hΦs : Φ.IsSymm) (a : K)

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a

/-- **Every loop of `SLₙ` with coefficients in `S` fixes the centre of `S ⊗[K] Û` pointwise**, for
every invariant symmetric form `Φ` and every central value `a`. -/
theorem baseChangeLoopCompletedEnvelopingAut_specialLinear_apply_eq_self_of_mem_center
    (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) {z : S ⊗[K] Û}
    (hz : z ∈ Subalgebra.center S (S ⊗[K] Û)) :
    baseChangeLoopCompletedEnvelopingAut S hΦ hΦs a g z = z := by
  -- If `S` is not the zero ring, then `K` has characteristic zero, since `S` contains `ℚ`.
  cases subsingleton_or_nontrivial S
  · have := Module.subsingleton S (S ⊗[K] Û)
    exact Subsingleton.elim _ _
  have := algebraRat.charZero S
  have := (algebraMap K S).charZero
  let _ : Module ℚ (S⸨X⸩ ⊗[K]
      Module.Dual K (Bialgebra.CotangentSpace K (coordinateHopfAlgebra K n))) :=
    Module.compHom _ (algebraMap ℚ K)
  refine baseChangeLoopCompletedEnvelopingAut_apply_eq_self_of_mem_center hΦ hΦs a
    (derivedSeries_one_eq_top_of_isKilling K _) ?_ hz
  rw [adjointExpSubgroup_specialLinear_eq_top]
  exact Subgroup.mem_top _

/-- **Every loop of `SLₙ` with coefficients in `S` fixes `S ⊗ Z` pointwise**, for the centre `Z` of
`Û`. -/
theorem baseChangeLoopCompletedEnvelopingRingAut_specialLinear_tmul_of_mem_center
    (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) (s : S) {z : Û}
    (hz : z ∈ Subalgebra.center K Û) :
    baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a g (s ⊗ₜ z) = s ⊗ₜ z := by
  rw [baseChangeLoopCompletedEnvelopingRingAut_apply]
  exact baseChangeLoopCompletedEnvelopingAut_specialLinear_apply_eq_self_of_mem_center hΦ hΦs a g
    (Subalgebra.mem_center_iff.2 <| Subalgebra.mem_center_iff.1 <|
      Algebra.TensorProduct.tmul_mem_center (Subalgebra.mem_center_iff.2 (mul_comm · s)) hz)

omit [Algebra ℚ S] in
/-- **Every loop of `SLₙ` with coefficients in `S` fixes `S ⊗ Z` pointwise**, for the centre `Z` of
`Û`, if `K` has characteristic zero. No `ℚ`-algebra structure on `S` is assumed: the one from `K` is
used. -/
theorem baseChangeLoopCompletedEnvelopingRingAut_specialLinear_tmul_of_mem_center_of_charZero
    [CharZero K] (g : Derivation.adjointFormStabilizer S⸨X⸩ Φ) (s : S) {z : Û}
    (hz : z ∈ Subalgebra.center K Û) :
    baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a g (s ⊗ₜ z) = s ⊗ₜ z :=
  let _ : Algebra ℚ S := Algebra.compHom S (algebraMap ℚ K)
  baseChangeLoopCompletedEnvelopingRingAut_specialLinear_tmul_of_mem_center hΦ hΦs a g s hz

omit [Algebra ℚ S] in
variable {hΦ hΦs a} in
/-- **Inner corrections for the loops of `SLₙ` with coefficients in `S` are unique**, if `K` has
characteristic zero: a derivation of `S ⊗[K] Û` has at most one inner correction for all these
loops. They form a perfect group, which fixes the centre of `S ⊗[K] Û`. -/
theorem isInnerCorrection_specialLinear_unique [CharZero K]
    {δ : derivationLieAlgebra S (S ⊗[K] Û)}
    {b b' : Derivation.adjointFormStabilizer S⸨X⸩ Φ → S ⊗[K] Û}
    (hb : derivationLieAlgebra.IsInnerCorrection
      (baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a) δ b)
    (hb' : derivationLieAlgebra.IsInnerCorrection
      (baseChangeLoopCompletedEnvelopingRingAut S hΦ hΦs a) δ b') : b = b' := by
  let : Algebra ℚ S := Algebra.compHom S (algebraMap ℚ K)
  have := isPerfect_adjointFormStabilizer_specialLinear hΦ S
  exact funext fun g ↦ hb.apply_eq_of_mem_commutator hb'
    (fun g z hz ↦ by
      rw [baseChangeLoopCompletedEnvelopingRingAut_apply,
        baseChangeLoopCompletedEnvelopingAut_specialLinear_apply_eq_self_of_mem_center hΦ hΦs a g
          hz]) Group.IsPerfect.mem_commutator

/-- **`SLₙ(S⸨t⸩)` fixes the centre of `S ⊗[K] Û` pointwise.** -/
theorem specialLinearBaseChangeLoopAut_apply_eq_self_of_mem_center
    (g : SpecialLinearGroup (Fin n) S⸨X⸩) {z : S ⊗[K] Û}
    (hz : z ∈ Subalgebra.center S (S ⊗[K] Û)) :
    specialLinearBaseChangeLoopAut S hΦ hΦs a g z = z := by
  rw [specialLinearBaseChangeLoopAut_apply,
    baseChangeLoopCompletedEnvelopingAut_specialLinear_apply_eq_self_of_mem_center hΦ hΦs a _ hz]

/-- **`SLₙ(S⸨t⸩)` fixes `S ⊗ Z` pointwise**, for the centre `Z` of `Û`. -/
theorem specialLinearBaseChangeLoopAut_tmul_of_mem_center (g : SpecialLinearGroup (Fin n) S⸨X⸩)
    (s : S) {z : Û} (hz : z ∈ Subalgebra.center K Û) :
    specialLinearBaseChangeLoopAut S hΦ hΦs a g (s ⊗ₜ z) = s ⊗ₜ z := by
  rw [specialLinearBaseChangeLoopAut_apply, ← baseChangeLoopCompletedEnvelopingRingAut_apply,
    baseChangeLoopCompletedEnvelopingRingAut_specialLinear_tmul_of_mem_center hΦ hΦs a _ s hz]

universe v

variable {hΦ hΦs a}

/-- **Twisting by loops over `S` preserves every `S`-valued central character.** For a character
`χ : Z → S` of the centre of `Û`, the modules over `S ⊗[K] Û` on which `z ∈ Z` acts as `χ z` are
stable under twisting by the matrices in `SLₙ(S⸨t⸩)`. -/
theorem isStableUnderLeftAction_relativeCentralCharacterModules_specialLinear
    (χ : Subalgebra.center K (CompletedEnveloping Φ hΦ hΦs a) →ₐ[K] S) :
    letI := ((MulSemiringAction.toRingAut (S ⊗[K] CompletedEnveloping Φ hΦ hΦs a ≃ₐ[S]
      S ⊗[K] CompletedEnveloping Φ hΦ hΦs a) (S ⊗[K] CompletedEnveloping Φ hΦ hΦs a)).comp
        (specialLinearBaseChangeLoopAut S hΦ hΦs a)).restrictScalarsMonoidalLeftAction.{v}
    (relativeCentralCharacterModules.{v} χ).IsStableUnderLeftAction
      (Discrete (SpecialLinearGroup (Fin n) S⸨X⸩)) :=
  MonoidHom.isStableUnderLeftAction_relativeCentralCharacterModules _ χ
    (fun g ↦ (specialLinearBaseChangeLoopAut S hΦ hΦs a g).commutes)
    fun g z ↦ specialLinearBaseChangeLoopAut_tmul_of_mem_center hΦ hΦs a g 1 z.property

end TauCeti.CurrentAlgebra
