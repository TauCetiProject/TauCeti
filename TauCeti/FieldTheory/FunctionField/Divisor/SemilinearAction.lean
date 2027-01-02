/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Action
public import TauCeti.FieldTheory.FunctionField.Divisor.Equiv
public import TauCeti.FieldTheory.FunctionField.Place.SemilinearAction
public import TauCeti.RepresentationTheory.Smooth.Basic

/-!
# Semilinear group actions on the divisor classes of a function field

Let a group `G` act by field automorphisms on a field `F` and compatibly on its constants `k`, as
the Galois group of the constants does on the function field of a curve over a smaller field.
Then `G` permutes the places of `F / k` (`TauCeti.Place.instMulActionSemilinear`), hence acts on the
divisors. The action preserves degrees, and carries the divisor of `z` to the divisor of `g z`. So
`G` acts on the divisor class group `Cl(F)` and on its subgroup `Cl⁰(F)` of classes of degree zero.

If `G` is a topological group and every function has an open stabilizer, then the stabilizers of
divisors and of divisor classes are open. In other words, the actions of `G` on the discrete groups
`Cl(F)` and `Cl⁰(F)`, and on the torsion subgroups `Cl⁰(F)[n]`, are continuous. For the function
field of a curve over an algebraic closure, `Cl⁰(F)[n]` is the group of `n`-torsion points of the
Jacobian with its Galois action.

## Main definitions

* `TauCeti.Divisor.instDistribMulActionSemilinear`: the action of `G` on divisors.
* `TauCeti.Divisor.instDistribMulActionSemilinearClassGroup`: the action on `Cl(F)`.
* `TauCeti.Divisor.instDistribMulActionSemilinearDegreeZero`: the action on `Cl⁰(F)`.

## Main results

* `TauCeti.Divisor.degree_semilinear_smul`, `TauCeti.Divisor.degreeClass_semilinear_smul`: degrees
  are preserved.
* `TauCeti.Divisor.principal_semilinear_smul`: `div (g z) = g • div z`.
* `TauCeti.Divisor.isSmooth_degreeZeroClassGroup`: the action on `Cl⁰(F)` is smooth when every
  function has an open stabilizer.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Sections I.4 and III.5.
* The [FLTEichlerShimura][flt-eichler-shimura] project of LeanPool, at commit `f8b9b72`, whose
  `Definitions/Def_AlgebraicCurve_BaseChangeGalois.lean` constructs the action of semilinear
  automorphisms on divisors, on the group `Pic0` of degree-zero divisor classes and on its torsion.
  The same actions are constructed here independently, on Tau Ceti's divisor group and for an
  arbitrary group; no code is copied.

[flt-eichler-shimura]: https://github.com/LeanPool/lean-pool/tree/f8b9b721d616a2cc0b22fc226e4a9e3dd6cea2d0/LeanPool/FLTEichlerShimura
-/

public section

open TauCeti.AlgebraicGeometry

namespace TauCeti.Divisor

variable {k F G : Type*} [Field k] [Field F] [Algebra k F] [Group G] [MulSemiringAction G k]
  [MulSemiringAction G F] [SMulDistribClass G k F]

/-! ### Divisors -/

open scoped AlgebraicGeometry.WeilDivisor in
/-- **A semilinear group action on a function field acts on its divisors** by moving the places. -/
noncomputable instance instDistribMulActionSemilinear : DistribMulAction G (Divisor k F) :=
  WeilDivisor.instDistribMulAction

/-- The action on divisors is transport along the semilinear automorphism given by `g`. -/
theorem semilinear_smul_eq_domCongr (g : G) (D : Divisor k F) :
    g • D = Finsupp.domCongr (Place.equivOfRingEquiv (MulSemiringAction.toRingEquiv G k g)
      (MulSemiringAction.toRingEquiv G F g) (fun c ↦ by simp [algebraMap.smul'])) D := by
  rw [WeilDivisor.smul_def, WeilDivisor.pushforward_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_eq_mapDomain]
  exact Finsupp.mapDomain_congr rfl fun P _ ↦ Place.semilinear_smul_def g P

/-- **A semilinear action preserves the degree of a divisor.** -/
@[simp]
theorem degree_semilinear_smul (g : G) (D : Divisor k F) : degree (g • D) = degree D := by
  rw [semilinear_smul_eq_domCongr, degree_domCongr_equivOfRingEquiv]

/-- **The principal divisor map is equivariant**: a semilinear action carries `div z` to
`div (g z)`. -/
@[simp]
theorem principal_semilinear_smul (hF : IsFunctionField k F) (g : G) (z : Fˣ) :
    principal hF (Units.map (MulDistribMulAction.toMonoidHom F g) z) = g • principal hF z := by
  rw [semilinear_smul_eq_domCongr, domCongr_equivOfRingEquiv_principal _ _ _ hF hF]
  exact congrArg _ (Units.ext (by simp))

/-! ### Divisor classes -/

/-- **A semilinear group action on a function field acts on its divisor class group**, by acting on
a representative divisor. -/
noncomputable instance instDistribMulActionSemilinearClassGroup (hF : IsFunctionField k F) :
    DistribMulAction G (Place.orderSystem hF).ClassGroup :=
  letI : SMul G (Place.orderSystem hF).ClassGroup := ⟨fun g ↦
    classGroupEquivOfRingEquiv (MulSemiringAction.toRingEquiv G k g)
      (MulSemiringAction.toRingEquiv G F g) (fun c ↦ by simp [algebraMap.smul']) hF hF⟩
  (Place.orderSystem hF).divisorClass_surjective.distribMulAction
    (Place.orderSystem hF).divisorClass fun g D ↦ by
      rw [semilinear_smul_eq_domCongr]
      exact (classGroupEquivOfRingEquiv_divisorClass _ _ _ hF hF D).symm

variable (hF : IsFunctionField k F) (g : G)

/-- The action on divisor classes sends the class of `D` to the class of `g • D`. -/
@[simp]
theorem semilinear_smul_divisorClass (D : Divisor k F) :
    g • (Place.orderSystem hF).divisorClass D = (Place.orderSystem hF).divisorClass (g • D) := by
  rw [semilinear_smul_eq_domCongr]
  exact classGroupEquivOfRingEquiv_divisorClass _ _ _ hF hF D

/-- A semilinear action preserves the degree of a divisor class. -/
@[simp]
theorem degreeClass_semilinear_smul (c : (Place.orderSystem hF).ClassGroup) :
    degreeClass hF (g • c) = degreeClass hF c := by
  obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
  simp

/-- **A semilinear group action on a function field acts on its degree-zero divisor class group**
`Cl⁰(F)`, by restriction of the action on `Cl(F)`. -/
noncomputable instance instDistribMulActionSemilinearDegreeZero :
    DistribMulAction G (degreeClass hF).ker :=
  letI : SMul G (degreeClass hF).ker := ⟨fun g c ↦ ⟨g • c.val, by
    rw [AddMonoidHom.mem_ker, degreeClass_semilinear_smul, AddMonoidHom.mem_ker.mp c.property]⟩⟩
  Subtype.val_injective.distribMulAction (degreeClass hF).ker.subtype fun _ _ ↦ rfl

/-- The action on `Cl⁰(F)` is the restriction of the action on `Cl(F)`. -/
@[simp]
theorem coe_semilinear_smul (c : (degreeClass hF).ker) :
    ((g • c : (degreeClass hF).ker) : (Place.orderSystem hF).ClassGroup) = g • c.val :=
  (rfl)

/-! ### Continuity -/

section Topology

variable [TopologicalSpace G]

include hF in
/-- **The stabilizer of a divisor is open** if every function has an open stabilizer. -/
theorem isOpen_stabilizer_of_forall_isOpen_stabilizer [SeparatelyContinuousMul G]
    (hopen : ∀ x : F, IsOpen (MulAction.stabilizer G x : Set G)) (D : Divisor k F) :
    IsOpen (MulAction.stabilizer G D : Set G) := by
  -- The stabilizer contains the intersection of those of the finitely many places of the support.
  have h : IsOpen ((⨅ P ∈ D.support, MulAction.stabilizer G P : Subgroup G) : Set G) := by
    simpa only [Subgroup.coe_iInf] using isOpen_biInter_finset fun P _ ↦
      Place.isOpen_stabilizer_of_forall_isOpen_stabilizer hF hopen P
  refine Subgroup.isOpen_mono (fun g hg ↦ ?_) h
  simp only [Subgroup.mem_iInf, MulAction.mem_stabilizer_iff] at hg
  exact WeilDivisor.smul_eq_self_of_forall_mem_support hg

/-- **The stabilizer of a divisor class is open** if every function has an open stabilizer. -/
theorem isOpen_stabilizer_classGroup [SeparatelyContinuousMul G]
    (hopen : ∀ x : F, IsOpen (MulAction.stabilizer G x : Set G))
    (c : (Place.orderSystem hF).ClassGroup) : IsOpen (MulAction.stabilizer G c : Set G) := by
  obtain ⟨D, rfl⟩ := (Place.orderSystem hF).divisorClass_surjective c
  refine Subgroup.isOpen_mono (fun g hg ↦ ?_)
    (isOpen_stabilizer_of_forall_isOpen_stabilizer hF hopen D)
  rw [MulAction.mem_stabilizer_iff] at hg ⊢
  rw [semilinear_smul_divisorClass, hg]

/-- **The action on `Cl⁰(F)` is smooth** if every function has an open stabilizer. With the discrete
topology on `Cl⁰(F)`, this says that the action is continuous. It passes to the representation
`Representation.torsionByIdeal` of `G` on the `n`-torsion of `Cl⁰(F)`. -/
theorem isSmooth_degreeZeroClassGroup [SeparatelyContinuousMul G]
    (hopen : ∀ x : F, IsOpen (MulAction.stabilizer G x : Set G)) :
    (Representation.ofDistribMulAction ℤ G (degreeClass hF).ker).IsSmooth := by
  refine ⟨fun c ↦ ?_⟩
  convert isOpen_stabilizer_classGroup hF hopen c.val using 2
  ext g
  simp [Subtype.ext_iff]

end Topology

end TauCeti.Divisor
