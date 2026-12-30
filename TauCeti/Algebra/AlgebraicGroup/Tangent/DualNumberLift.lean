/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Rep
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Crossed
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Orbit

/-!
# Dual number lifts of a homomorphism into an affine group

Let `G = Spec A` be an affine group over a commutative ring `R`, let `B` be a commutative
`R`-algebra and let `φ : Γ →* G(B)` be a homomorphism from an abstract group. A *dual number lift*
of `φ` is a homomorphism `Γ →* G(B[ε])` that reduces to `φ` modulo `ε`.

Each point of `G(B[ε])` over `g ∈ G(B)` is `(1 + ε x) g` for a unique tangent vector `x` at the
identity, and `g (1 + ε x) = (1 + ε Ad(g) x) g`. So the lifts `γ ↦ (1 + ε c(γ)) φ(γ)` correspond to
the `1`-cocycles `c` of `Γ` with values in `Lie(G)(B)`, where `Γ` acts through `φ` and the adjoint
representation. Conjugation of a lift by `1 + ε x` subtracts the coboundary of `x` from its cocycle.
Hence the orbits of lifts are the classes in `H¹(Γ, Lie(G)(B))`, and the elements `1 + ε x` that
centralize a lift are the invariants `H⁰(Γ, Lie(G)(B))`.

The correspondence is `MonoidHom.LiftThrough.crossedCocycleEquiv` for the reduction modulo `ε` and
the constant lift `γ ↦ φ(γ)`, transported along the isomorphism `x ↦ 1 + ε x` from `Lie(G)(B)`
to the kernel. For `G = GL_n` this is `TauCeti.DualNumberLift.cocycleEquiv`, which uses matrices and
comes from the same general theorem. The general case applies to parameters with values in a dual
group or in an `L`-group.

As in `TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint`, the points have values in
`Bialgebra.CounitAlgebra R A B`, which is `B` with the `A`-algebra structure of the identity point.

## Main declarations

* `TauCeti.HopfAlgebra.PointDualNumberLift`: lifts of `φ`, with the conjugation action
  of the group `TauCeti.tangentKer R A B` of the points `1 + ε x`.
* `TauCeti.HopfAlgebra.PointDualNumberLift.crossedCocycleEquiv`: lifts are the crossed cocycles with
  values in `TauCeti.tangentKer R A B`.
* `TauCeti.HopfAlgebra.PointDualNumberLift.cocycleEquiv`: lifts are the `1`-cocycles of the adjoint
  representation.
* `TauCeti.HopfAlgebra.PointDualNumberLift.cocycleFun_smul`: conjugation on cocycle values.
* `TauCeti.HopfAlgebra.PointDualNumberLift.coe_cocycleEquiv_symm_smul`: conjugation on cocycles.
* `TauCeti.HopfAlgebra.PointDualNumberLift.smul_eq_self_iff_mem_invariants`: a lift's stabilizer
  is `H⁰`.
* `TauCeti.HopfAlgebra.PointDualNumberDeformation.equivH1`: the first-order
  deformations, which are the orbits of lifts, correspond to the classes in `H¹(Γ, Lie(G)(B))`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.2.
* B. Mazur, *Deforming Galois representations*, in: Galois groups over `ℚ`, Springer, 1989, §1.6.
-/

public section

open TrivSqZeroExt WithConv groupCohomology

namespace TauCeti.HopfAlgebra

universe u

section Lift

variable {R A B Γ : Type*} [CommSemiring R] [CommSemiring A] [HopfAlgebra R A] [CommSemiring B]
  [Algebra R B] [Monoid Γ]

/-- The group `G(B[ε])`. -/
local notation "Gε" => WithConv (A →ₐ[R] DualNumber (Bialgebra.CounitAlgebra R A B))

/-- The constant points of `φ` reduce to `φ` modulo `ε`. -/
theorem dualNumberReduction_comp_dualNumberConstantPoint_comp
    (φ : Γ →* WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)) :
    (dualNumberReduction R A B).comp ((dualNumberConstantPoint R A B).comp φ) = φ := by
  rw [← MonoidHom.comp_assoc, dualNumberReduction_comp_dualNumberConstantPoint, MonoidHom.id_comp]

/-- A **dual number lift** of `φ : Γ →* G(B)`: a homomorphism `Γ →* G(B[ε])` that reduces to `φ`
modulo `ε`. -/
abbrev PointDualNumberLift (φ : Γ →* WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)) :=
  MonoidHom.LiftThrough (E := Gε) (dualNumberReduction R A B) φ

namespace PointDualNumberLift

variable {φ : Γ →* WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)}

/-- Tangent points act on lifts by conjugation through the reduction kernel. -/
noncomputable instance : MulAction (tangentKer R A B) (PointDualNumberLift φ) :=
  MonoidHom.LiftThrough.conjugation (tangentKer_def R A B).le

/-- The action of a tangent point on a lift is conjugation of its values. -/
@[simp]
theorem coe_smul_apply (t : tangentKer R A B) (σ : PointDualNumberLift φ) (γ : Γ) :
    (t • σ).val γ = t.val * σ.val γ * t.val⁻¹ :=
  MonoidHom.LiftThrough.conjugation_coe_smul_apply (tangentKer_def R A B).le t σ γ

variable (φ) in
/-- The lifts of `φ` are the crossed cocycles with values in the group of the points `1 + ε x`, on
which `Γ` acts by conjugation with the constant points of `φ`. -/
noncomputable def crossedCocycleEquiv :
    CrossedCocycle ((MulAut.conjNormal : Gε →* MulAut (tangentKer R A B)).comp
      ((dualNumberConstantPoint R A B).comp φ)) ≃ PointDualNumberLift φ :=
  MonoidHom.LiftThrough.crossedCocycleEquiv (tangentKer_def R A B)
    (dualNumberReduction_comp_dualNumberConstantPoint_comp φ)

/-- The lift of a crossed cocycle `c` has the value `c(γ) φ(γ)` at `γ`. -/
@[simp]
theorem coe_crossedCocycleEquiv_apply
    (c : CrossedCocycle ((MulAut.conjNormal : Gε →* MulAut (tangentKer R A B)).comp
      ((dualNumberConstantPoint R A B).comp φ))) (γ : Γ) :
    (crossedCocycleEquiv φ c).val γ = (c γ).val * dualNumberConstantPoint R A B (φ γ) := by
  rw [crossedCocycleEquiv, MonoidHom.LiftThrough.coe_crossedCocycleEquiv_apply,
    MonoidHom.comp_apply]

/-- The crossed cocycle of a lift `σ` has the value `σ(γ) φ(γ)⁻¹` at `γ`. -/
@[simp]
theorem coe_crossedCocycleEquiv_symm_apply (σ : PointDualNumberLift φ) (γ : Γ) :
    ((crossedCocycleEquiv φ).symm σ γ).val =
      σ.val γ * (dualNumberConstantPoint R A B (φ γ))⁻¹ := by
  rw [crossedCocycleEquiv, MonoidHom.LiftThrough.coe_crossedCocycleEquiv_symm_apply,
    MonoidHom.comp_apply]

/-- Conjugation of a lift by a tangent point is gauge of its crossed cocycle. -/
theorem crossedCocycleEquiv_symm_smul (t : tangentKer R A B) (σ : PointDualNumberLift φ) :
    (crossedCocycleEquiv φ).symm (t • σ) = t • (crossedCocycleEquiv φ).symm σ := by
  rw [crossedCocycleEquiv]
  exact MonoidHom.LiftThrough.crossedCocycleEquiv_symm_smul (tangentKer_def R A B)
    (dualNumberReduction_comp_dualNumberConstantPoint_comp φ) t σ

/-- The tangent vector `c(γ)` with `σ(γ) = (1 + ε c(γ)) φ(γ)`. -/
noncomputable def cocycleFun (σ : PointDualNumberLift φ) (γ : Γ) :
    Derivation R A (Bialgebra.CounitAlgebra R A B) :=
  ((derivationMulEquivTangentKer R A B).symm ((crossedCocycleEquiv φ).symm σ γ)).toAdd

/-- The tangent point of the cocycle of a lift is the value of its crossed cocycle. -/
theorem derivationMulEquivTangentKer_cocycleFun (σ : PointDualNumberLift φ) (γ : Γ) :
    derivationMulEquivTangentKer R A B (.ofAdd (σ.cocycleFun γ)) =
      (crossedCocycleEquiv φ).symm σ γ := by
  rw [cocycleFun, ofAdd_toAdd, MulEquiv.apply_symm_apply]

/-- A lift is recovered from its cocycle: `(1 + ε c(γ)) φ(γ) = σ(γ)`. -/
@[simp]
theorem tangentPoint_cocycleFun_mul_dualNumberConstantPoint (σ : PointDualNumberLift φ) (γ : Γ) :
    (derivationMulEquivTangentKer R A B (.ofAdd (σ.cocycleFun γ))).val *
      dualNumberConstantPoint R A B (φ γ) = σ.val γ := by
  rw [derivationMulEquivTangentKer_cocycleFun, coe_crossedCocycleEquiv_symm_apply]
  exact inv_mul_cancel_right (G := Gε) _ _

/-- The value of the cocycle of `σ` at `γ` is determined by `σ(γ) = (1 + ε x) φ(γ)`. -/
theorem cocycleFun_eq_iff (σ : PointDualNumberLift φ) (γ : Γ)
    (x : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    σ.cocycleFun γ = x ↔
      σ.val γ = (derivationMulEquivTangentKer R A B (.ofAdd x)).val *
        dualNumberConstantPoint R A B (φ γ) := by
  rw [← tangentPoint_cocycleFun_mul_dualNumberConstantPoint]
  constructor
  · intro hx
    rw [hx]
  · intro hx
    exact WithConv.tangentPoint_mul_dualNumberConstantPoint_injective (φ γ) hx

/-- The cocycle of a lift satisfies the `1`-cocycle identity `c(γδ) = Ad(φ γ) c(δ) + c(γ)` of the
adjoint representation. -/
theorem cocycleFun_mul (σ : PointDualNumberLift φ) (γ δ : Γ) :
    σ.cocycleFun (γ * δ) = (σ.cocycleFun δ).adDerivation B (φ γ) + σ.cocycleFun γ := by
  apply Multiplicative.ofAdd.injective
  apply (derivationMulEquivTangentKer R A B).injective
  rw [add_comm, ofAdd_add, map_mul, derivationMulEquivTangentKer_cocycleFun,
    Derivation.derivationMulEquivTangentKer_adDerivation, CrossedCocycle.apply_mul]
  simp only [derivationMulEquivTangentKer_cocycleFun, MonoidHom.comp_apply]

/-- The cocycle of a lift vanishes at `1`. -/
@[simp]
theorem cocycleFun_one (σ : PointDualNumberLift φ) : σ.cocycleFun 1 = 0 := by
  rw [cocycleFun_eq_iff]
  simp

end PointDualNumberLift

/-- The first-order deformations of `φ`: the dual number lifts up to conjugation by the points
`1 + ε x`. -/
abbrev PointDualNumberDeformation (φ : Γ →* WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)) :=
  MonoidHom.LiftThrough.ConjClasses (E := Gε) (dualNumberReduction R A B) φ
    (K := tangentKer R A B) (tangentKer_def R A B).le

end Lift

/-! ### The comparison with group cohomology -/

section Adjoint

universe v w

variable {R Γ : Type*} {A : Type v} {B : Type w} [CommRing R] [CommRing A] [HopfAlgebra R A]
  [CommRing B] [Algebra R B]

section

variable [Monoid Γ]

namespace PointDualNumberLift

variable {φ : Γ →* WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)}

/-- Conjugating a lift by a tangent point subtracts the corresponding coboundary. -/
@[simp]
theorem cocycleFun_smul (σ : PointDualNumberLift φ)
    (x : Derivation R A (Bialgebra.CounitAlgebra R A B)) (γ : Γ) :
    (derivationMulEquivTangentKer R A B (.ofAdd x) • σ).cocycleFun γ =
      σ.cocycleFun γ - (x.adDerivation B (φ γ) - x) := by
  have h : σ.cocycleFun γ - (x.adDerivation B (φ γ) - x) =
      x + σ.cocycleFun γ - x.adDerivation B (φ γ) := by abel
  rw [h, cocycleFun, crossedCocycleEquiv_symm_smul,
    CrossedCocycle.smul_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
    ← Derivation.derivationMulEquivTangentKer_adDerivation]
  simp only [map_mul, map_inv, MulEquiv.symm_apply_apply, toAdd_mul, toAdd_inv, toAdd_ofAdd,
    cocycleFun, sub_eq_add_neg]

end PointDualNumberLift

end

namespace PointDualNumberLift

variable [Group Γ]

variable {φ : Γ →* WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)}

/-- **Infinitesimal automorphisms.** The point `1 + ε x` centralizes a lift exactly when `x` is an
invariant of the adjoint representation. -/
theorem smul_eq_self_iff_mem_invariants (σ : PointDualNumberLift φ)
    (x : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    derivationMulEquivTangentKer R A B (.ofAdd x) • σ = σ ↔ x ∈ φ.adRep.ρ.invariants := by
  have key : derivationMulEquivTangentKer R A B (.ofAdd x) • σ = σ ↔
      ∀ γ, (derivationMulEquivTangentKer R A B (.ofAdd x) • σ).cocycleFun γ = σ.cocycleFun γ := by
    refine ⟨fun h γ ↦ by rw [h], fun h ↦ MonoidHom.LiftThrough.ext fun γ ↦ ?_⟩
    rw [← tangentPoint_cocycleFun_mul_dualNumberConstantPoint (_ • σ) γ,
      ← tangentPoint_cocycleFun_mul_dualNumberConstantPoint σ γ, h γ]
  rw [key, Representation.mem_invariants]
  refine forall_congr' fun γ ↦ ?_
  rw [cocycleFun_smul, sub_eq_self, sub_eq_zero, MonoidHom.adRep_ρ_apply]

end PointDualNumberLift

end Adjoint

section Cocycles

universe v

variable {R : Type*} {A : Type v} {B Γ : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]
  [CommRing B] [Algebra R B] [Group Γ]

namespace PointDualNumberLift

variable {φ : Γ →* WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)}

variable (φ) in
/-- **Lifts are cocycles.** The `1`-cocycles `c` of the adjoint representation correspond to the
dual number lifts `γ ↦ (1 + ε c(γ)) φ(γ)` of `φ`. -/
noncomputable def cocycleEquiv : cocycles₁ φ.adRep ≃ PointDualNumberLift φ :=
  MonoidHom.LiftThrough.cocycles₁Equiv (tangentKer_def R A B)
    (dualNumberReduction_comp_dualNumberConstantPoint_comp φ) (derivationMulEquivTangentKer R A B)
    fun γ x ↦ by
      rw [MonoidHom.adRep_ρ_apply, Derivation.derivationMulEquivTangentKer_adDerivation,
        MonoidHom.comp_apply]

/-- The lift of a cocycle `c` has the value `(1 + ε c(γ)) φ(γ)` at `γ`. -/
@[simp]
theorem coe_cocycleEquiv_apply (c : cocycles₁ φ.adRep) (γ : Γ) :
    (cocycleEquiv φ c).val γ =
      (derivationMulEquivTangentKer R A B (.ofAdd (c γ))).val *
        dualNumberConstantPoint R A B (φ γ) :=
  MonoidHom.LiftThrough.coe_cocycles₁Equiv_apply ..

/-- The cocycle that corresponds to a lift `σ` is `σ.cocycleFun`. -/
@[simp]
theorem cocycleEquiv_symm_apply (σ : PointDualNumberLift φ) (γ : Γ) :
    (cocycleEquiv φ).symm σ γ = σ.cocycleFun γ := by
  rw [cocycleEquiv, MonoidHom.LiftThrough.cocycles₁Equiv_symm_apply, cocycleFun,
    crossedCocycleEquiv]

/-- The cocycle of the lift of a cocycle `c` is `c`. -/
@[simp]
theorem cocycleFun_cocycleEquiv (c : cocycles₁ φ.adRep) (γ : Γ) :
    (cocycleEquiv φ c).cocycleFun γ = c γ := by
  rw [← cocycleEquiv_symm_apply, Equiv.symm_apply_apply]

/-- Conjugation by `1 + ε x` subtracts the coboundary of `x` from the cocycle of a lift. -/
theorem coe_cocycleEquiv_symm_smul (σ : PointDualNumberLift φ)
    (x : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    ⇑((cocycleEquiv φ).symm (derivationMulEquivTangentKer R A B (.ofAdd x) • σ)) =
      (cocycleEquiv φ).symm σ - (d₀₁ φ.adRep).hom x :=
  MonoidHom.LiftThrough.coe_cocycles₁Equiv_symm_smul ..

end PointDualNumberLift

end Cocycles

section Cohomology

variable {R : Type*} {A B Γ : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A] [CommRing B]
  [Algebra R B] [Group Γ]

namespace PointDualNumberLift

variable {φ : Γ →* WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)}

/-- Two lifts are conjugate by a point `1 + ε x` exactly when their cocycles differ by a
coboundary. -/
theorem orbitRel_iff (σ τ : PointDualNumberLift φ) :
    MulAction.orbitRel (tangentKer R A B) (PointDualNumberLift φ) σ τ ↔
      H1π φ.adRep ((cocycleEquiv φ).symm σ) = H1π φ.adRep ((cocycleEquiv φ).symm τ) := by
  exact orbitRel_iff_H1π_eq (cocycleEquiv φ) _
    ((derivationMulEquivTangentKer R A B).surjective.comp Multiplicative.ofAdd.surjective)
    coe_cocycleEquiv_symm_smul σ τ

end PointDualNumberLift

namespace PointDualNumberDeformation

open PointDualNumberLift

variable (φ : Γ →* WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B))

/-- **First-order deformations are `H¹`.** The first-order deformations of `φ` correspond to the
classes in `H¹(Γ, Lie(G)(B))`. -/
noncomputable def equivH1 : PointDualNumberDeformation φ ≃ H1 φ.adRep :=
  orbitEquivH1 (cocycleEquiv φ) _
    ((derivationMulEquivTangentKer R A B).surjective.comp Multiplicative.ofAdd.surjective)
    coe_cocycleEquiv_symm_smul

/-- The deformation class of a lift goes to the class of its cocycle. -/
@[simp]
theorem equivH1_mk (σ : PointDualNumberLift φ) :
    equivH1 φ (Quotient.mk'' σ) = H1π φ.adRep ((cocycleEquiv φ).symm σ) :=
  orbitEquivH1_mk (cocycleEquiv φ) _
    ((derivationMulEquivTangentKer R A B).surjective.comp Multiplicative.ofAdd.surjective)
    coe_cocycleEquiv_symm_smul σ

/-- The class of a cocycle `c` comes from the deformation class of the lift of `c`. -/
@[simp]
theorem equivH1_symm_H1π (c : cocycles₁ φ.adRep) :
    (equivH1 φ).symm (H1π φ.adRep c) = Quotient.mk'' (cocycleEquiv φ c) :=
  orbitEquivH1_symm_H1π (cocycleEquiv φ) _
    ((derivationMulEquivTangentKer R A B).surjective.comp Multiplicative.ofAdd.surjective)
    coe_cocycleEquiv_symm_smul c

end PointDualNumberDeformation

end Cohomology

end TauCeti.HopfAlgebra
