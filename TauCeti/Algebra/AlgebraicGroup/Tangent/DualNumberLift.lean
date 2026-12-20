/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint
public import TauCeti.GroupTheory.MonoidHom.LiftThrough
import TauCeti.RepresentationTheory.Homological.GroupCohomology.CocycleOrbit
import TauCeti.Algebra.Group.Semiconj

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

For `G = GL_n` this is `TauCeti.DualNumberLift.cocycleEquiv`, which uses matrices. The general case
applies to parameters with values in a dual group or in an `L`-group.

As in `TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint`, the points have values in
`Bialgebra.CounitAlgebra R A B`, which is `B` with the `A`-algebra structure of the identity point.

## Main declarations

* `TauCeti.HopfAlgebra.PointDualNumberLift`: lifts of `φ`, with the conjugation action
  of the group `TauCeti.tangentKer R A B` of the points `1 + ε x`.
* `MonoidHom.adRep`: the adjoint representation of `Γ` through `φ`.
* `TauCeti.HopfAlgebra.PointDualNumberLift.cocycleEquiv`: lifts are the `1`-cocycles of the adjoint
  representation.
* `TauCeti.HopfAlgebra.PointDualNumberLift.coe_cocycleEquiv_symm_smul`: the effect of conjugation.
* `TauCeti.HopfAlgebra.PointDualNumberLift.smul_eq_self_iff_mem_invariants`: a lift's stabilizer
  is `H⁰`.
* `TauCeti.HopfAlgebra.PointDualNumberDeformation.equivH1`: first-order deformations are the
  orbits of lifts, are `H¹`.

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

/-- A **dual number lift** of `φ : Γ →* G(B)`: a homomorphism `Γ →* G(B[ε])` that reduces to `φ`
modulo `ε`. -/
abbrev PointDualNumberLift (φ : Γ →* WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)) :=
  MonoidHom.LiftThrough (E := Gε) (dualNumberReduction R A B) φ

namespace PointDualNumberLift

variable {φ : Γ →* WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)}

/-- Tangent points act on lifts by conjugation through the reduction kernel. -/
noncomputable instance : MulAction (tangentKer R A B) (PointDualNumberLift φ) :=
  MonoidHom.LiftThrough.conjugation (tangentKer_def R A B).le

@[simp]
theorem toHom_smul (t : tangentKer R A B) (σ : PointDualNumberLift φ) (γ : Γ) :
    (t • σ).toHom γ = t.val * σ.toHom γ * t.val⁻¹ :=
  MonoidHom.LiftThrough.conjugation_toHom_smul (tangentKer_def R A B).le t σ γ

theorem mul_dualNumberConstantPoint_inv_mem (σ : PointDualNumberLift φ) (γ : Γ) :
    σ.toHom γ * (dualNumberConstantPoint R A B (φ γ))⁻¹ ∈ tangentKer R A B := by
  rw [tangentKer_def, ← div_eq_mul_inv (G := Gε), MonoidHom.div_mem_ker_iff,
    dualNumberReduction_dualNumberConstantPoint]
  simpa only [MonoidHom.comp_apply] using DFunLike.congr_fun σ.comp_toHom γ

/-- The tangent vector `c(γ)` with `σ(γ) = (1 + ε c(γ)) φ(γ)`. -/
noncomputable def cocycleFun (σ : PointDualNumberLift φ) (γ : Γ) :
    Derivation R A (Bialgebra.CounitAlgebra R A B) :=
  ((derivationMulEquivTangentKer R A B).symm ⟨_, σ.mul_dualNumberConstantPoint_inv_mem γ⟩).toAdd

theorem tangentPoint_cocycleFun_mul_dualNumberConstantPoint (σ : PointDualNumberLift φ) (γ : Γ) :
    (derivationMulEquivTangentKer R A B (.ofAdd (σ.cocycleFun γ))).val *
      dualNumberConstantPoint R A B (φ γ) = σ.toHom γ := by
  rw [cocycleFun, ofAdd_toAdd, MulEquiv.apply_symm_apply]
  exact inv_mul_cancel_right (G := Gε) _ _

/-- The value of the cocycle of `σ` at `γ` is determined by `σ(γ) = (1 + ε x) φ(γ)`. -/
theorem cocycleFun_eq_iff (σ : PointDualNumberLift φ) (γ : Γ)
    (x : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    σ.cocycleFun γ = x ↔
      σ.toHom γ = (derivationMulEquivTangentKer R A B (.ofAdd x)).val *
        dualNumberConstantPoint R A B (φ γ) := by
  rw [← tangentPoint_cocycleFun_mul_dualNumberConstantPoint]
  constructor
  · intro hx
    rw [hx]
  · intro hx
    let c := dualNumberConstantPoint R A B (φ γ)
    have hc : (derivationMulEquivTangentKer R A B (.ofAdd (σ.cocycleFun γ))).val =
        (derivationMulEquivTangentKer R A B (.ofAdd x)).val :=
      (mul_inv_cancel_right (G := Gε) _ c).symm.trans
        ((congrArg (fun z : Gε ↦ z * c⁻¹) hx).trans (mul_inv_cancel_right (G := Gε) _ c))
    rwa [Subtype.val_inj, EmbeddingLike.apply_eq_iff_eq, EmbeddingLike.apply_eq_iff_eq] at hc

/-- The product of two points `(1 + ε x) g` and `(1 + ε y) h` is `(1 + ε (Ad(g) y + x)) (g h)`. -/
private theorem tangentPoint_mul_constantPoint_mul
    (x y : Derivation R A (Bialgebra.CounitAlgebra R A B))
    (g h : WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)) :
    (derivationMulEquivTangentKer R A B (.ofAdd x)).val * dualNumberConstantPoint R A B g *
        ((derivationMulEquivTangentKer R A B (.ofAdd y)).val * dualNumberConstantPoint R A B h) =
      (derivationMulEquivTangentKer R A B (.ofAdd (y.adDerivation B g + x))).val *
        dualNumberConstantPoint R A B (g * h) := by
  rw [add_comm, ofAdd_add, map_mul, map_mul]
  exact SemiconjBy.mul_mul_mul_comm (S := Gε)
    (by simpa only [SemiconjBy] using Derivation.dualNumberConstantPoint_mul_tangentPoint y g) _ _

theorem cocycleFun_mul (σ : PointDualNumberLift φ) (γ δ : Γ) :
    σ.cocycleFun (γ * δ) = (σ.cocycleFun δ).adDerivation B (φ γ) + σ.cocycleFun γ := by
  rw [cocycleFun_eq_iff, σ.toHom.map_mul, φ.map_mul,
    ← tangentPoint_cocycleFun_mul_dualNumberConstantPoint,
    ← tangentPoint_cocycleFun_mul_dualNumberConstantPoint]
  exact tangentPoint_mul_constantPoint_mul _ _ _ _

end PointDualNumberLift

/-- The first-order deformations of `φ`: the dual number lifts up to conjugation by the points
`1 + ε x`. -/
abbrev PointDualNumberDeformation (φ : Γ →* WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)) :=
  MulAction.orbitRel.Quotient (tangentKer R A B) (PointDualNumberLift φ)

end Lift

/-! ### The comparison with group cohomology -/

section Cohomology

variable {R : Type*} {A B Γ : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A] [CommRing B]
  [Algebra R B] [Group Γ]

/-- The adjoint representation of `Γ` on `Lie(G)(B)` through `φ : Γ →* G(B)`. -/
noncomputable abbrev _root_.MonoidHom.adRep
    (φ : Γ →* WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)) : Rep.{u} B Γ :=
  Rep.of ((Derivation.adRepresentation B).comp φ)

/-- The adjoint action of a homomorphism acts by the adjoint derivation at its value. -/
theorem _root_.MonoidHom.adRep_ρ_apply
    (φ : Γ →* WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)) (γ : Γ)
    (x : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    φ.adRep.ρ γ x = x.adDerivation B (φ γ) := by
  simp only [MonoidHom.adRep, MonoidHom.comp_apply, Derivation.adRepresentation_apply]

namespace PointDualNumberLift

variable {φ : Γ →* WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)}

variable (φ) in
/-- **Lifts are cocycles.** The `1`-cocycles `c` of the adjoint representation correspond to the
dual number lifts `γ ↦ (1 + ε c(γ)) φ(γ)` of `φ`. -/
noncomputable def cocycleEquiv : cocycles₁ φ.adRep ≃ PointDualNumberLift φ where
  toFun c :=
    { toHom := MonoidHom.mk' (fun γ ↦ (derivationMulEquivTangentKer R A B (.ofAdd (c γ))).val *
          dualNumberConstantPoint R A B (φ γ)) fun γ δ ↦ by
        have hc : c (γ * δ) = (c δ).adDerivation B (φ γ) + c γ := by
          simpa using (mem_cocycles₁_iff (A := φ.adRep) _).1 c.property γ δ
        rw [hc, φ.map_mul]
        exact (tangentPoint_mul_constantPoint_mul _ _ _ _).symm
      comp_toHom := by
        ext1 γ
        simp only [MonoidHom.comp_apply, MonoidHom.mk'_apply, map_mul,
          dualNumberReduction_tangentKer, one_mul, dualNumberReduction_dualNumberConstantPoint] }
  invFun σ := ⟨σ.cocycleFun, (mem_cocycles₁_iff (A := φ.adRep) _).2 fun γ δ ↦ by
    simpa using σ.cocycleFun_mul γ δ⟩
  left_inv c := cocycles₁_ext fun γ ↦ (cocycleFun_eq_iff _ γ _).2 rfl
  right_inv σ := MonoidHom.LiftThrough.ext fun γ ↦
    σ.tangentPoint_cocycleFun_mul_dualNumberConstantPoint γ

@[simp]
theorem toHom_cocycleEquiv_apply (c : cocycles₁ φ.adRep) (γ : Γ) :
    (cocycleEquiv φ c).toHom γ =
      (derivationMulEquivTangentKer R A B (.ofAdd (c γ))).val *
        dualNumberConstantPoint R A B (φ γ) :=
  (rfl)

@[simp]
theorem cocycleEquiv_symm_apply (σ : PointDualNumberLift φ) (γ : Γ) :
    (cocycleEquiv φ).symm σ γ = σ.cocycleFun γ :=
  (rfl)

/-- The cocycle of the lift of a cocycle `c` is `c`. -/
@[simp]
theorem cocycleFun_cocycleEquiv (c : cocycles₁ φ.adRep) (γ : Γ) :
    (cocycleEquiv φ c).cocycleFun γ = c γ := by
  rw [← cocycleEquiv_symm_apply, Equiv.symm_apply_apply]

/-- Conjugation by `1 + ε x` subtracts the coboundary of `x` from the cocycle of a lift. -/
theorem coe_cocycleEquiv_symm_smul (σ : PointDualNumberLift φ)
    (x : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    ⇑((cocycleEquiv φ).symm (derivationMulEquivTangentKer R A B (.ofAdd x) • σ)) =
      (cocycleEquiv φ).symm σ - (d₀₁.{u, u} φ.adRep).hom x := by
  funext γ
  have h : σ.cocycleFun γ - (x.adDerivation B (φ γ) - x) =
      x + (σ.cocycleFun γ + (-x).adDerivation B (φ γ)) := by
    rw [← Derivation.adRepresentation_apply, ← Derivation.adRepresentation_apply, map_neg]
    abel
  rw [cocycleEquiv_symm_apply, Pi.sub_apply, cocycleEquiv_symm_apply, d₀₁_hom_apply,
    MonoidHom.adRep_ρ_apply]
  refine ((cocycleFun_eq_iff _ γ _).2 ?_).trans h.symm
  have hx := (-x).dualNumberConstantPoint_mul_tangentPoint (φ γ)
  rw [ofAdd_neg, map_inv, Subgroup.coe_inv] at hx
  rw [toHom_smul, ← tangentPoint_cocycleFun_mul_dualNumberConstantPoint,
    ofAdd_add, ofAdd_add, map_mul, map_mul]
  exact SemiconjBy.mul_mul_right_comm
    (S := WithConv (A →ₐ[R] DualNumber (Bialgebra.CounitAlgebra R A B)))
    (by simpa only [SemiconjBy] using hx) _ _

/-- **Infinitesimal automorphisms.** The point `1 + ε x` centralizes a lift exactly when `x` is an
invariant of the adjoint representation. -/
theorem smul_eq_self_iff_mem_invariants (σ : PointDualNumberLift φ)
    (x : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    derivationMulEquivTangentKer R A B (.ofAdd x) • σ = σ ↔ x ∈ φ.adRep.ρ.invariants := by
  rw [← (cocycleEquiv φ).symm.apply_eq_iff_eq, DFunLike.ext'_iff, coe_cocycleEquiv_symm_smul,
    sub_eq_self, ← d₀₁_ker_eq_invariants, LinearMap.mem_ker]

private theorem tangentPoint_surjective :
    Function.Surjective (fun x : Derivation R A (Bialgebra.CounitAlgebra R A B) ↦
      derivationMulEquivTangentKer R A B (.ofAdd x)) := by
  intro t
  obtain ⟨x, rfl⟩ := (derivationMulEquivTangentKer R A B).surjective t
  exact ⟨x.toAdd, rfl⟩

/-- Two lifts are conjugate by a point `1 + ε x` exactly when their cocycles differ by a
coboundary. -/
theorem orbitRel_iff (σ τ : PointDualNumberLift φ) :
    MulAction.orbitRel (tangentKer R A B) (PointDualNumberLift φ) σ τ ↔
      H1π φ.adRep ((cocycleEquiv φ).symm σ) = H1π φ.adRep ((cocycleEquiv φ).symm τ) := by
  exact orbitRel_iff_H1π_eq (cocycleEquiv φ) _ tangentPoint_surjective
    coe_cocycleEquiv_symm_smul σ τ

end PointDualNumberLift

namespace PointDualNumberDeformation

open PointDualNumberLift

variable (φ : Γ →* WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B))

/-- **First-order deformations are `H¹`.** The first-order deformations of `φ` correspond to the
classes in `H¹(Γ, Lie(G)(B))`. -/
noncomputable def equivH1 : PointDualNumberDeformation φ ≃ H1 φ.adRep :=
  orbitEquivH1 (cocycleEquiv φ) _ tangentPoint_surjective coe_cocycleEquiv_symm_smul

@[simp]
theorem equivH1_mk (σ : PointDualNumberLift φ) :
    equivH1 φ (Quotient.mk'' σ) = H1π φ.adRep ((cocycleEquiv φ).symm σ) :=
  orbitEquivH1_mk (cocycleEquiv φ) _ tangentPoint_surjective coe_cocycleEquiv_symm_smul σ

@[simp]
theorem equivH1_symm_H1π (c : cocycles₁ φ.adRep) :
    (equivH1 φ).symm (H1π φ.adRep c) = Quotient.mk'' (cocycleEquiv φ c) :=
  (equivH1 φ).symm_apply_eq.2 (by rw [equivH1_mk, Equiv.symm_apply_apply])

end PointDualNumberDeformation

end Cohomology

end TauCeti.HopfAlgebra
