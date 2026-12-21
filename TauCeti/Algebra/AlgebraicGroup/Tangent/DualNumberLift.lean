/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint
public import TauCeti.Algebra.Group.Hom.Lift.Through
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Orbit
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
* `TauCeti.HopfAlgebra.PointDualNumberLift.cocycleFun_smul`: conjugation on cocycle values.
* `TauCeti.HopfAlgebra.PointDualNumberLift.coe_cocycleEquiv_symm_smul`: conjugation on cocycles.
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
  exact MonoidHom.LiftThrough.apply_toHom σ γ

/-- The tangent vector `c(γ)` with `σ(γ) = (1 + ε c(γ)) φ(γ)`. -/
noncomputable def cocycleFun (σ : PointDualNumberLift φ) (γ : Γ) :
    Derivation R A (Bialgebra.CounitAlgebra R A B) :=
  ((derivationMulEquivTangentKer R A B).symm ⟨_, σ.mul_dualNumberConstantPoint_inv_mem γ⟩).toAdd

@[simp]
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
    exact WithConv.tangentPoint_mul_dualNumberConstantPoint_injective (φ γ) hx

theorem cocycleFun_mul (σ : PointDualNumberLift φ) (γ δ : Γ) :
    σ.cocycleFun (γ * δ) = (σ.cocycleFun δ).adDerivation B (φ γ) + σ.cocycleFun γ := by
  rw [cocycleFun_eq_iff, σ.toHom.map_mul, φ.map_mul,
    ← tangentPoint_cocycleFun_mul_dualNumberConstantPoint,
    ← tangentPoint_cocycleFun_mul_dualNumberConstantPoint]
  exact Derivation.tangentPoint_mul_dualNumberConstantPoint_mul _ _ _ _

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

/-- The adjoint representation of `Γ` on `Lie(G)(B)` through `φ : Γ →* G(B)`. -/
noncomputable abbrev _root_.MonoidHom.adRep
    (φ : Γ →* WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)) : Rep.{max v w} B Γ :=
  Rep.of ((Derivation.adRepresentation B).comp φ)

/-- The adjoint action of a homomorphism acts by the adjoint derivation at its value. -/
-- For directed rewrites. The simp set already reduces this via Derivation.adRepresentation_apply.
theorem _root_.MonoidHom.adRep_ρ_apply
    (φ : Γ →* WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)) (γ : Γ)
    (x : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    φ.adRep.ρ γ x = x.adDerivation B (φ γ) := by
  simp only [MonoidHom.adRep, MonoidHom.comp_apply, Derivation.adRepresentation_apply]

namespace PointDualNumberLift

variable {φ : Γ →* WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)}

/-- Conjugating a lift by a tangent point subtracts the corresponding coboundary. -/
@[simp]
theorem cocycleFun_smul (σ : PointDualNumberLift φ)
    (x : Derivation R A (Bialgebra.CounitAlgebra R A B)) (γ : Γ) :
    (derivationMulEquivTangentKer R A B (.ofAdd x) • σ).cocycleFun γ =
      σ.cocycleFun γ - (x.adDerivation B (φ γ) - x) := by
  have h : σ.cocycleFun γ - (x.adDerivation B (φ γ) - x) =
      x + (σ.cocycleFun γ + (-x).adDerivation B (φ γ)) := by
    rw [← Derivation.adRepresentation_apply, ← Derivation.adRepresentation_apply, map_neg]
    abel
  refine ((cocycleFun_eq_iff _ γ _).2 ?_).trans h.symm
  have hx := (-x).dualNumberConstantPoint_mul_tangentPoint (φ γ)
  rw [← Derivation.derivationMulEquivTangentKer_val_inv] at hx
  rw [toHom_smul, ← tangentPoint_cocycleFun_mul_dualNumberConstantPoint,
    ofAdd_add, ofAdd_add, map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul]
  exact SemiconjBy.mul_mul_right_comm
    (S := WithConv (A →ₐ[R] DualNumber (Bialgebra.CounitAlgebra R A B)))
    (by simpa only [SemiconjBy] using hx) _ _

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
  let t := derivationMulEquivTangentKer R A B (.ofAdd x)
  have hc (γ : Γ) : Commute t.val (σ.toHom γ) ↔
      Commute (dualNumberConstantPoint R A B (φ γ)) t.val := by
    let s := derivationMulEquivTangentKer R A B (.ofAdd (σ.cocycleFun γ))
    have hts : t.val * s.val = s.val * t.val := congrArg Subtype.val (mul_comm t s)
    rw [← tangentPoint_cocycleFun_mul_dualNumberConstantPoint]
    let g := dualNumberConstantPoint R A B (φ γ)
    have cancel {G : Type (max v w)} [Group G] (a b c : G) (hab : a * b = b * a) :
        Commute a (b * c) ↔ Commute c a := by
      unfold Commute SemiconjBy
      rw [← mul_assoc, hab, mul_assoc, mul_assoc, mul_right_inj, eq_comm]
    exact cancel t.val s.val g hts
  have fixed (γ : Γ) : (t • σ).toHom γ = σ.toHom γ ↔ Commute t.val (σ.toHom γ) := by
    rw [toHom_smul]
    -- Apply the group identity directly because convolution has a separate inverse instance.
    have conjugate {G : Type (max v w)} [Group G] (a b : G) :
        a * b * a⁻¹ = b ↔ Commute a b := mul_inv_eq_iff_eq_mul
    exact conjugate t.val (σ.toHom γ)
  constructor
  · intro h γ
    rw [MonoidHom.adRep_ρ_apply, Derivation.adDerivation_eq_self_iff_commute_tangentPoint]
    apply (hc γ).mp
    have hg := congrArg (fun τ : PointDualNumberLift φ ↦ τ.toHom γ) h
    exact (fixed γ).mp hg
  · intro h
    apply MonoidHom.LiftThrough.ext
    intro γ
    apply (fixed γ).mpr
    apply (hc γ).mpr
    rw [← Derivation.adDerivation_eq_self_iff_commute_tangentPoint, ← MonoidHom.adRep_ρ_apply]
    exact h γ

end PointDualNumberLift

end Adjoint

section Cohomology

variable {R : Type*} {A B Γ : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A] [CommRing B]
  [Algebra R B] [Group Γ]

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
          simpa using cocycles₁_map_mul c γ δ
        rw [hc, φ.map_mul]
        exact (Derivation.tangentPoint_mul_dualNumberConstantPoint_mul _ _ _ _).symm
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
  rw [cocycleEquiv_symm_apply, Pi.sub_apply, cocycleEquiv_symm_apply, d₀₁_hom_apply,
    MonoidHom.adRep_ρ_apply, cocycleFun_smul]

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

@[simp]
theorem equivH1_mk (σ : PointDualNumberLift φ) :
    equivH1 φ (Quotient.mk'' σ) = H1π φ.adRep ((cocycleEquiv φ).symm σ) :=
  orbitEquivH1_mk (cocycleEquiv φ) _
    ((derivationMulEquivTangentKer R A B).surjective.comp Multiplicative.ofAdd.surjective)
    coe_cocycleEquiv_symm_smul σ

@[simp]
theorem equivH1_symm_H1π (c : cocycles₁ φ.adRep) :
    (equivH1 φ).symm (H1π φ.adRep c) = Quotient.mk'' (cocycleEquiv φ c) :=
  orbitEquivH1_symm_H1π (cocycleEquiv φ) _
    ((derivationMulEquivTangentKer R A B).surjective.comp Multiplicative.ofAdd.surjective)
    coe_cocycleEquiv_symm_smul c

end PointDualNumberDeformation

end Cohomology

end TauCeti.HopfAlgebra
