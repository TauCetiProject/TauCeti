/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint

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

* `TauCeti.HopfAlgebra.DualNumberLift`: the dual number lifts of `φ`, with the conjugation action
  of the group `TauCeti.tangentKer R A B` of the points `1 + ε x`.
* `TauCeti.HopfAlgebra.DualNumberLift.cocycleEquiv`: lifts are the `1`-cocycles of the adjoint
  representation.
* `TauCeti.HopfAlgebra.DualNumberLift.coe_cocycleEquiv_smul`: the effect of conjugation.
* `TauCeti.HopfAlgebra.DualNumberLift.smul_eq_self_iff_mem_invariants`: the stabilizer of a lift
  is `H⁰`.
* `TauCeti.HopfAlgebra.DualNumberLift.equivH1`: the orbits of lifts are `H¹`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §VIII.2.
* B. Mazur, *Deforming Galois representations*, in: Galois groups over `ℚ`, Springer, 1989, §1.6.
-/

public section

open TrivSqZeroExt WithConv groupCohomology

namespace TauCeti.HopfAlgebra

universe u

variable {R : Type*} {A B Γ : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A] [CommRing B]
  [Algebra R B]

/-- The group `G(B[ε])`. -/
local notation "Gε" => WithConv (A →ₐ[R] DualNumber (Bialgebra.CounitAlgebra R A B))

/-! ### Identities in a group

The group structure on the dual number points unfolds to the convolution product only by definition,
which `rw` does not see. So the computations are done in an abstract group. -/

section Group

variable {P : Type*} [Group P] {p q q' c d x : P}

private lemma mul_mul_mul_of_comm (h : c * q = q' * c) : p * c * (q * d) = p * q' * (c * d) := by
  rw [mul_assoc, ← mul_assoc c, h]
  simp only [mul_assoc]

private lemma conj_mul_of_comm (h : c * x⁻¹ = q' * c) : x * (p * c) * x⁻¹ = x * (p * q') * c := by
  simp only [mul_assoc, h]

private lemma mul_inv_mul_self (p c : P) : p * c⁻¹ * c = p :=
  inv_mul_cancel_right p c

private lemma mul_right_iff : p * c = q * c ↔ p = q :=
  mul_left_inj c

private lemma one_conj (p : P) : 1 * p * 1⁻¹ = p := by
  simp

private lemma mul_conj (p q x : P) : p * q * x * (p * q)⁻¹ = p * (q * x * q⁻¹) * p⁻¹ := by
  simp [mul_assoc]

end Group

/-! ### Dual number points over a given point -/

section Points

variable (R A B) in
/-- The inclusion `G(B) →* G(B[ε])` of the constant points. -/
noncomputable def constantPoint :
    WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B) →*
      WithConv (A →ₐ[R] DualNumber (Bialgebra.CounitAlgebra R A B)) :=
  AlgHom.mapValue (inlAlgHom R (Bialgebra.CounitAlgebra R A B) (Bialgebra.CounitAlgebra R A B))

@[simp]
theorem constantPoint_apply (g : WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)) (a : A) :
    (constantPoint R A B g).ofConv a = inl (g.ofConv a) := by
  simp [constantPoint, AlgHom.mapValue_apply]

@[simp]
theorem dualNumberReduction_constantPoint
    (g : WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)) :
    dualNumberReduction R A B (constantPoint R A B g) = g := by
  apply ofConv_injective
  ext a
  simp

@[simp]
theorem dualNumberReduction_tangentKer (t : tangentKer R A B) :
    dualNumberReduction R A B t.val = 1 := by
  have h : ∀ p ∈ tangentKer R A B, dualNumberReduction R A B p = 1 := by
    rw [tangentKer_def]
    exact fun p hp ↦ MonoidHom.mem_ker.1 hp
  exact h t.val t.property

/-- Conjugation of `1 + ε x` by a constant point `g` gives `1 + ε Ad(g) x`. -/
theorem constantPoint_mul_tangentPoint (g : WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B))
    (x : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    constantPoint R A B g * (derivationMulEquivTangentKer R A B (.ofAdd x)).val =
      (derivationMulEquivTangentKer R A B (.ofAdd (x.adDerivation B g))).val *
        constantPoint R A B g := by
  have : (tangentKer R A B).Normal := by
    rw [tangentKer_def]
    infer_instance
  refine (mul_inv_eq_iff_eq_mul (G := Gε)).1 ?_
  have hmem := this.conj_mem _ (derivationMulEquivTangentKer R A B (.ofAdd x)).property
    (constantPoint R A B g)
  refine ofConv_injective (AlgHom.ext fun a ↦ TrivSqZeroExt.ext ?_ ?_)
  · exact (fst_apply_of_mem_tangentKer hmem a).trans
      (fst_apply_of_mem_tangentKer (derivationMulEquivTangentKer R A B _).property a).symm
  · exact (Derivation.snd_conjugate_tangentPoint x g a).trans
      (derivationMulEquivTangentKer_apply_snd (.ofAdd (x.adDerivation B g)) a).symm

end Points

variable [Group Γ]

/-- A **dual number lift** of `φ : Γ →* G(B)`: a homomorphism `Γ →* G(B[ε])` that reduces to `φ`
modulo `ε`. -/
structure DualNumberLift (φ : Γ →* WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)) where
  /-- The underlying homomorphism to the dual number points. -/
  toHom : Γ →* WithConv (A →ₐ[R] DualNumber (Bialgebra.CounitAlgebra R A B))
  /-- A lift reduces to `φ` modulo `ε`. -/
  dualNumberReduction_comp_toHom : (dualNumberReduction R A B).comp toHom = φ

namespace DualNumberLift

variable {φ : Γ →* WithConv (A →ₐ[R] Bialgebra.CounitAlgebra R A B)}

@[simp]
theorem dualNumberReduction_toHom (σ : DualNumberLift φ) (γ : Γ) :
    dualNumberReduction R A B (σ.toHom γ) = φ γ :=
  DFunLike.congr_fun σ.dualNumberReduction_comp_toHom γ

@[ext]
theorem ext {σ τ : DualNumberLift φ} (h : ∀ γ, σ.toHom γ = τ.toHom γ) : σ = τ := by
  cases σ
  cases τ
  congr
  exact MonoidHom.ext h

/-- The points `1 + ε x` act on the lifts of `φ` by conjugation. -/
noncomputable instance : MulAction (tangentKer R A B) (DualNumberLift φ) where
  smul t σ := ⟨(MulAut.conj t.val).toMonoidHom.comp σ.toHom, by
    ext1 γ
    have ht := map_inv (dualNumberReduction R A B) t.val
    rw [dualNumberReduction_tangentKer, inv_one] at ht
    change dualNumberReduction R A B (t.val * σ.toHom γ * t.val⁻¹) = φ γ
    rw [map_mul, map_mul, ht, dualNumberReduction_tangentKer, dualNumberReduction_toHom, one_mul,
      mul_one]⟩
  one_smul σ := ext fun γ ↦ by exact one_conj (P := Gε) (σ.toHom γ)
  mul_smul s t σ := ext fun γ ↦ by
    exact mul_conj (P := Gε) s.val t.val (σ.toHom γ)

@[simp]
theorem toHom_smul (t : tangentKer R A B) (σ : DualNumberLift φ) (γ : Γ) :
    (t • σ).toHom γ = t.val * σ.toHom γ * t.val⁻¹ :=
  (rfl)

variable (φ) in
/-- The adjoint representation of `Γ` on `Lie(G)(B)` through `φ`. -/
noncomputable abbrev adRep : Rep.{u} B Γ :=
  Rep.of ((Derivation.adRepresentation B).comp φ)

theorem mul_constantPoint_inv_mem (σ : DualNumberLift φ) (γ : Γ) :
    σ.toHom γ * (constantPoint R A B (φ γ))⁻¹ ∈ tangentKer R A B := by
  rw [tangentKer_def, MonoidHom.mem_ker, map_mul, dualNumberReduction_toHom]
  have h := map_inv (dualNumberReduction R A B) (constantPoint R A B (φ γ))
  rw [dualNumberReduction_constantPoint] at h
  rw [h]
  exact mul_inv_cancel (φ γ)

/-- The tangent vector `c(γ)` with `σ(γ) = (1 + ε c(γ)) φ(γ)`. -/
noncomputable def cocycleFun (σ : DualNumberLift φ) (γ : Γ) :
    Derivation R A (Bialgebra.CounitAlgebra R A B) :=
  ((derivationMulEquivTangentKer R A B).symm ⟨_, σ.mul_constantPoint_inv_mem γ⟩).toAdd

theorem tangentPoint_cocycleFun_mul (σ : DualNumberLift φ) (γ : Γ) :
    (derivationMulEquivTangentKer R A B (.ofAdd (σ.cocycleFun γ))).val *
      constantPoint R A B (φ γ) = σ.toHom γ := by
  rw [cocycleFun, ofAdd_toAdd, MulEquiv.apply_symm_apply]
  exact mul_inv_mul_self (P := Gε) _ _

/-- The value of the cocycle of `σ` at `γ` is determined by `σ(γ) = (1 + ε x) φ(γ)`. -/
theorem cocycleFun_eq_iff (σ : DualNumberLift φ) (γ : Γ)
    (x : Derivation R A (Bialgebra.CounitAlgebra R A B)) :
    σ.cocycleFun γ = x ↔
      σ.toHom γ = (derivationMulEquivTangentKer R A B (.ofAdd x)).val *
        constantPoint R A B (φ γ) := by
  rw [← tangentPoint_cocycleFun_mul]
  refine Iff.trans ?_ (mul_right_iff (P := Gε)).symm
  rw [Subtype.val_inj, EmbeddingLike.apply_eq_iff_eq, EmbeddingLike.apply_eq_iff_eq]

theorem cocycleFun_mul (σ : DualNumberLift φ) (γ δ : Γ) :
    σ.cocycleFun (γ * δ) = (σ.cocycleFun δ).adDerivation B (φ γ) + σ.cocycleFun γ := by
  rw [cocycleFun_eq_iff, add_comm, ofAdd_add, map_mul, map_mul, map_mul, map_mul,
    ← tangentPoint_cocycleFun_mul, ← tangentPoint_cocycleFun_mul]
  exact mul_mul_mul_of_comm (P := Gε) (constantPoint_mul_tangentPoint _ _)

variable (φ) in
/-- **Lifts are cocycles.** The dual number lifts `γ ↦ (1 + ε c(γ)) φ(γ)` of `φ` correspond to the
`1`-cocycles `c` of the adjoint representation. -/
noncomputable def cocycleEquiv : DualNumberLift φ ≃ cocycles₁ (adRep φ) where
  toFun σ := ⟨σ.cocycleFun, (mem_cocycles₁_iff _).2 fun γ δ ↦ by
    simpa using σ.cocycleFun_mul γ δ⟩
  invFun c :=
    { toHom := MonoidHom.mk' (fun γ ↦ (derivationMulEquivTangentKer R A B (.ofAdd (c γ))).val *
          constantPoint R A B (φ γ)) fun γ δ ↦ by
        have hc : c (γ * δ) = (c δ).adDerivation B (φ γ) + c γ := by
          simpa using (mem_cocycles₁_iff _).1 c.property γ δ
        rw [hc, add_comm, ofAdd_add, map_mul, map_mul, map_mul]
        exact (mul_mul_mul_of_comm (P := Gε) (constantPoint_mul_tangentPoint _ _)).symm
      dualNumberReduction_comp_toHom := by
        ext1 γ
        simp }
  left_inv σ := ext fun γ ↦ σ.tangentPoint_cocycleFun_mul γ
  right_inv c := cocycles₁_ext fun γ ↦ (cocycleFun_eq_iff _ γ _).2 rfl

@[simp]
theorem cocycleEquiv_apply (σ : DualNumberLift φ) (γ : Γ) :
    cocycleEquiv φ σ γ = σ.cocycleFun γ :=
  (rfl)

@[simp]
theorem toHom_cocycleEquiv_symm (c : cocycles₁ (adRep φ)) (γ : Γ) :
    ((cocycleEquiv φ).symm c).toHom γ =
      (derivationMulEquivTangentKer R A B (.ofAdd (c γ))).val * constantPoint R A B (φ γ) :=
  (rfl)

/-- Conjugation by `1 + ε x` subtracts the coboundary of `x` from the cocycle of a lift. -/
theorem coe_cocycleEquiv_smul (x : Derivation R A (Bialgebra.CounitAlgebra R A B))
    (σ : DualNumberLift φ) :
    ⇑(cocycleEquiv φ (derivationMulEquivTangentKer R A B (.ofAdd x) • σ)) =
      cocycleEquiv φ σ - (d₀₁.{u, u} (adRep φ)).hom x := by
  funext γ
  have h : (σ.cocycleFun γ) - ((adRep φ).ρ γ x - x) =
      x + (σ.cocycleFun γ + (-x).adDerivation B (φ γ)) := by
    rw [← Derivation.adRepresentation_apply, map_neg, Rep.of_ρ, MonoidHom.comp_apply]
    abel
  rw [cocycleEquiv_apply, Pi.sub_apply, cocycleEquiv_apply, d₀₁_hom_apply]
  refine ((cocycleFun_eq_iff _ γ _).2 ?_).trans h.symm
  have hx := constantPoint_mul_tangentPoint (φ γ) (-x)
  rw [ofAdd_neg, map_inv] at hx
  rw [toHom_smul, ← tangentPoint_cocycleFun_mul, ofAdd_add, ofAdd_add, map_mul, map_mul]
  exact conj_mul_of_comm (P := Gε) hx

/-- **Infinitesimal automorphisms.** The point `1 + ε x` centralizes a lift exactly when `x` is an
invariant of the adjoint representation. -/
theorem smul_eq_self_iff_mem_invariants (x : Derivation R A (Bialgebra.CounitAlgebra R A B))
    (σ : DualNumberLift φ) :
    derivationMulEquivTangentKer R A B (.ofAdd x) • σ = σ ↔ x ∈ (adRep φ).ρ.invariants := by
  rw [← (cocycleEquiv φ).apply_eq_iff_eq, DFunLike.ext'_iff, coe_cocycleEquiv_smul, sub_eq_self,
    funext_iff, Representation.mem_invariants]
  exact forall_congr' fun γ ↦ by rw [Pi.zero_apply, d₀₁_hom_apply, sub_eq_zero]

/-- Two lifts are conjugate by a point `1 + ε x` exactly when their cocycles differ by a
coboundary. -/
theorem orbitRel_iff (σ τ : DualNumberLift φ) :
    MulAction.orbitRel (tangentKer R A B) (DualNumberLift φ) σ τ ↔
      H1π (adRep φ) (cocycleEquiv φ σ) = H1π (adRep φ) (cocycleEquiv φ τ) := by
  rw [MulAction.orbitRel_apply, H1π_eq_iff]
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨x, rfl⟩ := (derivationMulEquivTangentKer R A B).surjective t
    refine ⟨-x.toAdd, ?_⟩
    have h := coe_cocycleEquiv_smul x.toAdd τ
    rw [ofAdd_toAdd] at h
    dsimp only
    rw [h, map_neg, sub_sub_cancel_left]
  · rintro ⟨x, hx⟩
    refine ⟨derivationMulEquivTangentKer R A B (.ofAdd (-x)), (cocycleEquiv φ).injective ?_⟩
    apply DFunLike.coe_injective
    dsimp only
    rw [coe_cocycleEquiv_smul, map_neg, hx]
    abel

variable (φ) in
/-- **First-order deformations are `H¹`.** The lifts of `φ` up to conjugation by the points
`1 + ε x` correspond to the classes in `H¹(Γ, Lie(G)(B))`. -/
noncomputable def equivH1 :
    MulAction.orbitRel.Quotient (tangentKer R A B) (DualNumberLift φ) ≃ H1 (adRep φ) :=
  Equiv.ofBijective
    (Quotient.lift (fun σ ↦ H1π (adRep φ) (cocycleEquiv φ σ)) fun σ τ h ↦ (orbitRel_iff σ τ).1 h)
    ⟨by
      rintro ⟨σ⟩ ⟨τ⟩ h
      exact Quotient.sound ((orbitRel_iff σ τ).2 h), fun y ↦ by
      induction y using H1_induction_on with | h c =>
      exact ⟨Quotient.mk _ ((cocycleEquiv φ).symm c), by simp⟩⟩

@[simp]
theorem equivH1_mk (σ : DualNumberLift φ) :
    equivH1 φ (Quotient.mk _ σ) = H1π (adRep φ) (cocycleEquiv φ σ) :=
  (rfl)

end DualNumberLift

end TauCeti.HopfAlgebra
