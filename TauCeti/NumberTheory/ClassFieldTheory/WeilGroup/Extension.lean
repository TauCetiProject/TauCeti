/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Int
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Topology
import TauCeti.GroupTheory.GroupExtension.Of.Surjective

/-!
# Continuous homomorphisms from the local Weil group

Let `K` be a nonarchimedean local field with inertia group `I_K` and Weil group `W_K`. The degree
gives the group extension `1 → I_K → W_K → ℤ → 1`, and an element `f ∈ W_K` has degree `1` exactly
when it is an arithmetic Frobenius lift. Inertia is open in `W_K`. So a continuous homomorphism from
`W_K` to a group `H` with continuous left translations is the same as a continuous homomorphism
`φ : I_K → H` together with an element `h ∈ H` such that `φ (f σ f⁻¹) = h φ(σ) h⁻¹` for
all `σ ∈ I_K`.

## Main definitions

* `TauCeti.ClassFieldTheory.weilGroupExtension K`: the group extension `1 → I_K → W_K → ℤ → 1`.
* `TauCeti.ClassFieldTheory.weilGroupLift`: the continuous homomorphism `W_K →ₜ* H` with given
  restriction to inertia and given value at a Frobenius lift.

## Main results

* `TauCeti.ClassFieldTheory.weilGroup_monoidHom_ext`: a homomorphism from `W_K` is determined by
  its restriction to inertia and its value at a Frobenius lift.

## References

* J. Tate, *Number theoretic background*, in *Automorphic forms, representations and
  L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.4.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The group extension `1 → I_K → W_K → ℤ → 1` given by the degree of the local Weil group. -/
def weilGroupExtension :
    GroupExtension (inertiaSubgroup K) (WeilGroup K) (Multiplicative ℤ) :=
  .ofMulEquivKer (surjective_weilDegree K)
    ((MonoidHom.ofInjective (isOpenEmbedding_inertiaToWeil K).injective).trans
      (MulEquiv.subgroupCongr (by rw [range_inertiaToWeil, ker_weilDegree])))

@[simp]
theorem weilGroupExtension_inl : (weilGroupExtension K).inl = inertiaToWeil K := by
  rw [weilGroupExtension, GroupExtension.ofMulEquivKer_inl]
  refine MonoidHom.ext fun σ ↦ ?_
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Subgroup.subtype_apply,
    MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply, MonoidHom.ofInjective_apply]

@[simp]
theorem weilGroupExtension_rightHom : (weilGroupExtension K).rightHom = weilDegree K := by
  rw [weilGroupExtension, GroupExtension.ofMulEquivKer_rightHom]

variable {K}

/-- The Weil group acts on inertia by conjugation in the absolute Galois group. -/
@[simp]
theorem coe_weilGroupExtension_conjAct (w : WeilGroup K) (σ : inertiaSubgroup K) :
    ((weilGroupExtension K).conjAct w σ : Field.absoluteGaloisGroup K) =
      weilToAbsolute K w * σ * (weilToAbsolute K w)⁻¹ := by
  rw [← weilToAbsolute_inertiaToWeil, ← weilGroupExtension_inl, GroupExtension.inl_conjAct_comm]
  simp

variable {f : WeilGroup K} (hf : IsArithFrobeniusLift K (weilToAbsolute K f))

include hf in
private theorem weilGroupExtension_rightHom_apply_eq_ofAdd_one :
    (weilGroupExtension K).rightHom f = .ofAdd 1 := by
  rw [weilGroupExtension_rightHom, weilDegree_eq_ofAdd_one_iff.2 hf]

include hf in
/-- A homomorphism from the local Weil group is determined by its restriction to inertia and by its
value at one arithmetic Frobenius lift. -/
theorem weilGroup_monoidHom_ext {M : Type*} [Monoid M] {ψ ψ' : WeilGroup K →* M}
    (hI : ψ.comp (inertiaToWeil K) = ψ'.comp (inertiaToWeil K)) (h : ψ f = ψ' f) : ψ = ψ' :=
  (weilGroupExtension K).monoidHom_ext_of_int (weilGroupExtension_rightHom_apply_eq_ofAdd_one hf)
    (by rwa [weilGroupExtension_inl]) h

variable {H : Type*} [Group H] [TopologicalSpace H] [ContinuousConstSMul H H]
  (φ : inertiaSubgroup K →ₜ* H) (h : H)
  (hφ : ∀ σ, φ ((weilGroupExtension K).conjAct f σ) = h * φ σ * h⁻¹)

/-- **Continuous homomorphisms from the local Weil group.** Let `f` be an arithmetic Frobenius lift.
A continuous homomorphism `φ : I_K →ₜ* H` and an element `h : H` with
`φ (f σ f⁻¹) = h * φ σ * h⁻¹` give a continuous homomorphism `W_K →ₜ* H` that restricts to `φ` and
sends `f` to `h`. -/
def weilGroupLift : WeilGroup K →ₜ* H where
  toMonoidHom :=
    (weilGroupExtension K).liftOfInt (weilGroupExtension_rightHom_apply_eq_ofAdd_one hf)
      φ.toMonoidHom h hφ
  continuous_toFun := by
    refine (continuous_iff_continuous_comp_inertiaToWeil _).2 ((map_continuous φ).congr fun σ ↦ ?_)
    rw [← weilGroupExtension_inl]
    exact ((weilGroupExtension K).liftOfInt_inl _ φ.toMonoidHom h hφ σ).symm

@[simp]
theorem weilGroupLift_inertiaToWeil (σ : inertiaSubgroup K) :
    weilGroupLift hf φ h hφ (inertiaToWeil K σ) = φ σ := by
  rw [← weilGroupExtension_inl]
  exact (weilGroupExtension K).liftOfInt_inl _ φ.toMonoidHom h hφ σ

@[simp]
theorem weilGroupLift_apply_self : weilGroupLift hf φ h hφ f = h :=
  (weilGroupExtension K).liftOfInt_apply_self _ φ.toMonoidHom h hφ

end TauCeti.ClassFieldTheory
