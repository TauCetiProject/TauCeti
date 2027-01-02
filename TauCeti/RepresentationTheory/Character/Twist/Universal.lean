/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.TautologicalCharacter
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.RelativeNorm
import Mathlib.GroupTheory.Complement
import TauCeti.LinearAlgebra.Basis.CoordinateSubspace
import TauCeti.RepresentationTheory.BaseChange.Invariants

/-!
# The universal twist of a representation

Let `κ : G →* Λ` be a homomorphism from a monoid `G` to a commutative group `Λ`, and `ρ` a
representation of `G` over a commutative semiring `A`. The *universal twist* of `ρ` is the
representation of `G` on `A[Λ] ⊗ ρ` over the group algebra `A[Λ]` in which `g` acts by
`a ⊗ v ↦ [κ g] a ⊗ ρ(g) v`. It is the twist of the base change of `ρ` to `A[Λ]` by the tautological
character `MonoidHom.tautologicalCharacter`.

For a group `G` and a commutative ring `A`, this file also describes the invariants of the universal
twist. Under a subgroup of the kernel of `κ` they are the base change to `A[Λ]` of the invariants of
`ρ`. If the kernel of `κ` has finite index in `G`, the relative norm maps the invariants under the
kernel onto those under `G`.

## Main definitions

* `Representation.universalTwist`: the universal twist of a representation.
* `Representation.invariantsUniversalTwistEquiv`: the invariants of the universal twist under a
  subgroup `U` of the kernel of `κ` are `A[Λ] ⊗ ρ^U`.

## Main results

* `Representation.universalTwist_comp`: compatibility with restriction along a homomorphism.
* `Representation.relNormInvariants_universalTwist_surjective`: surjectivity of the relative norm
  from the kernel of `κ`, if it has finite index.

## References

* J. Bernstein, *Representations of p-adic groups*, lectures at Harvard University (1992), written
  by K. Rumelhart, Ch. II §3 and Ch. III §3.3.
-/

public section

open scoped TensorProduct

namespace Representation

section CommSemiring

variable {A G Λ V : Type*} [CommSemiring A] [CommGroup Λ] [AddCommMonoid V] [Module A V]

section Monoid

variable [Monoid G] (κ : G →* Λ) (ρ : Representation A G V)

/-- **The universal twist** of a representation `ρ` of `G` along a homomorphism `κ : G →* Λ` to a
commutative group: the representation of `G` on `A[Λ] ⊗ ρ` over the group algebra `A[Λ]` in which
`g` acts by `a ⊗ v ↦ [κ g] a ⊗ ρ(g) v`. -/
noncomputable abbrev universalTwist :
    Representation (MonoidAlgebra A Λ) G (MonoidAlgebra A Λ ⊗[A] V) :=
  charTwist (κ.tautologicalCharacter A) (ρ.baseChange (MonoidAlgebra A Λ))

/-- The action on the universal twist: `g` sends `a ⊗ v` to `[κ g] a ⊗ ρ(g) v`. -/
theorem universalTwist_apply_tmul (g : G) (a : MonoidAlgebra A Λ) (v : V) :
    ρ.universalTwist κ g (a ⊗ₜ v) = (MonoidAlgebra.single (κ g) 1 * a) ⊗ₜ ρ g v := by
  simp [universalTwist, TensorProduct.smul_tmul']

/-- The action on the universal twist: `g` sends `a [l] ⊗ v` to `a [κ(g) l] ⊗ ρ(g) v`. -/
theorem universalTwist_apply_single_tmul (g : G) (l : Λ) (a : A) (v : V) :
    ρ.universalTwist κ g (MonoidAlgebra.single l a ⊗ₜ v) =
      MonoidAlgebra.single (κ g * l) a ⊗ₜ ρ g v := by
  rw [universalTwist_apply_tmul, MonoidAlgebra.single_mul_single, one_mul]

/-- The restriction of the universal twist along a homomorphism `φ` is the universal twist of the
restriction for the homomorphism `κ ∘ φ`. -/
theorem universalTwist_comp {H : Type*} [Monoid H] (φ : H →* G) :
    (ρ.universalTwist κ).comp φ = universalTwist (κ.comp φ) (ρ.comp φ) := by
  rw [universalTwist, charTwist_comp, ← baseChange_comp, ← MonoidHom.tautologicalCharacter_comp]

end Monoid

variable [Group G] {κ : G →* Λ} (ρ : Representation A G V) {U : Subgroup G}

/-- On a subgroup of the kernel of `κ`, the universal twist is the base change to `A[Λ]`. -/
theorem universalTwist_comp_subtype_of_le_ker (hU : U ≤ κ.ker) :
    (ρ.universalTwist κ).comp U.subtype =
      baseChange (MonoidAlgebra A Λ) (ρ.comp U.subtype) := by
  rw [universalTwist, baseChange_comp,
    charTwist_comp_subtype_of_le_ker _ _ (hU.trans (κ.ker_le_ker_tautologicalCharacter A))]

variable (κ) in
/-- Let `T` be a transversal of the image of `κ` in `Λ`, and let `p` be the projection of `A[Λ]`
onto the span of `T`. Since `Λ` is the disjoint union of the translates of `T` by the image of `κ`,
the conjugates of `p ⊗ id` by representatives of `G ⧸ ker κ` add up to the identity. -/
private theorem sum_universalTwist_rTensor_restrictProj [Fintype (G ⧸ κ.ker)] {T : Set Λ}
    [DecidablePred (· ∈ T)] (hT : Subgroup.IsComplement (κ.range : Set Λ) T)
    (x : MonoidAlgebra A Λ ⊗[A] V) :
    ∑ q : G ⧸ κ.ker, ρ.universalTwist κ q.out
      (((MonoidAlgebra.basis Λ A).restrictProj (· ∈ T)).rTensor V
        (ρ.universalTwist κ q.out⁻¹ x)) = x := by
  classical
  set p := (MonoidAlgebra.basis Λ A).restrictProj (· ∈ T)
  have hp (l : Λ) (a : A) : p (MonoidAlgebra.single l a) =
      if l ∈ T then MonoidAlgebra.single l a else 0 := by
    have h := congrArg (a • ·) ((MonoidAlgebra.basis Λ A).restrictProj_basis (· ∈ T) l)
    simpa [← map_smul, smul_ite] using h
  induction x with
  | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]
  | tmul a v =>
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, Finset.sum_add_distrib, ha, hb]
    | single l a =>
      have hterm (q : G ⧸ κ.ker) : ρ.universalTwist κ q.out (p.rTensor V
          (ρ.universalTwist κ q.out⁻¹ (MonoidAlgebra.single l a ⊗ₜ v))) =
            if (κ q.out)⁻¹ * l ∈ T then MonoidAlgebra.single l a ⊗ₜ v else 0 := by
        rw [universalTwist_apply_single_tmul, LinearMap.rTensor_tmul, hp, map_inv]
        split_ifs
        · rw [universalTwist_apply_single_tmul, mul_inv_cancel_left, self_inv_apply]
        · rw [TensorProduct.zero_tmul, map_zero]
      obtain ⟨⟨_, g, rfl⟩, hg, huniq⟩ :=
        Subgroup.isComplement_iff_existsUnique_inv_mul_mem.1 hT l
      have hout : κ ((g : G ⧸ κ.ker).out) = κ g :=
        (QuotientGroup.kerLift_mk κ _).symm.trans <| by
          rw [QuotientGroup.out_eq', QuotientGroup.kerLift_mk]
      rw [Finset.sum_congr rfl fun q _ ↦ hterm q, Fintype.sum_eq_single (g : G ⧸ κ.ker),
        ite_eq_left]
      · rwa [hout]
      · refine fun q hq ↦ ite_eq_right fun hqT ↦ hq ?_
        have h : κ q.out = κ g := congrArg Subtype.val (huniq ⟨_, q.out, rfl⟩ hqT)
        refine QuotientGroup.kerLift_injective κ ?_
        rw [← q.out_eq', QuotientGroup.kerLift_mk, QuotientGroup.kerLift_mk, h]

end CommSemiring

variable {A G Λ V : Type*} [CommRing A] [Group G] [CommGroup Λ] [AddCommGroup V] [Module A V]
  {κ : G →* Λ} (ρ : Representation A G V) {U : Subgroup G}

/-- **Invariants of the universal twist.** For a subgroup `U` of the kernel of `κ`, the invariants
of `U` in the universal twist of `ρ` are `A[Λ] ⊗ ρ^U`. -/
noncomputable def invariantsUniversalTwistEquiv (hU : U ≤ κ.ker) :
    MonoidAlgebra A Λ ⊗[A] invariants (ρ.comp U.subtype) ≃ₗ[MonoidAlgebra A Λ]
      invariants ((ρ.universalTwist κ).comp U.subtype) :=
  (invariantsBaseChangeEquivOfFree (ρ.comp U.subtype)).trans
    (.ofEq _ _ (congrArg invariants (ρ.universalTwist_comp_subtype_of_le_ker hU).symm))

/-- The equivalence of `A[Λ] ⊗ ρ^U` with the invariants of the universal twist sends `a ⊗ v` to
`a ⊗ v`. -/
@[simp]
theorem coe_invariantsUniversalTwistEquiv_tmul (hU : U ≤ κ.ker) (a : MonoidAlgebra A Λ)
    (v : invariants (ρ.comp U.subtype)) :
    (ρ.invariantsUniversalTwistEquiv hU (a ⊗ₜ v) : MonoidAlgebra A Λ ⊗[A] V) = a ⊗ₜ (v : V) := by
  simp [invariantsUniversalTwistEquiv]

section Finite

variable (κ)

-- An invariant vector `x` is the relative norm of `(p ⊗ id) x`, for the projection `p` of
-- `sum_universalTwist_rTensor_restrictProj`.
/-- **Surjectivity of the relative norm.** If the kernel of `κ` has finite index in `G`, every
`G`-invariant vector of the universal twist is the relative norm of a vector invariant under the
kernel of `κ`. -/
theorem relNormInvariants_universalTwist_surjective [Fintype (G ⧸ κ.ker)] :
    Function.Surjective (relNormInvariants (ρ.universalTwist κ) κ.ker) := by
  classical
  obtain ⟨T, hT, -⟩ := κ.range.exists_isComplement_right 1
  let p := (MonoidAlgebra.basis Λ A).restrictProj (· ∈ T)
  rintro ⟨x, hx⟩
  refine ⟨⟨p.rTensor V x, (mem_invariants _ _).2 fun k ↦ ?_⟩, Subtype.ext ?_⟩
  · have hk (y : MonoidAlgebra A Λ ⊗[A] V) : ρ.universalTwist κ k (p.rTensor V y) =
        p.rTensor V (ρ.universalTwist κ k y) := by
      induction y with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a v => simp only [universalTwist_apply_tmul, LinearMap.rTensor_tmul,
          MonoidHom.mem_ker.1 k.property, ← MonoidAlgebra.one_def, one_mul]
    rw [MonoidHom.comp_apply, Subgroup.subtype_apply, hk, (mem_invariants _ _).1 hx]
  · rw [coe_relNormInvariants, relNorm_apply]
    refine .trans (Finset.sum_congr rfl fun q _ ↦ ?_)
      (ρ.sum_universalTwist_rTensor_restrictProj κ hT x)
    rw [(mem_invariants _ _).1 hx]

end Finite

end Representation
