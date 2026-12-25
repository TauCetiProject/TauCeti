/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.CoweightLattice.Coinvariants
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Levi.Basic

/-!
# The Kottwitz homomorphism of a standard Levi subgroup

Let `b` be a base of a finite reduced crystallographic root pairing `P` with coweight lattice `P∨`,
and let `J` be a set of simple roots. The extended affine Weyl group of the standard Levi subgroup
`M_J` is `W_{ext,J} = P∨ ⋊ W_J` (`RootPairing.Base.leviExtendedAffineWeylGroup`). Let `Γ` act on `P`
by `μ`. The **Kottwitz homomorphism** of `M_J` sends `f ∈ W_{ext,J}` to the class of its translation
part `f 0` in

`P∨ / (Q_J∨ + ⟨γ v - v⟩)`,

where `Q_J∨` is spanned by the simple coroots of `J`, and `γ` and `v` run through `Γ` and `P∨`. This
quotient is the group of `Γ`-coinvariants of `P∨ / Q_J∨`, the algebraic fundamental group of `M_J`
for the coweight lattice. Torsion is retained.

The translation part of `f` is taken for the action on the coweight space `N`. In the convention in
which a cocharacter `λ` acts on the apartment by `-λ`, the homomorphism here is the negative of the
usual one.

## Main definitions

* `RootPairing.Base.leviKottwitzKer`: the subgroup `Q_J∨ + ⟨γ v - v⟩` of `P∨`.
* `RootPairing.Base.leviKottwitz`: the Kottwitz homomorphism of `W_{ext,J}`.

## Main results

* `RootPairing.Base.leviKottwitz_constVAdd_mul`: the value at `t_x w` is the class of `x`.
* `RootPairing.Base.leviKottwitz_conj`: invariance under conjugation by an element of `Γ`.
* `RootPairing.Base.leviKottwitzKer_univ`: for the set of all simple roots the target is that of
  `RootPairing.coweightCoinvariantsMk`.
* `RootPairing.Base.exists_mk_leviKottwitzKer_pow_apply_zero`: `(z γ)ⁿ` moves the origin by a
  coweight of class `n κ(z)`, so the Kottwitz invariant of `z` is seen by the translations among its
  twisted powers.

## References

* R. Kottwitz, *Isocrystals with additional structure II*, Compositio Math. 109 (1997), §7.
* U. Görtz, X. He and S. Nie, *P-alcoves and nonemptiness of affine Deligne–Lusztig varieties*,
  Ann. Sci. Éc. Norm. Supér. 48 (2015), 647–665, §3.
-/

public section

open Representation Submodule TauCeti

namespace RootPairing.Base

variable {ι R M N Γ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [Monoid Γ] {P : RootPairing ι R M N} (b : P.Base) (J : Set b.support)
  (μ : Γ →* P.Aut)

/-- The subgroup `Q_J∨ + ⟨γ v - v⟩` of the coweight lattice: the sums of an integral combination of
the simple coroots of `J` and of differences `γ v - v` with `γ` in `Γ` and `v` in `P∨`. -/
noncomputable def leviKottwitzKer : Submodule ℤ P.coweightLattice :=
  (span ℤ (P.coroot '' (Subtype.val '' J))).comap P.coweightLattice.subtype ⊔
    Coinvariants.ker (P.coweightLatticeRepresentation μ)

/-- The kernel is the sum of `Q_J∨` and the span of the differences `γ v - v`, by definition. -/
theorem leviKottwitzKer_def :
    b.leviKottwitzKer J μ =
      (span ℤ (P.coroot '' (Subtype.val '' J))).comap P.coweightLattice.subtype ⊔
        Coinvariants.ker (P.coweightLatticeRepresentation μ) :=
  (rfl)

/-- For the set of all simple roots, `Q_J∨ + ⟨γ v - v⟩` is the kernel of the class map to the
coinvariants of `P∨ / Q∨`. -/
@[simp]
theorem leviKottwitzKer_univ :
    b.leviKottwitzKer Set.univ μ = LinearMap.ker (P.coweightCoinvariantsMk μ) := by
  rw [leviKottwitzKer_def, ker_coweightCoinvariantsMk, Set.image_univ, Subtype.range_coe_subtype,
    Finset.setOfPred_mem, b.span_int_coroot_support]

variable {b J μ}

/-- The class of a coweight in the target of the Kottwitz homomorphism does not change under
`Γ`. -/
theorem mk_leviKottwitzKer_coweightLatticeHom (γ : Γ) (v : P.coweightLattice) :
    (Submodule.Quotient.mk (P.coweightLatticeHom (μ γ) v) : _ ⧸ b.leviKottwitzKer J μ) =
      Submodule.Quotient.mk v :=
  (Submodule.Quotient.eq _).mpr <| mem_sup_right <| by
    simpa using Coinvariants.sub_mem_ker (ρ := P.coweightLatticeRepresentation μ) γ v

variable [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- The group `W_J` acts trivially on the target of the Kottwitz homomorphism. -/
theorem mk_leviKottwitzKer_weylGroup {w : P.weylGroup}
    (hw : w ∈ (weylCoxeterSystem P b).parabolic J) (v : P.coweightLattice) :
    (Submodule.Quotient.mk (P.coweightLatticeHom w v) : _ ⧸ b.leviKottwitzKer J μ) =
      Submodule.Quotient.mk v := by
  -- The elements acting trivially form a subgroup, so it suffices to look at simple reflections.
  let H : Subgroup P.weylGroup :=
    { carrier := {w | ∀ v : P.coweightLattice, (Submodule.Quotient.mk (P.coweightLatticeHom w v) :
        _ ⧸ b.leviKottwitzKer J μ) = Submodule.Quotient.mk v}
      one_mem' := fun v ↦ by simp
      mul_mem' := fun {w w'} hw hw' v ↦ by
        rw [Subgroup.coe_mul, map_mul, mul_apply_eq_comp, hw, hw']
      inv_mem' := fun {w} hw v ↦ by
        rw [← hw, ← mul_apply_eq_comp, ← map_mul, Subgroup.coe_inv, mul_inv_cancel, map_one,
          one_apply_eq_self] }
  refine (CoxeterSystem.parabolic_le_iff _ (H := H)).mpr (fun j hj v ↦ ?_) hw v
  rw [weylCoxeterSystem_simple, weylGroup.coe_ofIdx, Submodule.Quotient.eq]
  refine mem_sup_left (mem_comap.mpr ?_)
  obtain ⟨z, hz⟩ := P.mem_coweightLattice.mp v.property j
  have h := congr($(P.coweightAffineHom_reflection j) (v : N))
  rw [coweightAffineHom_apply, LinearEquiv.coe_toAffineEquiv, coreflection_apply, hz] at h
  rw [subtype_apply, AddSubgroupClass.coe_sub, coe_coweightLatticeHom_apply, h, sub_sub_cancel_left,
    Int.cast_smul_eq_zsmul]
  exact neg_mem (smul_mem _ z (subset_span ⟨j, ⟨j, hj, rfl⟩, rfl⟩))

/-- An element of `W_{ext,J}` moves a coweight `v` to a coweight whose class is that of `v` plus
that of its translation part. -/
theorem exists_mk_leviKottwitzKer_apply_eq {f : N ≃ᵃ[R] N}
    (hf : f ∈ b.leviExtendedAffineWeylGroup J) (v : P.coweightLattice) :
    ∃ h : f v ∈ P.coweightLattice,
      (Submodule.Quotient.mk ⟨f v, h⟩ : _ ⧸ b.leviKottwitzKer J μ) =
        Submodule.Quotient.mk ⟨f 0, leviExtendedAffineWeylGroup_apply_zero_mem hf⟩ +
          Submodule.Quotient.mk v := by
  obtain ⟨x, hx, w, hw, rfl⟩ := mem_leviExtendedAffineWeylGroup_iff.mp hf
  have h : (AffineEquiv.constVAdd R N x * P.coweightAffineHom w) v =
      x + P.coweightLatticeHom w v := by simp
  refine ⟨h ▸ add_mem hx (Subtype.property _), ?_⟩
  rw [← mk_leviKottwitzKer_weylGroup hw v, ← Submodule.Quotient.mk_add]
  exact congrArg _ (Subtype.ext (by simp))

variable (b J μ) in
/-- **The Kottwitz homomorphism of the standard Levi subgroup** of a set `J` of simple roots: it
sends an element of `W_{ext,J} = P∨ ⋊ W_J` to the class of its translation part modulo the simple
coroots of `J` and the differences `γ v - v`. -/
noncomputable def leviKottwitz :
    b.leviExtendedAffineWeylGroup J →*
      Multiplicative (P.coweightLattice ⧸ b.leviKottwitzKer J μ) :=
  MonoidHom.mk' (fun f ↦ .ofAdd (Submodule.Quotient.mk
    ⟨(f : N ≃ᵃ[R] N) 0, leviExtendedAffineWeylGroup_apply_zero_mem f.property⟩)) fun f g ↦ by
      obtain ⟨_, hfg⟩ := exists_mk_leviKottwitzKer_apply_eq (μ := μ) f.property
        ⟨(g : N ≃ᵃ[R] N) 0, leviExtendedAffineWeylGroup_apply_zero_mem g.property⟩
      exact congrArg Multiplicative.ofAdd hfg

/-- The Kottwitz homomorphism is the class of the translation part, by definition. -/
theorem leviKottwitz_apply (f : b.leviExtendedAffineWeylGroup J) :
    b.leviKottwitz J μ f = .ofAdd (Submodule.Quotient.mk
      ⟨(f : N ≃ᵃ[R] N) 0, leviExtendedAffineWeylGroup_apply_zero_mem f.property⟩) :=
  (rfl)

/-- **The Kottwitz homomorphism at `t_x w`** is the class of `x`. -/
theorem leviKottwitz_constVAdd_mul {x : N} {w : P.weylGroup}
    (h : AffineEquiv.constVAdd R N x * P.coweightAffineHom w ∈ b.leviExtendedAffineWeylGroup J) :
    b.leviKottwitz J μ ⟨_, h⟩ = .ofAdd (Submodule.Quotient.mk
      ⟨x, (constVAdd_mul_coweightAffineHom_mem_leviExtendedAffineWeylGroup_iff.mp h).1⟩) := by
  rw [leviKottwitz_apply]
  exact congrArg (Multiplicative.ofAdd ∘ Submodule.Quotient.mk) (Subtype.ext (by simp))

/-- **The Kottwitz homomorphism is invariant under `Γ`**: conjugating an element of `W_{ext,J}` by
the action of `γ` does not change its value, if the conjugate is again in `W_{ext,J}`. This is
always so when `γ` preserves `b` and `J`
(`RootPairing.Base.conj_mem_leviExtendedAffineWeylGroup_iff`). -/
theorem leviKottwitz_conj {γ : Γ} {f : N ≃ᵃ[R] N} (hf : f ∈ b.leviExtendedAffineWeylGroup J)
    (hγ : P.coweightAffineHom (μ γ) * f * (P.coweightAffineHom (μ γ))⁻¹ ∈
      b.leviExtendedAffineWeylGroup J) :
    b.leviKottwitz J μ ⟨_, hγ⟩ = b.leviKottwitz J μ ⟨f, hf⟩ := by
  rw [leviKottwitz_apply, leviKottwitz_apply,
    ← mk_leviKottwitzKer_coweightLatticeHom γ ⟨f 0, leviExtendedAffineWeylGroup_apply_zero_mem hf⟩]
  refine congrArg (Multiplicative.ofAdd ∘ Submodule.Quotient.mk) (Subtype.ext ?_)
  simp [← map_inv]

/-- **Twisted powers and the Kottwitz homomorphism**: for `z` in `W_{ext,J}` and `γ` in `Γ`, the
element `(z γ)ⁿ` moves the origin to a coweight of class `n κ(z)`. -/
theorem exists_mk_leviKottwitzKer_pow_apply_zero (z : b.leviExtendedAffineWeylGroup J) (γ : Γ)
    (n : ℕ) :
    ∃ h : (((z : N ≃ᵃ[R] N) * P.coweightAffineHom (μ γ)) ^ n) 0 ∈ P.coweightLattice,
      (Submodule.Quotient.mk ⟨_, h⟩ : _ ⧸ b.leviKottwitzKer J μ) =
        n • (b.leviKottwitz J μ z).toAdd := by
  induction n with
  | zero =>
    refine ⟨by simp, ?_⟩
    rw [zero_smul, Submodule.Quotient.mk_eq_zero]
    exact zero_mem _
  | succ n ih =>
    obtain ⟨h, ih⟩ := ih
    obtain ⟨h', hz⟩ := exists_mk_leviKottwitzKer_apply_eq (μ := μ) z.property
      (P.coweightLatticeHom (μ γ) ⟨_, h⟩)
    have hsucc : (((z : N ≃ᵃ[R] N) * P.coweightAffineHom (μ γ)) ^ (n + 1)) 0 =
        (z : N ≃ᵃ[R] N) (P.coweightLatticeHom (μ γ) ⟨_, h⟩) := by
      simp [pow_succ']
    refine ⟨hsucc ▸ h', ?_⟩
    rw [mk_leviKottwitzKer_coweightLatticeHom, ih] at hz
    simp only [hsucc, hz, succ_nsmul', leviKottwitz_apply, toAdd_ofAdd]

end RootPairing.Base
