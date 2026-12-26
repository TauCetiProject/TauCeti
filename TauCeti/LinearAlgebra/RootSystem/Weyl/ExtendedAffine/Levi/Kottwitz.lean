/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.CoweightLattice.Coinvariants
public import TauCeti.LinearAlgebra.RootSystem.DualAction
public import TauCeti.LinearAlgebra.RootSystem.Weyl.ExtendedAffine.Levi.Basic
public import TauCeti.RepresentationTheory.Smooth.Averaging

/-!
# The Kottwitz homomorphism of a standard Levi subgroup

Let `b` be a base of a finite reduced crystallographic root pairing `P` with coweight lattice `P∨`,
and let `J` be a set of simple roots. The extended affine Weyl group of the standard Levi subgroup
`M_J` is `W_{ext,J} = P∨ ⋊ W_J` (`RootPairing.Base.leviExtendedAffineWeylGroup`). Let `Γ` act on `P`
by `μ`. If `J` is stable under `Γ`, the **Kottwitz homomorphism** of `M_J` sends `f ∈ W_{ext,J}` to
the class of its translation part `f 0` in

`P∨ / (Q_J∨ + ⟨γ v - v⟩)`,

where `Q_J∨` is spanned by the simple coroots of `J`, and `γ` and `v` run through `Γ` and `P∨`. For
such `J` this quotient is the group of `Γ`-coinvariants of `P∨ / Q_J∨`, the algebraic fundamental
group of `M_J` for the coweight lattice. Torsion is retained.

The definitions make sense for every `J`. If `J` is not `Γ`-stable, then `Γ` does not act on
`P∨ / Q_J∨` and the quotient above also kills the coroots `γ α^∨` for `α` in `J`, so it is only a
quotient of the translation lattice and not the target of a Kottwitz homomorphism of `M_J`.

The translation part of `f` is taken for the action on the coweight space `N`. In the convention in
which a cocharacter `λ` acts on the apartment by `-λ`, the homomorphism here is the negative of the
usual one.

## Main definitions

* `RootPairing.Base.leviKottwitzKer`: the subgroup `Q_J∨ + ⟨γ v - v⟩` of `P∨`.
* `RootPairing.Base.leviKottwitz`: the Kottwitz homomorphism of `W_{ext,J}`.

## Main results

* `RootPairing.Base.leviKottwitz_eq_iff`: two elements have the same value exactly when their
  translation parts differ by an element of `Q_J∨ + ⟨γ v - v⟩`.
* `RootPairing.Base.leviKottwitz_eq_one_iff` and `RootPairing.Base.leviKottwitz_surjective`: the
  kernel, and surjectivity.
* `RootPairing.Base.leviKottwitz_constVAdd_mul`: the value at `t_x w` is the class of `x`.
* `RootPairing.Base.leviKottwitz_conj`: invariance under conjugation by an element of `Γ`.
* `RootPairing.Base.leviKottwitzKer_univ`: for the set of all simple roots the target is that of
  `RootPairing.coweightCoinvariantsMk`.
* `RootPairing.Base.exists_mk_leviKottwitzKer_pow_apply_zero`: `(z γ)ⁿ` moves the origin by a
  coweight of class `n κ(z)`, so the Kottwitz invariant of `z` is seen by the translations among its
  twisted powers.
* `RootPairing.Base.smoothAverage_mem_span_of_mem_leviKottwitzKer`: over an ordered field and for a
  `Γ`-stable `J`, the class of a coweight determines its `Γ`-average modulo the span of the coroots
  of `M_J`.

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
the simple coroots of `J` and of differences `γ v - v` with `γ` in `Γ` and `v` in `P∨`. If `J` is
`Γ`-stable, it is the kernel of the map from `P∨` to the `Γ`-coinvariants of `P∨ / Q_J∨`. -/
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
@[simp]
theorem mk_leviKottwitzKer_coweightLatticeHom (γ : Γ) (v : P.coweightLattice) :
    (Submodule.Quotient.mk (P.coweightLatticeHom (μ γ) v) : _ ⧸ b.leviKottwitzKer J μ) =
      Submodule.Quotient.mk v :=
  (Submodule.Quotient.eq _).mpr <| by
    rw [leviKottwitzKer_def]
    exact mem_sup_right <| by
      simpa using Coinvariants.sub_mem_ker (ρ := P.coweightLatticeRepresentation μ) γ v

variable [Finite ι] [CharZero R] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

/-- The group `W_J` acts trivially on the target of the Kottwitz homomorphism. -/
theorem mk_leviKottwitzKer_coweightLatticeHom_of_mem_parabolic {w : P.weylGroup}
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
  rw [weylCoxeterSystem_simple, weylGroup.coe_ofIdx, Submodule.Quotient.eq,
    leviKottwitzKer_def]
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
        Submodule.Quotient.mk
            ⟨f 0, apply_zero_mem_coweightLattice_of_mem_leviExtendedAffineWeylGroup hf⟩ +
          Submodule.Quotient.mk v := by
  obtain ⟨x, hx, w, hw, rfl⟩ := mem_leviExtendedAffineWeylGroup_iff.mp hf
  have h : (AffineEquiv.constVAdd R N x * P.coweightAffineHom w) v =
      x + P.coweightLatticeHom w v := by simp
  refine ⟨h ▸ add_mem hx (Subtype.property _), ?_⟩
  rw [← mk_leviKottwitzKer_coweightLatticeHom_of_mem_parabolic hw v, ← Submodule.Quotient.mk_add]
  exact congrArg _ (Subtype.ext (by simp))

variable (b J μ) in
/-- **The Kottwitz homomorphism of the standard Levi subgroup** of a set `J` of simple roots: it
sends an element of `W_{ext,J} = P∨ ⋊ W_J` to the class of its translation part modulo the simple
coroots of `J` and the differences `γ v - v`. It is the Kottwitz homomorphism if `J` is stable under
`Γ`; for other `J` the target is a smaller quotient of `P∨`, see the module documentation. -/
noncomputable def leviKottwitz :
    b.leviExtendedAffineWeylGroup J →*
      Multiplicative (P.coweightLattice ⧸ b.leviKottwitzKer J μ) :=
  MonoidHom.mk' (fun f ↦ .ofAdd (Submodule.Quotient.mk
    ⟨(f : N ≃ᵃ[R] N) 0,
     apply_zero_mem_coweightLattice_of_mem_leviExtendedAffineWeylGroup f.property⟩)) fun f g ↦ by
      obtain ⟨_, hfg⟩ := exists_mk_leviKottwitzKer_apply_eq (μ := μ) f.property
        ⟨(g : N ≃ᵃ[R] N) 0,
         apply_zero_mem_coweightLattice_of_mem_leviExtendedAffineWeylGroup g.property⟩
      simp only [Subgroup.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, hfg, ofAdd_add]

/-- The Kottwitz homomorphism is the class of the translation part, by definition. -/
theorem leviKottwitz_apply (f : b.leviExtendedAffineWeylGroup J) :
    b.leviKottwitz J μ f = .ofAdd (Submodule.Quotient.mk
      ⟨(f : N ≃ᵃ[R] N) 0,
       apply_zero_mem_coweightLattice_of_mem_leviExtendedAffineWeylGroup f.property⟩) :=
  (rfl)

/-- **Two elements of `W_{ext,J}` have the same Kottwitz invariant** exactly when their translation
parts differ by an element of `Q_J∨ + ⟨γ v - v⟩`. -/
theorem leviKottwitz_eq_iff {f g : b.leviExtendedAffineWeylGroup J} :
    b.leviKottwitz J μ f = b.leviKottwitz J μ g ↔
      (⟨(f : N ≃ᵃ[R] N) 0,
        apply_zero_mem_coweightLattice_of_mem_leviExtendedAffineWeylGroup f.property⟩ -
        ⟨(g : N ≃ᵃ[R] N) 0,
         apply_zero_mem_coweightLattice_of_mem_leviExtendedAffineWeylGroup g.property⟩ :
          P.coweightLattice) ∈ b.leviKottwitzKer J μ := by
  rw [leviKottwitz_apply, leviKottwitz_apply, EmbeddingLike.apply_eq_iff_eq, Submodule.Quotient.eq]

/-- **The kernel of the Kottwitz homomorphism** consists of the elements whose translation part lies
in `Q_J∨ + ⟨γ v - v⟩`. -/
theorem leviKottwitz_eq_one_iff {f : b.leviExtendedAffineWeylGroup J} :
    b.leviKottwitz J μ f = 1 ↔
      (⟨(f : N ≃ᵃ[R] N) 0,
        apply_zero_mem_coweightLattice_of_mem_leviExtendedAffineWeylGroup f.property⟩ :
        P.coweightLattice) ∈ b.leviKottwitzKer J μ := by
  rw [leviKottwitz_apply, ofAdd_eq_one, Submodule.Quotient.mk_eq_zero]

/-- **The Kottwitz homomorphism at `t_x w`** is the class of `x`. -/
@[simp]
theorem leviKottwitz_constVAdd_mul {x : N} {w : P.weylGroup}
    (h : AffineEquiv.constVAdd R N x * P.coweightAffineHom w ∈ b.leviExtendedAffineWeylGroup J) :
    b.leviKottwitz J μ ⟨_, h⟩ = .ofAdd (Submodule.Quotient.mk
      ⟨x, (constVAdd_mul_coweightAffineHom_mem_leviExtendedAffineWeylGroup_iff.mp h).1⟩) := by
  simp [leviKottwitz_apply]

/-- The Kottwitz homomorphism at the translation by `x` is the class of `x`. -/
@[simp]
theorem leviKottwitz_constVAdd {x : N}
    (h : AffineEquiv.constVAdd R N x ∈ b.leviExtendedAffineWeylGroup J) :
    b.leviKottwitz J μ ⟨_, h⟩ = .ofAdd (Submodule.Quotient.mk
      ⟨x, constVAdd_mem_leviExtendedAffineWeylGroup_iff.mp h⟩) := by
  simp [leviKottwitz_apply]

/-- The Kottwitz homomorphism is trivial on `W_J`. -/
@[simp]
theorem leviKottwitz_coweightAffineHom {w : P.weylGroup}
    (h : P.coweightAffineHom w ∈ b.leviExtendedAffineWeylGroup J) :
    b.leviKottwitz J μ ⟨_, h⟩ = 1 := by
  rw [leviKottwitz_eq_one_iff]
  convert zero_mem (b.leviKottwitzKer J μ)
  simp

/-- The Kottwitz homomorphism is surjective. -/
theorem leviKottwitz_surjective : Function.Surjective (b.leviKottwitz J μ) := fun q ↦ by
  -- Every class is already the value at a translation.
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ q.toAdd
  exact ⟨⟨_, constVAdd_mem_leviExtendedAffineWeylGroup_iff.mpr x.property⟩, by simp [hx]⟩

/-- **The Kottwitz homomorphism is invariant under `Γ`**: conjugating an element of `W_{ext,J}` by
the action of `γ` does not change its value, if the conjugate is again in `W_{ext,J}`. This is
always so when `γ` preserves `b` and `J`
(`RootPairing.Base.conj_mem_leviExtendedAffineWeylGroup_iff`). -/
theorem leviKottwitz_conj {γ : Γ} {f : N ≃ᵃ[R] N} (hf : f ∈ b.leviExtendedAffineWeylGroup J)
    (hγ : P.coweightAffineHom (μ γ) * f * (P.coweightAffineHom (μ γ))⁻¹ ∈
      b.leviExtendedAffineWeylGroup J) :
    b.leviKottwitz J μ ⟨_, hγ⟩ = b.leviKottwitz J μ ⟨f, hf⟩ := by
  rw [leviKottwitz_apply, leviKottwitz_apply,
    ← mk_leviKottwitzKer_coweightLatticeHom γ
      ⟨f 0, apply_zero_mem_coweightLattice_of_mem_leviExtendedAffineWeylGroup hf⟩]
  refine congrArg (fun v ↦ Multiplicative.ofAdd (Submodule.Quotient.mk v)) (Subtype.ext ?_)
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
    have h : (((z : N ≃ᵃ[R] N) * P.coweightAffineHom (μ γ)) ^ 0) 0 ∈ P.coweightLattice := by simp
    have h0 : (⟨_, h⟩ : P.coweightLattice) = 0 := Subtype.ext (by simp)
    exact ⟨h, by rw [h0, zero_smul, Submodule.Quotient.mk_zero]⟩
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

/-! ### The average of a coweight -/

section Average

variable {ι R M N Γ : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] [Group Γ] [TopologicalSpace Γ]
  [SeparatelyContinuousMul Γ] [CompactSpace Γ] {P : RootPairing ι R M N} {b : P.Base}
  {J : Set b.support} {μ : Γ →* P.Aut} [IsSmooth (P.dualGaloisRepresentation μ)]

/-- **The rational Kottwitz invariant**: if a coweight `v` has the class zero in the target of the
Kottwitz homomorphism of `M_J`, for a `Γ`-stable `J`, then its average lies in the span of the
simple coroots of `J`. -/
theorem smoothAverage_mem_span_of_mem_leviKottwitzKer (hΓ : HasUnitProOrder R Γ)
    (hμ : ∀ γ, μ γ ∈ b.basedAut) (hJ : ∀ γ, b.basedAutSupportPerm ⟨μ γ, hμ γ⟩ '' J = J)
    {v : P.coweightLattice} (hv : v ∈ b.leviKottwitzKer J μ) :
    (P.dualGaloisRepresentation μ).smoothAverage hΓ v ∈
      span R (P.coroot '' (Subtype.val '' J)) := by
  let A := (P.dualGaloisRepresentation μ).smoothAverage hΓ
  let S := span R (P.coroot '' (Subtype.val '' J))
  have hmem {x : P.coweightLattice} :
      x ∈ (S.restrictScalars ℤ).comap (A.restrictScalars ℤ ∘ₗ P.coweightLattice.subtype) ↔
        A x ∈ S := by
    rw [mem_comap, LinearMap.comp_apply, LinearMap.restrictScalars_apply, subtype_apply,
      restrictScalars_mem]
  refine hmem.mp ((?_ : b.leviKottwitzKer J μ ≤ _) hv)
  rw [leviKottwitzKer_def]
  refine sup_le (fun x hx ↦ hmem.mpr ?_) (span_le.mpr ?_)
  · rw [mem_comap, subtype_apply] at hx
    refine S.convex.smoothAverage_mem hΓ fun γ ↦ ?_
    -- `Γ` permutes the simple coroots of `J`, so it preserves their span.
    have hS : S ≤ S.comap (P.dualGaloisRepresentation μ γ) := by
      refine span_le.mpr ?_
      rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, mem_comap, dualGaloisRepresentation_coroot,
        ← coe_basedAutSupportPerm_apply (δ := ⟨μ γ, hμ γ⟩)]
      exact subset_span ⟨_, ⟨_, (hJ γ).subset ⟨j, hj, rfl⟩, rfl⟩, rfl⟩
    exact mem_comap.mp (hS (span_subset_span ℤ R _ hx))
  · -- The differences `γ v - v` have average zero.
    rintro _ ⟨⟨γ, v⟩, rfl⟩
    have h := (P.dualGaloisRepresentation μ).smoothAverage_apply_apply hΓ γ (v : N)
    rw [dualGaloisRepresentation_apply, dualGaloisAction_apply,
      Equiv.autFlip_smul_coweight] at h
    rw [SetLike.mem_coe, hmem]
    simp [A, h]

end Average

end RootPairing.Base
