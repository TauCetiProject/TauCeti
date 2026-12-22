/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Family.RotatedDisc
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.CyclicAutomorphism

/-!
# The twist class of a cyclic translation over a fixed point

Let a group `Γ` act on a family of tori `(Y × E)/Λ → Y` with periods `P` by an affine cocycle
(`TauCeti.torusFamilyAffineMulAction`), and let `g` fix a point `y` of the base and act on the
fibre `T_y = E / LinearMap.range (P y)` by a translation. Suppose that the translation section of
`g` lifts to `β : Y → E`, `b g y' = [g • y', β y']`, and that `g ^ m = 1`. The orbit sum of `β`
is then a period at each point (`TauCeti.birkhoffSum_translation_mem_range_of_pow_eq_one`), and,
for a continuous lift over a preconnected base, the same lattice vector `l : Λ` at every point
(`TauCeti.exists_birkhoffSum_translation_eq_period`):
`∑ j < m, β (g ^ j • y') = P y' l`. This lattice vector is determined by the translation only
modulo `mΛ` (`TauCeti.exists_eq_add_period_and_eq_add_nsmul_of_mk_eq_mk`). Its class in `Λ ⧸ mΛ`,
the *twist class* of `g`, is what the normalized translation of a logarithmic transform depends on
(`TauCeti.logTranslationMulAction_add_nsmul`).

At the fixed point `y` the orbit sum is `m • β y`, so the translation part `t = [β y]` of `g` on
`T_y` is an `m`-torsion point with `m • β y = P y l`. This file identifies the class of `l` with
`t` in the two ways in which `t` determines a class:

* the snake-lemma isomorphism `T_y[m] ≃ Λ ⧸ mΛ` of `0 → Λ → E → T_y → 0`
  (`LinearMap.orbitRelQuotientTorsionByδ`) sends `t` to the class of `l`
  (`TauCeti.orbitRelQuotientTorsionByδ_eq_of_birkhoffSum_eq_period`);
* for the trivial action of the cyclic group `C_m` of order `m` on that sequence, the connecting
  homomorphism `H¹(C_m, T_y) → H²(C_m, Λ)` sends the class of `t`, under
  `H¹(C_m, T_y) ≃ T_y[m]` (`TauCeti.groupCohomologyOddEquivTorsionBy`), to the class of `l`, under
  `H²(C_m, Λ) ≃ Λ ⧸ mΛ` (`TauCeti.groupCohomologyEvenEquivQuotSMulTop`)
  (`TauCeti.groupCohomologyEvenEquivQuotSMulTop_δ_eq_of_birkhoffSum_eq_period`).

Replacing `g` by `g⁻¹` negates the translation part on `T_y`
(`TauCeti.torusFamilyFiberTranslationPart_inv`), and so negates the class of `l`
(`TauCeti.quotSMulTop_mk_eq_neg_of_birkhoffSum_inv_eq_period`).

Over the rotated disc `TauCeti.rootsOfUnityBall m r`, with `g` a primitive `m`-th root of unity
and `y` the centre, the affine action on the total space is free exactly when `t` has exact order
`m` (`TauCeti.isCancelSMul_torusFamilyAffineMulAction_rootsOfUnityBall_iff_addOrderOf_eq`). So it
is free exactly when the class of `t` in `H¹(C_m, T_y)` has exact order `m`
(`isCancelSMul_torusFamilyAffineMulAction_rootsOfUnityBall_iff_addOrderOf_groupCohomology_eq`),
and, when multiplication by `m` is injective on `E`, exactly when the class of `l` in `Λ ⧸ mΛ` has
exact order `m`
(`TauCeti.isCancelSMul_torusFamilyAffineMulAction_rootsOfUnityBall_iff_addOrderOf_mk_eq`).

## Main results

* `TauCeti.orbitRelQuotientTorsionByδ_eq_of_birkhoffSum_eq_period`: the snake isomorphism sends the
  translation part at the fixed point to the class of the orbit-sum lattice vector.
* `TauCeti.groupCohomologyEvenEquivQuotSMulTop_δ_eq_of_birkhoffSum_eq_period`: the connecting
  homomorphism of group cohomology sends the class of the translation part to the class of the
  orbit-sum lattice vector.
* `TauCeti.quotSMulTop_mk_eq_neg_of_birkhoffSum_inv_eq_period`: the orbit-sum lattice vectors of
  `g` and `g⁻¹` have opposite classes.
* `isCancelSMul_torusFamilyAffineMulAction_rootsOfUnityBall_iff_addOrderOf_groupCohomology_eq`:
  over the rotated disc, freeness is exact order `m` of the class in `H¹(C_m, T_y)`.

## References

* W. P. Barth, K. Hulek, C. A. M. Peters, A. Van de Ven, *Compact Complex Surfaces*, second
  edition, Springer (2004), Chapter V, section *Logarithmic transformations*.
* J. S. Milne, *Class Field Theory*, Chapter II, Example 1.20 and Remark 1.21, for the first
  cohomology of a cyclic group and its connecting homomorphism.
-/

public section

open groupCohomology

namespace TauCeti

section General

variable {Y Λ E Γ : Type*} [AddCommGroup Λ] [AddCommGroup E] [Group Γ] [MulAction Γ Y]
  (P : Y → Λ →ₗ[ℤ] E)
  (b : Γ → Y → letI := periodAddAction P; AddAction.orbitRel.Quotient Λ (Y × E))
  (hb : ∀ (g : Γ) (y : Y), torusFamilyProjection P (b g y) = g • y)

/-- At a fixed point `y` of `g`, a lift `β` of the translation section of `g` represents the
translation part of `g` on the fibre over `y`, and its orbit sum is `m • β y`. So the orbit-sum
lattice vector `l` satisfies `m • β y = P y l`. -/
private theorem torusFamilyFiberTranslationPart_eq_mk_and_eq_nsmul {g : Γ} {y : Y}
    (hy : g • y = y) {β : Y → E} (hβ : b g y = Quotient.mk _ (g • y, β y)) {m : ℕ} {l : Λ}
    (hsum : birkhoffSum (g • ·) β m y = P y l) :
    torusFamilyFiberTranslationPart P b hb hy = Quotient.mk _ (β y) ∧ P y l = m • β y := by
  rw [hy] at hβ
  exact ⟨torusFamilyFiberTranslationPart_eq_mk P b hb hy hβ,
    hsum.symm.trans (Function.IsFixedPt.birkhoffSum_eq hy β m)⟩

/-- **The twist class under the snake isomorphism.** Let `g` fix `y`, and let `β` lift the
translation section of `g` with orbit sum `∑ j < m, β (g ^ j • y) = P y l` at `y`, for instance
the lattice vector of `TauCeti.exists_birkhoffSum_translation_eq_period`. Then the connecting map
`T_y[m] → Λ ⧸ mΛ` of `0 → Λ → E → T_y → 0` sends the translation part of `g` on the fibre `T_y`
over `y` to the class of `l`. -/
theorem orbitRelQuotientTorsionByδ_eq_of_birkhoffSum_eq_period {g : Γ} {y : Y}
    (hinj : Function.Injective (P y)) (hy : g • y = y) {β : Y → E}
    (hβ : b g y = Quotient.mk _ (g • y, β y)) {m : ℕ} {l : Λ}
    (hsum : birkhoffSum (g • ·) β m y = P y l)
    (x : Submodule.torsionBy ℤ (AddAction.orbitRel.Quotient (LinearMap.range (P y)) E) m)
    (hx : (x : AddAction.orbitRel.Quotient (LinearMap.range (P y)) E) =
      torusFamilyFiberTranslationPart P b hb hy) :
    (P y).orbitRelQuotientTorsionByδ hinj m x = Submodule.Quotient.mk l := by
  obtain ⟨ht, hl⟩ := torusFamilyFiberTranslationPart_eq_mk_and_eq_nsmul P b hb hy hβ hsum
  exact (P y).orbitRelQuotientTorsionByδ_eq hinj m x (hx.trans ht) (by rw [hl, natCast_zsmul])

/-- **The twist class of the inverse.** Let `g` fix `y` and act on the fibre over `y` by a
translation. If `β` and `β'` lift the translation sections of `g` and of `g⁻¹`, with orbit sums
`P y l` and `P y l'` at `y`, then `l'` and `-l` agree modulo `mΛ`: replacing the generator `g` by
`g⁻¹` negates the twist class. -/
theorem quotSMulTop_mk_eq_neg_of_birkhoffSum_inv_eq_period (R : Γ → Y → E →+ E)
    (hone : ∀ (y : Y) (v : E), R 1 y v = v)
    (hmul : ∀ (g h : Γ) (y : Y) (v : E), R (g * h) y v = R g (h • y) (R h y v))
    (ρ : Representation ℤ Γ Λ) (hP : ∀ (g : Γ) (y : Y) (l : Λ), P (g • y) (ρ g l) = R g y (P y l))
    (hbmul : ∀ (g h : Γ) (y : Y), b (g * h) y = torusFamilyAffineMap R P ρ hP b hb g (b h y))
    {g : Γ} {y : Y} (hinj : Function.Injective (P y)) (hy : g • y = y) (hR : ∀ v, R g y v = v)
    {β β' : Y → E} (hβ : b g y = Quotient.mk _ (g • y, β y))
    (hβ' : b g⁻¹ y = Quotient.mk _ (g⁻¹ • y, β' y)) {m : ℕ} {l l' : Λ}
    (hsum : birkhoffSum (g • ·) β m y = P y l) (hsum' : birkhoffSum (g⁻¹ • ·) β' m y = P y l') :
    (Submodule.Quotient.mk l' : QuotSMulTop (m : ℤ) Λ) = -Submodule.Quotient.mk l := by
  have hy' : g⁻¹ • y = y := inv_smul_eq_iff.2 hy.symm
  obtain ⟨ht, hl⟩ := torusFamilyFiberTranslationPart_eq_mk_and_eq_nsmul P b hb hy hβ hsum
  obtain ⟨ht', hl'⟩ := torusFamilyFiberTranslationPart_eq_mk_and_eq_nsmul P b hb hy' hβ' hsum'
  -- With trivial linear part, the translation part of `g⁻¹` is minus that of `g`.
  have hinv := torusFamilyFiberTranslationPart_inv R hone hmul P ρ hP b hb hbmul hy
  rw [torusFamilyFiberLinearPart_eq_refl R hone hmul P ρ hP hy hR, AddEquiv.refl_symm,
    AddEquiv.refl_apply, ht, ht', ← Submodule.orbitRelQuotient_mk_neg] at hinv
  rw [← Submodule.Quotient.mk_neg]
  exact (P y).quotSMulTop_mk_eq_mk_of_smul_eq hinj m hinv (by rw [hl', natCast_zsmul])
    (by rw [map_neg, hl, natCast_zsmul, smul_neg])

end General

section Cohomology

variable {Y Γ : Type*} {Λ E : Type} [AddCommGroup Λ] [AddCommGroup E] [Group Γ] [MulAction Γ Y]
  (P : Y → Λ →ₗ[ℤ] E)
  (b : Γ → Y → letI := periodAddAction P; AddAction.orbitRel.Quotient Λ (Y × E))
  (hb : ∀ (g : Γ) (y : Y), torusFamilyProjection P (b g y) = g • y)

/-- **The twist class under the connecting homomorphism.** Let `g` fix `y`, and let `β` lift the
translation section of `g` with orbit sum `∑ j < m, β (g ^ j • y) = P y l` at `y`. Let the cyclic
group `C_m` act trivially on `0 → Λ → E → T_y → 0`. Then the connecting homomorphism
`H¹(C_m, T_y) → H²(C_m, Λ)` sends the class of the translation part of `g` on `T_y`, read through
`H¹(C_m, T_y) ≃ T_y[m]`, to the class of `l`, read through `H²(C_m, Λ) ≃ Λ ⧸ mΛ`. -/
theorem groupCohomologyEvenEquivQuotSMulTop_δ_eq_of_birkhoffSum_eq_period {m : ℕ} [NeZero m]
    {g : Γ} {y : Y} (hinj : Function.Injective (P y)) (hy : g • y = y) {β : Y → E}
    (hβ : b g y = Quotient.mk _ (g • y, β y)) {l : Λ}
    (hsum : birkhoffSum (g • ·) β m y = P y l)
    (x : Submodule.torsionBy ℤ (AddAction.orbitRel.Quotient (LinearMap.range (P y)) E) m)
    (hx : (x : AddAction.orbitRel.Quotient (LinearMap.range (P y)) E) =
      torusFamilyFiberTranslationPart P b hb hy) :
    groupCohomologyEvenEquivQuotSMulTop Λ m 2 even_two
        (δ ((P y).toAddMonoidHom.shortExact_cyclicRepShortComplex
          (LinearMap.range (P y)).orbitRelQuotientMkHom.toIntLinearMap.toAddMonoidHom
          (hE := AddEquiv.iterate_refl m) (hi := by simp) (hp := by simp)
          (hpi := by simp) hinj (LinearMap.exact_orbitRelQuotientMkHom_range (P y))
          (LinearMap.range (P y)).orbitRelQuotientMkHom_surjective) 1 2 rfl
          ((groupCohomologyOddEquivTorsionBy _ m 1 odd_one).symm x)) =
      Submodule.Quotient.mk l := by
  obtain ⟨ht, hl⟩ := torusFamilyFiberTranslationPart_eq_mk_and_eq_nsmul P b hb hy hβ hsum
  rw [groupCohomologyEvenEquivQuotSMulTop_δ, LinearEquiv.apply_symm_apply]
  exact torsionByδ_eq (LinearMap.exact_orbitRelQuotientMkHom_range (P y)) hinj
    (LinearMap.range (P y)).orbitRelQuotientMkHom_surjective x (y := β y) (by simp [hx, ht])
    (by rw [hl, natCast_zsmul])

end Cohomology

section RotatedDisc

variable {m : ℕ} [NeZero m] {r : ℝ}

variable {Λ E : Type} [AddCommGroup Λ] [AddCommGroup E]
  (R : rootsOfUnity m ℂ → rootsOfUnityBall m r → E →+ E)
  (hone : ∀ (z : rootsOfUnityBall m r) (v : E), R 1 z v = v)
  (hmul : ∀ (g h : rootsOfUnity m ℂ) (z : rootsOfUnityBall m r) (v : E),
    R (g * h) z v = R g (h • z) (R h z v))
  (P : rootsOfUnityBall m r → Λ →ₗ[ℤ] E) (ρ : Representation ℤ (rootsOfUnity m ℂ) Λ)
  (hP : ∀ (g : rootsOfUnity m ℂ) (z : rootsOfUnityBall m r) (l : Λ),
    P (g • z) (ρ g l) = R g z (P z l))
  (b : rootsOfUnity m ℂ → rootsOfUnityBall m r →
    letI := periodAddAction P; AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E))
  (hb : ∀ (g : rootsOfUnity m ℂ) (z : rootsOfUnityBall m r),
    torusFamilyProjection P (b g z) = g • z)
  (hbmul : ∀ (g h : rootsOfUnity m ℂ) (z : rootsOfUnityBall m r),
    b (g * h) z = torusFamilyAffineMap R P ρ hP b hb g (b h z))

/-- **Freeness through the first cohomology class.** Let `ζ` be a primitive `m`-th root of unity
whose linear part at the centre `u₀` of the disc is the identity, so that `ζ` acts on the central
torus `T₀` by the translation by an `m`-torsion point `t`. The affine action of the rotations on
the total space is free exactly when the class of `t` in `H¹(C_m, T₀)`, for the trivial action of
the cyclic group `C_m` of order `m`, has exact additive order `m`. -/
theorem isCancelSMul_torusFamilyAffineMulAction_rootsOfUnityBall_iff_addOrderOf_groupCohomology_eq
    {u₀ : rootsOfUnityBall m r} (hu₀ : (u₀ : ℂ) = 0) {ζ : rootsOfUnity m ℂ}
    (hζ : IsPrimitiveRoot ζ m) (hR : ∀ v, R ζ u₀ v = v)
    (x : Submodule.torsionBy ℤ (AddAction.orbitRel.Quotient (LinearMap.range (P u₀)) E) m)
    (hx : (x : AddAction.orbitRel.Quotient (LinearMap.range (P u₀)) E) =
      torusFamilyFiberTranslationPart P b hb (smul_rootsOfUnityBall_of_coe_eq_zero hu₀ ζ)) :
    letI := periodAddAction P
    letI := torusFamilyAffineMulAction R hone hmul P ρ hP b hb hbmul
    IsCancelSMul (rootsOfUnity m ℂ) (AddAction.orbitRel.Quotient Λ (rootsOfUnityBall m r × E)) ↔
      addOrderOf ((groupCohomologyOddEquivTorsionBy _ m 1 odd_one).symm x) = m := by
  -- The inclusion of `T₀[m]` and the equivalence with `H¹(C_m, T₀)` preserve additive orders.
  have h₁ : addOrderOf (x : AddAction.orbitRel.Quotient (LinearMap.range (P u₀)) E) =
      addOrderOf x :=
    addOrderOf_injective (Submodule.subtype _).toAddMonoidHom Subtype.val_injective x
  have h₂ : addOrderOf ((groupCohomologyOddEquivTorsionBy _ m 1 odd_one).symm x) = addOrderOf x :=
    (groupCohomologyOddEquivTorsionBy _ m 1 odd_one).symm.toAddEquiv.addOrderOf_eq x
  rw [isCancelSMul_torusFamilyAffineMulAction_rootsOfUnityBall_iff_addOrderOf_eq R hone hmul P ρ
    hP b hb hbmul hu₀ hζ hR, ← hx, h₁, h₂]

end RotatedDisc

end TauCeti
