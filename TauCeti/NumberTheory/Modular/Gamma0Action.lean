/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Unimodular
public import TauCeti.NumberTheory.Modular.CosetTriple
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Projective.Basic
import TauCeti.Data.ZMod.GCD
import TauCeti.GroupTheory.GroupAction.Transitive
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Unimodular.Card
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Width

/-!
# The cosets of `Γ₀(N)` as the projective line `ℙ¹(ℤ/N)`

Reduction modulo `N` lets `SL(2, ℤ)` act on the projective line `ℙ¹(ℤ/N)`, the unimodular vectors
`(x, y)` of `(ℤ/N)²` up to a unit of `ℤ/N`, by matrix-vector multiplication. The matrix `-1` acts
as the unit `-1`, so this is an action of `PSL(2, ℤ)`. It is transitive, because `SL(2, ℤ/N)` acts
transitively and reduction `SL(2, ℤ) → SL(2, ℤ/N)` is surjective, and the stabilizer of the point
`(1 : 0)` is the image `Gamma0Projective N` of `Γ₀(N)`: a matrix fixes `(1 : 0)` exactly when its
lower-left entry vanishes modulo `N`. By orbit-stabilizer, `g · Gamma0Projective N ↦ g • (1 : 0)`
identifies the cosets of `Gamma0Projective N` with `ℙ¹(ℤ/N)`, equivariantly.

So the modular triple of `Gamma0Projective N` is the triple of the action on `ℙ¹(ℤ/N)`, for any
numbering of `ℙ¹(ℤ/N)`:
* `σinf`, the permutation of `T`, is `(x : y) ↦ (x + y : y)`;
* `σ1`, the permutation of `S`, is `(x : y) ↦ (-y : x)`;
* `σ0`, the permutation of `U = S T⁻¹`, is `(x : y) ↦ (-y : x - y)`.

In this model the cusp widths of `Gamma0Projective N` are read off the points: the cycle of `σinf`
through `(x : y)` has length `N / (d · gcd(d, N / d))` for `d = gcd(y, N)`.

## Main declarations

* `TauCeti.ModularGroup.instMulActionPSLOrbitQuotientUnimodularZMod`: the action of `PSL(2, ℤ)` on
  `ℙ¹(ℤ/N)` through reduction modulo `N`, computed by
  `TauCeti.ModularGroup.coe_smul_orbitQuotient_unimodular_zmod`.
* `TauCeti.ModularGroup.stabilizer_mk_unimodularOneZero`: the stabilizer of `(1 : 0)` is
  `Gamma0Projective N`.
* `TauCeti.ModularGroup.gamma0ProjectiveQuotientEquiv`: the equivariant bijection
  `PSL(2, ℤ) ⧸ Gamma0Projective N ≃ ℙ¹(ℤ/N)`, `g · Gamma0Projective N ↦ g • (1 : 0)`.
* `TauCeti.ModularGroup.permutationRepresentation_gamma0ProjectiveQuotientEquiv_trans`: numbering
  the cosets through this bijection turns the coset representation into the representation on
  `ℙ¹(ℤ/N)`.
* `TauCeti.ModularGroup.modularTriple_Gamma0Projective_σinf_apply` and its companions for `σ1`
  and `σ0`: the modular triple of `Gamma0Projective N` acts on `ℙ¹(ℤ/N)` by `T`, `S` and `U`,
  whose actions on coordinates are `TauCeti.ModularGroup.map_T_smul`,
  `TauCeti.ModularGroup.map_S_smul` and `TauCeti.ModularGroup.map_U_smul`
  (in `TauCeti.NumberTheory.Modular.Generators`).
* `TauCeti.ModularGroup.isPeriodicPt_modularTriple_Gamma0Projective_σinf_iff`: `T ^ j` fixes
  `σ • (1 : 0)` exactly when `σ⁻¹ T ^ j σ ∈ Γ₀(N)`.
* `TauCeti.ModularGroup.minimalPeriod_modularTriple_Gamma0Projective_σinf`: the length of the
  cycle of `σinf` through `(x : y)`.
* `TauCeti.ModularGroup.natCard_orbitQuotient_unimodular_zmod`: `ℙ¹(ℤ/N)` has
  `[SL(2, ℤ) : Γ₀(N)]` points.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer 2005, §3.8.
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press 1971, §1.6.
-/

open Matrix MulAction TauCeti.Module TauCeti.CongruenceSubgroup
open scoped MatrixGroups

public section

namespace TauCeti.ModularGroup

open _root_.ModularGroup

/-! ### The action of `PSL(2, ℤ)` on `ℙ¹(ℤ/N)` -/

variable {N : ℕ}

/-- **`PSL(2, ℤ)` acts on `ℙ¹(ℤ/N)`** through reduction modulo `N`: the matrix `-1` acts as the
unit `-1`, hence trivially. -/
noncomputable instance instMulActionPSLOrbitQuotientUnimodularZMod :
    MulAction PSL(2, ℤ)
      (orbitRel.Quotient (ZMod N)ˣ (unimodularSubMulAction (ZMod N) (Fin 2 → ZMod N))) :=
  MulAction.compHom _ <| QuotientGroup.lift (Subgroup.center SL(2, ℤ))
    ((MulAction.toPermHom SL(2, ZMod N)
        (orbitRel.Quotient (ZMod N)ˣ (unimodularSubMulAction (ZMod N) (Fin 2 → ZMod N)))).comp
      (SpecialLinearGroup.map (Int.castRingHom (ZMod N)))) fun g hg ↦ by
    rcases SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one.mp hg with rfl | rfl
    · exact one_mem _
    · exact MonoidHom.mem_ker.mpr <| Equiv.ext fun x ↦ by simp

/-- The class in `PSL(2, ℤ)` of a matrix `A ∈ SL(2, ℤ)` acts on `ℙ¹(ℤ/N)` as the reduction of `A`
modulo `N`. -/
@[simp]
theorem coe_smul_orbitQuotient_unimodular_zmod (A : SL(2, ℤ))
    (x : orbitRel.Quotient (ZMod N)ˣ (unimodularSubMulAction (ZMod N) (Fin 2 → ZMod N))) :
    (A : PSL(2, ℤ)) • x = SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A • x := by
  rw [MulAction.compHom_smul_def, QuotientGroup.lift_mk, MonoidHom.comp_apply,
    Equiv.Perm.smul_def, MulAction.toPermHom_apply, MulAction.toPerm_apply]

/-- `PSL(2, ℤ)` acts transitively on `ℙ¹(ℤ/N)`, since reduction `SL(2, ℤ) → SL(2, ℤ/N)` is
surjective. -/
instance instIsPretransitivePSLOrbitQuotientUnimodularZMod :
    IsPretransitive PSL(2, ℤ)
      (orbitRel.Quotient (ZMod N)ˣ (unimodularSubMulAction (ZMod N) (Fin 2 → ZMod N))) where
  exists_smul_eq x y := by
    obtain ⟨B, hB⟩ := exists_smul_eq SL(2, ZMod N) x y
    obtain ⟨A, rfl⟩ := SpecialLinearGroup.map_intCast_zmod_surjective B
    exact ⟨A, by rw [coe_smul_orbitQuotient_unimodular_zmod, hB]⟩

variable (N) in
/-- **The stabilizer of `(1 : 0)` in `PSL(2, ℤ)` is `Gamma0Projective N`**: a matrix fixes
`(1 : 0)` exactly when its lower-left entry vanishes modulo `N`. -/
theorem stabilizer_mk_unimodularOneZero :
    stabilizer PSL(2, ℤ)
        (Quotient.mk _ (unimodularOneZero (ZMod N)) :
          orbitRel.Quotient (ZMod N)ˣ (unimodularSubMulAction (ZMod N) (Fin 2 → ZMod N))) =
      Gamma0Projective N := by
  ext g
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  rw [mem_stabilizer_iff, mem_Gamma0Projective_mk, CongruenceSubgroup.Gamma0_mem,
    coe_smul_orbitQuotient_unimodular_zmod, SpecialLinearGroup.smul_mk_unimodularOneZero_eq_iff]
  simp

/-- A matrix `A ∈ SL(2, ℤ)` fixes the point `σ • (1 : 0)` of `ℙ¹(ℤ/N)` exactly when the conjugate
`σ⁻¹ A σ` lies in `Γ₀(N)`. -/
theorem coe_smul_coe_smul_mk_unimodularOneZero_eq_iff (A σ : SL(2, ℤ)) :
    (A : PSL(2, ℤ)) • (σ : PSL(2, ℤ)) •
        (Quotient.mk _ (unimodularOneZero (ZMod N)) :
          orbitRel.Quotient (ZMod N)ˣ (unimodularSubMulAction (ZMod N) (Fin 2 → ZMod N))) =
      (σ : PSL(2, ℤ)) • Quotient.mk _ (unimodularOneZero (ZMod N)) ↔
      σ⁻¹ * A * σ ∈ CongruenceSubgroup.Gamma0 N := by
  rw [← mem_Gamma0Projective_mk, ← stabilizer_mk_unimodularOneZero, mem_stabilizer_iff,
    QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_smul, mul_smul,
    inv_smul_eq_iff]

variable (N) in
/-- **The cosets of `Gamma0Projective N` are the points of `ℙ¹(ℤ/N)`**: the coset of `g` goes to
`g • (1 : 0)`, the class of the first column of `g` modulo `N`. -/
noncomputable def gamma0ProjectiveQuotientEquiv :
    PSL(2, ℤ) ⧸ Gamma0Projective N ≃
      orbitRel.Quotient (ZMod N)ˣ (unimodularSubMulAction (ZMod N) (Fin 2 → ZMod N)) :=
  (Subgroup.quotientEquivOfEq (stabilizer_mk_unimodularOneZero N).symm).trans
    (quotientStabilizerEquiv PSL(2, ℤ) _)

variable (N) in
/-- The coset of `g` goes to `g • (1 : 0)`. -/
@[simp]
theorem gamma0ProjectiveQuotientEquiv_mk (g : PSL(2, ℤ)) :
    gamma0ProjectiveQuotientEquiv N g =
      g • Quotient.mk _ (unimodularOneZero (ZMod N)) := by
  rw [gamma0ProjectiveQuotientEquiv, Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk,
    quotientStabilizerEquiv_mk]

variable (N) in
/-- The coset of the class of `A ∈ SL(2, ℤ)` goes to the class of its first column modulo `N`. -/
theorem gamma0ProjectiveQuotientEquiv_coe (A : SL(2, ℤ)) :
    gamma0ProjectiveQuotientEquiv N ((A : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ Gamma0Projective N) =
      SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A •
        Quotient.mk _ (unimodularOneZero (ZMod N)) := by
  rw [gamma0ProjectiveQuotientEquiv_mk, coe_smul_orbitQuotient_unimodular_zmod]

/-- The bijection `PSL(2, ℤ) ⧸ Gamma0Projective N ≃ ℙ¹(ℤ/N)` is `PSL(2, ℤ)`-equivariant. -/
@[simp]
theorem gamma0ProjectiveQuotientEquiv_smul (g : PSL(2, ℤ)) (q : PSL(2, ℤ) ⧸ Gamma0Projective N) :
    gamma0ProjectiveQuotientEquiv N (g • q) = g • gamma0ProjectiveQuotientEquiv N q := by
  induction q using QuotientGroup.induction_on with | H h => ?_
  rw [MulAction.Quotient.smul_mk, gamma0ProjectiveQuotientEquiv_mk,
    gamma0ProjectiveQuotientEquiv_mk, smul_eq_mul, mul_smul]

/-- **The coset representation of `Gamma0Projective N` is the action on `ℙ¹(ℤ/N)`.** Numbering
the cosets of `Gamma0Projective N` by a numbering `f` of `ℙ¹(ℤ/N)`, through
`gamma0ProjectiveQuotientEquiv`, the permutation of every `g ∈ PSL(2, ℤ)` is the permutation by
which `g` acts on `ℙ¹(ℤ/N)`, read through `f`. -/
@[simp]
theorem permutationRepresentation_gamma0ProjectiveQuotientEquiv_trans {β : Type*}
    (f : orbitRel.Quotient (ZMod N)ˣ (unimodularSubMulAction (ZMod N) (Fin 2 → ZMod N)) ≃ β) :
    ((gamma0ProjectiveQuotientEquiv N).trans f).permutationRepresentation (G := PSL(2, ℤ)) =
      f.permutationRepresentation :=
  Equiv.permutationRepresentation_eq_of_map_smul _ fun g q ↦ by simp

/-- Read through `gamma0ProjectiveQuotientEquiv` and a numbering `f` of `ℙ¹(ℤ/N)`, the coset
permutation of the class of `A ∈ SL(2, ℤ)` sends the point `(x : y)` to `A (x, y)` reduced
modulo `N`. -/
theorem permutationRepresentation_gamma0ProjectiveQuotientEquiv_trans_apply_mk {β : Type*}
    (f : orbitRel.Quotient (ZMod N)ˣ (unimodularSubMulAction (ZMod N) (Fin 2 → ZMod N)) ≃ β)
    (A : SL(2, ℤ)) (v : unimodularSubMulAction (ZMod N) (Fin 2 → ZMod N)) :
    ((gamma0ProjectiveQuotientEquiv N).trans f).permutationRepresentation (A : PSL(2, ℤ))
        (f (Quotient.mk _ v)) =
      f (Quotient.mk _ (SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A • v)) := by
  rw [permutationRepresentation_gamma0ProjectiveQuotientEquiv_trans,
    Equiv.permutationRepresentation_apply, Equiv.symm_apply_apply,
    coe_smul_orbitQuotient_unimodular_zmod, orbitRel.Quotient.smul_mk]

/-! ### The modular triple of `Gamma0Projective N` -/

section ModularTriple

variable {n : ℕ}
  (f : orbitRel.Quotient (ZMod N)ˣ (unimodularSubMulAction (ZMod N) (Fin 2 → ZMod N)) ≃ Fin n)
  (v : unimodularSubMulAction (ZMod N) (Fin 2 → ZMod N))

/-- **`σinf` of `Gamma0Projective N` on `ℙ¹(ℤ/N)`** is the action of `T`, `(x : y) ↦ (x + y : y)`
(`TauCeti.ModularGroup.map_T_smul`). -/
theorem modularTriple_Gamma0Projective_σinf_apply :
    (modularTriple (Gamma0Projective N) ((gamma0ProjectiveQuotientEquiv N).trans f)).σinf
        (f (Quotient.mk _ v)) =
      f (Quotient.mk _ (SpecialLinearGroup.map (Int.castRingHom (ZMod N)) T • v)) := by
  rw [modularTriple_σinf, permutationRepresentation_gamma0ProjectiveQuotientEquiv_trans_apply_mk]

/-- **`σ1` of `Gamma0Projective N` on `ℙ¹(ℤ/N)`** is the action of `S`, `(x : y) ↦ (-y : x)`
(`TauCeti.ModularGroup.map_S_smul`). -/
theorem modularTriple_Gamma0Projective_σ1_apply :
    (modularTriple (Gamma0Projective N) ((gamma0ProjectiveQuotientEquiv N).trans f)).σ1
        (f (Quotient.mk _ v)) =
      f (Quotient.mk _ (SpecialLinearGroup.map (Int.castRingHom (ZMod N)) S • v)) := by
  rw [modularTriple_σ1, permutationRepresentation_gamma0ProjectiveQuotientEquiv_trans_apply_mk]

/-- **`σ0` of `Gamma0Projective N` on `ℙ¹(ℤ/N)`** is the action of `U = S T⁻¹`,
`(x : y) ↦ (-y : x - y)` (`TauCeti.ModularGroup.map_U_smul`). -/
theorem modularTriple_Gamma0Projective_σ0_apply :
    (modularTriple (Gamma0Projective N) ((gamma0ProjectiveQuotientEquiv N).trans f)).σ0
        (f (Quotient.mk _ v)) =
      f (Quotient.mk _ (SpecialLinearGroup.map (Int.castRingHom (ZMod N)) U • v)) := by
  rw [modularTriple_σ0, permutationRepresentation_gamma0ProjectiveQuotientEquiv_trans_apply_mk]

/-- `T ^ j` fixes the point `σ • (1 : 0)` of `ℙ¹(ℤ/N)`, that is, this point is periodic of period
`j` for `σinf`, exactly when the conjugate `σ⁻¹ T ^ j σ` lies in `Γ₀(N)`. -/
theorem isPeriodicPt_modularTriple_Gamma0Projective_σinf_iff (σ : SL(2, ℤ)) (j : ℕ) :
    Function.IsPeriodicPt
        (modularTriple (Gamma0Projective N) ((gamma0ProjectiveQuotientEquiv N).trans f)).σinf j
        (f ((σ : PSL(2, ℤ)) • Quotient.mk _ (unimodularOneZero (ZMod N)))) ↔
      σ⁻¹ * T ^ j * σ ∈ CongruenceSubgroup.Gamma0 N := by
  rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow, modularTriple_σinf,
    ← map_pow, ← QuotientGroup.mk_pow, ← coe_smul_coe_smul_mk_unimodularOneZero_eq_iff,
    permutationRepresentation_gamma0ProjectiveQuotientEquiv_trans,
    Equiv.permutationRepresentation_apply]
  simp

/-- **The cusp widths of `Gamma0Projective N` on `ℙ¹(ℤ/N)`.** The cycle of `σinf` through
`(x : y)` has length `N / (d · gcd(d, N / d))`, where `d = gcd(y, N)`. -/
theorem minimalPeriod_modularTriple_Gamma0Projective_σinf {d : ℕ}
    (hd : Nat.gcd ((v : Fin 2 → ZMod N) 1).val N = d) :
    Function.minimalPeriod
        (modularTriple (Gamma0Projective N) ((gamma0ProjectiveQuotientEquiv N).trans f)).σinf
        (f (Quotient.mk _ v)) =
      N / (d * Nat.gcd d (N / d)) := by
  -- the numbering `f` makes `ℙ¹(ℤ/N)` finite, which `ℙ¹(ℤ)` is not
  have : NeZero N := ⟨by
    rintro rfl
    have := Finite.of_equiv _ f.symm
    have := infinite_orbitQuotient_unimodular_fin_two (ZMod 0)
    exact not_finite (orbitRel.Quotient (ZMod 0)ˣ
      (unimodularSubMulAction (ZMod 0) (Fin 2 → ZMod 0)))⟩
  -- write `v` as the first column of the reduction of some `σ ∈ SL(2, ℤ)`
  obtain ⟨B, hB⟩ := SpecialLinearGroup.exists_smul_unimodularOneZero_eq v
  obtain ⟨σ, rfl⟩ := SpecialLinearGroup.map_intCast_zmod_surjective B
  have hv : (Quotient.mk _ v : orbitRel.Quotient (ZMod N)ˣ
      (unimodularSubMulAction (ZMod N) (Fin 2 → ZMod N))) =
      (σ : PSL(2, ℤ)) • Quotient.mk _ (unimodularOneZero (ZMod N)) := by
    rw [coe_smul_orbitQuotient_unimodular_zmod, orbitRel.Quotient.smul_mk, hB]
  have hc : (v : Fin 2 → ZMod N) 1 = ((σ 1 0 : ℤ) : ZMod N) := by
    rw [← hB, SpecialLinearGroup.coe_smul_unimodularOneZero]
    simp
  -- `d` is the divisor of the cusp `σ⁻¹ ∞` of `Γ₀(N)`, whose width is the claimed length
  rw [hc, ZMod.gcd_val_intCast, ← Int.neg_gcd, ← SpecialLinearGroup.inv_apply_one_zero] at hd
  rw [← hd, ← cuspWidthGamma0_eq_div_mul_gcd]
  refine Nat.dvd_right_iff_eq.mp fun j ↦ ?_
  rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, hv,
    isPeriodicPt_modularTriple_Gamma0Projective_σinf_iff, ← Int.natCast_dvd_natCast,
    ← conj_T_zpow_mem_Gamma0_iff_cuspWidthGamma0_dvd, inv_inv, zpow_natCast]

end ModularTriple

variable (N) in
/-- **`ℙ¹(ℤ/N)` has `[SL(2, ℤ) : Γ₀(N)]` points.** -/
theorem natCard_orbitQuotient_unimodular_zmod :
    Nat.card (orbitRel.Quotient (ZMod N)ˣ (unimodularSubMulAction (ZMod N) (Fin 2 → ZMod N))) =
      (CongruenceSubgroup.Gamma0 N).index := by
  rw [← Gamma0Projective_index, Subgroup.index, Nat.card_congr (gamma0ProjectiveQuotientEquiv N)]

end TauCeti.ModularGroup
