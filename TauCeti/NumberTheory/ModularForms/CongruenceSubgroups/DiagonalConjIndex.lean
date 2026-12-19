/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import TauCeti.LinearAlgebra.Matrix.Adjugate.Line
public import Mathlib.Algebra.Field.ZMod
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.LevelSubgroup
import TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
import TauCeti.LinearAlgebra.Projectivization.Basic
import TauCeti.GroupTheory.Coset.Basic
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# The degree of the determinant-`p` double coset at tame level

Let `p` be prime, `N` prime to `p`, and `Γ(N) ≤ Γ ≤ SL(2, ℤ)`. Write `Γ_ℚ` for the image of `Γ`
in `GL(2, ℚ)`, `H` for the image of `Γ` in `GL(2, ℤ/N)`, and `g = diag(p, 1)`, both in `GL(2, ℚ)`
and in `GL(2, ℤ/N)`. The degree of the double coset `Γ g Γ`, that is the relative index
`[Γ_ℚ : Γ_ℚ ∩ g Γ_ℚ g⁻¹]`, is `p + 1` times the tame index `[H : H ∩ g H g⁻¹]`
(`CongruenceSubgroup.relIndex_conj_diag_eq_tameIndex_mul`).

For `γ ∈ Γ`, the conjugate `g⁻¹ γ g` is integral exactly when `p` divides the upper right entry
of `γ`. When it is, the reduction of `g⁻¹ γ g` modulo `N` is the conjugate of the reduction of
`γ`, and since `Γ` contains `Γ(N)` it lies in `Γ` exactly when that reduction lies in `H`. So the
pullback of `Γ_ℚ ∩ g Γ_ℚ g⁻¹` to `Γ` is the intersection of the pullback of `H ∩ g H g⁻¹` with
the transpose `Γ⁰(p)` of `Γ₀(p)`. As `Γ(N)` lies in the first and `Γ(p)` in the second, the two
conditions are independent, and the index of `Γ⁰(p)` contributes the factor `p + 1`
(`CongruenceSubgroup.relIndex_eq_index_of_Gamma_le`).

When `e = [H : H ∩ g H g⁻¹]` exceeds one, the literal double coset therefore has `e (p + 1)`
left cosets rather than the `p + 1` branches of the local correspondence at `p`.

These left cosets are the `γ g Γ_ℚ` for `γ ∈ Γ`, and `γ g Γ_ℚ = γ' g Γ_ℚ` exactly when `γ⁻¹ γ'`
lies in `CongruenceSubgroup.diagConjSubgroup p Γ`, the pullback of `g Γ_ℚ g⁻¹`
(`CongruenceSubgroup.mk_mapGL_mul_diagonal_eq_mk_iff`). Each one has an integral
determinant-`p` representative `M = γ g`, and `CongruenceSubgroup.diagCosetLine` sends it to the
image of `adj(M)ᵀ` modulo `p`, a point of `ℙ¹(𝔽_p)`: the line through `(d, -b)` for
`γ = [[a, b], [c, d]]` (`CongruenceSubgroup.diagCosetLine_mk_eq_adjugateLine`). Every other
integral representative `γ g δ`, with `δ ∈ Γ`, gives the same point
(`CongruenceSubgroup.diagCosetLine_mk_eq_adjugateLine_mul`). Two cosets have the
same point exactly when they agree modulo `Γ ∩ Γ⁰(p)`, whose `p + 1` cosets in `Γ` match the
`p + 1` points of `ℙ¹(𝔽_p)`. So the map is surjective
(`CongruenceSubgroup.diagCosetLine_surjective`) and each of its fibers has `e` elements
(`CongruenceSubgroup.natCard_diagCosetLine_preimage`). By
`TauCeti.BinaryQuadraticForm.exists_map_eq_normalizedAction_inv_iff`, for an integral binary form
`Q` the transform `M⁻¹ · Q` is integral exactly when `Q` vanishes modulo `p` at this point.

## References

* F. Calegari and D. Geraghty, *Minimal modularity lifting for nonregular symplectic
  representations*, Duke Math. J. 169 (2020), Lemma 8.3 (internal pagination p. 58), whose
  full-level coset count this refines by the tame index.
-/

public section

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups Pointwise LinearAlgebra.Projectivization

namespace CongruenceSubgroup

variable {N p : ℕ}

/-- Conjugation by the rational matrix `diag(p, 1)`: the conjugate `g⁻¹ γ g` has entries
`a, b / p, p c, d`. -/
private theorem diag_inv_mul_mul_apply (hp : (p : ℚ) ≠ 0) (γ : SL(2, ℤ)) (i j : Fin 2) :
    (((GeneralLinearGroup.diagonal ![Units.mk0 (p : ℚ) hp, 1])⁻¹ * mapGL ℚ γ *
        GeneralLinearGroup.diagonal ![Units.mk0 (p : ℚ) hp, 1] : GL (Fin 2) ℚ) :
        Matrix (Fin 2) (Fin 2) ℚ) i j =
      ![![(γ 0 0 : ℚ), γ 0 1 / p], ![p * γ 1 0, γ 1 1]] i j := by
  rw [TauCeti.diagGL_inv_mul_mul_apply, mapGL_coe_matrix]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp

/-- If `δ = g⁻¹ γ g` for `g = diag(p, 1)`, the entries of `δ` are `a, b / p, p c, d`, stated as
identities between integers. -/
private theorem apply_eq_of_mapGL_eq_diag_conj (hp : (p : ℚ) ≠ 0) {γ δ : SL(2, ℤ)}
    (h : mapGL ℚ δ = (GeneralLinearGroup.diagonal ![Units.mk0 (p : ℚ) hp, 1])⁻¹ *
      mapGL ℚ γ * GeneralLinearGroup.diagonal ![Units.mk0 (p : ℚ) hp, 1]) :
    δ 0 0 = γ 0 0 ∧ γ 0 1 = p * δ 0 1 ∧ δ 1 0 = p * γ 1 0 ∧ δ 1 1 = γ 1 1 := by
  have hentry (i j : Fin 2) :=
    congrArg (fun g : GL (Fin 2) ℚ ↦ (g : Matrix (Fin 2) (Fin 2) ℚ) i j) h
  simp only [diag_inv_mul_mul_apply, mapGL_coe_matrix] at hentry
  have h00 : ((δ 0 0 : ℤ) : ℚ) = γ 0 0 := by simpa using hentry 0 0
  have h01 : ((γ 0 1 : ℤ) : ℚ) = p * δ 0 1 := by
    have : ((δ 0 1 : ℤ) : ℚ) = γ 0 1 / p := by simpa using hentry 0 1
    rw [eq_div_iff hp] at this
    linear_combination -this
  have h10 : ((δ 1 0 : ℤ) : ℚ) = p * γ 1 0 := by simpa using hentry 1 0
  have h11 : ((δ 1 1 : ℤ) : ℚ) = γ 1 1 := by simpa using hentry 1 1
  exact ⟨by exact_mod_cast h00, by exact_mod_cast h01, by exact_mod_cast h10,
    by exact_mod_cast h11⟩

/-- The conjugate of an integral determinant-one matrix by `diag(p, 1)` is integral exactly when
`p` divides its upper right entry. -/
private theorem exists_mapGL_eq_diag_conj_iff (hp : (p : ℚ) ≠ 0) (γ : SL(2, ℤ)) :
    (∃ δ : SL(2, ℤ), mapGL ℚ δ = (GeneralLinearGroup.diagonal ![Units.mk0 (p : ℚ) hp, 1])⁻¹ *
        mapGL ℚ γ * GeneralLinearGroup.diagonal ![Units.mk0 (p : ℚ) hp, 1]) ↔
      (p : ℤ) ∣ γ 0 1 := by
  constructor
  · rintro ⟨δ, hδ⟩
    exact ⟨δ 0 1, (apply_eq_of_mapGL_eq_diag_conj hp hδ).2.1⟩
  · rintro ⟨b, hb⟩
    refine ⟨TauCeti.conjInvScale p γ b hb, Units.ext <| Matrix.ext fun i j ↦ ?_⟩
    simp only [diag_inv_mul_mul_apply, mapGL_coe_matrix]
    have hbQ : (γ 0 1 : ℚ) = p * b := by exact_mod_cast hb
    fin_cases i <;> fin_cases j <;> simp [hbQ, hp]

/-- If `g⁻¹ γ g = δ` for `g = diag(p, 1)` over `ℚ`, then the same holds modulo `N` for the
reductions, with `g` read in `GL(2, ℤ/N)`. -/
private theorem mapGL_zmod_eq_diag_conj (hp : (p : ℚ) ≠ 0) (hpN : p.Coprime N) {γ δ : SL(2, ℤ)}
    (h : mapGL ℚ δ = (GeneralLinearGroup.diagonal ![Units.mk0 (p : ℚ) hp, 1])⁻¹ *
      mapGL ℚ γ * GeneralLinearGroup.diagonal ![Units.mk0 (p : ℚ) hp, 1]) :
    mapGL (ZMod N) δ =
      (GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime p hpN, 1])⁻¹ * mapGL (ZMod N) γ *
        GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime p hpN, 1] := by
  have hpu : (p : ZMod N) * ((ZMod.unitOfCoprime p hpN)⁻¹ : (ZMod N)ˣ) = 1 := by
    rw [← ZMod.coe_unitOfCoprime p hpN]
    exact Units.mul_inv _
  obtain ⟨h00, h01, h10, h11⟩ := apply_eq_of_mapGL_eq_diag_conj hp h
  refine Units.ext <| Matrix.ext fun i j ↦ ?_
  rw [TauCeti.diagGL_inv_mul_mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [h00, h11, h10, h01, ← mul_assoc, mul_comm _ (p : ZMod N), hpu]

/-- The pullback to `SL(2, ℤ)` of `Γ_ℚ ∩ g Γ_ℚ g⁻¹`, for `g = diag(p, 1)`, is cut out inside `Γ`
by the transpose of `Γ₀(p)` and the pullback of `H ∩ g H g⁻¹` from `GL(2, ℤ/N)`. -/
private theorem mem_comap_conj_diag_iff (hp : p.Prime) (hpN : p.Coprime N)
    {Γ : Subgroup SL(2, ℤ)} (hΓ : Gamma N ≤ Γ) (γ : SL(2, ℤ)) :
    γ ∈ (ConjAct.toConjAct (GeneralLinearGroup.diagonal
          ![Units.mk0 (p : ℚ) (by exact_mod_cast hp.ne_zero), 1]) •
        Γ.map (mapGL ℚ)).comap (mapGL ℚ) ↔
      γ ∈ upperGamma0 p ∧
        γ ∈ (ConjAct.toConjAct (GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime p hpN, 1]) •
          Γ.map (mapGL (ZMod N))).comap (mapGL (ZMod N)) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simp only [Subgroup.mem_comap, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
    ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv, mem_upperGamma0_iff_dvd]
  constructor
  · rintro ⟨δ, hδΓ, hδ⟩
    refine ⟨(exists_mapGL_eq_diag_conj_iff hp0 γ).mp ⟨δ, hδ⟩, ?_⟩
    rw [← mapGL_zmod_eq_diag_conj hp0 hpN hδ]
    exact ⟨δ, hδΓ, rfl⟩
  · rintro ⟨hdvd, hN⟩
    obtain ⟨δ, hδ⟩ := (exists_mapGL_eq_diag_conj_iff hp0 γ).mpr hdvd
    rw [← mapGL_zmod_eq_diag_conj hp0 hpN hδ] at hN
    -- `Γ(N) ≤ Γ` is the kernel of the reduction, so `Γ` is saturated for it
    exact ⟨δ, (Subgroup.comap_map_eq_self ((TauCeti.ker_mapGL_zmod N).le.trans hΓ)).le hN, hδ⟩

/-- **The degree of the determinant-`p` double coset at tame level.** Let `p` be prime, `N` prime
to `p`, and `Γ(N) ≤ Γ ≤ SL(2, ℤ)`. Let `Γ_ℚ` be the image of `Γ` in `GL(2, ℚ)`, `H` the image of
`Γ` in `GL(2, ℤ/N)`, and `g = diag(p, 1)` in both groups. Then the degree
`[Γ_ℚ : Γ_ℚ ∩ g Γ_ℚ g⁻¹]` of the double coset `Γ g Γ` is `p + 1` times the tame index
`[H : H ∩ g H g⁻¹]`. -/
theorem relIndex_conj_diag_eq_tameIndex_mul (hp : p.Prime) (hpN : p.Coprime N)
    {Γ : Subgroup SL(2, ℤ)} (hΓ : Gamma N ≤ Γ) :
    (ConjAct.toConjAct (GeneralLinearGroup.diagonal
          ![Units.mk0 (p : ℚ) (by exact_mod_cast hp.ne_zero), 1]) •
        Γ.map (mapGL ℚ)).relIndex (Γ.map (mapGL ℚ)) =
      (p + 1) *
        (ConjAct.toConjAct (GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime p hpN, 1]) •
            (Γ.map (map (Int.castRingHom (ZMod N)))).map toGL).relIndex
          ((Γ.map (map (Int.castRingHom (ZMod N)))).map toGL) := by
  have hψ : (toGL.comp (map (Int.castRingHom (ZMod N))) : SL(2, ℤ) →* GL (Fin 2) (ZMod N)) =
      mapGL (ZMod N) := by
    rw [mapGL, algebraMap_int_eq (ZMod N)]
  set L := (ConjAct.toConjAct (GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime p hpN, 1]) •
    Γ.map (mapGL (ZMod N))).comap (mapGL (R := ℤ) (ZMod N))
  -- `Γ(N)` is the kernel of the reduction modulo `N`, so it lies in every pullback `L`
  have hLN : Gamma N ≤ L ⊓ Γ :=
    le_inf ((TauCeti.ker_mapGL_zmod N).ge.trans (Subgroup.ker_le_comap _ _)) hΓ
  have hkey : (ConjAct.toConjAct (GeneralLinearGroup.diagonal
      ![Units.mk0 (p : ℚ) (by exact_mod_cast hp.ne_zero), 1]) • Γ.map (mapGL ℚ)).comap
        (mapGL ℚ) ⊓ Γ = (upperGamma0 p ⊓ L) ⊓ Γ := by
    ext γ
    simp only [Subgroup.mem_inf]
    rw [mem_comap_conj_diag_iff hp hpN hΓ]
  -- Step 1: pull both relative indices back to relative indices in `Γ`, along `mapGL ℚ` on the
  -- left and along the reduction `mapGL (ZMod N)` on the right.
  rw [Subgroup.map_map, hψ, ← Subgroup.relIndex_comap, ← Subgroup.relIndex_comap]
  -- Step 2: the pullback of `Γ_ℚ ∩ g Γ_ℚ g⁻¹` meets `Γ` in `Γ⁰(p) ⊓ L ⊓ Γ` (`hkey`); intersect
  -- with `Γ` to apply it, then drop the intersection again.
  rw [← Subgroup.inf_relIndex_right, hkey, Subgroup.inf_relIndex_right]
  -- Step 3: by the tower law `[Γ : Γ⁰(p) ⊓ L] = [L ⊓ Γ : Γ⁰(p) ⊓ (L ⊓ Γ)] · [Γ : L]`, and the first
  -- factor is `[SL(2, ℤ) : Γ⁰(p)] = p + 1` because `Γ(p) ≤ Γ⁰(p)` and `Γ(N) ≤ L ⊓ Γ`.
  rw [← Subgroup.relIndex_inf_mul_relIndex,
    relIndex_eq_index_of_Gamma_le hpN (Gamma_le_upperGamma0 p) hLN, upperGamma0_prime_index hp]

/-! ### The projective point of a left coset of `Γ g Γ` -/

section Cosets

section Stabilizer

variable (p) [NeZero p] (Γ : Subgroup SL(2, ℤ))

/-- For `g = diag(p, 1)`, the elements `γ` of `SL(2, ℤ)` with `g⁻¹ γ g ∈ Γ` in `GL(2, ℚ)`. Inside
`Γ` they form the stabilizer of the left coset `g Γ`, so the quotient
`Γ ⧸ (diagConjSubgroup p Γ).subgroupOf Γ` indexes the left cosets `γ g Γ` of the double coset
`Γ g Γ`. -/
def diagConjSubgroup : Subgroup SL(2, ℤ) :=
  (ConjAct.toConjAct (GeneralLinearGroup.diagonal
      ![Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr (NeZero.ne p)), 1]) •
    Γ.map (mapGL ℚ)).comap (mapGL ℚ)

variable {p Γ}

/-- `γ` lies in `diagConjSubgroup p Γ` when `g⁻¹ γ g` is the image of an element of `Γ`, for
`g = diag(p, 1)`. -/
theorem mem_diagConjSubgroup_iff {γ : SL(2, ℤ)} :
    γ ∈ diagConjSubgroup p Γ ↔ ∃ δ ∈ Γ, mapGL ℚ δ =
      (GeneralLinearGroup.diagonal
          ![Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr (NeZero.ne p)), 1])⁻¹ *
        mapGL ℚ γ *
          GeneralLinearGroup.diagonal ![Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr (NeZero.ne p)), 1]
    := by
  simp only [diagConjSubgroup, Subgroup.mem_comap, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    ConjAct.smul_def, ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv,
    Subgroup.mem_map]

/-- Two left cosets `γ g Γ` and `γ' g Γ` of the double coset `Γ g Γ` in `GL(2, ℚ)`, for
`g = diag(p, 1)`, agree exactly when `γ⁻¹ γ'` lies in `diagConjSubgroup p Γ`. So `γ ↦ γ g Γ`
identifies `Γ ⧸ (diagConjSubgroup p Γ).subgroupOf Γ` with the left cosets contained in `Γ g Γ`. -/
theorem mk_mapGL_mul_diagonal_eq_mk_iff {γ γ' : SL(2, ℤ)} :
    (QuotientGroup.mk (mapGL ℚ γ * GeneralLinearGroup.diagonal
          ![Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr (NeZero.ne p)), 1]) :
        GL (Fin 2) ℚ ⧸ Γ.map (mapGL ℚ)) =
      QuotientGroup.mk (mapGL ℚ γ' * GeneralLinearGroup.diagonal
          ![Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr (NeZero.ne p)), 1]) ↔
      γ⁻¹ * γ' ∈ diagConjSubgroup p Γ := by
  rw [QuotientGroup.eq, mem_diagConjSubgroup_iff, Subgroup.mem_map, map_mul, map_inv]
  simp only [_root_.mul_inv_rev, mul_assoc]

/-- Every element of `diagConjSubgroup p Γ` has upper right entry divisible by `p`. -/
theorem diagConjSubgroup_le_upperGamma0 : diagConjSubgroup p Γ ≤ upperGamma0 p := by
  intro γ hγ
  obtain ⟨δ, -, hδ⟩ := mem_diagConjSubgroup_iff.mp hγ
  exact mem_upperGamma0_iff_dvd.mpr ((exists_mapGL_eq_diag_conj_iff _ γ).mp ⟨δ, hδ⟩)

end Stabilizer

variable [hp : Fact p.Prime] {Γ : Subgroup SL(2, ℤ)}

/-- The degree of `Γ g Γ` as an index in `Γ`: `[Γ : Γ ∩ diagConjSubgroup p Γ]` is `p + 1` times
the tame index `[H : H ∩ g H g⁻¹]`. -/
theorem relIndex_diagConjSubgroup (hpN : p.Coprime N) (hΓ : Gamma N ≤ Γ) :
    (diagConjSubgroup p Γ).relIndex Γ =
      (p + 1) *
        (ConjAct.toConjAct (GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime p hpN, 1]) •
            (Γ.map (map (Int.castRingHom (ZMod N)))).map toGL).relIndex
          ((Γ.map (map (Int.castRingHom (ZMod N)))).map toGL) := by
  rw [diagConjSubgroup, Subgroup.relIndex_comap]
  exact relIndex_conj_diag_eq_tameIndex_mul hp.out hpN hΓ

variable (p) in
/-- The lines through `(d, -b)` and `(d', -b')` modulo `p` agree exactly when `γ⁻¹ γ'` lies in
`Γ⁰(p)`. -/
private theorem mk_coset_vec_eq_iff (γ γ' : SL(2, ℤ)) :
    Projectivization.mk (ZMod p) _
          (intCast_vecCons_apply_one_one_neg_apply_zero_one_ne_zero (R := ZMod p) γ) =
        Projectivization.mk (ZMod p) _
          (intCast_vecCons_apply_one_one_neg_apply_zero_one_ne_zero (R := ZMod p) γ') ↔
      γ⁻¹ * γ' ∈ upperGamma0 p := by
  rw [Projectivization.mk_eq_mk_iff_det_eq_zero, mem_upperGamma0_iff_dvd,
    inv_mul_apply_zero_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd, det_fin_two]
  simp only [of_apply, cons_val_zero, cons_val_one, cons_val', empty_val', cons_val_fin_one]
  push_cast
  constructor <;> intro h <;> linear_combination -h

variable (p) in
/-- At tame level, `Γ ∩ Γ⁰(p)` has index `p + 1` in `Γ`, as `Γ⁰(p)` does in `SL(2, ℤ)`. -/
private theorem index_upperGamma0_subgroupOf (hpN : p.Coprime N) (hΓ : Gamma N ≤ Γ) :
    ((upperGamma0 p).subgroupOf Γ).index = p + 1 := by
  rw [← Subgroup.relIndex, relIndex_eq_index_of_Gamma_le hpN (Gamma_le_upperGamma0 p) hΓ,
    upperGamma0_prime_index hp.out]

variable (p Γ) in
/-- The point of `ℙ¹(𝔽_p)` attached to a coset of `Γ ∩ Γ⁰(p)` in `Γ`: the line through `(d, -b)`
modulo `p` for a representative `γ = [[a, b], [c, d]]`. It is injective
(`CongruenceSubgroup.upperCosetLine_injective`), at tame level a bijection
(`CongruenceSubgroup.upperCosetLine_bijective`), and `CongruenceSubgroup.diagCosetLine` is built
from it. -/
noncomputable def upperCosetLine :
    Γ ⧸ (upperGamma0 p).subgroupOf Γ → ℙ (ZMod p) (Fin 2 → ZMod p) :=
  Quotient.lift (fun γ : Γ ↦ Projectivization.mk (ZMod p) _
      (intCast_vecCons_apply_one_one_neg_apply_zero_one_ne_zero (R := ZMod p) γ))
    fun _ _ h ↦ (mk_coset_vec_eq_iff p _ _).mpr <|
      Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp h)

/-- The point of the coset of `γ` is the line through `(d, -b)` for `γ = [[a, b], [c, d]]`. -/
@[simp]
theorem upperCosetLine_mk (γ : Γ) :
    upperCosetLine p Γ (γ : Γ ⧸ (upperGamma0 p).subgroupOf Γ) =
      Projectivization.mk (ZMod p) _
        (intCast_vecCons_apply_one_one_neg_apply_zero_one_ne_zero (R := ZMod p) γ) :=
  (rfl)

/-- Two cosets of `Γ ∩ Γ⁰(p)` in `Γ` with the same point of `ℙ¹(𝔽_p)` are equal. -/
theorem upperCosetLine_injective : Function.Injective (upperCosetLine p Γ) := by
  intro c c' h
  induction c using QuotientGroup.induction_on with | H γ => ?_
  induction c' using QuotientGroup.induction_on with | H γ' => ?_
  rw [upperCosetLine_mk, upperCosetLine_mk] at h
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
  exact (mk_coset_vec_eq_iff p _ _).mp h

/-- At tame level, the point map on the cosets of `Γ ∩ Γ⁰(p)` in `Γ` is a bijection onto
`ℙ¹(𝔽_p)`: it is injective, and both sides have `p + 1` elements. -/
theorem upperCosetLine_bijective (hpN : p.Coprime N) (hΓ : Gamma N ≤ Γ) :
    Function.Bijective (upperCosetLine p Γ) := by
  -- both sides have `p + 1` elements: `[Γ : Γ ∩ Γ⁰(p)] = [SL(2, ℤ) : Γ⁰(p)]` as `Γ(N) ≤ Γ`
  refine upperCosetLine_injective.bijective_of_nat_card_le ?_
  rw [Projectivization.card_of_finrank_two _ _ (by simp), Nat.card_zmod,
    ← Subgroup.index_eq_card, index_upperGamma0_subgroupOf p hpN hΓ]

/-- At tame level, the cosets of `Γ ∩ Γ⁰(p)` in `Γ` correspond to the points of `ℙ¹(𝔽_p)`, by
`CongruenceSubgroup.upperCosetLine`. -/
noncomputable def upperCosetLineEquiv (hpN : p.Coprime N) (hΓ : Gamma N ≤ Γ) :
    Γ ⧸ (upperGamma0 p).subgroupOf Γ ≃ ℙ (ZMod p) (Fin 2 → ZMod p) :=
  Equiv.ofBijective _ (upperCosetLine_bijective hpN hΓ)

@[simp]
theorem upperCosetLineEquiv_apply (hpN : p.Coprime N) (hΓ : Gamma N ≤ Γ)
    (c : Γ ⧸ (upperGamma0 p).subgroupOf Γ) :
    upperCosetLineEquiv hpN hΓ c = upperCosetLine p Γ c := by
  rw [upperCosetLineEquiv, Equiv.ofBijective_apply]

variable (p Γ) in
/-- **The projective point of a determinant-`p` coset.** For `g = diag(p, 1)`, the left coset
`γ g Γ` of the double coset `Γ g Γ` is sent to the image modulo `p` of `adj(M)ᵀ` for any integral
representative `M` of the coset, a point of `ℙ¹(𝔽_p)`: the line through `(d, -b)` for
`γ = [[a, b], [c, d]]` (`CongruenceSubgroup.diagCosetLine_mk`,
`CongruenceSubgroup.diagCosetLine_mk_eq_adjugateLine`,
`CongruenceSubgroup.diagCosetLine_mk_eq_adjugateLine_mul`).
It is `CongruenceSubgroup.upperCosetLine` composed with the projection to the cosets of
`Γ ∩ Γ⁰(p)` (`CongruenceSubgroup.diagCosetLine_eq_upperCosetLine`). When `p ∤ N` and
`Γ(N) ≤ Γ`, it is surjective (`CongruenceSubgroup.diagCosetLine_surjective`) and each fiber has as
many elements as the tame index `[H : H ∩ g H g⁻¹]`
(`CongruenceSubgroup.natCard_diagCosetLine_preimage`). -/
noncomputable def diagCosetLine :
    Γ ⧸ (diagConjSubgroup p Γ).subgroupOf Γ → ℙ (ZMod p) (Fin 2 → ZMod p) :=
  upperCosetLine p Γ ∘
    Subgroup.quotientMapOfLE (Subgroup.subgroupOf_mono Γ diagConjSubgroup_le_upperGamma0)

/-- The point of a coset `γ g Γ` only depends on its image in `Γ ⧸ (Γ ∩ Γ⁰(p))`: `diagCosetLine`
is `upperCosetLine` composed with the projection `Γ ⧸ (Γ ∩ diagConjSubgroup p Γ) → Γ ⧸ (Γ ∩ Γ⁰(p))`.
-/
theorem diagCosetLine_eq_upperCosetLine
    (c : Γ ⧸ (diagConjSubgroup p Γ).subgroupOf Γ) :
    diagCosetLine p Γ c = upperCosetLine p Γ
      (Subgroup.quotientMapOfLE (Subgroup.subgroupOf_mono Γ diagConjSubgroup_le_upperGamma0) c) :=
  (rfl)

/-- The point of the coset `γ g Γ` is the line through `(d, -b)` for `γ = [[a, b], [c, d]]`. -/
@[simp]
theorem diagCosetLine_mk (γ : Γ) :
    diagCosetLine p Γ (γ : Γ ⧸ (diagConjSubgroup p Γ).subgroupOf Γ) =
      Projectivization.mk (ZMod p) _
        (intCast_vecCons_apply_one_one_neg_apply_zero_one_ne_zero (R := ZMod p) γ) := by
  rw [diagCosetLine_eq_upperCosetLine, Subgroup.quotientMapOfLE_apply_mk, upperCosetLine_mk]

/-- The point of the coset `γ g Γ` is the image modulo `p` of `adj(γ g)ᵀ`, the adjugate line of
the transpose of the integral determinant-`p` matrix `γ g = γ diag(p, 1)`. Since `det (γ g) = p`,
the hypotheses `h0` and `hdet` are supplied by `Matrix.map_ne_zero_of_det_eq` (with
`Matrix.transpose_eq_zero`) and `Matrix.det_map_eq_zero_of_det_eq` (with `Matrix.det_transpose`). -/
theorem diagCosetLine_mk_eq_adjugateLine (γ : Γ)
    (h0 : (((γ : Matrix (Fin 2) (Fin 2) ℤ) * diagonal ![(p : ℤ), 1]).map
      (Int.castRingHom (ZMod p)))ᵀ ≠ 0)
    (hdet : (((γ : Matrix (Fin 2) (Fin 2) ℤ) * diagonal ![(p : ℤ), 1]).map
      (Int.castRingHom (ZMod p)))ᵀ.det = 0) :
    diagCosetLine p Γ (γ : Γ ⧸ (diagConjSubgroup p Γ).subgroupOf Γ) =
      (((γ : Matrix (Fin 2) (Fin 2) ℤ) * diagonal ![(p : ℤ), 1]).map
        (Int.castRingHom (ZMod p)))ᵀ.adjugateLine h0 hdet := by
  rw [diagCosetLine_mk]
  refine (adjugateLine_eq_mk _ _ _ ⟨![1, 0], ?_⟩).symm
  ext i
  fin_cases i <;>
    simp [adjugate_fin_two, mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]

/-- **The point of a coset does not depend on the representative.** Every integral matrix in the
left coset `γ g Γ`, for `g = diag(p, 1)`, is `M = γ g δ` with `δ ∈ Γ`, and the point of the coset
is the image modulo `p` of `adj(M)ᵀ`, the adjugate line of `Mᵀ` modulo `p`. This holds for every
`δ ∈ SL(2, ℤ)`, since right multiplication by `δ` is invertible modulo `p`
(`Matrix.adjugateLine_mul_left`, applied to `Mᵀ = δᵀ (γ g)ᵀ`). -/
theorem diagCosetLine_mk_eq_adjugateLine_mul (γ : Γ) (δ : SL(2, ℤ))
    (h0 : (((γ : Matrix (Fin 2) (Fin 2) ℤ) * diagonal ![(p : ℤ), 1] * δ).map
      (Int.castRingHom (ZMod p)))ᵀ ≠ 0)
    (hdet : (((γ : Matrix (Fin 2) (Fin 2) ℤ) * diagonal ![(p : ℤ), 1] * δ).map
      (Int.castRingHom (ZMod p)))ᵀ.det = 0) :
    diagCosetLine p Γ (γ : Γ ⧸ (diagConjSubgroup p Γ).subgroupOf Γ) =
      (((γ : Matrix (Fin 2) (Fin 2) ℤ) * diagonal ![(p : ℤ), 1] * δ).map
        (Int.castRingHom (ZMod p)))ᵀ.adjugateLine h0 hdet := by
  have hM : ((γ : Matrix (Fin 2) (Fin 2) ℤ) * diagonal ![(p : ℤ), 1]).det = p := by
    simp [det_diagonal, Fin.prod_univ_two]
  have hM0 := transpose_eq_zero.not.mpr (map_ne_zero_of_det_eq hp.out.one_lt hM)
  have hMdet := (det_transpose _).trans (det_map_eq_zero_of_det_eq hM)
  have hmul : (((γ : Matrix (Fin 2) (Fin 2) ℤ) * diagonal ![(p : ℤ), 1] * δ).map
      (Int.castRingHom (ZMod p)))ᵀ = ((δ : Matrix (Fin 2) (Fin 2) ℤ).map
        (Int.castRingHom (ZMod p)))ᵀ * (((γ : Matrix (Fin 2) (Fin 2) ℤ) *
          diagonal ![(p : ℤ), 1]).map (Int.castRingHom (ZMod p)))ᵀ := by
    rw [Matrix.map_mul, transpose_mul]
  rw [diagCosetLine_mk_eq_adjugateLine γ hM0 hMdet,
    ← adjugateLine_mul_left hM0 hMdet (hmul ▸ h0) (hmul ▸ hdet)]
  congr 1
  exact hmul.symm

/-- Every point of `ℙ¹(𝔽_p)` is the point of some left coset of `Γ g Γ`. -/
theorem diagCosetLine_surjective (hpN : p.Coprime N) (hΓ : Gamma N ≤ Γ) :
    Function.Surjective (diagCosetLine p Γ) := by
  intro x
  obtain ⟨q, rfl⟩ := (upperCosetLine_bijective hpN hΓ).2 x
  obtain ⟨c, rfl⟩ := Subgroup.quotientMapOfLE_surjective
    (Subgroup.subgroupOf_mono Γ (diagConjSubgroup_le_upperGamma0 (Γ := Γ))) q
  exact ⟨c, diagCosetLine_eq_upperCosetLine c⟩

/-- **The fibers of the projective point map have the tame size.** Let `p` be prime, `N` prime to
`p` and `Γ(N) ≤ Γ`. Over each point of `ℙ¹(𝔽_p)` lie exactly `e = [H : H ∩ g H g⁻¹]` left cosets
`γ g Γ` of the double coset `Γ g Γ`, where `H` is the image of `Γ` in `GL(2, ℤ/N)` and
`g = diag(p, 1)`. -/
theorem natCard_diagCosetLine_preimage (hpN : p.Coprime N) (hΓ : Gamma N ≤ Γ)
    (x : ℙ (ZMod p) (Fin 2 → ZMod p)) :
    Nat.card (diagCosetLine p Γ ⁻¹' {x}) =
      (ConjAct.toConjAct (GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime p hpN, 1]) •
          (Γ.map (map (Int.castRingHom (ZMod N)))).map toGL).relIndex
        ((Γ.map (map (Int.castRingHom (ZMod N)))).map toGL) := by
  have hst : (diagConjSubgroup p Γ).subgroupOf Γ ≤ (upperGamma0 p).subgroupOf Γ :=
    Subgroup.subgroupOf_mono Γ diagConjSubgroup_le_upperGamma0
  obtain ⟨q, rfl⟩ := (upperCosetLine_bijective hpN hΓ).2 x
  -- the fiber is the fiber of `Γ ⧸ (Γ ∩ diagConjSubgroup p Γ) → Γ ⧸ (Γ ∩ Γ⁰(p))` over `q`
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun c ↦ by
      rw [Set.mem_preimage, Set.mem_singleton_iff, diagCosetLine_eq_upperCosetLine,
        upperCosetLine_injective.eq_iff]),
    Subgroup.card_fiber_quotientMapOfLE hst q]
  -- `[Γ ∩ Γ⁰(p) : Γ ∩ diagConjSubgroup p Γ] (p + 1) = [Γ : Γ ∩ diagConjSubgroup p Γ] = (p + 1) e`
  have hs := Subgroup.relIndex_mul_index hst
  rw [index_upperGamma0_subgroupOf p hpN hΓ, ← Subgroup.relIndex,
    relIndex_diagConjSubgroup hpN hΓ, mul_comm] at hs
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos p) hs

end Cosets

end CongruenceSubgroup
