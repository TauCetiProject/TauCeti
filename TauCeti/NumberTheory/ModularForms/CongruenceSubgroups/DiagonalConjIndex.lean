/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Index
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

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

## References

* F. Calegari and D. Geraghty, *Minimal modularity lifting for nonregular symplectic
  representations*, Duke Math. J. 169 (2020), Lemma 8.3 (internal pagination p. 58), whose
  full-level coset count this refines by the tame index.
-/

public section

open Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups Pointwise

namespace CongruenceSubgroup

variable {N p : ℕ}

/-- The subgroup of `SL(2, ℤ)` whose upper right entry vanishes modulo `p`, the transpose of
`Γ₀(p)`, realised as the preimage of `Γ₀(p)` under conjugation by `S`. -/
private def upperGamma0 (p : ℕ) : Subgroup SL(2, ℤ) :=
  (Gamma0 p).comap (MulAut.conj S).toMonoidHom

private theorem mem_upperGamma0_iff_dvd {γ : SL(2, ℤ)} :
    γ ∈ upperGamma0 p ↔ (p : ℤ) ∣ γ 0 1 := by
  rw [upperGamma0, Subgroup.mem_comap, mem_Gamma0_iff_dvd]
  simp [coe_S, coe_mul, coe_inv, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.vecMul, dotProduct]

private theorem index_upperGamma0 (hp : p.Prime) : (upperGamma0 p).index = p + 1 := by
  rw [upperGamma0, Subgroup.index_comap_of_surjective _ (MulAut.conj S).surjective,
    Gamma0_prime_index p hp]

private theorem Gamma_le_upperGamma0 : Gamma p ≤ upperGamma0 p := fun γ hγ ↦
  Gamma_le_Gamma0 p ((Gamma_normal p).conj_mem γ hγ S)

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
    have hdet : !![γ 0 0, b; p * γ 1 0, γ 1 1].det = 1 := by
      have h1 := γ.det_coe
      rw [det_fin_two, hb] at h1
      rw [det_fin_two_of]
      linear_combination h1
    refine ⟨.mk _ hdet, Units.ext <| Matrix.ext fun i j ↦ ?_⟩
    simp only [diag_inv_mul_mul_apply, mapGL_coe_matrix]
    have hbQ : (γ 0 1 : ℚ) = p * b := by exact_mod_cast hb
    fin_cases i <;> fin_cases j <;> simp [hbQ, hp]

/-- If `g⁻¹ γ g = δ` for `g = diag(p, 1)` over `ℚ`, then the same holds modulo `N` for the
reductions, with `g` read in `GL(2, ℤ/N)`. -/
private theorem toGL_map_eq_diag_conj (hp : (p : ℚ) ≠ 0) (hpN : p.Coprime N) {γ δ : SL(2, ℤ)}
    (h : mapGL ℚ δ = (GeneralLinearGroup.diagonal ![Units.mk0 (p : ℚ) hp, 1])⁻¹ *
      mapGL ℚ γ * GeneralLinearGroup.diagonal ![Units.mk0 (p : ℚ) hp, 1]) :
    toGL (map (Int.castRingHom (ZMod N)) δ) =
      (GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime p hpN, 1])⁻¹ *
        toGL (map (Int.castRingHom (ZMod N)) γ) *
          GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime p hpN, 1] := by
  have hpu : (p : ZMod N) * ((ZMod.unitOfCoprime p hpN)⁻¹ : (ZMod N)ˣ) = 1 := by
    rw [← ZMod.coe_unitOfCoprime p hpN]
    exact Units.mul_inv _
  obtain ⟨h00, h01, h10, h11⟩ := apply_eq_of_mapGL_eq_diag_conj hp h
  refine Units.ext <| Matrix.ext fun i j ↦ ?_
  rw [TauCeti.diagGL_inv_mul_mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp [h00, h11, h10, h01, ← mul_assoc, mul_comm _ (p : ZMod N), hpu]

/-- Since `Γ(N) ≤ Γ`, membership in `Γ` is detected by the reduction modulo `N`. -/
private theorem mem_of_toGL_map_mem_map {Γ : Subgroup SL(2, ℤ)} (hΓ : Gamma N ≤ Γ)
    {δ : SL(2, ℤ)}
    (hδ : toGL (map (Int.castRingHom (ZMod N)) δ) ∈
      Γ.map (toGL.comp (map (Int.castRingHom (ZMod N))))) : δ ∈ Γ := by
  obtain ⟨η, hη, hηδ⟩ := Subgroup.mem_map.mp hδ
  have hred : map (Int.castRingHom (ZMod N)) η = map (Int.castRingHom (ZMod N)) δ :=
    toGL_injective hηδ
  have hmem : η⁻¹ * δ ∈ Gamma N := by
    rw [Gamma_mem', map_mul, map_inv, hred, inv_mul_cancel]
  simpa using Γ.mul_mem hη (hΓ hmem)

/-- The pullback to `SL(2, ℤ)` of `Γ_ℚ ∩ g Γ_ℚ g⁻¹`, for `g = diag(p, 1)`, is cut out inside `Γ`
by the transpose of `Γ₀(p)` and the pullback of `H ∩ g H g⁻¹` from `GL(2, ℤ/N)`. -/
private theorem mem_comap_conj_diag_iff (hp : p.Prime) (hpN : p.Coprime N)
    {Γ : Subgroup SL(2, ℤ)} (hΓ : Gamma N ≤ Γ) (γ : SL(2, ℤ)) :
    γ ∈ (ConjAct.toConjAct (GeneralLinearGroup.diagonal
          ![Units.mk0 (p : ℚ) (by exact_mod_cast hp.ne_zero), 1]) •
        Γ.map (mapGL ℚ)).comap (mapGL ℚ) ↔
      γ ∈ upperGamma0 p ∧
        γ ∈ (ConjAct.toConjAct (GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime p hpN, 1]) •
          Γ.map (toGL.comp (map (Int.castRingHom (ZMod N))))).comap
            (toGL.comp (map (Int.castRingHom (ZMod N)))) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  simp only [Subgroup.mem_comap, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
    ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv, MonoidHom.coe_comp,
    Function.comp_apply, mem_upperGamma0_iff_dvd]
  constructor
  · rintro ⟨δ, hδΓ, hδ⟩
    refine ⟨(exists_mapGL_eq_diag_conj_iff hp0 γ).mp ⟨δ, hδ⟩, ?_⟩
    rw [← toGL_map_eq_diag_conj hp0 hpN hδ]
    exact ⟨δ, hδΓ, rfl⟩
  · rintro ⟨hdvd, hN⟩
    obtain ⟨δ, hδ⟩ := (exists_mapGL_eq_diag_conj_iff hp0 γ).mpr hdvd
    rw [← toGL_map_eq_diag_conj hp0 hpN hδ] at hN
    exact ⟨δ, mem_of_toGL_map_mem_map hΓ hN, hδ⟩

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
  set ψ : SL(2, ℤ) →* GL (Fin 2) (ZMod N) := toGL.comp (map (Int.castRingHom (ZMod N)))
  set L := (ConjAct.toConjAct (GeneralLinearGroup.diagonal ![ZMod.unitOfCoprime p hpN, 1]) •
    Γ.map ψ).comap ψ
  have hLN : Gamma N ≤ L ⊓ Γ := fun γ hγ ↦ by
    refine Subgroup.mem_inf.mpr ⟨?_, hΓ hγ⟩
    simp only [L, Subgroup.mem_comap, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      ConjAct.smul_def]
    have : ψ γ = 1 := by
      simp only [ψ, MonoidHom.coe_comp, Function.comp_apply, Gamma_mem'.mp hγ, map_one]
    rw [this, mul_one, mul_inv_cancel]
    exact Subgroup.one_mem _
  have hkey : (ConjAct.toConjAct (GeneralLinearGroup.diagonal
      ![Units.mk0 (p : ℚ) (by exact_mod_cast hp.ne_zero), 1]) • Γ.map (mapGL ℚ)).comap
        (mapGL ℚ) ⊓ Γ = (upperGamma0 p ⊓ L) ⊓ Γ := by
    ext γ
    simp only [Subgroup.mem_inf]
    rw [mem_comap_conj_diag_iff hp hpN hΓ]
  rw [Subgroup.map_map, ← Subgroup.relIndex_comap, ← Subgroup.relIndex_comap,
    ← Subgroup.inf_relIndex_right, hkey, Subgroup.inf_relIndex_right,
    ← Subgroup.relIndex_inf_mul_relIndex,
    relIndex_eq_index_of_Gamma_le hpN Gamma_le_upperGamma0 hLN, index_upperGamma0 hp]

end CongruenceSubgroup
