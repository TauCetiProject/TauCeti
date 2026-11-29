/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.AdelicImages.GL2Zhat.Basic
public import TauCeti.NumberTheory.ModularForms.ArithmeticSubgroups
import TauCeti.Data.Nat.GCD
import TauCeti.GroupTheory.Index.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Open subgroups of `GL₂(ℤ̂)` and their levels

Every open subgroup `H` of `GL₂(ℤ̂)` contains some principal congruence subgroup `Gamma N`. The
**level** of `H` (`H.gl2Level`) is the least positive integer `N` with `Gamma N ≤ H`, and it divides
every other modulus `M` with `Gamma M ≤ H`. For every `N : ℕ+`, open subgroups containing `Gamma N`
correspond order-isomorphically to subgroups of `GL₂(ℤ / N)` (`GL2Zhat.orderIsoLevelSubgroup N`);
when `Gamma N ≤ H` the index of `H` equals that of its image (by Mathlib's `Subgroup.index_map_eq`),
and when `Gamma N ≤ H.adjoinNegOne` so does the projective index
(`GL2Zhat.projectiveIndex_eq_projectiveIndex_map_red`).

Two further invariants of an open subgroup `H` are its determinant subgroup
`H.gl2DetSubgroup ≤ ℤ̂ˣ` (open, hence of finite determinant level `H.gl2DetLevel ∣ H.gl2Level`, with
`H.IsGL2FullDet` meaning `det : H → ℤ̂ˣ` is surjective) and its `±`-saturation `H.adjoinNegOne`
(whose index is the projective index of `H`). Open subgroups of coprime levels intersect cleanly
with multiplicative index (`GL2Zhat.index_inf_of_coprime_level`). Conjugation in `GL₂(ℤ̂)`
(`OpenSubgroup.conj`) preserves `gl2Level`, `gl2DetSubgroup`, `gl2DetLevel`, and `IsGL2FullDet`
(in addition to the general `OpenSubgroup.index_conj`, `OpenSubgroup.projectiveIndex_conj`, and
`OpenSubgroup.neg_one_mem_conj_iff`). Finally, each `ℓ`-adic projection `H.gl2ProjOpenSubgroup ℓ`
is an open subgroup of `GL₂(ℤ_ℓ)` with prime-power local level
`(H.gl2ProjOpenSubgroup ℓ).localLevel ∣ ℓ ^ v_ℓ(H.gl2Level)`, and equals `GL₂(ℤ_ℓ)` whenever
`ℓ ∤ H.gl2Level`.

## Main definitions

* `OpenSubgroup.gl2Level`, `OpenSubgroup.gl2LevelPNat`: the minimal positive `N` with `Gamma N ≤ H`.
* `TauCeti.GL2Zhat.orderIsoLevelSubgroup`: order isomorphism between `{H // Gamma N ≤ H}` and
  `Subgroup (GL (Fin 2) (ZMod N))`.
* `OpenSubgroup.gl2DetSubgroup`, `OpenSubgroup.gl2DetLevel`, `OpenSubgroup.gl2DetLevelPNat`,
  `OpenSubgroup.IsGL2FullDet`: determinant image, determinant level, and surjectivity of the
  determinant on `H`.
* `OpenSubgroup.gl2ProjOpenSubgroup`: the `ℓ`-adic image of `H` as an open subgroup of `GL₂(ℤ_ℓ)`.

## Main results

* `TauCeti.GL2Zhat.Gamma_le_iff`: `Gamma N ≤ H ↔ H.gl2Level ∣ N`.
* `OpenSubgroup.gl2Level_inf`: `(H₁ ⊓ H₂).gl2Level = Nat.lcm H₁.gl2Level H₂.gl2Level`.
* `TauCeti.GL2Zhat.projectiveIndex_eq_projectiveIndex_map_red`: the projective index agrees
  with that of the image in `GL₂(ℤ / N)` whenever `Gamma N ≤ H.adjoinNegOne`.
* `TauCeti.GL2Zhat.index_inf_of_coprime_level`:
  `[GL₂(ℤ̂) : H₁ ⊓ H₂] = [GL₂(ℤ̂) : H₁] · [GL₂(ℤ̂) : H₂]` when `H₁.gl2Level` and `H₂.gl2Level` are
  coprime.
* `OpenSubgroup.unitsCongruenceSubgroup_le_gl2DetSubgroup_iff`,
  `OpenSubgroup.gl2DetLevel_dvd_gl2Level`,
  `OpenSubgroup.isGL2FullDet_iff_gl2DetSubgroup_eq_top`,
  `TauCeti.GL2Zhat.isGL2FullDet_iff_gl2DetLevel_eq_one`,
  `TauCeti.GL2Zhat.isGL2FullDet_iff_map_red_det`.
* `TauCeti.GL2Zhat.gl2Level_conj`, `TauCeti.GL2Zhat.gl2DetSubgroup_conj`,
  `TauCeti.GL2Zhat.gl2DetLevel_conj`, `TauCeti.GL2Zhat.isGL2FullDet_conj`: conjugation invariance
  of level and determinant invariants.
* `OpenSubgroup.toSubgroup_gl2ProjOpenSubgroup_Gamma`,
  `OpenSubgroup.ker_redPadicIntPow_factorization_le_gl2ProjOpenSubgroup`,
  `OpenSubgroup.localLevel_gl2ProjOpenSubgroup_dvd`,
  `OpenSubgroup.gl2ProjOpenSubgroup_eq_top_of_not_dvd_gl2Level`.

## References

* D. Zywina, *On the possible images of the mod `ℓ` representations associated to elliptic curves
  over `ℚ`*, arXiv:1508.07660, §3.
-/

public section

namespace TauCeti

open Matrix

open scoped Pointwise

namespace GL2Zhat

section Level

private theorem exists_nat_pos_Gamma_le (H : OpenSubgroup GL2Zhat) :
    ∃ n : ℕ, ∃ h : 0 < n, Gamma ⟨n, h⟩ ≤ H := by
  obtain ⟨n, hn⟩ := H.exists_gl2Gamma_le
  exact ⟨n, n.pos, hn⟩

/-- The **level** of an open subgroup `H` of `GL₂(ℤ̂)`: the least positive integer `N` such that
`Gamma N ≤ H`. -/
noncomputable def _root_.OpenSubgroup.gl2Level (H : OpenSubgroup GL2Zhat) : ℕ := by
  classical
  exact Nat.find (exists_nat_pos_Gamma_le H)

/-- The level of an open subgroup of `GL₂(ℤ̂)` is positive. -/
theorem _root_.OpenSubgroup.gl2Level_pos (H : OpenSubgroup GL2Zhat) : 0 < H.gl2Level := by
  classical
  exact (Nat.find_spec (exists_nat_pos_Gamma_le H)).1

/-- The level of an open subgroup of `GL₂(ℤ̂)`, bundled as a positive natural number. -/
noncomputable def _root_.OpenSubgroup.gl2LevelPNat (H : OpenSubgroup GL2Zhat) : ℕ+ :=
  ⟨H.gl2Level, H.gl2Level_pos⟩

@[simp]
theorem _root_.OpenSubgroup.coe_gl2LevelPNat (H : OpenSubgroup GL2Zhat) :
    (H.gl2LevelPNat : ℕ) = H.gl2Level :=
  (rfl)

/-- Every open subgroup of `GL₂(ℤ̂)` contains `Gamma H.gl2LevelPNat`. -/
theorem _root_.OpenSubgroup.Gamma_gl2Level_le (H : OpenSubgroup GL2Zhat) :
    Gamma H.gl2LevelPNat ≤ H := by
  classical
  exact (Nat.find_spec (exists_nat_pos_Gamma_le H)).2

/-- `Gamma N ≤ H` if and only if `H.gl2Level` divides `N`. -/
theorem Gamma_le_iff {H : OpenSubgroup GL2Zhat} {N : ℕ+} :
    Gamma N ≤ H ↔ H.gl2Level ∣ N := by
  classical
  refine ⟨fun hN ↦ Nat.find_dvd_of_gcd_closed (exists_nat_pos_Gamma_le H) (fun h ↦ h.1)
      ?_ ⟨N.pos, hN⟩,
    fun hdiv ↦ (Gamma_le_Gamma_of_dvd hdiv).trans H.Gamma_gl2Level_le⟩
  rintro m n ⟨hm, hGm⟩ ⟨hn, hGn⟩
  refine ⟨Nat.gcd_pos_of_pos_left n hm, ?_⟩
  have hsup : Gamma ⟨m, hm⟩ ⊔ Gamma ⟨n, hn⟩ ≤ H := sup_le hGm hGn
  rwa [← Gamma_gcd_eq_sup ⟨m, hm⟩ ⟨n, hn⟩] at hsup

/-- `H.gl2Level ≤ N` whenever `Gamma N ≤ H`. -/
theorem _root_.OpenSubgroup.gl2Level_le_of_Gamma_le (H : OpenSubgroup GL2Zhat) {N : ℕ+}
    (h : Gamma N ≤ H) : H.gl2Level ≤ N :=
  Nat.le_of_dvd N.pos (Gamma_le_iff.mp h)

/-- The whole group `GL₂(ℤ̂)` has level `1`. -/
@[simp]
theorem _root_.OpenSubgroup.gl2Level_top : (⊤ : OpenSubgroup GL2Zhat).gl2Level = 1 :=
  Nat.le_antisymm ((⊤ : OpenSubgroup GL2Zhat).gl2Level_le_of_Gamma_le (N := 1) le_top)
    (OpenSubgroup.gl2Level_pos ⊤)

/-- An open subgroup has level `1` if and only if it is the whole group `GL₂(ℤ̂)`. -/
@[simp]
theorem _root_.OpenSubgroup.gl2Level_eq_one_iff (H : OpenSubgroup GL2Zhat) :
    H.gl2Level = 1 ↔ H = ⊤ := by
  refine ⟨fun h1 ↦ eq_top_iff.mpr ?_, fun htop ↦ htop ▸ OpenSubgroup.gl2Level_top⟩
  rw [← Gamma_one]
  exact Gamma_le_iff.mpr (h1 ▸ one_dvd _)

/-- The principal congruence subgroup `Gamma N` has level `N`. -/
@[simp]
theorem _root_.OpenSubgroup.gl2Level_Gamma (N : ℕ+) : (Gamma N).gl2Level = N :=
  Nat.dvd_antisymm (Gamma_le_iff.mp le_rfl)
    (Gamma_le_Gamma_iff.mp (Gamma N).Gamma_gl2Level_le)

/-- Inclusion reverses divisibility of levels: if `H₁ ≤ H₂`, then `H₂.gl2Level ∣ H₁.gl2Level`. -/
theorem _root_.OpenSubgroup.gl2Level_dvd_of_le {H₁ H₂ : OpenSubgroup GL2Zhat} (h : H₁ ≤ H₂) :
    H₂.gl2Level ∣ H₁.gl2Level :=
  Gamma_le_iff.mp (H₁.Gamma_gl2Level_le.trans h)

/-- The level of the intersection of two open subgroups is the LCM of their levels. -/
theorem _root_.OpenSubgroup.gl2Level_inf (H₁ H₂ : OpenSubgroup GL2Zhat) :
    (H₁ ⊓ H₂).gl2Level = Nat.lcm H₁.gl2Level H₂.gl2Level := by
  have hL : Gamma (PNat.lcm H₁.gl2LevelPNat H₂.gl2LevelPNat) ≤ H₁ ⊓ H₂ := by
    have hinf : Gamma H₁.gl2LevelPNat ⊓ Gamma H₂.gl2LevelPNat ≤ H₁ ⊓ H₂ :=
      inf_le_inf H₁.Gamma_gl2Level_le H₂.Gamma_gl2Level_le
    rwa [← Gamma_lcm_eq_inf H₁.gl2LevelPNat H₂.gl2LevelPNat] at hinf
  have hdvd : (H₁ ⊓ H₂).gl2Level ∣ Nat.lcm H₁.gl2Level H₂.gl2Level := by
    simpa [PNat.lcm_coe] using Gamma_le_iff.mp hL
  exact Nat.dvd_antisymm hdvd
    (Nat.lcm_dvd (OpenSubgroup.gl2Level_dvd_of_le inf_le_left)
      (OpenSubgroup.gl2Level_dvd_of_le inf_le_right))

end Level

section LevelCorrespondence

/-- **Level-`N` correspondence:** open subgroups of `GL₂(ℤ̂)` containing `Gamma N` are in order
isomorphism with subgroups of `GL₂(ℤ / N)`. -/
noncomputable def orderIsoLevelSubgroup (N : ℕ+) :
    {H : OpenSubgroup GL2Zhat // Gamma N ≤ H} ≃o Subgroup (GL (Fin 2) (ZMod N)) where
  toFun H := H.val.toSubgroup.map (red N)
  invFun K :=
    ⟨⟨K.comap (red N), Subgroup.isOpen_mono
        ((toSubgroup_Gamma N).le.trans (MonoidHom.ker_le_comap (red N) K)) (Gamma N).isOpen⟩,
      OpenSubgroup.toSubgroup_le.mp
        ((toSubgroup_Gamma N).le.trans (MonoidHom.ker_le_comap (red N) K))⟩
  left_inv H := Subtype.ext <| OpenSubgroup.toSubgroup_injective <|
    Subgroup.comap_map_eq_self (toSubgroup_Gamma N ▸ H.property)
  right_inv K := Subgroup.map_comap_eq_self_of_surjective (red_surjective N) K
  map_rel_iff' {H₁ H₂} := by
    change H₁.val.toSubgroup.map (red N) ≤ H₂.val.toSubgroup.map (red N) ↔ H₁ ≤ H₂
    rw [Subgroup.map_le_iff_le_comap, Subgroup.comap_map_eq_self (toSubgroup_Gamma N ▸ H₂.property)]
    rfl

/-- `orderIsoLevelSubgroup N` sends an open subgroup containing `Gamma N` to its reduction image
in `GL₂(ℤ / N)`. -/
@[simp]
theorem orderIsoLevelSubgroup_apply (N : ℕ+) (H : {H : OpenSubgroup GL2Zhat // Gamma N ≤ H}) :
    orderIsoLevelSubgroup N H = H.val.toSubgroup.map (red N) :=
  (rfl)

/-- The inverse of `orderIsoLevelSubgroup N` sends a subgroup of `GL₂(ℤ / N)` to its preimage
under `red N`. -/
@[simp]
theorem toSubgroup_orderIsoLevelSubgroup_symm (N : ℕ+)
    (K : Subgroup (GL (Fin 2) (ZMod N))) :
    ((orderIsoLevelSubgroup N).symm K).val.toSubgroup = K.comap (red N) :=
  (rfl)

/-- When `Gamma N ≤ H`, the index of `H` divides `|GL₂(ℤ / N)|`. -/
theorem index_dvd_natCard_GL_of_Gamma_le {H : OpenSubgroup GL2Zhat} {N : ℕ+}
    (hN : Gamma N ≤ H) :
    H.toSubgroup.index ∣ Nat.card (GL (Fin 2) (ZMod N)) := by
  rw [← index_Gamma N]
  exact Subgroup.index_dvd_of_le hN

private theorem mul_Gamma_eq_univ_of_coprime {m n : ℕ+} (h : Nat.Coprime m n) :
    ((Gamma m).toSubgroup : Set GL2Zhat) * ((Gamma n).toSubgroup : Set GL2Zhat) = Set.univ := by
  rw [← Subgroup.mul_normal (Gamma m).toSubgroup (Gamma n).toSubgroup,
    ← OpenSubgroup.toSubgroup_sup, Gamma_sup_Gamma_eq_top_of_coprime h,
    OpenSubgroup.toSubgroup_top, Subgroup.coe_top]

/-- The product of two open subgroups of coprime levels is the whole group `GL₂(ℤ̂)`. -/
theorem mul_eq_univ_of_coprime_level {H₁ H₂ : OpenSubgroup GL2Zhat}
    (h : Nat.Coprime H₁.gl2Level H₂.gl2Level) :
    (H₁.toSubgroup : Set GL2Zhat) * (H₂.toSubgroup : Set GL2Zhat) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro g
  have hmem : g ∈ ((Gamma H₁.gl2LevelPNat).toSubgroup : Set GL2Zhat) *
      ((Gamma H₂.gl2LevelPNat).toSubgroup : Set GL2Zhat) :=
    (mul_Gamma_eq_univ_of_coprime (m := H₁.gl2LevelPNat) (n := H₂.gl2LevelPNat) h).symm ▸
      Set.mem_univ g
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp hmem
  exact Set.mem_mul.mpr ⟨a, H₁.Gamma_gl2Level_le ha, b, H₂.Gamma_gl2Level_le hb, hab⟩

/-- Two open subgroups of coprime levels generate `GL₂(ℤ̂)`. -/
theorem sup_eq_top_of_coprime_level {H₁ H₂ : OpenSubgroup GL2Zhat}
    (h : Nat.Coprime H₁.gl2Level H₂.gl2Level) : H₁ ⊔ H₂ = ⊤ := by
  rw [← OpenSubgroup.toSubgroup_injective.eq_iff, OpenSubgroup.toSubgroup_sup,
    OpenSubgroup.toSubgroup_top, eq_top_iff]
  intro g _
  have hg : g ∈ (H₁.toSubgroup : Set GL2Zhat) * (H₂.toSubgroup : Set GL2Zhat) :=
    (mul_eq_univ_of_coprime_level h).symm ▸ Set.mem_univ g
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp hg
  exact hab ▸ Subgroup.mul_mem _ (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)

/-- **Multiplicativity of index for coprime levels:** if `H₁.gl2Level` and `H₂.gl2Level` are
coprime, then `[GL₂(ℤ̂) : H₁ ⊓ H₂] = [GL₂(ℤ̂) : H₁] · [GL₂(ℤ̂) : H₂]`. -/
theorem index_inf_of_coprime_level {H₁ H₂ : OpenSubgroup GL2Zhat}
    (h : Nat.Coprime H₁.gl2Level H₂.gl2Level) :
    (H₁ ⊓ H₂).toSubgroup.index = H₁.toSubgroup.index * H₂.toSubgroup.index := by
  rw [OpenSubgroup.toSubgroup_inf]
  exact Subgroup.index_inf_of_mul_eq_univ (mul_eq_univ_of_coprime_level h)

end LevelCorrespondence

section PlusMinus

/-- When `Gamma N ≤ H.adjoinNegOne`, the projective index of `H` equals the projective index of
its image in `GL₂(ℤ / N)`. -/
theorem projectiveIndex_eq_projectiveIndex_map_red {H : OpenSubgroup GL2Zhat} {N : ℕ+}
    (hN : Gamma N ≤ H.adjoinNegOne) :
    H.toSubgroup.projectiveIndex = (H.toSubgroup.map (red N)).projectiveIndex := by
  rw [Subgroup.projectiveIndex_def, Subgroup.projectiveIndex_def, ← H.toSubgroup_adjoinNegOne,
    ← Subgroup.index_map_eq _ (red_surjective N) (toSubgroup_Gamma N ▸ hN),
    H.toSubgroup_adjoinNegOne, Subgroup.map_adjoinNegOne _ (red N) (red_neg N)]

/-- The level of `±H` divides the level of `H`. -/
theorem _root_.OpenSubgroup.gl2Level_adjoinNegOne_dvd (H : OpenSubgroup GL2Zhat) :
    H.adjoinNegOne.gl2Level ∣ H.gl2Level :=
  OpenSubgroup.gl2Level_dvd_of_le H.le_adjoinNegOne

end PlusMinus

section Determinant

/-- `zHat.unitsCongruenceSubgroup n` is the determinant image of `Gamma n`. -/
theorem map_det_Gamma (n : ℕ+) :
    (Gamma n).toSubgroup.map (GeneralLinearGroup.det : GL2Zhat →* (Additive zHat.{0})ˣ) =
      (zHat.unitsCongruenceSubgroup.{0} n).toSubgroup := by
  rw [toSubgroup_Gamma, red_eq_map, zHat.toSubgroup_unitsCongruenceSubgroup]
  exact GeneralLinearGroup.map_det_ker_map (zHat.toZMod n)

/-- For every open subgroup `H` of `GL₂(ℤ̂)`, `det H` is open in `ℤ̂ˣ`. -/
theorem _root_.OpenSubgroup.isOpen_map_gl2Det (H : OpenSubgroup GL2Zhat) :
    IsOpen ((H.toSubgroup.map
      (GeneralLinearGroup.det : GL2Zhat →* (Additive zHat.{0})ˣ) :
        Subgroup (Additive zHat.{0})ˣ) : Set (Additive zHat.{0})ˣ) := by
  have hle : (zHat.unitsCongruenceSubgroup.{0} H.gl2LevelPNat).toSubgroup ≤
      H.toSubgroup.map (GeneralLinearGroup.det : GL2Zhat →* (Additive zHat.{0})ˣ) := by
    rw [← map_det_Gamma]
    exact Subgroup.map_mono H.Gamma_gl2Level_le
  exact Subgroup.isOpen_mono hle (zHat.unitsCongruenceSubgroup.{0} H.gl2LevelPNat).isOpen

/-- The determinant image of an open subgroup `H ≤ GL₂(ℤ̂)`, as an open subgroup of `ℤ̂ˣ`. -/
noncomputable def _root_.OpenSubgroup.gl2DetSubgroup (H : OpenSubgroup GL2Zhat) :
    OpenSubgroup (Additive zHat.{0})ˣ where
  toSubgroup := H.toSubgroup.map GeneralLinearGroup.det
  isOpen' := H.isOpen_map_gl2Det

@[simp]
theorem _root_.OpenSubgroup.toSubgroup_gl2DetSubgroup (H : OpenSubgroup GL2Zhat) :
    H.gl2DetSubgroup.toSubgroup = H.toSubgroup.map GeneralLinearGroup.det :=
  (rfl)

@[simp]
theorem _root_.OpenSubgroup.mem_gl2DetSubgroup_iff (H : OpenSubgroup GL2Zhat)
    (u : (Additive zHat.{0})ˣ) :
    u ∈ H.gl2DetSubgroup ↔ ∃ g ∈ H, GeneralLinearGroup.det g = u :=
  Iff.rfl

/-- The determinant subgroup of `H` contains `zHat.unitsCongruenceSubgroup H.gl2LevelPNat`. -/
theorem _root_.OpenSubgroup.unitsCongruenceSubgroup_gl2Level_le (H : OpenSubgroup GL2Zhat) :
    zHat.unitsCongruenceSubgroup.{0} H.gl2LevelPNat ≤ H.gl2DetSubgroup := by
  rw [← OpenSubgroup.toSubgroup_le, ← map_det_Gamma, H.toSubgroup_gl2DetSubgroup]
  exact Subgroup.map_mono H.Gamma_gl2Level_le

private theorem exists_nat_pos_unitsCongruenceSubgroup_le (H : OpenSubgroup GL2Zhat) :
    ∃ n : ℕ, ∃ h : 0 < n, zHat.unitsCongruenceSubgroup.{0} ⟨n, h⟩ ≤ H.gl2DetSubgroup :=
  ⟨H.gl2Level, H.gl2Level_pos, H.unitsCongruenceSubgroup_gl2Level_le⟩

/-- The **determinant level** of an open subgroup `H` of `GL₂(ℤ̂)`: the least positive integer `N`
such that `zHat.unitsCongruenceSubgroup N ≤ H.gl2DetSubgroup`. -/
noncomputable def _root_.OpenSubgroup.gl2DetLevel (H : OpenSubgroup GL2Zhat) : ℕ := by
  classical
  exact Nat.find (exists_nat_pos_unitsCongruenceSubgroup_le H)

/-- The determinant level of an open subgroup of `GL₂(ℤ̂)` is positive. -/
theorem _root_.OpenSubgroup.gl2DetLevel_pos (H : OpenSubgroup GL2Zhat) : 0 < H.gl2DetLevel := by
  classical
  exact (Nat.find_spec (exists_nat_pos_unitsCongruenceSubgroup_le H)).1

/-- The determinant level bundled as a positive natural number. -/
noncomputable def _root_.OpenSubgroup.gl2DetLevelPNat (H : OpenSubgroup GL2Zhat) : ℕ+ :=
  ⟨H.gl2DetLevel, H.gl2DetLevel_pos⟩

@[simp]
theorem _root_.OpenSubgroup.coe_gl2DetLevelPNat (H : OpenSubgroup GL2Zhat) :
    (H.gl2DetLevelPNat : ℕ) = H.gl2DetLevel :=
  (rfl)

/-- The determinant subgroup of `H` contains `zHat.unitsCongruenceSubgroup H.gl2DetLevelPNat`. -/
theorem _root_.OpenSubgroup.unitsCongruenceSubgroup_gl2DetLevel_le (H : OpenSubgroup GL2Zhat) :
    zHat.unitsCongruenceSubgroup.{0} H.gl2DetLevelPNat ≤ H.gl2DetSubgroup := by
  classical
  exact (Nat.find_spec (exists_nat_pos_unitsCongruenceSubgroup_le H)).2

/-- `zHat.unitsCongruenceSubgroup N ≤ H.gl2DetSubgroup` if and only if `H.gl2DetLevel` divides
`N`. -/
theorem _root_.OpenSubgroup.unitsCongruenceSubgroup_le_gl2DetSubgroup_iff
    {H : OpenSubgroup GL2Zhat} {N : ℕ+} :
    zHat.unitsCongruenceSubgroup.{0} N ≤ H.gl2DetSubgroup ↔ H.gl2DetLevel ∣ N := by
  classical
  refine ⟨fun hN ↦ Nat.find_dvd_of_gcd_closed
      (exists_nat_pos_unitsCongruenceSubgroup_le H) (fun h ↦ h.1) ?_ ⟨N.pos, hN⟩,
    fun hdiv ↦ (zHat.unitsCongruenceSubgroup_le_unitsCongruenceSubgroup_of_dvd hdiv).trans
      H.unitsCongruenceSubgroup_gl2DetLevel_le⟩
  rintro m n ⟨hm, hGm⟩ ⟨hn, hGn⟩
  refine ⟨Nat.gcd_pos_of_pos_left n hm, ?_⟩
  have hsup : zHat.unitsCongruenceSubgroup.{0} ⟨m, hm⟩ ⊔
      zHat.unitsCongruenceSubgroup.{0} ⟨n, hn⟩ ≤ H.gl2DetSubgroup :=
    sup_le hGm hGn
  rwa [← zHat.unitsCongruenceSubgroup_gcd_eq_sup ⟨m, hm⟩ ⟨n, hn⟩] at hsup

/-- The determinant level of `H` divides the level of `H`. -/
theorem _root_.OpenSubgroup.gl2DetLevel_dvd_gl2Level (H : OpenSubgroup GL2Zhat) :
    H.gl2DetLevel ∣ H.gl2Level := by
  simpa [H.coe_gl2LevelPNat] using
    (OpenSubgroup.unitsCongruenceSubgroup_le_gl2DetSubgroup_iff (N := H.gl2LevelPNat)).mp
      H.unitsCongruenceSubgroup_gl2Level_le

/-- Predicate asserting that `det : H → ℤ̂ˣ` is surjective. -/
def _root_.OpenSubgroup.IsGL2FullDet (H : OpenSubgroup GL2Zhat) : Prop :=
  H.gl2DetSubgroup = ⊤

/-- Definition lemma for `OpenSubgroup.IsGL2FullDet`: `H.IsGL2FullDet ↔ H.gl2DetSubgroup = ⊤`. -/
-- Not `@[simp]`: tagging this `@[simp]` causes `simpNF` failures on `isGL2FullDet_top`,
-- `isGL2FullDet_adjoinNegOne_iff`, and `isGL2FullDet_conj`.
theorem _root_.OpenSubgroup.isGL2FullDet_iff_gl2DetSubgroup_eq_top (H : OpenSubgroup GL2Zhat) :
    H.IsGL2FullDet ↔ H.gl2DetSubgroup = ⊤ :=
  Iff.rfl

/-- `H` has surjective determinant if and only if every unit of `ℤ̂` is realized as `det g` for
some `g ∈ H`. -/
theorem _root_.OpenSubgroup.isGL2FullDet_iff (H : OpenSubgroup GL2Zhat) :
    H.IsGL2FullDet ↔ ∀ u : (Additive zHat.{0})ˣ, ∃ g ∈ H, GeneralLinearGroup.det g = u := by
  rw [OpenSubgroup.isGL2FullDet_iff_gl2DetSubgroup_eq_top, OpenSubgroup.ext_iff]
  refine ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
  · exact (h u).mpr trivial
  · exact ⟨fun _ ↦ trivial, fun _ ↦ h u⟩

/-- An open subgroup `H ≤ GL₂(ℤ̂)` has full determinant if and only if its determinant level is
`1`. -/
theorem isGL2FullDet_iff_gl2DetLevel_eq_one {H : OpenSubgroup GL2Zhat} :
    H.IsGL2FullDet ↔ H.gl2DetLevel = 1 := by
  refine ⟨fun hfull ↦ ?_, fun h1 ↦ ?_⟩
  · have hle : zHat.unitsCongruenceSubgroup.{0} 1 ≤ H.gl2DetSubgroup := by
      rw [(OpenSubgroup.isGL2FullDet_iff_gl2DetSubgroup_eq_top H).mp hfull]
      exact le_top
    exact Nat.dvd_one.mp (OpenSubgroup.unitsCongruenceSubgroup_le_gl2DetSubgroup_iff.mp hle)
  · rw [OpenSubgroup.isGL2FullDet_iff_gl2DetSubgroup_eq_top, eq_top_iff,
      ← zHat.unitsCongruenceSubgroup_one]
    exact OpenSubgroup.unitsCongruenceSubgroup_le_gl2DetSubgroup_iff.mpr (h1 ▸ one_dvd _)

/-- When `zHat.unitsCongruenceSubgroup N ≤ H.gl2DetSubgroup`, `H` has surjective determinant if and
only if its image in `GL₂(ℤ / N)` has surjective determinant onto `(ℤ / N)ˣ`. -/
theorem isGL2FullDet_iff_map_red_det {H : OpenSubgroup GL2Zhat} {N : ℕ+}
    (hN : zHat.unitsCongruenceSubgroup.{0} N ≤ H.gl2DetSubgroup) :
    H.IsGL2FullDet ↔ (H.toSubgroup.map (red N)).map GeneralLinearGroup.det = ⊤ := by
  let φ : (Additive zHat.{0})ˣ →* (ZMod N)ˣ :=
    Units.map (zHat.toZMod N : Additive zHat.{0} →* ZMod N)
  have hcomp : φ.comp (GeneralLinearGroup.det : GL2Zhat →* _) =
      GeneralLinearGroup.det.comp (red N) := by
    ext1 g
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, red_eq_map]
    exact (GeneralLinearGroup.map_det (zHat.toZMod N) g).symm
  have hmap : (H.toSubgroup.map (red N)).map GeneralLinearGroup.det =
      H.gl2DetSubgroup.toSubgroup.map φ := by
    rw [Subgroup.map_map, ← hcomp, ← Subgroup.map_map, H.toSubgroup_gl2DetSubgroup]
  have htop : (⊤ : Subgroup (Additive zHat.{0})ˣ).map φ = ⊤ :=
    Subgroup.map_top_of_surjective φ (zHat.unitsMap_toZMod_surjective.{0} N)
  have hker_eq : φ.ker = (zHat.unitsCongruenceSubgroup.{0} N).toSubgroup := by
    ext u
    simp [φ, zHat.mem_unitsCongruenceSubgroup_iff]
  rw [hmap, OpenSubgroup.isGL2FullDet_iff_gl2DetSubgroup_eq_top,
    ← OpenSubgroup.toSubgroup_injective.eq_iff, OpenSubgroup.toSubgroup_top]
  refine ⟨fun h ↦ by rw [h, htop], fun h ↦ ?_⟩
  exact Subgroup.map_injective_of_ker_le φ (hker_eq ▸ hN) (hker_eq ▸ le_top) (h.trans htop.symm)

/-- The full group `GL₂(ℤ̂)` has surjective determinant. -/
@[simp]
theorem _root_.OpenSubgroup.isGL2FullDet_top : (⊤ : OpenSubgroup GL2Zhat).IsGL2FullDet := by
  rw [isGL2FullDet_iff_gl2DetLevel_eq_one,
    Nat.dvd_one.mp
      ((⊤ : OpenSubgroup GL2Zhat).gl2DetLevel_dvd_gl2Level.trans OpenSubgroup.gl2Level_top.dvd)]

/-- Adjoining `-1` does not change the determinant image of an open subgroup of `GL₂(ℤ̂)`. -/
@[simp]
theorem _root_.OpenSubgroup.gl2DetSubgroup_adjoinNegOne (H : OpenSubgroup GL2Zhat) :
    H.adjoinNegOne.gl2DetSubgroup = H.gl2DetSubgroup := by
  ext u
  simp only [OpenSubgroup.mem_gl2DetSubgroup_iff, OpenSubgroup.mem_adjoinNegOne_iff]
  refine ⟨?_, fun ⟨g, hg, hdet⟩ ↦ ⟨g, Or.inl hg, hdet⟩⟩
  rintro ⟨g, hg | hng, rfl⟩
  · exact ⟨g, hg, rfl⟩
  · refine ⟨-g, hng, ?_⟩
    apply Units.ext
    simp [Matrix.det_neg]

private theorem gl2DetLevel_eq_of_gl2DetSubgroup_eq {H₁ H₂ : OpenSubgroup GL2Zhat}
    (h : H₁.gl2DetSubgroup = H₂.gl2DetSubgroup) : H₁.gl2DetLevel = H₂.gl2DetLevel := by
  apply Nat.dvd_antisymm
  · rw [← H₂.coe_gl2DetLevelPNat]
    exact OpenSubgroup.unitsCongruenceSubgroup_le_gl2DetSubgroup_iff.mp
      (h ▸ H₂.unitsCongruenceSubgroup_gl2DetLevel_le)
  · rw [← H₁.coe_gl2DetLevelPNat]
    exact OpenSubgroup.unitsCongruenceSubgroup_le_gl2DetSubgroup_iff.mp
      (h.symm ▸ H₁.unitsCongruenceSubgroup_gl2DetLevel_le)

/-- Adjoining `-1` preserves the determinant level of an open subgroup of `GL₂(ℤ̂)`. -/
@[simp]
theorem _root_.OpenSubgroup.gl2DetLevel_adjoinNegOne (H : OpenSubgroup GL2Zhat) :
    H.adjoinNegOne.gl2DetLevel = H.gl2DetLevel :=
  gl2DetLevel_eq_of_gl2DetSubgroup_eq H.gl2DetSubgroup_adjoinNegOne

/-- Adjoining `-1` preserves full determinant for an open subgroup of `GL₂(ℤ̂)`. -/
@[simp]
theorem _root_.OpenSubgroup.isGL2FullDet_adjoinNegOne_iff (H : OpenSubgroup GL2Zhat) :
    H.adjoinNegOne.IsGL2FullDet ↔ H.IsGL2FullDet := by
  simp [OpenSubgroup.isGL2FullDet_iff_gl2DetSubgroup_eq_top]

end Determinant

section Conjugation

private theorem gl2Level_conj_dvd (g : GL2Zhat) (H : OpenSubgroup GL2Zhat) :
    (OpenSubgroup.conj g H).gl2Level ∣ H.gl2Level := by
  rw [← H.coe_gl2LevelPNat]
  refine (Gamma_le_iff (N := H.gl2LevelPNat)).mp fun x hx ↦ ?_
  rw [OpenSubgroup.mem_conj_iff]
  exact H.Gamma_gl2Level_le (by simpa [← OpenSubgroup.mem_conj_iff] using hx)

/-- Conjugation preserves the level of an open subgroup of `GL₂(ℤ̂)`. -/
@[simp]
theorem gl2Level_conj (g : GL2Zhat) (H : OpenSubgroup GL2Zhat) :
    (OpenSubgroup.conj g H).gl2Level = H.gl2Level :=
  Nat.dvd_antisymm (gl2Level_conj_dvd g H)
    (by simpa [OpenSubgroup.conj_inv_conj] using gl2Level_conj_dvd g⁻¹ (OpenSubgroup.conj g H))

/-- Conjugation preserves the determinant subgroup of an open subgroup of `GL₂(ℤ̂)`. -/
@[simp]
theorem gl2DetSubgroup_conj (g : GL2Zhat) (H : OpenSubgroup GL2Zhat) :
    (OpenSubgroup.conj g H).gl2DetSubgroup = H.gl2DetSubgroup := by
  ext u
  simp only [OpenSubgroup.mem_gl2DetSubgroup_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨g * x * g⁻¹, OpenSubgroup.mem_conj_iff.mp hx, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨g⁻¹ * x * g, ?_, by simp⟩
    simpa [OpenSubgroup.mem_conj_iff, mul_assoc] using hx

/-- Conjugation preserves the determinant level of an open subgroup of `GL₂(ℤ̂)`. -/
@[simp]
theorem gl2DetLevel_conj (g : GL2Zhat) (H : OpenSubgroup GL2Zhat) :
    (OpenSubgroup.conj g H).gl2DetLevel = H.gl2DetLevel :=
  gl2DetLevel_eq_of_gl2DetSubgroup_eq (gl2DetSubgroup_conj g H)

/-- Conjugation preserves the full-determinant property for open subgroups of `GL₂(ℤ̂)`. -/
@[simp]
theorem isGL2FullDet_conj (g : GL2Zhat) (H : OpenSubgroup GL2Zhat) :
    (OpenSubgroup.conj g H).IsGL2FullDet ↔ H.IsGL2FullDet := by
  simp [OpenSubgroup.isGL2FullDet_iff_gl2DetSubgroup_eq_top]

end Conjugation

section PadicProjections

/-- The image of an open subgroup `H ≤ GL₂(ℤ̂)` under the `ℓ`-adic projection is open in
`GL₂(ℤ_ℓ)`. -/
theorem _root_.OpenSubgroup.isOpen_map_gl2Proj (H : OpenSubgroup GL2Zhat) (ℓ : Nat.Primes) :
    IsOpen ((H.toSubgroup.map (proj ℓ) : Subgroup (GL (Fin 2) ℤ_[ℓ])) :
      Set (GL (Fin 2) ℤ_[ℓ])) :=
  isOpenMap_proj ℓ _ H.isOpen

/-- The `ℓ`-adic projection of an open subgroup `H ≤ GL₂(ℤ̂)`, as an open subgroup of
`GL₂(ℤ_ℓ)`. -/
noncomputable def _root_.OpenSubgroup.gl2ProjOpenSubgroup (H : OpenSubgroup GL2Zhat)
    (ℓ : Nat.Primes) :
    OpenSubgroup (GL (Fin 2) ℤ_[ℓ]) where
  toSubgroup := H.toSubgroup.map (proj ℓ)
  isOpen' := H.isOpen_map_gl2Proj ℓ

@[simp]
theorem _root_.OpenSubgroup.toSubgroup_gl2ProjOpenSubgroup (H : OpenSubgroup GL2Zhat)
    (ℓ : Nat.Primes) :
    (H.gl2ProjOpenSubgroup ℓ).toSubgroup = H.toSubgroup.map (proj ℓ) :=
  (rfl)

@[simp]
theorem _root_.OpenSubgroup.mem_gl2ProjOpenSubgroup_iff (H : OpenSubgroup GL2Zhat) (ℓ : Nat.Primes)
    (A : GL (Fin 2) ℤ_[ℓ]) :
    A ∈ H.gl2ProjOpenSubgroup ℓ ↔ ∃ g ∈ H, proj ℓ g = A :=
  Iff.rfl

@[simp]
theorem _root_.OpenSubgroup.gl2ProjOpenSubgroup_top (ℓ : Nat.Primes) :
    (⊤ : OpenSubgroup GL2Zhat).gl2ProjOpenSubgroup ℓ = ⊤ := by
  rw [eq_top_iff]
  intro A _
  obtain ⟨g, hg⟩ := proj_surjective ℓ A
  exact ⟨g, trivial, hg⟩

private theorem exists_proj_eq_and_mem_Gamma_of_ker {ℓ : Nat.Primes} {N : ℕ+}
    {A : GL (Fin 2) ℤ_[ℓ]} (hA : A ∈ (redPadicIntPow (ℓ : ℕ) ((N : ℕ).factorization ℓ)).ker) :
    ∃ g ∈ Gamma N, proj ℓ g = A := by
  classical
  let g : GL2Zhat := equivPiPadicInt.symm (Pi.mulSingle ℓ A)
  refine ⟨g, ?_, ?_⟩
  · rw [mem_Gamma_iff_forall_proj]
    intro q
    rw [proj_equivPiPadicInt_symm]
    by_cases hq : q = ℓ
    · subst hq
      simpa using hA
    · simp [hq]
  · simp [g]

/-- The `ℓ`-adic projection of `Gamma N` is the principal congruence kernel of exponent
`v_ℓ(N)`. -/
-- Not `@[simp]`: `OpenSubgroup.toSubgroup_gl2ProjOpenSubgroup` simplifies the left-hand side.
theorem _root_.OpenSubgroup.toSubgroup_gl2ProjOpenSubgroup_Gamma (N : ℕ+) (ℓ : Nat.Primes) :
    ((Gamma N).gl2ProjOpenSubgroup ℓ).toSubgroup =
      (redPadicIntPow (ℓ : ℕ) ((N : ℕ).factorization ℓ)).ker := by
  ext A
  rw [OpenSubgroup.mem_toSubgroup, OpenSubgroup.mem_gl2ProjOpenSubgroup_iff, MonoidHom.mem_ker]
  exact ⟨fun ⟨g, hg, hgp⟩ ↦ hgp ▸ mem_Gamma_iff_forall_proj.mp hg ℓ,
    fun hA ↦ exists_proj_eq_and_mem_Gamma_of_ker hA⟩

/-- The `ℓ`-adic projection of `H` contains the principal congruence kernel of exponent
`v_ℓ(H.gl2Level)`. -/
theorem _root_.OpenSubgroup.ker_redPadicIntPow_factorization_le_gl2ProjOpenSubgroup
    (H : OpenSubgroup GL2Zhat) (ℓ : Nat.Primes) :
    (redPadicIntPow (ℓ : ℕ) (H.gl2Level.factorization ℓ)).ker ≤
      (H.gl2ProjOpenSubgroup ℓ).toSubgroup := by
  rw [← H.coe_gl2LevelPNat,
    ← OpenSubgroup.toSubgroup_gl2ProjOpenSubgroup_Gamma H.gl2LevelPNat ℓ,
    OpenSubgroup.toSubgroup_gl2ProjOpenSubgroup, OpenSubgroup.toSubgroup_gl2ProjOpenSubgroup]
  exact Subgroup.map_mono H.Gamma_gl2Level_le

/-- The local level of the `ℓ`-adic projection of `H` divides `ℓ ^ v_ℓ(H.gl2Level)`. -/
theorem _root_.OpenSubgroup.localLevel_gl2ProjOpenSubgroup_dvd (H : OpenSubgroup GL2Zhat)
    (ℓ : Nat.Primes) :
    (H.gl2ProjOpenSubgroup ℓ).localLevel ∣ (ℓ : ℕ) ^ H.gl2Level.factorization ℓ :=
  (H.gl2ProjOpenSubgroup ℓ).ker_redPadicIntPow_le_iff_dvd.mp
    (H.ker_redPadicIntPow_factorization_le_gl2ProjOpenSubgroup ℓ)

/-- If `ℓ` does not divide `H.gl2Level`, then the `ℓ`-adic projection of `H` is all of
`GL₂(ℤ_ℓ)`. -/
theorem _root_.OpenSubgroup.gl2ProjOpenSubgroup_eq_top_of_not_dvd_gl2Level
    (H : OpenSubgroup GL2Zhat) {ℓ : Nat.Primes} (hℓ : ¬ (ℓ : ℕ) ∣ H.gl2Level) :
    H.gl2ProjOpenSubgroup ℓ = ⊤ := by
  have hfac : H.gl2Level.factorization ℓ = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hℓ
  rw [eq_top_iff]
  intro A _
  have hker : A ∈ (redPadicIntPow (ℓ : ℕ) (H.gl2Level.factorization ℓ)).ker := by
    rw [hfac, MonoidHom.mem_ker]
    have : Subsingleton (ZMod ((ℓ : ℕ) ^ 0)) := by
      rw [pow_zero]
      infer_instance
    ext i j
    exact Subsingleton.elim _ _
  exact H.ker_redPadicIntPow_factorization_le_gl2ProjOpenSubgroup ℓ hker

end PadicProjections

end GL2Zhat

end TauCeti
