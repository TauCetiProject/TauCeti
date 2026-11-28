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
import TauCeti.GroupTheory.Index.Map
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Open subgroups of `GL₂(ℤ̂)` and their levels

Every open subgroup `H` of `GL₂(ℤ̂)` contains some principal congruence subgroup `Gamma N`. The
**level** of `H` (`H.level`) is the least positive integer `N` with `Gamma N ≤ H`, and it divides
every other modulus `M` with `Gamma M ≤ H`. For every `N : ℕ+`, open subgroups containing `Gamma N`
correspond order-isomorphically to subgroups of `GL₂(ℤ / N)` (`GL2Zhat.orderIsoLevelSubgroup N`);
when `Gamma N ≤ H` the index of `H` equals that of its image (`GL2Zhat.index_eq_index_map_red`),
and when `Gamma N ≤ H.adjoinNegOne` so does the projective index
(`GL2Zhat.projectiveIndex_eq_projectiveIndex_map_red`).

Two further invariants of an open subgroup `H` are its determinant subgroup
`H.detSubgroup ≤ ℤ̂ˣ` (open, hence of finite determinant level `H.detLevel ∣ H.level`, with
`H.IsFullDet` meaning `det : H → ℤ̂ˣ` is surjective) and its `±`-saturation `H.adjoinNegOne`
(whose index is the projective index of `H`). Open subgroups of coprime levels intersect cleanly
with multiplicative index (`GL2Zhat.index_inf_of_coprime_level`). Conjugation in `GL₂(ℤ̂)`
preserves `level`, `index`, `projectiveIndex`, `detSubgroup`, `detLevel`, `IsFullDet`, and
membership of `-1`. Finally, each `ℓ`-adic projection `H.projOpenSubgroup ℓ` is an open subgroup of
`GL₂(ℤ_ℓ)` with prime-power local level `(H.projOpenSubgroup ℓ).localLevel ∣ ℓ ^ v_ℓ(H.level)`,
and equals `GL₂(ℤ_ℓ)` whenever `ℓ ∤ H.level`.

## Main definitions

* `OpenSubgroup.level`, `OpenSubgroup.levelPNat`: the minimal positive `N` with `Gamma N ≤ H`.
* `TauCeti.GL2Zhat.orderIsoLevelSubgroup`: order isomorphism between `{H // Gamma N ≤ H}` and
  `Subgroup (GL (Fin 2) (ZMod N))`.
* `OpenSubgroup.detSubgroup`, `OpenSubgroup.detLevel`, `OpenSubgroup.detLevelPNat`,
  `OpenSubgroup.IsFullDet`: determinant image, determinant level, and surjectivity of the
  determinant on `H`.
* `TauCeti.GL2Zhat.conj`: conjugation of an open subgroup of `GL₂(ℤ̂)`.
* `OpenSubgroup.projOpenSubgroup`: the `ℓ`-adic image of `H` as an open subgroup of `GL₂(ℤ_ℓ)`.

## Main results

* `TauCeti.GL2Zhat.Gamma_le_iff`: `Gamma N ≤ H ↔ H.level ∣ N`.
* `OpenSubgroup.level_inf`: `(H₁ ⊓ H₂).level = Nat.lcm H₁.level H₂.level`.
* `TauCeti.GL2Zhat.index_eq_index_map_red`,
  `TauCeti.GL2Zhat.projectiveIndex_eq_projectiveIndex_map_red`: index and projective index agree
  with those of the image in `GL₂(ℤ / N)` whenever `Gamma N ≤ H` (respectively
  `Gamma N ≤ H.adjoinNegOne`).
* `TauCeti.GL2Zhat.index_inf_of_coprime_level`:
  `[GL₂(ℤ̂) : H₁ ⊓ H₂] = [GL₂(ℤ̂) : H₁] · [GL₂(ℤ̂) : H₂]` when `H₁.level` and `H₂.level` are
  coprime.
* `TauCeti.GL2Zhat.unitsCongruenceSubgroup_le_iff`, `OpenSubgroup.detLevel_dvd_level`,
  `TauCeti.GL2Zhat.isFullDet_iff_detLevel_eq_one`, `TauCeti.GL2Zhat.isFullDet_iff_map_red_det`.
* `OpenSubgroup.toSubgroup_projOpenSubgroup_Gamma`,
  `OpenSubgroup.ker_redPadicPow_factorization_le`,
  `OpenSubgroup.localLevel_projOpenSubgroup_dvd`,
  `OpenSubgroup.projOpenSubgroup_eq_top_of_not_dvd_level`.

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
  obtain ⟨n, hn⟩ := H.exists_Gamma_le
  exact ⟨n, n.pos, hn⟩

/-- The **level** of an open subgroup `H` of `GL₂(ℤ̂)`: the least positive integer `N` such that
`Gamma N ≤ H`. -/
noncomputable def _root_.OpenSubgroup.level (H : OpenSubgroup GL2Zhat) : ℕ := by
  classical
  exact Nat.find (exists_nat_pos_Gamma_le H)

/-- The level of an open subgroup of `GL₂(ℤ̂)` is positive. -/
theorem _root_.OpenSubgroup.level_pos (H : OpenSubgroup GL2Zhat) : 0 < H.level := by
  classical
  exact (Nat.find_spec (exists_nat_pos_Gamma_le H)).1

/-- The level of an open subgroup of `GL₂(ℤ̂)`, bundled as a positive natural number. -/
noncomputable def _root_.OpenSubgroup.levelPNat (H : OpenSubgroup GL2Zhat) : ℕ+ :=
  ⟨H.level, H.level_pos⟩

@[simp]
theorem _root_.OpenSubgroup.coe_levelPNat (H : OpenSubgroup GL2Zhat) :
    (H.levelPNat : ℕ) = H.level :=
  (rfl)

/-- Every open subgroup of `GL₂(ℤ̂)` contains `Gamma H.levelPNat`. -/
theorem _root_.OpenSubgroup.Gamma_level_le (H : OpenSubgroup GL2Zhat) :
    Gamma H.levelPNat ≤ H := by
  classical
  exact (Nat.find_spec (exists_nat_pos_Gamma_le H)).2

/-- `Gamma N ≤ H` if and only if `H.level` divides `N`. -/
theorem Gamma_le_iff {H : OpenSubgroup GL2Zhat} {N : ℕ+} :
    Gamma N ≤ H ↔ H.level ∣ N := by
  classical
  refine ⟨fun hN ↦ Nat.find_dvd_of_gcd_closed (exists_nat_pos_Gamma_le H) (fun h ↦ h.1)
      ?_ ⟨N.pos, hN⟩,
    fun hdiv ↦ (Gamma_le_Gamma_of_dvd hdiv).trans H.Gamma_level_le⟩
  rintro m n ⟨hm, hGm⟩ ⟨hn, hGn⟩
  refine ⟨Nat.gcd_pos_of_pos_left n hm, ?_⟩
  have hsup : Gamma ⟨m, hm⟩ ⊔ Gamma ⟨n, hn⟩ ≤ H := sup_le hGm hGn
  rwa [← Gamma_gcd_eq_sup ⟨m, hm⟩ ⟨n, hn⟩] at hsup

/-- `H.level ≤ N` whenever `Gamma N ≤ H`. -/
theorem _root_.OpenSubgroup.level_le_of_Gamma_le (H : OpenSubgroup GL2Zhat) {N : ℕ+}
    (h : Gamma N ≤ H) : H.level ≤ N :=
  Nat.le_of_dvd N.pos (Gamma_le_iff.mp h)

/-- The whole group `GL₂(ℤ̂)` has level `1`. -/
@[simp]
theorem _root_.OpenSubgroup.level_top : (⊤ : OpenSubgroup GL2Zhat).level = 1 :=
  Nat.le_antisymm ((⊤ : OpenSubgroup GL2Zhat).level_le_of_Gamma_le (N := 1) le_top)
    (OpenSubgroup.level_pos ⊤)

/-- An open subgroup has level `1` if and only if it is the whole group `GL₂(ℤ̂)`. -/
@[simp]
theorem _root_.OpenSubgroup.level_eq_one_iff (H : OpenSubgroup GL2Zhat) : H.level = 1 ↔ H = ⊤ := by
  refine ⟨fun h1 ↦ eq_top_iff.mpr ?_, fun htop ↦ htop ▸ OpenSubgroup.level_top⟩
  rw [← Gamma_one]
  exact Gamma_le_iff.mpr (h1 ▸ one_dvd _)

/-- The principal congruence subgroup `Gamma N` has level `N`. -/
@[simp]
theorem _root_.OpenSubgroup.level_Gamma (N : ℕ+) : (Gamma N).level = N :=
  Nat.dvd_antisymm (Gamma_le_iff.mp le_rfl)
    (Gamma_le_Gamma_iff.mp (Gamma N).Gamma_level_le)

/-- Inclusion reverses divisibility of levels: if `H₁ ≤ H₂`, then `H₂.level ∣ H₁.level`. -/
theorem _root_.OpenSubgroup.level_dvd_of_le {H₁ H₂ : OpenSubgroup GL2Zhat} (h : H₁ ≤ H₂) :
    H₂.level ∣ H₁.level :=
  Gamma_le_iff.mp (H₁.Gamma_level_le.trans h)

/-- The level of the intersection of two open subgroups is the LCM of their levels. -/
theorem _root_.OpenSubgroup.level_inf (H₁ H₂ : OpenSubgroup GL2Zhat) :
    (H₁ ⊓ H₂).level = Nat.lcm H₁.level H₂.level := by
  have hL : Gamma (PNat.lcm H₁.levelPNat H₂.levelPNat) ≤ H₁ ⊓ H₂ := by
    have hinf : Gamma H₁.levelPNat ⊓ Gamma H₂.levelPNat ≤ H₁ ⊓ H₂ :=
      inf_le_inf H₁.Gamma_level_le H₂.Gamma_level_le
    rwa [← Gamma_lcm_eq_inf H₁.levelPNat H₂.levelPNat] at hinf
  have hdvd : (H₁ ⊓ H₂).level ∣ Nat.lcm H₁.level H₂.level := by
    simpa [PNat.lcm_coe] using Gamma_le_iff.mp hL
  exact Nat.dvd_antisymm hdvd
    (Nat.lcm_dvd (OpenSubgroup.level_dvd_of_le inf_le_left)
      (OpenSubgroup.level_dvd_of_le inf_le_right))

end Level

section LevelCorrespondence

/-- **Level-`N` correspondence:** open subgroups of `GL₂(ℤ̂)` containing `Gamma N` are in order
isomorphism with subgroups of `GL₂(ℤ / N)`. -/
noncomputable def orderIsoLevelSubgroup (N : ℕ+) :
    {H : OpenSubgroup GL2Zhat // Gamma N ≤ H} ≃o Subgroup (GL (Fin 2) (ZMod N)) :=
  let e₁ : {H : OpenSubgroup GL2Zhat // Gamma N ≤ H} ≃o Set.Ici (red N).ker :=
    { toFun := fun H ↦ ⟨H.val.toSubgroup, toSubgroup_Gamma N ▸ H.property⟩
      invFun := fun K ↦
        ⟨⟨K.val, Subgroup.isOpen_mono (le_of_eq_of_le (toSubgroup_Gamma N) K.property)
            (Gamma N).isOpen⟩,
          OpenSubgroup.toSubgroup_le.mp (le_of_eq_of_le (toSubgroup_Gamma N) K.property)⟩
      left_inv := fun _ ↦ Subtype.ext (OpenSubgroup.ext fun _ ↦ Iff.rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  (e₁.trans (QuotientGroup.comapMk'OrderIso (red N).ker).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (red N) (red_surjective N)).mapSubgroup

/-- `orderIsoLevelSubgroup N` sends an open subgroup containing `Gamma N` to its reduction image
in `GL₂(ℤ / N)`. -/
@[simp]
theorem orderIsoLevelSubgroup_apply (N : ℕ+) (H : {H : OpenSubgroup GL2Zhat // Gamma N ≤ H}) :
    orderIsoLevelSubgroup N H = H.val.toSubgroup.map (red N) := by
  simp only [orderIsoLevelSubgroup, OrderIso.trans_apply, MulEquiv.coe_mapSubgroup,
    QuotientGroup.comapMk'OrderIso, OrderIso.symm, RelIso.symm, Equiv.symm, RelIso.coe_fn_mk,
    Equiv.coe_fn_mk, Subgroup.map_map]
  congr 1

/-- The inverse of `orderIsoLevelSubgroup N` sends a subgroup of `GL₂(ℤ / N)` to its preimage
under `red N`. -/
@[simp]
theorem toSubgroup_orderIsoLevelSubgroup_symm (N : ℕ+)
    (K : Subgroup (GL (Fin 2) (ZMod N))) :
    ((orderIsoLevelSubgroup N).symm K).val.toSubgroup = K.comap (red N) := by
  rw [orderIsoLevelSubgroup, OrderIso.symm_trans_apply, OrderIso.symm_trans_apply,
    OrderIso.symm_symm, MulEquiv.symm_mapSubgroup, MulEquiv.coe_mapSubgroup]
  simp only [QuotientGroup.comapMk'OrderIso, OrderIso.symm, RelIso.symm, Equiv.symm,
    RelIso.coe_fn_mk, Equiv.coe_fn_mk, MulEquiv.toMonoidHom_eq_coe,
    ← Subgroup.comap_equiv_eq_map_symm, Subgroup.comap_comap]
  congr 1

/-- When `Gamma N ≤ H`, the index of `H` in `GL₂(ℤ̂)` equals the index of its image in
`GL₂(ℤ / N)`. -/
theorem index_eq_index_map_red {H : OpenSubgroup GL2Zhat} {N : ℕ+} (hN : Gamma N ≤ H) :
    H.toSubgroup.index = (H.toSubgroup.map (red N)).index :=
  (Subgroup.index_map_eq H.toSubgroup (red_surjective N) (toSubgroup_Gamma N ▸ hN)).symm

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
    (h : Nat.Coprime H₁.level H₂.level) :
    (H₁.toSubgroup : Set GL2Zhat) * (H₂.toSubgroup : Set GL2Zhat) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro g
  have hmem : g ∈ ((Gamma H₁.levelPNat).toSubgroup : Set GL2Zhat) *
      ((Gamma H₂.levelPNat).toSubgroup : Set GL2Zhat) :=
    (mul_Gamma_eq_univ_of_coprime (m := H₁.levelPNat) (n := H₂.levelPNat) h).symm ▸ Set.mem_univ g
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp hmem
  exact Set.mem_mul.mpr ⟨a, H₁.Gamma_level_le ha, b, H₂.Gamma_level_le hb, hab⟩

/-- Two open subgroups of coprime levels generate `GL₂(ℤ̂)`. -/
theorem sup_eq_top_of_coprime_level {H₁ H₂ : OpenSubgroup GL2Zhat}
    (h : Nat.Coprime H₁.level H₂.level) : H₁ ⊔ H₂ = ⊤ := by
  rw [← OpenSubgroup.toSubgroup_injective.eq_iff, OpenSubgroup.toSubgroup_sup,
    OpenSubgroup.toSubgroup_top, eq_top_iff]
  intro g _
  have hg : g ∈ (H₁.toSubgroup : Set GL2Zhat) * (H₂.toSubgroup : Set GL2Zhat) :=
    (mul_eq_univ_of_coprime_level h).symm ▸ Set.mem_univ g
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp hg
  exact hab ▸ Subgroup.mul_mem _ (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)

/-- **Multiplicativity of index for coprime levels:** if `H₁.level` and `H₂.level` are coprime,
then `[GL₂(ℤ̂) : H₁ ⊓ H₂] = [GL₂(ℤ̂) : H₁] · [GL₂(ℤ̂) : H₂]`. -/
theorem index_inf_of_coprime_level {H₁ H₂ : OpenSubgroup GL2Zhat}
    (h : Nat.Coprime H₁.level H₂.level) :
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
    index_eq_index_map_red hN, H.toSubgroup_adjoinNegOne,
    Subgroup.map_adjoinNegOne _ (red N) (red_neg N)]

/-- The level of `±H` divides the level of `H`. -/
theorem _root_.OpenSubgroup.level_adjoinNegOne_dvd (H : OpenSubgroup GL2Zhat) :
    H.adjoinNegOne.level ∣ H.level :=
  OpenSubgroup.level_dvd_of_le H.le_adjoinNegOne

end PlusMinus

section Determinant

/-- `zHat.unitsCongruenceSubgroup n` is the determinant image of `Gamma n`. -/
theorem map_det_Gamma (n : ℕ+) :
    (Gamma n).toSubgroup.map (GeneralLinearGroup.det : GL2Zhat →* (Additive zHat.{0})ˣ) =
      (zHat.unitsCongruenceSubgroup.{0} n).toSubgroup := by
  rw [toSubgroup_Gamma, red_eq_map, zHat.toSubgroup_unitsCongruenceSubgroup]
  exact GeneralLinearGroup.map_det_ker_map (zHat.toZMod n)

/-- For every open subgroup `H` of `GL₂(ℤ̂)`, `det H` is open in `ℤ̂ˣ`. -/
theorem _root_.OpenSubgroup.isOpen_map_det (H : OpenSubgroup GL2Zhat) :
    IsOpen ((H.toSubgroup.map
      (GeneralLinearGroup.det : GL2Zhat →* (Additive zHat.{0})ˣ) :
        Subgroup (Additive zHat.{0})ˣ) : Set (Additive zHat.{0})ˣ) := by
  have hle : (zHat.unitsCongruenceSubgroup.{0} H.levelPNat).toSubgroup ≤
      H.toSubgroup.map (GeneralLinearGroup.det : GL2Zhat →* (Additive zHat.{0})ˣ) := by
    rw [← map_det_Gamma]
    exact Subgroup.map_mono H.Gamma_level_le
  exact Subgroup.isOpen_mono hle (zHat.unitsCongruenceSubgroup.{0} H.levelPNat).isOpen

/-- The determinant image of an open subgroup `H ≤ GL₂(ℤ̂)`, as an open subgroup of `ℤ̂ˣ`. -/
noncomputable def _root_.OpenSubgroup.detSubgroup (H : OpenSubgroup GL2Zhat) :
    OpenSubgroup (Additive zHat.{0})ˣ where
  toSubgroup := H.toSubgroup.map GeneralLinearGroup.det
  isOpen' := H.isOpen_map_det

@[simp]
theorem _root_.OpenSubgroup.toSubgroup_detSubgroup (H : OpenSubgroup GL2Zhat) :
    H.detSubgroup.toSubgroup = H.toSubgroup.map GeneralLinearGroup.det :=
  (rfl)

@[simp]
theorem _root_.OpenSubgroup.mem_detSubgroup_iff (H : OpenSubgroup GL2Zhat)
    (u : (Additive zHat.{0})ˣ) :
    u ∈ H.detSubgroup ↔ ∃ g ∈ H, GeneralLinearGroup.det g = u :=
  Iff.rfl

/-- The determinant subgroup of `H` contains `zHat.unitsCongruenceSubgroup H.levelPNat`. -/
theorem _root_.OpenSubgroup.unitsCongruenceSubgroup_level_le (H : OpenSubgroup GL2Zhat) :
    zHat.unitsCongruenceSubgroup.{0} H.levelPNat ≤ H.detSubgroup := by
  rw [← OpenSubgroup.toSubgroup_le, ← map_det_Gamma, H.toSubgroup_detSubgroup]
  exact Subgroup.map_mono H.Gamma_level_le

private theorem exists_nat_pos_unitsCongruenceSubgroup_le (H : OpenSubgroup GL2Zhat) :
    ∃ n : ℕ, ∃ h : 0 < n, zHat.unitsCongruenceSubgroup.{0} ⟨n, h⟩ ≤ H.detSubgroup :=
  ⟨H.level, H.level_pos, H.unitsCongruenceSubgroup_level_le⟩

/-- The **determinant level** of an open subgroup `H` of `GL₂(ℤ̂)`: the least positive integer `N`
such that `zHat.unitsCongruenceSubgroup N ≤ H.detSubgroup`. -/
noncomputable def _root_.OpenSubgroup.detLevel (H : OpenSubgroup GL2Zhat) : ℕ := by
  classical
  exact Nat.find (exists_nat_pos_unitsCongruenceSubgroup_le H)

/-- The determinant level of an open subgroup of `GL₂(ℤ̂)` is positive. -/
theorem _root_.OpenSubgroup.detLevel_pos (H : OpenSubgroup GL2Zhat) : 0 < H.detLevel := by
  classical
  exact (Nat.find_spec (exists_nat_pos_unitsCongruenceSubgroup_le H)).1

/-- The determinant level bundled as a positive natural number. -/
noncomputable def _root_.OpenSubgroup.detLevelPNat (H : OpenSubgroup GL2Zhat) : ℕ+ :=
  ⟨H.detLevel, H.detLevel_pos⟩

@[simp]
theorem _root_.OpenSubgroup.coe_detLevelPNat (H : OpenSubgroup GL2Zhat) :
    (H.detLevelPNat : ℕ) = H.detLevel :=
  (rfl)

/-- The determinant subgroup of `H` contains `zHat.unitsCongruenceSubgroup H.detLevelPNat`. -/
theorem _root_.OpenSubgroup.unitsCongruenceSubgroup_detLevel_le (H : OpenSubgroup GL2Zhat) :
    zHat.unitsCongruenceSubgroup.{0} H.detLevelPNat ≤ H.detSubgroup := by
  classical
  exact (Nat.find_spec (exists_nat_pos_unitsCongruenceSubgroup_le H)).2

/-- `zHat.unitsCongruenceSubgroup N ≤ H.detSubgroup` if and only if `H.detLevel` divides `N`. -/
theorem unitsCongruenceSubgroup_le_iff {H : OpenSubgroup GL2Zhat} {N : ℕ+} :
    zHat.unitsCongruenceSubgroup.{0} N ≤ H.detSubgroup ↔ H.detLevel ∣ N := by
  classical
  refine ⟨fun hN ↦ Nat.find_dvd_of_gcd_closed
      (exists_nat_pos_unitsCongruenceSubgroup_le H) (fun h ↦ h.1) ?_ ⟨N.pos, hN⟩,
    fun hdiv ↦ (zHat.unitsCongruenceSubgroup_le_unitsCongruenceSubgroup_of_dvd hdiv).trans
      H.unitsCongruenceSubgroup_detLevel_le⟩
  rintro m n ⟨hm, hGm⟩ ⟨hn, hGn⟩
  refine ⟨Nat.gcd_pos_of_pos_left n hm, ?_⟩
  have hsup : zHat.unitsCongruenceSubgroup.{0} ⟨m, hm⟩ ⊔
      zHat.unitsCongruenceSubgroup.{0} ⟨n, hn⟩ ≤ H.detSubgroup :=
    sup_le hGm hGn
  rwa [← zHat.unitsCongruenceSubgroup_gcd_eq_sup ⟨m, hm⟩ ⟨n, hn⟩] at hsup

/-- The determinant level of `H` divides the level of `H`. -/
theorem _root_.OpenSubgroup.detLevel_dvd_level (H : OpenSubgroup GL2Zhat) :
    H.detLevel ∣ H.level := by
  simpa [H.coe_levelPNat] using
    (unitsCongruenceSubgroup_le_iff (N := H.levelPNat)).mp H.unitsCongruenceSubgroup_level_le

/-- Predicate asserting that `det : H → ℤ̂ˣ` is surjective. -/
def _root_.OpenSubgroup.IsFullDet (H : OpenSubgroup GL2Zhat) : Prop :=
  H.detSubgroup = ⊤

/-- `H` has surjective determinant if and only if every unit of `ℤ̂` is realized as `det g` for
some `g ∈ H`. -/
theorem _root_.OpenSubgroup.isFullDet_iff (H : OpenSubgroup GL2Zhat) :
    H.IsFullDet ↔ ∀ u : (Additive zHat.{0})ˣ, ∃ g ∈ H, GeneralLinearGroup.det g = u := by
  rw [OpenSubgroup.IsFullDet, OpenSubgroup.ext_iff]
  refine ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
  · exact (h u).mpr trivial
  · exact ⟨fun _ ↦ trivial, fun _ ↦ h u⟩

/-- An open subgroup `H ≤ GL₂(ℤ̂)` has full determinant if and only if its determinant level is
`1`. -/
theorem isFullDet_iff_detLevel_eq_one {H : OpenSubgroup GL2Zhat} :
    H.IsFullDet ↔ H.detLevel = 1 := by
  refine ⟨fun hfull ↦ ?_, fun h1 ↦ ?_⟩
  · have hle : zHat.unitsCongruenceSubgroup.{0} 1 ≤ H.detSubgroup := by
      rw [hfull]
      exact le_top
    exact Nat.dvd_one.mp (unitsCongruenceSubgroup_le_iff.mp hle)
  · rw [OpenSubgroup.IsFullDet, eq_top_iff, ← zHat.unitsCongruenceSubgroup_one]
    exact unitsCongruenceSubgroup_le_iff.mpr (h1 ▸ one_dvd _)

/-- When `zHat.unitsCongruenceSubgroup N ≤ H.detSubgroup`, `H` has surjective determinant if and
only if its image in `GL₂(ℤ / N)` has surjective determinant onto `(ℤ / N)ˣ`. -/
theorem isFullDet_iff_map_red_det {H : OpenSubgroup GL2Zhat} {N : ℕ+}
    (hN : zHat.unitsCongruenceSubgroup.{0} N ≤ H.detSubgroup) :
    H.IsFullDet ↔ (H.toSubgroup.map (red N)).map GeneralLinearGroup.det = ⊤ := by
  let φ : (Additive zHat.{0})ˣ →* (ZMod N)ˣ :=
    Units.map (zHat.toZMod N : Additive zHat.{0} →* ZMod N)
  have hcomp : φ.comp (GeneralLinearGroup.det : GL2Zhat →* _) =
      GeneralLinearGroup.det.comp (red N) := by
    ext1 g
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, red_eq_map]
    exact (GeneralLinearGroup.map_det (zHat.toZMod N) g).symm
  have hmap : (H.toSubgroup.map (red N)).map GeneralLinearGroup.det =
      H.detSubgroup.toSubgroup.map φ := by
    rw [Subgroup.map_map, ← hcomp, ← Subgroup.map_map, H.toSubgroup_detSubgroup]
  have htop : (⊤ : Subgroup (Additive zHat.{0})ˣ).map φ = ⊤ :=
    Subgroup.map_top_of_surjective φ (zHat.unitsMap_toZMod_surjective.{0} N)
  have hker_eq : φ.ker = (zHat.unitsCongruenceSubgroup.{0} N).toSubgroup := by
    ext u
    simp [φ, zHat.mem_unitsCongruenceSubgroup_iff]
  rw [hmap, OpenSubgroup.IsFullDet, ← OpenSubgroup.toSubgroup_injective.eq_iff,
    OpenSubgroup.toSubgroup_top]
  refine ⟨fun h ↦ by rw [h, htop], fun h ↦ ?_⟩
  exact Subgroup.map_injective_of_ker_le φ (hker_eq ▸ hN) (hker_eq ▸ le_top) (h.trans htop.symm)

/-- The full group `GL₂(ℤ̂)` has surjective determinant. -/
@[simp]
theorem _root_.OpenSubgroup.isFullDet_top : (⊤ : OpenSubgroup GL2Zhat).IsFullDet := by
  rw [isFullDet_iff_detLevel_eq_one,
    Nat.dvd_one.mp ((⊤ : OpenSubgroup GL2Zhat).detLevel_dvd_level.trans OpenSubgroup.level_top.dvd)]

/-- Adjoining `-1` does not change the determinant image of an open subgroup of `GL₂(ℤ̂)`. -/
@[simp]
theorem _root_.OpenSubgroup.detSubgroup_adjoinNegOne (H : OpenSubgroup GL2Zhat) :
    H.adjoinNegOne.detSubgroup = H.detSubgroup := by
  ext u
  simp only [OpenSubgroup.mem_detSubgroup_iff, OpenSubgroup.mem_adjoinNegOne_iff]
  refine ⟨?_, fun ⟨g, hg, hdet⟩ ↦ ⟨g, Or.inl hg, hdet⟩⟩
  rintro ⟨g, hg | hng, rfl⟩
  · exact ⟨g, hg, rfl⟩
  · refine ⟨-g, hng, ?_⟩
    apply Units.ext
    simp [Matrix.det_neg]

private theorem detLevel_eq_of_detSubgroup_eq {H₁ H₂ : OpenSubgroup GL2Zhat}
    (h : H₁.detSubgroup = H₂.detSubgroup) : H₁.detLevel = H₂.detLevel := by
  apply Nat.dvd_antisymm
  · rw [← H₂.coe_detLevelPNat]
    exact unitsCongruenceSubgroup_le_iff.mp (h ▸ H₂.unitsCongruenceSubgroup_detLevel_le)
  · rw [← H₁.coe_detLevelPNat]
    exact unitsCongruenceSubgroup_le_iff.mp (h.symm ▸ H₁.unitsCongruenceSubgroup_detLevel_le)

/-- Adjoining `-1` preserves the determinant level of an open subgroup of `GL₂(ℤ̂)`. -/
@[simp]
theorem _root_.OpenSubgroup.detLevel_adjoinNegOne (H : OpenSubgroup GL2Zhat) :
    H.adjoinNegOne.detLevel = H.detLevel :=
  detLevel_eq_of_detSubgroup_eq H.detSubgroup_adjoinNegOne

/-- Adjoining `-1` preserves full determinant for an open subgroup of `GL₂(ℤ̂)`. -/
@[simp]
theorem _root_.OpenSubgroup.isFullDet_adjoinNegOne_iff (H : OpenSubgroup GL2Zhat) :
    H.adjoinNegOne.IsFullDet ↔ H.IsFullDet := by
  simp [OpenSubgroup.IsFullDet]

end Determinant

section Conjugation

/-- Conjugation of an open subgroup `H ≤ GL₂(ℤ̂)` by `g : GL₂(ℤ̂)`: the subgroup `g⁻¹ H g`
(LMFDB's `H^g`). -/
noncomputable def conj (g : GL2Zhat) (H : OpenSubgroup GL2Zhat) : OpenSubgroup GL2Zhat :=
  H.comap (MulAut.conj g).toMonoidHom
    ((continuous_const.mul continuous_id).mul continuous_const)

/-- Membership in `conj g H` is membership of `g * x * g⁻¹` in `H`. -/
@[simp]
theorem mem_conj_iff {g x : GL2Zhat} {H : OpenSubgroup GL2Zhat} :
    x ∈ conj g H ↔ g * x * g⁻¹ ∈ H :=
  Iff.rfl

/-- Conjugation by `1` acts trivially on open subgroups. -/
@[simp]
theorem conj_one (H : OpenSubgroup GL2Zhat) : conj 1 H = H := by
  ext x
  simp

/-- Conjugation forms a right action of `GL₂(ℤ̂)` on open subgroups:
`H^(g₁ g₂) = (H^g₁)^g₂`. -/
@[simp]
theorem conj_mul (g₁ g₂ : GL2Zhat) (H : OpenSubgroup GL2Zhat) :
    conj (g₁ * g₂) H = conj g₂ (conj g₁ H) := by
  ext x
  simp [mul_assoc]

/-- Conjugating by `g` and then `g⁻¹` returns `H`. -/
@[simp]
theorem conj_inv_conj (g : GL2Zhat) (H : OpenSubgroup GL2Zhat) :
    conj g⁻¹ (conj g H) = H := by
  rw [← conj_mul, mul_inv_cancel, conj_one]

/-- Conjugation preserves the full group `GL₂(ℤ̂)`. -/
@[simp]
theorem conj_top (g : GL2Zhat) : conj g ⊤ = ⊤ := by
  ext x
  simp

/-- The underlying subgroup of `conj g H` is the pointwise `ConjAct` translate by `g⁻¹`. -/
theorem toSubgroup_conj (g : GL2Zhat) (H : OpenSubgroup GL2Zhat) :
    (conj g H).toSubgroup = (ConjAct.toConjAct g)⁻¹ • H.toSubgroup := by
  ext x
  simp only [OpenSubgroup.mem_toSubgroup, mem_conj_iff,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem, inv_inv, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct, mul_assoc]

/-- Principal congruence subgroups are invariant under conjugation in `GL₂(ℤ̂)`. -/
@[simp]
theorem conj_Gamma (g : GL2Zhat) (n : ℕ+) : conj g (Gamma n) = Gamma n := by
  apply OpenSubgroup.toSubgroup_injective
  rw [toSubgroup_conj, ← map_inv ConjAct.toConjAct g]
  exact Subgroup.conjAct_pointwise_smul_eq_self
    (Subgroup.le_normalizer_of_normal (Subgroup.mem_top g⁻¹))

private theorem level_conj_dvd (g : GL2Zhat) (H : OpenSubgroup GL2Zhat) :
    (conj g H).level ∣ H.level := by
  rw [← H.coe_levelPNat]
  refine (Gamma_le_iff (N := H.levelPNat)).mp fun x hx ↦ ?_
  rw [mem_conj_iff]
  exact H.Gamma_level_le (by simpa [← mem_conj_iff, conj_Gamma] using hx)

/-- Conjugation preserves the level of an open subgroup of `GL₂(ℤ̂)`. -/
@[simp]
theorem level_conj (g : GL2Zhat) (H : OpenSubgroup GL2Zhat) : (conj g H).level = H.level :=
  Nat.dvd_antisymm (level_conj_dvd g H)
    (by simpa [conj_inv_conj] using level_conj_dvd g⁻¹ (conj g H))

/-- Conjugation preserves the index of an open subgroup of `GL₂(ℤ̂)`. -/
@[simp]
theorem index_conj (g : GL2Zhat) (H : OpenSubgroup GL2Zhat) :
    (conj g H).toSubgroup.index = H.toSubgroup.index := by
  rw [toSubgroup_conj, Subgroup.index_smul]

/-- Conjugation preserves the projective index of an open subgroup of `GL₂(ℤ̂)`. -/
@[simp]
theorem projectiveIndex_conj (g : GL2Zhat) (H : OpenSubgroup GL2Zhat) :
    (conj g H).toSubgroup.projectiveIndex = H.toSubgroup.projectiveIndex := by
  rw [toSubgroup_conj, Subgroup.projectiveIndex_pointwise_smul]

/-- Conjugation preserves the determinant subgroup of an open subgroup of `GL₂(ℤ̂)`. -/
@[simp]
theorem detSubgroup_conj (g : GL2Zhat) (H : OpenSubgroup GL2Zhat) :
    (conj g H).detSubgroup = H.detSubgroup := by
  ext u
  simp only [OpenSubgroup.mem_detSubgroup_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨g * x * g⁻¹, hx, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨g⁻¹ * x * g, ?_, by simp⟩
    simpa [mem_conj_iff, mul_assoc] using hx

/-- Conjugation preserves the determinant level of an open subgroup of `GL₂(ℤ̂)`. -/
@[simp]
theorem detLevel_conj (g : GL2Zhat) (H : OpenSubgroup GL2Zhat) :
    (conj g H).detLevel = H.detLevel :=
  detLevel_eq_of_detSubgroup_eq (detSubgroup_conj g H)

/-- Conjugation preserves the full-determinant property for open subgroups of `GL₂(ℤ̂)`. -/
@[simp]
theorem isFullDet_conj (g : GL2Zhat) (H : OpenSubgroup GL2Zhat) :
    (conj g H).IsFullDet ↔ H.IsFullDet := by
  simp [OpenSubgroup.IsFullDet]

/-- Conjugation preserves membership of `-1`. -/
-- Not `@[simp]`: `simp` already proves this from `mem_conj_iff` and cancellation lemmas.
theorem neg_one_mem_conj_iff (g : GL2Zhat) (H : OpenSubgroup GL2Zhat) :
    -1 ∈ conj g H ↔ -1 ∈ H := by
  simp [mem_conj_iff]

end Conjugation

section PadicProjections

/-- The image of an open subgroup `H ≤ GL₂(ℤ̂)` under the `ℓ`-adic projection is open in
`GL₂(ℤ_ℓ)`. -/
theorem _root_.OpenSubgroup.isOpen_map_proj (H : OpenSubgroup GL2Zhat) (ℓ : Nat.Primes) :
    IsOpen ((H.toSubgroup.map (proj ℓ) : Subgroup (GL (Fin 2) ℤ_[ℓ])) :
      Set (GL (Fin 2) ℤ_[ℓ])) :=
  isOpenMap_proj ℓ _ H.isOpen

/-- The `ℓ`-adic projection of an open subgroup `H ≤ GL₂(ℤ̂)`, as an open subgroup of
`GL₂(ℤ_ℓ)`. -/
noncomputable def _root_.OpenSubgroup.projOpenSubgroup (H : OpenSubgroup GL2Zhat)
    (ℓ : Nat.Primes) :
    OpenSubgroup (GL (Fin 2) ℤ_[ℓ]) where
  toSubgroup := H.toSubgroup.map (proj ℓ)
  isOpen' := H.isOpen_map_proj ℓ

@[simp]
theorem _root_.OpenSubgroup.toSubgroup_projOpenSubgroup (H : OpenSubgroup GL2Zhat)
    (ℓ : Nat.Primes) :
    (H.projOpenSubgroup ℓ).toSubgroup = H.toSubgroup.map (proj ℓ) :=
  (rfl)

@[simp]
theorem _root_.OpenSubgroup.mem_projOpenSubgroup_iff (H : OpenSubgroup GL2Zhat) (ℓ : Nat.Primes)
    (A : GL (Fin 2) ℤ_[ℓ]) :
    A ∈ H.projOpenSubgroup ℓ ↔ ∃ g ∈ H, proj ℓ g = A :=
  Iff.rfl

@[simp]
theorem _root_.OpenSubgroup.projOpenSubgroup_top (ℓ : Nat.Primes) :
    (⊤ : OpenSubgroup GL2Zhat).projOpenSubgroup ℓ = ⊤ := by
  rw [eq_top_iff]
  intro A _
  obtain ⟨g, hg⟩ := proj_surjective ℓ A
  exact ⟨g, trivial, hg⟩

private theorem exists_proj_eq_and_mem_Gamma_of_ker {ℓ : Nat.Primes} {N : ℕ+}
    {A : GL (Fin 2) ℤ_[ℓ]} (hA : A ∈ (redPadicPow (ℓ : ℕ) ((N : ℕ).factorization ℓ)).ker) :
    ∃ g ∈ Gamma N, proj ℓ g = A := by
  classical
  let g : GL2Zhat := piPadicEquiv.symm (Pi.mulSingle ℓ A)
  refine ⟨g, ?_, ?_⟩
  · rw [mem_Gamma_iff_forall_proj]
    intro q
    rw [proj_piPadicEquiv_symm]
    by_cases hq : q = ℓ
    · subst hq
      simpa using hA
    · simp [hq]
  · simp [g]

/-- The `ℓ`-adic projection of `Gamma N` is the principal congruence kernel of exponent
`v_ℓ(N)`. -/
-- Not `@[simp]`: `OpenSubgroup.toSubgroup_projOpenSubgroup` simplifies the left-hand side.
theorem _root_.OpenSubgroup.toSubgroup_projOpenSubgroup_Gamma (N : ℕ+) (ℓ : Nat.Primes) :
    ((Gamma N).projOpenSubgroup ℓ).toSubgroup =
      (redPadicPow (ℓ : ℕ) ((N : ℕ).factorization ℓ)).ker := by
  ext A
  rw [OpenSubgroup.mem_toSubgroup, OpenSubgroup.mem_projOpenSubgroup_iff, MonoidHom.mem_ker]
  exact ⟨fun ⟨g, hg, hgp⟩ ↦ hgp ▸ mem_Gamma_iff_forall_proj.mp hg ℓ,
    fun hA ↦ exists_proj_eq_and_mem_Gamma_of_ker hA⟩

/-- The `ℓ`-adic projection of `H` contains the principal congruence kernel of exponent
`v_ℓ(H.level)`. -/
theorem _root_.OpenSubgroup.ker_redPadicPow_factorization_le (H : OpenSubgroup GL2Zhat)
    (ℓ : Nat.Primes) :
    (redPadicPow (ℓ : ℕ) (H.level.factorization ℓ)).ker ≤ (H.projOpenSubgroup ℓ).toSubgroup := by
  rw [← H.coe_levelPNat, ← OpenSubgroup.toSubgroup_projOpenSubgroup_Gamma H.levelPNat ℓ,
    OpenSubgroup.toSubgroup_projOpenSubgroup, OpenSubgroup.toSubgroup_projOpenSubgroup]
  exact Subgroup.map_mono H.Gamma_level_le

/-- The local level of the `ℓ`-adic projection of `H` divides `ℓ ^ v_ℓ(H.level)`. -/
theorem _root_.OpenSubgroup.localLevel_projOpenSubgroup_dvd (H : OpenSubgroup GL2Zhat)
    (ℓ : Nat.Primes) :
    (H.projOpenSubgroup ℓ).localLevel ∣ (ℓ : ℕ) ^ H.level.factorization ℓ :=
  (H.projOpenSubgroup ℓ).ker_redPadicPow_le_iff_dvd.mp
    (H.ker_redPadicPow_factorization_le ℓ)

/-- If `ℓ` does not divide `H.level`, then the `ℓ`-adic projection of `H` is all of `GL₂(ℤ_ℓ)`. -/
theorem _root_.OpenSubgroup.projOpenSubgroup_eq_top_of_not_dvd_level (H : OpenSubgroup GL2Zhat)
    {ℓ : Nat.Primes} (hℓ : ¬ (ℓ : ℕ) ∣ H.level) : H.projOpenSubgroup ℓ = ⊤ := by
  have hfac : H.level.factorization ℓ = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hℓ
  rw [eq_top_iff]
  intro A _
  have hker : A ∈ (redPadicPow (ℓ : ℕ) (H.level.factorization ℓ)).ker := by
    rw [hfac, MonoidHom.mem_ker]
    have : Subsingleton (ZMod ((ℓ : ℕ) ^ 0)) := by
      rw [pow_zero]
      infer_instance
    ext i j
    exact Subsingleton.elim _ _
  exact H.ker_redPadicPow_factorization_le ℓ hker

end PadicProjections

end GL2Zhat

end TauCeti
