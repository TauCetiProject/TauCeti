/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.Associativity

import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.DoubleCoset.Inv
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
import TauCeti.NumberTheory.HeckeRing.StabConjugation

/-!
# Transporting Hecke multiplicities along group equivalences, inclusions and inversion

The double-coset multiplicity is unchanged when the ambient group, its three subgroups, and
the three elements are transported along an injective group homomorphism, in particular along a
group equivalence, when representatives are varied
within their double cosets (including along `HeckeCoset.map`), or when a subgroup `H'` is
intersected with an ambient subgroup `P` containing the representatives and meeting all
stabilizer cosets. Inversion `g ↦ g⁻¹`, an anti-automorphism of `G`, transports it too, with the
two factors and the outer subgroups exchanged.

## Main results

* `DoubleCoset.multiplicity_eq_natCard_image`: the multiplicity as a count of left cosets,
  independent of any choice of representatives.
* `DoubleCoset.multiplicity_map_of_injective`, `DoubleCoset.multiplicity_map_equiv`: transport of
  Shimura's multiplicity along an injective group homomorphism and along a group equivalence.
* `DoubleCoset.multiplicity_doubleCoset_congr_first` and
  `DoubleCoset.multiplicity_doubleCoset_congr_second`: invariance in the first and second inputs,
  with `HeckeCoset.multiplicity_map_rep` for chosen representatives of mapped cosets.
* `DoubleCoset.multiplicity_eq_of_inf`: equality of Shimura's multiplicities for `H = H' ⊓ P` and
  `H'` on elements of `P`.
* `DoubleCoset.multiplicity_inv`: inversion transports Shimura's multiplicity,
  `m_{H₁H₂H₃}(g, h; d) = m_{H₃H₂H₁}(h⁻¹, g⁻¹; d⁻¹)`. Both sides count left cosets of `H₂`: the
  right side those `y H₂ ⊆ H₃ h⁻¹ H₂` with `y⁻¹ d⁻¹ ∈ H₂ g⁻¹ H₁`, the left side those
  `x H₂ ⊆ H₁ g H₂` with `x⁻¹ d ∈ H₂ h H₃`, and left multiplication by `d⁻¹` matches the two.
-/

public section

open Subgroup
open scoped Pointwise

namespace DoubleCoset

variable {G K : Type*} [Group G] [Group K]

/-- **The multiplicity counts left cosets**: `m(g, h; d)` is the number of left cosets `x Γ₂`
contained in `Γ₁ g Γ₂` with `x⁻¹ d ∈ Γ₂ h Γ₃`. Unlike the definition, this involves no choice of
representatives. -/
theorem multiplicity_eq_natCard_image (Γ₁ Γ₂ Γ₃ : Subgroup G) (g h d : G) :
    multiplicity Γ₁ Γ₂ Γ₃ g h d =
      Nat.card (QuotientGroup.mk ''
        (doubleCoset g Γ₁ Γ₂ ∩ {x | x⁻¹ * d ∈ doubleCoset h Γ₂ Γ₃}) : Set (G ⧸ Γ₂)) := by
  rw [multiplicity_eq_card_filter]
  refine (isCosetSystem_out_mul Γ₁ Γ₂ g).natCard_setOf_mem
    (S := {x | x⁻¹ * d ∈ doubleCoset h Γ₂ Γ₃}) fun x hx k hk ↦ ?_
  simpa [mul_assoc] using (mul_mem_doubleCoset_iff (inv_mem hk)).mpr hx

/-- **Shimura's multiplicity is unchanged along an injective homomorphism** `φ : G →* K`, when all
of its data are transported, without any finiteness hypothesis. -/
theorem multiplicity_map_of_injective {φ : G →* K} (hφ : Function.Injective φ)
    (H₁ H₂ H₃ : Subgroup G) (g h d : G) :
    multiplicity (H₁.map φ) (H₂.map φ) (H₃.map φ) (φ g) (φ h) (φ d) =
      multiplicity H₁ H₂ H₃ g h d := by
  -- The decomposition quotients correspond through `φ`, and the one-sided count
  -- `multiplicity_eq_card_filter` is invariant under this correspondence: the chosen
  -- representative of the image class differs from the image of the chosen representative by an
  -- element `c` whose conjugate `(φ g)⁻¹ c (φ g)` lies in `φ(H₂)`.
  rw [multiplicity_eq_card_filter, multiplicity_eq_card_filter]
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv (decompQuotientEquivMapOfInjective φ hφ H₁ H₂ g)
    fun i ↦ ?_)
  set e := decompQuotientEquivMapOfInjective φ hφ H₁ H₂ g
  have hmk : (QuotientGroup.mk (Subgroup.equivMapOfInjective H₁ φ hφ i.out) :
      DecompQuotient (H₁.map φ) (H₂.map φ) (φ g)) = QuotientGroup.mk (e i).out := by
    rw [QuotientGroup.out_eq', ← decompQuotientEquivMapOfInjective_mk, QuotientGroup.out_eq']
  have hc := conj_mem_of_mk_eq (φ g) hmk
  rw [Subgroup.coe_equivMapOfInjective_apply] at hc
  -- `((e i).out * φ g)⁻¹ * φ d` is `c⁻¹ * φ ((i.out * g)⁻¹ * d)` with `c ∈ φ(H₂)`
  have hkey : (((e i).out : K) * φ g)⁻¹ * φ d =
      ((φ g)⁻¹ * ((φ (i.out : G))⁻¹ * (e i).out) * φ g)⁻¹ * φ (((i.out : G) * g)⁻¹ * d) := by
    simp only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
  simp only [Set.mem_ofPred_eq]
  rw [hkey, mul_mem_doubleCoset_iff ((H₂.map φ).inv_mem hc), coe_map, coe_map,
    mem_doubleCoset_image_iff hφ]

/-- Shimura's multiplicity is unchanged when all of its data are transported along a group
equivalence: the case of an isomorphism of `DoubleCoset.multiplicity_map_of_injective`. -/
@[simp] theorem multiplicity_map_equiv (e : G ≃* K) (H₁ H₂ H₃ : Subgroup G) (g h d : G) :
    multiplicity (H₁.map (e : G →* K)) (H₂.map (e : G →* K)) (H₃.map (e : G →* K))
        (e g) (e h) (e d) =
      multiplicity H₁ H₂ H₃ g h d :=
  multiplicity_map_of_injective (φ := (e : G →* K)) e.injective H₁ H₂ H₃ g h d

/-- Shimura's multiplicity depends on its second input only through its double coset, without
any finiteness or Hecke-triple hypothesis. -/
theorem multiplicity_doubleCoset_congr_second (H₁ H₂ H₃ : Subgroup G)
    (g : G) {h h' : G} (d : G) (hh : h' ∈ doubleCoset h H₂ H₃) :
    multiplicity H₁ H₂ H₃ g h' d = multiplicity H₁ H₂ H₃ g h d := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_doubleCoset.mp hh
  let aN : Subgroup.normalizer (H₂ : Set G) := ⟨a, Subgroup.le_normalizer ha⟩
  let eh := decompQuotientEquivMulLeftRight H₂ H₃ h aN (Subgroup.le_normalizer hb)
  let epairs := Equiv.prodCongr (Equiv.refl (DecompQuotient H₁ H₂ g))
    (eh.trans (MulAction.toPerm (⟨a, ha⟩ : H₂)))
  rw [multiplicity_def, multiplicity_def]
  refine Nat.card_congr (Equiv.subtypeEquiv epairs fun p ↦ ?_)
  obtain ⟨i, j⟩ := p
  simp only [Set.mem_ofPred_eq]
  let q := (⟨a, ha⟩ : H₂) • eh j
  have hq : (QuotientGroup.mk q.out : DecompQuotient H₂ H₃ h) =
      QuotientGroup.mk (j.out * (⟨a, ha⟩ : H₂)) := by
    calc
      _ = q := QuotientGroup.out_eq' q
      _ = (⟨a, ha⟩ : H₂) • eh j := rfl
      _ = (⟨a, ha⟩ : H₂) • eh (QuotientGroup.mk j.out) :=
        congrArg (fun x ↦ (⟨a, ha⟩ : H₂) • eh x) (QuotientGroup.out_eq' j).symm
      _ = (⟨a, ha⟩ : H₂) • QuotientGroup.mk
          ((H₂.normalizerMonoidHom aN).symm j.out) := by
        rw [decompQuotientEquivMulLeftRight_mk]
      _ = _ := by
        rw [MulAction.Quotient.smul_mk, smul_eq_mul]
        apply congrArg QuotientGroup.mk
        ext
        dsimp only [aN]
        simp [Subgroup.normalizerMonoidHom, HSMul.hSMul, mul_assoc]
  have hqmem := conj_mem_of_mk_eq h hq
  have hprod :
      ((i.out : G) * g * ((j.out : G) * (a * h * b)) : G ⧸ H₃) =
        ((i.out : G) * g * ((q.out : G) * h) : G ⧸ H₃) := by
    rw [QuotientGroup.eq]
    have hm := H₃.mul_mem (H₃.inv_mem hb) (H₃.inv_mem hqmem)
    simpa [mul_inv_rev, mul_assoc] using hm
  -- As above, expose only the product equivalence and name its transported component `q`.
  dsimp only [epairs, Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.trans_apply,
    MulAction.toPerm_apply]
  change
    (((i.out : G) * g * ((j.out : G) * (a * h * b)) : G ⧸ H₃) = (d : G ⧸ H₃)) ↔
      (((i.out : G) * g * ((q.out : G) * h) : G ⧸ H₃) = (d : G ⧸ H₃))
  rw [hprod]

/-- Shimura's multiplicity depends on its first input only through its double coset, without
any finiteness or Hecke-triple hypothesis. -/
theorem multiplicity_doubleCoset_congr_first (H₁ H₂ H₃ : Subgroup G)
    {g g' : G} (h d : G) (hg : g' ∈ doubleCoset g H₁ H₂) :
    multiplicity H₁ H₂ H₃ g' h d = multiplicity H₁ H₂ H₃ g h d := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_doubleCoset.mp hg
  let aN : Subgroup.normalizer (H₁ : Set G) := ⟨a, Subgroup.le_normalizer ha⟩
  let e₀ := decompQuotientEquivMulLeftRight H₁ H₂ g aN (Subgroup.le_normalizer hb)
  let eg := e₀.trans (MulAction.toPerm (⟨a, ha⟩ : H₁))
  have heg (i : DecompQuotient H₁ H₂ (a * g * b)) :
      (QuotientGroup.mk (eg i).out : DecompQuotient H₁ H₂ g) =
        QuotientGroup.mk (i.out * (⟨a, ha⟩ : H₁)) := by
    calc (QuotientGroup.mk (eg i).out : DecompQuotient H₁ H₂ g)
      _ = (⟨a, ha⟩ : H₁) • e₀ (QuotientGroup.mk i.out) :=
        (QuotientGroup.out_eq' (eg i)).trans (congrArg eg (QuotientGroup.out_eq' i).symm)
      _ = QuotientGroup.mk (i.out * (⟨a, ha⟩ : H₁)) := by
        rw [decompQuotientEquivMulLeftRight_mk, MulAction.Quotient.smul_mk, smul_eq_mul]
        exact congrArg QuotientGroup.mk (Subtype.ext (by
          simp [aN, Subgroup.normalizerMonoidHom_apply_symm_apply_coe, mul_assoc]))
  let c : DecompQuotient H₁ H₂ (a * g * b) → H₂ := fun i ↦
    ⟨g⁻¹ * (((eg i).out : G)⁻¹ * ((i.out : G) * a)) * g * b,
      H₂.mul_mem (conj_mem_of_mk_eq g (heg i)) hb⟩
  let epairs : DecompQuotient H₁ H₂ (a * g * b) × DecompQuotient H₂ H₃ h ≃
      DecompQuotient H₁ H₂ g × DecompQuotient H₂ H₃ h :=
    Equiv.prodShear eg fun i ↦ MulAction.toPerm (c i)
  rw [multiplicity_def, multiplicity_def]
  refine Nat.card_congr (Equiv.subtypeEquiv epairs fun ⟨i, j⟩ ↦ ?_)
  let q := c i • j
  have hprod : ((i.out : G) * (a * g * b) * ((j.out : G) * h) : G ⧸ H₃) =
      (((eg i).out : G) * g * ((q.out : G) * h) : G ⧸ H₃) := by
    rw [QuotientGroup.eq]
    have hm := H₃.inv_mem (conj_mem_of_mk_eq h (QuotientGroup.mk_out_smul (c i) j))
    dsimp only [q, c, Subtype.coe_mk] at hm ⊢
    simpa only [Subgroup.coe_mul, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using hm
  -- As above, expose only the shear equivalence so its second component is the named quotient `q`.
  dsimp only [epairs, Equiv.prodShear_apply, MulAction.toPerm_apply]
  change (((i.out : G) * (a * g * b) * ((j.out : G) * h) : G ⧸ H₃) = (d : G ⧸ H₃)) ↔
    ((((eg i).out : G) * g * ((q.out : G) * h) : G ⧸ H₃) = (d : G ⧸ H₃))
  rw [hprod]

/-- When `H = H' ⊓ P` and `H` meets all relevant stabilizer cosets in `H'`, Shimura's multiplicity
for `H'` agrees with that for `H` on elements `g, h, d ∈ P`. -/
theorem multiplicity_eq_of_inf {H H' P : Subgroup G} (hHP : H = H' ⊓ P) {g h d : G}
    (hgP : g ∈ P) (hhP : h ∈ P) (hdP : d ∈ P)
    (hstab_g : ∀ u ∈ H', ∃ x ∈ H, x⁻¹ * u ∈ ConjAct.toConjAct g • H')
    (hstab_h : ∀ u ∈ H', ∃ x ∈ H, x⁻¹ * u ∈ ConjAct.toConjAct h • H') :
    multiplicity H' H' H' g h d = multiplicity H H H g h d := by
  have hmem_iff (w : G) : w ∈ H ↔ w ∈ H' ∧ w ∈ P := by rw [hHP, Subgroup.mem_inf]
  have hle : H ≤ H' := hHP ▸ inf_le_left
  have hleP : H ≤ P := hHP ▸ inf_le_right
  let eg := decompQuotientEquivOfInf hHP hgP hstab_g
  let eh := decompQuotientEquivOfInf hHP hhP hstab_h
  have heg (i : DecompQuotient H H g) :
      (QuotientGroup.mk (eg i).out : DecompQuotient H' H' g) =
        QuotientGroup.mk (Subgroup.inclusion hle i.out) := by
    rw [QuotientGroup.out_eq', ← QuotientGroup.out_eq' i, decompQuotientEquivOfInf_mk]
    simp only [QuotientGroup.out_eq']
  let c : DecompQuotient H H g → H' := fun i ↦
    ⟨g⁻¹ * (((eg i).out : G)⁻¹ * (i.out : G)) * g, conj_mem_of_mk_eq g (heg i)⟩
  -- Passing from `(i.out : G) * g` to `((eg i).out : G) * g` introduces the factor `c i ∈ H'`,
  -- which is absorbed by shearing the second quotient `DecompQuotient H' H' h`.
  let epairs : DecompQuotient H H g × DecompQuotient H H h ≃
      DecompQuotient H' H' g × DecompQuotient H' H' h :=
    (Equiv.prodShear (Equiv.refl _) fun i ↦ eh.trans (MulAction.toPerm (c i))).trans
      (Equiv.prodCongr eg (Equiv.refl _))
  symm
  rw [multiplicity_def, multiplicity_def]
  refine Nat.card_congr (Equiv.subtypeEquiv epairs fun ⟨i, j⟩ ↦ ?_)
  set q : DecompQuotient H' H' h := c i • eh j with hq_def
  have hq : (QuotientGroup.mk q.out : DecompQuotient H' H' h) =
      QuotientGroup.mk (c i * Subgroup.inclusion hle j.out) := by
    conv_lhs => rw [QuotientGroup.out_eq', hq_def, ← QuotientGroup.out_eq' j]
    rw [decompQuotientEquivOfInf_mk, MulAction.Quotient.smul_mk, smul_eq_mul]
  have hprodH' : (((eg i).out : G) * g * ((q.out : G) * h) : G ⧸ H') =
      ((i.out : G) * g * ((j.out : G) * h) : G ⧸ H') :=
    QuotientGroup.eq.mpr (by
      convert conj_mem_of_mk_eq h hq using 1
      simp only [c, Subgroup.coe_mul, Subgroup.coe_inclusion]; group)
  have hzP : ((i.out : G) * g * ((j.out : G) * h))⁻¹ * d ∈ P :=
    P.mul_mem (P.inv_mem (P.mul_mem (P.mul_mem (hleP i.out.property) hgP)
      (P.mul_mem (hleP j.out.property) hhP))) hdP
  -- Unfold only the pair equivalence `epairs` so its second component is the named quotient `q`
  -- without unfolding `eg` or `q`, and expose the defining fibre equations.
  dsimp only [epairs, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.prodShear_apply,
    Equiv.refl_apply, MulAction.toPerm_apply]
  change (((i.out : G) * g * ((j.out : G) * h) : G ⧸ H) = (d : G ⧸ H)) ↔
    ((((eg i).out : G) * g * ((q.out : G) * h) : G ⧸ H') = (d : G ⧸ H'))
  rw [hprodH', QuotientGroup.eq, QuotientGroup.eq, hmem_iff]
  exact and_iff_left hzP

/-- **Inversion transports Shimura's multiplicity**, exchanging the two factors and the outer
subgroups: `m_{Γ₃Γ₂Γ₁}(h⁻¹, g⁻¹; d⁻¹) = m_{Γ₁Γ₂Γ₃}(g, h; d)`. No finiteness hypothesis is needed:
the two count sets are matched by an explicit bijection. -/
theorem multiplicity_inv (Γ₁ Γ₂ Γ₃ : Subgroup G) (g h d : G) :
    multiplicity Γ₃ Γ₂ Γ₁ h⁻¹ g⁻¹ d⁻¹ = multiplicity Γ₁ Γ₂ Γ₃ g h d := by
  -- Both multiplicities count left cosets of `Γ₂`, in `Γ₁gΓ₂ ∩ S` and `Γ₃h⁻¹Γ₂ ∩ T`.
  set S : Set G := {x | x⁻¹ * d ∈ doubleCoset h (Γ₂ : Set G) Γ₃}
  set T : Set G := {y | y⁻¹ * d⁻¹ ∈ doubleCoset g⁻¹ (Γ₂ : Set G) Γ₁}
  have hS : ∀ x ∈ S, ∀ k ∈ Γ₂, x * k ∈ S := fun x hx k hk ↦ by
    simpa [S, mul_assoc] using (mul_mem_doubleCoset_iff (inv_mem hk)).mpr hx
  have hT : ∀ y ∈ T, ∀ k ∈ Γ₂, y * k ∈ T := fun y hy k hk ↦ by
    simpa [T, mul_assoc] using (mul_mem_doubleCoset_iff (inv_mem hk)).mpr hy
  -- left multiplication by `d⁻¹` carries the first set onto the second
  have hset : (d⁻¹ * ·) '' (doubleCoset g (Γ₁ : Set G) Γ₂ ∩ S) =
      doubleCoset h⁻¹ (Γ₃ : Set G) Γ₂ ∩ T := by
    rw [Set.image_mul_left, inv_inv]
    ext y
    simp only [Set.mem_preimage, Set.mem_inter_iff, S, T, Set.mem_ofPred_eq, mul_inv_rev,
      inv_mul_cancel_right]
    rw [← inv_mem_doubleCoset_inv_iff (x := d * y), mul_inv_rev, and_comm,
      ← inv_mem_doubleCoset_inv_iff (g := h⁻¹) (x := y), inv_inv]
  have hcard := Nat.card_image_of_injective (MulAction.injective d⁻¹ : Function.Injective
    fun q : G ⧸ Γ₂ ↦ d⁻¹ • q) (QuotientGroup.mk '' (doubleCoset g (Γ₁ : Set G) Γ₂ ∩ S))
  simp only [Set.image_image, MulAction.Quotient.smul_mk, smul_eq_mul] at hcard
  rw [← Set.image_image QuotientGroup.mk (d⁻¹ * ·), hset] at hcard
  rw [multiplicity_eq_card_filter, multiplicity_eq_card_filter]
  exact ((isCosetSystem_out_mul Γ₃ Γ₂ h⁻¹).natCard_setOf_mem hT).trans <| hcard.trans
    ((isCosetSystem_out_mul Γ₁ Γ₂ g).natCard_setOf_mem hS).symm

end DoubleCoset

namespace HeckeCoset

/-- Replacing the chosen representatives of mapped Hecke cosets by the source representatives
leaves Shimura's `(H₁', H₂', H₃')`-multiplicity unchanged. -/
theorem multiplicity_map_rep {G : Type*} [Group G] {Δ₁ Δ₂ : Submonoid G}
    {H₁ H₂ H₃ H₁' H₂' H₃' : Subgroup G}
    (hΔ : Δ₁ ≤ Δ₂) (h₁ : H₁ ≤ H₁') (h₂ : H₂ ≤ H₂') (h₃ : H₃ ≤ H₃')
    (D₁ : HeckeCoset Δ₁ H₁ H₂) (D₂ : HeckeCoset Δ₁ H₂ H₃) (D : HeckeCoset Δ₁ H₁ H₃) :
    DoubleCoset.multiplicity H₁' H₂' H₃' ((D₁.map hΔ h₁ h₂).rep : G) ((D₂.map hΔ h₂ h₃).rep : G)
        ((D.map hΔ h₁ h₃).rep : G) =
      DoubleCoset.multiplicity H₁' H₂' H₃' (D₁.rep : G) (D₂.rep : G) (D.rep : G) := by
  rw [DoubleCoset.multiplicity_doubleCoset_congr_first H₁' H₂' H₃' _ _
        (rep_map_mem_doubleCoset hΔ h₁ h₂ D₁),
    DoubleCoset.multiplicity_doubleCoset_congr_second H₁' H₂' H₃' _ _
        (rep_map_mem_doubleCoset hΔ h₂ h₃ D₂),
    DoubleCoset.multiplicity_doubleCoset_congr _ _ (rep_map_mem_doubleCoset hΔ h₁ h₃ D)]

end HeckeCoset

end
