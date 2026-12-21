/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.EvenOddCocycles
public import TauCeti.RingTheory.FittingIdeal.TriangleCost
import TauCeti.RingTheory.Length

/-!
# Triangle costs for cocycles of Tate twists

Let `E` be a CM field inside a field `Ω` containing all `ℓ`-power roots of unity, `G_E = Gal(Ω/E)`,
`c` an involution of `Ω` restricting to the complex conjugation of `E`, and `O` a `ℤ_ℓ`-algebra.
Write `g^c` for the conjugation `(complexConj E).toRingEquiv.algAutCongr c hc g`. This file derives
`Submodule.HasTriangleCost` for submodules of Tate-twist cocycles
`z : G_E → (O/ℓ^ν)(−e)` from the even/odd cocycle decomposition of
`TauCeti.NumberTheory.GaloisRepresentation.Selmer.EvenOddCocycles`:

* `TauCeti.GaloisRep.apply_inv_algAutCongr_eq_neg_of_tateTwistChar_smul_eq`: if `g ∈ G_E` acts
  trivially on `(O/ℓ^ν)(−e)` through `tateTwistChar ℓ E Ω O e`, then every Tate-twist cocycle `z`
  satisfies `z ((g^c)⁻¹) = -z (g^c)`.
* `TauCeti.GaloisRep.length_quotient_torsionBy_le_length_oddCocycles`: for `e ≠ 0`, a submodule
  `S` of Tate-twist cocycles unramified outside `ℓ` and vanishing on `cyclotomicKerAbove ℓ E Ω`,
  whose values at `g₀` are killed by `cyc(g₀)^{-e} - 1` and whose even parts vanish on `φ j`
  (`j ∈ I`), has length modulo `C`-torsion at most `Module.length O (oddCocycles ℓ hc O e ν)`
  whenever `4 * (cyc(g₀)^{-e} - 1) ∣ C`, `s ∪ {g₀}` detects unramified-outside-`ℓ` cocycles, and
  every `x ∈ s` is read on even cocycles via `2 • w x = w (φ j)` for some `j ∈ I`.
* `TauCeti.GaloisRep.hasTriangleCost_tateTwist`: under the tame unramifiedness, even-cocycle
  triangle step, and test-point hypotheses, a submodule `Z` of Tate-twist cocycles unramified
  outside `ℓ` and `S_places ∪ conj S_places` satisfies
  `Z.HasTriangleCost τ (fun j ↦ (τ j)^c⁻¹) φ (fun j ↦ (φ j)^c⁻¹) I C b` for any `b` bounding the
  local loss above `ℓ` plus `Module.length O (oddCocycles ℓ hc O e ν)`.

## Provenance

Adapted from `New.Selmer.apply_withConjInv_false_eq_neg`,
`New.Selmer.relLength_torsionBy_le_length_shaOdd`, and `New.Selmer.hasTriangleCost_tateTwist` in
`grh/src/New/Congruences/FirstOrder/TateTwistCocycles.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). Adapted to Tau Ceti's `Submodule.HasTriangleCost`,
`evenCocycles`, `oddCocycles`, and `tateTwistChar`, with the divisibility hypothesis generalized
from `4 * d ^ 2 ∣ ℓ ^ h` to `4 * d ∣ C` over any `ℤ_ℓ`-algebra `O`.
-/

public section

noncomputable section

open IsDedekindDomain Module NumberField NumberField.IsCMField

namespace TauCeti.GaloisRep

section TateTriangleCost

variable {ℓ : ℕ} [Fact ℓ.Prime] {E Ω : Type*} [Field E] [NumberField E] [IsCMField E]
  [Field Ω] [Algebra E Ω] [∀ i, HasEnoughRootsOfUnity Ω (ℓ ^ i)]
  {c : Ω ≃+* Ω} (hc : ∀ x, c (algebraMap E Ω x) = algebraMap E Ω (complexConj E x))
  {O : Type*} [CommRing O] [Algebra ℤ_[ℓ] O] {e ν : ℕ}

/-- If `g ∈ Gal(Ω/E)` acts trivially on `O ⧸ (ℓ ^ ν)` through `tateTwistChar ℓ E Ω O e`, then
every Tate-twist cocycle `z` satisfies `z ((g^c)⁻¹) = -z (g^c)`. -/
theorem apply_inv_algAutCongr_eq_neg_of_tateTwistChar_smul_eq
    {z : (Ω ≃ₐ[E] Ω) → O ⧸ Ideal.span {(ℓ : O) ^ ν}}
    (h_coc : ∀ g h, z (g * h) = z g + tateTwistChar ℓ E Ω O e g • z h)
    {g : Ω ≃ₐ[E] Ω} (hg : ∀ x : O ⧸ Ideal.span {(ℓ : O) ^ ν}, tateTwistChar ℓ E Ω O e g • x = x) :
    z ((complexConj E).toRingEquiv.algAutCongr c hc g)⁻¹ =
      -z ((complexConj E).toRingEquiv.algAutCongr c hc g) := by
  let g' : Ω ≃ₐ[E] Ω := (complexConj E).toRingEquiv.algAutCongr c hc g
  have h1 : z 1 = 0 := by
    have h := h_coc 1 1
    rw [mul_one, map_one, one_smul] at h
    exact left_eq_add.mp h
  have hg' : tateTwistChar ℓ E Ω O e g' • z g'⁻¹ = z g'⁻¹ := by
    rw [tateTwistChar_algAutCongr hc e g]
    exact hg (z g'⁻¹)
  have hmul := h_coc g' g'⁻¹
  rw [mul_inv_cancel, h1, hg'] at hmul
  exact eq_neg_of_add_eq_zero_right hmul.symm

/-- **Length bound modulo `C`-torsion by odd cocycles.** For `e ≠ 0`, let `S` be a submodule of
Tate-twist cocycles unramified outside `ℓ` and vanishing on `cyclotomicKerAbove ℓ E Ω`, whose
values at `g₀` are killed by `d = cyc(g₀)^{-e} - 1` and whose even parts vanish on `φ j`
(`j ∈ I`). If `s ∪ {g₀}` detects unramified-outside-`ℓ` cocycles, every `x ∈ s` is read on even
cocycles by `2 • w x = w (φ j)` for some `j ∈ I`, and `4 * d ∣ C`, then
`Module.length O (S ⧸ Submodule.torsionBy O S C) ≤ Module.length O (oddCocycles ℓ hc O e ν)`. -/
theorem length_quotient_torsionBy_le_length_oddCocycles (hcc : ∀ x, c (c x) = x)
    {J : Type*} {I : Finset J}
    {φ : J → (Ω ≃ₐ[E] Ω)} {g₀ : Ω ≃ₐ[E] Ω} {s : Set (Ω ≃ₐ[E] Ω)} {C : O}
    (he : e ≠ 0)
    {S : Submodule O ((Ω ≃ₐ[E] Ω) → O ⧸ Ideal.span {(ℓ : O) ^ ν})}
    (hS_sel : S ≤ cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν}) (tateTwistChar ℓ E Ω O e)
      (inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ ∪ cyclotomicKerAbove ℓ E Ω) ∅)
    (hS_g₀ : ∀ z ∈ S, (tateTwistChar ℓ E Ω O e g₀ - 1) • z g₀ = 0)
    (hS_φ : ∀ z ∈ S, ∀ j ∈ I,
      (z + z ∘ (complexConj E).toRingEquiv.algAutCongr c hc) (φ j) = 0)
    (h_detect : ∀ z ∈ cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν})
      (tateTwistChar ℓ E Ω O e) (inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ) ∅,
      z g₀ = 0 → (∀ x ∈ s, z x = 0) → z = 0)
    (h_read : ∀ x ∈ s, ∃ j ∈ I, ∀ w ∈ evenCocycles ℓ hc O e ν ∅, 2 • w x = w (φ j))
    (h_dvd : 4 * (tateTwistChar ℓ E Ω O e g₀ - 1) ∣ C) :
    Module.length O (S ⧸ Submodule.torsionBy O S C) ≤
      Module.length O (oddCocycles ℓ hc O e ν) := by
  let conj : (Ω ≃ₐ[E] Ω) → (Ω ≃ₐ[E] Ω) := (complexConj E).toRingEquiv.algAutCongr c hc
  -- Map `S` into `oddCocycles` by taking the odd part `z ↦ z - z ∘ conj`.
  let f : S →ₗ[O] oddCocycles ℓ hc O e ν :=
    { toFun := fun z ↦ ⟨z.val - z.val ∘ conj,
        sub_comp_algAutCongr_mem_oddCocycles hc hcc he (hS_sel z.property)⟩
      map_add' := fun x y ↦ by ext g; simp [sub_add_sub_comm]
      map_smul' := fun r x ↦ by ext g; simp [smul_sub] }
  -- Every `z ∈ ker f` is even, so `4 * (tateTwistChar g₀ - 1)` kills `z` by detection.
  have hker : LinearMap.ker f ≤ Submodule.torsionBy O S C := by
    intro z hz
    rw [Submodule.mem_torsionBy_iff]
    have hconj : z.val ∘ conj = z.val := (sub_eq_zero.1 (congrArg Subtype.val hz)).symm
    have heven : z.val + z.val ∘ conj ∈ evenCocycles ℓ hc O e ν ∅ := by
      have hsel : z.val ∈ cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν})
          (tateTwistChar ℓ E Ω O e)
          (inertiaAbove E Ω ({v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ ∅ ∪
            HeightOneSpectrum.conjPlace '' ∅)ᶜ ∪ cyclotomicKerAbove ℓ E Ω) ∅ := by
        simpa only [Set.union_empty, Set.image_empty] using hS_sel z.property
      exact add_comp_algAutCongr_mem_evenCocycles hc hcc hsel
    let d : O := tateTwistChar ℓ E Ω O e g₀ - 1
    have h4 (x : Ω ≃ₐ[E] Ω) (hx : x ∈ s) : ((4 : O) • z.val) x = 0 := by
      obtain ⟨j, hjI, hread⟩ := h_read x hx
      calc ((4 : O) • z.val) x
        _ = 2 • (z.val + z.val ∘ conj) x := by
            rw [hconj, Pi.smul_apply, Pi.add_apply]
            module
        _ = (z.val + z.val ∘ conj) (φ j) := hread _ heven
        _ = 0 := hS_φ z.val z.property j hjI
    have hkill : (4 * d) • z.val = 0 := by
      have hmem : (4 * d) • z.val ∈ cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν})
          (tateTwistChar ℓ E Ω O e) (inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ) ∅ :=
        cocycleSelmerModule_anti Set.subset_union_left le_rfl
          (hS_sel (S.smul_mem (4 * d) z.property))
      refine h_detect _ hmem ?_ fun x hx ↦ ?_
      · rw [Pi.smul_apply, mul_smul, hS_g₀ z.val z.property, smul_zero]
      · rw [mul_comm, mul_smul, Pi.smul_apply, h4 x hx, smul_zero]
    obtain ⟨a, ha⟩ := h_dvd
    ext g
    rw [Submodule.coe_smul, Submodule.coe_zero, ha, mul_comm (4 * d), mul_smul, hkill, smul_zero]
  -- Pass from `S ⧸ torsionBy O S C` through `S ⧸ ker f ≃ₗ range f ≤ oddCocycles`.
  have hq : Module.length O (S ⧸ Submodule.torsionBy O S C) ≤
      Module.length O (S ⧸ LinearMap.ker f) :=
    Module.length_le_of_surjective (Submodule.factor hker) (Submodule.factor_surjective hker)
  calc Module.length O (S ⧸ Submodule.torsionBy O S C)
    _ ≤ Module.length O (S ⧸ LinearMap.ker f) := hq
    _ = Module.length O (LinearMap.range f) := f.quotKerEquivRange.length_eq
    _ ≤ Module.length O (oddCocycles ℓ hc O e ν) :=
        Module.length_le_of_injective (Submodule.subtype _) Subtype.val_injective

/-- **Triangle cost for Tate-twist cocycles.** Let `Z` be a submodule of Tate-twist cocycles
`Gal(Ω/E) → (O/ℓ^ν)(−e)` unramified outside `ℓ` and `S_places ∪ conj S_places`, and let
`τ, φ : J → Gal(Ω/E)` act trivially on `O ⧸ (ℓ ^ ν)` through `tateTwistChar ℓ E Ω O e`. Under:
* tame unramifiedness (vanishing at all `τ j` and `(τ j)^c⁻¹` forces unramifiedness outside `ℓ`),
* the even-cocycle triangle step (for `j ∈ I`, an even cocycle vanishing at earlier `τ i` and
  earlier `φ i` with `i ∈ I` has its value at `τ j` killed by `C`),
* for `e ≠ 0`, action at `g₀`, detection on `s ∪ {g₀}`, even-cocycle reading `2 • w x = w (φ j)`
  on `s`, and `4 * (cyc(g₀)^{-e} - 1) ∣ C`, and
* the length bound `length (Z / Z₀) + length (oddCocycles) ≤ b`,

`Z` has triangle cost `(I, C, b)` for `τ`, `τ' j = (τ j)^c⁻¹`, `φ`, `φ' j = (φ j)^c⁻¹`. -/
theorem hasTriangleCost_tateTwist (hcc : ∀ x, c (c x) = x) {J : Type*} [LinearOrder J]
    {S_places : Set (HeightOneSpectrum (𝓞 E))}
    {τ φ : J → (Ω ≃ₐ[E] Ω)} {I : Finset J} {g₀ : Ω ≃ₐ[E] Ω} {s : Set (Ω ≃ₐ[E] Ω)}
    {C : O} {b : ℕ∞}
    {Z : Submodule O ((Ω ≃ₐ[E] Ω) → O ⧸ Ideal.span {(ℓ : O) ^ ν})}
    (hZ_sel : Z ≤ cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν}) (tateTwistChar ℓ E Ω O e)
      (inertiaAbove E Ω ({v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ S_places ∪
        HeightOneSpectrum.conjPlace '' S_places)ᶜ) ∅)
    (hτ_act : ∀ (j : J) (x : O ⧸ Ideal.span {(ℓ : O) ^ ν}),
      tateTwistChar ℓ E Ω O e (τ j) • x = x)
    (hφ_act : ∀ (j : J) (x : O ⧸ Ideal.span {(ℓ : O) ^ ν}),
      tateTwistChar ℓ E Ω O e (φ j) • x = x)
    (h_tame : ∀ z ∈ Z, (∀ j, z (τ j) = 0 ∧
      z ((complexConj E).toRingEquiv.algAutCongr c hc (τ j))⁻¹ = 0) →
      ∀ g ∈ inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ, z g = 0)
    (h_step : ∀ j ∈ I, ∀ w ∈ evenCocycles ℓ hc O e ν S_places,
      (∀ i < j, w (τ i) = 0) → (∀ i ∈ I, i < j → w (φ i) = 0) → C • w (τ j) = 0)
    (h_zero_I : e = 0 → I = ∅)
    (hZ_g₀ : e ≠ 0 → ∀ z ∈ Z,
      z ∈ cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν}) (tateTwistChar ℓ E Ω O e)
        (inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ) ∅ →
      (tateTwistChar ℓ E Ω O e g₀ - 1) • z g₀ = 0)
    (h_detect : e ≠ 0 → ∀ z ∈ cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν})
      (tateTwistChar ℓ E Ω O e) (inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ) ∅,
      z g₀ = 0 → (∀ x ∈ s, z x = 0) → z = 0)
    (h_read : e ≠ 0 → ∀ x ∈ s, ∃ j ∈ I, ∀ w ∈ evenCocycles ℓ hc O e ν ∅, 2 • w x = w (φ j))
    (h_dvd : e ≠ 0 → 4 * (tateTwistChar ℓ E Ω O e g₀ - 1) ∣ C)
    (h_bound :
      let A_loc : Set (Ω ≃ₐ[E] Ω) :=
        if e = 0 then inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal} else cyclotomicKerAbove ℓ E Ω
      Module.length O (Z ⧸ (Submodule.pi A_loc fun _ ↦ ⊥).comap Z.subtype) +
        Module.length O (oddCocycles ℓ hc O e ν) ≤ b) :
    Z.HasTriangleCost τ (fun j ↦ ((complexConj E).toRingEquiv.algAutCongr c hc (τ j))⁻¹)
      φ (fun j ↦ ((complexConj E).toRingEquiv.algAutCongr c hc (φ j))⁻¹) I C b := by
  let conj : (Ω ≃ₐ[E] Ω) → (Ω ≃ₐ[E] Ω) := (complexConj E).toRingEquiv.algAutCongr c hc
  let A_loc : Set (Ω ≃ₐ[E] Ω) :=
    if e = 0 then inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal} else cyclotomicKerAbove ℓ E Ω
  have hcoc {z} (hz : z ∈ Z) :
      ∀ g h, z (g * h) = z g + tateTwistChar ℓ E Ω O e g • z h :=
    (mem_cocycleSelmerModule_iff.1 (hZ_sel hz)).right.left
  have hτ_inv {z} (hz : z ∈ Z) (j : J) : z (conj (τ j))⁻¹ = -z (conj (τ j)) :=
    apply_inv_algAutCongr_eq_neg_of_tateTwistChar_smul_eq hc (hcoc hz) (hτ_act j)
  have hφ_inv {z} (hz : z ∈ Z) (j : J) : z (conj (φ j))⁻¹ = -z (conj (φ j)) :=
    apply_inv_algAutCongr_eq_neg_of_tateTwistChar_smul_eq hc (hcoc hz) (hφ_act j)
  rw [Submodule.hasTriangleCost_iff]
  refine ⟨A_loc, fun j hjI z ⟨hzZ, hzA⟩ hτ_prev hφ_prev ↦ ?_,
    fun Z₁ hZ₁ hZ₁_τ hZ₁_φ ↦ (add_le_add le_rfl ?_).trans h_bound⟩
  -- Part 1: the triangle step at `j ∈ I` follows from `h_step` on the even part `z + z ∘ conj`.
  · have he : e ≠ 0 := fun he0 ↦ by simp [h_zero_I he0] at hjI
    have hz_sel : z ∈ cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν})
        (tateTwistChar ℓ E Ω O e)
        (inertiaAbove E Ω ({v | (ℓ : 𝓞 E) ∈ v.asIdeal} ∪ S_places ∪
          HeightOneSpectrum.conjPlace '' S_places)ᶜ ∪ cyclotomicKerAbove ℓ E Ω) ∅ := by
      obtain ⟨hlc, hc', hI, -⟩ := mem_cocycleSelmerModule_iff.1 (hZ_sel hzZ)
      refine mem_cocycleSelmerModule_iff.2 ⟨hlc, hc', ?_, by simp⟩
      rintro g (hg | hg)
      · exact hI g hg
      · exact hzA g (by simpa [A_loc, he] using hg)
    have heven := add_comp_algAutCongr_mem_evenCocycles hc hcc hz_sel
    have hτ_p : ∀ i < j, (z + z ∘ conj) (τ i) = 0 := fun i hij ↦ by
      have h := hτ_prev i hij
      rw [hτ_inv hzZ i] at h
      exact add_eq_zero_iff_eq_neg.2 h
    have hφ_p : ∀ i ∈ I, i < j → (z + z ∘ conj) (φ i) = 0 := fun i hiI hij ↦ by
      have h := hφ_prev i hiI hij
      rw [hφ_inv hzZ i] at h
      exact add_eq_zero_iff_eq_neg.2 h
    have hC := h_step j hjI _ heven hτ_p hφ_p
    rw [hτ_inv hzZ j, smul_neg, ← add_eq_zero_iff_eq_neg, ← smul_add]
    exact hC
  -- Part 2: bound `length (Z₁ ⧸ torsionBy O Z₁ C)` by `length (oddCocycles)` (`e = 0` / `e ≠ 0`).
  · have hZ₁_unr {z} (hz : z ∈ Z₁) :
        z ∈ cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν}) (tateTwistChar ℓ E Ω O e)
          (inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ) ∅ := by
      obtain ⟨hlc, hc', -, -⟩ := mem_cocycleSelmerModule_iff.1 (hZ_sel (hZ₁ hz).left)
      exact mem_cocycleSelmerModule_iff.2 ⟨hlc, hc', h_tame z (hZ₁ hz).left (hZ₁_τ z hz), by simp⟩
    by_cases he : e = 0
    · subst he
      have hle : Z₁ ≤ oddCocycles ℓ hc O 0 ν := by
        intro z hz
        obtain ⟨hlc, hc', hI, -⟩ := mem_cocycleSelmerModule_iff.1 (hZ₁_unr hz)
        refine (mem_oddCocycles_zero_iff hc).2 ⟨hlc, fun g h ↦ by
          simpa only [tateTwistChar_apply, pow_zero, Units.val_one, map_one, one_smul] using
            hc' g h, fun g hg ↦ ?_⟩
        rw [← Set.compl_union_self {v : HeightOneSpectrum (𝓞 E) | (ℓ : 𝓞 E) ∈ v.asIdeal},
          inertiaAbove_union] at hg
        rcases hg with hg | hg
        · exact hI g hg
        · exact (hZ₁ hz).right g (by simpa [A_loc] using hg)
      exact (Module.length_le_of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)).trans
        (Submodule.length_mono hle)
    · have hZ₁_sel : Z₁ ≤ cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν})
          (tateTwistChar ℓ E Ω O e)
          (inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ ∪ cyclotomicKerAbove ℓ E Ω) ∅ := by
        intro z hz
        obtain ⟨hlc, hc', hI, -⟩ := mem_cocycleSelmerModule_iff.1 (hZ₁_unr hz)
        refine mem_cocycleSelmerModule_iff.2 ⟨hlc, hc', ?_, by simp⟩
        rintro g (hg | hg)
        · exact hI g hg
        · exact (hZ₁ hz).right g (by simpa [A_loc, he] using hg)
      refine length_quotient_torsionBy_le_length_oddCocycles hc hcc he hZ₁_sel
        (fun z hz ↦ hZ_g₀ he z (hZ₁ hz).left (hZ₁_unr hz)) (fun z hz j hjI ↦ ?_)
        (h_detect he) (h_read he) (h_dvd he)
      have h := hZ₁_φ z hz j hjI
      rw [hφ_inv (hZ₁ hz).left j] at h
      exact add_eq_zero_iff_eq_neg.2 h

end TateTriangleCost

end TauCeti.GaloisRep
