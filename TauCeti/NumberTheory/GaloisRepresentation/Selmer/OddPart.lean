/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.EvenOddCocycles
import TauCeti.RingTheory.Length

/-!
# The odd part bounds the cocycles detected by their even part

Let `E` be a CM field in `Ω`, `c` an involution of `Ω` restricting to the complex conjugation of
`E`, `g ↦ g^c = c g c⁻¹`, `ℓ` a prime, `e ≠ 0`, `O` a `ℤ_ℓ`-algebra and `χ = cyc^{−e}` the
character of the Tate twist `(O/ℓ^ν)(−e)` (`TauCeti.GaloisRep.tateTwistChar`). Let `Z` be a module
of locally constant cocycles `z : Gal(Ω/E) → (O/ℓ^ν)(−e)` unramified outside `ℓ` and vanishing on
the elements of the decomposition groups above `ℓ` with trivial cyclotomic character.

The odd part `z ↦ z − z ∘ (g ↦ g^c)` maps `Z` to the odd cocycles
(`TauCeti.GaloisRep.sub_comp_algAutCongr_mem_oddCocycles`). Its kernel consists of the members
fixed by `g ↦ g^c`, whose even part `z + z ∘ (g ↦ g^c)` is `2 z`. Suppose that `g₀` and a set `s`
detect the cocycles unramified outside `ℓ` (a cocycle vanishing at `g₀` and on `s` is `0`), that
for each `g ∈ s` some `φ g` reads the even cocycles unramified outside `ℓ` at `g`
(`y (φ g) = 2 y(g)`), that `χ(g₀) − 1` kills the values at `g₀` of the members of `Z`, and that
their even parts vanish at the `φ g`. Then a member fixed by `g ↦ g^c` is killed by
`4 (χ(g₀) − 1)`, hence by every multiple `C` of `4 (χ(g₀) − 1)²`, and the length of `Z` modulo its
`C`-torsion is at most that of the odd cocycles. This is the bound of the odd classes in the
triangle cost of the Tate twists (CongruencesOfTwistedThetaLifts §4.4 (b)), where `g₀`, `s` and
the `φ g` come from a prime triangle.

## Main results

* `TauCeti.GaloisRep.smul_eq_zero_of_comp_algAutCongr_eq`: a member of `Z` fixed by
  `g ↦ g^c` is killed by `4 (χ(g₀) − 1)`, hence by every multiple of `4 (χ(g₀) − 1)²`.
* `TauCeti.GaloisRep.length_quotient_torsionBy_le_length_oddCocycles`: the length of `Z` modulo
  its `C`-torsion is at most the length of the odd cocycles.

## Provenance

Adapted from `New.Selmer.relLength_torsionBy_le_length_shaOdd` and the private
`New.Selmer.pow_smul_apply_eq_zero_of_comp_conjGal_eq` in
`src/New/Congruences/FirstOrder/TateTwistCocycles.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), which descends from https://github.com/lsernau/grh-lean. There the
detecting points, the reading elements and the divisibility are fields of a prime triangle
(`New.Selmer.IsPrimeTriangle`) and `C = ℓ^h`; here they are hypotheses, for an arbitrary `C`, and
the odd classes are the odd cocycles of `TauCeti.GaloisRep.oddCocycles`.
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField

namespace TauCeti.GaloisRep

variable {ℓ : ℕ} [Fact ℓ.Prime] {E Ω : Type*} [Field E] [NumberField E] [IsCMField E] [Field Ω]
  [Algebra E Ω] [∀ i, HasEnoughRootsOfUnity Ω (ℓ ^ i)] {c : Ω ≃+* Ω}
  (hc : ∀ x, c (algebraMap E Ω x) = algebraMap E Ω (complexConj E x)) (hcc : ∀ x, c (c x) = x)
  {O : Type*} [CommRing O] [Algebra ℤ_[ℓ] O] {e ν : ℕ} {g₀ : Ω ≃ₐ[E] Ω}
  {s : Set (Ω ≃ₐ[E] Ω)} {φ : (Ω ≃ₐ[E] Ω) → Ω ≃ₐ[E] Ω}
  {Z : Submodule O ((Ω ≃ₐ[E] Ω) → O ⧸ Ideal.span {(ℓ : O) ^ ν})}

include hcc

/-- **A cocycle fixed by conjugation is killed by `4 (χ(g₀) − 1)`.** Let `g₀` and `s` detect the
cocycles in `(O/ℓ^ν)(−e)` unramified outside `ℓ`, let `φ g` read the even cocycles unramified
outside `ℓ` at each `g ∈ s` (`y (φ g) = 2 y(g)`), and let `z` be a locally constant cocycle
unramified outside `ℓ`, vanishing on the local set above `ℓ`, with `z ∘ (g ↦ g^c) = z`, whose
value at `g₀` is killed by `χ(g₀) − 1`, for `χ = cyc^{−e}`, and whose even part vanishes at the
`φ g`. Then `4 (χ(g₀) − 1)` kills `z`, and so does every multiple of `4 (χ(g₀) − 1)²`. -/
theorem smul_eq_zero_of_comp_algAutCongr_eq
    (hdet : ∀ y ∈ cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν}) (tateTwistChar ℓ E Ω O e)
      (inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ) ∅, y g₀ = 0 → (∀ g ∈ s, y g = 0) → y = 0)
    (hread : ∀ g ∈ s, ∀ y ∈ evenCocycles ℓ hc O e ν ∅, y (φ g) = 2 • y g)
    {z : (Ω ≃ₐ[E] Ω) → O ⧸ Ideal.span {(ℓ : O) ^ ν}}
    (hz : z ∈ cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν}) (tateTwistChar ℓ E Ω O e)
      (inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ ∪ cyclotomicKerAbove ℓ E Ω) ∅)
    (hg₀ : (tateTwistChar ℓ E Ω O e g₀ - 1) • z g₀ = 0)
    (hφ : ∀ g ∈ s, z (φ g) + z ((complexConj E).toRingEquiv.algAutCongr c hc (φ g)) = 0)
    (hconj : z ∘ (complexConj E).toRingEquiv.algAutCongr c hc = z) {C : O}
    (hC : 4 * (tateTwistChar ℓ E Ω O e g₀ - 1) ^ 2 ∣ C) : C • z = 0 := by
  set d := tateTwistChar ℓ E Ω O e g₀ - 1
  have hconj' g : z ((complexConj E).toRingEquiv.algAutCongr c hc g) = z g := congrFun hconj g
  -- at a test point `g`, `4 z(g) = 2 (z + z ∘ (g ↦ g^c))(g) = (z + z ∘ (g ↦ g^c))(φ g) = 0`
  have hy : z + z ∘ (complexConj E).toRingEquiv.algAutCongr c hc ∈ evenCocycles ℓ hc O e ν ∅ :=
    add_comp_algAutCongr_mem_evenCocycles hc hcc (by simpa only [Set.union_empty, Set.image_empty])
  have hs g (hg : g ∈ s) : (4 : O) • z g = 0 := by
    have h := hread g hg _ hy
    simp only [Pi.add_apply, Function.comp_apply] at h
    rw [hφ g hg, hconj' g] at h
    rw [show (4 : O) • z g = 2 • (z g + z g) by module, ← h]
  -- so `4 d z` vanishes at `g₀` and on `s`, and is `0`
  have h4d : (4 * d) • z = 0 := by
    refine hdet _ (Submodule.smul_mem _ _
      (cocycleSelmerModule_anti Set.subset_union_left le_rfl hz)) ?_ fun g hg ↦ ?_
    · rw [Pi.smul_apply, mul_smul, hg₀, smul_zero]
    · rw [Pi.smul_apply, mul_smul, smul_comm, hs g hg, smul_zero]
  obtain ⟨a, rfl⟩ := hC
  rw [show 4 * d ^ 2 * a = (a * d) * (4 * d) by ring, mul_smul, h4d, smul_zero]

/-- **The odd part bounds the cocycles detected by their even part.** Let `e ≠ 0`, let `g₀` and
`s` detect the cocycles in `(O/ℓ^ν)(−e)` unramified outside `ℓ`, and let `φ g` read the even
cocycles unramified outside `ℓ` at each `g ∈ s` (`y (φ g) = 2 y(g)`). Let `Z` be a module of
locally constant cocycles unramified outside `ℓ` and vanishing on the local set above `ℓ`, whose
values at `g₀` are killed by `χ(g₀) − 1`, for `χ = cyc^{−e}`, and whose even parts vanish at the
`φ g`. Then for every multiple `C` of `4 (χ(g₀) − 1)²`, the length of `Z` modulo its `C`-torsion
is at most the length of the odd cocycles. -/
theorem length_quotient_torsionBy_le_length_oddCocycles (he : e ≠ 0)
    (hdet : ∀ y ∈ cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν}) (tateTwistChar ℓ E Ω O e)
      (inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ) ∅, y g₀ = 0 → (∀ g ∈ s, y g = 0) → y = 0)
    (hread : ∀ g ∈ s, ∀ y ∈ evenCocycles ℓ hc O e ν ∅, y (φ g) = 2 • y g)
    (hZ : Z ≤ cocycleSelmerModule O (O ⧸ Ideal.span {(ℓ : O) ^ ν}) (tateTwistChar ℓ E Ω O e)
      (inertiaAbove E Ω {v | (ℓ : 𝓞 E) ∈ v.asIdeal}ᶜ ∪ cyclotomicKerAbove ℓ E Ω) ∅)
    (hg₀ : ∀ z ∈ Z, (tateTwistChar ℓ E Ω O e g₀ - 1) • z g₀ = 0)
    (hφ : ∀ z ∈ Z, ∀ g ∈ s,
      z (φ g) + z ((complexConj E).toRingEquiv.algAutCongr c hc (φ g)) = 0)
    {C : O} (hC : 4 * (tateTwistChar ℓ E Ω O e g₀ - 1) ^ 2 ∣ C) :
    Module.length O (Z ⧸ Submodule.torsionBy O Z C) ≤
      Module.length O (oddCocycles ℓ hc O e ν) := by
  -- the odd part `z ↦ z − z ∘ (g ↦ g^c)`, with kernel in the `C`-torsion
  let θ : Z →ₗ[O] oddCocycles ℓ hc O e ν :=
    { toFun z := ⟨z.val - z.val ∘ (complexConj E).toRingEquiv.algAutCongr c hc,
        sub_comp_algAutCongr_mem_oddCocycles hc hcc he (hZ z.property)⟩
      map_add' _ _ := Subtype.ext (by ext; simp; abel)
      map_smul' _ _ := Subtype.ext (by ext; simp [smul_sub]) }
  have hker : LinearMap.ker θ ≤ Submodule.torsionBy O Z C := fun z hz ↦ by
    have h : z.val - z.val ∘ (complexConj E).toRingEquiv.algAutCongr c hc = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hz)
    rw [Submodule.mem_torsionBy_iff, ← Subtype.coe_inj, Submodule.coe_smul, ZeroMemClass.coe_zero]
    exact smul_eq_zero_of_comp_algAutCongr_eq hc hcc hdet hread (hZ z.property) (hg₀ z z.property)
      (hφ z z.property) (sub_eq_zero.mp h).symm hC
  calc Module.length O (Z ⧸ Submodule.torsionBy O Z C)
      ≤ Module.length O (Z ⧸ LinearMap.ker θ) := TauCeti.length_quotient_anti hker
    _ = Module.length O (LinearMap.range θ) := θ.quotKerEquivRange.length_eq
    _ ≤ Module.length O (oddCocycles ℓ hc O e ν) :=
      Module.length_le_of_injective _ (Submodule.subtype_injective _)

end TauCeti.GaloisRep
