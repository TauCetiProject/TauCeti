/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.KlingenLevel
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
-- Non-public, used only in the proofs: `ZMod.card_units`, the evaluation of the first isomorphism
-- theorem on a class, the range of a product of homomorphisms, and the local ring homomorphism
-- `PadicInt.toZMod`.
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.Group.Subgroup.Pi
import TauCeti.GroupTheory.Index.Pi
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# The diamond group `Δ_Q` of the Klingen Taylor–Wiles levels

Let `Q` be a finite set of auxiliary primes. At each `x ∈ Q` the Klingen level subgroups
`Π(x)⁺ ⊆ Π(x) ⊆ GSp(l ⊕ l, ℤ_x)` (`TauCeti.GSp.klingenLevelPlus`, `TauCeti.GSp.klingenLevel`)
satisfy `Π(x) / Π(x)⁺ ≃* (ℤ/xℤ)ˣ` through the Klingen character. The level groups at `Q` are the
products

* `K₀(Q) = ∏_{x ∈ Q} Π(x)` (`TauCeti.GSp.klingenLevelPi`) and
* `K₁(Q) = ∏_{x ∈ Q} Π(x)⁺` (`TauCeti.GSp.klingenLevelPlusPi`)

inside `∏_{x ∈ Q} GSp(l ⊕ l, ℤ_x)`, and the **diamond group** `Δ_Q = ∏_{x ∈ Q} (ℤ/xℤ)ˣ` is their
quotient: the Klingen characters at the primes of `Q` assemble into a surjection
`K₀(Q) →* Δ_Q` (`TauCeti.GSp.klingenLevelPi.character`) with kernel `K₁(Q)`, so that

```text
K₀(Q) / K₁(Q) ≃* Δ_Q   (TauCeti.GSp.klingenLevelPi.quotientKlingenLevelPlusPiEquivPiUnits).
```

As motivation only (no Siegel threefold or cover is formalized here): when the level away from
`Q` is neat, this quotient is the deck group of the cover `X₁(Q) → X₀(Q)` of Siegel threefolds,
through which the diamond operators act, and Taylor–Wiles patching uses the intermediate covers
`X_Δ(Q)` attached to quotients `Δ = Δ_Q / D`. This file formalizes their level groups: the preimage
`K_D(Q) = {γ ∈ K₀(Q) : ⟨γ⟩ ∈ D}` (`TauCeti.GSp.klingenDiamondLevel`), which lies between `K₁(Q)`
and `K₀(Q)`, equals `K₁(Q)` for `D = ⊥` and `K₀(Q)` for the trivial quotient `D = ⊤`, and satisfies
`K₀(Q) / K_D(Q) ≃* Δ_Q / D` when the diamond map is surjective.

Everything is stated for an arbitrary family of ring morphisms `f x : R x →+* K x` to fields,
indexed by any type, and then specialised to the reductions `ℤ_x → ℤ/xℤ`. There `[K₀(Q) : K₁(Q)]`
is `∏_{x ∈ Q} (x - 1)`. Patching uses the quotient of `Δ_Q` by its `n`-th powers, for `n` a power
of a fixed prime `p` not in `Q` (the residual characteristic of the Galois representations being
patched; it is not the prime argument `p` of `PadicInt.toZMod`, which here is always some `x ∈ Q`):
since each `(ℤ/xℤ)ˣ` is cyclic of order `x - 1`, the corresponding level has index
`∏_{x ∈ Q} gcd(x - 1, n)` in `K₀(Q)`, which is `n ^ |Q|` when every `x ∈ Q` is `1` modulo `n`.
For `Q` empty the diamond group is trivial and `K₀(Q) = K₁(Q)`.

## Main definitions

* `TauCeti.GSp.klingenLevelPi`, `TauCeti.GSp.klingenLevelPlusPi`: the level groups `K₀(Q)` and
  `K₁(Q)`.
* `TauCeti.GSp.klingenLevelPi.character`: the diamond map `K₀(Q) →* Δ_Q`.
* `TauCeti.GSp.klingenLevelPi.quotientKlingenLevelPlusPiEquivPiUnits`: `K₀(Q) / K₁(Q) ≃* Δ_Q`.
* `TauCeti.GSp.klingenDiamondLevel`: the intermediate level `K_D(Q)` of a subgroup `D ≤ Δ_Q`.
* `TauCeti.GSp.klingenLevelPi.quotientKlingenDiamondLevelEquiv`: `K₀(Q) / K_D(Q) ≃* Δ_Q / D` when
  every `f x` is surjective and reflects units.

## Main results

* `TauCeti.GSp.klingenLevelPi.ker_character`, `TauCeti.GSp.klingenLevelPi.character_surjective`:
  the diamond map has kernel `K₁(Q)` and is surjective when every `f x` is surjective and reflects
  units.
* `TauCeti.GSp.relIndex_klingenDiamondLevel`: `[K₀(Q) : K_D(Q)]` is the index of `D`, and
  `TauCeti.GSp.relIndex_klingenLevelPlusPi`: `[K₀(Q) : K₁(Q)] = ∏_{x ∈ Q} |K_xˣ|`.
* `TauCeti.GSp.klingenDiamondLevel_bot`, `TauCeti.GSp.klingenDiamondLevel_top`: the extreme
  cases `D = ⊥` and `D = ⊤`.
* `TauCeti.GSp.relIndex_klingenDiamondLevel_range_powMonoidHom`: for finite residue fields, the
  level of the quotient `Δ_Q / Δ_Qⁿ` has index `∏_x gcd(|(K x)ˣ|, n)` in `K₀(Q)`.
* `TauCeti.GSp.relIndex_klingenLevelPlusPi_toZMod`: `[K₀(Q) : K₁(Q)] = ∏_{x ∈ Q} (x - 1)`.
* `TauCeti.GSp.relIndex_klingenDiamondLevel_range_powMonoidHom_toZMod` and
  `TauCeti.GSp.relIndex_klingenDiamondLevel_range_powMonoidHom_toZMod_of_dvd`: the index of the
  level of the quotient `Δ_Q / Δ_Qⁿ` is `∏_{x ∈ Q} gcd(x - 1, n)`, which is `n ^ |Q|` when `n`
  divides every `x - 1`.

## References

* F. Calegari and D. Geraghty, *Minimal modularity lifting for nonregular symplectic
  representations*, Duke Math. J. 169 (2020); arXiv:1907.08691, §§5.1–5.2 and §7.2: the levels
  `K₀(Q)`, `K₁(Q)`, the diamond group `Δ_Q = ∏_{x ∈ Q} (ℤ/xℤ)ˣ` and the intermediate covers
  `X_Δ(Q)` used in patching.
-/

public section

namespace TauCeti

namespace GSp

variable {l : Type*} [DecidableEq l] [Fintype l]
  {ι : Type*} {R : ι → Type*} [∀ x, CommRing (R x)] {K : ι → Type*} [∀ x, Field (K x)]

/-! ### The level groups `K₀(Q)` and `K₁(Q)` -/

variable (l) in
/-- The **Klingen level** `K₀(Q) = ∏_x Π(f x)` of a family of ring morphisms `f x : R x →+* K x`
to fields: the families `(γ_x)` of similitudes with `γ_x ∈ Π(f x)` for every `x`. For the
reductions `ℤ_x → ℤ/xℤ` at the primes `x` of a finite set `Q` this is the level `K₀(Q)` at `Q`. -/
def klingenLevelPi (f : ∀ x, R x →+* K x) (i : l) : Subgroup (∀ x, GSp l (R x)) :=
  Subgroup.pi Set.univ fun x ↦ klingenLevel l (f x) i

variable (l) in
/-- The **Klingen level** `K₁(Q) = ∏_x Π⁺(f x)` of a family of ring morphisms
`f x : R x →+* K x` to fields: the families `(γ_x)` of similitudes with `γ_x ∈ Π⁺(f x)` for every
`x`. For the reductions `ℤ_x → ℤ/xℤ` at the primes `x` of a finite set `Q` this is the level
`K₁(Q)` at `Q`. -/
noncomputable def klingenLevelPlusPi (f : ∀ x, R x →+* K x) (i : l) :
    Subgroup (∀ x, GSp l (R x)) :=
  Subgroup.pi Set.univ fun x ↦ klingenLevelPlus l (f x) i

/-- `K₀(Q)` is the product subgroup `∏_x Π(f x)`. -/
theorem klingenLevelPi_eq_pi (f : ∀ x, R x →+* K x) (i : l) :
    klingenLevelPi l f i = Subgroup.pi Set.univ fun x ↦ klingenLevel l (f x) i := by
  rw [klingenLevelPi]

/-- `K₁(Q)` is the product subgroup `∏_x Π⁺(f x)`. -/
theorem klingenLevelPlusPi_eq_pi (f : ∀ x, R x →+* K x) (i : l) :
    klingenLevelPlusPi l f i = Subgroup.pi Set.univ fun x ↦ klingenLevelPlus l (f x) i := by
  rw [klingenLevelPlusPi]

/-- Membership in `K₀(Q)`: every component lies in the Klingen level `Π(f x)`. -/
@[simp]
theorem mem_klingenLevelPi_iff {f : ∀ x, R x →+* K x} {i : l} {γ : ∀ x, GSp l (R x)} :
    γ ∈ klingenLevelPi l f i ↔ ∀ x, γ x ∈ klingenLevel l (f x) i := by
  simp only [klingenLevelPi_eq_pi, Subgroup.mem_pi, Set.mem_univ, true_imp_iff]

/-- Membership in `K₁(Q)`: every component lies in the Klingen level `Π⁺(f x)`. -/
@[simp]
theorem mem_klingenLevelPlusPi_iff {f : ∀ x, R x →+* K x} {i : l} {γ : ∀ x, GSp l (R x)} :
    γ ∈ klingenLevelPlusPi l f i ↔ ∀ x, γ x ∈ klingenLevelPlus l (f x) i := by
  simp only [klingenLevelPlusPi_eq_pi, Subgroup.mem_pi, Set.mem_univ, true_imp_iff]

/-- `K₁(Q) ⊆ K₀(Q)`. -/
theorem klingenLevelPlusPi_le_klingenLevelPi (f : ∀ x, R x →+* K x) (i : l) :
    klingenLevelPlusPi l f i ≤ klingenLevelPi l f i :=
  fun _ hγ ↦ mem_klingenLevelPi_iff.2 fun x ↦
    klingenLevelPlus_le_klingenLevel (f x) i (mem_klingenLevelPlusPi_iff.1 hγ x)

/-! ### The diamond map `K₀(Q) →* Δ_Q` -/

namespace klingenLevelPi

variable (l) in
/-- The **diamond map** `K₀(Q) →* Δ_Q = ∏_x (K x)ˣ`: the product of the Klingen characters
`γ ↦ f x (γ_x)_{inl i, inl i}` of the reductions of the components. Its kernel is `K₁(Q)`
(`TauCeti.GSp.klingenLevelPi.ker_character`). -/
noncomputable def character (f : ∀ x, R x →+* K x) (i : l) :
    klingenLevelPi l f i →* ∀ x, (K x)ˣ :=
  (MonoidHom.piMap fun x ↦ klingenLevel.character l (f x) i).comp
    (Subgroup.piEquiv fun x ↦ klingenLevel l (f x) i).toMonoidHom

/-- The component at `x` of the diamond map is `f x (γ_x)_{inl i, inl i}`. -/
@[simp]
theorem coe_character_apply (f : ∀ x, R x →+* K x) (i : l) (γ : klingenLevelPi l f i) (x : ι) :
    (character l f i γ x : K x) =
      f x (((((γ : ∀ x, GSp l (R x)) x : GSp l (R x)) : GL (l ⊕ l) (R x)) :
        Matrix (l ⊕ l) (l ⊕ l) (R x)) (Sum.inl i) (Sum.inl i)) := by
  -- Unfold `character` and `MonoidHom.comp`, seeing `γ` as an element of the product subgroup.
  change ((MonoidHom.piMap fun x ↦ klingenLevel.character l (f x) i)
    (Subgroup.piEquiv (fun x ↦ klingenLevel l (f x) i) ⟨γ, γ.property⟩) x : K x) = _
  rw [MonoidHom.piMap_apply, klingenLevel.coe_character, Subgroup.coe_piEquiv_apply]

/-- **The kernel of the diamond map is `K₁(Q)`.** -/
theorem ker_character (f : ∀ x, R x →+* K x) (i : l) :
    (character l f i).ker = (klingenLevelPlusPi l f i).subgroupOf (klingenLevelPi l f i) := by
  have h := TauCeti.subgroup_pi_subgroupOf_pi Set.univ (fun x ↦ klingenLevelPlus l (f x) i)
    fun x ↦ klingenLevel l (f x) i
  simp only [← klingenLevel.ker_character, ← MonoidHom.ker_piMap, MonoidHom.comap_ker] at h
  rw [klingenLevelPlusPi_eq_pi]
  -- `h` is the claim with `klingenLevelPi` and `character` unfolded; the domain of `character` is
  -- `klingenLevelPi`, so it cannot be rewritten to `Subgroup.pi` with `klingenLevelPi_eq_pi`.
  exact h.symm

/-- **`K₁(Q)` is normal in `K₀(Q)`.** -/
instance normal_klingenLevelPlusPi (f : ∀ x, R x →+* K x) (i : l) :
    ((klingenLevelPlusPi l f i).subgroupOf (klingenLevelPi l f i)).Normal := by
  rw [← ker_character]
  exact MonoidHom.normal_ker _

/-- When every `f x` is surjective and reflects units, the diamond map `K₀(Q) →* Δ_Q` is
surjective: the components are lifted one prime at a time. -/
theorem character_surjective {f : ∀ x, R x →+* K x} [∀ x, IsLocalHom (f x)]
    (hf : ∀ x, Function.Surjective (f x)) (i : l) : Function.Surjective (character l f i) :=
  (Function.Surjective.piMap fun x ↦ klingenLevel.character_surjective (hf x) i).comp
    (Subgroup.piEquiv fun x ↦ klingenLevel l (f x) i).surjective

variable (l) in
/-- **`K₀(Q) / K₁(Q) ≃* Δ_Q = ∏_x (K x)ˣ`** through the diamond map, when every `f x` is
surjective and reflects units. For the reductions modulo the primes of `Q` this is the level-group
quotient `K₀(Q) / K₁(Q) ≃* ∏_{x ∈ Q} (ℤ/xℤ)ˣ`. -/
noncomputable def quotientKlingenLevelPlusPiEquivPiUnits {f : ∀ x, R x →+* K x}
    [∀ x, IsLocalHom (f x)] (hf : ∀ x, Function.Surjective (f x)) (i : l) :
    klingenLevelPi l f i ⧸ (klingenLevelPlusPi l f i).subgroupOf (klingenLevelPi l f i) ≃*
      ∀ x, (K x)ˣ :=
  (QuotientGroup.quotientMulEquivOfEq (ker_character f i).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (character_surjective hf i))

/-- The isomorphism `K₀(Q) / K₁(Q) ≃* Δ_Q` sends the class of `γ` to its image under the diamond
map. -/
@[simp]
theorem quotientKlingenLevelPlusPiEquivPiUnits_mk {f : ∀ x, R x →+* K x} [∀ x, IsLocalHom (f x)]
    (hf : ∀ x, Function.Surjective (f x)) (i : l) (γ : klingenLevelPi l f i) :
    quotientKlingenLevelPlusPiEquivPiUnits l hf i (QuotientGroup.mk γ) = character l f i γ := by
  rw [quotientKlingenLevelPlusPiEquivPiUnits, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk,
    TauCeti.QuotientGroup.quotientKerEquivOfSurjective_apply_mk]

end klingenLevelPi

/-! ### The intermediate levels `K_D(Q)` -/

variable (l) in
/-- The **intermediate Klingen level** `K_D(Q)` of a subgroup `D` of the diamond group
`Δ_Q = ∏_x (K x)ˣ`: the elements of `K₀(Q)` whose image under the diamond map lies in `D`. When
every `f x` is surjective and reflects units, `K₀(Q) / K_D(Q) ≃* Δ_Q / D`
(`TauCeti.GSp.klingenLevelPi.quotientKlingenDiamondLevelEquiv`).
In the motivating (not formalized) geometry it is the level of the intermediate cover `X_Δ(Q)` for
the quotient `Δ = Δ_Q / D`. -/
noncomputable def klingenDiamondLevel (f : ∀ x, R x →+* K x) (i : l)
    (D : Subgroup (∀ x, (K x)ˣ)) : Subgroup (∀ x, GSp l (R x)) :=
  (D.comap (klingenLevelPi.character l f i)).map (klingenLevelPi l f i).subtype

variable {f : ∀ x, R x →+* K x} {i : l} {D D' : Subgroup (∀ x, (K x)ˣ)}

/-- Membership in `K_D(Q)`: an element of `K₀(Q)` whose image under the diamond map lies in
`D`. -/
@[simp]
theorem mem_klingenDiamondLevel_iff {γ : ∀ x, GSp l (R x)} :
    γ ∈ klingenDiamondLevel l f i D ↔
      ∃ h : γ ∈ klingenLevelPi l f i, klingenLevelPi.character l f i ⟨γ, h⟩ ∈ D := by
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨γ.property, hγ⟩
  · rintro ⟨h, hD⟩
    exact ⟨⟨γ, h⟩, hD, rfl⟩

/-- Inside `K₀(Q)`, the level `K_D(Q)` is the preimage of `D` under the diamond map. -/
@[simp]
theorem klingenDiamondLevel_subgroupOf (f : ∀ x, R x →+* K x) (i : l)
    (D : Subgroup (∀ x, (K x)ˣ)) :
    (klingenDiamondLevel l f i D).subgroupOf (klingenLevelPi l f i) =
      D.comap (klingenLevelPi.character l f i) :=
  Subgroup.comap_map_eq_self_of_injective (klingenLevelPi l f i).subtype_injective _

/-- `K_D(Q) ⊆ K₀(Q)`. -/
theorem klingenDiamondLevel_le_klingenLevelPi (f : ∀ x, R x →+* K x) (i : l)
    (D : Subgroup (∀ x, (K x)ˣ)) : klingenDiamondLevel l f i D ≤ klingenLevelPi l f i :=
  Subgroup.map_subtype_le _

/-- `K_D(Q)` is monotone in `D`. -/
theorem klingenDiamondLevel_mono (h : D ≤ D') :
    klingenDiamondLevel l f i D ≤ klingenDiamondLevel l f i D' :=
  Subgroup.map_mono (Subgroup.comap_mono h)

/-- For `D = ⊥`, the intermediate level is `K₁(Q)`. -/
@[simp]
theorem klingenDiamondLevel_bot (f : ∀ x, R x →+* K x) (i : l) :
    klingenDiamondLevel l f i ⊥ = klingenLevelPlusPi l f i := by
  rw [klingenDiamondLevel, MonoidHom.comap_bot, klingenLevelPi.ker_character,
    Subgroup.subgroupOf_map_subtype, inf_of_le_left (klingenLevelPlusPi_le_klingenLevelPi f i)]

/-- For the trivial quotient `D = ⊤`, the intermediate level is `K₀(Q)`. -/
@[simp]
theorem klingenDiamondLevel_top (f : ∀ x, R x →+* K x) (i : l) :
    klingenDiamondLevel l f i ⊤ = klingenLevelPi l f i := by
  rw [klingenDiamondLevel, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

/-- `K₁(Q) ⊆ K_D(Q)`. -/
theorem klingenLevelPlusPi_le_klingenDiamondLevel (f : ∀ x, R x →+* K x) (i : l)
    (D : Subgroup (∀ x, (K x)ˣ)) : klingenLevelPlusPi l f i ≤ klingenDiamondLevel l f i D :=
  klingenDiamondLevel_bot f i ▸ klingenDiamondLevel_mono bot_le

namespace klingenLevelPi

/-- **`K_D(Q)` is normal in `K₀(Q)`.** -/
instance normal_klingenDiamondLevel (f : ∀ x, R x →+* K x) (i : l)
    (D : Subgroup (∀ x, (K x)ˣ)) :
    ((klingenDiamondLevel l f i D).subgroupOf (klingenLevelPi l f i)).Normal := by
  rw [klingenDiamondLevel_subgroupOf]
  infer_instance

variable (l) in
/-- **`K₀(Q) / K_D(Q) ≃* Δ_Q / D`** through the diamond map, when every `f x` is surjective and
reflects units: the level-group quotient `K₀(Q) / K_D(Q)` is the quotient `Δ = Δ_Q / D` of the
diamond group. -/
noncomputable def quotientKlingenDiamondLevelEquiv {f : ∀ x, R x →+* K x}
    [∀ x, IsLocalHom (f x)] (hf : ∀ x, Function.Surjective (f x)) (i : l)
    (D : Subgroup (∀ x, (K x)ˣ)) :
    klingenLevelPi l f i ⧸ (klingenDiamondLevel l f i D).subgroupOf (klingenLevelPi l f i) ≃*
      (∀ x, (K x)ˣ) ⧸ D :=
  (QuotientGroup.quotientMulEquivOfEq (by
      rw [klingenDiamondLevel_subgroupOf, ← MonoidHom.comap_ker, QuotientGroup.ker_mk'])).trans
    (QuotientGroup.quotientKerEquivOfSurjective ((QuotientGroup.mk' D).comp (character l f i))
      ((QuotientGroup.mk'_surjective D).comp (character_surjective hf i)))

/-- The isomorphism `K₀(Q) / K_D(Q) ≃* Δ_Q / D` sends the class of `γ` to the class of its image
under the diamond map. -/
@[simp]
theorem quotientKlingenDiamondLevelEquiv_mk {f : ∀ x, R x →+* K x} [∀ x, IsLocalHom (f x)]
    (hf : ∀ x, Function.Surjective (f x)) (i : l) (D : Subgroup (∀ x, (K x)ˣ))
    (γ : klingenLevelPi l f i) :
    quotientKlingenDiamondLevelEquiv l hf i D (QuotientGroup.mk γ) =
      QuotientGroup.mk (character l f i γ) := by
  rw [quotientKlingenDiamondLevelEquiv, MulEquiv.trans_apply,
    QuotientGroup.quotientMulEquivOfEq_mk,
    TauCeti.QuotientGroup.quotientKerEquivOfSurjective_apply_mk, MonoidHom.comp_apply,
    QuotientGroup.mk'_apply]

end klingenLevelPi

/-- **The index of `K_D(Q)` in `K₀(Q)` is the index of `D` in `Δ_Q`**, the order of the quotient
`Δ = Δ_Q / D`, when every `f x` is surjective and reflects units. -/
theorem relIndex_klingenDiamondLevel [∀ x, IsLocalHom (f x)]
    (hf : ∀ x, Function.Surjective (f x)) (i : l) (D : Subgroup (∀ x, (K x)ˣ)) :
    (klingenDiamondLevel l f i D).relIndex (klingenLevelPi l f i) = D.index := by
  rw [Subgroup.relIndex, klingenDiamondLevel_subgroupOf,
    Subgroup.index_comap_of_surjective _ (klingenLevelPi.character_surjective hf i)]

/-- **The index of `K₁(Q)` in `K₀(Q)`** is `∏_x |(K x)ˣ|`, when every `f x` is surjective and
reflects units (both sides being `0` when some factor is infinite). -/
theorem relIndex_klingenLevelPlusPi [Fintype ι] [∀ x, IsLocalHom (f x)]
    (hf : ∀ x, Function.Surjective (f x)) (i : l) :
    (klingenLevelPlusPi l f i).relIndex (klingenLevelPi l f i) = ∏ x, Nat.card (K x)ˣ := by
  rw [klingenLevelPlusPi_eq_pi, klingenLevelPi_eq_pi, TauCeti.subgroup_relIndex_pi_univ]
  exact Finset.prod_congr rfl fun x _ ↦ relIndex_klingenLevelPlus (hf x) i

/-- **The level of the quotient `Δ_Q / Δ_Qⁿ`** for finite residue fields: the preimage in `K₀(Q)`
of the `n`-th powers of `Δ_Q = ∏_x (K x)ˣ` has index `∏_x gcd(|(K x)ˣ|, n)`, since the unit
group of a finite field is cyclic. The quotient `Δ_Q / Δ_Qⁿ` is the largest quotient of `Δ_Q` of
exponent dividing `n`. -/
theorem relIndex_klingenDiamondLevel_range_powMonoidHom [Fintype ι] [∀ x, Finite (K x)]
    [∀ x, IsLocalHom (f x)] (hf : ∀ x, Function.Surjective (f x)) (i : l) (n : ℕ) :
    (klingenDiamondLevel l f i (powMonoidHom n).range).relIndex (klingenLevelPi l f i) =
      ∏ x, (Nat.card (K x)ˣ).gcd n := by
  have hpow : (powMonoidHom n : (∀ x, (K x)ˣ) →* _) = MonoidHom.piMap fun _ ↦ powMonoidHom n :=
    MonoidHom.ext fun u ↦ funext fun x ↦ by simp
  rw [relIndex_klingenDiamondLevel hf, hpow, MonoidHom.range_piMap, subgroup_index_pi_univ]
  exact Finset.prod_congr rfl fun x _ ↦ IsCyclic.index_powMonoidHom_range (G := (K x)ˣ) n

/-! ### The Klingen levels at a finite set of primes -/

section Padic

variable (x : ι → ℕ) [∀ j, Fact (x j).Prime]

/-- **`[K₀(Q) : K₁(Q)] = ∏_{x ∈ Q} (x - 1)`**: the diamond group `Δ_Q = ∏_{x ∈ Q} (ℤ/xℤ)ˣ` of the
reductions `ℤ_x → ℤ/xℤ` at a finite family of primes has order `∏_{x ∈ Q} (x - 1)`. -/
theorem relIndex_klingenLevelPlusPi_toZMod [Fintype ι] (i : l) :
    (klingenLevelPlusPi l (fun j ↦ PadicInt.toZMod (p := x j)) i).relIndex
        (klingenLevelPi l (fun j ↦ PadicInt.toZMod (p := x j)) i) =
      ∏ j, (x j - 1) := by
  rw [klingenLevelPlusPi_eq_pi, klingenLevelPi_eq_pi, TauCeti.subgroup_relIndex_pi_univ]
  exact Finset.prod_congr rfl fun j _ ↦ relIndex_klingenLevelPlus_toZMod i

/-- **The level of the quotient `Δ_Q / Δ_Qⁿ` at a finite family of primes**: the preimage in
`K₀(Q)` of the `n`-th powers of `Δ_Q = ∏_{x ∈ Q} (ℤ/xℤ)ˣ` has index `∏_{x ∈ Q} gcd(x - 1, n)`.
For `n` a power of a fixed prime `p` not in `Q` (the residual characteristic in patching, not the
prime argument of `PadicInt.toZMod`), with `n` at least the `p`-part of every `x - 1`, the quotient
`Δ_Q / Δ_Qⁿ` is the maximal `p`-power quotient of `Δ_Q`. -/
theorem relIndex_klingenDiamondLevel_range_powMonoidHom_toZMod [Fintype ι] (i : l) (n : ℕ) :
    (klingenDiamondLevel l (fun j ↦ PadicInt.toZMod (p := x j)) i
        (powMonoidHom n).range).relIndex
        (klingenLevelPi l (fun j ↦ PadicInt.toZMod (p := x j)) i) =
      ∏ j, (x j - 1).gcd n := by
  rw [relIndex_klingenDiamondLevel_range_powMonoidHom fun _ ↦ ZMod.ringHom_surjective _]
  simp [Nat.card_eq_fintype_card, Nat.totient_prime Fact.out]

/-- When `n` divides `x - 1` for every `x ∈ Q`, the level of the quotient `Δ_Q / Δ_Qⁿ` has index
`n ^ |Q|` in `K₀(Q)`: the diamond quotient is `∏_{x ∈ Q} ℤ/nℤ`. -/
theorem relIndex_klingenDiamondLevel_range_powMonoidHom_toZMod_of_dvd [Fintype ι] (i : l)
    {n : ℕ} (hn : ∀ j, n ∣ x j - 1) :
    (klingenDiamondLevel l (fun j ↦ PadicInt.toZMod (p := x j)) i
        (powMonoidHom n).range).relIndex
        (klingenLevelPi l (fun j ↦ PadicInt.toZMod (p := x j)) i) =
      n ^ Fintype.card ι := by
  rw [relIndex_klingenDiamondLevel_range_powMonoidHom_toZMod,
    Finset.prod_congr rfl fun j _ ↦ Nat.gcd_eq_right (hn j), Finset.prod_const, Finset.card_univ]

end Padic

/-! ### Examples -/

/-- For `Q` empty the diamond group is trivial and `K₀(Q) = K₁(Q)`. -/
example {f : Empty → ℤ_[3] →+* ZMod 3} (i : l) :
    klingenLevelPlusPi l f i = klingenLevelPi l f i := by
  ext γ
  simp

/-- For `Q = {11}`, `Δ_Q = (ℤ/11ℤ)ˣ` has order `10`: this is the index
`[K₀(Q) : K₁(Q)]`. -/
example [Fact (Nat.Prime 11)] (i : Fin 2) :
    (klingenLevelPlusPi (Fin 2) (fun _ : Unit ↦ PadicInt.toZMod (p := 11)) i).relIndex
        (klingenLevelPi (Fin 2) (fun _ : Unit ↦ PadicInt.toZMod (p := 11)) i) = 10 := by
  simpa using relIndex_klingenLevelPlusPi_toZMod (fun _ : Unit ↦ 11) i

/-- For `Q = {11}`, the maximal `5`-power quotient of `Δ_Q` (relevant when `p = 5`) has order `5`,
already reached by the quotient by the fifth powers and unchanged by the quotient by the `25`-th
powers: the patching level `K_D(Q)` for `D = Δ_Q⁵` has index `5` in `K₀(Q)`, not `10`. -/
example [Fact (Nat.Prime 11)] (i : Fin 2) :
    (klingenDiamondLevel (Fin 2) (fun _ : Unit ↦ PadicInt.toZMod (p := 11)) i
        (powMonoidHom 5).range).relIndex
        (klingenLevelPi (Fin 2) (fun _ : Unit ↦ PadicInt.toZMod (p := 11)) i) = 5 ∧
    (klingenDiamondLevel (Fin 2) (fun _ : Unit ↦ PadicInt.toZMod (p := 11)) i
        (powMonoidHom 25).range).relIndex
        (klingenLevelPi (Fin 2) (fun _ : Unit ↦ PadicInt.toZMod (p := 11)) i) = 5 := by
  refine ⟨?_, ?_⟩ <;>
  · rw [relIndex_klingenDiamondLevel_range_powMonoidHom_toZMod (fun _ : Unit ↦ 11)]
    norm_num

end GSp

end TauCeti
