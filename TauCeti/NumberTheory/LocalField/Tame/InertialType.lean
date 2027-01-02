/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Extension
public import TauCeti.NumberTheory.LocalField.Tame.FundamentalCharacter
public import TauCeti.NumberTheory.LocalField.Tame.Orientation
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Pi.Basic
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Tame inertial types

Let `K` be a nonarchimedean local field with residue field of order `q = p ^ f`, and let `(s, μ)`
be a tame presentation of rank `n`: a tuple `s = (s_j)` of permutations of `{0, …, n - 1}` and a
tuple `μ = (μ_j)` of integer vectors, both indexed by `j ∈ ℤ / f`. Let `f′` be its niveau and
`a′⁽⁰⁾` its exponent vector (`TauCeti.TamePresentation.typeExponent`). Fix a finite field `F`
with an embedding `ι` into the residue field of the maximal unramified extension, giving the
fundamental character `ω_F` (`RingHom.fundamentalCharacter`), and a Henselian local coefficient
ring `R` with an embedding `j` of `F` into its residue field, giving the Teichmüller lift `[ω_F]`
with values in `Rˣ`. When `p` is prime and `F` has order `p ^ f′`, `ω_F` is the fundamental
character `ω_{f′}` of niveau `f′`.

The **tame inertial type** `τ(s, μ)` is the representation of the inertia group `I_K` on `Rⁿ`
that is the direct sum of the `n` characters `[ω_F] ^ (a′⁽⁰⁾_x)` (`RingHom.tameType`); it factors
through the tame quotient of inertia (`RingHom.wildInertiaSubgroup_subgroupOf_le_ker_tameType`).
The type attached to a weight `λ` is `τ(s, λ + η)`, with `η = (n - 1, …, 1, 0)`; the shift by `η`
is part of the input `μ` here. Its reduction modulo the maximal ideal of `R` is the residual tame
parameter, the sum of the characters `ω_F ^ (a′⁽⁰⁾_x)` read in the residue field
(`RingHom.residualTameType`).

An arithmetic Frobenius lift `g` acts on inertia by raising `[ω_F]` to the power `q`, and, when
`#F = p ^ f′`, multiplication by `q` permutes the exponents `a′⁽⁰⁾_x` modulo `p ^ f′ - 1` through
`s_τ = s₀ s_{f-1} ⋯ s₁`. So conjugating the type by `g` is conjugating it by the permutation
matrix of `s_τ` (`TauCeti.TamePresentation.tameType_conj`). Consequently the type extends to the
local Weil group `W_K`, sending a Frobenius lift to that permutation matrix
(`TauCeti.TamePresentation.tameWeilType`). As the type also has open kernel, it is a Galois
type: a representation of inertia with open kernel that extends to the Weil group.

Adding a central vector `(b_j, …, b_j)` to every `μ_j` twists every character by
`[ω_f] ^ (∑_j b_j p ^ j)`, the Teichmüller lift of the fundamental character of niveau `f`, and
leaves `s` unchanged (`TauCeti.TamePresentation.tameType_add_const`).

## Main definitions

* `RingHom.tameTypeCharacter ι j p s μ x`: the character `[ω_F] ^ (a′⁽⁰⁾_x)` of `I_K`.
* `RingHom.tameType ι j p s μ`: the tame inertial type `τ(s, μ)`.
* `RingHom.residualTameTypeCharacter`, `RingHom.residualTameType`: the residual characters
  `ω_F ^ (a′⁽⁰⁾_x)` and the residual tame parameter.
* `TauCeti.TamePresentation.tameWeilType`: the extension of `τ(s, μ)` to the local Weil group
  sending a given arithmetic Frobenius lift to the permutation matrix of `s_τ`.

## Main results

* `RingHom.isOpen_ker_tameType`, `RingHom.isOpen_ker_residualTameType`: the tame type and the
  residual tame parameter have open kernel.
* `RingHom.wildInertiaSubgroup_subgroupOf_le_ker_tameType`,
  `RingHom.wildInertiaSubgroup_subgroupOf_le_ker_residualTameType`: wild inertia acts trivially.
* `TauCeti.TamePresentation.tameTypeCharacter_conj`, `TauCeti.TamePresentation.tameType_conj`,
  `TauCeti.TamePresentation.residualTameTypeCharacter_conj`,
  `TauCeti.TamePresentation.residualTameType_conj`: conjugation by an arithmetic Frobenius lift
  permutes the characters through `s_τ`.
* `TauCeti.TamePresentation.tameWeilType_inertiaToWeil`,
  `TauCeti.TamePresentation.tameWeilType_apply_self`,
  `TauCeti.TamePresentation.isOpen_ker_tameWeilType`: the extension to `W_K` restricts to the
  type, sends the Frobenius lift to the permutation matrix, and has open kernel.
* `TauCeti.TamePresentation.tameTypeCharacter_add_const`,
  `TauCeti.TamePresentation.tameType_add_const`: a central shift of the weight is a twist by a
  power of `[ω_f]`.
* `RingHom.unitsMap_residue_tameTypeCharacter`, `RingHom.residue_tameTypeCharacter`,
  `RingHom.residue_comp_tameType_apply`: the reduction of the tame type is the residual tame
  parameter.

## References

* [BHHMS23] C. Breuil, F. Herzig, Y. Hu, S. Morra, B. Schraen, *Gelfand–Kirillov dimension and
  mod p cohomology for GL₂*, Invent. Math. 234 (2023), Definition 2.3.1 and equations (11)–(12).
* [LLHL19] D. Le, B. V. Le Hung, B. Levin, *Weight elimination in Serre-type conjectures*,
  Duke Math. J. 168 (2019), Definition 2.2.1.
-/

public section

noncomputable section

open Equiv Finset IsLocalRing ValuativeRel TauCeti TauCeti.MaxUnramifiedCompletion
  TauCeti.ClassFieldTheory TauCeti.TamePresentation

namespace RingHom

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {F : Type*} [Field F] [_root_.Finite F] {R : Type*} [CommRing R] [HenselianLocalRing R]
  {n f : ℕ}

/-! ### The characters and the type -/

/-- The character `[ω_F] ^ (a′⁽⁰⁾_x)` of the inertia group, where `[ω_F]` is the Teichmüller
lift along `j` of the fundamental character attached to the residue embedding `ι` of `F`, and
`a′⁽⁰⁾` is the exponent vector of the tame presentation `(s, μ)`. When `p` is prime and
`#F = p ^ f′`, with `f′` the niveau, this is `[ω_{f′}] ^ (a′⁽⁰⁾_x)`. -/
def tameTypeCharacter (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R) (p : ℕ)
    (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) (x : Fin n) :
    inertiaSubgroup K →* Rˣ :=
  ((ι.fundamentalCharacterTeichmuller j).comp (QuotientGroup.mk' _)) ^ typeExponent p s μ 0 x

theorem tameTypeCharacter_apply (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R) (p : ℕ)
    (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) (x : Fin n) (σ : inertiaSubgroup K) :
    ι.tameTypeCharacter j p s μ x σ =
      ι.fundamentalCharacterTeichmuller j σ ^ typeExponent p s μ 0 x :=
  (rfl)

/-- The **tame inertial type** `τ(s, μ)`: the representation of the inertia group on `Rⁿ`
acting on the `x`-th coordinate by the character `[ω_F] ^ (a′⁽⁰⁾_x)`, that is, by
`[ω_{f′}] ^ (a′⁽⁰⁾_x)` when `p` is prime and `#F = p ^ f′`. For a weight `λ`, the type
`τ(s, λ + η)` of a lowest-alcove presentation is `ι.tameType j p s (λ + η)`. -/
def tameType (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R) (p : ℕ)
    (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) :
    Representation R (inertiaSubgroup K) (Fin n → R) :=
  Representation.pi fun x => Representation.ofLinearCharacter (ι.tameTypeCharacter j p s μ x)

@[simp]
theorem tameType_apply (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R) (p : ℕ)
    (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) (σ : inertiaSubgroup K)
    (v : Fin n → R) (x : Fin n) :
    ι.tameType j p s μ σ v x = ι.tameTypeCharacter j p s μ x σ * v x := by
  rw [tameType, Representation.pi_apply, Representation.ofLinearCharacter_apply]

/-- An element of inertia acts trivially on the tame type exactly when every character of the
type is trivial on it. -/
theorem mem_ker_tameType_iff (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R) (p : ℕ)
    (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) {σ : inertiaSubgroup K} :
    σ ∈ (ι.tameType j p s μ).ker ↔ ∀ x, ι.tameTypeCharacter j p s μ x σ = 1 := by
  simp only [tameType, Representation.ker_pi, Representation.ker_ofLinearCharacter,
    Subgroup.mem_iInf, MonoidHom.mem_ker]

/-- **The tame type is tame**: wild inertia acts trivially on it. -/
theorem wildInertiaSubgroup_subgroupOf_le_ker_tameType (ι : F →+* 𝓀[Unramified K])
    (j : F →+* ResidueField R) (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) :
    (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K) ≤ (ι.tameType j p s μ).ker :=
  fun σ hσ => (mem_ker_tameType_iff ι j p s μ).2 fun x => by
    rw [tameTypeCharacter_apply, (QuotientGroup.eq_one_iff σ).2 hσ, map_one, one_zpow]

/-- The characters of the tame type are locally constant. -/
theorem isLocallyConstant_tameTypeCharacter (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R)
    (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) (x : Fin n) :
    IsLocallyConstant (ι.tameTypeCharacter j p s μ x) := by
  rw [funext (tameTypeCharacter_apply ι j p s μ x)]
  exact (((ι.isLocallyConstant_fundamentalCharacterTeichmuller j).comp_continuous
    QuotientGroup.continuous_mk).comp (· ^ typeExponent p s μ 0 x))

/-- The tame type has open kernel. -/
theorem isOpen_ker_tameType (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R) (p : ℕ)
    (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) :
    IsOpen ((ι.tameType j p s μ).ker : Set (inertiaSubgroup K)) := by
  refine Representation.isOpen_ker_pi _ fun x => ?_
  rw [Representation.ker_ofLinearCharacter]
  exact (isLocallyConstant_tameTypeCharacter ι j p s μ x).isOpen_fiber 1

/-! ### Reduction -/

section Residual

variable {k : Type*} [CommSemiring k]

/-- The residual character `ω_F ^ (a′⁽⁰⁾_x)` of the inertia group, with the fundamental character
attached to `ι` read in `k` along the ring homomorphism `j : F →+* k`. When `p` is prime and
`#F = p ^ f′`, this is `ω_{f′} ^ (a′⁽⁰⁾_x)`. -/
def residualTameTypeCharacter (ι : F →+* 𝓀[Unramified K]) (j : F →+* k) (p : ℕ)
    (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) (x : Fin n) :
    inertiaSubgroup K →* kˣ :=
  ((Units.map (j : F →* k)).comp ((ι.fundamentalCharacter).comp (QuotientGroup.mk' _))) ^
    typeExponent p s μ 0 x

theorem residualTameTypeCharacter_apply (ι : F →+* 𝓀[Unramified K]) (j : F →+* k) (p : ℕ)
    (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) (x : Fin n) (σ : inertiaSubgroup K) :
    ι.residualTameTypeCharacter j p s μ x σ =
      Units.map (j : F →* k) (ι.fundamentalCharacter σ) ^ typeExponent p s μ 0 x :=
  (rfl)

/-- The **residual tame parameter** `τ(s, μ)` over `k`: the representation of the inertia group
on `kⁿ` acting on the `x`-th coordinate by the character `ω_F ^ (a′⁽⁰⁾_x)`, that is, by
`ω_{f′} ^ (a′⁽⁰⁾_x)` when `p` is prime and `#F = p ^ f′`. -/
def residualTameType (ι : F →+* 𝓀[Unramified K]) (j : F →+* k) (p : ℕ)
    (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) :
    Representation k (inertiaSubgroup K) (Fin n → k) :=
  Representation.pi fun x =>
    Representation.ofLinearCharacter (ι.residualTameTypeCharacter j p s μ x)

@[simp]
theorem residualTameType_apply (ι : F →+* 𝓀[Unramified K]) (j : F →+* k) (p : ℕ)
    (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) (σ : inertiaSubgroup K)
    (v : Fin n → k) (x : Fin n) :
    ι.residualTameType j p s μ σ v x = ι.residualTameTypeCharacter j p s μ x σ * v x := by
  rw [residualTameType, Representation.pi_apply, Representation.ofLinearCharacter_apply]

/-- An element of inertia acts trivially on the residual tame parameter exactly when every
residual character is trivial on it. -/
theorem mem_ker_residualTameType_iff (ι : F →+* 𝓀[Unramified K]) (j : F →+* k) (p : ℕ)
    (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) {σ : inertiaSubgroup K} :
    σ ∈ (ι.residualTameType j p s μ).ker ↔ ∀ x, ι.residualTameTypeCharacter j p s μ x σ = 1 := by
  simp only [residualTameType, Representation.ker_pi, Representation.ker_ofLinearCharacter,
    Subgroup.mem_iInf, MonoidHom.mem_ker]

/-- **The residual tame parameter is tame**: wild inertia acts trivially on it. -/
theorem wildInertiaSubgroup_subgroupOf_le_ker_residualTameType (ι : F →+* 𝓀[Unramified K])
    (j : F →+* k) (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) :
    (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K) ≤ (ι.residualTameType j p s μ).ker :=
  fun σ hσ => (mem_ker_residualTameType_iff ι j p s μ).2 fun x => by
    rw [residualTameTypeCharacter_apply, (QuotientGroup.eq_one_iff σ).2 hσ, map_one, map_one,
      one_zpow]

/-- The characters of the residual tame parameter are locally constant. -/
theorem isLocallyConstant_residualTameTypeCharacter (ι : F →+* 𝓀[Unramified K]) (j : F →+* k)
    (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) (x : Fin n) :
    IsLocallyConstant (ι.residualTameTypeCharacter j p s μ x) := by
  rw [funext (residualTameTypeCharacter_apply ι j p s μ x)]
  exact ((ι.isLocallyConstant_fundamentalCharacter.comp_continuous
    QuotientGroup.continuous_mk).comp (Units.map (j : F →* k) · ^ typeExponent p s μ 0 x))

/-- The residual tame parameter has open kernel. -/
theorem isOpen_ker_residualTameType (ι : F →+* 𝓀[Unramified K]) (j : F →+* k) (p : ℕ)
    (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) :
    IsOpen ((ι.residualTameType j p s μ).ker : Set (inertiaSubgroup K)) := by
  refine Representation.isOpen_ker_pi _ fun x => ?_
  rw [Representation.ker_ofLinearCharacter]
  exact (isLocallyConstant_residualTameTypeCharacter ι j p s μ x).isOpen_fiber 1

end Residual

/-- The characters of the tame type reduce to the residual characters. -/
@[simp]
theorem unitsMap_residue_tameTypeCharacter (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R)
    (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) (x : Fin n)
    (σ : inertiaSubgroup K) :
    Units.map (residue R : R →* ResidueField R) (ι.tameTypeCharacter j p s μ x σ) =
      ι.residualTameTypeCharacter j p s μ x σ := by
  rw [tameTypeCharacter_apply, residualTameTypeCharacter_apply, map_zpow,
    RingHom.unitsMap_residue_fundamentalCharacterTeichmuller]

/-- The values of the characters of the tame type reduce to the values of the residual
characters. -/
@[simp]
theorem residue_tameTypeCharacter (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R)
    (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) (x : Fin n)
    (σ : inertiaSubgroup K) :
    residue R (ι.tameTypeCharacter j p s μ x σ : R) = ι.residualTameTypeCharacter j p s μ x σ :=
  congrArg Units.val (unitsMap_residue_tameTypeCharacter ι j p s μ x σ)

/-- **The reduction of the tame type is the residual tame parameter**: reducing the action of
the tame type modulo the maximal ideal of `R` gives the action of the residual tame parameter on
the reduced vector. -/
theorem residue_comp_tameType_apply (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R)
    (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) (σ : inertiaSubgroup K)
    (v : Fin n → R) :
    residue R ∘ ι.tameType j p s μ σ v = ι.residualTameType j p s μ σ (residue R ∘ v) := by
  ext x
  simp

end RingHom

namespace TauCeti.TamePresentation

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {F : Type*} [Field F] [_root_.Finite F] {R : Type*} [CommRing R] [HenselianLocalRing R]
  {n f : ℕ}

/-! ### Conjugation by Frobenius -/

/-- The exponent computation behind the Frobenius laws: if `u ^ (p ^ f′ - 1) = 1`, then raising
`u ^ p ^ f` to the exponent `a′⁽⁰⁾_x` is raising `u` to `a′⁽⁰⁾_{s_τ⁻¹ x}`. -/
private theorem pow_pow_zpow_typeExponent {M : Type*} [Group M] {p : ℕ}
    (s : ZMod f → Perm (Fin n)) (hp : 1 ≤ p ^ niveau s) (μ : ZMod f → Fin n → ℤ) {u : M}
    (hu : u ^ (p ^ niveau s - 1) = 1) (x : Fin n) :
    (u ^ p ^ f) ^ typeExponent p s μ 0 x = u ^ typeExponent p s μ 0 ((typePerm s)⁻¹ x) := by
  rw [← zpow_natCast, ← zpow_mul]
  refine zpow_eq_zpow_iff_modEq.2 (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2
    (orderOf_dvd_of_pow_eq_one hu)) ?_)
  rw [Nat.cast_sub hp, Nat.cast_pow, Nat.cast_one, Nat.cast_pow, ← typeExponent_add_f]
  exact pow_mul_typeExponent_modEq p s μ 0 f x

/-- **Frobenius permutes the characters of the tame type.** If `q = p ^ f` is the order of the
residue field of `K` and `F` has order `p ^ f′`, conjugation by an arithmetic Frobenius lift
sends the character `[ω_{f′}] ^ (a′⁽⁰⁾_x)` to `[ω_{f′}] ^ (a′⁽⁰⁾_{s_τ⁻¹ x})`. -/
theorem tameTypeCharacter_conj {p : ℕ} (hq : Nat.card 𝓀[K] = p ^ f) (s : ZMod f → Perm (Fin n))
    (hF : Nat.card F = p ^ niveau s) (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R)
    (μ : ZMod f → Fin n → ℤ) {g : Gal(AlgebraicClosure K/K)} (hg : IsArithFrobeniusLift K g)
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K) (x : Fin n) :
    ι.tameTypeCharacter j p s μ x
        ⟨g * σ * g⁻¹, (inertiaSubgroup_normal K).conj_mem σ hσ g⟩ =
      ι.tameTypeCharacter j p s μ ((typePerm s)⁻¹ x) ⟨σ, hσ⟩ := by
  rw [RingHom.tameTypeCharacter_apply, RingHom.tameTypeCharacter_apply,
    hg.fundamentalCharacterTeichmuller_conj ι j hσ, hq]
  exact pow_pow_zpow_typeExponent s (hF ▸ Nat.card_pos) μ
    (hF ▸ ι.fundamentalCharacterTeichmuller_pow_card_sub_one j _) x

/-- **Conjugation of the tame type by Frobenius.** Conjugating the tame type by an arithmetic
Frobenius lift is conjugating it by the permutation matrix of `s_τ`, that is, by the permutation
of coordinates `v ↦ v ∘ s_τ⁻¹`. -/
theorem tameType_conj {p : ℕ} (hq : Nat.card 𝓀[K] = p ^ f) (s : ZMod f → Perm (Fin n))
    (hF : Nat.card F = p ^ niveau s) (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R)
    (μ : ZMod f → Fin n → ℤ) {g : Gal(AlgebraicClosure K/K)} (hg : IsArithFrobeniusLift K g)
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K) :
    ι.tameType j p s μ ⟨g * σ * g⁻¹, (inertiaSubgroup_normal K).conj_mem σ hσ g⟩ =
      LinearMap.funLeft R R ⇑(typePerm s)⁻¹ ∘ₗ ι.tameType j p s μ ⟨σ, hσ⟩ ∘ₗ
        LinearMap.funLeft R R ⇑(typePerm s) := by
  ext v x
  simp [tameTypeCharacter_conj hq s hF ι j μ hg hσ, LinearMap.funLeft_apply]

/-- **Frobenius permutes the residual characters.** If `q = p ^ f` is the order of the residue
field of `K` and `F` has order `p ^ f′`, conjugation by an arithmetic Frobenius lift sends the
residual character `ω_{f′} ^ (a′⁽⁰⁾_x)` to `ω_{f′} ^ (a′⁽⁰⁾_{s_τ⁻¹ x})`. -/
theorem residualTameTypeCharacter_conj {k : Type*} [CommSemiring k] {p : ℕ}
    (hq : Nat.card 𝓀[K] = p ^ f) (s : ZMod f → Perm (Fin n)) (hF : Nat.card F = p ^ niveau s)
    (ι : F →+* 𝓀[Unramified K]) (j : F →+* k) (μ : ZMod f → Fin n → ℤ)
    {g : Gal(AlgebraicClosure K/K)} (hg : IsArithFrobeniusLift K g)
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K) (x : Fin n) :
    ι.residualTameTypeCharacter j p s μ x
        ⟨g * σ * g⁻¹, (inertiaSubgroup_normal K).conj_mem σ hσ g⟩ =
      ι.residualTameTypeCharacter j p s μ ((typePerm s)⁻¹ x) ⟨σ, hσ⟩ := by
  rw [RingHom.residualTameTypeCharacter_apply, RingHom.residualTameTypeCharacter_apply,
    hg.fundamentalCharacter_conj ι hσ, map_pow, hq]
  refine pow_pow_zpow_typeExponent s (hF ▸ Nat.card_pos) μ ?_ x
  rw [← map_pow, ← hF, ← Nat.card_units, pow_card_eq_one', map_one]

/-- **Conjugation of the residual tame parameter by Frobenius.** Conjugating it by an arithmetic
Frobenius lift is conjugating it by the permutation of coordinates `v ↦ v ∘ s_τ⁻¹`. -/
theorem residualTameType_conj {k : Type*} [CommSemiring k] {p : ℕ}
    (hq : Nat.card 𝓀[K] = p ^ f) (s : ZMod f → Perm (Fin n)) (hF : Nat.card F = p ^ niveau s)
    (ι : F →+* 𝓀[Unramified K]) (j : F →+* k) (μ : ZMod f → Fin n → ℤ)
    {g : Gal(AlgebraicClosure K/K)} (hg : IsArithFrobeniusLift K g)
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K) :
    ι.residualTameType j p s μ ⟨g * σ * g⁻¹, (inertiaSubgroup_normal K).conj_mem σ hσ g⟩ =
      LinearMap.funLeft k k ⇑(typePerm s)⁻¹ ∘ₗ ι.residualTameType j p s μ ⟨σ, hσ⟩ ∘ₗ
        LinearMap.funLeft k k ⇑(typePerm s) := by
  ext v x
  simp [residualTameTypeCharacter_conj hq s hF ι j μ hg hσ, LinearMap.funLeft_apply]

/-! ### Extension to the Weil group -/

section Weil

variable {p : ℕ} (hq : Nat.card 𝓀[K] = p ^ f) (s : ZMod f → Perm (Fin n))
  (hF : Nat.card F = p ^ niveau s) (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R)
  (μ : ZMod f → Fin n → ℤ) {Φ : WeilGroup K} (hΦ : IsArithFrobeniusLift K (weilToAbsolute K Φ))

include hq hF hΦ in
private theorem asGroupHom_tameType_conjAct (σ : inertiaSubgroup K) :
    (ι.tameType j p s μ).asGroupHom ((weilGroupExtension K).conjAct Φ σ) =
      LinearMap.GeneralLinearGroup.ofLinearEquiv (LinearEquiv.funCongrLeft R R (typePerm s)⁻¹) *
        (ι.tameType j p s μ).asGroupHom σ *
          (LinearMap.GeneralLinearGroup.ofLinearEquiv
            (LinearEquiv.funCongrLeft R R (typePerm s)⁻¹))⁻¹ := by
  have hσ : (weilGroupExtension K).conjAct Φ σ =
      ⟨weilToAbsolute K Φ * σ * (weilToAbsolute K Φ)⁻¹,
        (inertiaSubgroup_normal K).conj_mem σ σ.property _⟩ :=
    Subtype.ext (coe_weilGroupExtension_conjAct Φ σ)
  apply Units.ext
  rw [hσ, Representation.asGroupHom_apply]
  refine (tameType_conj hq s hF ι j μ hΦ σ.property).trans ?_
  ext v x
  simp [Representation.asGroupHom_apply, ← LinearMap.GeneralLinearGroup.ofLinearEquiv_inv,
    LinearEquiv.funCongrLeft_apply, LinearEquiv.funCongrLeft_symm, LinearMap.funLeft_apply]

/-- **The tame type extends to the Weil group.** Given an arithmetic Frobenius lift `Φ ∈ W_K`,
the representation of the local Weil group on `Rⁿ` that restricts to the tame type on inertia and
sends `Φ` to the permutation matrix of `s_τ`. -/
def tameWeilType : Representation R (WeilGroup K) (Fin n → R) :=
  (Units.coeHom _).comp <| (weilGroupExtension K).liftOfInt
    (by rw [weilGroupExtension_rightHom, weilDegree_eq_ofAdd_one_iff.2 hΦ])
    (ι.tameType j p s μ).asGroupHom
    (LinearMap.GeneralLinearGroup.ofLinearEquiv (LinearEquiv.funCongrLeft R R (typePerm s)⁻¹))
    (asGroupHom_tameType_conjAct hq s hF ι j μ hΦ)

/-- The extension of the tame type to the Weil group restricts to the tame type on inertia. -/
@[simp]
theorem tameWeilType_inertiaToWeil (σ : inertiaSubgroup K) :
    tameWeilType hq s hF ι j μ hΦ (inertiaToWeil K σ) = ι.tameType j p s μ σ := by
  rw [tameWeilType, MonoidHom.comp_apply, ← weilGroupExtension_inl,
    GroupExtension.liftOfInt_inl, Units.coeHom_apply, Representation.asGroupHom_apply]

/-- The extension of the tame type to the Weil group sends the chosen Frobenius lift to the
permutation matrix of `s_τ`. -/
@[simp]
theorem tameWeilType_apply_self :
    tameWeilType hq s hF ι j μ hΦ Φ = LinearMap.funLeft R R ⇑(typePerm s)⁻¹ := by
  rw [tameWeilType, MonoidHom.comp_apply, GroupExtension.liftOfInt_apply_self, Units.coeHom_apply]
  ext v x
  simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]

/-- The extension of the tame type to the Weil group has open kernel. -/
theorem isOpen_ker_tameWeilType :
    IsOpen ((tameWeilType hq s hF ι j μ hΦ).ker : Set (WeilGroup K)) := by
  have h : (tameWeilType hq s hF ι j μ hΦ).comp (inertiaToWeil K) = ι.tameType j p s μ :=
    MonoidHom.ext (tameWeilType_inertiaToWeil hq s hF ι j μ hΦ)
  refine ((tameWeilType hq s hF ι j μ hΦ).isOpen_ker_comp_iff
    (isOpenEmbedding_inertiaToWeil K).continuous (isOpenEmbedding_inertiaToWeil K).isOpenMap).mp ?_
  rw [h]
  exact ι.isOpen_ker_tameType j p s μ

end Weil

/-! ### Central twists -/

/-- **Central shifts are twists.** Adding `(b_j, …, b_j)` to every `μ_j` multiplies every
character of the tame type by `[ω_f] ^ (∑_{j < f} b_j p ^ j)`, where `[ω_f]` is the Teichmüller
lift of the fundamental character of a subfield `F₀ ⊆ F` of order `p ^ f`. -/
theorem tameTypeCharacter_add_const {p : ℕ} {F₀ : Type*} [Field F₀] [_root_.Finite F₀]
    [Algebra F₀ F] (hF₀ : Nat.card F₀ = p ^ f) (s : ZMod f → Perm (Fin n))
    (hF : Nat.card F = p ^ niveau s)
    (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R) (μ : ZMod f → Fin n → ℤ)
    (b : ZMod f → ℤ) (x : Fin n) :
    ι.tameTypeCharacter j p s (μ + fun i _ => b i) x =
      ι.tameTypeCharacter j p s μ x *
        ((ι.comp (algebraMap F₀ F)).fundamentalCharacterTeichmuller (j.comp (algebraMap F₀ F))).comp
          (QuotientGroup.mk' _) ^ (∑ i ∈ range f, b i * (p : ℤ) ^ i) := by
  have hq : 2 ≤ p ^ f := hF₀ ▸ Finite.one_lt_card
  have hG : (Nat.card F - 1) / (Nat.card F₀ - 1) =
      ∑ k ∈ range (orderOf (typePerm s)), (p ^ f) ^ k := by
    rw [hF, hF₀, niveau_def, pow_mul, Nat.geomSum_eq hq]
  have hexp : typeExponent p s (fun i _ => b i) 0 x =
      ((Nat.card F - 1) / (Nat.card F₀ - 1) : ℕ) * ∑ i ∈ range f, b i * (p : ℤ) ^ i := by
    rw [typeExponent_zero_const, hG, mul_comm]
    push_cast [pow_mul]
    ring
  refine MonoidHom.ext fun σ => ?_
  simp only [mul_apply, pow_apply, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    RingHom.tameTypeCharacter_apply]
  rw [typeExponent_add, hexp, zpow_add, zpow_mul, zpow_natCast,
    ι.fundamentalCharacterTeichmuller_pow_div]

/-- **Central shifts are twists**, for the representation: adding `(b_j, …, b_j)` to every
`μ_j` twists the tame type by `[ω_f] ^ (∑_{j < f} b_j p ^ j)`. -/
theorem tameType_add_const {p : ℕ} {F₀ : Type*} [Field F₀] [_root_.Finite F₀] [Algebra F₀ F]
    (hF₀ : Nat.card F₀ = p ^ f) (s : ZMod f → Perm (Fin n)) (hF : Nat.card F = p ^ niveau s)
    (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R) (μ : ZMod f → Fin n → ℤ)
    (b : ZMod f → ℤ) (σ : inertiaSubgroup K) :
    ι.tameType j p s (μ + fun i _ => b i) σ =
      (((ι.comp (algebraMap F₀ F)).fundamentalCharacterTeichmuller
          (j.comp (algebraMap F₀ F)) σ ^ (∑ i ∈ range f, b i * (p : ℤ) ^ i) : Rˣ) : R) •
        ι.tameType j p s μ σ := by
  ext v x
  simp [tameTypeCharacter_add_const hF₀ s hF ι j μ b x]
  ring

end TauCeti.TamePresentation
