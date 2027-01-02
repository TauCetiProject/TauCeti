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
`a′⁽⁰⁾` its exponent vector (`TauCeti.TamePresentation.typeExponent`).

Given a character `χ` of the tame quotient `I_K / P_K` of inertia with values in the units of a
commutative semiring `k`, the representation `MonoidHom.tameType χ p s μ` of `I_K` on `kⁿ` is the
direct sum of the `n` characters `χ ^ (a′⁽⁰⁾_x)`. Wild inertia acts trivially on it, it has open
kernel when `χ` is locally constant, and a monoid homomorphism `k →* k'` carries it to the type of
the composite character. If the values of `χ` have order dividing `p ^ f′ - 1` and conjugation by
`g` raises `χ` to the power `q`, then multiplication by `q` permutes the exponents `a′⁽⁰⁾_x` modulo
`p ^ f′ - 1` through `s_τ = s₀ s_{f-1} ⋯ s₁`, so conjugating the type by `g` is conjugating it by
the permutation matrix of `s_τ` (`MonoidHom.tameType_conj`). When `g` is an arithmetic Frobenius
lift in the local Weil group `W_K`, the type therefore extends to `W_K`, sending `g` to that
permutation matrix (`MonoidHom.tameWeilType`).

Fix a finite field `F` with an embedding `ι` into the residue field of the maximal unramified
extension, giving the fundamental character `ω_F` (`RingHom.fundamentalCharacter`), and a
Henselian local coefficient ring `R` with an embedding `j` of `F` into its residue field, giving
the Teichmüller lift `[ω_F]` with values in `Rˣ`. When `p` is prime and `F` has order `p ^ f′`,
`ω_F` is the fundamental character `ω_{f′}` of niveau `f′`. The **tame inertial type** `τ(s, μ)`
is the type of `[ω_F]` (`RingHom.tameType`). The type attached to a weight `λ` is `τ(s, λ + η)`,
with `η = (n - 1, …, 1, 0)`; the shift by `η` is part of the input `μ` here. Its reduction modulo
the maximal ideal of `R` is the residual tame parameter, the type of `ω_F` read in the residue field
(`RingHom.residualTameType`). Both satisfy the hypotheses above when `#F = p ^ f′`, so both are
permuted by Frobenius through `s_τ`, and the tame inertial type extends to `W_K`
(`TauCeti.TamePresentation.tameWeilType`). As the type also has open kernel, it is a Galois type: a
representation of inertia with open kernel that extends to the Weil group.

Adding a central vector `(b_j, …, b_j)` to every `μ_j` twists the type of `χ` by a power of `χ` and
leaves `s` unchanged (`MonoidHom.tameType_add_const`). For the tame inertial type the twist is by
`[ω_f] ^ (∑_j b_j p ^ j)`, for `[ω_f]` the Teichmüller lift of the fundamental character of niveau
`f` (`TauCeti.TamePresentation.tameType_add_const`).

## Main definitions

* `MonoidHom.tameTypeCharacter χ p s μ x`: the character `χ ^ (a′⁽⁰⁾_x)` of `I_K`.
* `MonoidHom.tameType χ p s μ`: the direct sum of these characters.
* `MonoidHom.tameWeilType`: its extension to the local Weil group sending a given arithmetic
  Frobenius lift to the permutation matrix of `s_τ`.
* `RingHom.tameType ι j p s μ`: the tame inertial type `τ(s, μ)`, the type of `[ω_F]`.
* `RingHom.residualTameType ι j p s μ`: the residual tame parameter, the type of `ω_F`.
* `TauCeti.TamePresentation.tameWeilType`: the extension of `τ(s, μ)` to the local Weil group
  sending a given arithmetic Frobenius lift to the permutation matrix of `s_τ`.

## Main results

* `MonoidHom.mem_ker_tameType_iff`, `MonoidHom.wildInertiaSubgroup_subgroupOf_le_ker_tameType`:
  the kernel of the type, on which wild inertia lies.
* `MonoidHom.isOpen_ker_tameType`, `RingHom.isOpen_ker_tameType`,
  `RingHom.isOpen_ker_residualTameType`: the types of locally constant characters, in particular
  the tame type and the residual tame parameter, have open kernel.
* `MonoidHom.tameTypeCharacter_conj`, `MonoidHom.tameType_conj`,
  `TauCeti.TamePresentation.tameType_conj`, `TauCeti.TamePresentation.residualTameType_conj`:
  conjugation by an arithmetic Frobenius lift permutes the characters through `s_τ`.
* `MonoidHom.tameWeilType_inertiaToWeil`, `MonoidHom.tameWeilType_apply_self`,
  `MonoidHom.isOpen_ker_tameWeilType`, and their specializations
  `TauCeti.TamePresentation.tameWeilType_inertiaToWeil`,
  `TauCeti.TamePresentation.tameWeilType_apply_self`,
  `TauCeti.TamePresentation.isOpen_ker_tameWeilType`: the extension to `W_K` restricts to the
  type, sends the Frobenius lift to the permutation matrix, and has open kernel when `χ` is
  locally constant.
* `MonoidHom.tameTypeCharacter_add_const`, `MonoidHom.tameType_add_const`: a central shift of the
  weight is a twist by a power of `χ`.
* `TauCeti.TamePresentation.tameTypeCharacter_add_const`,
  `TauCeti.TamePresentation.tameType_add_const`,
  `TauCeti.TamePresentation.residualTameType_add_const`: for the tame type and the residual tame
  parameter, the twist is by a power of `[ω_f]` and of `ω_f`.
* `MonoidHom.map_tameTypeCharacter`, `MonoidHom.comp_tameType_apply`,
  `RingHom.residue_comp_tameType_apply`: reduction along a monoid homomorphism; in particular the
  reduction of the tame type is the residual tame parameter.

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

namespace MonoidHom

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n f : ℕ}

/-! ### The characters -/

section Character

variable {M : Type*} [CommMonoid M]
  (χ : inertiaSubgroup K ⧸ (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K) →* Mˣ)

/-- The character `χ ^ (a′⁽⁰⁾_x)` of the inertia group, for a character `χ` of the tame quotient
of inertia and `a′⁽⁰⁾` the exponent vector of the tame presentation `(s, μ)`. -/
def tameTypeCharacter (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) (x : Fin n) :
    inertiaSubgroup K →* Mˣ :=
  (χ.comp (QuotientGroup.mk' _)) ^ typeExponent p s μ 0 x

theorem tameTypeCharacter_def (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
    (x : Fin n) :
    χ.tameTypeCharacter p s μ x = (χ.comp (QuotientGroup.mk' _)) ^ typeExponent p s μ 0 x :=
  (rfl)

theorem tameTypeCharacter_apply (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
    (x : Fin n) (σ : inertiaSubgroup K) :
    χ.tameTypeCharacter p s μ x σ = χ σ ^ typeExponent p s μ 0 x :=
  (rfl)

/-- The characters of the type of a locally constant character are locally constant. -/
theorem isLocallyConstant_tameTypeCharacter (hχ : IsLocallyConstant χ) (p : ℕ)
    (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) (x : Fin n) :
    IsLocallyConstant (χ.tameTypeCharacter p s μ x) := by
  rw [funext (χ.tameTypeCharacter_apply p s μ x)]
  exact (hχ.comp_continuous QuotientGroup.continuous_mk).comp (· ^ typeExponent p s μ 0 x)

section Map

variable {M' : Type*} [CommMonoid M'] {G : Type*} [FunLike G M M'] [MonoidHomClass G M M']
  (φ : G)

/-- A monoid homomorphism `φ : M →* M'` carries the values of the characters of the type of `χ` to
those of the type of the composite character. -/
@[simp]
theorem map_tameTypeCharacter (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
    (x : Fin n) (σ : inertiaSubgroup K) :
    φ (χ.tameTypeCharacter p s μ x σ : M) =
      (((Units.map (φ : M →* M')).comp χ).tameTypeCharacter p s μ x σ : M') := by
  rw [tameTypeCharacter_apply, tameTypeCharacter_apply, comp_apply,
    ← map_zpow (Units.map (φ : M →* M')), Units.coe_map, coe_ofClass]

end Map

/-- **Conjugation permutes the characters of the type.** If the value of `χ` at `σ` has order
dividing `p ^ f′ - 1`, and conjugation by `g` raises it to the power `p ^ f`, then conjugation
by `g` sends the character `χ ^ (a′⁽⁰⁾_x)` to `χ ^ (a′⁽⁰⁾_{s_τ⁻¹ x})` at `σ`. -/
theorem tameTypeCharacter_conj {p : ℕ} (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
    {g σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K)
    (hχ : χ (⟨σ, hσ⟩ : inertiaSubgroup K) ^ ((p : ℤ) ^ niveau s - 1) = 1)
    (hχg : χ (⟨g * σ * g⁻¹, (inertiaSubgroup_normal K).conj_mem σ hσ g⟩ : inertiaSubgroup K) =
      χ (⟨σ, hσ⟩ : inertiaSubgroup K) ^ p ^ f) (x : Fin n) :
    χ.tameTypeCharacter p s μ x ⟨g * σ * g⁻¹, (inertiaSubgroup_normal K).conj_mem σ hσ g⟩ =
      χ.tameTypeCharacter p s μ ((typePerm s)⁻¹ x) ⟨σ, hσ⟩ := by
  rw [tameTypeCharacter_apply, tameTypeCharacter_apply, hχg, ← zpow_natCast, ← zpow_mul]
  refine zpow_eq_zpow_iff_modEq.2 (Int.ModEq.of_dvd (orderOf_dvd_iff_zpow_eq_one.2 hχ) ?_)
  rw [Nat.cast_pow, ← typeExponent_add_f]
  exact pow_mul_typeExponent_modEq p s μ 0 f x

/-- **Central shifts are twists.** Adding `(b_j, …, b_j)` to every `μ_j` multiplies every
character `χ ^ (a′⁽⁰⁾_x)` by the same power of `χ`, with exponent
`(∑_{j < f} b_j p ^ j) ∑_{k < r} p ^ (f k)` for `r` the order of `s_τ`. -/
theorem tameTypeCharacter_add_const (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
    (b : ZMod f → ℤ) (x : Fin n) :
    χ.tameTypeCharacter p s (μ + fun i _ => b i) x =
      χ.tameTypeCharacter p s μ x * (χ.comp (QuotientGroup.mk' _)) ^
        ((∑ i ∈ Finset.range f, b i * (p : ℤ) ^ i) *
          ∑ k ∈ Finset.range (orderOf (typePerm s)), (p : ℤ) ^ (f * k)) := by
  rw [tameTypeCharacter_def, tameTypeCharacter_def, typeExponent_add, typeExponent_zero_const,
    zpow_add]

end Character

/-! ### The type of a character of the tame quotient -/

variable {k : Type*} [CommSemiring k]
  (χ : inertiaSubgroup K ⧸ (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K) →* kˣ)

/-- The representation of the inertia group on `kⁿ` acting on the `x`-th coordinate by the
character `χ ^ (a′⁽⁰⁾_x)`. For `χ` the Teichmüller lift of a fundamental character this is the
tame inertial type `RingHom.tameType`, and for `χ` the fundamental character read in a field `k`
it is the residual tame parameter `RingHom.residualTameType`. -/
def tameType (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) :
    Representation k (inertiaSubgroup K) (Fin n → k) :=
  Representation.pi fun x => Representation.ofLinearCharacter (χ.tameTypeCharacter p s μ x)

theorem tameType_def (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) :
    χ.tameType p s μ =
      Representation.pi fun x => Representation.ofLinearCharacter (χ.tameTypeCharacter p s μ x) :=
  (rfl)

@[simp]
theorem tameType_apply (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
    (σ : inertiaSubgroup K) (v : Fin n → k) (x : Fin n) :
    χ.tameType p s μ σ v x = χ.tameTypeCharacter p s μ x σ * v x := by
  rw [tameType, Representation.pi_apply, Representation.ofLinearCharacter_apply]

/-- An element of inertia acts trivially on the type exactly when every character of the type is
trivial on it. -/
theorem mem_ker_tameType_iff (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
    {σ : inertiaSubgroup K} :
    σ ∈ (χ.tameType p s μ).ker ↔ ∀ x, χ.tameTypeCharacter p s μ x σ = 1 := by
  simp only [tameType, Representation.ker_pi, Representation.ker_ofLinearCharacter,
    Subgroup.mem_iInf, mem_ker]

/-- **The type is tame**: wild inertia acts trivially on it. -/
theorem wildInertiaSubgroup_subgroupOf_le_ker_tameType (p : ℕ) (s : ZMod f → Perm (Fin n))
    (μ : ZMod f → Fin n → ℤ) :
    (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K) ≤ (χ.tameType p s μ).ker :=
  fun σ hσ => (χ.mem_ker_tameType_iff p s μ).2 fun x => by
    rw [tameTypeCharacter_apply, (QuotientGroup.eq_one_iff σ).2 hσ, map_one, one_zpow]

/-- The type of a locally constant character has open kernel. -/
theorem isOpen_ker_tameType (hχ : IsLocallyConstant χ) (p : ℕ) (s : ZMod f → Perm (Fin n))
    (μ : ZMod f → Fin n → ℤ) :
    IsOpen ((χ.tameType p s μ).ker : Set (inertiaSubgroup K)) := by
  refine Representation.isOpen_ker_pi _ fun x => ?_
  rw [Representation.ker_ofLinearCharacter]
  exact (χ.isLocallyConstant_tameTypeCharacter hχ p s μ x).isOpen_fiber 1

/-- **Central shifts are twists**, for the representation: adding `(b_j, …, b_j)` to every `μ_j`
twists the type of `χ` by the power of `χ` in `MonoidHom.tameTypeCharacter_add_const`. -/
theorem tameType_add_const (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
    (b : ZMod f → ℤ) (σ : inertiaSubgroup K) :
    χ.tameType p s (μ + fun i _ => b i) σ =
      ((χ σ ^ ((∑ i ∈ Finset.range f, b i * (p : ℤ) ^ i) *
          ∑ k ∈ Finset.range (orderOf (typePerm s)), (p : ℤ) ^ (f * k)) : kˣ) : k) •
        χ.tameType p s μ σ := by
  ext v x
  simp [tameTypeCharacter_add_const, mul_left_comm, mul_assoc]

/-! ### Reduction -/

section Map

variable {k' : Type*} [CommSemiring k'] {G : Type*} [FunLike G k k'] [MonoidHomClass G k k']
  (φ : G)

/-- A monoid homomorphism `φ : k →* k'` carries the action of the type of `χ` to the action of the
type of the composite character on the image vector. -/
theorem comp_tameType_apply (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
    (σ : inertiaSubgroup K) (v : Fin n → k) :
    φ ∘ χ.tameType p s μ σ v = ((Units.map (φ : k →* k')).comp χ).tameType p s μ σ (φ ∘ v) := by
  ext x
  simp

end Map

/-! ### Conjugation -/

/-- **Conjugation of the type.** Under the hypotheses of `MonoidHom.tameTypeCharacter_conj`,
conjugating the type by `g` at `σ` is conjugating it by the permutation matrix of `s_τ`, that is,
by the permutation of coordinates `v ↦ v ∘ s_τ⁻¹`. -/
theorem tameType_conj {p : ℕ} (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
    {g σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K)
    (hχ : χ (⟨σ, hσ⟩ : inertiaSubgroup K) ^ ((p : ℤ) ^ niveau s - 1) = 1)
    (hχg : χ (⟨g * σ * g⁻¹, (inertiaSubgroup_normal K).conj_mem σ hσ g⟩ : inertiaSubgroup K) =
      χ (⟨σ, hσ⟩ : inertiaSubgroup K) ^ p ^ f) :
    χ.tameType p s μ ⟨g * σ * g⁻¹, (inertiaSubgroup_normal K).conj_mem σ hσ g⟩ =
      LinearMap.funLeft k k ⇑(typePerm s)⁻¹ ∘ₗ χ.tameType p s μ ⟨σ, hσ⟩ ∘ₗ
        LinearMap.funLeft k k ⇑(typePerm s) := by
  ext v x
  simp [χ.tameTypeCharacter_conj s μ hσ hχ hχg, LinearMap.funLeft_apply]

/-! ### Extension to the Weil group -/

section Weil

variable {p : ℕ} (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ)
  (hχ : ∀ u, χ u ^ ((p : ℤ) ^ niveau s - 1) = 1) {Φ : WeilGroup K}
  (hΦ : IsArithFrobeniusLift K (weilToAbsolute K Φ))
  (hχΦ : ∀ σ (hσ : σ ∈ inertiaSubgroup K),
    χ (⟨weilToAbsolute K Φ * σ * (weilToAbsolute K Φ)⁻¹,
      (inertiaSubgroup_normal K).conj_mem σ hσ _⟩ : inertiaSubgroup K) =
        χ (⟨σ, hσ⟩ : inertiaSubgroup K) ^ p ^ f)

include hχ hχΦ in
private theorem asGroupHom_tameType_conjAct (σ : inertiaSubgroup K) :
    (χ.tameType p s μ).asGroupHom ((weilGroupExtension K).conjAct Φ σ) =
      LinearMap.GeneralLinearGroup.ofLinearEquiv (LinearEquiv.funCongrLeft k k (typePerm s)⁻¹) *
        (χ.tameType p s μ).asGroupHom σ *
          (LinearMap.GeneralLinearGroup.ofLinearEquiv
            (LinearEquiv.funCongrLeft k k (typePerm s)⁻¹))⁻¹ := by
  have hσ : (weilGroupExtension K).conjAct Φ σ =
      ⟨weilToAbsolute K Φ * σ * (weilToAbsolute K Φ)⁻¹,
        (inertiaSubgroup_normal K).conj_mem σ σ.property _⟩ :=
    Subtype.ext (coe_weilGroupExtension_conjAct Φ σ)
  apply Units.ext
  rw [hσ, Representation.asGroupHom_apply]
  refine (χ.tameType_conj s μ σ.property (hχ _) (hχΦ σ σ.property)).trans ?_
  ext v x
  simp [Representation.asGroupHom_apply, ← LinearMap.GeneralLinearGroup.ofLinearEquiv_inv,
    LinearEquiv.funCongrLeft_apply, LinearEquiv.funCongrLeft_symm, LinearMap.funLeft_apply]

/-- **The type extends to the Weil group.** If the values of `χ` have order dividing
`p ^ f′ - 1` and conjugation by an arithmetic Frobenius lift `Φ ∈ W_K` raises `χ` to the power
`p ^ f`, this is the representation of the local Weil group on `kⁿ` that restricts to the type on
inertia and sends `Φ` to the permutation matrix of `s_τ`. -/
def tameWeilType : Representation k (WeilGroup K) (Fin n → k) :=
  (Units.coeHom _).comp <| (weilGroupExtension K).liftOfInt
    (by rw [weilGroupExtension_rightHom, weilDegree_eq_ofAdd_one_iff.2 hΦ])
    (χ.tameType p s μ).asGroupHom
    (LinearMap.GeneralLinearGroup.ofLinearEquiv (LinearEquiv.funCongrLeft k k (typePerm s)⁻¹))
    (χ.asGroupHom_tameType_conjAct s μ hχ hχΦ)

/-- The extension of the type to the Weil group restricts to the type on inertia. -/
@[simp]
theorem tameWeilType_inertiaToWeil (σ : inertiaSubgroup K) :
    χ.tameWeilType s μ hχ hΦ hχΦ (inertiaToWeil K σ) = χ.tameType p s μ σ := by
  rw [tameWeilType, MonoidHom.comp_apply, ← weilGroupExtension_inl,
    GroupExtension.liftOfInt_inl, Units.coeHom_apply, Representation.asGroupHom_apply]

/-- The extension of the type to the Weil group sends the chosen Frobenius lift to the
permutation matrix of `s_τ`. -/
@[simp]
theorem tameWeilType_apply_self :
    χ.tameWeilType s μ hχ hΦ hχΦ Φ = LinearMap.funLeft k k ⇑(typePerm s)⁻¹ := by
  rw [tameWeilType, MonoidHom.comp_apply, GroupExtension.liftOfInt_apply_self, Units.coeHom_apply]
  ext v x
  simp [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]

/-- The extension to the Weil group of the type of a locally constant character has open
kernel. -/
theorem isOpen_ker_tameWeilType (hχc : IsLocallyConstant χ) :
    IsOpen ((χ.tameWeilType s μ hχ hΦ hχΦ).ker : Set (WeilGroup K)) := by
  have h : (χ.tameWeilType s μ hχ hΦ hχΦ).comp (inertiaToWeil K) = χ.tameType p s μ :=
    MonoidHom.ext (χ.tameWeilType_inertiaToWeil s μ hχ hΦ hχΦ)
  refine ((χ.tameWeilType s μ hχ hΦ hχΦ).isOpen_ker_comp_iff
    (isOpenEmbedding_inertiaToWeil K).continuous (isOpenEmbedding_inertiaToWeil K).isOpenMap).mp ?_
  rw [h]
  exact χ.isOpen_ker_tameType hχc p s μ

end Weil

end MonoidHom

namespace RingHom

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {F : Type*} [Field F] [_root_.Finite F] {R : Type*} [CommRing R] [HenselianLocalRing R]
  {n f : ℕ}

/-! ### The tame inertial type and the residual tame parameter -/

/-- The **tame inertial type** `τ(s, μ)`: the representation of the inertia group on `Rⁿ`
acting on the `x`-th coordinate by the character `[ω_F] ^ (a′⁽⁰⁾_x)`, where `[ω_F]` is the
Teichmüller lift along `j` of the fundamental character attached to the residue embedding `ι` of
`F`; that is, by `[ω_{f′}] ^ (a′⁽⁰⁾_x)` when `p` is prime and `#F = p ^ f′`. For a weight `λ`,
the type `τ(s, λ + η)` of a lowest-alcove presentation is `ι.tameType j p s (λ + η)`. -/
abbrev tameType (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R) (p : ℕ)
    (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) :
    Representation R (inertiaSubgroup K) (Fin n → R) :=
  (ι.fundamentalCharacterTeichmuller j).tameType p s μ

/-- The tame type has open kernel. -/
theorem isOpen_ker_tameType (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R) (p : ℕ)
    (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) :
    IsOpen ((ι.tameType j p s μ).ker : Set (inertiaSubgroup K)) :=
  MonoidHom.isOpen_ker_tameType _ (ι.isLocallyConstant_fundamentalCharacterTeichmuller j) p s μ

section Residual

variable {k : Type*} [CommSemiring k]

/-- The **residual tame parameter** `τ(s, μ)` over `k`: the representation of the inertia group
on `kⁿ` acting on the `x`-th coordinate by the character `ω_F ^ (a′⁽⁰⁾_x)`, with the fundamental
character attached to `ι` read in `k` along the ring homomorphism `j : F →+* k`; that is, by
`ω_{f′} ^ (a′⁽⁰⁾_x)` when `p` is prime and `#F = p ^ f′`. -/
abbrev residualTameType (ι : F →+* 𝓀[Unramified K]) (j : F →+* k) (p : ℕ)
    (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) :
    Representation k (inertiaSubgroup K) (Fin n → k) :=
  ((Units.map (j : F →* k)).comp ι.fundamentalCharacter).tameType p s μ

/-- The residual tame parameter has open kernel. -/
theorem isOpen_ker_residualTameType (ι : F →+* 𝓀[Unramified K]) (j : F →+* k) (p : ℕ)
    (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) :
    IsOpen ((ι.residualTameType j p s μ).ker : Set (inertiaSubgroup K)) := by
  refine MonoidHom.isOpen_ker_tameType _ ?_ p s μ
  rw [MonoidHom.coe_comp]
  exact ι.isLocallyConstant_fundamentalCharacter.comp _

end Residual

/-- **The reduction of the tame type is the residual tame parameter**: reducing the action of
the tame type modulo the maximal ideal of `R` gives the action of the residual tame parameter on
the reduced vector. -/
theorem residue_comp_tameType_apply (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R)
    (p : ℕ) (s : ZMod f → Perm (Fin n)) (μ : ZMod f → Fin n → ℤ) (σ : inertiaSubgroup K)
    (v : Fin n → R) :
    residue R ∘ ι.tameType j p s μ σ v = ι.residualTameType j p s μ σ (residue R ∘ v) := by
  rw [tameType, MonoidHom.comp_tameType_apply,
    unitsMap_residue_comp_fundamentalCharacterTeichmuller]

end RingHom

namespace TauCeti.TamePresentation

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {F : Type*} [Field F] [_root_.Finite F] {R : Type*} [CommRing R] [HenselianLocalRing R]
  {n f : ℕ}

/-! ### Conjugation by Frobenius -/

/-- If `#F = p ^ f′`, an element whose order divides `#F - 1` has order dividing `p ^ f′ - 1`. -/
private theorem zpow_sub_one_eq_one_of_card {M : Type*} [Group M] {p : ℕ}
    {s : ZMod f → Perm (Fin n)} (hF : Nat.card F = p ^ niveau s) {u : M}
    (hu : u ^ (Nat.card F - 1) = 1) : u ^ ((p : ℤ) ^ niveau s - 1) = 1 := by
  have h : ((Nat.card F - 1 : ℕ) : ℤ) = (p : ℤ) ^ niveau s - 1 := by
    rw [Nat.cast_sub Nat.card_pos, hF]
    simp
  rw [← h, zpow_natCast, hu]

/-- **Conjugation of the tame type by Frobenius.** If `q = p ^ f` is the order of the residue
field of `K` and `F` has order `p ^ f′`, conjugating the tame type by an arithmetic Frobenius lift
is conjugating it by the permutation matrix of `s_τ`, that is, by the permutation of coordinates
`v ↦ v ∘ s_τ⁻¹`. -/
theorem tameType_conj {p : ℕ} (hq : Nat.card 𝓀[K] = p ^ f) (s : ZMod f → Perm (Fin n))
    (hF : Nat.card F = p ^ niveau s) (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R)
    (μ : ZMod f → Fin n → ℤ) {g : Gal(AlgebraicClosure K/K)} (hg : IsArithFrobeniusLift K g)
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K) :
    ι.tameType j p s μ ⟨g * σ * g⁻¹, (inertiaSubgroup_normal K).conj_mem σ hσ g⟩ =
      LinearMap.funLeft R R ⇑(typePerm s)⁻¹ ∘ₗ ι.tameType j p s μ ⟨σ, hσ⟩ ∘ₗ
        LinearMap.funLeft R R ⇑(typePerm s) :=
  MonoidHom.tameType_conj _ s μ hσ
    (zpow_sub_one_eq_one_of_card hF (ι.fundamentalCharacterTeichmuller_pow_card_sub_one j _))
    (hq ▸ hg.fundamentalCharacterTeichmuller_conj ι j hσ)

/-- **Conjugation of the residual tame parameter by Frobenius.** If `q = p ^ f` is the order of
the residue field of `K` and `F` has order `p ^ f′`, conjugating the residual tame parameter by an
arithmetic Frobenius lift is conjugating it by the permutation of coordinates `v ↦ v ∘ s_τ⁻¹`. -/
theorem residualTameType_conj {k : Type*} [CommSemiring k] {p : ℕ}
    (hq : Nat.card 𝓀[K] = p ^ f) (s : ZMod f → Perm (Fin n)) (hF : Nat.card F = p ^ niveau s)
    (ι : F →+* 𝓀[Unramified K]) (j : F →+* k) (μ : ZMod f → Fin n → ℤ)
    {g : Gal(AlgebraicClosure K/K)} (hg : IsArithFrobeniusLift K g)
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K) :
    ι.residualTameType j p s μ ⟨g * σ * g⁻¹, (inertiaSubgroup_normal K).conj_mem σ hσ g⟩ =
      LinearMap.funLeft k k ⇑(typePerm s)⁻¹ ∘ₗ ι.residualTameType j p s μ ⟨σ, hσ⟩ ∘ₗ
        LinearMap.funLeft k k ⇑(typePerm s) := by
  refine MonoidHom.tameType_conj _ s μ hσ (zpow_sub_one_eq_one_of_card hF ?_) ?_
  · rw [MonoidHom.comp_apply, ← map_pow, ← Nat.card_units, pow_card_eq_one', map_one]
  · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hg.fundamentalCharacter_conj ι hσ, map_pow,
      hq]

/-! ### Extension to the Weil group -/

section Weil

variable {p : ℕ} (hq : Nat.card 𝓀[K] = p ^ f) (s : ZMod f → Perm (Fin n))
  (hF : Nat.card F = p ^ niveau s) (ι : F →+* 𝓀[Unramified K]) (j : F →+* ResidueField R)
  (μ : ZMod f → Fin n → ℤ) {Φ : WeilGroup K} (hΦ : IsArithFrobeniusLift K (weilToAbsolute K Φ))

/-- **The tame type extends to the Weil group.** Given an arithmetic Frobenius lift `Φ ∈ W_K`,
the representation of the local Weil group on `Rⁿ` that restricts to the tame type on inertia and
sends `Φ` to the permutation matrix of `s_τ`. -/
def tameWeilType : Representation R (WeilGroup K) (Fin n → R) :=
  (ι.fundamentalCharacterTeichmuller j).tameWeilType s μ
    (fun _ => zpow_sub_one_eq_one_of_card hF
      (ι.fundamentalCharacterTeichmuller_pow_card_sub_one j _))
    hΦ (fun _ hσ => hq ▸ hΦ.fundamentalCharacterTeichmuller_conj ι j hσ)

/-- The extension of the tame type to the Weil group restricts to the tame type on inertia. -/
@[simp]
theorem tameWeilType_inertiaToWeil (σ : inertiaSubgroup K) :
    tameWeilType hq s hF ι j μ hΦ (inertiaToWeil K σ) = ι.tameType j p s μ σ :=
  MonoidHom.tameWeilType_inertiaToWeil _ s μ _ hΦ _ σ

/-- The extension of the tame type to the Weil group sends the chosen Frobenius lift to the
permutation matrix of `s_τ`. -/
@[simp]
theorem tameWeilType_apply_self :
    tameWeilType hq s hF ι j μ hΦ Φ = LinearMap.funLeft R R ⇑(typePerm s)⁻¹ :=
  MonoidHom.tameWeilType_apply_self _ s μ _ hΦ _

/-- The extension of the tame type to the Weil group has open kernel. -/
theorem isOpen_ker_tameWeilType :
    IsOpen ((tameWeilType hq s hF ι j μ hΦ).ker : Set (WeilGroup K)) :=
  MonoidHom.isOpen_ker_tameWeilType _ s μ _ hΦ _
    (ι.isLocallyConstant_fundamentalCharacterTeichmuller j)

end Weil

/-! ### Central twists -/

omit [Field F] [_root_.Finite F] in
/-- For a subfield `F₀ ⊆ F` of order `p ^ f`, with `#F = p ^ f′`, the geometric sum in the exponent
of a central twist is the exponent `(#F - 1) / (#F₀ - 1)` of the norm from `F` to `F₀`. -/
private theorem sum_pow_eq_card_sub_one_div {p : ℕ} {F₀ : Type*} [Field F₀] [_root_.Finite F₀]
    (hF₀ : Nat.card F₀ = p ^ f) {s : ZMod f → Perm (Fin n)} (hF : Nat.card F = p ^ niveau s) :
    ∑ k ∈ range (orderOf (typePerm s)), (p : ℤ) ^ (f * k) =
      ((Nat.card F - 1) / (Nat.card F₀ - 1) : ℕ) := by
  have hq : 2 ≤ p ^ f := hF₀ ▸ Finite.one_lt_card
  rw [hF, hF₀, niveau_def, pow_mul, ← Nat.geomSum_eq hq]
  simp [pow_mul]

section AddConst

variable {p : ℕ} {F₀ : Type*} [Field F₀] [_root_.Finite F₀] [Algebra F₀ F]
  (hF₀ : Nat.card F₀ = p ^ f) (s : ZMod f → Perm (Fin n)) (hF : Nat.card F = p ^ niveau s)
  (ι : F →+* 𝓀[Unramified K])

include hF₀ hF

/-- **Central shifts are twists**, for the tame inertial type. Adding `(b_j, …, b_j)` to every
`μ_j` multiplies every character `[ω_F] ^ (a′⁽⁰⁾_x)` of the tame type by
`[ω_f] ^ (∑_{j < f} b_j p ^ j)`, where `[ω_f]` is the Teichmüller lift of the fundamental character
of a subfield `F₀ ⊆ F` of order `p ^ f`. -/
theorem tameTypeCharacter_add_const (j : F →+* ResidueField R) (μ : ZMod f → Fin n → ℤ)
    (b : ZMod f → ℤ) (x : Fin n) :
    (ι.fundamentalCharacterTeichmuller j).tameTypeCharacter p s (μ + fun i _ => b i) x =
      (ι.fundamentalCharacterTeichmuller j).tameTypeCharacter p s μ x *
        ((ι.comp (algebraMap F₀ F)).fundamentalCharacterTeichmuller (j.comp (algebraMap F₀ F))).comp
          (QuotientGroup.mk' _) ^ (∑ i ∈ range f, b i * (p : ℤ) ^ i) := by
  rw [MonoidHom.tameTypeCharacter_add_const, sum_pow_eq_card_sub_one_div hF₀ hF,
    mul_comm (∑ i ∈ range f, _), zpow_mul, zpow_natCast]
  congr 2
  exact MonoidHom.ext fun σ => ι.fundamentalCharacterTeichmuller_pow_div j σ

/-- **Central shifts are twists**, for the representation: adding `(b_j, …, b_j)` to every
`μ_j` twists the tame type by `[ω_f] ^ (∑_{j < f} b_j p ^ j)`. -/
theorem tameType_add_const (j : F →+* ResidueField R) (μ : ZMod f → Fin n → ℤ)
    (b : ZMod f → ℤ) (σ : inertiaSubgroup K) :
    ι.tameType j p s (μ + fun i _ => b i) σ =
      (((ι.comp (algebraMap F₀ F)).fundamentalCharacterTeichmuller
          (j.comp (algebraMap F₀ F)) σ ^ (∑ i ∈ range f, b i * (p : ℤ) ^ i) : Rˣ) : R) •
        ι.tameType j p s μ σ := by
  rw [RingHom.tameType, MonoidHom.tameType_add_const, sum_pow_eq_card_sub_one_div hF₀ hF,
    mul_comm (∑ i ∈ range f, _), zpow_mul, zpow_natCast,
    ι.fundamentalCharacterTeichmuller_pow_div]

/-- **Central shifts are twists**, for the residual tame parameter: adding `(b_j, …, b_j)` to every
`μ_j` twists it by `ω_f ^ (∑_{j < f} b_j p ^ j)`, where `ω_f` is the fundamental character of a
subfield `F₀ ⊆ F` of order `p ^ f`, read in `k`. -/
theorem residualTameType_add_const {k : Type*} [CommSemiring k] (j : F →+* k)
    (μ : ZMod f → Fin n → ℤ) (b : ZMod f → ℤ) (σ : inertiaSubgroup K) :
    ι.residualTameType j p s (μ + fun i _ => b i) σ =
      ((Units.map (j.comp (algebraMap F₀ F) : F₀ →* k)
          ((ι.comp (algebraMap F₀ F)).fundamentalCharacter σ) ^
            (∑ i ∈ range f, b i * (p : ℤ) ^ i) : kˣ) : k) •
        ι.residualTameType j p s μ σ := by
  have h (u : F₀ˣ) : Units.map (j.comp (algebraMap F₀ F) : F₀ →* k) u =
      Units.map (j : F →* k) (Units.map (algebraMap F₀ F : F₀ →* F) u) :=
    Units.ext (by simp)
  rw [RingHom.residualTameType, MonoidHom.tameType_add_const, sum_pow_eq_card_sub_one_div hF₀ hF,
    mul_comm (∑ i ∈ range f, _), zpow_mul, zpow_natCast, MonoidHom.comp_apply, ← map_pow,
    ι.fundamentalCharacter_pow_div, h]

end AddConst

end TauCeti.TamePresentation
