/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Sub.Basic
public import Mathlib.Data.Finsupp.Basic
public import TauCeti.Algebra.Ring.Aut
public import TauCeti.NumberTheory.NumberField.CMType.Basic

/-!
# Generalized CM types

A **generalized CM type of rank `N`** on a commutative ring `E` is a formal sum
`Ψ = ∑_τ r_τ τ` of complex embeddings `τ : E →+* ℂ` with natural coefficients, such that the
coefficients of every conjugate pair add up to `N`: `r_τ + r_{conj ∘ τ} = N`. It is the
signature of unitary PEL data: if a CM field `E` acts on a `ℚ`-vector space `V` of rank `N` over
`E`, and `J` is an `E`-linear complex structure on `V ⊗ ℝ`, then `r_τ` is the multiplicity of `τ`
in the `+i`-eigenspace of `J` on `V ⊗ ℂ`, and complex conjugation, which exchanges the two
eigenspaces, gives `r_τ + r_{conj ∘ τ} = N`. The coefficients are not hermitian inertia indices:
a hermitian form over `E` has the same inertia at `τ` and at `conj ∘ τ`. A hermitian signature
`(p_v, q_v)` at each real place `v` of the maximal totally real subfield determines a generalized
CM type only after choosing one embedding `τ` above each place, for instance the one in a fixed
CM type, and setting `(r_τ, r_{conj ∘ τ}) = (p_v, q_v)`. When `E` has finitely many complex
embeddings, a CM type is a generalized CM type of rank one, its coefficients being the indicator
function of the type (`TauCeti.GeneralizedCMType.equivCMType`).

The definition is stated for any commutative ring `E`, but the coefficients are finitely
supported, so for `N ≥ 1` a generalized CM type of rank `N` exists only when `E` has finitely
many complex embeddings. The group `Aut(ℂ)` acts by `(σΨ)(σ ∘ τ) = Ψ(τ)` when it commutes with
complex conjugation on the embeddings of `E` (`TauCeti.CMType.StarCompCommute`), as on a CM
field.

When `E` has finitely many complex embeddings, for a CM type `Φ` containing an embedding `τ` and
`N ≥ 1`, the formal sum `NΦ - τ + conj ∘ τ`, with coefficient `N - 1` at `τ`, `1` at
`conj ∘ τ`, and `N` or `0` at the other embeddings according as they lie in `Φ`, is a
generalized CM type of rank `N` (`TauCeti.GeneralizedCMType.nsmulSubAddStar`). With the
embeddings of `Φ` chosen above the places, it corresponds to a hermitian signature `(N - 1, 1)`
at the place of `τ` and `(N, 0)` at the other places.

## Main definitions

* `TauCeti.GeneralizedCMType E N`: the generalized CM types of rank `N` on `E`.
* `TauCeti.GeneralizedCMType.toCMType`, `TauCeti.GeneralizedCMType.ofCMType`,
  `TauCeti.GeneralizedCMType.equivCMType`: generalized CM types of rank one are CM types.
* The action `(σΨ)(ψ) = Ψ(σ⁻¹ ∘ ψ)` of `Aut(ℂ)`, under `TauCeti.CMType.StarCompCommute E`.
* `TauCeti.GeneralizedCMType.nsmulSubAddStar Φ hτ N hN`: the generalized CM type
  `NΦ - τ + conj ∘ τ` of rank `N`.

## Main results

* `TauCeti.GeneralizedCMType.exists_toFinsupp_eq_iff`: a formal sum of embeddings is a
  generalized CM type of rank `N` exactly when the coefficients of every conjugate pair add up
  to `N`. In particular two conjugate pairs with different coefficient sums cannot occur in one
  generalized CM type.
* `TauCeti.GeneralizedCMType.apply_le`: every coefficient is at most the rank, so in rank one
  every coefficient is `0` or `1` (`TauCeti.GeneralizedCMType.apply_eq_zero_or_eq_one`).
* `TauCeti.GeneralizedCMType.smul_apply_comp`: `(σΨ)(σ ∘ τ) = Ψ(τ)`; for complex conjugation,
  the coefficient of `conj • Ψ` at `ψ` is that of `Ψ` at `conj ∘ ψ`
  (`TauCeti.GeneralizedCMType.starRingAut_smul_apply`).
* `TauCeti.GeneralizedCMType.toCMType_smul`: the identification of rank-one types with CM types
  commutes with the action of `Aut(ℂ)`.

## References

* Y. Liu, Y. Tian, L. Xiao, W. Zhang, X. Zhu, *On the Beilinson–Bloch–Kato conjecture for
  Rankin–Selberg motives*, Invent. Math. 228 (2022), Definition 3.3.1.
-/

public section

namespace TauCeti

/-- A **generalized CM type of rank `N`** on a commutative ring `E`: a finitely supported formal
sum `Ψ = ∑_τ r_τ τ` of complex embeddings `τ : E →+* ℂ` with natural coefficients, such that
`r_τ + r_{star τ} = N` for every embedding `τ`, where `star τ = conj ∘ τ`. -/
structure GeneralizedCMType (E : Type*) [CommRing E] (N : ℕ) where
  /-- The formal sum `∑_τ r_τ τ` of complex embeddings. -/
  toFinsupp : (E →+* ℂ) →₀ ℕ
  /-- The coefficients of a conjugate pair of embeddings add up to the rank. -/
  apply_add_apply_star' : ∀ τ : E →+* ℂ, toFinsupp τ + toFinsupp (star τ) = N

namespace GeneralizedCMType

variable {E : Type*} [CommRing E] {N : ℕ}

/-- `Ψ τ` is the coefficient `r_τ` of the embedding `τ` in `Ψ = ∑_τ r_τ τ`. -/
instance : FunLike (GeneralizedCMType E N) (E →+* ℂ) ℕ where
  coe Ψ := Ψ.toFinsupp
  coe_injective Ψ Ψ' h := by
    obtain ⟨f, _⟩ := Ψ
    obtain ⟨g, _⟩ := Ψ'
    congr
    exact DFunLike.coe_injective h

/-- The coefficient of `Ψ` at an embedding is the coefficient of the underlying formal sum. -/
@[simp]
theorem coe_toFinsupp (Ψ : GeneralizedCMType E N) : ⇑Ψ.toFinsupp = Ψ :=
  (rfl)

@[simp]
theorem coe_mk (f : (E →+* ℂ) →₀ ℕ) (h : ∀ τ : E →+* ℂ, f τ + f (star τ) = N) :
    ⇑(⟨f, h⟩ : GeneralizedCMType E N) = f :=
  (rfl)

/-- A generalized CM type is determined by its coefficients. -/
@[ext]
theorem ext {Ψ Ψ' : GeneralizedCMType E N} (h : ∀ τ, Ψ τ = Ψ' τ) : Ψ = Ψ' :=
  DFunLike.ext _ _ h

/-- A generalized CM type is determined by its formal sum. -/
theorem toFinsupp_injective :
    Function.Injective (toFinsupp : GeneralizedCMType E N → (E →+* ℂ) →₀ ℕ) :=
  fun _ _ h ↦ ext fun τ ↦ by rw [← coe_toFinsupp, h, coe_toFinsupp]

/-- The coefficients of a conjugate pair of embeddings add up to the rank. -/
theorem apply_add_apply_star (Ψ : GeneralizedCMType E N) (τ : E →+* ℂ) :
    Ψ τ + Ψ (star τ) = N :=
  Ψ.apply_add_apply_star' τ

/-- The coefficient of the conjugate embedding is the rank minus the coefficient. -/
theorem apply_star (Ψ : GeneralizedCMType E N) (τ : E →+* ℂ) : Ψ (star τ) = N - Ψ τ := by
  have := Ψ.apply_add_apply_star τ
  omega

/-- Every coefficient of a generalized CM type is at most its rank. -/
theorem apply_le (Ψ : GeneralizedCMType E N) (τ : E →+* ℂ) : Ψ τ ≤ N := by
  have := Ψ.apply_add_apply_star τ
  omega

/-- **The defining condition.** A formal sum of embeddings is (the formal sum of) a generalized
CM type of rank `N` exactly when the coefficients of every conjugate pair add up to `N`. In
particular, a formal sum in which two conjugate pairs have different coefficient sums, such as
`τ₁ + conj ∘ τ₁ + 2 τ₂ + conj ∘ τ₂`, is not a generalized CM type of any rank. -/
theorem exists_toFinsupp_eq_iff (f : (E →+* ℂ) →₀ ℕ) :
    (∃ Ψ : GeneralizedCMType E N, Ψ.toFinsupp = f) ↔ ∀ τ, f τ + f (star τ) = N :=
  ⟨by rintro ⟨Ψ, rfl⟩; exact Ψ.apply_add_apply_star, fun h ↦ ⟨⟨f, h⟩, rfl⟩⟩

/-! ### Rank one: CM types -/

section RankOne

/-- In rank one, every coefficient is `0` or `1`. -/
theorem apply_eq_zero_or_eq_one (Ψ : GeneralizedCMType E 1) (τ : E →+* ℂ) :
    Ψ τ = 0 ∨ Ψ τ = 1 := by
  have := Ψ.apply_le τ
  omega

/-- The CM type of a generalized CM type of rank one: the embeddings with coefficient one. -/
def toCMType (Ψ : GeneralizedCMType E 1) : CMType E where
  carrier := {τ | Ψ τ = 1}
  star_mem_iff' τ := by
    have := Ψ.apply_add_apply_star τ
    simp only [Set.mem_ofPred_eq]
    omega

@[simp]
theorem mem_toCMType {Ψ : GeneralizedCMType E 1} {τ : E →+* ℂ} : τ ∈ Ψ.toCMType ↔ Ψ τ = 1 :=
  Iff.rfl

/-- A coefficient of a generalized CM type of rank one is the indicator of its CM type. -/
theorem apply_eq_ite (Ψ : GeneralizedCMType E 1) (τ : E →+* ℂ) [Decidable (τ ∈ Ψ.toCMType)] :
    Ψ τ = if τ ∈ Ψ.toCMType then 1 else 0 := by
  split_ifs with h
  · exact h
  · exact (Ψ.apply_eq_zero_or_eq_one τ).resolve_right h

variable [Finite (E →+* ℂ)]

open Classical in
/-- The generalized CM type of rank one of a CM type `Φ`: the sum of the embeddings in `Φ`. -/
noncomputable def ofCMType (Φ : CMType E) : GeneralizedCMType E 1 where
  toFinsupp := Finsupp.equivFunOnFinite.symm fun τ ↦ if τ ∈ Φ then 1 else 0
  apply_add_apply_star' τ := by
    simp only [Finsupp.coe_equivFunOnFinite_symm, CMType.star_mem_iff]
    split_ifs <;> simp

theorem ofCMType_apply (Φ : CMType E) (τ : E →+* ℂ) [Decidable (τ ∈ Φ)] :
    ofCMType Φ τ = if τ ∈ Φ then 1 else 0 := by
  simp only [ofCMType, coe_mk, Finsupp.coe_equivFunOnFinite_symm]
  congr

/-- The embeddings of a CM type are those with coefficient one in its generalized CM type. -/
@[simp]
theorem ofCMType_apply_eq_one_iff {Φ : CMType E} {τ : E →+* ℂ} : ofCMType Φ τ = 1 ↔ τ ∈ Φ := by
  classical
  rw [ofCMType_apply]
  split_ifs with h <;> simp [h]

@[simp]
theorem toCMType_ofCMType (Φ : CMType E) : (ofCMType Φ).toCMType = Φ :=
  CMType.ext fun _ ↦ ofCMType_apply_eq_one_iff

@[simp]
theorem ofCMType_toCMType (Ψ : GeneralizedCMType E 1) : ofCMType Ψ.toCMType = Ψ := by
  classical
  ext τ
  rw [ofCMType_apply, Ψ.apply_eq_ite τ]

/-- **Generalized CM types of rank one are CM types**, a CM type corresponding to the sum of its
embeddings. -/
noncomputable def equivCMType : GeneralizedCMType E 1 ≃ CMType E where
  toFun := toCMType
  invFun := ofCMType
  left_inv := ofCMType_toCMType
  right_inv := toCMType_ofCMType

@[simp]
theorem equivCMType_apply (Ψ : GeneralizedCMType E 1) : equivCMType Ψ = Ψ.toCMType :=
  (rfl)

@[simp]
theorem equivCMType_symm_apply (Φ : CMType E) : equivCMType.symm Φ = ofCMType Φ :=
  (rfl)

end RankOne

/-! ### The action of `Aut(ℂ)` -/

section Action

variable [CMType.StarCompCommute E]

/-- `σ ∈ Aut(ℂ)` sends `Ψ = ∑_τ r_τ τ` to `σΨ = ∑_τ r_τ (σ ∘ τ)`, whose coefficient at `ψ` is
that of `Ψ` at `σ⁻¹ ∘ ψ`. -/
noncomputable instance : SMul (RingAut ℂ) (GeneralizedCMType E N) where
  smul σ Ψ :=
    { toFinsupp := Ψ.toFinsupp.equivMapDomain (RingAut.toPermRingHom E ℂ σ)
      apply_add_apply_star' ψ := by
        simp only [Finsupp.equivMapDomain_apply, RingAut.toPermRingHom_symm_apply,
          RingEquiv.toRingHom_eq_coe, ← CMType.StarCompCommute.star_comp]
        exact Ψ.apply_add_apply_star _ }

/-- The underlying `Finsupp` of `σΨ` is that of `Ψ` transported along postcomposition with `σ`. -/
private theorem toFinsupp_smul (σ : RingAut ℂ) (Ψ : GeneralizedCMType E N) :
    (σ • Ψ).toFinsupp = Ψ.toFinsupp.equivMapDomain (RingAut.toPermRingHom E ℂ σ) :=
  rfl

/-- The coefficient of `σΨ` at `ψ` is that of `Ψ` at the inverse permutation applied to `ψ`. -/
private theorem smul_apply_eq_symm_apply (σ : RingAut ℂ) (Ψ : GeneralizedCMType E N)
    (ψ : E →+* ℂ) : (σ • Ψ) ψ = Ψ ((RingAut.toPermRingHom E ℂ σ).symm ψ) :=
  Finsupp.equivMapDomain_apply _ _ _

/-- The coefficient of `σΨ` at `ψ` is the coefficient of `Ψ` at `σ⁻¹ ∘ ψ`. -/
theorem smul_apply (σ : RingAut ℂ) (Ψ : GeneralizedCMType E N) (ψ : E →+* ℂ) :
    (σ • Ψ) ψ = Ψ ((σ.symm : ℂ →+* ℂ).comp ψ) := by
  rw [smul_apply_eq_symm_apply, RingAut.toPermRingHom_symm_apply, RingEquiv.toRingHom_eq_coe]

/-- **Galois transport of coefficients**: `(σΨ)(σ ∘ τ) = Ψ(τ)`. -/
@[simp]
theorem smul_apply_comp (σ : RingAut ℂ) (Ψ : GeneralizedCMType E N) (τ : E →+* ℂ) :
    (σ • Ψ) ((σ : ℂ →+* ℂ).comp τ) = Ψ τ := by
  rw [smul_apply_eq_symm_apply, ← RingEquiv.toRingHom_eq_coe, ← RingAut.toPermRingHom_apply,
    Equiv.symm_apply_apply]

/-- The action `σΨ = ∑_τ r_τ (σ ∘ τ)` of `Aut(ℂ)` on generalized CM types. -/
noncomputable instance : MulAction (RingAut ℂ) (GeneralizedCMType E N) where
  one_smul Ψ := toFinsupp_injective <| by
    rw [toFinsupp_smul, map_one, Equiv.Perm.one_def, Finsupp.equivMapDomain_refl]
  mul_smul σ σ' Ψ := toFinsupp_injective <| by
    rw [toFinsupp_smul, toFinsupp_smul, toFinsupp_smul, map_mul, Equiv.Perm.mul_def,
      Finsupp.equivMapDomain_trans]

/-- `σ` fixes `Ψ` exactly when `Ψ(σ ∘ τ) = Ψ(τ)` for every embedding `τ`. -/
theorem smul_eq_self_iff {σ : RingAut ℂ} {Ψ : GeneralizedCMType E N} :
    σ • Ψ = Ψ ↔ ∀ τ : E →+* ℂ, Ψ ((σ : ℂ →+* ℂ).comp τ) = Ψ τ := by
  refine ⟨fun h τ ↦ ?_, fun h ↦ ext fun ψ ↦ ?_⟩
  · conv_rhs => rw [← smul_apply_comp σ Ψ τ, h]
  · rw [smul_apply_eq_symm_apply, ← h, ← RingEquiv.toRingHom_eq_coe,
      ← RingAut.toPermRingHom_apply, Equiv.apply_symm_apply]

/-- Complex conjugation sends `Ψ` to its conjugate type: the coefficient of `conj • Ψ` at `ψ` is
that of `Ψ` at `conj ∘ ψ`. -/
@[simp]
theorem starRingAut_smul_apply (Ψ : GeneralizedCMType E N) (ψ : E →+* ℂ) :
    ((starRingAut : RingAut ℂ) • Ψ) ψ = Ψ (star ψ) := by
  have h : ((starRingAut : RingAut ℂ).symm : ℂ →+* ℂ).comp ψ = star ψ :=
    RingHom.ext fun _ ↦ by simp [RingEquiv.symm_apply_eq, RingHom.star_apply]
  rw [smul_apply, h]

/-- The CM type of `σΨ` is `σ` applied to the CM type of `Ψ`. -/
@[simp]
theorem toCMType_smul (σ : RingAut ℂ) (Ψ : GeneralizedCMType E 1) :
    (σ • Ψ).toCMType = σ • Ψ.toCMType := by
  ext ψ
  rw [mem_toCMType, smul_apply, CMType.mem_smul, mem_toCMType]

/-- The generalized CM type of `σΦ` is `σ` applied to that of `Φ`. -/
@[simp]
theorem ofCMType_smul [Finite (E →+* ℂ)] (σ : RingAut ℂ) (Φ : CMType E) :
    ofCMType (σ • Φ) = σ • ofCMType Φ := by
  rw [← toCMType_ofCMType Φ, ← toCMType_smul, ofCMType_toCMType, toCMType_ofCMType]

end Action

/-! ### The type `NΦ - τ + conj ∘ τ` -/

section NsmulSubAddStar

variable [Finite (E →+* ℂ)]

open Classical in
/-- The coefficients of the formal sum `NΦ - τ + conj ∘ τ`. -/
private theorem nsmulSubAddStar_aux_apply (Φ : CMType E) (τ : E →+* ℂ) (N : ℕ) (ψ : E →+* ℂ) :
    (N • (ofCMType Φ).toFinsupp - Finsupp.single τ 1 + Finsupp.single (star τ) 1 :
      (E →+* ℂ) →₀ ℕ) ψ =
      N * (if ψ ∈ Φ then 1 else 0) - (if ψ = τ then 1 else 0) +
        (if ψ = star τ then 1 else 0) := by
  simp only [add_apply, Finsupp.tsub_apply, _root_.smul_apply, coe_toFinsupp, ofCMType_apply,
    Finsupp.single_apply, smul_eq_mul]

/-- For a CM type `Φ` on a ring with finitely many complex embeddings, containing the embedding
`τ`, and `N ≥ 1`, the **generalized CM type `NΦ - τ + conj ∘ τ` of rank `N`**: its coefficient is
`N - 1` at `τ`, `1` at `star τ`, and `N` or `0` at every other embedding according as it lies in
`Φ`. -/
noncomputable def nsmulSubAddStar (Φ : CMType E) {τ : E →+* ℂ} (hτ : τ ∈ Φ) (N : ℕ)
    (hN : N ≠ 0) : GeneralizedCMType E N where
  toFinsupp := N • (ofCMType Φ).toFinsupp - Finsupp.single τ 1 + Finsupp.single (star τ) 1
  apply_add_apply_star' ψ := by
    classical
    have hne := Φ.ringHom_star_ne_self τ
    have hτ' : star τ ∉ Φ := (Φ.star_mem_iff τ).not_left.mpr hτ
    rw [nsmulSubAddStar_aux_apply, nsmulSubAddStar_aux_apply, CMType.star_mem_iff, star_inj]
    by_cases h₁ : ψ = τ
    · subst h₁
      simp only [hτ, hne, hne.symm, ite_true, ite_false, not_true_eq_false]
      omega
    by_cases h₂ : ψ = star τ
    · subst h₂
      simp only [hτ', h₁, star_star, ite_true, ite_false, not_false_eq_true]
      omega
    have h₃ : star ψ ≠ τ := fun h ↦ h₂ (by rw [← h, star_star])
    simp only [h₁, h₂, h₃, ite_false]
    split_ifs <;> simp

/-- The formal sum of `nsmulSubAddStar Φ hτ N hN` is `NΦ - τ + conj ∘ τ`. -/
theorem toFinsupp_nsmulSubAddStar (Φ : CMType E) {τ : E →+* ℂ} (hτ : τ ∈ Φ) (N : ℕ)
    (hN : N ≠ 0) : (nsmulSubAddStar Φ hτ N hN).toFinsupp =
      N • (ofCMType Φ).toFinsupp - Finsupp.single τ 1 + Finsupp.single (star τ) 1 :=
  (rfl)

/-- The coefficient of `NΦ - τ + conj ∘ τ` at `τ` is `N - 1`. -/
@[simp]
theorem nsmulSubAddStar_apply_self (Φ : CMType E) {τ : E →+* ℂ} (hτ : τ ∈ Φ) (N : ℕ)
    (hN : N ≠ 0) : nsmulSubAddStar Φ hτ N hN τ = N - 1 := by
  classical
  rw [← coe_toFinsupp, toFinsupp_nsmulSubAddStar, nsmulSubAddStar_aux_apply]
  simp [hτ, (Φ.ringHom_star_ne_self τ).symm]

/-- The coefficient of `NΦ - τ + conj ∘ τ` at `conj ∘ τ` is `1`. -/
@[simp]
theorem nsmulSubAddStar_apply_star_self (Φ : CMType E) {τ : E →+* ℂ} (hτ : τ ∈ Φ) (N : ℕ)
    (hN : N ≠ 0) : nsmulSubAddStar Φ hτ N hN (star τ) = 1 := by
  rw [apply_star, nsmulSubAddStar_apply_self]
  omega

/-- Away from `τ` and `conj ∘ τ`, the coefficient of `NΦ - τ + conj ∘ τ` is `N` on `Φ` and `0` off
`Φ`. -/
theorem nsmulSubAddStar_apply_of_ne (Φ : CMType E) {τ : E →+* ℂ} (hτ : τ ∈ Φ) (N : ℕ)
    (hN : N ≠ 0) {ψ : E →+* ℂ} (h₁ : ψ ≠ τ) (h₂ : ψ ≠ star τ) [Decidable (ψ ∈ Φ)] :
    nsmulSubAddStar Φ hτ N hN ψ = if ψ ∈ Φ then N else 0 := by
  classical
  rw [← coe_toFinsupp, toFinsupp_nsmulSubAddStar, nsmulSubAddStar_aux_apply]
  simp only [h₁, h₂, ite_false]
  split_ifs <;> simp

end NsmulSubAddStar

end GeneralizedCMType

end TauCeti
