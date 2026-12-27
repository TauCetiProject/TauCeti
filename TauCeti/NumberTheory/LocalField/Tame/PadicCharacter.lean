/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Nat.Prime.Basic
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.LocalField.RootsOfUnity.AlgebraicClosure
public import TauCeti.NumberTheory.LocalField.Tame.Quotient
public import TauCeti.RingTheory.RootsOfUnity.PadicTateTwist
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# The `ℓ`-adic tame character

Let `K` be a nonarchimedean local field with residue characteristic `p` and residue field of order
`q`, and let `I_K` be its inertia group. The tame character
`I_K → ℤ̂^{(p')}(1) = lim_{p ∤ m} μ_m(K^{alg})`, `σ ↦ (σ(π^{1/m})/π^{1/m})_m`, identifies the tame
inertia group `I_K/P_K` with `ℤ̂^{(p')}(1)`, which as a profinite group is `∏_{ℓ ≠ p} ℤ_ℓ`. This
file specializes it at a single `ℓ` prime to `p`: keeping only the components at the powers
`ℓ ^ n` gives the **`ℓ`-adic tame character**

`t_ℓ : I_K →ₜ* ℤ_ℓ(1) = lim_n μ_{ℓ ^ n}(K^{alg})`, `σ ↦ (σ(π^{1/ℓ^n})/π^{1/ℓ^n})_n`.

It inherits from the tame character:

* its independence of the uniformizer `π` and of the chosen roots `π^{1/ℓ^n}`;
* surjectivity, since the tame character is onto at every finite level and `I_K` is compact;
* triviality on wild inertia; more precisely, `σ ∈ I_K` has trivial `ℓ`-adic tame character
  exactly when it fixes every `ℓ ^ n`-th root of `π`;
* the twist: conjugation by `g ∈ G_K` acts on `ℤ_ℓ(1)` through the action of `g` on the
  `ℓ`-power roots of unity, so that conjugation by an arithmetic Frobenius lift is `x ↦ x ^ q`.

Taken over all `ℓ ≠ p` together, the `ℓ`-adic components identify `ℤ̂^{(p')}(1)` with
`∏_{ℓ ≠ p} ℤ_ℓ(1)`, and each `ℤ_ℓ(1)` is noncanonically `ℤ_ℓ`, so tame inertia `I_K/P_K` is
isomorphic, as a topological group, to `∏_{ℓ ≠ p} ℤ_ℓ`. The isomorphism depends on a choice of a
generator of each `ℤ_ℓ(1)`; the Frobenius twist is not visible in it.

## Main definitions

* `TauCeti.inertiaPadicTameCharacter K hℓ`: the `ℓ`-adic tame character
  `I_K →ₜ* ℤ_ℓ(1)`, written multiplicatively, for `ℓ` prime to `p`.

## Main results

* `TauCeti.coe_proj_inertiaPadicTameCharacter_apply`: its level-`n` component at `σ` is `σ(α)/α`
  for every root `α` of `X ^ (ℓ ^ n) − π`, for any uniformizer `π`.
* `TauCeti.inertiaPadicTameCharacter_surjective`: it is surjective.
* `TauCeti.inertiaPadicTameCharacter_eq_one_iff`: its kernel consists of the elements of inertia
  fixing every `ℓ ^ n`-th root of a uniformizer.
* `TauCeti.inertiaPadicTameCharacter_eq_one_of_mem_wildInertiaSubgroup`: it is trivial on wild
  inertia.
* `TauCeti.inertiaPadicTameCharacter_conj`: it is equivariant for conjugation by `G_K` and the
  Galois action on `ℤ_ℓ(1)`, for a prime `ℓ`.
* `TauCeti.inertiaPadicTameCharacter_conjNormal`: the same result with `MulAut.conjNormal` and the
  cyclotomic character, which gives the Galois action on `ℤ_ℓ(1)`.
* `TauCeti.IsArithFrobeniusLift.inertiaPadicTameCharacter_conj`: conjugation by an arithmetic
  Frobenius lift raises it to the `q`-th power.
* `TauCeti.IsArithFrobeniusLift.inertiaPadicTameCharacter_conjNormal`: the same result, for the
  automorphism `MulAut.conjNormal` of inertia.
* `TauCeti.hasUnitProOrder_ker_inertiaPadicTameCharacter`: its kernel has pro-order prime to `ℓ`,
  for a prime `ℓ`.
* `TauCeti.nonempty_continuousMulEquiv_piPadicInt`: tame inertia `I_K/P_K` is isomorphic, as a
  topological group, to `∏_{ℓ ≠ p} ℤ_ℓ`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, (7.5.2).
* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §2.
-/

public section

noncomputable section

namespace TauCeti

open PadicTateTwist _root_.ValuativeRel

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {ℓ : ℕ}

/-- **The `ℓ`-adic tame character** of `K`, for `ℓ` prime to the residue characteristic `p`: the
continuous homomorphism `I_K →ₜ* ℤ_ℓ(1)`, written multiplicatively, sending `σ` to
`(σ(π^{1/ℓ^n})/π^{1/ℓ^n})_n` for a uniformizer `π` and any `ℓ ^ n`-th roots `π^{1/ℓ^n}` of it
(`TauCeti.coe_proj_inertiaPadicTameCharacter_apply`). It is the specialization at `ℓ` of the tame
character `I_K →ₜ* ℤ̂^{(p')}(1)`. -/
def inertiaPadicTameCharacter (hℓ : ℓ.Coprime (ringChar 𝓀[K])) :
    inertiaSubgroup K →ₜ* Multiplicative (PadicTateTwist ℓ (AlgebraicClosure K)) :=
  have : NeZero ℓ := ⟨ne_zero_of_coprime_ringChar hℓ⟩
  (PrimeToPTateModule.toPadicTateTwist ℓ hℓ).comp (inertiaTameCharacter K)

variable {K} {hℓ : ℓ.Coprime (ringChar 𝓀[K])}

/-- The `ℓ`-adic tame character is the `ℓ`-adic component of the tame character. -/
theorem inertiaPadicTameCharacter_apply [NeZero ℓ] (σ : inertiaSubgroup K) :
    inertiaPadicTameCharacter K hℓ σ =
      PrimeToPTateModule.toPadicTateTwist ℓ hℓ (inertiaTameCharacter K σ) :=
  (rfl)

/-- **The `ℓ`-adic tame character at level `n`.** For a uniformizer `π` of `K` and any root `α` of
`X ^ (ℓ ^ n) − π`, the `ℓ ^ n`-th roots-of-unity component of the `ℓ`-adic tame character at
`σ ∈ I_K` is `σ(α)/α`. -/
theorem coe_proj_inertiaPadicTameCharacter_apply {σ : Gal(AlgebraicClosure K/K)}
    (hσ : σ ∈ inertiaSubgroup K) {π : Kˣ} (hπ : IsUniformizer K π) (n : ℕ)
    {α : AlgebraicClosure K} (hα : α ^ ℓ ^ n = algebraMap K (AlgebraicClosure K) π) :
    (((proj n (inertiaPadicTameCharacter K hℓ ⟨σ, hσ⟩).toAdd).toMul :
      (AlgebraicClosure K)ˣ) : AlgebraicClosure K) = σ α / α := by
  have : NeZero ℓ := ⟨ne_zero_of_coprime_ringChar hℓ⟩
  rw [inertiaPadicTameCharacter_apply, PrimeToPTateModule.proj_toPadicTateTwist, toMul_ofMul]
  exact coe_proj_inertiaTameCharacter_apply hσ hπ _ hα

variable (K hℓ) in
/-- **The `ℓ`-adic tame character is surjective**: it is onto at each finite level, because the
tame character is (`TauCeti.proj_inertiaTameCharacter_surjective`), and `I_K` is compact. -/
theorem inertiaPadicTameCharacter_surjective :
    Function.Surjective (inertiaPadicTameCharacter K hℓ) := by
  have : NeZero ℓ := ⟨ne_zero_of_coprime_ringChar hℓ⟩
  have : CompactSpace (inertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup K).isCompact
  have h := TateModule.surjective_of_forall_surjective_proj
    (f := fun σ ↦ (inertiaPadicTameCharacter K hℓ σ).toAdd)
    (continuous_toAdd.comp (map_continuous _)) fun n y ↦ by
      obtain ⟨σ, hσ⟩ := proj_inertiaTameCharacter_surjective K
        ⟨ℓ ^ n, pow_ne_zero n (NeZero.ne ℓ), hℓ.pow_left n⟩
        (levelAddEquivRootsOfUnity n y).toMul
      refine ⟨σ, (levelAddEquivRootsOfUnity n).injective ?_⟩
      rw [← proj_def, inertiaPadicTameCharacter_apply, PrimeToPTateModule.proj_toPadicTateTwist]
      exact congrArg Additive.ofMul hσ
  exact fun y ↦ (h y.toAdd).imp fun _ ↦ congrArg Multiplicative.ofAdd

/-- Every tame generator projects to a topological generator of the `ℓ`-adic tame twist. -/
theorem topologicalClosure_zpowers_inertiaPadicTameCharacter_eq_top
    (hℓ : ℓ.Coprime (ringChar 𝓀[K])) {τ : inertiaSubgroup K}
    (hτ : (Subgroup.zpowers (inertiaTameCharacter K τ)).topologicalClosure = ⊤) :
    (Subgroup.zpowers (inertiaPadicTameCharacter K hℓ τ)).topologicalClosure = ⊤ := by
  have : NeZero ℓ := ⟨ne_zero_of_coprime_ringChar hℓ⟩
  let t := PrimeToPTateModule.toPadicTateTwist (E := AlgebraicClosure K) ℓ hℓ
  have hs : Function.Surjective t.toMonoidHom := by
    intro y
    obtain ⟨σ, hσ⟩ := inertiaPadicTameCharacter_surjective K hℓ y
    exact ⟨inertiaTameCharacter K σ, (inertiaPadicTameCharacter_apply σ).symm.trans hσ⟩
  have ht := hs.denseRange.topologicalClosure_map_subgroup t.continuous hτ
  rw [inertiaPadicTameCharacter_apply]
  rwa [MonoidHom.map_zpowers] at ht

/-- **The kernel of the `ℓ`-adic tame character**: `σ ∈ I_K` has trivial `ℓ`-adic tame character
exactly when it fixes every `ℓ ^ n`-th root of a uniformizer `π`, for every `n`. -/
theorem inertiaPadicTameCharacter_eq_one_iff {σ : Gal(AlgebraicClosure K/K)}
    (hσ : σ ∈ inertiaSubgroup K) {π : Kˣ} (hπ : IsUniformizer K π) :
    inertiaPadicTameCharacter K hℓ ⟨σ, hσ⟩ = 1 ↔
      ∀ (n : ℕ) (α : AlgebraicClosure K), α ^ ℓ ^ n = algebraMap K (AlgebraicClosure K) π →
        σ α = α := by
  have hne (n : ℕ) {α : AlgebraicClosure K}
      (hα : α ^ ℓ ^ n = algebraMap K (AlgebraicClosure K) π) : α ≠ 0 :=
    ne_zero_pow (pow_ne_zero n (ne_zero_of_coprime_ringChar hℓ)) (by simp [hα])
  constructor
  · intro h n α hα
    have h' := coe_proj_inertiaPadicTameCharacter_apply (hℓ := hℓ) hσ hπ n hα
    rwa [h, toAdd_one, map_zero, toMul_zero, OneMemClass.coe_one, Units.val_one, eq_comm,
      div_eq_one_iff_eq (hne n hα)] at h'
  · intro h
    refine Multiplicative.toAdd.injective <| PadicTateTwist.ext fun n ↦ ?_
    refine Additive.toMul.injective <| Subtype.ext <| Units.ext ?_
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) π)
      (pow_pos (Nat.pos_of_ne_zero (ne_zero_of_coprime_ringChar hℓ)) n)
    rw [coe_proj_inertiaPadicTameCharacter_apply hσ hπ n hα, h n α hα, div_self (hne n hα)]
    simp

/-- **The `ℓ`-adic tame character is trivial on wild inertia**, as the tame character is
(`TauCeti.inertiaTameCharacter_eq_one_iff`). -/
theorem inertiaPadicTameCharacter_eq_one_of_mem_wildInertiaSubgroup
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K)
    (hσ' : σ ∈ wildInertiaSubgroup K) : inertiaPadicTameCharacter K hℓ ⟨σ, hσ⟩ = 1 := by
  have : NeZero ℓ := ⟨ne_zero_of_coprime_ringChar hℓ⟩
  rw [inertiaPadicTameCharacter_apply, (inertiaTameCharacter_eq_one_iff hσ).2 hσ', map_one]

/-- **The `ℓ`-adic tame character is `G_K`-equivariant**, for a prime `ℓ`: conjugating an element
of inertia by `g ∈ G_K` applies to its `ℓ`-adic tame character the Galois representation of `g`
on `ℤ_ℓ(1)`, that is, `g` acting on the `ℓ`-power roots of unity. This is the twist `(1)` in
`ℤ_ℓ(1)`. -/
theorem inertiaPadicTameCharacter_conj [Fact ℓ.Prime] (g : Gal(AlgebraicClosure K/K))
    {σ : Gal(AlgebraicClosure K/K)} (hσ : σ ∈ inertiaSubgroup K) :
    inertiaPadicTameCharacter K hℓ ⟨g * σ * g⁻¹, (inertiaSubgroup_normal K).conj_mem σ hσ g⟩ =
      .ofAdd (galoisRepresentation g (inertiaPadicTameCharacter K hℓ ⟨σ, hσ⟩).toAdd) := by
  rw [inertiaPadicTameCharacter_apply, inertiaTameCharacter_conj,
    PrimeToPTateModule.toPadicTateTwist_smul, inertiaPadicTameCharacter_apply]

/-- Conjugation by `w ∈ G_K` multiplies the `ℓ`-adic tame character, with values in the
`ℤ_ℓ`-module `ℤ_ℓ(1)`, by the cyclotomic character of `w`. -/
theorem inertiaPadicTameCharacter_conjNormal [Fact ℓ.Prime]
    (w : Field.absoluteGaloisGroup K) (σ : inertiaSubgroup K) :
    inertiaPadicTameCharacter K hℓ (MulAut.conjNormal w σ) =
      .ofAdd ((localCyclotomicCharacter ℓ K w : ℤ_[ℓ]) •
        (inertiaPadicTameCharacter K hℓ σ).toAdd) := by
  rw [localCyclotomicCharacter_apply]
  -- `Field.absoluteGaloisGroup K` is `Gal(AlgebraicClosure K/K)` by definition.
  exact (congrArg _ (Subtype.ext (MulAut.conjNormal_apply w σ))).trans <|
    (inertiaPadicTameCharacter_conj w σ.property).trans <|
      congrArg Multiplicative.ofAdd ((galoisRepresentation_apply (F := K) _ _).trans
        (smul_eq_cyclotomicCharacter_smul _ _))

/-- **Conjugation by a Frobenius lift is the `q`-th power on the `ℓ`-adic tame character**: for an
arithmetic Frobenius lift `φ` and `σ ∈ I_K`, `t_ℓ(φ σ φ⁻¹) = t_ℓ(σ) ^ q`, since `φ` raises every
root of unity of order prime to `p` to the `q`-th power. -/
theorem IsArithFrobeniusLift.inertiaPadicTameCharacter_conj {φ : Gal(AlgebraicClosure K/K)}
    (hφ : IsArithFrobeniusLift K φ) {σ : Gal(AlgebraicClosure K/K)}
    (hσ : σ ∈ inertiaSubgroup K) :
    inertiaPadicTameCharacter K hℓ ⟨φ * σ * φ⁻¹, (inertiaSubgroup_normal K).conj_mem σ hσ φ⟩ =
      inertiaPadicTameCharacter K hℓ ⟨σ, hσ⟩ ^ Nat.card 𝓀[K] := by
  have : NeZero ℓ := ⟨ne_zero_of_coprime_ringChar hℓ⟩
  rw [inertiaPadicTameCharacter_apply, inertiaTameCharacter_conj, hφ.smul_eq_pow, map_pow,
    inertiaPadicTameCharacter_apply]

/-- Conjugation by an arithmetic Frobenius lift `φ`, as the automorphism `MulAut.conjNormal φ` of
inertia, is the `q`-th power on the `ℓ`-adic tame character. -/
theorem IsArithFrobeniusLift.inertiaPadicTameCharacter_conjNormal {φ : Field.absoluteGaloisGroup K}
    (hφ : IsArithFrobeniusLift K φ) (σ : inertiaSubgroup K) :
    inertiaPadicTameCharacter K hℓ (MulAut.conjNormal φ σ) =
      inertiaPadicTameCharacter K hℓ σ ^ Nat.card 𝓀[K] :=
  -- `Field.absoluteGaloisGroup K` is `Gal(AlgebraicClosure K/K)` by definition.
  (congrArg _ (Subtype.ext (MulAut.conjNormal_apply φ σ))).trans
    (hφ.inertiaPadicTameCharacter_conj σ.property)

/-! ### The pro-order of the kernel -/

variable (K) in
/-- The image of `ker t_ℓ` in tame inertia is `ℓ`-divisible: up to wild inertia, each element of the
kernel of the `ℓ`-adic tame character is the `ℓ`-th power of an element of the kernel. -/
private theorem exists_inertiaTameCharacter_pow_eq [Fact ℓ.Prime] {hℓ : ℓ.Coprime (ringChar 𝓀[K])}
    {σ : inertiaSubgroup K} (hσ : inertiaPadicTameCharacter K hℓ σ = 1) :
    ∃ τ, inertiaPadicTameCharacter K hℓ τ = 1 ∧
      inertiaTameCharacter K τ ^ ℓ = inertiaTameCharacter K σ := by
  obtain ⟨y, hy⟩ := PrimeToPTateModule.exists_pow_pow_eq_of_toPadicTateTwist_eq_one
    ((inertiaPadicTameCharacter_apply σ).symm.trans hσ) 1
  obtain ⟨τ, rfl⟩ := inertiaTameCharacter_surjective K y
  rw [pow_one] at hy
  refine ⟨τ, Multiplicative.toAdd.injective ?_, hy⟩
  -- `ℤ_ℓ(1)` is torsion-free.
  have h := congrArg Multiplicative.toAdd hσ
  rw [inertiaPadicTameCharacter_apply, ← hy, map_pow, ← inertiaPadicTameCharacter_apply, toAdd_pow,
    toAdd_one, ← Nat.cast_smul_eq_nsmul ℤ_[ℓ]] at h
  exact (smul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)

/-- The iterated `p`-th powers of an element of wild inertia tend to `1`. -/
private theorem tendsto_pow_ringChar_pow {σ : inertiaSubgroup K}
    (hσ : inertiaTameCharacter K σ = 1) :
    Filter.Tendsto (fun n ↦ σ ^ ringChar 𝓀[K] ^ n) Filter.atTop (nhds 1) := by
  have : CompactSpace (wildInertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_wildInertiaSubgroup K).isCompact
  have hlim := (isProP_wildInertiaSubgroup (K := K) (ringChar 𝓀[K])).tendsto_pow_pow
    ⟨σ, (inertiaTameCharacter_eq_one_iff σ.property).1 hσ⟩
  rw [tendsto_subtype_rng] at hlim ⊢
  simpa using hlim

variable (K) in
/-- **The kernel of the `ℓ`-adic tame character has pro-order prime to `ℓ`**, for a prime `ℓ`
different from the residue characteristic: every finite continuous quotient of `ker t_ℓ` has order
prime to `ℓ`. The kernel is an extension of `∏_{ℓ' ≠ ℓ, p} ℤ_ℓ'` by the pro-`p` group `P_K`. -/
theorem hasUnitProOrder_ker_inertiaPadicTameCharacter [Fact ℓ.Prime]
    (hℓ : ℓ.Coprime (ringChar 𝓀[K])) :
    HasUnitProOrder ℤ_[ℓ] (inertiaPadicTameCharacter K hℓ).ker := by
  have : CompactSpace (inertiaSubgroup K) :=
    isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup K).isCompact
  have : CompactSpace (inertiaPadicTameCharacter K hℓ).ker := isCompact_iff_compactSpace.1
    (inertiaPadicTameCharacter K hℓ).isClosed_ker.isCompact
  set D := (inertiaPadicTameCharacter K hℓ).ker
  have hmem {σ : inertiaSubgroup K} : σ ∈ D ↔ inertiaPadicTameCharacter K hℓ σ = 1 :=
    MonoidHom.mem_ker
  refine hasUnitProOrder_iff.2 fun N ↦ ?_
  have : Finite (D ⧸ N.toSubgroup) := N.toSubgroup.quotient_finite_of_isOpen N.isOpen'
  let W : Subgroup (D ⧸ N.toSubgroup) :=
    ((inertiaTameCharacter K).toMonoidHom.comp D.subtype).ker.map (QuotientGroup.mk' N.toSubgroup)
  have hW : W.Normal := Subgroup.Normal.map inferInstance _ (QuotientGroup.mk'_surjective _)
  -- Modulo the image `W` of wild inertia, the finite quotient is `ℓ`-divisible.
  have hsurj : Function.Surjective fun x : (D ⧸ N.toSubgroup) ⧸ W ↦ x ^ ℓ := by
    intro x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨τ, hτ, h⟩ := exists_inertiaTameCharacter_pow_eq K (hmem.1 σ.property)
    obtain ⟨τ, rfl⟩ : ∃ τ' : D, τ'.val = τ := ⟨⟨τ, hmem.2 hτ⟩, rfl⟩
    refine ⟨QuotientGroup.mk (QuotientGroup.mk τ), ?_⟩
    simp only [← QuotientGroup.mk_pow]
    refine QuotientGroup.eq.2 (Subgroup.mem_map_of_mem (QuotientGroup.mk' N.toSubgroup)
      (x := (τ ^ ℓ)⁻¹ * σ) (MonoidHom.mem_ker.2 ?_))
    rw [map_mul, map_inv, map_pow, inv_mul_eq_one]
    exact h
  -- So an element of order `ℓ` would be in `W`, whose elements have `p`-power order.
  have hx : ¬ ℓ ∣ Nat.card (D ⧸ N.toSubgroup) := fun hdvd ↦ by
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' ℓ hdvd
    have hxW : x ∈ W := by
      refine (QuotientGroup.eq_one_iff x).1 (Finite.injective_iff_surjective.2 hsurj ?_)
      simp only [one_pow, ← QuotientGroup.mk_pow, ← hx, pow_orderOf_eq_one, QuotientGroup.mk_one]
    obtain ⟨σ, hσ, rfl⟩ := hxW
    have hlim : Filter.Tendsto (fun n ↦ σ ^ ringChar 𝓀[K] ^ n) Filter.atTop (nhds 1) := by
      rw [tendsto_subtype_rng]
      simpa using tendsto_pow_ringChar_pow (MonoidHom.mem_ker.1 hσ)
    obtain ⟨n, hn⟩ := (hlim.eventually (N.isOpen'.mem_nhds N.one_mem)).exists
    have h : (QuotientGroup.mk' N.toSubgroup σ) ^ ringChar 𝓀[K] ^ n = 1 := by
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).2 hn
    exact (Fact.out : ℓ.Prime).ne_one
      (Nat.Coprime.eq_one_of_dvd (hℓ.pow_right n) (hx ▸ orderOf_dvd_of_pow_eq_one h))
  exact PadicInt.isUnit_natCast_of_coprime ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hx)

/-! ### Tame inertia as a product of `ℓ`-adic integers -/

variable (K) in
/-- **Tame inertia is `∏_{ℓ ≠ p} ℤ_ℓ`**: the tame inertia group `I_K/P_K` is isomorphic, as a
topological group, to the product of the additive groups of `ℓ`-adic integers over the primes `ℓ`
different from the residue characteristic `p`. Up to a choice of an isomorphism `ℤ_ℓ(1) ≃ ℤ_ℓ` for
each `ℓ` (`TauCeti.PadicTateTwist.nonempty_continuousAddEquiv`), it is the tame character
`I_K/P_K ≃ ℤ̂^{(p')}(1)` (`TauCeti.quotientWildInertiaSubgroupEquiv`) followed by the
decomposition of `ℤ̂^{(p')}(1)` into its `ℓ`-adic components
(`TauCeti.PrimeToPTateModule.continuousMulEquivPiPadicTateTwist`). -/
theorem nonempty_continuousMulEquiv_piPadicInt :
    Nonempty (inertiaSubgroup K ⧸ (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K) ≃ₜ*
      Multiplicative (∀ ℓ : {ℓ : Nat.Primes // (ℓ : ℕ) ≠ ringChar 𝓀[K]}, ℤ_[ℓ])) := by
  have hp := CharP.prime_ringChar 𝓀[K]
  have hroots (ℓ : {ℓ : Nat.Primes // (ℓ : ℕ) ≠ ringChar 𝓀[K]}) (n : ℕ) :
      HasEnoughRootsOfUnity (AlgebraicClosure K) ((ℓ : ℕ) ^ n) :=
    hasEnoughRootsOfUnity_algebraicClosure_of_coprime_ringChar K
      (((Nat.coprime_primes ℓ.val.property hp).2 ℓ.property).pow_left n)
  let φ (ℓ : {ℓ : Nat.Primes // (ℓ : ℕ) ≠ ringChar 𝓀[K]}) :
      PadicTateTwist ℓ (AlgebraicClosure K) ≃ₜ+ ℤ_[ℓ] :=
    have := hroots ℓ
    (nonempty_continuousAddEquiv (ℓ : ℕ) (AlgebraicClosure K)).some
  exact ⟨(quotientWildInertiaSubgroupEquiv K).trans <|
    (PrimeToPTateModule.continuousMulEquivPiPadicTateTwist _ _).trans <|
    (PrimeToPTateModule.piPadicTateTwistReindex _ hp).trans <|
    ({ MulEquiv.piCongrRight fun ℓ ↦ (φ ℓ).toMultiplicative.toMulEquiv with
      continuous_toFun := continuous_pi fun ℓ ↦
        (φ ℓ).toMultiplicative.continuous.comp (continuous_apply ℓ)
      continuous_invFun := continuous_pi fun ℓ ↦
        (φ ℓ).toMultiplicative.symm.continuous.comp (continuous_apply ℓ) } :
      (∀ ℓ : {ℓ : Nat.Primes // (ℓ : ℕ) ≠ ringChar 𝓀[K]},
        Multiplicative (PadicTateTwist ℓ (AlgebraicClosure K))) ≃ₜ*
          ∀ ℓ : {ℓ : Nat.Primes // (ℓ : ℕ) ≠ ringChar 𝓀[K]}, Multiplicative ℤ_[ℓ]).trans <|
    (ContinuousMulEquiv.piMultiplicative _).symm⟩

end TauCeti
