/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.LubinTate
import TauCeti.NumberTheory.LocalField.Unramified.Completion.AlgebraicClosure
import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
import TauCeti.RingTheory.FormalGroup.LubinTate.Character.ChangeOfUniformizer
import TauCeti.RingTheory.LocalRing.Frobenius.Lift

/-!
# The explicit Lubin–Tate reciprocity law

Let `K` be a nonarchimedean local field, of any characteristic, `π` a uniformizer of `K` and `f` a
Lubin–Tate polynomial for `π`. This file proves the explicit reciprocity law of Lubin and Tate: for
an integer `n` and a unit `u` of `𝒪[K]`, the Artin symbol of `π ^ n u` acts on the torsion points of
the Lubin–Tate module of `f` as `[u⁻¹]_f`. In terms of the Lubin–Tate character this is

`χ_π(Art(π ^ n u)) = u⁻¹`.

The local Artin map `Art : Kˣ → G_K^ab` is normalized to send uniformizers to arithmetic Frobenius
lifts. For `K = ℚ_[p]` and `f = (1 + X) ^ p - 1` the law is the formula
`TauCeti.ClassFieldTheory.abelianizedLocalCyclotomicCharacter_artinMap_padic` for the cyclotomic
character.

The proof compares two uniformizers `π` and `ϖ = v π`. A Frobenius lift `σ` satisfies
`χ_ϖ(σ) = v χ_π(σ)`, because the two Lubin–Tate modules become isomorphic over the integers of the
completed maximal unramified extension, by an isomorphism `θ` with `θ^φ = θ ∘ [v]_f`
(`TauCeti.IsLubinTatePolynomial.character_eq_mul_character`). A lift of `Art(ϖ)` is a Frobenius lift
on which `χ_ϖ` is trivial, and `χ_π(Art(π)) = 1`; so `χ_π(Art(v)) = v⁻¹`.

## Main results

* `TauCeti.ClassFieldTheory.lubinTateCharacter_mk_eq_mul_of_isArithFrobeniusLift`:
  `χ_{v π}(σ) = v χ_π(σ)` for a Frobenius lift `σ`.
* `TauCeti.ClassFieldTheory.lubinTateCharacter_artinMap_unitsProdHom`: `χ_π(Art(π ^ n u)) = u⁻¹`.
* `TauCeti.ClassFieldTheory.artinMap_apply_lubinTate_root`: the Artin symbol of `π ^ n u` sends a
  torsion point `t` to `[u⁻¹]_f(t)`, stated with a polynomial congruent to `[u⁻¹]_f`.
* `TauCeti.ClassFieldTheory.artinMap_fixes_lubinTate_roots_iff`: the Artin symbol of `x` fixes the
  roots of the `m`-th iterate of `f` exactly when `x ∈ π ^ ℤ · U(K,m)`.

## References

* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. 81
  (1965), 380–387, §2, Lemma 2, Theorem 3 and its corollary.
* J.-P. Serre, *Local class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Academic Press (1967), §3.
-/

public section

open Polynomial IsLocalRing ValuativeRel

namespace TauCeti.ClassFieldTheory

open LubinTate MaxUnramifiedCompletion

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {π ϖ : 𝒪[K]} {f g : 𝒪[K][X]}

/-- The comparison of `χ_π` and `χ_ϖ` on `σ`, given an extension `τ` of `σ` to a field `Ω` which
acts on the integers of `Breve K` as the Frobenius. -/
private theorem lubinTateCharacter_mk_eq_mul_of_commutes (hπ : Irreducible π) (hϖ : Irreducible ϖ)
    {v : 𝒪[K]ˣ} (hv : ϖ = v * π) {σ : Field.absoluteGaloisGroup K} {Ω : Type*} [Field Ω]
    [Algebra 𝒪[K] Ω] [Algebra 𝒪[Breve K] Ω] [IsScalarTower 𝒪[K] 𝒪[Breve K] Ω]
    (ι : AlgebraicClosure K →ₐ[𝒪[K]] Ω) {τ : Gal(Ω/𝒪[K])}
    (hτι : ∀ x, τ (ι x) = ι (DFunLike.coe (F := Gal(AlgebraicClosure K/K)) σ x))
    (hτ : ∀ x, τ (algebraMap 𝒪[Breve K] Ω x) = algebraMap 𝒪[Breve K] Ω (integerFrobenius K x)) :
    lubinTateCharacter hϖ (σ : Field.absoluteGaloisGroupAbelianization K) =
      v * lubinTateCharacter hπ (σ : Field.absoluteGaloisGroupAbelianization K) := by
  have : FaithfulSMul 𝒪[K] (AlgebraicClosure K) := .trans 𝒪[K] K _
  have : FaithfulSMul 𝒪[K] Ω := .of_injective ι ι.injective
  have hq : 2 ≤ Nat.card 𝓀[K] := Finite.one_lt_card
  have hf := isLubinTatePolynomial_uniformizerPolynomial hπ.not_isUnit hq
  have hg := isLubinTatePolynomial_uniformizerPolynomial hϖ.not_isUnit hq
  have hL := hf.splits_map_iterate_of_isSepClosed hπ (AlgebraicClosure K)
  have hL' := hg.splits_map_iterate_of_isSepClosed hϖ (AlgebraicClosure K)
  -- a unit `w` of `𝒪[Breve K]` with `φ(w) = v w`
  obtain ⟨p, n, _, _, hn, hφ⟩ := exists_residue_integerFrobenius_eq_pow K
  obtain ⟨w, hw⟩ := IsLocalRing.exists_units_map_eq_mul
    (φ := (integerFrobenius K : 𝒪[Breve K] →+* 𝒪[Breve K])) (IsNoetherian.noetherian _) hn hφ
    (Units.map (algebraMap 𝒪[K] 𝒪[Breve K]) v)
  rw [lubinTateCharacter_mk hϖ hg, lubinTateCharacter_mk hπ hf,
    ← hg.character_eq_of_commutes (K := K) (K' := 𝒪[K]) hϖ hL' (fun m ↦ (hL' m).of_algHom ι) ι hτι,
    ← hf.character_eq_of_commutes (K := K) (K' := 𝒪[K]) hπ hL (fun m ↦ (hL m).of_algHom ι) ι hτι]
  exact IsLubinTatePolynomial.character_eq_mul_character
    (φ := (integerFrobenius K : 𝒪[Breve K] →ₐ[𝒪[K]] 𝒪[Breve K]))
    (ψ := (integerFrobenius K : 𝒪[Breve K] →ₐ[𝒪[K]] 𝒪[Breve K])) hπ hf _ hϖ hg _
    hπ.algebraMap_integer_breve (residue_integerFrobenius (E := K)) hv hw hw hτ

/-- **Lubin–Tate characters of two uniformizers on a Frobenius lift.** If `ϖ = v π` for a unit `v`,
then `χ_ϖ(σ) = v χ_π(σ)` for every arithmetic Frobenius lift `σ`. -/
theorem lubinTateCharacter_mk_eq_mul_of_isArithFrobeniusLift (hπ : Irreducible π)
    (hϖ : Irreducible ϖ) {v : 𝒪[K]ˣ} (hv : ϖ = v * π) {σ : Field.absoluteGaloisGroup K}
    (hσ : IsArithFrobeniusLift K σ) :
    lubinTateCharacter hϖ (σ : Field.absoluteGaloisGroupAbelianization K) =
      v * lubinTateCharacter hπ (σ : Field.absoluteGaloisGroupAbelianization K) := by
  -- a common extension `τ` of `σ` and of the Frobenius of `Breve K`, on a field `Ω`
  obtain ⟨Ω, _, ι, j, τ, hj, hτι, hτj⟩ := exists_ringEquiv_extends_galAction σ
  rw [isArithFrobeniusLift_def.1 hσ, ← frobenius_eq_galAction] at hτj
  let _ : Algebra 𝒪[K] Ω := (ι.comp (algebraMap 𝒪[K] (AlgebraicClosure K))).toAlgebra
  let _ : Algebra 𝒪[Breve K] Ω := (j.comp (algebraMap 𝒪[Breve K] (Breve K))).toAlgebra
  have hι (x : 𝒪[K]) : algebraMap 𝒪[K] Ω x = ι (algebraMap 𝒪[K] (AlgebraicClosure K) x) := by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply]
  have hj' (x : 𝒪[Breve K]) : algebraMap 𝒪[Breve K] Ω x = j x := by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, Algebra.algebraMap_ofSubsemiring_apply]
  -- `j` and `ι` agree on `K`, because they agree on the maximal unramified extension
  have hK (a : K) : j (algebraMap K (Breve K) a) = ι (algebraMap K (AlgebraicClosure K) a) := by
    rw [IsScalarTower.algebraMap_apply K (Unramified K) (AlgebraicClosure K),
      IntermediateField.algebraMap_apply, ← hj, ← coe_toAlgHom, AlgHom.commutes]
  have : IsScalarTower 𝒪[K] 𝒪[Breve K] Ω := .of_algebraMap_eq fun x ↦ by
    rw [hι, hj', ← Algebra.algebraMap_ofSubsemiring_apply, algebraMap_algebraMap_integer_breve, hK,
      IsScalarTower.algebraMap_apply 𝒪[K] K, Algebra.algebraMap_ofSubsemiring_apply]
  have hτ (x : 𝒪[K]) : τ (algebraMap 𝒪[K] Ω x) = algebraMap 𝒪[K] Ω x := by
    rw [hι, hτι, IsScalarTower.algebraMap_apply 𝒪[K] K (AlgebraicClosure K)]
    -- `rw` cannot use this lemma: `σ` is an element of `Gal(AlgebraicClosure K/K)` only by unfolding
    exact congrArg ι (AlgEquiv.commutes (A₁ := AlgebraicClosure K) σ _)
  -- `ι` as a homomorphism of `𝒪[K]`-algebras; it has the same underlying function
  let ι' : AlgebraicClosure K →ₐ[𝒪[K]] Ω := { ι with commutes' := fun x ↦ (hι x).symm }
  have hι' (x : AlgebraicClosure K) : ι' x = ι x := rfl
  exact lubinTateCharacter_mk_eq_mul_of_commutes hπ hϖ hv ι' (τ := .ofCommutes τ hτ)
    (fun x ↦ by rw [AlgEquiv.ofCommutes_apply, hι', hτι, hι'])
    fun x ↦ by rw [AlgEquiv.ofCommutes_apply, hj', hτj, hj', coe_integerFrobenius_apply]

/-- **The explicit Lubin–Tate reciprocity law for units**: `χ_π(Art(u)) = u⁻¹`. -/
@[simp]
theorem lubinTateCharacter_artinMap_unitsMap (hπ : Irreducible π) (u : 𝒪[K]ˣ) :
    lubinTateCharacter hπ (artinMap K (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u)) =
      u⁻¹ := by
  let x : Kˣ := Units.mk0 (π : K) fun h ↦ hπ.ne_zero (Subtype.ext h)
  let y : Kˣ := Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u
  have hϖ : Irreducible (u * π) := (irreducible_units_mul u).mpr hπ
  -- a lift of the Artin symbol of `u π` is a Frobenius lift with trivial character for `u π`
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (artinMap K (y * x))
  have h := lubinTateCharacter_mk_eq_mul_of_isArithFrobeniusLift hπ hϖ rfl <|
    isArithFrobeniusLift_of_mk_eq_artinMap_uniformizer K
      ((isUniformizer_iff_exists_irreducible K _).mpr ⟨u * π, hϖ, by simp [x, y]⟩) σ hσ
  rw [hσ, lubinTateCharacter_artinMap_uniformizer hϖ (by simp [x, y]), map_mul, map_mul,
    lubinTateCharacter_artinMap_uniformizer hπ (Units.val_mk0 _), mul_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- **The explicit Lubin–Tate reciprocity law**: `χ_π(Art(π ^ n u)) = u⁻¹`, for an integer `n` and a
unit `u`. -/
theorem lubinTateCharacter_artinMap_unitsProdHom (hπ : Irreducible π)
    (p : Multiplicative ℤ × 𝒪[K]ˣ) :
    lubinTateCharacter hπ (artinMap K (unitsProdHom hπ p)) = p.2⁻¹ := by
  simp [lubinTateCharacter_artinMap_uniformizer hπ (Units.val_mk0 _)]

section Roots

variable (hπ : Irreducible π) (hf : IsLubinTatePolynomial π (Nat.card 𝓀[K]) f) (x : Kˣ)
  (hx : (x : K) = π)
include hπ hf hx

/-- **The explicit Lubin–Tate reciprocity law on torsion points** (LT65, §2, Theorem 3). Let `φ` be
the series `[u⁻¹]_f`, that is, the series with zero constant term, linear coefficient `u⁻¹` and
`f ∘ φ = φ ∘ f`, and let `P` be a polynomial congruent to `φ` modulo the `m`-th iterate of `f`. Then
every lift `σ` of the Artin symbol of `π ^ r u` sends each root `t` of the `m`-th iterate of `f` to
`P(t)`, the value of `[u⁻¹]_f` at `t`. -/
theorem artinMap_apply_lubinTate_root (r : ℤ) (u : 𝒪[K]ˣ) {φ : PowerSeries 𝒪[K]}
    (hφ₀ : PowerSeries.constantCoeff φ = 0)
    (hφ₁ : PowerSeries.coeff 1 φ = ((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K]))
    (hφ : PowerSeries.subst φ (f : PowerSeries 𝒪[K]) = PowerSeries.subst (f : PowerSeries 𝒪[K]) φ)
    {m : ℕ} {P : 𝒪[K][X]}
    (hP : (P : PowerSeries 𝒪[K]) - φ ∈
      Ideal.span {((f.comp^[m] X : 𝒪[K][X]) : PowerSeries 𝒪[K])})
    {σ : Field.absoluteGaloisGroup K}
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) =
      artinMap K (x ^ r * Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u))
    {t : AlgebraicClosure K} (ht : aeval t (f.comp^[m] X) = 0) :
    DFunLike.coe (F := Gal(AlgebraicClosure K/K)) σ t = aeval t P := by
  have : FaithfulSMul 𝒪[K] (AlgebraicClosure K) := .trans 𝒪[K] K _
  have hc : lubinTateCharacter hπ (σ : Field.absoluteGaloisGroupAbelianization K) = u⁻¹ := by
    obtain rfl : x = Units.mk0 (π : K) fun h ↦ hπ.ne_zero (Subtype.ext h) := Units.ext hx
    simpa [hσ] using lubinTateCharacter_artinMap_unitsProdHom hπ (.ofAdd r, u)
  rw [lubinTateCharacter_mk hπ hf] at hc
  have H := hf.isDistinguishedAt_iterate m
  refine (hf.apply_eq_aevalRoot_character hπ
    (hf.splits_map_iterate_of_isSepClosed hπ (AlgebraicClosure K)) σ ht).trans ?_
  rw [hc, (hf.isLubinTateSeries.formalModule_act_eq_iff hπ _ φ).mpr ⟨hφ₀, hφ₁, hφ⟩,
    ← H.aevalRoot_coe ht, eq_comm, ← sub_eq_zero, ← map_sub]
  exact H.aevalRoot_eq_zero_of_mem ht hP

/-- **The Artin symbols fixing the Lubin–Tate torsion points of level `m`** (LT65, §2, corollary of
Theorem 3). Every lift of the Artin symbol of `y` fixes all roots of the `m`-th iterate of `f` if
and only if `y ∈ π ^ ℤ · U(K,m)`. -/
theorem artinMap_fixes_lubinTate_roots_iff (m : ℕ) (y : Kˣ) :
    (∀ σ : Field.absoluteGaloisGroup K,
        (σ : Field.absoluteGaloisGroupAbelianization K) = artinMap K y →
        ∀ t : AlgebraicClosure K, aeval t (f.comp^[m] X) = 0 →
          DFunLike.coe (F := Gal(AlgebraicClosure K/K)) σ t = t) ↔
      y ∈ Subgroup.zpowers x ⊔ unitFiltration K m := by
  have : FaithfulSMul 𝒪[K] (AlgebraicClosure K) := .trans 𝒪[K] K _
  have key (σ : Field.absoluteGaloisGroup K)
      (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = artinMap K y) :
      (∀ t : AlgebraicClosure K, aeval t (f.comp^[m] X) = 0 →
          DFunLike.coe (F := Gal(AlgebraicClosure K/K)) σ t = t) ↔
        y ∈ Subgroup.zpowers x ⊔ unitFiltration K m := by
    rw [sup_comm, ← lubinTateCharacter_artinMap_mem_unitFiltration_iff hπ hx, ← hσ,
      lubinTateCharacter_mk hπ hf]
    exact (hf.character_mem_unitFiltration_iff hπ _).symm
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (artinMap K y)
  exact ⟨fun h ↦ (key σ hσ).mp (h σ hσ), fun h σ hσ ↦ (key σ hσ).mpr h⟩

end Roots

end TauCeti.ClassFieldTheory
