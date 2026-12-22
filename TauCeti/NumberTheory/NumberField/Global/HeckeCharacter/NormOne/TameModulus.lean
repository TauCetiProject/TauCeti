/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Weight
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.RingTheory.DedekindDomain.Ideal.Squarefree
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Characters of the CM norm-one torus tame for a modulus

For a Dedekind domain `R`, an ideal `𝔪` of `R` and characters `ψ_v` of the residue units at the
places `v` of a finite set `Q` of places dividing `𝔪`, the product `x ↦ ∏_{v ∈ Q} ψ_v(x mod v)` is
a character of `(R ⧸ 𝔪)ˣ`.

Let `E` be a CM field with CM type `Φ`, and `U` the ideles of `E` of norm one to the maximal real
subfield. For an ideal `𝔪` of `𝓞_E`, a character `ν : U → S¹` is *tame for `𝔪`* with weight `d`
and character `χ` of `(𝓞_E ⧸ 𝔪)ˣ` if `𝔪 ≠ 𝓞_E` and `ν` has weight `d` and a tame part `ψ` on the
primes dividing `𝔪`, nontrivial at each of them, with `χ(x) = ∏_{v ∣ 𝔪} ψ_v(x mod v)`. The inverse
of `ν` is then tame for `𝔪` with weight `-d` and character `χ⁻¹`, and multiplying `ν` by a
character of weight `d'` with trivial tame part keeps it tame for `𝔪`, with weight `d + d'` and the
same character `χ`.

## Main definitions

* `TauCeti.tamePartCharacter`: the character `x ↦ ∏_{v ∈ Q} ψ_v(x mod v)` of `(R ⧸ 𝔪)ˣ`.
* `TauCeti.CMType.IsTameFor`: `ν` is tame for `𝔪` with weight `d` and character `χ`.

## Main results

* `TauCeti.CMType.isTameFor_iff`: the defining conditions of `IsTameFor`.
* `TauCeti.CMType.HasWeightTamePart.isTameFor`: a tame part on the primes dividing `𝔪`,
  nontrivial at each of them, makes the character tame for `𝔪`.
* `TauCeti.CMType.HasWeightTamePart.isTameFor_prod_asIdeal`: a nontrivial tame part on a nonempty
  finite set `S` of places makes the character tame for `∏_{v ∈ S} v`.
* `TauCeti.CMType.IsTameFor.inv`, `TauCeti.CMType.IsTameFor.mul`: closure under inverses and under
  products with characters of trivial tame part.
* `TauCeti.exists_isUnit_one_add_mul_tamePartCharacter_ne_one` and
  `TauCeti.CMType.IsTameFor.exists_isUnit_one_add_mul_ne_one`: for a squarefree `𝔪` and nontrivial
  `ψ_v`, the character is primitive: for each nonzero `a ∈ R ⧸ 𝔪` some `1 + c a` is a unit at which
  it is not `1`.

## References

* Ported from `New.Modulus.charOfTamePart`, `New.Exchange.IsTameFor`, `New.Exchange.IsTameFor.inv`
  and `New.Exchange.IsTameFor.mul` in `src/Lib/ClassField/HeckeCharacter/TameModulus.lean` of
  [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
  at `bc0e48a9c6` (Apache 2.0), which descends from lsernau/grh-lean.
* Primitivity adapted from `New.Data.isPrimitiveMulChar_of_isTameFor` and
  `New.Data.exists_modulusResidue_one_add_mul_eq` in `src/New/Determinant/Chain/Moduli.lean` of the
  same repository and commit; https://github.com/lsernau/grh-lean is Copyright 2026 Anthropic, PBC.
-/

public section

open NumberField IsDedekindDomain
open TauCeti.GlobalNumberFields

namespace TauCeti

section TamePartCharacter

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- The character `x ↦ ∏_{v ∈ Q} ψ_v(x mod v)` of `(R ⧸ 𝔪)ˣ`, for characters `ψ_v` of the units of
the residue fields of the completions at the places `v ∈ Q`, all of which divide `𝔪`. -/
noncomputable def tamePartCharacter {M : Type*} [CommMonoid M] (𝔪 : Ideal R)
    {Q : Finset (HeightOneSpectrum R)} (hQ : ∀ v ∈ Q, 𝔪 ≤ v.asIdeal)
    (ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers K))ˣ →* M) :
    (R ⧸ 𝔪)ˣ →* M :=
  ∏ v : Q, (ψ v).comp (Units.map (v.val.quotientResidue K (hQ v v.property)).toMonoidHom)

/-- The value of `tamePartCharacter 𝔪 hQ ψ` at `x` is the product over `v ∈ Q` of `ψ_v` at the
residue of `x` at `v`. -/
@[simp]
theorem tamePartCharacter_apply {M : Type*} [CommMonoid M] (𝔪 : Ideal R)
    {Q : Finset (HeightOneSpectrum R)} (hQ : ∀ v ∈ Q, 𝔪 ≤ v.asIdeal)
    (ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers K))ˣ →* M)
    (x : (R ⧸ 𝔪)ˣ) :
    tamePartCharacter 𝔪 hQ ψ x =
      ∏ v : Q, ψ v (Units.map (v.val.quotientResidue K (hQ v v.property)).toMonoidHom x) := by
  simp [tamePartCharacter, prod_apply]

/-- Let `𝔪` be a squarefree ideal, `Q` the set of primes dividing `𝔪` and `ψ_v` a nontrivial
character for every `v ∈ Q`. Then `tamePartCharacter 𝔪 _ ψ` is primitive: for every nonzero
`a ∈ R ⧸ 𝔪` there is `c` such that `1 + c a` is a unit at which the character is not `1`. -/
theorem exists_isUnit_one_add_mul_tamePartCharacter_ne_one {M : Type*} [CommMonoid M]
    {𝔪 : Ideal R} (h𝔪 : Squarefree 𝔪) {Q : Finset (HeightOneSpectrum R)}
    (hQ : ∀ v, v ∈ Q ↔ 𝔪 ≤ v.asIdeal)
    {ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers K))ˣ →* M}
    (hψ : ∀ v, ψ v ≠ 1) {a : R ⧸ 𝔪} (ha : a ≠ 0) :
    ∃ (c : R ⧸ 𝔪) (hc : IsUnit (1 + c * a)),
      tamePartCharacter 𝔪 (fun v hv ↦ (hQ v).1 hv) ψ hc.unit ≠ 1 := by
  classical
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  have h𝔪0 : 𝔪 ≠ ⊥ := by simpa using h𝔪.ne_zero
  obtain ⟨v, hv𝔪, hrv⟩ := Ideal.exists_heightOneSpectrum_notMem_of_squarefree h𝔪
    fun h ↦ ha (Ideal.Quotient.eq_zero_iff_mem.2 h)
  have hvQ := (hQ v).2 hv𝔪
  obtain ⟨x, hx⟩ : ∃ x, ψ ⟨v, hvQ⟩ x ≠ 1 := by
    by_contra! h
    exact hψ _ (MonoidHom.ext h)
  obtain ⟨y, hy⟩ := v.residue_algebraMap_adicCompletionIntegers_surjective (K := K) x
  dsimp only at hy
  -- an element `e` of the other primes of `Q` that is not in `v`
  obtain ⟨e, he, hev⟩ := not_le_iff_exists_mem_notMem.1
    ((HeightOneSpectrum.prod_asIdeal_le_asIdeal_iff (s := Q.erase v)).not.2
      (Finset.notMem_erase v Q))
  obtain ⟨t, i, hi, hti⟩ := v.isMaximal.exists_inv (x := e * r)
    fun h ↦ (v.isPrime.mem_or_mem h).elim hev hrv
  set z := 1 + t * (y - 1) * e * r with hz
  have hzv : z - y ∈ v.asIdeal := by
    have : z - y = -((y - 1) * i) := by linear_combination (y - 1) * hti
    rw [this]
    exact neg_mem (Ideal.mul_mem_left _ _ hi)
  have hzw (w : HeightOneSpectrum R) (hw : w ∈ Q) (hwv : w ≠ v) : z - 1 ∈ w.asIdeal := by
    have : z - 1 = t * (y - 1) * e * r := by rw [hz]; ring
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
      (HeightOneSpectrum.prod_asIdeal_le_asIdeal_iff.2 (Finset.mem_erase.2 ⟨hwv, hw⟩) he))
  have hzQ (w : HeightOneSpectrum R) (hw : w ∈ Q) : z ∉ w.asIdeal := by
    intro hzw'
    by_cases hwv : w = v
    · subst hwv
      have hyv : y - 0 ∈ w.asIdeal := by simpa using sub_mem hzw' hzv
      have := (w.residue_algebraMap_adicCompletionIntegers_eq_iff (K := K)).2 hyv
      rw [hy, map_zero, map_zero] at this
      exact x.ne_zero this
    · exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by
        simpa using sub_mem hzw' (hzw w hw hwv)))
  have hmk : 1 + Ideal.Quotient.mk 𝔪 (t * (y - 1) * e) * Ideal.Quotient.mk 𝔪 r =
      Ideal.Quotient.mk 𝔪 z := by
    simp [hz]
  have hzu : IsUnit (Ideal.Quotient.mk 𝔪 z) :=
    (Ideal.Quotient.isUnit_mk_iff_forall_heightOneSpectrum_notMem h𝔪0).2 fun w hw ↦
      hzQ w ((hQ w).2 hw)
  have hc : IsUnit (1 + Ideal.Quotient.mk 𝔪 (t * (y - 1) * e) * Ideal.Quotient.mk 𝔪 r) := by
    rw [hmk]
    exact hzu
  refine ⟨_, hc, ?_⟩
  have hres (w : Q) : (Units.map (w.val.quotientResidue K ((hQ w).1 w.property)).toMonoidHom
      hc.unit : IsLocalRing.ResidueField (w.val.adicCompletionIntegers K)) =
      IsLocalRing.residue _ (algebraMap R (w.val.adicCompletionIntegers K) z) := by
    rw [Units.coe_map, IsUnit.unit_spec, hmk]
    exact HeightOneSpectrum.quotientResidue_mk _ _ _
  rw [tamePartCharacter_apply, Finset.prod_eq_single ⟨v, hvQ⟩]
  · convert hx
    ext
    rw [hres, (v.residue_algebraMap_adicCompletionIntegers_eq_iff (K := K)).2 hzv, hy]
  · intro w _ hw
    convert map_one (ψ w)
    ext
    rw [hres, (w.val.residue_algebraMap_adicCompletionIntegers_eq_iff (K := K)).2
      (hzw w.val w.property fun h ↦ hw (Subtype.ext h))]
    simp
  · simp

end TamePartCharacter

namespace CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}

local notation "U" => MonoidHom.ker
  (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E))

/-- The character `ν` of the norm-one ideles is **tame for `𝔪`** with weight `d` and character `χ`
of `(𝓞_E ⧸ 𝔪)ˣ`: `𝔪 ≠ 𝓞_E`, and `ν` has weight `d` and a tame part `ψ` on the set `Q` of primes
dividing `𝔪`, with `ψ_v ≠ 1` for every `v ∈ Q`, such that `χ(x) = ∏_{v ∈ Q} ψ_v(x mod v)`. -/
def IsTameFor (Φ : CMType E) (𝔪 : Ideal (𝓞 E)) (ν : U →ₜ* Circle) (d : InfinitePlace E → ℤ)
    (χ : (𝓞 E ⧸ 𝔪)ˣ →* Circle) : Prop :=
  𝔪 ≠ ⊤ ∧ ∃ (Q : Finset (HeightOneSpectrum (𝓞 E))) (hQ : ∀ v, v ∈ Q ↔ 𝔪 ≤ v.asIdeal)
    (ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle),
    Φ.HasWeightTamePart d ψ ν ∧ (∀ v, ψ v ≠ 1) ∧
      χ = tamePartCharacter 𝔪 (fun v hv ↦ (hQ v).1 hv) ψ

variable {𝔪 : Ideal (𝓞 E)}
  {ν : MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E)) →ₜ*
    Circle} {d : InfinitePlace E → ℤ}
  {χ : (𝓞 E ⧸ 𝔪)ˣ →* Circle}

/-- `ν` is tame for `𝔪` with weight `d` and character `χ` exactly when `𝔪 ≠ 𝓞_E` and there is a
tame part `ψ` of `ν` of weight `d` on the set `Q` of primes dividing `𝔪`, nontrivial at each of
them, with `χ = tamePartCharacter 𝔪 _ ψ`. -/
theorem isTameFor_iff : Φ.IsTameFor 𝔪 ν d χ ↔
    𝔪 ≠ ⊤ ∧ ∃ (Q : Finset (HeightOneSpectrum (𝓞 E))) (hQ : ∀ v, v ∈ Q ↔ 𝔪 ≤ v.asIdeal)
      (ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle),
      Φ.HasWeightTamePart d ψ ν ∧ (∀ v, ψ v ≠ 1) ∧
        χ = tamePartCharacter 𝔪 (fun v hv ↦ (hQ v).1 hv) ψ :=
  Iff.rfl

/-- A character with weight `d` and a tame part `ψ` on the set `Q` of primes dividing a proper
ideal `𝔪`, nontrivial at each of them, is tame for `𝔪` with weight `d` and the character
`tamePartCharacter 𝔪 _ ψ` of `(𝓞_E ⧸ 𝔪)ˣ`. -/
theorem HasWeightTamePart.isTameFor {Q : Finset (HeightOneSpectrum (𝓞 E))}
    {ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    (h : Φ.HasWeightTamePart d ψ ν) (hψ : ∀ v, ψ v ≠ 1) (hQ : ∀ v, v ∈ Q ↔ 𝔪 ≤ v.asIdeal)
    (h𝔪 : 𝔪 ≠ ⊤) : Φ.IsTameFor 𝔪 ν d (tamePartCharacter 𝔪 (fun v hv ↦ (hQ v).1 hv) ψ) :=
  isTameFor_iff.2 ⟨h𝔪, Q, hQ, ψ, h, hψ, rfl⟩

/-- A character with a tame part `ψ` on a nonempty finite set `S` of places, nontrivial at each of
them, is tame for the modulus `∏_{v ∈ S} v`, with the character `x ↦ ∏_{v ∈ S} ψ_v(x mod v)`: the
primes dividing `∏_{v ∈ S} v` are the places of `S`. -/
theorem HasWeightTamePart.isTameFor_prod_asIdeal {S : Finset (HeightOneSpectrum (𝓞 E))}
    {ψ : (v : S) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    (h : Φ.HasWeightTamePart d ψ ν) (hψ : ∀ v, ψ v ≠ 1) (hS : S.Nonempty) :
    Φ.IsTameFor (∏ v ∈ S, v.asIdeal) ν d
      (tamePartCharacter _ (fun _ hv ↦ HeightOneSpectrum.prod_asIdeal_le_asIdeal_iff.2 hv) ψ) := by
  obtain ⟨v, hv⟩ := hS
  exact h.isTameFor hψ (fun _ ↦ HeightOneSpectrum.prod_asIdeal_le_asIdeal_iff.symm) fun htop ↦
    v.isPrime.ne_top (top_le_iff.1 (htop ▸ HeightOneSpectrum.prod_asIdeal_le_asIdeal_iff.2 hv))

namespace IsTameFor

/-- If some character is tame for `𝔪`, then `𝔪 ≠ 0`. -/
theorem ne_bot (h : Φ.IsTameFor 𝔪 ν d χ) : 𝔪 ≠ ⊥ := by
  rintro rfl
  obtain ⟨-, Q, hQ, -⟩ := isTameFor_iff.1 h
  exact Set.infinite_univ (Q.finite_toSet.subset fun v _ ↦ (hQ v).2 bot_le)

/-- If `ν` is tame for `𝔪` with weight `d` and character `χ`, then `ν⁻¹` is tame for `𝔪` with
weight `-d` and character `χ⁻¹`. -/
theorem inv (h : Φ.IsTameFor 𝔪 ν d χ) : Φ.IsTameFor 𝔪 ν⁻¹ (-d) χ⁻¹ := by
  obtain ⟨h𝔪, Q, hQ, ψ, hν, hψ, rfl⟩ := isTameFor_iff.1 h
  refine isTameFor_iff.2 ⟨h𝔪, Q, hQ, ψ⁻¹, hν.inv, fun v ↦ inv_ne_one.2 (hψ v), ?_⟩
  ext x
  simp

/-- If `ν` is tame for `𝔪` with weight `d` and character `χ`, and `ν'` has weight `d'` and trivial
tame part, then `ν ν'` is tame for `𝔪` with weight `d + d'` and character `χ`. -/
theorem mul (h : Φ.IsTameFor 𝔪 ν d χ) {ν' : U →ₜ* Circle} {d' : InfinitePlace E → ℤ}
    (h' : Φ.HasWeightTamePart (Q := ∅) d' 1 ν') : Φ.IsTameFor 𝔪 (ν * ν') (d + d') χ := by
  obtain ⟨h𝔪, Q, hQ, ψ, hν, hψ, rfl⟩ := isTameFor_iff.1 h
  refine isTameFor_iff.2 ⟨h𝔪, Q, hQ, ψ, ?_, hψ, rfl⟩
  simpa using hν.mul (ψ' := 1) (hasWeightTamePart_iff.2 fun x hx ↦ by simpa using h'.apply x hx)

/-- If `ν` is tame for a squarefree ideal `𝔪` with character `χ`, then `χ` is primitive: for every
nonzero `a ∈ 𝓞_E ⧸ 𝔪` there is `c` such that `1 + c a` is a unit with `χ(1 + c a) ≠ 1`. -/
theorem exists_isUnit_one_add_mul_ne_one (h : Φ.IsTameFor 𝔪 ν d χ) (h𝔪 : Squarefree 𝔪)
    {a : 𝓞 E ⧸ 𝔪} (ha : a ≠ 0) : ∃ (c : 𝓞 E ⧸ 𝔪) (hc : IsUnit (1 + c * a)), χ hc.unit ≠ 1 := by
  obtain ⟨-, Q, hQ, ψ, -, hψ, rfl⟩ := isTameFor_iff.1 h
  exact exists_isUnit_one_add_mul_tamePartCharacter_ne_one h𝔪 hQ hψ ha

end IsTameFor

end CMType

end TauCeti
