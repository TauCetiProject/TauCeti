/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.OreLocalization.OreSet
public import TauCeti.Algebra.OreExtension.Division
public import TauCeti.GroupTheory.OreLocalization.OreSet
public import TauCeti.RingTheory.OreLocalization.Ring

/-!
# Left Ore sets in Ore extensions

A submonoid `S` of a ring is a left Ore set (Mathlib's `OreSet S`) when every `r` and `s ∈ S` have
a common left multiple `s' * r = r' * s` with `s' ∈ S`, and right factors from `S` can be cancelled
on the left by an element of `S`. A domain whose nonzero elements form a left Ore set is a left
Ore domain: when it is nontrivial, Mathlib's `OreLocalization` of it at its non-zero-divisors is
a division ring, its left quotient skew field. This file transfers both properties from a ring
`R` to its Ore extensions.

* For zero skew derivation, a left Ore set `M ⊆ R` with `σ M ⊆ M` stays a left Ore set in
  `R[X; σ]` (`TauCeti.OreExtension.oreSetMapC`), over any semiring `R`. With left coefficients,
  `(∑ dᵢ Xⁱ) * C a = ∑ dᵢ σⁱ(a) Xⁱ`, so the Ore condition for `a ∈ M` and a polynomial reduces to
  the Ore condition in `R` for its coefficients and the elements `σⁱ(a) ∈ M`.
* If `R` is a left Ore domain and `σ` is injective, then `R[X; σ, δ]` is a left Ore domain for
  every skew derivation `δ` (`TauCeti.OreExtension.oreSetNonZeroDivisors`). The proof is a
  Euclidean algorithm: the left Ore condition in `R` makes leading coefficients agree after a
  constant left factor, which gives division with remainder up to a nonzero constant
  (`TauCeti.OreExtension.exists_C_mul_eq_mul_add`), and induction on the degree of the divisor
  produces common left multiples (`TauCeti.OreExtension.exists_mul_eq_mul`).

Ore extensions with zero skew derivation are Jategaonkar's left twisted polynomial extensions
`D[x, ρ]`. Transfinite iterates of these extensions are the building blocks of Jategaonkar's
principal left ideal domains of prescribed right global dimension, which are constructed as Ore
localizations of such iterates.

## References

* A. V. Jategaonkar, *A counter-example in ring theory and homological algebra*, J. Algebra 12
  (1969), 418–440, Propositions 2.3 and 2.4, pp. 421–422. Proposition 2.4 is the case `δ = 0`
  of `TauCeti.OreExtension.oreSetNonZeroDivisors`; Jategaonkar proves it through the left
  quotient skew field of `R` instead of division with remainder.
-/

public section

namespace TauCeti.OreExtension

open OreLocalization
open scoped nonZeroDivisors

variable {k R : Type*} [CommSemiring k]

/-! ### Left Ore sets of constants -/

section ZeroDerivation

variable [Semiring R] [Algebra k R] {σ : R →ₐ[k] R} {M : Submonoid R} [OreSet M]

/-- **The left Ore condition for constants in `R[X; σ]`.** If `M` is a left Ore set of `R` with
`σ M ⊆ M`, then every `f : R[X; σ]` and `a ∈ M` have a common left multiple
`C a' * f = h * C a` with `a' ∈ M`. -/
theorem exists_C_mul_eq_mul_C (hM : Set.MapsTo σ M M) (f : OreExtension σ 0) (a : M) :
    ∃ (a' : M) (h : OreExtension σ 0), C (a' : R) * f = h * C (a : R) := by
  induction f using induction_on with
  | zero => exact ⟨1, 0, by simp⟩
  | add n b p _ _ ih =>
    obtain ⟨a₁, h₁, h₁eq⟩ := ih
    -- The monomial `b Xⁿ`: the Ore condition in `R` for `b` and `σⁿ a ∈ M`.
    let s : M := ⟨(σ : R → R)^[n] a, hM.iterate n a.property⟩
    have h₂eq : (C (oreDenom b s : R) * monomial n b : OreExtension σ 0) =
        monomial n (oreNum b s) * C (a : R) := by
      rw [C_mul_monomial, monomial_mul_C, ore_eq]
    -- A common left multiple `t * a₁ = u * oreDenom b s` of `a₁` and `oreDenom b s`, with
    -- `t ∈ M`, is a left multiple for the sum.
    obtain ⟨t, u, htu⟩ : ∃ (t : M) (u : R), (t : R) * a₁ = u * oreDenom b s :=
      ⟨_, _, ore_eq (a₁ : R) (oreDenom b s)⟩
    refine ⟨t * a₁, C (t : R) * h₁ + C u * monomial n (oreNum b s), ?_⟩
    have e₁ : C ((t * a₁ : M) : R) * p = C (t : R) * h₁ * C (a : R) := by
      rw [Submonoid.coe_mul, C_mul, mul_assoc, h₁eq, mul_assoc]
    have e₂ : (C ((t * a₁ : M) : R) * monomial n b : OreExtension σ 0) =
        C u * monomial n (oreNum b s) * C (a : R) := by
      rw [Submonoid.coe_mul, htu, C_mul, mul_assoc, h₂eq, mul_assoc]
    rw [mul_add, add_mul, e₁, e₂, add_comm]

/-- Right factors `C a` with `a ∈ M` can be cancelled on the left by a constant from `M`: if
`p * C a = q * C a` then `C a' * p = C a' * q` for some `a' ∈ M`. -/
private theorem exists_C_mul_eq_C_mul (hM : Set.MapsTo σ M M) {p q : OreExtension σ 0} {a : R}
    (ha : a ∈ M) (hpq : p * C a = q * C a) : ∃ a' : M, C (a' : R) * p = C (a' : R) * q := by
  -- The coefficients satisfy `pᵢ * σⁱ(a) = qᵢ * σⁱ(a)`, so `sᵢ * pᵢ = sᵢ * qᵢ` for some `sᵢ ∈ M`,
  -- and a common left multiple of the finitely many relevant `sᵢ` cancels all of them.
  have hcoeff (i : ℕ) : ∃ s : M, (s : R) * coeff p i = s * coeff q i := by
    have hi := congr_arg (coeff · i) hpq
    simp only [coeff_mul_C] at hi
    exact ore_right_cancel (coeff p i) (coeff q i) ⟨(σ : R → R)^[i] a, hM.iterate i ha⟩ hi
  choose s hs using hcoeff
  obtain ⟨a', ha'⟩ :=
    (Finset.range (max p.natDegree q.natDegree + 1)).exists_forall_eq_mul_of_oreSet s
  refine ⟨a', ext fun i ↦ ?_⟩
  rw [coeff_C_mul, coeff_C_mul]
  by_cases hi : i ≤ max p.natDegree q.natDegree
  · obtain ⟨r, hr⟩ := ha' i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    rw [hr, mul_assoc, mul_assoc, hs]
  · rw [not_le, max_lt_iff] at hi
    rw [coeff_eq_zero_of_natDegree_lt hi.1, coeff_eq_zero_of_natDegree_lt hi.2]

/-- **Left Ore sets of constants in `R[X; σ]`.** For zero skew derivation, the image under `C` of
a left Ore set `M` of `R` with `σ M ⊆ M` is a left Ore set of `R[X; σ]`. This is Jategaonkar's
Proposition 2.3. -/
@[instance_reducible]
noncomputable def oreSetMapC (hM : Set.MapsTo σ M M) :
    OreSet (M.map (CRingHom (σ := σ) (δ := 0))) :=
  (nonempty_oreSet_iff.2
    ⟨fun r₁ r₂ s h ↦ by
      obtain ⟨a, ha, has⟩ := Submonoid.mem_map.mp s.property
      rw [← has, CRingHom_eq_C] at h
      obtain ⟨a', ha'⟩ := exists_C_mul_eq_C_mul hM ha h
      exact ⟨⟨CRingHom (a' : R), Submonoid.mem_map_of_mem _ a'.property⟩, by simpa using ha'⟩,
    fun f s ↦ by
      obtain ⟨a, ha, has⟩ := Submonoid.mem_map.mp s.property
      obtain ⟨a', h, heq⟩ := exists_C_mul_eq_mul_C hM f ⟨a, ha⟩
      exact ⟨h, ⟨CRingHom (a' : R), Submonoid.mem_map_of_mem _ a'.property⟩, by
        rw [← has]; simpa using heq⟩⟩).some

/-- The extension of `σ` to the Ore localization `R[M⁻¹]` when `σ M ⊆ M`, sending `r /ₒ s` to
`σ r /ₒ σ s`. -/
noncomputable def oreLocalizationMap (hM : Set.MapsTo σ M M) :
    OreLocalization M R →ₐ[k] OreLocalization M R :=
  universalAlgHom ((numeratorAlgHom k (S := M)).comp σ)
    ((numeratorUnitHom M).comp
      { toFun := fun s ↦ ⟨σ (s : R), hM s.property⟩
        map_one' := Subtype.ext (map_one σ)
        map_mul' := fun a b ↦ Subtype.ext (map_mul σ (a : R) (b : R)) })
    fun s ↦ by simp

theorem oreLocalizationMap_numeratorHom (hM : Set.MapsTo σ M M) (r : R) :
    oreLocalizationMap hM (numeratorHom r) = numeratorHom (σ r) := by
  rw [oreLocalizationMap, universalAlgHom_numeratorHom]
  simp

@[simp]
theorem oreLocalizationMap_oreDiv (hM : Set.MapsTo σ M M) (r : R) (s : M) :
    oreLocalizationMap hM (r /ₒ s) = σ r /ₒ ⟨σ (s : R), hM s.property⟩ := by
  rw [oreLocalizationMap, universalAlgHom_apply]
  simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, numeratorUnitHom_apply,
    coe_inv_numeratorUnit, AlgHom.comp_apply, numeratorAlgHom_apply, numeratorHom_apply,
    mul_div_one, one_mul]

/-- The extension of an injective endomorphism `σ` to `R[M⁻¹]` is injective whenever `M` consists
of left non-zero-divisors. -/
theorem oreLocalizationMap_injective {R : Type*} [Ring R] [Algebra k R] {σ : R →ₐ[k] R}
    {M : Submonoid R} [OreSet M] (hM : Set.MapsTo σ M M) (hσ : Function.Injective σ)
    (hreg : M ≤ nonZeroDivisorsLeft R) : Function.Injective (oreLocalizationMap hM) :=
  universalAlgHom_injective _ _ _ ((numeratorAlgHom_injective (R₀ := k) hreg).comp hσ)

omit [OreSet M] in
private theorem mem_map_CRingHom (a : R) (ha : a ∈ M) :
    (C a : OreExtension σ 0) ∈ M.map (CRingHom (σ := σ) (δ := 0)) := by
  rw [← CRingHom_eq_C]
  exact Submonoid.mem_map_of_mem _ ha

private noncomputable def toOreExtensionMapC (hM : Set.MapsTo σ M M) :
    letI := oreSetMapC hM
    OreLocalization (M.map (CRingHom (σ := σ) (δ := 0))) (OreExtension σ 0) →ₐ[k]
      OreExtension (oreLocalizationMap hM) 0 :=
  letI := oreSetMapC hM
  let fwd : OreExtension σ 0 →ₐ[k] OreExtension (oreLocalizationMap hM) 0 :=
    mapAlgHom (numeratorAlgHom k (S := M))
      (fun a ↦ by
        rw [numeratorAlgHom_apply, numeratorAlgHom_apply, oreLocalizationMap_numeratorHom])
      (by simp)
  have hf : ∀ s : M.map (CRingHom (σ := σ) (δ := 0)), IsUnit (fwd s) := by
    rintro ⟨_, a, ha, rfl⟩
    refine ⟨⟨C (numeratorUnit ⟨a, ha⟩).val, C (numeratorUnit ⟨a, ha⟩).inv, ?_, ?_⟩, ?_⟩
    · rw [← C_mul, Units.val_inv, C_one]
    · rw [← C_mul, Units.inv_val, C_one]
    · simp [fwd, CRingHom_eq_C, numeratorUnit]
  universalAlgHom fwd
    { toFun := fun s ↦ (hf s).unit
      map_one' := Units.ext (by simp [map_one])
      map_mul' := fun s t ↦ Units.ext (by simp [map_mul]) }
    fun _ ↦ rfl

private theorem toOreExtensionMapC_numeratorHom (hM : Set.MapsTo σ M M) (p : OreExtension σ 0) :
    letI := oreSetMapC hM
    toOreExtensionMapC hM (numeratorHom p) =
      mapAlgHom (numeratorAlgHom k (S := M))
        (fun a ↦ by
          rw [numeratorAlgHom_apply, numeratorAlgHom_apply, oreLocalizationMap_numeratorHom])
        (by simp) p := by
  let := oreSetMapC hM
  unfold toOreExtensionMapC
  exact universalAlgHom_numeratorHom _ _ _ p

private noncomputable def oreCoeffMap (hM : Set.MapsTo σ M M) :
    letI := oreSetMapC hM
    OreLocalization M R →ₐ[k]
      OreLocalization (M.map (CRingHom (σ := σ) (δ := 0))) (OreExtension σ 0) :=
  letI := oreSetMapC hM
  let MC := M.map (CRingHom (σ := σ) (δ := 0))
  universalAlgHom ((numeratorAlgHom k (S := MC)).comp CAlgHom)
    ((numeratorUnitHom MC).comp
      { toFun := fun a ↦ ⟨C (a : R), mem_map_CRingHom (a : R) a.property⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b ↦ Subtype.ext (by simp) })
    fun s ↦ by simp

private theorem oreCoeffMap_oreDiv (hM : Set.MapsTo σ M M) (r : R) (s : M) :
    letI := oreSetMapC hM
    oreCoeffMap hM (r /ₒ s) = C r /ₒ ⟨C (s : R), mem_map_CRingHom (s : R) s.property⟩ := by
  let := oreSetMapC hM
  rw [oreCoeffMap, universalAlgHom_apply]
  simp only [MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, numeratorUnitHom_apply,
    coe_inv_numeratorUnit, AlgHom.comp_apply, numeratorAlgHom_apply, CAlgHom_eq_C,
    numeratorHom_apply, mul_div_one, one_mul]

private theorem oreCoeffMap_numeratorHom (hM : Set.MapsTo σ M M) (a : R) :
    letI := oreSetMapC hM
    oreCoeffMap hM (numeratorHom a) = numeratorHom (C a) := by
  let := oreSetMapC hM
  rw [oreCoeffMap, universalAlgHom_numeratorHom]
  simp [CAlgHom_eq_C]

private noncomputable def fromOreExtensionMapC (hM : Set.MapsTo σ M M) :
    letI := oreSetMapC hM
    OreExtension (oreLocalizationMap hM) 0 →ₐ[k]
      OreLocalization (M.map (CRingHom (σ := σ) (δ := 0))) (OreExtension σ 0) :=
  letI := oreSetMapC hM
  let MC := M.map (CRingHom (σ := σ) (δ := 0))
  liftAlgHom (oreCoeffMap hM) (numeratorHom X) fun x ↦ by
    induction x using OreLocalization.ind with | _ r s
    rw [oreLocalizationMap_oreDiv, oreCoeffMap_oreDiv, oreCoeffMap_oreDiv,
      SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
    have hrel : ∀ a : R, (X : OreExtension σ 0) * C a = C (σ a) * X := fun a ↦ by
      rw [X_mul_C, SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
    let sC : MC := ⟨C (s : R), mem_map_CRingHom (s : R) s.property⟩
    let sσC : MC := ⟨C (σ (s : R)), mem_map_CRingHom (σ (s : R)) (hM s.property)⟩
    have hmul : numeratorHom (S := MC) (sσC : OreExtension σ 0) *
        (numeratorHom (S := MC) X * (C r /ₒ sC)) =
        numeratorHom (S := MC) (sσC : OreExtension σ 0) *
          ((C (σ r) /ₒ sσC) * numeratorHom (S := MC) X) := by
      have hcancel (t : MC) (a : OreExtension σ 0) :
          numeratorHom (S := MC) (t : OreExtension σ 0) * (a /ₒ t) = numeratorHom (S := MC) a := by
        rw [show a /ₒ t = (numeratorUnit t).inv * numeratorHom a by
          simp [numeratorUnit, numeratorHom_apply, mul_div_one]]
        rw [← mul_assoc, show numeratorHom (S := MC) (t : OreExtension σ 0) =
          (numeratorUnit t).val from rfl, Units.val_inv, one_mul]
      calc numeratorHom (S := MC) (sσC : OreExtension σ 0) *
            (numeratorHom (S := MC) X * (C r /ₒ sC))
          = numeratorHom (S := MC) (C (σ (s : R)) * X) * (C r /ₒ sC) := by
              rw [← mul_assoc, ← map_mul]
        _ = numeratorHom (S := MC) X * (numeratorHom (S := MC) (sC : OreExtension σ 0) *
              (C r /ₒ sC)) := by
              rw [← hrel, map_mul, mul_assoc]
        _ = numeratorHom (S := MC) (X * C r) := by rw [hcancel, ← map_mul]
        _ = numeratorHom (S := MC) (C (σ r) * X) := by rw [hrel]
        _ = numeratorHom (S := MC) (sσC : OreExtension σ 0) *
              ((C (σ r) /ₒ sσC) * numeratorHom (S := MC) X) := by
              rw [← mul_assoc, hcancel, ← map_mul]
    exact (numerator_isUnit sσC).mul_left_cancel hmul

/-- Localizing `R[X; σ]` at the constants `C(M)` (for `σ M ⊆ M`) yields the Ore extension
`R[M⁻¹][X; oreLocalizationMap hM]`. -/
noncomputable def oreLocalizationMapCAlgEquiv (hM : Set.MapsTo σ M M) :
    letI := oreSetMapC hM
    OreLocalization (M.map (CRingHom (σ := σ) (δ := 0))) (OreExtension σ 0) ≃ₐ[k]
      OreExtension (oreLocalizationMap hM) 0 :=
  letI := oreSetMapC hM
  have htoC (a : R) : toOreExtensionMapC hM (numeratorHom (C a)) = C (numeratorHom a) := by
    rw [toOreExtensionMapC_numeratorHom, mapAlgHom_C, numeratorAlgHom_apply, numeratorHom_apply]
  have htoX : toOreExtensionMapC hM (numeratorHom X) = X := by
    rw [toOreExtensionMapC_numeratorHom, mapAlgHom_X]
  have hfromC (a : R) : fromOreExtensionMapC hM (C (numeratorHom a)) = numeratorHom (C a) := by
    rw [fromOreExtensionMapC, liftAlgHom_C, oreCoeffMap_numeratorHom]
  have hfromX : fromOreExtensionMapC hM X = numeratorHom X := by
    rw [fromOreExtensionMapC, liftAlgHom_X]
  AlgEquiv.ofAlgHom (toOreExtensionMapC hM) (fromOreExtensionMapC hM)
    (algHom_ext
      (fun x ↦ by
        have hcomp : (toOreExtensionMapC hM).comp (oreCoeffMap hM) = CAlgHom :=
          OreLocalization.algHom_ext <| AlgHom.ext fun a ↦ by
            rw [AlgHom.comp_apply, AlgHom.comp_apply, numeratorAlgHom_apply,
              oreCoeffMap_numeratorHom, htoC, AlgHom.comp_apply, numeratorAlgHom_apply,
              CAlgHom_eq_C]
        calc toOreExtensionMapC hM (fromOreExtensionMapC hM (C x))
            = toOreExtensionMapC hM (oreCoeffMap hM x) :=
                congrArg (toOreExtensionMapC hM) (liftAlgHom_C _ _ _ x)
          _ = C x := (AlgHom.congr_fun hcomp x).trans (CAlgHom_eq_C x))
      (by simp only [AlgHom.comp_apply, hfromX, htoX, AlgHom.id_apply]))
    (OreLocalization.algHom_ext <| algHom_ext
      (fun a ↦ by
        simp only [AlgHom.comp_apply, numeratorAlgHom_apply, htoC, hfromC, AlgHom.id_apply])
      (by
        simp only [AlgHom.comp_apply, numeratorAlgHom_apply, htoX, hfromX, AlgHom.id_apply]))

theorem oreLocalizationMapCAlgEquiv_numeratorHom_C (hM : Set.MapsTo σ M M) (a : R) :
    letI := oreSetMapC hM
    oreLocalizationMapCAlgEquiv hM (numeratorHom (C a)) = C (numeratorHom a) := by
  let := oreSetMapC hM
  change toOreExtensionMapC hM (numeratorHom (C a)) = C (numeratorHom a)
  rw [toOreExtensionMapC_numeratorHom, mapAlgHom_C, numeratorAlgHom_apply, numeratorHom_apply]

theorem oreLocalizationMapCAlgEquiv_numeratorHom_X (hM : Set.MapsTo σ M M) :
    letI := oreSetMapC hM
    oreLocalizationMapCAlgEquiv hM (numeratorHom X) = X := by
  let := oreSetMapC hM
  change toOreExtensionMapC hM (numeratorHom X) = X
  rw [toOreExtensionMapC_numeratorHom, mapAlgHom_X]

theorem oreLocalizationMapCAlgEquiv_symm_C_numeratorHom (hM : Set.MapsTo σ M M) (a : R) :
    letI := oreSetMapC hM
    (oreLocalizationMapCAlgEquiv hM).symm (C (numeratorHom a)) = numeratorHom (C a) := by
  let := oreSetMapC hM
  rw [AlgEquiv.symm_apply_eq, oreLocalizationMapCAlgEquiv_numeratorHom_C]

@[simp]
theorem oreLocalizationMapCAlgEquiv_symm_X (hM : Set.MapsTo σ M M) :
    letI := oreSetMapC hM
    (oreLocalizationMapCAlgEquiv hM).symm X = numeratorHom X := by
  let := oreSetMapC hM
  rw [AlgEquiv.symm_apply_eq, oreLocalizationMapCAlgEquiv_numeratorHom_X]

end ZeroDerivation

/-! ### Left Ore domains -/

section Domain

variable [Ring R] [Algebra k R] {σ : R →ₐ[k] R} [NoZeroDivisors R] [OreSet R⁰]
  {δ : SigmaDerivation σ}

/-- **The left Ore condition in `R[X; σ, δ]`.** If `R` is a left Ore domain and `σ` is injective,
then every `f` and `g ≠ 0` in `R[X; σ, δ]` have a common left multiple `u * f = v * g` with
`u ≠ 0`. -/
theorem exists_mul_eq_mul (hσ : Function.Injective σ) (f : OreExtension σ δ)
    {g : OreExtension σ δ} (hg : g ≠ 0) : ∃ u v : OreExtension σ δ, u ≠ 0 ∧ u * f = v * g := by
  have := noZeroDivisors (δ := δ) hσ
  induction hn : g.natDegree using Nat.strong_induction_on generalizing f g with
  | _ n ih =>
  obtain ⟨c, hc, q, r, hqr, hr⟩ := exists_C_mul_eq_mul_add hσ hg f
  by_cases hr0 : r = 0
  · exact ⟨C c, q, C_eq_zero.not.mpr hc, by rw [hqr, hr0, add_zero]⟩
  -- Otherwise `deg r < deg g`, and a common left multiple `u * g = v * r` of `g` and `r` gives
  -- `(v * C c) * f = (v * q + u) * g`.
  obtain ⟨u, v, hu, huv⟩ := ih _ (hn ▸ hr.resolve_left hr0) g hr0 rfl
  have hv : v ≠ 0 := by
    rintro rfl
    rw [zero_mul] at huv
    exact mul_ne_zero hu hg huv
  exact ⟨v * C c, v * q + u, mul_ne_zero hv (C_eq_zero.not.mpr hc), by
    rw [mul_assoc, hqr, mul_add, ← huv, add_mul, mul_assoc]⟩

/-- **Ore extensions of left Ore domains are left Ore domains.** If the nonzero elements of a
domain `R` form a left Ore set and `σ` is injective, then so do the nonzero elements of
`R[X; σ, δ]`. For zero skew derivation this is Jategaonkar's Proposition 2.4. -/
@[instance_reducible]
noncomputable def oreSetNonZeroDivisors (hσ : Function.Injective σ) :
    OreSet (OreExtension σ δ)⁰ :=
  letI := noZeroDivisors (δ := δ) hσ
  (nonempty_oreSet_iff_of_noZeroDivisors.2 fun f s ↦ by
    cases subsingleton_or_nontrivial (OreExtension σ δ)
    · exact ⟨0, 1, Subsingleton.elim _ _⟩
    obtain ⟨u, v, hu, huv⟩ := exists_mul_eq_mul hσ f (nonZeroDivisors.coe_ne_zero s)
    exact ⟨v, ⟨u, mem_nonZeroDivisors_of_ne_zero hu⟩, huv⟩).some

end Domain

end TauCeti.OreExtension
