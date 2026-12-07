/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Boundary
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Involution
import TauCeti.NumberTheory.HeckeRing.GL2.Sigma0.Action

/-!
# Hecke operators and the involution on boundary and Eisenstein symbols

Let `V` be an `R`-module with a right action `v ↦ v ∣ δ` of the monoid `Σ₀(N)`, recorded as a
representation `act` of `Σ₀(N)ᵐᵒᵖ`, which extends a representation `ρ` of a subgroup `Γ ≤ Γ₀(N)`
(`TauCeti.ModularSymbol.IsSlashExtension`). Besides the additive maps on the degree-zero divisors
`Δ₀`, the monoid `Σ₀(N)` acts on the right on the functions `ψ : ℙ¹(ℚ) → V` on the cusps by the
same formula, `(ψ ∣ δ)(c) = ψ(δ c) ∣ δ`. The boundary symbols `BSymb_Γ(V)`, the functions with
`ψ(γ c) = ρ(γ) (ψ c)`, are exactly the functions fixed by the slash of every `γ ∈ Γ`. Restriction to
`Δ₀` (`TauCeti.ModularSymbol.restrictDivisor`) intertwines the two slashes: on the path `{b} - {a}`
both `ψ ∣ δ` and the slash of the restriction of `ψ` take the value `(ψ(δ b) - ψ(δ a)) ∣ δ`.

The coset arguments that make the Hecke operators preserve the modular symbols hold for every right
action of `Σ₀(N)` (`HeckeRing.GL2.Sigma0.apply_sum_apply_eq`,
`HeckeRing.GL2.Sigma0.apply_iota_apply_eq`), so they apply to the functions on the cusps as well:
a sum `∑ᵢ ψ ∣ δᵢ` over representatives of the right cosets of a double coset `Γ g Γ` is again a
boundary symbol, and so is `ψ ∣ ι` when `Γ` is stable under conjugation by `ι`. Restricting to
`Δ₀`, the **Eisenstein symbols** `Eis_Γ(V)`, the restrictions of the boundary symbols, are stable
under the corresponding operators on modular symbols: at level `Γ₀(N)`, under `T_p` for every prime
`p` and under `U_q` for every prime `q ∣ N`, and, for `Γ` stable under conjugation by `ι`, under
the involution at infinity. So these operators descend to the quotient `Symb_Γ(V) / Eis_Γ(V)`,
which the connecting map to group cohomology identifies with parabolic cohomology
(`TauCeti.ModularSymbol.symbQuotEisEquiv`).

## Main definitions

* `TauCeti.ModularSymbol.cuspSlashRep act`: the slash `(ψ ∣ δ)(c) = ψ(δ c) ∣ δ` of `Σ₀(N)` on the
  functions `ℙ¹(ℚ) → V`, as a representation of `Σ₀(N)ᵐᵒᵖ`.

## Main results

* `TauCeti.ModularSymbol.restrictDivisor_cuspSlashRep`: restriction to `Δ₀` intertwines the slash
  on functions on the cusps with the slash on additive maps on `Δ₀`.
* `TauCeti.ModularSymbol.mem_bsymb_iff_cuspSlashRep_eq`: for `Γ ≤ Γ₀(N)`, the boundary symbols are
  the functions on the cusps fixed by the slash of `Γ`.
* `TauCeti.ModularSymbol.sum_cuspSlashRep_mem_bsymb`: the sum over the right cosets of a double
  coset `Γ g Γ` preserves `BSymb_Γ(V)`.
* `TauCeti.ModularSymbol.slashSum_mem_eis`: the Hecke operator of such a double coset preserves
  `Eis_Γ(V)`.
* `TauCeti.ModularSymbol.heckeT_mem_eis`, `TauCeti.ModularSymbol.heckeU_mem_eis`: `T_p` for every
  prime `p` and `U_q` for every prime `q ∣ N` preserve `Eis_{Γ₀(N)}(V)`.
* `TauCeti.ModularSymbol.slash_iota_mem_eis`: the slash by `ι` preserves `Eis_Γ(V)`.
* `TauCeti.ModularSymbol.comap_subtype_eis_le_comap_slashSumSymb`,
  `TauCeti.ModularSymbol.comap_subtype_eis_le_comap_heckeTSymb`,
  `TauCeti.ModularSymbol.comap_subtype_eis_le_comap_heckeUSymb`,
  `TauCeti.ModularSymbol.comap_subtype_eis_le_comap_iotaSymb`: the same stability for the
  Eisenstein symbols as a submodule of `Symb_Γ(V)`, the hypothesis of `Submodule.mapQ` for the
  induced operators on `Symb_Γ(V) / Eis_Γ(V)`.

## References

* R. Pollack and G. Stevens, *Overconvergent modular symbols and `p`-adic `L`-functions*,
  Ann. Sci. Éc. Norm. Supér. (4) **44** (2011), 1–42, §2.1.
* G. Wiese, *Computational arithmetic of modular forms*, in *Notes from the International Autumn
  School on Computational Number Theory*, Tutor. Sch. Workshops Math. Sci., Birkhäuser, 2019,
  Definition 1.5 (boundary symbols).
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GL2 HeckeRing.GLn MulOpposite
  DoubleCoset
open scoped MatrixGroups Pointwise

namespace TauCeti.ModularSymbol

open ModularSymbols

/-! ### The slash on functions on the cusps -/

section AddCommMonoid

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] {N : ℕ}
  (act : Representation R (Sigma0 N)ᵐᵒᵖ V)

/-- **The slash of a function on the cusps by `δ ∈ Σ₀(N)`**: `(ψ ∣ δ)(c) = ψ(δ c) ∣ δ`, where `δ`
acts on the cusps by Möbius transformations through `Σ₀(N) → GL(2, ℚ)` and on `V` through the
right action `act`. It is a right action of `Σ₀(N)`, recorded as a representation of
`Σ₀(N)ᵐᵒᵖ`. -/
noncomputable def cuspSlashRep : Representation R (Sigma0 N)ᵐᵒᵖ (OnePoint ℚ → V) where
  toFun δ :=
    { toFun ψ c := act δ (ψ (Sigma0.toGL N δ.unop • c))
      map_add' ψ χ := by
        ext c
        simp
      map_smul' a ψ := by
        ext c
        simp }
  map_one' := by
    ext ψ c
    simp
  map_mul' δ ε := by
    ext ψ c
    simp [mul_smul]

/-- The value of `ψ ∣ δ` at a cusp `c`. -/
@[simp]
theorem cuspSlashRep_apply (δ : Sigma0 N) (ψ : OnePoint ℚ → V) (c : OnePoint ℚ) :
    cuspSlashRep act (op δ) ψ c = act (op δ) (ψ (Sigma0.toGL N δ • c)) :=
  (rfl)

variable {act} {Γ : Subgroup SL(2, ℤ)} {ρ : Representation R Γ V}

/-- **The boundary symbols are the functions on the cusps fixed by the slash of `Γ`**: for
`Γ ≤ Γ₀(N)` and `act` extending `ρ`, `ψ ∈ BSymb_Γ(V)` if and only if `ψ ∣ γ = ψ` for every
`γ ∈ Γ`. -/
theorem mem_bsymb_iff_cuspSlashRep_eq (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    {ψ : OnePoint ℚ → V} :
    ψ ∈ bsymb ρ ↔ ∀ γ : Gamma0 N, (γ : SL(2, ℤ)) ∈ Γ →
      cuspSlashRep act (op (gamma0ToSigma0 N γ)) ψ = ψ := by
  refine ⟨fun hψ γ hγ ↦ funext fun c ↦ ?_, fun h ↦ mem_bsymb_iff.mpr fun γ c ↦ ?_⟩
  · rw [cuspSlashRep_apply, Sigma0.toGL_gamma0ToSigma0, hact.apply_gamma0ToSigma0 γ hγ,
      apply_mapGL_smul hψ ⟨γ, hγ⟩ c, Representation.inv_self_apply]
  · have hc := congrFun (h ⟨γ, hΓ γ.property⟩ γ.property) c
    rw [cuspSlashRep_apply, Sigma0.toGL_gamma0ToSigma0,
      hact.apply_gamma0ToSigma0 _ γ.property] at hc
    rw [← hc, Representation.self_inv_apply]

/-- **The sum over the right cosets of a double coset preserves the boundary symbols.** If `δ` is
a finite family in `Σ₀(N)` whose right cosets `Γ δᵢ` are pairwise distinct and cover the double
coset `Γ g Γ` in `GL(2, ℚ)`, then `ψ ↦ ∑ᵢ ψ ∣ δᵢ` maps `BSymb_Γ(V)` to itself. -/
theorem sum_cuspSlashRep_mem_bsymb (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    {ι : Type*} [Fintype ι] {δ : ι → Sigma0 N} {g : GL (Fin 2) ℚ}
    (hcover : doubleCoset g (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) (Γ.map (mapGL ℚ)) =
      ⋃ i, op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hinj : Function.Injective fun i ↦
      op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    {ψ : OnePoint ℚ → V} (hψ : ψ ∈ bsymb ρ) :
    ∑ i, cuspSlashRep act (op (δ i)) ψ ∈ bsymb ρ :=
  (mem_bsymb_iff_cuspSlashRep_eq hact hΓ).mpr fun _ hγ ↦
    Sigma0.apply_sum_apply_eq hΓ ((mem_bsymb_iff_cuspSlashRep_eq hact hΓ).mp hψ) hcover hinj hγ

/-- **The slash by `ι` preserves the boundary symbols** of a subgroup `Γ ≤ Γ₀(N)` stable under
conjugation by `ι` (`Matrix.SpecialLinearGroup.conjJ`). -/
theorem cuspSlashRep_iota_mem_bsymb (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    (hΓι : ∀ γ ∈ Γ, conjJ γ ∈ Γ) {ψ : OnePoint ℚ → V} (hψ : ψ ∈ bsymb ρ) :
    cuspSlashRep act (op (Sigma0.iota N)) ψ ∈ bsymb ρ :=
  (mem_bsymb_iff_cuspSlashRep_eq hact hΓ).mpr fun _ hγ ↦
    Sigma0.apply_iota_apply_eq hΓι ((mem_bsymb_iff_cuspSlashRep_eq hact hΓ).mp hψ) hγ

end AddCommMonoid

/-! ### Stability of the Eisenstein symbols -/

section AddCommGroup

variable {R V : Type*} [CommSemiring R] [AddCommGroup V] [Module R V] {N : ℕ}
  (act : Representation R (Sigma0 N)ᵐᵒᵖ V)

/-- **Restriction to `Δ₀` intertwines the slashes**: the restriction of `ψ ∣ δ` to the degree-zero
divisors is the slash by `δ` of the restriction of `ψ`. Both take the value
`(ψ(δ b) - ψ(δ a)) ∣ δ` on the path `{b} - {a}`. -/
theorem restrictDivisor_cuspSlashRep (δ : Sigma0 N) (ψ : OnePoint ℚ → V) :
    restrictDivisor R (cuspSlashRep act (op δ) ψ) = slash act δ (restrictDivisor R ψ) :=
  addMonoidHom_ext_divisor fun a b ↦ by simp [map_sub]

variable {act} {Γ : Subgroup SL(2, ℤ)} {ρ : Representation R Γ V}

/-- **The Hecke operator of a double coset preserves the Eisenstein symbols.** If `δ` is a finite
family in `Σ₀(N)` whose right cosets `Γ δᵢ` are pairwise distinct and cover the double coset
`Γ g Γ` in `GL(2, ℚ)`, then `φ ↦ ∑ᵢ φ ∣ δᵢ` maps `Eis_Γ(V)` to itself: it sends the restriction of
a boundary symbol `ψ` to the restriction of the boundary symbol `∑ᵢ ψ ∣ δᵢ`. -/
theorem slashSum_mem_eis (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    {ι : Type*} [Fintype ι] {δ : ι → Sigma0 N} {g : GL (Fin 2) ℚ}
    (hcover : doubleCoset g (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) (Γ.map (mapGL ℚ)) =
      ⋃ i, op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hinj : Function.Injective fun i ↦
      op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    {φ : degreeZero ℤ →+ V} (hφ : φ ∈ eis ρ) :
    slashSum act δ φ ∈ eis ρ := by
  obtain ⟨ψ, hψ, rfl⟩ := mem_eis_iff.mp hφ
  convert restrictDivisor_mem_eis (sum_cuspSlashRep_mem_bsymb hact hΓ hcover hinj hψ) using 1
  simp [map_sum, restrictDivisor_cuspSlashRep, slashSum_apply]

/-- **The Hecke operator of a double coset preserves the Eisenstein symbols**, as a submodule of
the modular symbols `Symb_Γ(V)`: the hypothesis of `Submodule.mapQ` for the induced operator on
`Symb_Γ(V) / Eis_Γ(V)`. -/
theorem comap_subtype_eis_le_comap_slashSumSymb (hact : IsSlashExtension act ρ)
    (hΓ : Γ ≤ Gamma0 N) {ι : Type*} [Fintype ι] {δ : ι → Sigma0 N} {g : GL (Fin 2) ℚ}
    (hcover : doubleCoset g (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) (Γ.map (mapGL ℚ)) =
      ⋃ i, op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hinj : Function.Injective fun i ↦
      op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) :
    (eis ρ).comap (symb ρ).subtype ≤
      ((eis ρ).comap (symb ρ).subtype).comap (slashSumSymb hact hΓ hcover hinj) :=
  fun φ hφ ↦ Submodule.mem_comap.mpr <| by
    simpa only [Submodule.mem_comap, Submodule.coe_subtype, coe_slashSumSymb_apply] using
      slashSum_mem_eis hact hΓ hcover hinj (Submodule.mem_comap.mp hφ)

/-- **The slash by `ι` preserves the Eisenstein symbols** of a subgroup `Γ ≤ Γ₀(N)` stable under
conjugation by `ι`: it sends the restriction of a boundary symbol `ψ` to the restriction of the
boundary symbol `ψ ∣ ι`. -/
theorem slash_iota_mem_eis (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    (hΓι : ∀ γ ∈ Γ, conjJ γ ∈ Γ) {φ : degreeZero ℤ →+ V} (hφ : φ ∈ eis ρ) :
    slash act (Sigma0.iota N) φ ∈ eis ρ := by
  obtain ⟨ψ, hψ, rfl⟩ := mem_eis_iff.mp hφ
  rw [← restrictDivisor_cuspSlashRep]
  exact restrictDivisor_mem_eis (cuspSlashRep_iota_mem_bsymb hact hΓ hΓι hψ)

/-- **The involution at infinity preserves the Eisenstein symbols**, as a submodule of the modular
symbols `Symb_Γ(V)`: the hypothesis of `Submodule.mapQ` for the induced involution of
`Symb_Γ(V) / Eis_Γ(V)`. -/
theorem comap_subtype_eis_le_comap_iotaSymb (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    (hΓι : ∀ γ ∈ Γ, conjJ γ ∈ Γ) :
    (eis ρ).comap (symb ρ).subtype ≤
      ((eis ρ).comap (symb ρ).subtype).comap (iotaSymb hact hΓ hΓι) :=
  fun φ hφ ↦ Submodule.mem_comap.mpr <| by
    simpa only [Submodule.mem_comap, Submodule.coe_subtype, coe_iotaSymb_apply] using
      slash_iota_mem_eis hact hΓ hΓι (Submodule.mem_comap.mp hφ)

/-! ### The Hecke operators at level `Γ₀(N)` -/

variable {ρ : Representation R (Gamma0 N) V}

/-- **`U_q` preserves the Eisenstein symbols of level `Γ₀(N)`** for a prime `q ∣ N`. -/
theorem heckeU_mem_eis (hact : IsSlashExtension act ρ) {q : ℕ} [Fact q.Prime] (hqN : q ∣ N)
    {φ : degreeZero ℤ →+ V} (hφ : φ ∈ eis ρ) : heckeU act q φ ∈ eis ρ := by
  obtain ⟨ψ, hψ, rfl⟩ := mem_eis_iff.mp hφ
  have hψ' := (mem_bsymb_iff_cuspSlashRep_eq hact le_rfl).mp hψ
  have hmem : ∑ b, cuspSlashRep act (op (Sigma0.upperTri N q b)) ψ ∈ bsymb ρ :=
    (mem_bsymb_iff_cuspSlashRep_eq hact le_rfl).mpr fun γ _ ↦
      Sigma0.apply_sum_upperTri_apply_eq hqN (fun γ ↦ hψ' γ γ.property) γ
  convert restrictDivisor_mem_eis hmem using 1
  simp [map_sum, restrictDivisor_cuspSlashRep, heckeU_def, slashSum_apply]

/-- **`T_p` preserves the Eisenstein symbols of level `Γ₀(N)`** for every prime `p`. -/
theorem heckeT_mem_eis (hact : IsSlashExtension act ρ) {p : ℕ} [hp : Fact p.Prime]
    {φ : degreeZero ℤ →+ V} (hφ : φ ∈ eis ρ) : heckeT act p φ ∈ eis ρ := by
  by_cases hpN : p ∣ N
  · rw [heckeT_of_dvd hpN]
    exact heckeU_mem_eis hact hpN hφ
  have hcop : p.Coprime N := (Nat.Prime.coprime_iff_not_dvd hp.out).mpr hpN
  obtain ⟨ψ, hψ, rfl⟩ := mem_eis_iff.mp hφ
  have hψ' := (mem_bsymb_iff_cuspSlashRep_eq hact le_rfl).mp hψ
  have hmem : cuspSlashRep act (op (Sigma0.scale N p hp.out.pos hcop)) ψ +
      ∑ b, cuspSlashRep act (op (Sigma0.upperTri N p b)) ψ ∈ bsymb ρ :=
    (mem_bsymb_iff_cuspSlashRep_eq hact le_rfl).mpr fun γ _ ↦
      Sigma0.apply_scale_add_sum_upperTri_apply_eq hcop (fun γ ↦ hψ' γ γ.property) γ
  convert restrictDivisor_mem_eis hmem using 1
  simp [heckeT_of_coprime hcop, map_sum, restrictDivisor_cuspSlashRep, heckeU_def, slashSum_apply]

/-- **`U_q` preserves the Eisenstein symbols**, as a submodule of `Symb_{Γ₀(N)}(V)`, for a prime
`q ∣ N`: the hypothesis of `Submodule.mapQ` for the induced operator on
`Symb_{Γ₀(N)}(V) / Eis_{Γ₀(N)}(V)`. -/
theorem comap_subtype_eis_le_comap_heckeUSymb (hact : IsSlashExtension act ρ) (q : ℕ)
    [Fact q.Prime] (hqN : q ∣ N) :
    (eis ρ).comap (symb ρ).subtype ≤
      ((eis ρ).comap (symb ρ).subtype).comap (heckeUSymb hact q hqN) :=
  fun φ hφ ↦ Submodule.mem_comap.mpr <| by
    simpa only [Submodule.mem_comap, Submodule.coe_subtype, coe_heckeUSymb_apply] using
      heckeU_mem_eis hact hqN (Submodule.mem_comap.mp hφ)

/-- **`T_p` preserves the Eisenstein symbols**, as a submodule of `Symb_{Γ₀(N)}(V)`, for every
prime `p`: the hypothesis of `Submodule.mapQ` for the induced operator on
`Symb_{Γ₀(N)}(V) / Eis_{Γ₀(N)}(V)`. -/
theorem comap_subtype_eis_le_comap_heckeTSymb (hact : IsSlashExtension act ρ) (p : ℕ)
    [Fact p.Prime] :
    (eis ρ).comap (symb ρ).subtype ≤
      ((eis ρ).comap (symb ρ).subtype).comap (heckeTSymb hact p) :=
  fun φ hφ ↦ Submodule.mem_comap.mpr <| by
    simpa only [Submodule.mem_comap, Submodule.coe_subtype, coe_heckeTSymb_apply] using
      heckeT_mem_eis (p := p) hact (Submodule.mem_comap.mp hφ)

end AddCommGroup

end TauCeti.ModularSymbol
