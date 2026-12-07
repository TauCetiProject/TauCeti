/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.CoprimeCosets
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Diamond
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Hecke
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.DoubleCoset.Normalizer
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma1.Gamma0Conjugation

/-!
# Hecke operators on modular symbols of level `Γ₁(N)`

Let `V` be an `R`-module with a right action `v ↦ v ∣ δ` of the monoid `Σ₀(N)`
(`HeckeRing.GL2.Sigma0 N`), recorded as a representation `act` of `Σ₀(N)ᵐᵒᵖ`, extending a
representation `ρ` of `Γ₀(N)` (`TauCeti.ModularSymbol.IsSlashExtension act ρ`). This file builds
the Hecke operators on the modular symbols `Symb_{Γ₁(N)}(V)` for the restriction of `ρ` to `Γ₁(N)`.

For a prime `p ∤ N` the double coset `Γ₁(N) diag(1, p) Γ₁(N)` is the disjoint union of the `p`
right cosets of `!![1, b; 0, p]`, `b < p`, and of the right coset of `σ_p diag(p, 1)`, where
`σ_p ∈ Γ₀(N)` has lower-right entry `p`
(`HeckeRing.GL2.doubleCoset_natDiagGL_eq_iUnion_rightCosets_of_prime`).
Unlike at level `Γ₀(N)`, the twist `σ_p` cannot be dropped, since it does not lie in `Γ₁(N)`
unless `p ≡ 1 (mod N)`. The **Hecke operator** is

`φ ∣ T_p = φ ∣ σ_p diag(p, 1) + ∑_{b < p} φ ∣ !![1, b; 0, p] = (⟨p⟩ φ) ∣ diag(p, 1) + φ ∣ U_p`,

with `⟨p⟩` the diamond operator (`TauCeti.ModularSymbol.diamondSymb`), and `T_p = U_p` for
`p ∣ N`. On a symbol in the `ε`-eigenspace of the diamond operators the diagonal term is
`ε(p) φ ∣ diag(p, 1)`. On the `Γ₀(N)`-symbols, which the diamond operators fix, `T_p` is the
operator of level `Γ₀(N)` (`TauCeti.ModularSymbol.heckeT`).

The diamond operators commute with these Hecke operators. This is an instance of a general
principle: if `c ∈ Γ₀(N)` normalises `Γ ≤ Γ₀(N)`, then the slash by `c` preserves `Symb_Γ(V)`,
and if moreover conjugation by `c` maps a double coset `Γ g Γ` to itself, it permutes the right
cosets `Γ δᵢ` of `Γ g Γ` up to the right cosets `Γ (c⁻¹ δᵢ c)`, so the slash by `c` commutes with
the operator `φ ↦ ∑ᵢ φ ∣ δᵢ` of that double coset; this is the modular-symbol form of the
argument of `HeckeRing.GL2.heckeSlashSum_slash_of_mem_normalizer` for modular forms. Conjugation by
`Γ₀(N)` fixes the double coset `Γ₁(N) diag(1, p) Γ₁(N)` for every prime `p`
(`HeckeRing.GL2.conj_natDiagGL_mem_doubleCoset_of_prime`), and for every `p` whose prime factors
divide `N` (`HeckeRing.GL2.conj_natDiagGL_mem_doubleCoset_of_isCoprime`).

## Main definitions

* `TauCeti.ModularSymbol.heckeTGamma1 act p`: `T_p` at level `Γ₁(N)`, on all additive maps
  `Δ₀ →+ V`, with the twist `σ_p = CongruenceSubgroup.gamma0Twist N p`.
* `TauCeti.ModularSymbol.heckeTGamma1Symb`, `TauCeti.ModularSymbol.heckeUGamma1Symb`: `T_p` and
  `U_q` as endomorphisms of `Symb_{Γ₁(N)}(V)`.

## Main results

* `TauCeti.ModularSymbol.slash_gamma0ToSigma0_mem_symb`: the slash by an element of `Γ₀(N)`
  normalising `Γ` preserves `Symb_Γ(V)`.
* `TauCeti.ModularSymbol.slash_slashSum_of_mem_normalizer`: such a slash commutes with the
  operator of a double coset that conjugation by it fixes.
* `TauCeti.ModularSymbol.coe_diamondSymb_eq_slash`: the diamond operator `⟨d⟩` is the slash by
  any lift of `d` to `Γ₀(N)`.
* `TauCeti.ModularSymbol.heckeTGamma1_mem_symb`, `TauCeti.ModularSymbol.heckeU_mem_symb_gamma1`:
  `T_p` for every prime `p`, and `U_q` for every `q` whose prime factors divide `N`, preserve
  `Symb_{Γ₁(N)}(V)`.
* `TauCeti.ModularSymbol.heckeTGamma1_apply_of_coprime`: the twist `σ_p` may be replaced by any
  element of `Γ₀(N)` with lower-right entry `p` modulo `N`.
* `TauCeti.ModularSymbol.coe_heckeTGamma1Symb_apply_of_coprime`:
  `φ ∣ T_p = (⟨p⟩ φ) ∣ diag(p, 1) + φ ∣ U_p`, and
  `TauCeti.ModularSymbol.coe_heckeTGamma1Symb_apply_of_diamondSymb_eq_smul` its form on a
  diamond eigensymbol.
* `TauCeti.ModularSymbol.heckeTGamma1_eq_heckeT`: on `Symb_{Γ₀(N)}(V)`, `T_p` of level `Γ₁(N)` is
  `T_p` of level `Γ₀(N)`.
* `TauCeti.ModularSymbol.commute_diamondSymb_heckeTGamma1Symb`,
  `TauCeti.ModularSymbol.commute_diamondSymb_heckeUGamma1Symb`: the diamond operators commute
  with `T_p` and `U_q`.

## References

* R. Pollack, *Overconvergent modular symbols*, Arizona Winter School 2011 lecture notes, §2.9.
* G. Wiese, *Computational arithmetic of modular forms*, course notes, arXiv:1809.04645 (2018),
  Proposition 7.9 and Definition 7.23.
* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005],
  Proposition 5.2.1.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GL2 HeckeRing.GLn MulOpposite
  DoubleCoset
open scoped MatrixGroups Pointwise

namespace TauCeti.ModularSymbol

open ModularSymbols

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] {N : ℕ}
  {act : Representation R (Sigma0 N)ᵐᵒᵖ V}

/-! ### The slash by an element normalising `Γ` -/

section Normalizer

variable {Γ : Subgroup SL(2, ℤ)} {ρ : Representation R Γ V}

/-- **The slash by a normalising element preserves the modular symbols**: if `c ∈ Γ₀(N)`
normalises `Γ ≤ Γ₀(N)`, then `φ ↦ φ ∣ c` maps `Symb_Γ(V)` to itself, since `c γ = (c γ c⁻¹) c`
with `c γ c⁻¹ ∈ Γ`. Only `act` is asked to see `c`: `ρ` is a representation of `Γ` alone. -/
theorem slash_gamma0ToSigma0_mem_symb (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    {c : Gamma0 N} (hc : (c : SL(2, ℤ)) ∈ Subgroup.normalizer (Γ : Set SL(2, ℤ)))
    {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) :
    slash act (gamma0ToSigma0 N c) φ ∈ symb ρ := by
  refine (mem_symb_iff_slash_eq hact hΓ).mpr fun γ ↦ ?_
  set γ' : Gamma0 N := Subgroup.inclusion hΓ γ
  have hmem : ((c * γ' * c⁻¹ : Gamma0 N) : SL(2, ℤ)) ∈ Γ :=
    (Subgroup.mem_normalizer_iff.mp hc γ).mp γ.property
  have hmul : gamma0ToSigma0 N c * gamma0ToSigma0 N γ' =
      gamma0ToSigma0 N (c * γ' * c⁻¹) * gamma0ToSigma0 N c := by
    rw [← map_mul, ← map_mul, inv_mul_cancel_right]
  rw [slash_slash, hmul, ← slash_slash, slash_gamma0ToSigma0_eq_self hact hφ hmem]

/-- **The slash by a normalising element commutes with the operator of a double coset it fixes.**
Let `c ∈ Γ₀(N)` normalise `Γ ≤ Γ₀(N)`, and let `δ` be a finite family in `Σ₀(N)` whose right
cosets `Γ δᵢ` are pairwise distinct and cover `Γ g Γ`. If `c⁻¹ g c ∈ Γ g Γ`, then
`(∑ᵢ φ ∣ δᵢ) ∣ c = ∑ᵢ (φ ∣ c) ∣ δᵢ` for every `φ ∈ Symb_Γ(V)`: the conjugates `c⁻¹ δᵢ c` name the
right cosets of the same double coset, and `δᵢ c = c (c⁻¹ δᵢ c)`. -/
theorem slash_slashSum_of_mem_normalizer (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    {ι : Type*} [Fintype ι] {δ : ι → Sigma0 N} {g : GL (Fin 2) ℚ}
    (hcover : doubleCoset g (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) (Γ.map (mapGL ℚ)) =
      ⋃ i, op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hinj : Function.Injective fun i ↦
      op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    {c : Gamma0 N} (hc : (c : SL(2, ℤ)) ∈ Subgroup.normalizer (Γ : Set SL(2, ℤ)))
    (hcg : (mapGL ℚ (c : SL(2, ℤ)))⁻¹ * g * mapGL ℚ (c : SL(2, ℤ)) ∈
      doubleCoset g (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) (Γ.map (mapGL ℚ)))
    {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) :
    slash act (gamma0ToSigma0 N c) (slashSum act δ φ) =
      slashSum act δ (slash act (gamma0ToSigma0 N c) φ) := by
  set C := mapGL ℚ (c : SL(2, ℤ))
  have hC : C ∈ Subgroup.normalizer (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) :=
    Subgroup.le_normalizer_map _ (Subgroup.mem_map_of_mem _ hc)
  -- The conjugated family `c⁻¹ δᵢ c` names the right cosets of the same double coset.
  set δ' : ι → Sigma0 N := fun i ↦ gamma0ToSigma0 N c⁻¹ * δ i * gamma0ToSigma0 N c
  have htoGL (i : ι) : Sigma0.toGL N (δ' i) = C⁻¹ * Sigma0.toGL N (δ i) * C := by
    simp [δ', C]
  have hcover' : doubleCoset g (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) (Γ.map (mapGL ℚ)) =
      ⋃ i, op (Sigma0.toGL N (δ' i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
    simp_rw [htoGL]
    rw [← doubleCoset_eq_of_mem hcg]
    exact (doubleCoset_conj_eq_iUnion_rightCosets_conj_iff hC hC _).mpr hcover
  have hinj' : Function.Injective fun i ↦
      op (Sigma0.toGL N (δ' i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
    simp_rw [htoGL]
    exact (injective_rightCoset_conj_iff _ hC).mpr hinj
  have hδ' (i : ι) : δ i * gamma0ToSigma0 N c = gamma0ToSigma0 N c * δ' i := by
    simp only [δ', ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  calc slash act (gamma0ToSigma0 N c) (slashSum act δ φ)
      = slashSum act δ' (slash act (gamma0ToSigma0 N c) φ) := by
        simp only [slashSum_apply, map_sum, slash_slash, hδ']
    _ = slashSum act δ (slash act (gamma0ToSigma0 N c) φ) :=
        slashSum_eq_of_iUnion_eq hact hΓ (slash_gamma0ToSigma0_mem_symb hact hΓ hc hφ)
          (hcover'.symm.trans hcover) hinj' hinj

end Normalizer

/-! ### Diamond operators as slashes -/

variable {ρ : Representation R (Gamma0 N) V}

/-- **The diamond operator `⟨d⟩` is the slash by any lift of `d`**: `⟨d⟩ φ = φ ∣ g` for every
`g ∈ Γ₀(N)` with lower-right entry `d` modulo `N`, when `act` extends `ρ`. -/
theorem coe_diamondSymb_eq_slash (hact : IsSlashExtension act ρ) {d : (ZMod N)ˣ} (g : Gamma0 N)
    (hg : (Gamma0Map N).toHomUnits g = d)
    (φ : symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :
    (diamondSymb ρ d φ : degreeZero ℤ →+ V) =
      slash act (gamma0ToSigma0 N g) (φ : degreeZero ℤ →+ V) := by
  ext D
  rw [coe_diamondSymb_apply ρ g hg, slash_apply, Sigma0.toGL_gamma0ToSigma0,
    hact.apply_gamma0ToSigma0 g g.property, degreeZeroRep_apply]

/-! ### The Hecke operators of level `Γ₁(N)` -/

/-- The element `σ_p diag(p, 1)` of `Σ₀(N)` whose right coset completes those of the
`!![1, b; 0, p]` in `Γ₁(N) diag(1, p) Γ₁(N)` for a prime `p ∤ N`, where
`σ_p = CongruenceSubgroup.gamma0Twist N p` has bottom row `(N, p)`. -/
private noncomputable def twistScale (p : ℕ) (hp : 0 < p) (hpN : p.Coprime N) : Sigma0 N :=
  gamma0ToSigma0 N ⟨gamma0Twist N p hpN, gamma0Twist_mem_Gamma0 hpN⟩ * Sigma0.scale N p hp hpN

private theorem toGL_twistScale (p : ℕ) (hp : 0 < p) (hpN : p.Coprime N) :
    Sigma0.toGL N (twistScale p hp hpN) = primeRep (gamma0Twist N p hpN) p none := by
  rw [twistScale, map_mul, Sigma0.toGL_gamma0ToSigma0, Sigma0.toGL_scale, primeRep_none]

variable (act) in
/-- **The Hecke operator `T_p` of level `Γ₁(N)`** for a prime `p`:
`φ ∣ T_p = φ ∣ σ_p diag(p, 1) + ∑_{b < p} φ ∣ !![1, b; 0, p]` when `p ∤ N`, where
`σ_p = CongruenceSubgroup.gamma0Twist N p ∈ Γ₀(N)` has lower-right entry `p`, and `T_p = U_p` when
`p ∣ N`. It is the operator of the double coset `Γ₁(N) diag(1, p) Γ₁(N)` and preserves
`Symb_{Γ₁(N)}(V)` (`heckeTGamma1_mem_symb`); on those symbols any other lift of `p` to `Γ₀(N)`
gives the same operator (`heckeTGamma1_apply_of_coprime`). -/
noncomputable def heckeTGamma1 (p : ℕ) [hp : Fact p.Prime] :
    (degreeZero ℤ →+ V) →ₗ[R] (degreeZero ℤ →+ V) :=
  (if h : p.Coprime N then slash act (twistScale p hp.out.pos h) else 0) + heckeU act p

/-- The formula for `T_p` of level `Γ₁(N)` when `p` is coprime to `N`:
`φ ∣ T_p = φ ∣ σ_p diag(p, 1) + φ ∣ U_p`. -/
theorem heckeTGamma1_of_coprime {p : ℕ} [hp : Fact p.Prime] (hpN : p.Coprime N) :
    heckeTGamma1 act p =
      slash act (gamma0ToSigma0 N ⟨gamma0Twist N p hpN, gamma0Twist_mem_Gamma0 hpN⟩ *
        Sigma0.scale N p hp.out.pos hpN) + heckeU act p := by
  rw [heckeTGamma1, dite_eq_left hpN, twistScale]

/-- **`T_p = U_p` at level `Γ₁(N)` for `p ∣ N`**: the diagonal term is absent. -/
theorem heckeTGamma1_of_dvd {p : ℕ} [hp : Fact p.Prime] (hpN : p ∣ N) :
    heckeTGamma1 act p = heckeU act p := by
  have h : ¬ p.Coprime N := fun h ↦ hp.out.ne_one (Nat.Coprime.eq_one_of_dvd h hpN)
  rw [heckeTGamma1, dite_eq_right h, zero_add]

/-- **`U_q` preserves the modular symbols of level `Γ₁(N)`** for every `q > 0` whose prime factors
divide `N`, in particular for every prime `q ∣ N`. -/
theorem heckeU_mem_symb_gamma1 (hact : IsSlashExtension act ρ) {q : ℕ} (hq : 0 < q)
    (hqN : q.primeFactors ⊆ N.primeFactors) {φ : degreeZero ℤ →+ V}
    (hφ : φ ∈ symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :
    heckeU act q φ ∈ symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N))) := by
  rw [heckeU_def]
  refine slashSum_mem_symb (hact.comp_inclusion _) (Gamma1_le_Gamma0 N)
    (g := natDiagGL 2 ![1, q]) ?_ ?_ hφ
  · rw [doubleCoset_natDiagGL_eq_iUnion_rightCosets hq hqN]
    simp only [Sigma0.toGL_upperTri]
  · intro i j hij
    exact op_upperTriRep_smul_injective (G := Gamma1 N)
      (by simpa only [Sigma0.toGL_upperTri] using hij)

/-- `T_p` at a prime `p ∤ N` is the sum of the slashes over the `p + 1` right-coset
representatives `HeckeRing.GL2.primeRep` of `Γ₁(N) diag(1, p) Γ₁(N)`. -/
private theorem heckeTGamma1_eq_slashSum {p : ℕ} [hp : Fact p.Prime] (hpN : p.Coprime N) :
    heckeTGamma1 act p = slashSum act fun i : Option (Fin p) ↦
      i.elim (twistScale p hp.out.pos hpN) (Sigma0.upperTri N p) := by
  rw [heckeTGamma1, dite_eq_left hpN, heckeU_def, slashSum_def, slashSum_def, Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some]

/-- The right cosets of the representatives of `heckeTGamma1_eq_slashSum` are those of
`HeckeRing.GL2.primeRep`. -/
private theorem op_toGL_elim_smul {p : ℕ} (hp : 0 < p) (hpN : p.Coprime N) :
    (fun i : Option (Fin p) ↦ op (Sigma0.toGL N (i.elim (twistScale p hp hpN)
        (Sigma0.upperTri N p))) • ((Gamma1 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) =
      fun i ↦ op (primeRep (gamma0Twist N p hpN) p i) •
        ((Gamma1 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
  funext i
  cases i with
  | none => rw [Option.elim_none, toGL_twistScale]
  | some b => rw [Option.elim_some, Sigma0.toGL_upperTri, primeRep_some]

/-- The decomposition of `Γ₁(N) diag(1, p) Γ₁(N)` into the right cosets of the representatives of
`heckeTGamma1_eq_slashSum`, for a prime `p ∤ N`. -/
private theorem doubleCoset_eq_iUnion_elim {p : ℕ} (hp : p.Prime) (hpN : p.Coprime N) :
    doubleCoset (natDiagGL 2 ![1, p]) ((Gamma1 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ))
        ((Gamma1 N).map (mapGL ℚ)) =
      ⋃ i : Option (Fin p), op (Sigma0.toGL N (i.elim (twistScale p hp.pos hpN)
        (Sigma0.upperTri N p))) • ((Gamma1 N).map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) := by
  rw [doubleCoset_natDiagGL_eq_iUnion_rightCosets_of_prime hp (gamma0Twist_apply_one_zero hpN)
    (gamma0Twist_apply_one_one hpN)]
  exact congrArg Set.iUnion (op_toGL_elim_smul hp.pos hpN).symm

/-- **`T_p` preserves the modular symbols of level `Γ₁(N)`** for every prime `p`. -/
theorem heckeTGamma1_mem_symb [NeZero N] (hact : IsSlashExtension act ρ) {p : ℕ}
    [hp : Fact p.Prime] {φ : degreeZero ℤ →+ V}
    (hφ : φ ∈ symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :
    heckeTGamma1 act p φ ∈ symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N))) := by
  by_cases hpN : p.Coprime N
  · rw [heckeTGamma1_eq_slashSum hpN]
    refine slashSum_mem_symb (hact.comp_inclusion _) (Gamma1_le_Gamma0 N)
      (doubleCoset_eq_iUnion_elim hp.out hpN) ?_ hφ
    rw [op_toGL_elim_smul]
    exact op_primeRep_smul_injective hp.out.one_lt
  · have hpN' : p ∣ N := (Nat.Prime.coprime_iff_not_dvd hp.out).not_left.mp hpN
    rw [heckeTGamma1_of_dvd hpN']
    exact heckeU_mem_symb_gamma1 hact hp.out.pos (Nat.primeFactors_mono hpN' (NeZero.ne N)) hφ

/-- **The twist in `T_p` may be any lift of `p`**: for a prime `p ∤ N`, every `g ∈ Γ₀(N)` whose
lower-right entry is `p` modulo `N`, and every modular symbol `φ` of level `Γ₁(N)`,
`φ ∣ T_p = φ ∣ g diag(p, 1) + φ ∣ U_p`. -/
theorem heckeTGamma1_apply_of_coprime (hact : IsSlashExtension act ρ) {p : ℕ} [hp : Fact p.Prime]
    (hpN : p.Coprime N) (g : Gamma0 N) (hg : (Gamma0Map N).toHomUnits g = ZMod.unitOfCoprime p hpN)
    {φ : degreeZero ℤ →+ V}
    (hφ : φ ∈ symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :
    heckeTGamma1 act p φ =
      slash act (gamma0ToSigma0 N g * Sigma0.scale N p hp.out.pos hpN) φ + heckeU act p φ := by
  rw [heckeTGamma1_of_coprime hpN, LinearMap.add_apply, ← slash_slash, ← slash_slash,
    ← coe_diamondSymb_eq_slash hact _ (Gamma0Map_toHomUnits_gamma0Twist hpN) ⟨φ, hφ⟩,
    ← coe_diamondSymb_eq_slash hact g hg ⟨φ, hφ⟩]

/-- **`T_p` of level `Γ₁(N)` restricts to `T_p` of level `Γ₀(N)`**: on a modular symbol for
`Γ₀(N)`, the twist `σ_p ∈ Γ₀(N)` acts trivially, so `φ ∣ T_p` is the operator `heckeT` of
level `Γ₀(N)`. -/
theorem heckeTGamma1_eq_heckeT (hact : IsSlashExtension act ρ) (p : ℕ) [hp : Fact p.Prime]
    {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) : heckeTGamma1 act p φ = heckeT act p φ := by
  by_cases hpN : p.Coprime N
  · rw [heckeTGamma1_of_coprime hpN, heckeT_of_coprime hpN, LinearMap.add_apply,
      LinearMap.add_apply, ← slash_slash,
      slash_gamma0ToSigma0_eq_self hact hφ (gamma0Twist_mem_Gamma0 hpN)]
  · have hpN' : p ∣ N := (Nat.Prime.coprime_iff_not_dvd hp.out).not_left.mp hpN
    rw [heckeTGamma1_of_dvd hpN', heckeT_of_dvd hpN']

/-! ### The Hecke operators as endomorphisms of the modular symbols -/

/-- **`T_p` on the modular symbols of level `Γ₁(N)`**, for a prime `p`: the restriction of
`heckeTGamma1 act p` to an endomorphism of `Symb_{Γ₁(N)}(V)` (`heckeTGamma1_mem_symb`). -/
noncomputable def heckeTGamma1Symb [NeZero N] (hact : IsSlashExtension act ρ) (p : ℕ)
    [Fact p.Prime] :
    Module.End R (symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :=
  (heckeTGamma1 act p).restrict fun _ ↦ heckeTGamma1_mem_symb hact

/-- The modular symbol `heckeTGamma1Symb hact p φ` is `φ ∣ T_p`. -/
@[simp]
theorem coe_heckeTGamma1Symb_apply [NeZero N] (hact : IsSlashExtension act ρ) (p : ℕ)
    [Fact p.Prime] (φ : symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :
    (heckeTGamma1Symb hact p φ : degreeZero ℤ →+ V) = heckeTGamma1 act p φ :=
  (rfl)

/-- **`U_q` on the modular symbols of level `Γ₁(N)`**, for `q > 0` whose prime factors divide
`N`: the restriction of `heckeU act q` to an endomorphism of `Symb_{Γ₁(N)}(V)`
(`heckeU_mem_symb_gamma1`). -/
noncomputable def heckeUGamma1Symb (hact : IsSlashExtension act ρ) {q : ℕ} (hq : 0 < q)
    (hqN : q.primeFactors ⊆ N.primeFactors) :
    Module.End R (symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :=
  (heckeU act q).restrict fun _ ↦ heckeU_mem_symb_gamma1 hact hq hqN

/-- The modular symbol `heckeUGamma1Symb hact hq hqN φ` is `φ ∣ U_q`. -/
@[simp]
theorem coe_heckeUGamma1Symb_apply (hact : IsSlashExtension act ρ) {q : ℕ} (hq : 0 < q)
    (hqN : q.primeFactors ⊆ N.primeFactors)
    (φ : symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :
    (heckeUGamma1Symb hact hq hqN φ : degreeZero ℤ →+ V) = heckeU act q φ :=
  (rfl)

/-- **`T_p` through the diamond operator `⟨p⟩`**: for a prime `p ∤ N` and a modular symbol `φ` of
level `Γ₁(N)`, `φ ∣ T_p = (⟨p⟩ φ) ∣ diag(p, 1) + φ ∣ U_p`. -/
theorem coe_heckeTGamma1Symb_apply_of_coprime [NeZero N] (hact : IsSlashExtension act ρ) {p : ℕ}
    [hp : Fact p.Prime] (hpN : p.Coprime N)
    (φ : symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))) :
    (heckeTGamma1Symb hact p φ : degreeZero ℤ →+ V) =
      slash act (Sigma0.scale N p hp.out.pos hpN)
        (diamondSymb ρ (ZMod.unitOfCoprime p hpN) φ) + heckeU act p φ := by
  rw [coe_heckeTGamma1Symb_apply, heckeTGamma1_of_coprime hpN, LinearMap.add_apply,
    ← slash_slash, ← coe_diamondSymb_eq_slash hact _ (Gamma0Map_toHomUnits_gamma0Twist hpN)]

/-- **`T_p` on a diamond eigensymbol**: if `⟨p⟩ φ = a φ`, for instance if `φ` lies in the
`ε`-eigenspace of the diamond operators and `a = ε(p)`, then
`φ ∣ T_p = a (φ ∣ diag(p, 1)) + φ ∣ U_p`. -/
theorem coe_heckeTGamma1Symb_apply_of_diamondSymb_eq_smul [NeZero N]
    (hact : IsSlashExtension act ρ) {p : ℕ} [hp : Fact p.Prime] (hpN : p.Coprime N)
    {φ : symb (ρ.comp (Subgroup.inclusion (Gamma1_le_Gamma0 N)))} {a : R}
    (hφ : diamondSymb ρ (ZMod.unitOfCoprime p hpN) φ = a • φ) :
    (heckeTGamma1Symb hact p φ : degreeZero ℤ →+ V) =
      a • slash act (Sigma0.scale N p hp.out.pos hpN) (φ : degreeZero ℤ →+ V) +
        heckeU act p φ := by
  rw [coe_heckeTGamma1Symb_apply_of_coprime hact hpN, hφ, Submodule.coe_smul, map_smul]

/-! ### Commutation with the diamond operators -/

/-- **The diamond operators commute with `U_q` of level `Γ₁(N)`**, for every `q > 0` whose prime
factors divide `N`. -/
theorem commute_diamondSymb_heckeUGamma1Symb (hact : IsSlashExtension act ρ) (d : (ZMod N)ˣ)
    {q : ℕ} (hq : 0 < q) (hqN : q.primeFactors ⊆ N.primeFactors) :
    Commute (diamondSymb ρ d) (heckeUGamma1Symb hact hq hqN) := by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective d
  refine LinearMap.ext fun φ ↦ Subtype.ext ?_
  simp only [mul_apply_eq_comp, coe_heckeUGamma1Symb_apply, coe_diamondSymb_eq_slash hact g hg,
    heckeU_def]
  -- The lower-right entry of `g⁻¹ ∈ Γ₀(N)` is coprime to `N`, hence to `N ^ q`, which `q` divides.
  have hco : IsCoprime (((g : SL(2, ℤ))⁻¹ : SL(2, ℤ)) 1 1) (q : ℤ) := by
    have hgN := isCoprime_apply_one_one_of_mem_Gamma0 ((Gamma0 N).inv_mem g.property)
    rcases eq_or_ne N 0 with rfl | hN
    · obtain rfl : q = 1 := (Nat.primeFactors_eq_empty.mp
        (Finset.subset_empty.mp (by simpa using hqN))).resolve_left hq.ne'
      exact isCoprime_one_right
    · exact (hgN.pow_right (n := q)).of_isCoprime_of_dvd_right
        (by exact_mod_cast (Nat.dvd_pow_self_iff hq.ne' hN).mpr hqN)
  -- So conjugation by `g` fixes the double coset `Γ₁(N) diag(1, q) Γ₁(N)`.
  have hcg := conj_natDiagGL_mem_doubleCoset_of_isCoprime hq ((Gamma0 N).inv_mem g.property) hco
  rw [map_inv, inv_inv] at hcg
  refine slash_slashSum_of_mem_normalizer (hact.comp_inclusion _) (Gamma1_le_Gamma0 N)
    (g := natDiagGL 2 ![1, q]) ?_ ?_ (Gamma0_le_normalizer_Gamma1 N g.property) hcg φ.property
  · rw [doubleCoset_natDiagGL_eq_iUnion_rightCosets hq hqN]
    simp only [Sigma0.toGL_upperTri]
  · intro i j hij
    exact op_upperTriRep_smul_injective (G := Gamma1 N)
      (by simpa only [Sigma0.toGL_upperTri] using hij)

/-- **The diamond operators commute with `T_p` of level `Γ₁(N)`**, for every prime `p`. -/
theorem commute_diamondSymb_heckeTGamma1Symb [NeZero N] (hact : IsSlashExtension act ρ)
    (d : (ZMod N)ˣ) (p : ℕ) [hp : Fact p.Prime] :
    Commute (diamondSymb ρ d) (heckeTGamma1Symb hact p) := by
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective d
  refine LinearMap.ext fun φ ↦ Subtype.ext ?_
  simp only [mul_apply_eq_comp, coe_heckeTGamma1Symb_apply, coe_diamondSymb_eq_slash hact g hg]
  by_cases hpN : p.Coprime N
  · rw [heckeTGamma1_eq_slashSum hpN]
    -- Conjugation by `g` fixes the double coset `Γ₁(N) diag(1, p) Γ₁(N)`.
    have hcg := conj_natDiagGL_mem_doubleCoset_of_prime hp.out ((Gamma0 N).inv_mem g.property)
    rw [map_inv, inv_inv] at hcg
    refine slash_slashSum_of_mem_normalizer (hact.comp_inclusion _) (Gamma1_le_Gamma0 N)
      (doubleCoset_eq_iUnion_elim hp.out hpN) ?_ (Gamma0_le_normalizer_Gamma1 N g.property) hcg
      φ.property
    rw [op_toGL_elim_smul]
    exact op_primeRep_smul_injective hp.out.one_lt
  · have hpN' : p ∣ N := (Nat.Prime.coprime_iff_not_dvd hp.out).not_left.mp hpN
    have h := congrArg Subtype.val (LinearMap.congr_fun
      (commute_diamondSymb_heckeUGamma1Symb hact d hp.out.pos
        (Nat.primeFactors_mono hpN' (NeZero.ne N))).eq φ)
    simpa only [mul_apply_eq_comp, coe_heckeUGamma1Symb_apply,
      coe_diamondSymb_eq_slash hact g hg, heckeTGamma1_of_dvd hpN'] using h

end TauCeti.ModularSymbol
