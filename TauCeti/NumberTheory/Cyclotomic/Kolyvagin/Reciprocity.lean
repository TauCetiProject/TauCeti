/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.UnramifiedProductFormula
public import TauCeti.NumberTheory.DirichletCharacter.GaloisCharacter.CyclotomicPow
public import TauCeti.NumberTheory.GaloisRepresentation.Selmer.EvenOddCocycles
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Selmer.Basic
import TauCeti.Data.Nat.ModEq
import TauCeti.FieldTheory.KrullTopology
import TauCeti.NumberTheory.Cyclotomic.Inertia
import TauCeti.NumberTheory.Cyclotomic.Place.Decomposition
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.AboveLevel
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.CyclotomicInertia
import TauCeti.NumberTheory.NumberField.Cyclotomic.Ramification
import TauCeti.NumberTheory.NumberField.Cyclotomic.Splitting
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RingTheory.Valuation.CharZero
import TauCeti.RingTheory.Valuation.InfiniteGalois
import TauCeti.RingTheory.Valuation.Ramification.DecompositionGroup.InertiaSubgroup
import TauCeti.RingTheory.Valuation.ResidueCharacteristic

/-!
# Reciprocity at auxiliary primes for the odd components

Let `l` be a prime, `O` a `ℤ_l`-algebra, `ψ` an `O`-valued Dirichlet character mod `N` and
`Υ = cycᵉ ψ` (`TauCeti.GaloisRep.cyclotomicPowDirichlet`), with `cyc` the `l`-adic cyclotomic
character of `G_ℚ = Gal(Ω/ℚ)`, `Ω` the algebraic closure of `ℚ`. Let `Z : G_ℚ → V` be a locally
constant cocycle for `Υ⁻¹` with values in an `O`-module, vanishing on the inertia groups over
`ℚ(μ_N)` at the places away from `l`, and on the elements of the decomposition groups above `l`
with trivial cyclotomic character that fix `μ_N`.

Let `Z` be killed by `m`, let `q ≡ 1 mod N m` be a prime, `φ` an arithmetic Frobenius at a place
`𝔅` above `q`, `a ≡ 1 mod N` prime to `l`, and `y ∈ Ωˣ` fixed by `Gal(Ω/ℚ(μ_{N m}))`, a unit away
from `l` and `q` at every place where `Z` does not vanish on the decomposition group. The
reciprocity law (`TauCeti.GaloisRep.sum_mul_smul_apply_eq_zero`) says that

`(∑_u k_u uᵉ ψ(u)) · 2 (aᵉ - 1) · Z(φ) = 0`,

the sum running over the units `u` mod `N m`, with `k_u = ord_𝔅 (s_u y)` for an element `s_u`
acting on `μ_{N m}` by `u`.

The proof applies the product formula on valuations
(`TauCeti.GaloisRep.unramifiedProductFormula`) over `L = ℚ(μ_{N m})`, in which `q` splits
completely, to the character `2 (aᵉ - 1) Z` of `Gal(Ω/L)`. The places of `L` above `q` are the
places below `s_u⁻¹ 𝔅`, with Frobenius elements `s_u⁻¹ φ s_u`, at which `Z` takes the value
`Υ(s_u) Z(φ) = uᵉ ψ(u) Z(φ)`. At the places above `l` the factor `aᵉ - 1` kills the local
symbols: for an element `τ` of inertia with `cyc(τ) = a`, the commutators `[τ, g]` lie in the
local set above `l`, which gives `(aᵉ - 1) Z(g) = 0` on the decomposition group. The factor `2`
kills the real places when `N m ≤ 2`, and otherwise `L` is totally imaginary.

## Main results

* `TauCeti.GaloisRep.sum_mul_smul_apply_eq_zero`: the reciprocity law at the auxiliary prime `q`.

## References

* J. Coates and W. Sinnott, *An analogue of Stickelberger's theorem for the higher K-groups*,
  Invent. Math. 24 (1974), 149–161.
* K. Rubin, *Euler Systems*, Annals of Mathematics Studies 147, Princeton University Press, 2000,
  Chapter III, §4.

## Provenance

The counterpart of the main theorem is `New.OddPart.artin_reciprocity_of_mem_component` in
`src/Lib/Cyclotomic/Kolyvagin/ReciprocityComponentBounds.lean` of
https://github.com/leanprover-community/riemann-hypothesis (Apache 2.0, Copyright 2026 Anthropic,
PBC). No code was adapted: the proof here goes through the product formula on finite ideles.
-/

public section

open IsDedekindDomain NumberField
open scoped Pointwise commutatorElement ComplexConjugate

namespace TauCeti.GaloisRep

local notation "Ω" => AlgebraicClosure ℚ

/-- `χ M` is the cyclotomic character mod `M` on `Gal(Ω/ℚ)`. -/
local notation "χ" => localModularCyclotomicCharacter ℚ

/-- `χ M` is multiplicative on `Gal(Ω/ℚ)`. Its source `Field.absoluteGaloisGroup ℚ` is `Gal(Ω/ℚ)`
only by definition, so `rw [map_mul]` does not apply to elements of `Gal(Ω/ℚ)`; this form does. -/
private theorem localModularCyclotomicCharacter_mul (M : ℕ) [NeZero M] (g h : Gal(Ω/ℚ)) :
    χ M (g * h) = χ M g * χ M h :=
  map_mul (χ M) g h

/-- `χ M` commutes with inverses on `Gal(Ω/ℚ)`; see `localModularCyclotomicCharacter_mul`. -/
private theorem localModularCyclotomicCharacter_inv (M : ℕ) [NeZero M] (g : Gal(Ω/ℚ)) :
    χ M (g⁻¹ : Gal(Ω/ℚ)) = (χ M g)⁻¹ :=
  map_inv (χ M) g

/-- A homomorphism to a commutative group is trivial at commutators. -/
private theorem map_commutatorElement_eq_one {G A : Type*} [Group G] [CommGroup A] (f : G →* A)
    (g h : G) : f ⁅g, h⁆ = 1 := by
  rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
  exact Commute.all _ _

section Places

variable {O V : Type*} [CommRing O] {l : ℕ} [Fact l.Prime] [Algebra ℤ_[l] O] [AddCommGroup V]
  [Module O V] {N e : ℕ} [NeZero N] {ψ : DirichletCharacter O N}

/-- **The local symbols above `l`.** Let `Z` be a cocycle for `Υ⁻¹`, `Υ = cycᵉ ψ`, with values in
`lⁿ`-torsion, vanishing on the elements of the decomposition groups above `l` with trivial
`l`-adic cyclotomic character that fix the `N`-th roots of unity. For `a ≡ 1 mod N` prime to `l`,
`aᵉ - 1` kills the values of `Z` on the elements of a decomposition group above `l` fixing the
`N lⁿ`-th roots of unity. -/
private theorem pow_sub_one_smul_apply_eq_zero {X : Set Gal(Ω/ℚ)} {R : Set (Gal(Ω/ℚ) →₀ O)}
    {Z : Gal(Ω/ℚ) → V} {n : ℕ}
    (hZ : Z ∈ cocycleSelmerModule O V
      (fun g : Gal(Ω/ℚ) ↦ ((cyclotomicPowDirichlet ℚ l e ψ)⁻¹ g : O)) X R)
    (hT : ∀ g, l ^ n • Z g = 0) (hX : ∀ g ∈ cyclotomicKerAbove l ℚ Ω, χ N g = 1 → Z g = 0)
    {B : ValuationSubring Ω} (hB : B.valuation (l : Ω) < 1) {a : ℕ} (ha : a ≡ 1 [MOD N])
    (hal : ¬ l ∣ a) {g : Gal(Ω/ℚ)} (hgB : g ∈ B.decompositionGroup Gal(Ω/ℚ))
    (hg : χ (N * l ^ n) g = 1) :
    ((a : O) ^ e - 1) • Z g = 0 := by
  obtain ⟨v, hv, hlv⟩ := B.exists_liesOver_of_valuation_natCast_lt_one (K := ℚ)
    (Fact.out : l.Prime).ne_zero hB
  -- an element `τ` of inertia at `B` with `cyc(τ) = a`; it fixes the `N`-th roots of unity
  obtain ⟨τ, hτI, hτc⟩ :=
    ValuationSubring.exists_mem_inertiaSubgroup_coe_cyclotomicCharacter_eq_intCast hB
      (a := a) (by exact_mod_cast hal)
  rw [← ValuationSubring.inertiaGroup_algEquiv_eq_map_inertiaSubgroup] at hτI
  have hτa : (localCyclotomicCharacter l ℚ τ : ℤ_[l]) = a :=
    ((congrArg Units.val (localCyclotomicCharacter_apply l ℚ τ)).trans hτc).trans
      (Int.cast_natCast a)
  have hτN := localModularCyclotomicCharacter_eq_one_of_mem_inertiaGroup hB hτI ha hτa
  have hτD := B.inertiaGroup_le_decompositionGroup Gal(Ω/ℚ) hτI
  -- the commutator `⁅τ, g⁆` lies in the local set above `l` and fixes the `N`-th roots of unity
  have hcD : ⁅τ, g⁆ ∈ B.decompositionGroup Gal(Ω/ℚ) := by
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem hτD hgB) (inv_mem hτD)) (inv_mem hgB)
  have hker : ⁅τ, g⁆ ∈ cyclotomicKerAbove l ℚ Ω :=
    mem_cyclotomicKerAbove_iff.mpr ⟨decompositionSubgroup_subset_decompositionAbove
      (T := {v | (l : 𝓞 ℚ) ∈ v.asIdeal}) hlv hv ((B.mem_decompositionGroup_iff _).mp hcD),
      (localCyclotomicCharacter_apply l ℚ _).symm.trans
        (map_commutatorElement_eq_one (localCyclotomicCharacter l ℚ) τ g)⟩
  have hNc : χ N (⁅τ, g⁆ : Gal(Ω/ℚ)) = 1 := map_commutatorElement_eq_one (χ N) τ g
  -- `Z ⁅τ, g⁆ = Υ⁻¹(τ) Z(g) - Z(g)`, and it vanishes
  have hgs : ∀ x, ((cyclotomicPowDirichlet ℚ l e ψ)⁻¹ g : O) • Z x = Z x :=
    fun x ↦ inv_cyclotomicPowDirichlet_smul_eq_self hg (hT x)
  have hcs : ∀ x, ((cyclotomicPowDirichlet ℚ l e ψ)⁻¹ (τ * g * τ⁻¹) : O) • Z x = Z x :=
    fun x ↦ inv_cyclotomicPowDirichlet_smul_eq_self
      ((localModularCyclotomicCharacter_conj ℚ _ g τ).trans hg) (hT x)
  have hcomm : ((cyclotomicPowDirichlet ℚ l e ψ)⁻¹ τ : O) • Z g = Z g := by
    rw [← sub_eq_zero, ← apply_commutatorElement_of_mem_cocycleSelmerModule hZ hgs hcs]
    exact hX _ hker hNc
  -- so `Υ(τ) = aᵉ` acts trivially on `Z g`
  have hΥ : (cyclotomicPowDirichlet ℚ l e ψ τ : O) = (a : O) ^ e :=
    (coe_cyclotomicPowDirichlet_apply (K := ℚ) (l := l) (e := e) (ψ := ψ) τ).trans (by
      rw [hτa, hτN, map_natCast]
      simp)
  have hinv : ∀ (f : Field.absoluteGaloisGroup ℚ →* Oˣ) (x : Field.absoluteGaloisGroup ℚ),
      (f x : O) * (f⁻¹ x : O) = 1 := fun f x ↦ by rw [inv_apply, Units.mul_inv]
  calc ((a : O) ^ e - 1) • Z g
      = (cyclotomicPowDirichlet ℚ l e ψ τ : O) • ((cyclotomicPowDirichlet ℚ l e ψ)⁻¹ τ : O) • Z g
        - Z g := by rw [hcomm, sub_smul, one_smul, hΥ]
    _ = (1 : O) • Z g - Z g := by rw [smul_smul, hinv _ τ]
    _ = 0 := by rw [one_smul, sub_self]

end Places

section Reciprocity

open _root_.IntermediateField

/-- A cocycle vanishing on the inertia elements fixing `μ_N` at the places not above `l` vanishes
on those of the inertia group of any place `B ≠ Ω` at which `l` is a unit. -/
private theorem apply_eq_zero_of_mem_inertiaGroup {V : Type*} [AddCommGroup V] {l N : ℕ}
    [NeZero N] {Z : Gal(Ω/ℚ) → V}
    (hX : ∀ g ∈ inertiaAbove ℚ Ω {v | (l : 𝓞 ℚ) ∉ v.asIdeal}, χ N g = 1 → Z g = 0)
    {B : ValuationSubring Ω} (hB : B.valuation (l : Ω) = 1) (hBt : B ≠ ⊤) {g : Gal(Ω/ℚ)}
    (hg : g ∈ B.inertiaGroup Gal(Ω/ℚ)) (hgN : χ N g = 1) : Z g = 0 := by
  obtain ⟨v, hv⟩ := B.exists_liesOver_of_ne_top (K := ℚ) hBt
  have hlv : (l : 𝓞 ℚ) ∉ v.asIdeal := by
    rw [← (B.liesOver_iff.mp hv l), ValuationSubring.mem_nonunits_iff, map_natCast, hB]
    exact lt_irrefl 1
  rw [ValuationSubring.inertiaGroup_algEquiv_eq_map_inertiaSubgroup] at hg
  exact hX g (map_inertiaSubgroup_subset_inertiaAbove (T := {v | (l : 𝓞 ℚ) ∉ v.asIdeal}) hlv hv hg)
    hgN

/-- A cocycle vanishing on the inertia elements fixing `μ_N` at the places not above `l` vanishes
on those of the inertia group of any place above a prime `q` not dividing `l`. -/
private theorem apply_eq_zero_of_mem_inertiaGroup_of_valuation_natCast_lt_one {V : Type*}
    [AddCommGroup V] {l N : ℕ} [NeZero N] {Z : Gal(Ω/ℚ) → V}
    (hX : ∀ g ∈ inertiaAbove ℚ Ω {v | (l : 𝓞 ℚ) ∉ v.asIdeal}, χ N g = 1 → Z g = 0) {q : ℕ}
    (hq : q.Prime) (hql : ¬ q ∣ l) {B : ValuationSubring Ω} (hB : B.valuation (q : Ω) < 1)
    {g : Gal(Ω/ℚ)} (hg : g ∈ B.inertiaGroup Gal(Ω/ℚ)) (hgN : χ N g = 1) : Z g = 0 := by
  obtain ⟨v, hv, -⟩ := B.exists_liesOver_of_valuation_natCast_lt_one (K := ℚ) hq.ne_zero hB
  refine apply_eq_zero_of_mem_inertiaGroup hX ?_
    (hv.ne_top_of_ne_bot (FaithfulSMul.algebraMap_injective _ _) v.ne_bot) hg hgN
  rwa [B.valuation_natCast_eq_one_iff,
    (B.ringChar_residueField_eq_iff_valuation_lt_one hq).mpr hB]

section Translates

open _root_.IntermediateField

variable {M : ℕ} [NeZero M] {μ : Ω} (hμ : IsPrimitiveRoot μ M) {q : ℕ} (hq : q.Prime)
  {𝔅 : ValuationSubring Ω} (h𝔅 : 𝔅.valuation (q : Ω) < 1) {s : (ZMod M)ˣ → Gal(Ω/ℚ)}
  (hs : ∀ u, χ M (s u) = u) {w : (ZMod M)ˣ → HeightOneSpectrum (𝓞 ℚ⟮μ⟯)}
  (hw : ∀ u, ((s u)⁻¹ • 𝔅).LiesOver (w u))
include hμ hq h𝔅 hs hw

/-- For `q ≡ 1 mod M`, the places of `ℚ(μ)` below the translates `(s u)⁻¹ • 𝔅`, with `s u` acting
on `μ_M` by `u`, are distinct. -/
private theorem injective_of_liesOver_inv_smul (hqM : M ∣ q - 1) : Function.Injective w := by
  have : IsCyclotomicExtension {M} ℚ ℚ⟮μ⟯ := hμ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have := IsCyclotomicExtension.numberField {M} ℚ ℚ⟮μ⟯
  intro u u' huu
  -- an automorphism `g'` over `ℚ(μ)` carries `(s u)⁻¹ • 𝔅` to `(s u')⁻¹ • 𝔅`
  obtain ⟨g', hg'⟩ := ValuationSubring.exists_algEquiv_smul_eq_of_comap_eq_of_isGalois
    ((hw u).comap_eq.trans (by rw [huu]; exact (hw u').comap_eq.symm))
  have hD : s u' * g'.restrictScalars ℚ * (s u)⁻¹ ∈ 𝔅.decompositionGroup Gal(Ω/ℚ) := by
    rw [ValuationSubring.mem_decompositionGroup_iff,
      mul_smul (s u' * g'.restrictScalars ℚ) (s u)⁻¹ 𝔅,
      mul_smul (s u') (g'.restrictScalars ℚ) ((s u)⁻¹ • 𝔅), ValuationSubring.restrictScalars_smul,
      hg', smul_inv_smul (s u') 𝔅]
  have h1 : χ M (s u' * g'.restrictScalars ℚ * (s u)⁻¹) = 1 :=
    (localModularCyclotomicCharacter_apply ℚ _ _).trans
      (ValuationSubring.modularCyclotomicCharacter_eq_one_of_mem_decompositionGroup hq h𝔅 hqM _ hD)
  rw [localModularCyclotomicCharacter_mul, localModularCyclotomicCharacter_mul, hs,
    localModularCyclotomicCharacter_restrictScalars_eq_one hμ, mul_one,
    localModularCyclotomicCharacter_inv, hs, mul_inv_eq_one] at h1
  exact h1.symm

/-- Every place of `ℚ(μ)` above `q` lies below one of the translates `(s u)⁻¹ • 𝔅`, with `s u`
acting on `μ_M` by `u`. -/
private theorem mem_range_of_liesOver {v : HeightOneSpectrum (𝓞 ℚ⟮μ⟯)} {B : ValuationSubring Ω}
    (hB : B.LiesOver v) (hqB : B.valuation (q : Ω) < 1) : v ∈ Set.range w := by
  -- the places of `Ω` above `q` are conjugate
  obtain ⟨g, hg⟩ := ValuationSubring.exists_algEquiv_smul_eq_of_comap_eq_of_isGalois
    (ValuationSubring.comap_algebraMap_rat_eq_of_natCast_mem_nonunits hq
      (𝔅.mem_nonunits_iff.mpr h𝔅) (B.mem_nonunits_iff.mpr hqB))
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, χ M g * u₀ = 1 := ⟨_, mul_inv_cancel _⟩
  -- `g * s u₀` fixes `μ`, and carries `(s u₀)⁻¹ • 𝔅` to `B`
  obtain ⟨g', hg'⟩ := exists_restrictScalars_eq_of_localModularCyclotomicCharacter_eq_one hμ
    (g := g * s u₀) (by rw [localModularCyclotomicCharacter_mul, hs, hu₀])
  have hB' : g' • (s u₀)⁻¹ • 𝔅 = B := by
    rw [← ValuationSubring.restrictScalars_smul (R := ℚ), hg',
      mul_smul g (s u₀) ((s u₀)⁻¹ • 𝔅), smul_inv_smul (s u₀) 𝔅, hg]
  exact ⟨u₀, ValuationSubring.LiesOver.unique B
    (hB' ▸ ValuationSubring.LiesOver.smul_algEquiv _ (hw u₀) g') hB⟩

omit hw in
/-- **The product formula over `ℚ(μ_M)` at a split prime.** Let `q ≡ 1 mod M` be a prime, `φ` an
arithmetic Frobenius element at a place `𝔅` of `Ω` above `q`, and `φ' u` automorphisms over
`ℚ(μ)` restricting to `(s u)⁻¹ φ (s u)`, with `s u` acting on `μ_M` by `u`. Let `χ'` be a locally
constant character of `Gal(Ω/ℚ(μ))`, trivial at complex conjugations and on the inertia groups
above `q`, and at every other place of `Ω` trivial on the decomposition group or on the inertia
group with `y` a unit there. If `k u` is the order of `s u y` at `𝔅`, then
`∑_u k u • χ'(φ' u) = 0`. -/
private theorem sum_zsmul_toAdd_eq_zero (hqM : q ≡ 1 [MOD M]) {φ : Gal(Ω/ℚ)}
    (hφ : 𝔅.IsFrob Gal(Ω/ℚ) q φ) {V : Type*} [AddCommGroup V]
    (χ' : (Ω ≃ₐ[ℚ⟮μ⟯] Ω) →* Multiplicative V) (hχ : IsLocallyConstant χ')
    (hreal : ∀ g : Ω ≃ₐ[ℚ⟮μ⟯] Ω, ∀ σ : Ω →+* ℂ, (∀ x, σ (g x) = conj (σ x)) → χ' g = 1)
    (hI : ∀ B : ValuationSubring Ω, B.valuation (q : Ω) < 1 →
      ∀ g ∈ B.inertiaGroup (Ω ≃ₐ[ℚ⟮μ⟯] Ω), χ' g = 1)
    {y : ℚ⟮μ⟯} (hy : y ≠ 0)
    (hoff : ∀ B : ValuationSubring Ω, B ≠ ⊤ → B.valuation (q : Ω) = 1 →
      (∀ g ∈ B.decompositionGroup (Ω ≃ₐ[ℚ⟮μ⟯] Ω), χ' g = 1) ∨
        ((∀ g ∈ B.inertiaGroup (Ω ≃ₐ[ℚ⟮μ⟯] Ω), χ' g = 1) ∧ B.valuation (y : Ω) = 1))
    (k : (ZMod M)ˣ → ℤ) (hk : ∀ u, 𝔅.valuation (s u y) = 𝔅.valuation (q : Ω) ^ k u)
    (φ' : (ZMod M)ˣ → Ω ≃ₐ[ℚ⟮μ⟯] Ω)
    (hφ' : ∀ u, (φ' u).restrictScalars ℚ = (s u)⁻¹ * φ * (s u)⁻¹⁻¹) :
    ∑ u, k u • (χ' (φ' u)).toAdd = 0 := by
  classical
  have : IsCyclotomicExtension {M} ℚ ℚ⟮μ⟯ := hμ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : NumberField ℚ⟮μ⟯ := IsCyclotomicExtension.numberField {M} ℚ _
  have : Fact q.Prime := ⟨hq⟩
  -- the places `w u` of `ℚ(μ)` below `(s u)⁻¹ • 𝔅`, with residue fields of `q` elements
  have hAq : ∀ u, ((s u)⁻¹ • 𝔅).valuation (q : Ω) < 1 := fun u ↦
    isAboveLevel_iff.mp ((isAboveLevel_smul_iff _).mpr (isAboveLevel_iff.mpr h𝔅))
  choose w hw hwq using fun u ↦
    ((s u)⁻¹ • 𝔅).exists_liesOver_of_valuation_natCast_lt_one (K := ℚ⟮μ⟯) hq.ne_zero (hAq u)
  have hwL : ∀ u, (w u).asIdeal.LiesOver (Ideal.span {(q : ℤ)}) := fun u ↦
    (NumberField.liesOver_span_natCast_iff (w u).isPrime.ne_top).mpr (hwq u)
  have hcard : ∀ u, Nat.card (𝓞 ℚ⟮μ⟯ ⧸ (w u).asIdeal) = q := fun u ↦ by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
      TauCeti.NumberField.absNorm_eq_of_modEq_one hqM]
  -- the Frobenius elements
  have hFrob : ∀ u, ((s u)⁻¹ • 𝔅).IsFrob (Ω ≃ₐ[ℚ⟮μ⟯] Ω) (Nat.card (𝓞 ℚ⟮μ⟯ ⧸ (w u).asIdeal))
      (φ' u) := fun u ↦ by
    have h := (ValuationSubring.IsFrob.conj _ _ hφ (s u)⁻¹).comap (f := RingHom.id Ω)
      (σ := φ' u) fun x ↦ by
        rw [← hφ' u, RingHom.id_apply, RingHom.id_apply, AlgEquiv.smul_def, AlgEquiv.smul_def,
          AlgEquiv.restrictScalars_apply]
    rwa [ValuationSubring.comap_id, ← hcard u] at h
  -- the places above `q` are the `w u`
  have hplaces : ∀ v ∉ Set.range w, ∀ B : ValuationSubring Ω, B.LiesOver v →
      (∀ g ∈ B.decompositionGroup (Ω ≃ₐ[ℚ⟮μ⟯] Ω), χ' g = 1) ∨
        ((∀ g ∈ B.inertiaGroup (Ω ≃ₐ[ℚ⟮μ⟯] Ω), χ' g = 1) ∧ v.valuation ℚ⟮μ⟯ y = 1) := by
    intro v hv B hB
    rcases ((B.valuation_le_one_iff _).mpr (natCast_mem B q)).lt_or_eq with hqB | hqB
    · exact absurd (mem_range_of_liesOver hμ hq h𝔅 hs hw hB hqB) hv
    · exact (hoff B (hB.ne_top_of_ne_bot (FaithfulSMul.algebraMap_injective _ _) v.ne_bot)
        hqB).imp_right fun h ↦
          ⟨h.1, (ValuationSubring.LiesOver.valuation_algebraMap_eq_one_iff B hB y).mp h.2⟩
  have key := unramifiedProductFormula w (fun u ↦ (s u)⁻¹ • 𝔅) φ' χ' hy hχ
    (fun g σ hσ _ ↦ hreal g σ hσ)
    (injective_of_liesOver_inv_smul hμ hq h𝔅 hs hw ((Nat.modEq_iff_dvd' hq.one_le).mp hqM.symm))
    hw (fun u ↦ hI _ (hAq u)) hFrob hplaces
  -- the orders of `y` at the places `w u`
  refine Eq.trans (Finset.sum_congr rfl fun u _ ↦ ?_) key
  rw [ValuationSubring.LiesOver.ord_eq_of_valuation_eq_zpow _ (hw u) hy
    (IsCyclotomicExtension.Rat.valuation_natCast_eq_exp_neg_one (hq.not_dvd_of_modEq_one hqM)
      (w u))]
  have h := (ValuationSubring.valuation_pointwise_smul_smul_eq_iff 𝔅 (s u)⁻¹
    (a := s u • (y : Ω)) (b := (q : Ω) ^ k u)).mpr (by rw [AlgEquiv.smul_def, hk, map_zpow₀])
  rwa [inv_smul_smul, AlgEquiv.smul_def, map_zpow₀, map_natCast, map_zpow₀,
    ← map_natCast (algebraMap ℚ⟮μ⟯ Ω)] at h

end Translates

variable {O V : Type*} [CommRing O] {l : ℕ} [Fact l.Prime] [Algebra ℤ_[l] O] [AddCommGroup V]
  [Module O V] {N e m : ℕ} [NeZero N] [NeZero m] {ψ : DirichletCharacter O N}

/-- At the conjugate of `φ ∈ Gal(Ω/ℚ(μ_{N m}))` by `s⁻¹`, for `s` acting on `μ_{N m}` by `u`, a
cocycle `Z` for `Υ⁻¹` with values in `lⁿ`-torsion takes the value `uᵉ ψ(u) Z(φ)`. -/
private theorem apply_inv_mul_mul_inv_inv_eq_smul {X : Set Gal(Ω/ℚ)} {R : Set (Gal(Ω/ℚ) →₀ O)}
    {Z : Gal(Ω/ℚ) → V} {n : ℕ}
    (hZ : Z ∈ cocycleSelmerModule O V
      (fun g : Gal(Ω/ℚ) ↦ ((cyclotomicPowDirichlet ℚ l e ψ)⁻¹ g : O)) X R)
    (hT : ∀ g, l ^ n • Z g = 0) (hNM : N * l ^ n ∣ N * m) {φ : Gal(Ω/ℚ)} (hφ : χ (N * m) φ = 1)
    {s : Gal(Ω/ℚ)} {u : (ZMod (N * m))ˣ} (hs : χ (N * m) s = u) :
    Z (s⁻¹ * φ * s⁻¹⁻¹) =
      (((u : ZMod (N * m)).val ^ e : ℕ) * ψ (u : ZMod (N * m)).val : O) • Z φ := by
  have hρ : ∀ x : Field.absoluteGaloisGroup ℚ,
      (cyclotomicPowDirichlet ℚ l e ψ)⁻¹ x⁻¹ = cyclotomicPowDirichlet ℚ l e ψ x :=
    fun x ↦ by rw [inv_apply, map_inv, inv_inv]
  have h1 : Z (s⁻¹ * φ * s⁻¹⁻¹) = ((cyclotomicPowDirichlet ℚ l e ψ)⁻¹ s⁻¹ : O) • Z φ :=
    apply_conj_of_mem_cocycleSelmerModule hZ (fun h ↦ inv_cyclotomicPowDirichlet_smul_eq_self
      (localModularCyclotomicCharacter_eq_one_of_dvd hNM hφ) (hT h)) s⁻¹
  rw [h1, congrArg Units.val (hρ s), cyclotomicPowDirichlet_smul (g := s)
    (a := (u : ZMod (N * m)).val) (coe_localModularCyclotomicCharacter_eq_of_dvd hNM
      (by rw [hs]; exact (ZMod.natCast_zmod_val _).symm)) (hT φ)]

/-- **The local conditions away from `q`.** At a place `B ≠ Ω` of `Ω` at which `q` is a unit,
`2 (aᵉ - 1) Z` vanishes on the elements of the decomposition group fixing `μ_{N m}`, or `y` is a
unit at `B` and `2 (aᵉ - 1) Z` vanishes on those of the inertia group: above `l` the factor
`aᵉ - 1` kills the local values of `Z`, and prime to `l q` this is the hypothesis on `Z` and `y`. -/
private theorem forall_mem_decompositionGroup_smul_apply_eq_zero_or {R : Set (Gal(Ω/ℚ) →₀ O)}
    {Z : Gal(Ω/ℚ) → V} {n : ℕ}
    (hZ : Z ∈ cocycleSelmerModule O V
      (fun g : Gal(Ω/ℚ) ↦ ((cyclotomicPowDirichlet ℚ l e ψ)⁻¹ g : O))
      ((inertiaAbove ℚ Ω {v | (l : 𝓞 ℚ) ∉ v.asIdeal} ∪ cyclotomicKerAbove l ℚ Ω) ∩
        {g | χ N g = 1}) R)
    (hT : ∀ g, l ^ n • Z g = 0) (hNM : N * l ^ n ∣ N * m) {a : ℕ} (ha : a ≡ 1 [MOD N])
    (hal : ¬ l ∣ a) {q : ℕ} {y : Ω}
    (hoff : ∀ B : ValuationSubring Ω, B.valuation (l : Ω) = 1 → B.valuation (q : Ω) = 1 →
      (∀ g ∈ B.decompositionGroup Gal(Ω/ℚ), Z g = 0) ∨ B.valuation y = 1)
    {B : ValuationSubring Ω} (hBt : B ≠ ⊤) (hqB : B.valuation (q : Ω) = 1) :
    (∀ g ∈ B.decompositionGroup Gal(Ω/ℚ), χ (N * m) g = 1 →
        (2 * ((a : O) ^ e - 1)) • Z g = 0) ∨
      ((∀ g ∈ B.inertiaGroup Gal(Ω/ℚ), χ (N * m) g = 1 → (2 * ((a : O) ^ e - 1)) • Z g = 0) ∧
        B.valuation y = 1) := by
  obtain ⟨-, -, hX, -⟩ := mem_cocycleSelmerModule_iff.mp hZ
  rcases ((B.valuation_le_one_iff _).mpr (natCast_mem B l)).lt_or_eq with hl | hl
  · exact Or.inl fun g hg hgM ↦ by
      rw [mul_smul, pow_sub_one_smul_apply_eq_zero hZ hT (fun g h1 h2 ↦ hX g ⟨Or.inr h1, h2⟩) hl
        ha hal hg (localModularCyclotomicCharacter_eq_one_of_dvd hNM hgM), smul_zero]
  refine (hoff B hl hqB).imp (fun hD g hg _ ↦ by rw [hD g hg, smul_zero])
    fun hy1 ↦ ⟨fun g hg hgM ↦ ?_, hy1⟩
  rw [apply_eq_zero_of_mem_inertiaGroup (fun g h1 h2 ↦ hX g ⟨Or.inl h1, h2⟩) hl hBt hg
    (localModularCyclotomicCharacter_eq_one_of_dvd (dvd_mul_right N m) hgM), smul_zero]

/-- A cocycle `Z` for `Υ⁻¹` with values in `lⁿ`-torsion is additive in its first argument on the
elements fixing `μ_{N m}`, on which `Υ⁻¹` acts trivially. -/
private theorem apply_mul_eq_add {X : Set Gal(Ω/ℚ)} {R : Set (Gal(Ω/ℚ) →₀ O)}
    {Z : Gal(Ω/ℚ) → V} {n : ℕ}
    (hZ : Z ∈ cocycleSelmerModule O V
      (fun g : Gal(Ω/ℚ) ↦ ((cyclotomicPowDirichlet ℚ l e ψ)⁻¹ g : O)) X R)
    (hT : ∀ g, l ^ n • Z g = 0) (hNM : N * l ^ n ∣ N * m) (g h : Gal(Ω/ℚ))
    (hg : χ (N * m) g = 1) : Z (g * h) = Z g + Z h := by
  rw [apply_mul_of_mem_cocycleSelmerModule hZ, inv_cyclotomicPowDirichlet_smul_eq_self
    (localModularCyclotomicCharacter_eq_one_of_dvd hNM hg) (hT h)]

section Character

variable {M : ℕ} [NeZero M] {Z : Gal(Ω/ℚ) → V}
  (hadd : ∀ g h : Gal(Ω/ℚ), χ M g = 1 → Z (g * h) = Z g + Z h)
include hadd

/-- A locally constant map `Z` on `Gal(Ω/ℚ)`, additive on the elements fixing `μ_M`, gives the
locally constant character `g ↦ c • Z g` of `Gal(Ω/ℚ(μ))`, for `μ` a primitive `M`-th root of
unity. -/
private theorem exists_monoidHom_eq_ofAdd_smul {μ : Ω} (hμ : IsPrimitiveRoot μ M)
    (hloc : IsLocallyConstant Z) (c : O) :
    ∃ χ' : (Ω ≃ₐ[ℚ⟮μ⟯] Ω) →* Multiplicative V, IsLocallyConstant χ' ∧
      ∀ g, χ' g = Multiplicative.ofAdd (c • Z (g.restrictScalars ℚ)) := by
  let χ' : (Ω ≃ₐ[ℚ⟮μ⟯] Ω) →* Multiplicative V :=
    MonoidHom.mk' (fun g ↦ Multiplicative.ofAdd (c • Z (AlgEquiv.restrictScalarsHom ℚ g)))
      fun g h ↦ by
        have hg := localModularCyclotomicCharacter_restrictScalars_eq_one hμ g
        rw [← AlgEquiv.restrictScalarsHom_apply] at hg
        rw [map_mul, hadd _ _ hg, smul_add, ofAdd_add]
  -- the underlying function of `MonoidHom.mk' f _` is `f` by definition
  have hχ' : ⇑χ' = (fun z ↦ Multiplicative.ofAdd (c • z)) ∘ Z ∘ AlgEquiv.restrictScalarsHom ℚ :=
    rfl
  refine ⟨χ', ?_, fun g ↦ by
    rw [hχ', Function.comp_apply, Function.comp_apply, AlgEquiv.restrictScalarsHom_apply]⟩
  rw [hχ']
  exact (hloc.comp_continuous (AlgEquiv.continuous_restrictScalarsHom ℚ ℚ⟮μ⟯ Ω)).comp _

/-- A map `Z` on `Gal(Ω/ℚ)`, additive on the elements fixing `μ_M`, is killed by `2` at the complex
conjugations fixing `μ_M`, as they have order `2`. -/
private theorem two_smul_apply_eq_zero_of_forall_apply_eq_conj {g : Gal(Ω/ℚ)} (hg : χ M g = 1)
    {σ : Ω →+* ℂ} (hσ : ∀ x, σ (g x) = conj (σ x)) : (2 : O) • Z g = 0 := by
  have hinv : g * g = 1 := AlgEquiv.ext fun x ↦ σ.injective <| by
    rw [AlgEquiv.mul_apply, AlgEquiv.one_apply, hσ, hσ, Complex.conj_conj]
  have h1 : Z 1 = 0 := by simpa using hadd 1 1 (map_one (χ M))
  rw [two_smul, ← hadd g g hg, hinv, h1]

end Character

/-- **The character `2 (aᵉ - 1) Z` of `Gal(Ω/ℚ(μ_{N m}))`.** It is locally constant, trivial at
complex conjugations and unramified above a prime `q ≠ l`. At every other place it is trivial on
the decomposition group, or on the inertia group with `y` a unit there. -/
private theorem exists_monoidHom_eq_ofAdd_two_mul_smul {R : Set (Gal(Ω/ℚ) →₀ O)}
    {Z : Gal(Ω/ℚ) → V} {n : ℕ}
    (hZ : Z ∈ cocycleSelmerModule O V
      (fun g : Gal(Ω/ℚ) ↦ ((cyclotomicPowDirichlet ℚ l e ψ)⁻¹ g : O))
      ((inertiaAbove ℚ Ω {v | (l : 𝓞 ℚ) ∉ v.asIdeal} ∪ cyclotomicKerAbove l ℚ Ω) ∩
        {g | χ N g = 1}) R)
    (hT : ∀ g, l ^ n • Z g = 0) (hNM : N * l ^ n ∣ N * m) {a : ℕ} (ha : a ≡ 1 [MOD N])
    (hal : ¬ l ∣ a) {q : ℕ} (hq : q.Prime) (hql : ¬ q ∣ l) {y : Ω}
    (hoff : ∀ B : ValuationSubring Ω, B.valuation (l : Ω) = 1 → B.valuation (q : Ω) = 1 →
      (∀ g ∈ B.decompositionGroup Gal(Ω/ℚ), Z g = 0) ∨ B.valuation y = 1)
    {μ : Ω} (hμ : IsPrimitiveRoot μ (N * m)) :
    ∃ χ' : (Ω ≃ₐ[ℚ⟮μ⟯] Ω) →* Multiplicative V, IsLocallyConstant χ' ∧
      (∀ g, χ' g = Multiplicative.ofAdd ((2 * ((a : O) ^ e - 1)) • Z (g.restrictScalars ℚ))) ∧
      (∀ g : Ω ≃ₐ[ℚ⟮μ⟯] Ω, ∀ σ : Ω →+* ℂ, (∀ x, σ (g x) = conj (σ x)) → χ' g = 1) ∧
      (∀ B : ValuationSubring Ω, B.valuation (q : Ω) < 1 →
        ∀ g ∈ B.inertiaGroup (Ω ≃ₐ[ℚ⟮μ⟯] Ω), χ' g = 1) ∧
      ∀ B : ValuationSubring Ω, B ≠ ⊤ → B.valuation (q : Ω) = 1 →
        (∀ g ∈ B.decompositionGroup (Ω ≃ₐ[ℚ⟮μ⟯] Ω), χ' g = 1) ∨
          ((∀ g ∈ B.inertiaGroup (Ω ≃ₐ[ℚ⟮μ⟯] Ω), χ' g = 1) ∧ B.valuation y = 1) := by
  obtain ⟨hloc, -, hX, -⟩ := mem_cocycleSelmerModule_iff.mp hZ
  have hadd := apply_mul_eq_add hZ hT hNM
  obtain ⟨χ', hχloc, hχ'⟩ := exists_monoidHom_eq_ofAdd_smul hadd hμ hloc (2 * ((a : O) ^ e - 1))
  have hr := localModularCyclotomicCharacter_restrictScalars_eq_one hμ
  have hχ1 : ∀ g, (2 * ((a : O) ^ e - 1)) • Z (g.restrictScalars ℚ) = 0 → χ' g = 1 :=
    fun g h ↦ by rw [hχ', h, ofAdd_zero]
  refine ⟨χ', hχloc, hχ', fun g σ hσ ↦ hχ1 g ?_, fun B hqB g hg ↦ hχ1 g ?_, fun B hBt hqB ↦ ?_⟩
  · -- complex conjugations
    rw [mul_comm, mul_smul, two_smul_apply_eq_zero_of_forall_apply_eq_conj hadd (hr g) hσ,
      smul_zero]
  · -- the inertia groups above `q`
    rw [apply_eq_zero_of_mem_inertiaGroup_of_valuation_natCast_lt_one
      (fun g h1 h2 ↦ hX g ⟨Or.inl h1, h2⟩) hq hql hqB
      (ValuationSubring.restrictScalars_mem_inertiaGroup hg)
      (localModularCyclotomicCharacter_eq_one_of_dvd (dvd_mul_right N m) (hr g)), smul_zero]
  · -- the other places, through the restriction to `Gal(Ω/ℚ)`
    exact (forall_mem_decompositionGroup_smul_apply_eq_zero_or hZ hT hNM ha hal hoff hBt hqB).imp
      (fun h g hg ↦ hχ1 g
        (h _ (ValuationSubring.restrictScalars_mem_decompositionGroup_iff.mpr hg) (hr g)))
      fun h ↦ ⟨fun g hg ↦ hχ1 g
        (h.1 _ (ValuationSubring.restrictScalars_mem_inertiaGroup hg) (hr g)), h.2⟩

/-- **Reciprocity at an auxiliary prime.** Let `Z` be a locally constant cocycle of `Gal(Ω/ℚ)`
for `Υ⁻¹`, `Υ = cycᵉ ψ` (`TauCeti.GaloisRep.cyclotomicPowDirichlet`), vanishing on the elements
fixing `μ_N` of the inertia groups at the places not above `l` and of the local sets
`TauCeti.GaloisRep.cyclotomicKerAbove` above `l`, and killed by `m`. Let `q ≡ 1 mod N m` be a
prime, `φ` an arithmetic Frobenius element at a place `𝔅` of `Ω` above `q`, `a ≡ 1 mod N` prime
to `l`, and `y ∈ Ωˣ` fixed by `Gal(Ω/ℚ(μ_{N m}))` such that at every place `B` of `Ω` prime to
`l q`, either `Z` vanishes on the decomposition group or `y` is a unit. For elements `s u` acting
on `μ_{N m}` by the units `u` mod `N m` and `k u = ord_𝔅 (s u y)`,
`(∑_u k_u uᵉ ψ(u)) · 2 (aᵉ - 1) · Z(φ) = 0`. -/
theorem sum_mul_smul_apply_eq_zero {R : Set (Gal(Ω/ℚ) →₀ O)} {Z : Gal(Ω/ℚ) → V}
    (hZ : Z ∈ cocycleSelmerModule O V
      (fun g : Gal(Ω/ℚ) ↦ ((cyclotomicPowDirichlet ℚ l e ψ)⁻¹ g : O))
      ((inertiaAbove ℚ Ω {v | (l : 𝓞 ℚ) ∉ v.asIdeal} ∪ cyclotomicKerAbove l ℚ Ω) ∩
        {g | χ N g = 1}) R)
    (hm : ∀ g, m • Z g = 0) {q : ℕ} (hq : q.Prime) (hqm : q ≡ 1 [MOD N * m])
    {𝔅 : ValuationSubring Ω} (h𝔅 : 𝔅.valuation (q : Ω) < 1) {φ : Gal(Ω/ℚ)}
    (hφ : 𝔅.IsFrob Gal(Ω/ℚ) q φ) {a : ℕ} (ha : a ≡ 1 [MOD N]) (hal : ¬ l ∣ a) {y : Ω}
    (hy0 : y ≠ 0) (hy : ∀ g : Gal(Ω/ℚ), χ (N * m) g = 1 → g y = y)
    (hoff : ∀ B : ValuationSubring Ω, B.valuation (l : Ω) = 1 → B.valuation (q : Ω) = 1 →
      (∀ g ∈ B.decompositionGroup Gal(Ω/ℚ), Z g = 0) ∨ B.valuation y = 1)
    (s : (ZMod (N * m))ˣ → Gal(Ω/ℚ)) (hs : ∀ u, χ (N * m) (s u) = u) (k : (ZMod (N * m))ˣ → ℤ)
    (hk : ∀ u, 𝔅.valuation (s u y) = 𝔅.valuation (q : Ω) ^ k u) :
    ((∑ u : (ZMod (N * m))ˣ,
      (k u : O) * (((u : ZMod (N * m)).val ^ e : ℕ) * ψ (u : ZMod (N * m)).val)) *
        (2 * ((a : O) ^ e - 1))) • Z φ = 0 := by
  -- The proof applies the product formula over `L = ℚ(μ_{N m})` to the character
  -- `χ' g = 2 (aᵉ - 1) Z(g)` of `Gal(Ω/L)`, at the places below `(s u)⁻¹ • 𝔅`.
  -- `Z` takes values in `lⁿ`-torsion, `n = v_l(m)`; for `n = 0` it vanishes
  set n := m.factorization l
  have hT : ∀ g, l ^ n • Z g = 0 :=
    fun g ↦ PadicInt.pow_factorization_smul_eq_zero O (NeZero.ne m) (hm g)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [show Z φ = 0 by simpa [hn] using hT φ, smul_zero]
  have hNM : N * l ^ n ∣ N * m := Nat.mul_dvd_mul_left N (Nat.ordProj_dvd m l)
  have hql : ¬ q ∣ l := fun h ↦ hq.not_dvd_of_modEq_one hqm
    (h.trans ((Nat.dvd_of_factorization_pos hn.ne').trans (dvd_mul_left m N)))
  obtain ⟨μ, hμ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω (N * m)
  obtain ⟨χ', hχloc, hχ', hreal, hI, hplaces⟩ :=
    exists_monoidHom_eq_ofAdd_two_mul_smul hZ hT hNM ha hal hq hql hoff hμ
  have hφM : χ (N * m) φ = 1 := (localModularCyclotomicCharacter_apply ℚ _ φ).trans
    (ValuationSubring.modularCyclotomicCharacter_eq_one_of_mem_decompositionGroup hq h𝔅
      ((Nat.modEq_iff_dvd' hq.one_le).mp hqm.symm) _ hφ.mem_decompositionGroup)
  choose φ' hφ' using fun u ↦ exists_restrictScalars_eq_of_localModularCyclotomicCharacter_eq_one hμ
    ((localModularCyclotomicCharacter_conj ℚ (N * m) φ (s u)⁻¹).trans hφM)
  have key := sum_zsmul_toAdd_eq_zero hμ hq h𝔅 hs hqm hφ χ' hχloc hreal hI
    (y := ⟨y, mem_adjoin_of_forall_localModularCyclotomicCharacter_eq_one hμ hy⟩)
    (fun h ↦ hy0 (congrArg Subtype.val h)) hplaces k hk φ' hφ'
  -- evaluate: `χ'(φ' u) = 2 (aᵉ - 1) Υ(s u) Z(φ) = 2 (aᵉ - 1) uᵉ ψ(u) Z(φ)`
  simp only [hχ', hφ', toAdd_ofAdd,
    apply_inv_mul_mul_inv_inv_eq_smul hZ hT hNM hφM (hs _)] at key
  rw [Finset.sum_mul, Finset.sum_smul, ← key]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul O, smul_smul, smul_smul]
  congr 1
  ring

end Reciprocity

end TauCeti.GaloisRep
