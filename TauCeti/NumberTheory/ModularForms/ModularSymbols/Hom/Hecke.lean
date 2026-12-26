/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.Sigma0.Basic
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Basic
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Coefficients
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.GroupTheory.Coset.RightCosetFamily
import TauCeti.GroupTheory.DoubleCoset.Normalizer
import TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.Diagonal.PrimeCosets
import TauCeti.NumberTheory.HeckeRing.GL2.Sigma0.Action

/-!
# Hecke operators on modular symbols with values in a representation

Let `V` be an `R`-module with a right action `v ↦ v ∣ δ` of the monoid `Σ₀(N)` of integral matrices
`!![a, b; c, d]` with nonzero determinant, `N ∣ c` and `gcd(a, N) = 1`
(`HeckeRing.GL2.Sigma0 N`), recorded as a representation `act` of `Σ₀(N)ᵐᵒᵖ`. The **slash** of an
additive map `φ : Δ₀ → V` on the degree-zero divisors on the cusps by `δ ∈ Σ₀(N)` is
`(φ ∣ δ)(D) = φ(δ D) ∣ δ`, where `δ` acts on the divisors by Möbius transformations through
`Σ₀(N) → GL(2, ℚ)`. It is a right action: `φ ∣ (δ ε) = (φ ∣ δ) ∣ ε`.

Let `ρ` be a representation of a subgroup `Γ ≤ Γ₀(N)` on `V`. The **action predicate**
`TauCeti.ModularSymbol.IsSlashExtension act ρ` asks that the right action restricts on `Γ` to the
right action underlying `ρ`, `v ∣ γ = ρ(γ⁻¹) v`. Then the modular symbols `Symb_Γ(V)`, the
additive maps with `φ(γ D) = ρ(γ) φ(D)`, are exactly the additive maps fixed by the slash of every
`γ ∈ Γ`, and the slash of a modular symbol by `δ` depends only on the right coset `Γ δ`.

So for a double coset `Γ g Γ = ⊔ᵢ Γ δᵢ` with `δᵢ ∈ Σ₀(N)`, the sum `∑ᵢ φ ∣ δᵢ` is independent of
the representatives chosen and is again a modular symbol: right multiplication by `γ ∈ Γ`
permutes the right cosets. At level `Γ₀(N)` and a prime `p`, the right cosets of
`Γ₀(N) diag(1, p) Γ₀(N)` are named by `!![1, b; 0, p]` for `0 ≤ b < p`, together with
`!![p, 0; 0, 1]` when `p ∤ N`, which gives the Hecke operators of Pollack–Stevens
`φ ∣ T_p = φ ∣ !![p, 0; 0, 1] + ∑_{b < p} φ ∣ !![1, b; 0, p]` for `p ∤ N` and
`φ ∣ U_p = ∑_{b < p} φ ∣ !![1, b; 0, p]` for `p ∣ N`. Both preserve `Symb_{Γ₀(N)}(V)`.

These coset arguments use only that `Σ₀(N)` acts on the right on a module and that `Γ` fixes the
vector acted on, so they are proved for an arbitrary right action of `Σ₀(N)`, recorded as a
representation of `Σ₀(N)ᵐᵒᵖ` in `TauCeti.NumberTheory.HeckeRing.GL2.Sigma0.Action`, and they are
specialised here to the slash, viewed as such a representation (`TauCeti.ModularSymbol.slashRep`).
The slash of functions on the cusps, whose fixed points are the boundary symbols, is another
instance (`TauCeti.NumberTheory.ModularForms.ModularSymbols.Hom.Eisenstein`).

These operators commute. On all additive maps, `U_{p q} = U_p U_q`, because the products
`!![1, a; 0, p] !![1, b; 0, q] = !![1, b + q a; 0, p q]` run once over the matrices of `U_{p q}`;
so any two `U_p` and `U_q` commute. On the modular symbols of level `Γ₀(N)`, for `p` coprime to
`q`, the slash by `!![p, 0; 0, 1]` commutes with `U_q`: `!![p, 0; 0, 1] !![1, b; 0, q]` lies in the
right coset of `Γ₀(N)` of `!![1, p b mod q; 0, q] !![p, 0; 0, 1]`, and `b ↦ p b mod q` permutes
the residues modulo `q`. Hence `T_p` and `T_q` commute for all primes `p` and `q`, and `T_p`
commutes with `U_q` for `q ∣ N`. This is the commutativity of the Hecke operators of Pollack–Stevens
§2.1, proved here directly on the right-coset representatives.

## Main definitions

* `TauCeti.ModularSymbol.slash act δ`: the slash `φ ↦ φ ∣ δ` by `δ ∈ Σ₀(N)` on additive maps
  `Δ₀ →+ V`.
* `TauCeti.ModularSymbol.slashRep act`: the slash as a representation of `Σ₀(N)ᵐᵒᵖ`.
* `TauCeti.ModularSymbol.IsSlashExtension act ρ`: the action predicate, `act(γ) = ρ(γ⁻¹)` on `Γ`.
* `TauCeti.ModularSymbol.slashSum act δ`: the sum `φ ↦ ∑ᵢ φ ∣ δᵢ` over a finite family in
  `Σ₀(N)`.
* `TauCeti.ModularSymbol.heckeU act q`: `U_q`, the sum over `!![1, b; 0, q]`, `0 ≤ b < q`.
* `TauCeti.ModularSymbol.heckeT act p`: `T_p` for a prime `p`, which adds the term
  `!![p, 0; 0, 1]` to `U_p` when `p ∤ N`. It is the operator of the double coset
  `Γ₀(N) diag(1, p) Γ₀(N)`, and it equals `U_p` when `p ∣ N`.
* `TauCeti.ModularSymbol.slashSumSymb`, `TauCeti.ModularSymbol.heckeTSymb`,
  `TauCeti.ModularSymbol.heckeUSymb`: these operators as endomorphisms of the modular symbols.
* `TauCeti.ModularSymbol.vkSigma0Rep R N w`: the coefficient action of `Σ₀(N)` on the
  polynomial module `V_w(R)`, which extends the representation `vkRep R Γ w` of every
  `Γ ≤ SL(2, ℤ)` (`TauCeti.ModularSymbol.isSlashExtension_vkSigma0Rep`).

## Main results

* `TauCeti.ModularSymbol.slash_one`, `TauCeti.ModularSymbol.slash_mul`: the slash is a right
  action; `TauCeti.ModularSymbol.slash_slash` is its applied form.
* `TauCeti.ModularSymbol.mem_symb_iff_slash_eq`: for `Γ ≤ Γ₀(N)`, the modular symbols are the
  additive maps fixed by the slash of `Γ`.
* `TauCeti.ModularSymbol.slash_eq_of_rightCoset_eq`: on a modular symbol, the slash by `δ` depends
  only on the right coset `Γ δ`.
* `TauCeti.ModularSymbol.slashSum_eq_of_iUnion_eq`: two families naming the same right cosets
  without repetition have the same sum on modular symbols.
* `TauCeti.ModularSymbol.slashSum_mem_symb`: the sum over a set of representatives of the right
  cosets of a double coset `Γ g Γ` preserves `Symb_Γ(V)`.
* `TauCeti.ModularSymbol.heckeT_eq_slashSum_of_coprime`: for `p ∤ N`, `T_p` is the sum over the
  `p + 1` representatives of the right cosets of `Γ₀(N) diag(1, p) Γ₀(N)`.
* `TauCeti.ModularSymbol.slash_gamma0ToSigma0_mem_symb`: the slash by an element of `Γ₀(N)`
  normalising `Γ` preserves `Symb_Γ(V)`.
* `TauCeti.ModularSymbol.slash_slashSum_of_mem_normalizer`: such a slash commutes with the
  operator of a double coset that conjugation by it fixes.
* `TauCeti.ModularSymbol.heckeT_mem_symb`, `TauCeti.ModularSymbol.heckeU_mem_symb`: `T_p` for every
  prime `p` and `U_q` for a prime `q ∣ N` preserve `Symb_{Γ₀(N)}(V)`.
* `TauCeti.ModularSymbol.heckeU_mul`, `TauCeti.ModularSymbol.heckeU_pow`,
  `TauCeti.ModularSymbol.commute_heckeU`: `U_{p q} = U_p U_q`, `U_{q^n} = U_q^n`, and the `U_q`
  commute, on all additive maps `Δ₀ →+ V`.
* `TauCeti.ModularSymbol.heckeU_slash_scale_comm`: on `Symb_{Γ₀(N)}(V)`, `U_q` commutes with the
  slash by `!![p, 0; 0, 1]` for `p` coprime to `q`.
* `TauCeti.ModularSymbol.heckeT_heckeT_comm`, `TauCeti.ModularSymbol.heckeU_heckeT_comm`: on
  `Symb_{Γ₀(N)}(V)`, `T_p` commutes with `T_q` for all primes `p` and `q`, and with `U_q` for `q`
  coprime to `p`; `TauCeti.ModularSymbol.commute_heckeTSymb`,
  `TauCeti.ModularSymbol.commute_heckeTSymb_heckeUSymb` and
  `TauCeti.ModularSymbol.commute_heckeUSymb` state this for the endomorphisms of the modular
  symbols.

## References

* R. Pollack and G. Stevens, *Overconvergent modular symbols and `p`-adic `L`-functions*,
  Ann. Sci. Éc. Norm. Supér. (4) **44** (2011), 1–42, §2.1.
* [G. Shimura, *Introduction to the arithmetic theory of automorphic functions*][shimura1971],
  §3.4.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup HeckeRing.GL2 HeckeRing.GLn MulOpposite
  DoubleCoset
open scoped MatrixGroups Pointwise

namespace TauCeti.ModularSymbol

open ModularSymbols

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] {N : ℕ}
  (act : Representation R (Sigma0 N)ᵐᵒᵖ V)

/-! ### The slash action of `Σ₀(N)` -/

/-- **The slash of an additive map on `Δ₀` by `δ ∈ Σ₀(N)`**: `(φ ∣ δ)(D) = φ(δ D) ∣ δ`, where `δ`
acts on the degree-zero divisors by Möbius transformations through `Σ₀(N) → GL(2, ℚ)` and on `V`
through the right action `act`. -/
noncomputable def slash (δ : Sigma0 N) : (degreeZero ℤ →+ V) →ₗ[R] (degreeZero ℤ →+ V) where
  toFun φ :=
    (act (op δ)).toAddMonoidHom.comp (φ.comp (degreeZeroGLRep ℤ (Sigma0.toGL N δ)).toAddMonoidHom)
  map_add' φ ψ := by
    ext D
    simp
  map_smul' a φ := by
    ext D
    simp

/-- The value of `φ ∣ δ` at a divisor `D`. -/
@[simp]
theorem slash_apply (δ : Sigma0 N) (φ : degreeZero ℤ →+ V) (D : degreeZero ℤ) :
    slash act δ φ D = act (op δ) (φ (degreeZeroGLRep ℤ (Sigma0.toGL N δ) D)) :=
  (rfl)

/-- The identity matrix slashes trivially. -/
@[simp]
theorem slash_one : slash act 1 = LinearMap.id := by
  ext φ D
  simp

/-- **The slash is a right action**: `φ ∣ (δ ε) = (φ ∣ δ) ∣ ε`. -/
theorem slash_mul (δ ε : Sigma0 N) : slash act (δ * ε) = slash act ε ∘ₗ slash act δ := by
  ext φ D
  simp

/-- The slash by `δ` followed by the slash by `ε` is the slash by `δ ε`:
`φ ∣ δ ∣ ε = φ ∣ (δ ε)`. -/
theorem slash_slash (δ ε : Sigma0 N) (φ : degreeZero ℤ →+ V) :
    slash act ε (slash act δ φ) = slash act (δ * ε) φ := by
  rw [slash_mul, LinearMap.comp_apply]

/-- The slash as a representation of `Σ₀(N)ᵐᵒᵖ` on the additive maps `Δ₀ →+ V`, so that the coset
arguments for right actions of `Σ₀(N)` below apply to it. -/
noncomputable def slashRep : Representation R (Sigma0 N)ᵐᵒᵖ (degreeZero ℤ →+ V) where
  toFun δ := slash act δ.unop
  map_one' := slash_one act
  map_mul' δ ε := slash_mul act ε.unop δ.unop

/-- The slash representation at `op δ` is the slash by `δ`. -/
@[simp]
theorem slashRep_op (δ : Sigma0 N) : slashRep act (op δ) = slash act δ :=
  (rfl)

/-! ### The action predicate -/

variable {Γ : Subgroup SL(2, ℤ)}

/-- **The action predicate**: the right action `act` of `Σ₀(N)` on `V` extends the representation
`ρ` of `Γ`, in the sense that `v ∣ γ = ρ(γ⁻¹) v` for every `γ ∈ Γ ∩ Γ₀(N)`. For `Γ ≤ Γ₀(N)` this is
the hypothesis under which `Symb_Γ(V)` is the set of additive maps fixed by the slash of `Γ`
(`mem_symb_iff_slash_eq`), so that sums of slashes over the right cosets of a double coset
`Γ g Γ` preserve it (`slashSum_mem_symb`). -/
structure IsSlashExtension (ρ : Representation R Γ V) : Prop where
  /-- On `γ ∈ Γ ∩ Γ₀(N)`, the right action is `v ↦ ρ(γ⁻¹) v`. -/
  apply_gamma0ToSigma0 (γ : Gamma0 N) (hγ : (γ : SL(2, ℤ)) ∈ Γ) :
    act (op (gamma0ToSigma0 N γ)) = ρ (⟨γ, hγ⟩ : Γ)⁻¹

/-- With trivial coefficients, the trivial action of `Σ₀(N)` extends the trivial representation of
`Γ`. -/
theorem isSlashExtension_trivial :
    IsSlashExtension (Representation.trivial R (Sigma0 N)ᵐᵒᵖ V) (Representation.trivial R Γ V) :=
  ⟨fun _ _ ↦ by ext; simp [Representation.trivial_apply]⟩

variable {act} {ρ : Representation R Γ V}

/-- The action predicate passes to a subgroup `Γ' ≤ Γ`, with the restricted representation. -/
theorem IsSlashExtension.comp_inclusion (hact : IsSlashExtension act ρ) {Γ' : Subgroup SL(2, ℤ)}
    (h : Γ' ≤ Γ) : IsSlashExtension act (ρ.comp (Subgroup.inclusion h)) :=
  ⟨fun γ hγ ↦ hact.apply_gamma0ToSigma0 γ (h hγ)⟩

/-- On a modular symbol, the slash by an element `γ` of `Γ ∩ Γ₀(N)` is trivial. -/
theorem slash_gamma0ToSigma0_eq_self (hact : IsSlashExtension act ρ) {φ : degreeZero ℤ →+ V}
    (hφ : φ ∈ symb ρ) {γ : Gamma0 N} (hγ : (γ : SL(2, ℤ)) ∈ Γ) :
    slash act (gamma0ToSigma0 N γ) φ = φ := by
  ext D
  have h := apply_degreeZeroRep hφ ⟨γ, hγ⟩ D
  rw [degreeZeroRep_apply] at h
  rw [slash_apply, Sigma0.toGL_gamma0ToSigma0, h, hact.apply_gamma0ToSigma0 γ hγ]
  simp [← mul_apply_eq_comp, ← map_mul]

/-- On a modular symbol, the slash representation at an element `γ` of `Γ ∩ Γ₀(N)` is trivial: the
hypothesis of the coset lemmas for right actions of `Σ₀(N)`, such as
`HeckeRing.GL2.Sigma0.apply_eq_of_rightCoset_eq`. -/
theorem slashRep_gamma0ToSigma0_eq_self (hact : IsSlashExtension act ρ) {φ : degreeZero ℤ →+ V}
    (hφ : φ ∈ symb ρ) {γ : Gamma0 N} (hγ : (γ : SL(2, ℤ)) ∈ Γ) :
    slashRep act (op (gamma0ToSigma0 N γ)) φ = φ :=
  slash_gamma0ToSigma0_eq_self hact hφ hγ

/-- **The modular symbols are the additive maps fixed by the slash of `Γ`**: for `Γ ≤ Γ₀(N)` and
`act` extending `ρ`, `φ ∈ Symb_Γ(V)` if and only if `φ ∣ γ = φ` for every `γ ∈ Γ`. -/
theorem mem_symb_iff_slash_eq (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    {φ : degreeZero ℤ →+ V} :
    φ ∈ symb ρ ↔ ∀ γ : Γ, slash act (gamma0ToSigma0 N (Subgroup.inclusion hΓ γ)) φ = φ := by
  refine ⟨fun hφ γ ↦ slash_gamma0ToSigma0_eq_self hact hφ γ.property, fun h ↦ mem_symb_iff.mpr ?_⟩
  intro γ D
  have hD := DFunLike.congr_fun (h γ) D
  rw [slash_apply, Sigma0.toGL_gamma0ToSigma0, hact.apply_gamma0ToSigma0 _ γ.property] at hD
  rw [degreeZeroRep_apply, ← hD]
  simp [← mul_apply_eq_comp, ← map_mul]

/-- **On a modular symbol, the slash by `δ` depends only on the right coset `Γ δ`**: if
`Γ δ = Γ δ'` in `GL(2, ℚ)`, then `φ ∣ δ = φ ∣ δ'`. -/
theorem slash_eq_of_rightCoset_eq (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) {δ δ' : Sigma0 N}
    (h : op (Sigma0.toGL N δ) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) =
      op (Sigma0.toGL N δ') • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) :
    slash act δ φ = slash act δ' φ := by
  simpa only [slashRep_op] using Sigma0.apply_eq_of_rightCoset_eq (A := slashRep act) hΓ
    (fun _ ↦ slashRep_gamma0ToSigma0_eq_self hact hφ) h

/-! ### Sums over right cosets -/

variable (act) in
/-- The sum `φ ↦ ∑ᵢ φ ∣ δᵢ` of the slashes by a finite family `δ` in `Σ₀(N)`. When the right cosets
`Γ δᵢ` are those of a double coset `Γ g Γ`, each named once, it is the Hecke operator of that
double coset on the modular symbols `Symb_Γ(V)` (`slashSum_mem_symb`), and it does not depend on
the representatives (`slashSum_eq_of_iUnion_eq`). -/
noncomputable def slashSum {ι : Type*} [Fintype ι] (δ : ι → Sigma0 N) :
    (degreeZero ℤ →+ V) →ₗ[R] (degreeZero ℤ →+ V) :=
  ∑ i, slash act (δ i)

/-- The defining equation of `slashSum`. -/
theorem slashSum_def {ι : Type*} [Fintype ι] (δ : ι → Sigma0 N) :
    slashSum act δ = ∑ i, slash act (δ i) :=
  (rfl)

/-- The value of `slashSum` on an additive map: `φ ↦ ∑ᵢ φ ∣ δᵢ`. -/
theorem slashSum_apply {ι : Type*} [Fintype ι] (δ : ι → Sigma0 N) (φ : degreeZero ℤ →+ V) :
    slashSum act δ φ = ∑ i, slash act (δ i) φ := by
  simp [slashSum]

/-- **The sum over right-coset representatives does not depend on the representatives**: two
families in `Σ₀(N)` whose right cosets are pairwise distinct and have the same union give the same
sum on every modular symbol. -/
theorem slashSum_eq_of_iUnion_eq (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {δ : ι → Sigma0 N} {δ' : ι' → Sigma0 N}
    (h : ⋃ i, op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) =
      ⋃ j, op (Sigma0.toGL N (δ' j)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hδ : Function.Injective fun i ↦
      op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hδ' : Function.Injective fun j ↦
      op (Sigma0.toGL N (δ' j)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) :
    slashSum act δ φ = slashSum act δ' φ := by
  simpa only [slashSum_apply, slashRep_op] using
    Sigma0.sum_apply_eq_of_iUnion_eq (A := slashRep act) hΓ
      (fun _ ↦ slashRep_gamma0ToSigma0_eq_self hact hφ) h hδ hδ'

/-- **The Hecke operator of a double coset preserves the modular symbols.** If `δ` is a finite
family in `Σ₀(N)` whose right cosets `Γ δᵢ` are pairwise distinct and cover the double coset
`Γ g Γ` in `GL(2, ℚ)`, then `φ ↦ ∑ᵢ φ ∣ δᵢ` maps `Symb_Γ(V)` to itself. -/
theorem slashSum_mem_symb (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    {ι : Type*} [Fintype ι] {δ : ι → Sigma0 N} {g : GL (Fin 2) ℚ}
    (hcover : doubleCoset g (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) (Γ.map (mapGL ℚ)) =
      ⋃ i, op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hinj : Function.Injective fun i ↦
      op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) :
    slashSum act δ φ ∈ symb ρ :=
  (mem_symb_iff_slash_eq hact hΓ).mpr fun γ ↦ by
    simpa only [slashSum_apply, slashRep_op] using
      Sigma0.apply_sum_apply_eq (A := slashRep act) hΓ
        (fun _ ↦ slashRep_gamma0ToSigma0_eq_self hact hφ) hcover hinj
        γ.property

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

/-- **The Hecke operator of a double coset on the modular symbols**: `slashSum act δ` restricted to
an endomorphism of `Symb_Γ(V)`, when the right cosets `Γ δᵢ` are pairwise distinct and cover the
double coset `Γ g Γ` (`slashSum_mem_symb`). -/
noncomputable def slashSumSymb (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    {ι : Type*} [Fintype ι] {δ : ι → Sigma0 N} {g : GL (Fin 2) ℚ}
    (hcover : doubleCoset g (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) (Γ.map (mapGL ℚ)) =
      ⋃ i, op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hinj : Function.Injective fun i ↦
      op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) :
    symb ρ →ₗ[R] symb ρ :=
  (slashSum act δ).restrict fun _ ↦ slashSum_mem_symb hact hΓ hcover hinj

/-- The modular symbol `slashSumSymb hact hΓ hcover hinj φ` is `∑ᵢ φ ∣ δᵢ`. -/
@[simp]
theorem coe_slashSumSymb_apply (hact : IsSlashExtension act ρ) (hΓ : Γ ≤ Gamma0 N)
    {ι : Type*} [Fintype ι] {δ : ι → Sigma0 N} {g : GL (Fin 2) ℚ}
    (hcover : doubleCoset g (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)) (Γ.map (mapGL ℚ)) =
      ⋃ i, op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ)))
    (hinj : Function.Injective fun i ↦
      op (Sigma0.toGL N (δ i)) • (Γ.map (mapGL ℚ) : Set (GL (Fin 2) ℚ))) (φ : symb ρ) :
    (slashSumSymb hact hΓ hcover hinj φ : degreeZero ℤ →+ V) = slashSum act δ φ :=
  (rfl)

/-! ### The Hecke operators `T_p` and `U_q` at level `Γ₀(N)` -/

variable (act) in
/-- **The Hecke operator `U_q`**: `φ ∣ U_q = ∑_{b < q} φ ∣ !![1, b; 0, q]`. For a prime `q ∣ N` it
is the operator of the double coset `Γ₀(N) diag(1, q) Γ₀(N)` and preserves `Symb_{Γ₀(N)}(V)`
(`heckeU_mem_symb`). -/
noncomputable def heckeU (q : ℕ) : (degreeZero ℤ →+ V) →ₗ[R] (degreeZero ℤ →+ V) :=
  slashSum act (Sigma0.upperTri N q)

/-- The defining equation of `heckeU`. -/
theorem heckeU_def (q : ℕ) :
    heckeU act q = slashSum act (Sigma0.upperTri N q) :=
  (rfl)

variable (act) in
/-- **The Hecke operator `T_p`** for a prime `p`:
`φ ∣ T_p = φ ∣ !![p, 0; 0, 1] + ∑_{b < p} φ ∣ !![1, b; 0, p]` when `p ∤ N`, and `T_p = U_p` when
`p ∣ N`. It is the operator of the double coset `Γ₀(N) diag(1, p) Γ₀(N)` and preserves
`Symb_{Γ₀(N)}(V)` (`heckeT_mem_symb`); for `p ∣ N` it is `U_p` (`heckeT_of_dvd`). -/
noncomputable def heckeT (p : ℕ) [hp : Fact p.Prime] :
    (degreeZero ℤ →+ V) →ₗ[R] (degreeZero ℤ →+ V) :=
  (if h : p.Coprime N then slash act (Sigma0.scale N p hp.out.pos h) else 0) + heckeU act p

/-- The defining equation of `heckeT`. -/
theorem heckeT_def (p : ℕ) [hp : Fact p.Prime] :
    heckeT act p =
      (if h : p.Coprime N then slash act (Sigma0.scale N p hp.out.pos h) else 0) + heckeU act p :=
  (rfl)

/-- The formula for `T_p` when `p` is coprime to `N`. -/
theorem heckeT_of_coprime {p : ℕ} [hp : Fact p.Prime] (hpN : p.Coprime N) :
    heckeT act p = slash act (Sigma0.scale N p hp.out.pos hpN) + heckeU act p := by
  rw [heckeT_def, dite_eq_left hpN]

/-- **`T_p` as a sum over right-coset representatives** for `p` coprime to `N`: the sum of the
slashes by `!![p, 0; 0, 1]` (index `none`) and by `!![1, b; 0, p]`, `b < p` (index `some b`),
which name the right cosets of `Γ₀(N) diag(1, p) Γ₀(N)`
(`HeckeRing.GL2.Sigma0.doubleCoset_natDiagGL_Gamma0_eq_iUnion_scale_upperTri`). -/
theorem heckeT_eq_slashSum_of_coprime {p : ℕ} [hp : Fact p.Prime] (hpN : p.Coprime N) :
    heckeT act p = slashSum act fun i : Option (Fin p) ↦
      i.elim (Sigma0.scale N p hp.out.pos hpN) (Sigma0.upperTri N p) := by
  rw [heckeT_of_coprime hpN, heckeU_def, slashSum_def, slashSum_def, Fintype.sum_option]
  simp only [Option.elim_none, Option.elim_some]

/-- **`T_p = U_p` for `p ∣ N`**: the diagonal term is absent. -/
theorem heckeT_of_dvd {p : ℕ} [hp : Fact p.Prime] (hpN : p ∣ N) : heckeT act p = heckeU act p := by
  have h : ¬ p.Coprime N := fun h ↦ hp.out.ne_one (Nat.Coprime.eq_one_of_dvd h hpN)
  rw [heckeT_def, dite_eq_right h, zero_add]

variable {ρ : Representation R (Gamma0 N) V}

/-- **`U_q` preserves the modular symbols of level `Γ₀(N)`** for a prime `q ∣ N`. -/
theorem heckeU_mem_symb (hact : IsSlashExtension act ρ) {q : ℕ} [hq : Fact q.Prime] (hqN : q ∣ N)
    {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) : heckeU act q φ ∈ symb ρ := by
  rw [heckeU_def]
  exact slashSum_mem_symb hact le_rfl
    (Sigma0.doubleCoset_natDiagGL_Gamma0_eq_iUnion_upperTri hq.out hqN)
    (Sigma0.op_toGL_upperTri_smul_injective q) hφ

/-- **`T_p` preserves the modular symbols of level `Γ₀(N)`** for every prime `p`. -/
theorem heckeT_mem_symb (hact : IsSlashExtension act ρ) {p : ℕ} [hp : Fact p.Prime]
    {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) : heckeT act p φ ∈ symb ρ := by
  by_cases hpN : p ∣ N
  · rw [heckeT_of_dvd hpN]
    exact heckeU_mem_symb hact hpN hφ
  have hcop : p.Coprime N := (Nat.Prime.coprime_iff_not_dvd hp.out).mpr hpN
  rw [heckeT_eq_slashSum_of_coprime hcop]
  exact slashSum_mem_symb hact le_rfl
    (Sigma0.doubleCoset_natDiagGL_Gamma0_eq_iUnion_scale_upperTri hp.out hcop)
    (Sigma0.op_toGL_elim_scale_upperTri_smul_injective hp.out hcop) hφ

/-- **`U_q` on the modular symbols of level `Γ₀(N)`**, for a prime `q ∣ N`: the restriction of
`heckeU act q` to an endomorphism of `Symb_{Γ₀(N)}(V)` (`heckeU_mem_symb`). -/
noncomputable def heckeUSymb (hact : IsSlashExtension act ρ) (q : ℕ) [Fact q.Prime] (hqN : q ∣ N) :
    symb ρ →ₗ[R] symb ρ :=
  (heckeU act q).restrict fun _ ↦ heckeU_mem_symb hact hqN

/-- The modular symbol `heckeUSymb hact q hqN φ` is `φ ∣ U_q`. -/
@[simp]
theorem coe_heckeUSymb_apply (hact : IsSlashExtension act ρ) (q : ℕ) [Fact q.Prime] (hqN : q ∣ N)
    (φ : symb ρ) : (heckeUSymb hact q hqN φ : degreeZero ℤ →+ V) = heckeU act q φ :=
  (rfl)

/-- **`T_p` on the modular symbols of level `Γ₀(N)`**, for a prime `p`: the restriction of
`heckeT act p` to an endomorphism of `Symb_{Γ₀(N)}(V)` (`heckeT_mem_symb`). -/
noncomputable def heckeTSymb (hact : IsSlashExtension act ρ) (p : ℕ) [Fact p.Prime] :
    symb ρ →ₗ[R] symb ρ :=
  (heckeT act p).restrict fun _ ↦ heckeT_mem_symb hact

/-- The modular symbol `heckeTSymb hact p φ` is `φ ∣ T_p`. -/
@[simp]
theorem coe_heckeTSymb_apply (hact : IsSlashExtension act ρ) (p : ℕ) [Fact p.Prime]
    (φ : symb ρ) : (heckeTSymb hact p φ : degreeZero ℤ →+ V) = heckeT act p φ :=
  (rfl)

/-! ### Commutation of the Hecke operators at level `Γ₀(N)` -/

section Commutation

variable (act) in
/-- `U_1` is the identity: its only matrix is `!![1, 0; 0, 1]`. -/
@[simp]
theorem heckeU_one : heckeU act 1 = 1 := by
  rw [heckeU_def, slashSum_def, Fintype.sum_unique, Sigma0.upperTri_one, slash_one,
    Module.End.one_eq_id]

variable (act) in
/-- **`U_{p q} = U_p U_q`** on all additive maps `Δ₀ →+ V`, in the right-action notation
`φ ∣ U_{p q} = (φ ∣ U_p) ∣ U_q`; as endomorphisms, `heckeU act (p * q)` is the composite of
`heckeU act p` followed by `heckeU act q`. The products
`!![1, a; 0, p] !![1, b; 0, q] = !![1, b + q a; 0, p q]` are the matrices of `U_{p q}`, each
obtained once. -/
theorem heckeU_mul (p q : ℕ) : heckeU act (p * q) = heckeU act q * heckeU act p := by
  rw [heckeU_def, heckeU_def, heckeU_def, slashSum_def, slashSum_def, slashSum_def,
    Finset.sum_mul_sum, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Sigma0.upperTri_mul_upperTri, slash_mul, Module.End.mul_eq_comp]

variable (act) in
/-- **`U_{q^n} = U_q^n`** on all additive maps `Δ₀ →+ V`. -/
theorem heckeU_pow (q n : ℕ) : heckeU act (q ^ n) = heckeU act q ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, heckeU_mul, ih, pow_succ']

variable (act) in
/-- **The operators `U_p` and `U_q` commute** on all additive maps `Δ₀ →+ V`, for all `p` and
`q`. -/
theorem commute_heckeU (p q : ℕ) : Commute (heckeU act p) (heckeU act q) := by
  rw [Commute, SemiconjBy, ← heckeU_mul, ← heckeU_mul, mul_comm]

variable (act) in
/-- `(φ ∣ U_q) ∣ U_p = (φ ∣ U_p) ∣ U_q` for every additive map `φ : Δ₀ →+ V`
(`commute_heckeU`). -/
theorem heckeU_heckeU_comm (p q : ℕ) (φ : degreeZero ℤ →+ V) :
    heckeU act p (heckeU act q φ) = heckeU act q (heckeU act p φ) := by
  rw [← mul_apply_eq_comp (heckeU act p), (commute_heckeU act p q).eq, mul_apply_eq_comp]

variable {ρ : Representation R (Gamma0 N) V}

/-- **`U_q` commutes with the slash by `!![p, 0; 0, 1]`** on the modular symbols of level `Γ₀(N)`,
for `p` coprime to `q`: `(φ ∣ !![p, 0; 0, 1]) ∣ U_q = (φ ∣ U_q) ∣ !![p, 0; 0, 1]`. The terms
`φ ∣ !![p, 0; 0, 1] ∣ !![1, b; 0, q]` and `φ ∣ !![1, p b mod q; 0, q] ∣ !![p, 0; 0, 1]` agree,
since the two products lie in the same right coset of `Γ₀(N)`, and `b ↦ p b mod q` permutes
`Fin q`. -/
theorem heckeU_slash_scale_comm (hact : IsSlashExtension act ρ) {p q : ℕ} (hp : 0 < p)
    (hpN : p.Coprime N) (hpq : p.Coprime q) {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) :
    heckeU act q (slash act (Sigma0.scale N p hp hpN) φ) =
      slash act (Sigma0.scale N p hp hpN) (heckeU act q φ) := by
  rw [heckeU_def, slashSum_apply, slashSum_apply, map_sum]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have : NeZero q := ⟨hq.ne'⟩
  -- Reindex by the permutation `b ↦ p b mod q` of `Fin q`.
  refine Fintype.sum_equiv (TauCeti.mulModEquiv q hpq) _ _ fun b ↦ ?_
  have hb : TauCeti.mulModEquiv q hpq b = ⟨p * b % q, Nat.mod_lt _ hq⟩ :=
    Fin.ext (TauCeti.mulModEquiv_apply_val q hpq b)
  obtain ⟨γ, hγ⟩ := Sigma0.exists_scale_mul_upperTri_eq (N := N) p hp hpN b
  rw [slash_slash, hγ, ← slash_slash, slash_gamma0ToSigma0_eq_self hact hφ γ.property,
    slash_slash, hb]

/-- **`T_p` commutes with `U_q`** on the modular symbols of level `Γ₀(N)`, for a prime `p` coprime
to `q`: `(φ ∣ T_p) ∣ U_q = (φ ∣ U_q) ∣ T_p`. -/
theorem heckeU_heckeT_comm (hact : IsSlashExtension act ρ) {p q : ℕ} [Fact p.Prime]
    (hpq : p.Coprime q) {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) :
    heckeU act q (heckeT act p φ) = heckeT act p (heckeU act q φ) := by
  have hp : p.Prime := Fact.out
  by_cases hpN : p ∣ N
  · rw [heckeT_of_dvd hpN, heckeU_heckeU_comm]
  rw [heckeT_of_coprime ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpN), LinearMap.add_apply,
    LinearMap.add_apply, map_add, heckeU_slash_scale_comm hact hp.pos _ hpq hφ, heckeU_heckeU_comm]

/-- **`T_p` and `T_q` commute** on the modular symbols of level `Γ₀(N)`, for all primes `p` and
`q`: `(φ ∣ T_q) ∣ T_p = (φ ∣ T_p) ∣ T_q`. For `p ≠ q`, the diagonal terms commute with each other,
with `U_p` and with `U_q` (`heckeU_slash_scale_comm`), and `U_p` commutes with `U_q`
(`commute_heckeU`). -/
theorem heckeT_heckeT_comm (hact : IsSlashExtension act ρ) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {φ : degreeZero ℤ →+ V} (hφ : φ ∈ symb ρ) :
    heckeT act p (heckeT act q φ) = heckeT act q (heckeT act p φ) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  obtain rfl | hpq := eq_or_ne p q
  · rfl
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  -- If `q ∣ N` (respectively `p ∣ N`), then `T_q = U_q` (respectively `T_p = U_p`).
  by_cases hqN : q ∣ N
  · rw [heckeT_of_dvd hqN, heckeU_heckeT_comm hact hcop hφ]
  by_cases hpN : p ∣ N
  · rw [heckeT_of_dvd hpN, heckeU_heckeT_comm hact hcop.symm hφ]
  have hpN' := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpN
  have hqN' := (Nat.Prime.coprime_iff_not_dvd hq).mpr hqN
  rw [heckeT_of_coprime hpN', heckeT_of_coprime hqN']
  simp only [LinearMap.add_apply, map_add]
  rw [heckeU_slash_scale_comm hact hp.pos hpN' hcop hφ,
    heckeU_slash_scale_comm hact hq.pos hqN' hcop.symm hφ, slash_slash, slash_slash,
    (Sigma0.commute_scale_scale p q _ _ _ _).eq, heckeU_heckeU_comm]
  abel

/-- **`T_p` and `T_q` commute** as endomorphisms of `Symb_{Γ₀(N)}(V)`, for all primes `p` and
`q`. -/
theorem commute_heckeTSymb (hact : IsSlashExtension act ρ) (p q : ℕ) [Fact p.Prime]
    [Fact q.Prime] : Commute (heckeTSymb hact p) (heckeTSymb hact q) :=
  LinearMap.ext fun φ ↦ Subtype.ext <| by
    simp [heckeT_heckeT_comm hact φ.property]

/-- **`T_p` and `U_q` commute** as endomorphisms of `Symb_{Γ₀(N)}(V)`, for primes `p` and
`q ∣ N`. -/
theorem commute_heckeTSymb_heckeUSymb (hact : IsSlashExtension act ρ) (p q : ℕ) [Fact p.Prime]
    [Fact q.Prime] (hqN : q ∣ N) : Commute (heckeTSymb hact p) (heckeUSymb hact q hqN) := by
  by_cases hpN : p ∣ N
  · exact LinearMap.ext fun φ ↦ Subtype.ext <| by simp [heckeT_of_dvd hpN, heckeU_heckeU_comm]
  have hpq : p.Coprime q :=
    ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hpN).coprime_dvd_right hqN
  exact LinearMap.ext fun φ ↦ Subtype.ext <| by simp [heckeU_heckeT_comm hact hpq φ.property]

/-- **`U_q` and `U_{q'}` commute** as endomorphisms of `Symb_{Γ₀(N)}(V)`, for primes `q, q' ∣ N`.
-/
theorem commute_heckeUSymb (hact : IsSlashExtension act ρ) (q q' : ℕ) [Fact q.Prime]
    [Fact q'.Prime] (hqN : q ∣ N) (hq'N : q' ∣ N) :
    Commute (heckeUSymb hact q hqN) (heckeUSymb hact q' hq'N) :=
  LinearMap.ext fun φ ↦ Subtype.ext <| by simp [heckeU_heckeU_comm]

end Commutation

/-! ### The coefficient action of `Σ₀(N)` on `V_w(R)` -/

section Coefficients

variable (R : Type*) [CommRing R] (N w : ℕ)

/-- **The right action of `Σ₀(N)` on `V_w(R)`**: the action `P ↦ P ∣ δ` of integral matrices
(`TauCeti.ModularSymbol.vkSlashRep`), `(P ∣ δ)(X, Y) = P((X, Y) · adj δ)`, restricted to the
monoid `Σ₀(N)` and recorded as a representation of `Σ₀(N)ᵐᵒᵖ`. It is the coefficient action of
the Hecke operators on `V_w(R)`-valued modular symbols. -/
noncomputable def vkSigma0Rep :
    Representation R (Sigma0 N)ᵐᵒᵖ (MvPolynomial.homogeneousSubmodule (Fin 2) R w) :=
  (vkSlashRep R w).comp (MonoidHom.op (Sigma0 N).subtype)

variable {R N w}

/-- `δ ∈ Σ₀(N)` acts on `V_w(R)` as the integral matrix `δ`. -/
@[simp]
theorem vkSigma0Rep_op (δ : Sigma0 N) :
    vkSigma0Rep R N w (op δ) = vkSlashRep R w (op (δ : Matrix (Fin 2) (Fin 2) ℤ)) :=
  (rfl)

/-- **The action of `Σ₀(N)` on `V_w(R)` extends the representation of every `Γ ≤ SL(2, ℤ)`**:
on `γ ∈ Γ ∩ Γ₀(N)` it is `P ↦ ρ(γ⁻¹) P` for `ρ = vkRep R Γ w`. -/
theorem isSlashExtension_vkSigma0Rep (Γ : Subgroup SL(2, ℤ)) :
    IsSlashExtension (vkSigma0Rep R N w) (vkRep R Γ w) :=
  ⟨fun γ hγ ↦ by rw [vkSigma0Rep_op, vkRep_apply, inv_inv, coe_gamma0ToSigma0]⟩

end Coefficients

end TauCeti.ModularSymbol
