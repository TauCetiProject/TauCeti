/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.TateSymbol.Basic
public import TauCeti.GroupTheory.Divisible.MaxDivisible
import TauCeti.FieldTheory.GaloisCohomology.TateSymbol.BaseChange
import TauCeti.FieldTheory.GaloisCohomology.TateSymbol.CoefficientDiagram
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree.Module
import TauCeti.RepresentationTheory.Homological.ContCohomology.PadicDivisible

/-!
# Kernel, cokernel and torsion of the adic Tate symbol

Let `K` be a field and `ℓ` a prime invertible in `K`, and let `h_K : K₂(K) → H²(G_K, ℤ_ℓ(2))` be the
adic Tate symbol. This file proves Tate's description of `h_K` under the hypothesis that the Galois
symbol modulo `ℓ`,

`K₂(K)/ℓ → H²(G_K, μ_ℓ^{⊗2})`,

is injective, which is part of the theorem of Merkurjev and Suslin and is kept here as an explicit
hypothesis:

* the kernel of `h_K` is the greatest `ℓ`-divisible subgroup of `K₂(K)`;
* the cokernel of `h_K` has no `ℓ`-torsion;
* `h_K` induces an isomorphism `K₂(K){ℓ} ⧸ D ≃ H²(G_K, ℤ_ℓ(2)){ℓ}` of `ℓ`-primary components, where
  `D` is the maximal divisible subgroup of `K₂(K){ℓ}`.

All three follow formally from three facts. The hypothesis says that `x` is divisible by `ℓ` if
`h_K x` is. The group `H²(G_K, ℤ_ℓ(2))` has no nonzero `ℓ`-divisible subgroup, because the
coefficients are compact. And every class killed by `ℓ` is the Tate symbol of an element killed by
`ℓ`; this last fact needs no hypothesis on the Galois symbol.

If `K` contains a primitive `ℓ`-th root of unity `ζ`, the classes killed by `ℓ` are the symbols
`h_K {ζ, a}`. In general let `L = K(ζ)`, an extension of degree `d` prime to `ℓ`, and let `ℓ y = 0`.
Since `d` is a unit in `ℤ_ℓ`, we may write `y = d y'` with `ℓ y' = 0`. Over `L` the class `y'`
becomes `h_L z` with `z = {ζ, a}`. The transfer `N z` to `K₂(K)` is killed by `ℓ`, and `h_K (N z)`
and `d y'` agree over `L`, hence over `K`, because change of field from `K` to `L` is injective on
`H²(G_K, ℤ_ℓ(2))`.

## Main definitions

* `TauCeti.adicTateSymbolPrimaryQuotientEquiv`: the isomorphism
  `K₂(K){ℓ} ⧸ Div(K₂(K){ℓ}) ≃+ H²(G_K, ℤ_ℓ(2)){ℓ}` induced by `h_K`.

## Main results

* `TauCeti.nsmul_eq_zero_iff_exists_adicTateSymbol_eq`: the classes killed by `ℓ` are the Tate
  symbols of the elements killed by `ℓ`, for every field.
* `TauCeti.galoisSymbolMod_two_natCast_pow_injective`: the Galois symbol modulo `ℓ ^ r` is injective
  on `K₂(K)/ℓ ^ r` if it is for `r = 1`.
* `TauCeti.isGreatest_ker_adicTateSymbol`: the kernel of `h_K`.
* `TauCeti.nsmul_quotient_range_adicTateSymbol_injective`: the cokernel of `h_K`.
* `TauCeti.maxDivisible_primaryComponent_symbolGroup_eq_ker`: `Div(K₂(K){ℓ})` is the kernel of `h_K`
  on `K₂(K){ℓ}`.
* `TauCeti.nonempty_primaryComponent_symbolGroup_addEquiv`: a noncanonical splitting
  `K₂(K){ℓ} ≃+ Div(K₂(K){ℓ}) × H²(G_K, ℤ_ℓ(2)){ℓ}`.
* `TauCeti.primaryComponent_adicTateSymbol_bijective_iff`: `h_K` identifies the `ℓ`-primary
  components exactly when `K₂(K){ℓ}` has no nonzero divisible subgroup.

## References

* J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274,
  Theorem 3.5(a)–(b) and its corollary, p. 265.
-/

public section

noncomputable section

namespace TauCeti

open ContCohomology TauCeti.AddCommGroup _root_.AddCommGroup

open scoped IntermediateField

universe u

variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Type u} [Field K] (hℓ : IsUnit (ℓ : K))

/-- Every class of `H²(G_K, ℤ_ℓ(2))` killed by `ℓ` is the Tate symbol of an element killed by `ℓ`,
namely of the transfer to `K` of a symbol `{ζ, a}` over `K(ζ)`, for a primitive `ℓ`-th root of
unity `ζ`. -/
private theorem exists_adicTateSymbol_eq_of_nsmul_eq_zero
    {y : H2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K))}
    (hy : ℓ • y = 0) : ∃ x, ℓ • x = 0 ∧ adicTateSymbol ℓ K hℓ x = y := by
  have hp : ℓ.Prime := Fact.out
  have : NeZero (ℓ : K) := ⟨hℓ.ne_zero⟩
  have : NeZero ℓ := ⟨hp.ne_zero⟩
  let L := CyclotomicField ℓ K
  have : FiniteDimensional K L := IsCyclotomicExtension.finiteDimensional {ℓ} K L
  have : IsGalois K L := IsCyclotomicExtension.isGalois {ℓ} K L
  let ζ : L := IsCyclotomicExtension.zeta ℓ K L
  have hζ : IsPrimitiveRoot (IntermediateField.AdjoinSimple.gen K ζ) (ℓ ^ 1) := by
    rw [pow_one]
    refine .of_map_of_injective (f := algebraMap K⟮ζ⟯ L) ?_ (algebraMap K⟮ζ⟯ L).injective
    rw [IntermediateField.AdjoinSimple.algebraMap_gen]
    exact IsCyclotomicExtension.zeta_spec ℓ K L
  have hint : IsIntegral K ζ := Algebra.IsIntegral.isIntegral ζ
  have hℓ' : IsUnit (ℓ : K⟮ζ⟯) := by simpa using hℓ.map (algebraMap K K⟮ζ⟯)
  -- the degree `d` of `K(ζ)` is prime to `ℓ`, so it acts invertibly, and `y = d y'` with `ℓ y' = 0`
  have hL : ¬ ℓ ∣ Module.finrank K L := IsCyclotomicExtension.not_dvd_finrank K hp.one_lt L
  have hd : IsUnit (Module.finrank K K⟮ζ⟯ : ℤ_[ℓ]) := PadicInt.isUnit_natCast_iff.2 fun h ↦
    hL (h.trans (Dvd.intro _ (Module.finrank_mul_finrank K K⟮ζ⟯ L)))
  obtain ⟨y', rfl⟩ : ∃ y', Module.finrank K K⟮ζ⟯ • y' = y :=
    (hd.smul_bijective (β := H2 _ _)).surjective y |>.imp fun _ h ↦ by
      rwa [← Nat.cast_smul_eq_nsmul ℤ_[ℓ]]
  have hy' : ℓ • y' = 0 := by
    refine (hd.smul_left_cancel (β := H2 _ _)).1 ?_
    rwa [Nat.cast_smul_eq_nsmul, smul_zero, smul_comm]
  -- over `K(ζ)` the class `y'` is the Tate symbol of `z = {ζ, a}`
  obtain ⟨a, ha⟩ := (hζ.nsmul_eq_zero_iff_exists_adicTateSymbol_eq hℓ'
    (y := tateTwistTwoBaseChange ℓ K K⟮ζ⟯ y')).1 (by rw [pow_one, ← map_nsmul, hy', map_zero])
  let z := SymbolGroup.symbol (hζ.toRootsOfUnity : (K⟮ζ⟯)ˣ) a
  have hz : ℓ • z = 0 := by
    have hroot : (hζ.toRootsOfUnity : (K⟮ζ⟯)ˣ) ^ ℓ = 1 := by
      simpa only [pow_one] using (mem_rootsOfUnity _ _).1 hζ.toRootsOfUnity.property
    rw [← SymbolGroup.symbol_pow_left, hroot, SymbolGroup.symbol_one_left]
  -- the transfer of `z` has Tate symbol `d y'`, because this holds over `L`
  refine ⟨MilnorK.degreeTwoEquiv K (MilnorK.simpleTransfer hint 2
    ((MilnorK.degreeTwoEquiv K⟮ζ⟯).symm z)), ?_, tateTwistTwoBaseChange_injective (L := L) hL ?_⟩
  · simp only [← map_nsmul, hz, map_zero]
  · rw [map_nsmul]
    exact tateTwistTwoBaseChange_adicTateSymbol_simpleTransfer hint
      (Normal.splits inferInstance ζ) hℓ (by rwa [LinearEquiv.apply_symm_apply])

/-- **The `ℓ`-torsion of `H²(G_K, ℤ_ℓ(2))`**: for every field `K` in which `ℓ` is invertible, with
or without a primitive `ℓ`-th root of unity, the classes killed by `ℓ` are the Tate symbols of the
elements of `K₂(K)` killed by `ℓ`. -/
theorem nsmul_eq_zero_iff_exists_adicTateSymbol_eq
    {y : H2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K))} :
    ℓ • y = 0 ↔ ∃ x, ℓ • x = 0 ∧ adicTateSymbol ℓ K hℓ x = y := by
  refine ⟨exists_adicTateSymbol_eq_of_nsmul_eq_zero hℓ, ?_⟩
  rintro ⟨x, hx, rfl⟩
  rw [← map_nsmul, hx, map_zero]

variable (hinj : Function.Injective (galoisSymbolMod hℓ (h := 2) two_ne_zero))

include hinj

/-- If the Galois symbol `K₂(K)/ℓ → H²(G_K, μ_ℓ^{⊗2})` is injective, then `x ∈ K₂(K)` is divisible
by `ℓ` whenever its Tate symbol is. -/
theorem exists_nsmul_eq_of_nsmul_eq_adicTateSymbol (x : SymbolGroup K)
    (y : H2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K)))
    (hxy : ℓ • y = adicTateSymbol ℓ K hℓ x) : ∃ x', ℓ • x' = x := by
  obtain ⟨x', hx'⟩ := (galoisSymbolMod_injective_iff hℓ two_ne_zero).1 hinj _
    ((exists_prime_nsmul_eq_adicTateSymbol_iff hℓ x).1 ⟨y, hxy⟩)
  exact ⟨MilnorK.degreeTwoEquiv K x', by rw [← map_nsmul, hx', LinearEquiv.apply_symm_apply]⟩

/-- **Injectivity of the Galois symbol modulo `ℓ` implies injectivity modulo `ℓ ^ r`**, on `K₂`: if
`K₂(K)/ℓ → H²(G_K, μ_ℓ^{⊗2})` is injective, so is `K₂(K)/ℓ ^ r → H²(G_K, μ_{ℓ^r}^{⊗2})` for every
`r`. -/
theorem galoisSymbolMod_two_natCast_pow_injective (r : ℕ) :
    Function.Injective (galoisSymbolMod (hℓ.natCast_pow r) (h := 2) two_ne_zero) := by
  refine (galoisSymbolMod_injective_iff _ _).2 fun x hx ↦ ?_
  obtain ⟨x, rfl⟩ := (MilnorK.degreeTwoEquiv K).symm.surjective x
  -- the adic Tate symbol of `x` is divisible by `ℓ ^ r`, and it is injective modulo `ℓ ^ r`
  obtain ⟨y, hy⟩ := (exists_nsmul_eq_adicTateSymbol_iff hℓ r x).2 hx
  obtain ⟨x', rfl, -⟩ := (adicTateSymbol ℓ K hℓ).exists_pow_nsmul_eq_and_apply_eq
    (exists_nsmul_eq_of_nsmul_eq_adicTateSymbol hℓ hinj)
    (fun _ ↦ (nsmul_eq_zero_iff_exists_adicTateSymbol_eq hℓ).1) r hy
  exact ⟨_, (map_nsmul _ _ _).symm⟩

/-- **The kernel of the adic Tate symbol**: if the Galois symbol `K₂(K)/ℓ → H²(G_K, μ_ℓ^{⊗2})` is
injective, then the kernel of `h_K : K₂(K) → H²(G_K, ℤ_ℓ(2))` is the greatest `ℓ`-divisible subgroup
of `K₂(K)`. -/
theorem isGreatest_ker_adicTateSymbol :
    IsGreatest {D : AddSubgroup (SymbolGroup K) | D ≤ D.map (nsmulAddMonoidHom ℓ)}
      (adicTateSymbol ℓ K hℓ).ker :=
  (adicTateSymbol ℓ K hℓ).isGreatest_ker_of_nsmul
    (exists_nsmul_eq_of_nsmul_eq_adicTateSymbol hℓ hinj)
    (fun _ ↦ (nsmul_eq_zero_iff_exists_adicTateSymbol_eq hℓ).1)
    fun _ ↦ H2_addSubgroup_eq_bot_of_le_map_nsmul ℓ

/-- **The cokernel of the adic Tate symbol has no `ℓ`-torsion** if the Galois symbol
`K₂(K)/ℓ → H²(G_K, μ_ℓ^{⊗2})` is injective. -/
theorem nsmul_quotient_range_adicTateSymbol_injective :
    Function.Injective fun y : H2 (AbsoluteGaloisGroup K)
      (PadicTateTwistTwo ℓ (SeparableClosure K)) ⧸ (adicTateSymbol ℓ K hℓ).range ↦ ℓ • y :=
  (adicTateSymbol ℓ K hℓ).nsmul_quotient_range_injective
    (exists_nsmul_eq_of_nsmul_eq_adicTateSymbol hℓ hinj)
    fun _ ↦ (nsmul_eq_zero_iff_exists_adicTateSymbol_eq hℓ).1

/-- If the Galois symbol `K₂(K)/ℓ → H²(G_K, μ_ℓ^{⊗2})` is injective, then the maximal divisible
subgroup of `K₂(K){ℓ}` is the kernel of the adic Tate symbol on `K₂(K){ℓ}`. -/
theorem maxDivisible_primaryComponent_symbolGroup_eq_ker :
    maxDivisible (primaryComponent (SymbolGroup K) ℓ) =
      ((adicTateSymbol ℓ K hℓ).primaryComponent ℓ).ker :=
  (adicTateSymbol ℓ K hℓ).maxDivisible_primaryComponent_eq_ker
    (exists_nsmul_eq_of_nsmul_eq_adicTateSymbol hℓ hinj)
    (fun _ ↦ (nsmul_eq_zero_iff_exists_adicTateSymbol_eq hℓ).1)
    (maxDivisible_addSubgroup_eq_bot (maxDivisible_H2_eq_bot ℓ) _)

/-- **The `ℓ`-primary torsion of `K₂(K)` modulo divisible elements**: if the Galois symbol
`K₂(K)/ℓ → H²(G_K, μ_ℓ^{⊗2})` is injective, the adic Tate symbol induces an isomorphism
`K₂(K){ℓ} ⧸ D ≃+ H²(G_K, ℤ_ℓ(2)){ℓ}`, where `D` is the maximal divisible subgroup of `K₂(K){ℓ}`. -/
def adicTateSymbolPrimaryQuotientEquiv :
    primaryComponent (SymbolGroup K) ℓ ⧸ maxDivisible (primaryComponent (SymbolGroup K) ℓ) ≃+
      primaryComponent (H2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K))) ℓ :=
  (adicTateSymbol ℓ K hℓ).primaryComponentQuotientEquiv
    (exists_nsmul_eq_of_nsmul_eq_adicTateSymbol hℓ hinj)
    (fun _ ↦ (nsmul_eq_zero_iff_exists_adicTateSymbol_eq hℓ).1)
    (maxDivisible_addSubgroup_eq_bot (maxDivisible_H2_eq_bot ℓ) _)

/-- `adicTateSymbolPrimaryQuotientEquiv` sends the class of `x` to its adic Tate symbol. -/
@[simp]
theorem coe_adicTateSymbolPrimaryQuotientEquiv_mk (x : primaryComponent (SymbolGroup K) ℓ) :
    (adicTateSymbolPrimaryQuotientEquiv hℓ hinj (QuotientAddGroup.mk x) :
        H2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K))) =
      adicTateSymbol ℓ K hℓ x :=
  AddMonoidHom.coe_primaryComponentQuotientEquiv_mk ..

/-- If the Galois symbol `K₂(K)/ℓ → H²(G_K, μ_ℓ^{⊗2})` is injective, then `K₂(K){ℓ}` is isomorphic
to the product of its maximal divisible subgroup and `H²(G_K, ℤ_ℓ(2)){ℓ}`. The isomorphism depends
on the choice of a complement, unlike `TauCeti.adicTateSymbolPrimaryQuotientEquiv`. -/
theorem nonempty_primaryComponent_symbolGroup_addEquiv :
    Nonempty (primaryComponent (SymbolGroup K) ℓ ≃+
      maxDivisible (primaryComponent (SymbolGroup K) ℓ) ×
        primaryComponent (H2 (AbsoluteGaloisGroup K)
          (PadicTateTwistTwo ℓ (SeparableClosure K))) ℓ) :=
  nonempty_addEquiv_maxDivisible_prod_quotient.map fun e ↦
    e.trans (.prodCongr (.refl _) (adicTateSymbolPrimaryQuotientEquiv hℓ hinj))

/-- If the Galois symbol `K₂(K)/ℓ → H²(G_K, μ_ℓ^{⊗2})` is injective, then the adic Tate symbol
restricts to an isomorphism `K₂(K){ℓ} → H²(G_K, ℤ_ℓ(2)){ℓ}` exactly when `K₂(K){ℓ}` has no nonzero
divisible subgroup. -/
theorem primaryComponent_adicTateSymbol_bijective_iff :
    Function.Bijective ((adicTateSymbol ℓ K hℓ).primaryComponent ℓ) ↔
      maxDivisible (primaryComponent (SymbolGroup K) ℓ) = ⊥ := by
  rw [maxDivisible_primaryComponent_symbolGroup_eq_ker hℓ hinj, AddMonoidHom.ker_eq_bot_iff,
    Function.Bijective, and_iff_left ((adicTateSymbol ℓ K hℓ).primaryComponent_surjective
    (exists_nsmul_eq_of_nsmul_eq_adicTateSymbol hℓ hinj)
    fun _ ↦ (nsmul_eq_zero_iff_exists_adicTateSymbol_eq hℓ).1)]

end TauCeti

end
