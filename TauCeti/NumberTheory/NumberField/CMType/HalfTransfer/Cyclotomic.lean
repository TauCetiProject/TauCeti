/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.HalfTransfer.RelativeHomology
public import TauCeti.NumberTheory.NumberField.Cyclotomic.CMType.PowerSum
public import TauCeti.NumberTheory.GaloisRepresentation.TateTwist.FiniteCoefficients
import TauCeti.Data.ZMod.Two

/-!
# The half transfer and powers of the cyclotomic character

Let `E` be a number field containing a primitive `q`-th root of unity `ζ`, such that complex
conjugation commutes with the action of `Aut(ℂ)` on the complex embeddings of `E`
(`TauCeti.CMType.StarCompCommute`), for instance `E = ℚ(ζ)`. Let `H / E` be a normal extension, `ι`
a complex embedding of `H`, `F` a subfield of `E`, and `C` a subgroup of `G = Gal(H/F)` containing
an element `c` which induces the complex conjugation of `ι`. Let `G` act on a `ℤ/q`-module `M`
through the `i`-th power of the cyclotomic character modulo `q`, as on the Tate twist `μ_q^{⊗ i}`.

This file specializes `TauCeti.NumberTheory.NumberField.CMType.HalfTransfer.RelativeHomology`. For a
CM type `Φ` of `E`, write `S_i(Φ) = ∑_{a ∈ Φ} a ^ i` for the power sum of the exponents of `Φ`
relative to the root of unity `ι ζ` (`TauCeti.CMType.cyclotomicPowerSum`): the embedding `φ` in `Φ`
has the exponent `a` with `φ ζ = (ι ζ) ^ a`. If `F = ℚ`, the extension `H / ℚ` is normal and
`σ ∈ Aut(ℂ)` induces `s ∈ G` through `ι`, the class of the half transfer in `H₁(G, C; M)` is
`[F_Φ(σ)] ⊗ m = S_i(Φ) • [s] ⊗ m`.

If `q` and `i` are odd, then `c` acts as `-1` and `2` is invertible, so the classes of the half
transfers generate `H₁(G, C; M)`, and a linear map out of `H₁(G, C; M)` is determined by its values
on them. Two CM types which differ at the place of `ι` are enough, and `H / F` need not be normal.

In the work of Feng, Galatius and Venkatesh, `H` is the `p`-Hilbert class field of `E = ℚ(ζ_q)`, for
a power `q` of an odd prime `p`, and `i = 2k - 1`. An automorphism `σ` of `ℂ` carries abelian
varieties with complex multiplication of type `Φ` to those of type `σΦ`, and up to this it
translates them by a Hermitian line. By reciprocity, the arithmetic Artin map sends the ideal class
of this line to the inverse of the half transfer `F_Φ(σ)` in the Galois group of the full Hilbert
class field. Its restriction to `H` records the `p`-primary component of the ideal class. The
formulas proved here are one of the inputs for identifying the cocycle of the extension
`KSp_{4k-2}(ℤ; ℤ/q)` of `μ_q^{⊗ (2k-1)}` from its values on the classes of such varieties; the other
inputs, which come from symplectic K-theory and the main theorem of complex multiplication, are not
part of this file.

## Main results

* `TauCeti.CMType.toAdd_halfTransfer_mkHom_apply_eq_cyclotomicPowerSum_smul`: the formula
  `[F_Φ(σ)] ⊗ m = S_i(Φ) • [s] ⊗ m`, for `F = ℚ` and `H / ℚ` normal.
* `TauCeti.CMType.span_toAdd_halfTransfer_mkHom_eq_top_of_odd`: for odd `q` and `i`, the classes of
  the half transfers of two CM types which differ at the place of `ι` generate `H₁(G, C; M)`.
* `TauCeti.CMType.eq_of_forall_map_cyclotomicPowerSum_smul_eq_map_halfTransfer`: for odd `q` and
  `i`, two linear maps `f`, `f'` out of `H₁(G, C; M)` agree if the value of `f` at
  `[s] ⊗ S_i(Ψ) • m` is the value of `f'` at `[F_Ψ(σ)] ⊗ m`, for two such CM types `Ψ` and every `σ`
  inducing `s`.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math.
  230 (2022), 225–319, §6.3 and §§7.2–7.3, equations (7.12)–(7.19).
-/

public noncomputable section

open NumberField NumberField.ComplexEmbedding

universe v w

namespace TauCeti.CMType

section Rat

variable {E : Type*} {H : Type v} [Field E] [Field H] [Algebra ℚ E] [Algebra ℚ H] [Algebra E H]
  [IsScalarTower ℚ E H] [Normal E H] [StarCompCommute E] {C : Subgroup Gal(H/ℚ)}
  {q : ℕ} [NeZero q] {ζ : E} {ξ : ℂ} (Φ : CMType E) (hζ : IsPrimitiveRoot ζ q)
  (hξ : IsPrimitiveRoot ξ q) {M : Rep.{w} (ZMod q) Gal(H/ℚ)} {i : ℕ}
  (hM : ∀ (g : Gal(H/ℚ)) (m : M.V), M.ρ g m = (modularCyclotomicCharacter H
    (hζ.map_of_injective (algebraMap E H).injective).card_rootsOfUnity g : ZMod q) ^ i • m)

/-- **The half transfer and cyclotomic power sums.** Let `H / ℚ` be normal, let `Gal(H/ℚ)` act on
`M` through the `i`-th power of the cyclotomic character modulo `q`, and let `σ ∈ Aut(ℂ)` induce
`s ∈ Gal(H/ℚ)` through the embedding `ι`. In the homology relative to a subgroup containing the
complex conjugation of `ι`, the class `[F_Φ(σ)] ⊗ m` of the half transfer is `[s] ⊗ m` times the sum
of the `i`-th powers of the exponents of `Φ`, relative to the root of unity `ι ζ`. -/
theorem toAdd_halfTransfer_mkHom_apply_eq_cyclotomicPowerSum_smul [Fintype (InfinitePlace E)]
    [Normal ℚ H] {ι : H →+* ℂ} (hι : ι (algebraMap E H ζ) = ξ) {c : Gal(H/ℚ)} (hc : IsConj ι c)
    (hcC : c ∈ C) {σ : RingAut ℂ} {s : Gal(H/ℚ)} (hs : ι.comp s = (σ : ℂ →+* ℂ).comp ι) (m : M.V) :
    (Φ.halfTransfer (RelativeBarH1.mkHom C (AlgEquiv.restrictScalarsHom ℚ)
      (hζ.representation_restrictScalarsHom_eq_one hM)) σ).toAdd m =
      Φ.cyclotomicPowerSum hζ hξ i • RelativeBarH1.mk C M s m := by
  have : IsGalois ℚ H := ⟨⟩
  have hex (v : InfinitePlace E) : ∃ g : Gal(H/ℚ), (ι.comp g).comp (algebraMap E H) =
      Φ.embedding v := by
    obtain ⟨g, hg⟩ := exists_comp_symm_eq_of_comp_eq (k := ℚ) ι (lift H (Φ.embedding v))
      (Subsingleton.elim _ _)
    exact ⟨g.symm, by rw [hg, lift_comp_algebraMap]⟩
  choose g hg using hex
  -- The character takes `g v` to the exponent of the embedding above `v`.
  have hv (v : InfinitePlace E) : hζ.embeddingExponent hξ (Φ.embedding v) =
      modularCyclotomicCharacter H
        (hζ.map_of_injective (algebraMap E H).injective).card_rootsOfUnity (g v) := by
    have h := hζ.embeddingExponent_comp_comp hξ ι (g v : H ≃+* H) (algebraMap E H)
    have h₁ : hζ.embeddingExponent hξ (ι.comp (algebraMap E H)) = 1 := by simpa using hι
    rwa [h₁, mul_one, ← RingHom.comp_assoc, AlgEquiv.toRingEquiv_toRingHom, hg] at h
  rw [Φ.toAdd_halfTransfer_mkHom _ hc hcC hs hg, cyclotomicPowerSum_eq_finsum,
    Φ.finsum_mem_eq_sum_embedding fun φ ↦ (hζ.embeddingExponent hξ φ : ZMod q) ^ i]
  simp [hM, hv, Finset.sum_smul]

end Rat

variable {F E : Type*} {H : Type v} [Field F] [Field E] [Field H] [Algebra F E] [Algebra F H]
  [Algebra E H] [IsScalarTower F E H] [Normal E H] [StarCompCommute E] {C : Subgroup Gal(H/F)}
  {q : ℕ} [NeZero q] {ζ : E} {ξ : ℂ} (Φ : CMType E) (hζ : IsPrimitiveRoot ζ q)
  (hξ : IsPrimitiveRoot ξ q) {M : Rep.{w} (ZMod q) Gal(H/F)} {i : ℕ}
  (hM : ∀ (g : Gal(H/F)) (m : M.V), M.ρ g m = (modularCyclotomicCharacter H
    (hζ.map_of_injective (algebraMap E H).injective).card_rootsOfUnity g : ZMod q) ^ i • m)

/-- **The half transfers generate relative homology.** Let `q` and `i` be odd and let `Gal(H/F)` act
on `M` through the `i`-th power of the cyclotomic character modulo `q`. Let `Φ'` be obtained from
the CM type `Φ` of `E` by exchanging its choice in the conjugate pair of the restriction of `ι` to
`E`. Then the classes `[F_Φ(σ)] ⊗ m` and `[F_Φ'(σ)] ⊗ m`, for all `σ ∈ Aut(ℂ)` and all `m`, span the
homology of `Gal(H/F)` relative to any subgroup containing the complex conjugation of `ι`. -/
theorem span_toAdd_halfTransfer_mkHom_eq_top_of_odd [Finite (InfinitePlace E)] (hq : Odd q)
    (hi : Odd i) {ι : H →+* ℂ} {c : Gal(H/F)} (hc : IsConj ι c) (hcC : c ∈ C) :
    Submodule.span (ZMod q) {x : RelativeBarH1 C M |
      ∃ Ψ ∈ ({Φ, Φ.flipPair (ι.comp (algebraMap E H))} : Set (CMType E)),
        ∃ (σ : RingAut ℂ) (m : M.V), (Ψ.halfTransfer
          (RelativeBarH1.mkHom C (AlgEquiv.restrictScalarsHom F)
            (hζ.representation_restrictScalarsHom_eq_one hM)) σ).toAdd m = x} = ⊤ := by
  refine Φ.span_toAdd_halfTransfer_mkHom_eq_top _ hc hcC fun m ↦ ?_
  obtain ⟨m, rfl⟩ := (ZMod.isUnit_two_iff.2 hq).smul_bijective.surjective m
  refine ⟨-m, ?_⟩
  beta_reduce
  rw [(hζ.map_of_injective (algebraMap E H).injective).representation_apply_of_isConj hM hc,
    hi.neg_one_pow]
  module

/-- **Identification of maps out of relative homology by CM types.** Let `q` and `i` be odd and let
`Gal(H/F)` act on `M` through the `i`-th power of the cyclotomic character modulo `q`. Let `Φ'` be
obtained from the CM type `Φ` of `E` by exchanging its choice in the conjugate pair of the
restriction of `ι` to `E`. Two linear maps `f`, `f'` out of the homology relative to a subgroup
containing the complex conjugation of `ι` agree if, for both types `Ψ` among `Φ` and `Φ'` and every
`σ ∈ Aut(ℂ)` inducing `s ∈ Gal(H/F)` through `ι`, the value of `f` at `[s] ⊗ S m`, where `S` is the
sum of the `i`-th powers of the exponents of `Ψ` relative to the root of unity `ι ζ`, is the value
of `f'` at the class `[F_Ψ(σ)] ⊗ m` of the half transfer. -/
theorem eq_of_forall_map_cyclotomicPowerSum_smul_eq_map_halfTransfer [Fintype (InfinitePlace E)]
    (hq : Odd q) (hi : Odd i) {ι : H →+* ℂ} (hι : ι (algebraMap E H ζ) = ξ) {c : Gal(H/F)}
    (hc : IsConj ι c) (hcC : c ∈ C) {T : Type*} [AddCommMonoid T] [Module (ZMod q) T]
    {f f' : RelativeBarH1 C M →ₗ[ZMod q] T}
    (h : ∀ Ψ ∈ ({Φ, Φ.flipPair (ι.comp (algebraMap E H))} : Set (CMType E)),
      ∀ (σ : RingAut ℂ) (s : Gal(H/F)), ι.comp s = (σ : ℂ →+* ℂ).comp ι → ∀ m : M.V,
        f (RelativeBarH1.mk C M s (Ψ.cyclotomicPowerSum hζ hξ i • m)) =
          f' ((Ψ.halfTransfer (RelativeBarH1.mkHom C (AlgEquiv.restrictScalarsHom F)
            (hζ.representation_restrictScalarsHom_eq_one hM)) σ).toAdd m)) : f = f' := by
  -- The statement is symmetric in the two types, and one of them contains the restriction of `ι`.
  wlog hΦ : ι.comp (algebraMap E H) ∈ Φ generalizing Φ
  · exact this (Φ.flipPair (ι.comp (algebraMap E H)))
      (by simpa only [flipPair_flipPair, Set.pair_comm] using h) (mem_flipPair_self.2 hΦ)
  let := Module.addCommMonoidToAddCommGroup (ZMod q) (M := T)
  refine RelativeBarH1.hom_ext fun s ↦ LinearMap.ext fun m ↦ ?_
  obtain ⟨m, rfl⟩ := (ZMod.isUnit_two_iff.2 hq).smul_bijective.surjective m
  obtain ⟨σ, hs, hF⟩ := Φ.exists_toAdd_halfTransfer_mkHom_sub_flipPair_eq
    (hζ.representation_restrictScalarsHom_eq_one hM) hΦ hc hcC s
  have hS := Φ.cyclotomicPowerSum_sub_flipPair hζ hξ hΦ i
  rw [(hζ.embeddingExponent_eq_one_iff hξ _).2 hι, Units.val_one, one_pow, hi.neg_one_pow,
    sub_neg_eq_add, one_add_one_eq_two] at hS
  have hcm : (1 - M.ρ c) m = (2 : ZMod q) • m := by
    rw [LinearMap.sub_apply, one_apply_eq_self, (hζ.map_of_injective
      (algebraMap E H).injective).representation_apply_of_isConj hM hc, hi.neg_one_pow]
    module
  have hFm := LinearMap.congr_fun hF m
  rw [LinearMap.comp_apply, hcm, LinearMap.sub_apply] at hFm
  let Ψ := Φ.flipPair (ι.comp (algebraMap E H))
  calc f (RelativeBarH1.mk C M s ((2 : ZMod q) • m))
      = f (RelativeBarH1.mk C M s (Φ.cyclotomicPowerSum hζ hξ i • m)) -
          f (RelativeBarH1.mk C M s (Ψ.cyclotomicPowerSum hζ hξ i • m)) := by
        rw [← hS, sub_smul, map_sub, map_sub]
    _ = f' (RelativeBarH1.mk C M s ((2 : ZMod q) • m)) := by
        rw [h Φ (.inl rfl) σ s hs m, h Ψ (.inr rfl) σ s hs m, ← map_sub, hFm]

end TauCeti.CMType
