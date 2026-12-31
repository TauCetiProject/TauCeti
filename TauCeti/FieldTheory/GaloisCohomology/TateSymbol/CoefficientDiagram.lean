/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Kummer.RootCup
public import TauCeti.FieldTheory.GaloisCohomology.TateSymbol.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TopologicalShortExact
public import TauCeti.RingTheory.MilnorK.RootSymbol
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.RingTheory.RootsOfUnity.PadicTateTwist.Quotient

/-!
# Tate's coefficient diagram for the adic Tate symbol

Let `K` be a field and `ℓ` a prime invertible in `K`. For every `r` there is a short exact sequence
of `G_K`-modules `0 → ℤ_ℓ(2) → ℤ_ℓ(2) → μ_{ℓʳ}^{⊗2} → 0` with first map multiplication by `ℓʳ`. This
file compares the end of its cohomology sequence with multiplication by `ℓʳ` on `K₂(K)`:

```text
 μ_{ℓʳ}(K) ⊗ Kˣ   --γ-->    K₂(K)      --ℓʳ-->    K₂(K)      -->      K₂(K)/ℓʳ
       |                      |                     |                    |
       ⌣                     h_K                   h_K             Galois symbol
       ↓                      ↓                     ↓                    ↓
H¹(K, μ_{ℓʳ}^{⊗2}) --δ--> H²(K, ℤ_ℓ(2)) --ℓʳ--> H²(K, ℤ_ℓ(2)) --> H²(K, μ_{ℓʳ}^{⊗2})
```

Here `h_K` is the adic Tate symbol `TauCeti.adicTateSymbol`, `γ(ζ ⊗ a) = {ζ, a}` is the root-symbol
map `TauCeti.SymbolGroup.rootSymbol`, the left vertical map is `ζ ⊗ a ↦ ζ ⌣ (a)`
(`TauCeti.rootKummerCup`), and `δ` is the connecting map. The lower row is exact. The left square
says `δ(ζ ⌣ (a)) = (ζ) ⌣ (a)`, where on the right `(ζ)` is the *adic* Kummer class of `ζ`: a lift
`z` of `ζ` to `ℤ_ℓ(1)` satisfies `g z - z = ℓʳ c(g)` for a cocycle `c` representing `(ζ)`. The
middle square is additivity of `h_K`, and the right square is
`TauCeti.explicitH2AddEquivContinuousCohomology_explicitCoeff2_adicTateSymbol`.

If `K` contains a primitive `ℓʳ`-th root of unity `ζ`, then the left vertical map is an isomorphism.
Hence the classes in `H²(K, ℤ_ℓ(2))` killed by `ℓʳ` are exactly the `h_K {ζ, a}`.

## Main definitions

* `TauCeti.tateTwistTwoShortExact`: the sequence `0 → ℤ_ℓ(2) → ℤ_ℓ(2) → μ_{ℓʳ}^{⊗2} → 0`.

## Main results

* `TauCeti.explicitDelta1_rootKummerCup`: the left square, `δ(ζ ⌣ (a)) = h_K {ζ, a}`.
* `TauCeti.exists_nsmul_eq_adicTateSymbol_iff`: `h_K x` is divisible by `ℓʳ` exactly when the Galois
  symbol of `x` modulo `ℓʳ` vanishes; `TauCeti.exists_prime_nsmul_eq_adicTateSymbol_iff` is the
  case `r = 1`.
* `IsPrimitiveRoot.nsmul_eq_zero_iff_exists_adicTateSymbol_eq`: the `ℓʳ`-torsion of
  `H²(K, ℤ_ℓ(2))` in the presence of a primitive `ℓʳ`-th root of unity.

## References

* J. Tate, *Relations between `K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §3,
  Diagram 3.3 and its verification, pp. 263–264.
-/

public section

noncomputable section

namespace TauCeti

open ContCohomology DiagonalTensorPower

open scoped TensorProduct

universe u

variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Type u} [Field K]

variable (ℓ K) in
/-- **The coefficient sequence** `0 → ℤ_ℓ(2) → ℤ_ℓ(2) → μ_{ℓʳ}^{⊗2} → 0`, with first map
multiplication by `ℓʳ` and second map the reduction `x ⊗ y ↦ xᵣ ⊗ yᵣ`. -/
def tateTwistTwoShortExact (r : ℕ) :
    TopologicalShortExact (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K))
      (PadicTateTwistTwo ℓ (SeparableClosure K))
      (DiagonalTensorPower (AbsoluteGaloisGroup K) (KummerCoeff K (ℓ ^ r)) 2) :=
  .ofNSMul (ℓ ^ r)
    (fun z w h ↦ smul_right_injective _ (pow_ne_zero r (NeZero.ne (ℓ : ℤ_[ℓ]))) <| by
      simpa only [← Nat.cast_smul_eq_nsmul ℤ_[ℓ], Nat.cast_pow] using h)
    (tateTwistTwoProj ℓ K r) (continuous_tateTwistTwoProj r) (tateTwistTwoProj_surjective r)
    fun _ ↦ tateTwistTwoProj_eq_zero_iff

@[simp]
theorem tateTwistTwoShortExact_incl_apply (r : ℕ)
    (z : PadicTateTwistTwo ℓ (SeparableClosure K)) :
    (tateTwistTwoShortExact ℓ K r).incl z = ℓ ^ r • z :=
  TopologicalShortExact.ofNSMul_incl_apply ..

@[simp]
theorem tateTwistTwoShortExact_proj (r : ℕ) :
    (tateTwistTwoShortExact ℓ K r).proj = tateTwistTwoProj ℓ K r :=
  TopologicalShortExact.ofNSMul_proj ..

/-- **The left square of Tate's coefficient diagram**: the connecting map of
`0 → ℤ_ℓ(2) → ℤ_ℓ(2) → μ_{ℓʳ}^{⊗2} → 0` sends `ζ ⌣ (a)` to `h_K {ζ, a}`. No root of unity is
required in `K`. -/
theorem explicitDelta1_rootKummerCup (hℓ : IsUnit (ℓ : K)) (r : ℕ)
    (t : Additive (rootsOfUnity (ℓ ^ r) K) ⊗[ℤ] Additive Kˣ) :
    (tateTwistTwoShortExact ℓ K r).explicitDelta1 (rootKummerCup K (ℓ ^ r) (hℓ.natCast_pow r) t) =
      adicTateSymbol ℓ K hℓ (SymbolGroup.rootSymbol K (ℓ ^ r) t) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul ζ a =>
    have : NeZero (ℓ : K) := ⟨hℓ.ne_zero⟩
    obtain ⟨z, hz⟩ := PadicTateTwist.proj_surjective r
      (baseRootsOfUnityEquivInvariants K (ℓ ^ r) ζ : KummerCoeff K (ℓ ^ r))
    obtain ⟨w, hw, hwz⟩ := exists_padicTateTwistKummerMap_rootsOfUnity_eq_mk hℓ (ζ := ζ.toMul) hz
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective (padicTateTwistKummerMap ℓ K hℓ a.toMul).toAdd
    obtain ⟨hcc, hcoc⟩ := mem_Z1_iff.1 c.property
    rw [rootKummerCup_tmul, ← explicitCoeff1_tateTwistProj_padicTateTwistKummerMap hℓ,
      SymbolGroup.rootSymbol_tmul, adicTateSymbol_symbol, adicKummerCup_def, hw, ← hc]
    simp only [explicitCoeff1_mk, explicitCup01_mk, explicitCup11_mk]
    -- lift the cocycle `g ↦ ζ ⊗ c(g)ᵣ` to the cochain `g ↦ z ⊗ c(g)`
    refine (tateTwistTwoShortExact ℓ K r).explicitDelta1_apply _
      (e := fun g ↦ PadicTateTwistTwo.tmul ℓ _ z
        ((c : AbsoluteGaloisGroup K → PadicTateTwist ℓ _) g))
      (PadicTateTwistTwo.continuous_tmul.comp (continuous_const.prodMk hcc)) (fun g ↦ ?_) _
      fun p ↦ ?_
    · rw [tateTwistTwoShortExact_proj, tateTwistTwoProj_tmul, hz, ← tateTwistProj_apply]
      exact congrArg _ (cocyclesMap1_apply (AbsoluteGaloisGroup K)
        (PadicTateTwist ℓ (SeparableClosure K)) _ (KummerCoeff K (ℓ ^ r)) (.id _)
        (tateTwistProj ℓ K r : PadicTateTwist ℓ (SeparableClosure K) →+ KummerCoeff K (ℓ ^ r))
        (continuous_tateTwistProj r) _ c g).symm
    · obtain ⟨g, h⟩ := p
      have hw' (y : PadicTateTwist ℓ (SeparableClosure K)) :
          ℓ ^ r • PadicTateTwistTwo.tmul ℓ _ ((w : AbsoluteGaloisGroup K → _) g) y =
            PadicTateTwistTwo.tmul ℓ _ (g • z) y - PadicTateTwistTwo.tmul ℓ _ z y := by
        rw [← smul_apply, ← map_nsmul, hwz, map_sub, sub_apply]
      rw [tateTwistTwoShortExact_incl_apply, d1_apply, hcoc g h, hw', map_add,
        PadicTateTwistTwo.galois_smul_tmul]
      abel

/-- **Divisibility of `h_K x` by `ℓʳ`**: `h_K x` is divisible by `ℓʳ` in `H²(K, ℤ_ℓ(2))` exactly
when the Galois symbol of `x` modulo `ℓʳ` vanishes. -/
theorem exists_nsmul_eq_adicTateSymbol_iff (hℓ : IsUnit (ℓ : K)) (r : ℕ) (x : SymbolGroup K) :
    (∃ y, ℓ ^ r • y = adicTateSymbol ℓ K hℓ x) ↔
      galoisSymbol (hℓ.natCast_pow r) 2 ((MilnorK.degreeTwoEquiv K).symm x) = 0 := by
  rw [← explicitH2AddEquivContinuousCohomology_explicitCoeff2_adicTateSymbol hℓ,
    AddEquiv.map_eq_zero_iff,
    (tateTwistTwoShortExact ℓ K r).exists_nsmul_eq_iff_explicitCoeff2_proj_eq_zero
      (tateTwistTwoShortExact_incl_apply r)]
  simp only [tateTwistTwoShortExact_proj]

/-- `h_K x` is divisible by `ℓ` in `H²(K, ℤ_ℓ(2))` exactly when the Galois symbol of `x` modulo `ℓ`
vanishes: the case `r = 1` of `TauCeti.exists_nsmul_eq_adicTateSymbol_iff`, with the exponent
written `ℓ` and not `ℓ ^ 1`. -/
theorem exists_prime_nsmul_eq_adicTateSymbol_iff (hℓ : IsUnit (ℓ : K)) (x : SymbolGroup K) :
    (∃ y, ℓ • y = adicTateSymbol ℓ K hℓ x) ↔
      galoisSymbol hℓ 2 ((MilnorK.degreeTwoEquiv K).symm x) = 0 := by
  -- the type of the Galois symbol depends on the exponent, so the exponent is varied first
  have key : ∀ (n : ℕ) (hn : IsUnit (n : K)), n = ℓ ^ 1 →
      ((∃ y, n • y = adicTateSymbol ℓ K hℓ x) ↔
        galoisSymbol hn 2 ((MilnorK.degreeTwoEquiv K).symm x) = 0) := by
    rintro _ _ rfl
    exact exists_nsmul_eq_adicTateSymbol_iff hℓ 1 x
  exact key ℓ hℓ (pow_one ℓ).symm

section PrimitiveRoot

variable {r : ℕ} {ζ : K} (hζ : IsPrimitiveRoot ζ (ℓ ^ r)) (hℓ : IsUnit (ℓ : K))

include hζ

/-- If `K` contains a primitive `ℓʳ`-th root of unity, then the image of the connecting map
`H¹(K, μ_{ℓʳ}^{⊗2}) → H²(K, ℤ_ℓ(2))` is the image under `h_K` of the root-symbol map. -/
theorem _root_.IsPrimitiveRoot.range_explicitDelta1_tateTwistTwoShortExact :
    (tateTwistTwoShortExact ℓ K r).explicitDelta1.range =
      (SymbolGroup.rootSymbol K (ℓ ^ r)).range.map (adicTateSymbol ℓ K hℓ) := by
  ext y
  rw [AddMonoidHom.map_range]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨t, rfl⟩ := (hζ.rootKummerCup_bijective (hℓ.natCast_pow r)).surjective x
    exact ⟨t, (explicitDelta1_rootKummerCup hℓ r t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, explicitDelta1_rootKummerCup hℓ r t⟩

/-- **The `ℓʳ`-torsion of `H²(K, ℤ_ℓ(2))`**: if `K` contains a primitive `ℓʳ`-th root of unity `ζ`,
then the classes killed by `ℓʳ` are the values `h_K {ζ, a}` of the adic Tate symbol. -/
theorem _root_.IsPrimitiveRoot.nsmul_eq_zero_iff_exists_adicTateSymbol_eq
    {y : H2 (AbsoluteGaloisGroup K) (PadicTateTwistTwo ℓ (SeparableClosure K))} :
    ℓ ^ r • y = 0 ↔
      ∃ a : Kˣ, adicTateSymbol ℓ K hℓ (SymbolGroup.symbol (hζ.toRootsOfUnity : Kˣ) a) = y := by
  rw [(tateTwistTwoShortExact ℓ K r).nsmul_eq_zero_iff_mem_range_explicitDelta1
      (tateTwistTwoShortExact_incl_apply r),
    hζ.range_explicitDelta1_tateTwistTwoShortExact hℓ, AddSubgroup.mem_map]
  simp only [hζ.mem_range_rootSymbol_iff, exists_exists_eq_and]

end PrimitiveRoot

end TauCeti

end
