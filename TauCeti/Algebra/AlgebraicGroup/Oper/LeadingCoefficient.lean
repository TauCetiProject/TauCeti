/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.LeadingCoefficient
public import TauCeti.Algebra.AlgebraicGroup.Oper.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
import TauCeti.Algebra.AlgebraicGroup.LoopGroup.RegularConnection
import TauCeti.Algebra.Lie.Sl2.DrinfeldSokolov

/-!
# Connections with regular nilpotent leading coefficient are opers

Let `G` be an affine group over a field `k` of characteristic zero with a homomorphism `π` from a
split torus, a root datum `P` with a base `b`, and generators `fᵢ` of the weight spaces of the
negative simple roots, as in `TauCeti.Algebra.AlgebraicGroup.Oper.Basic`. Let `f = ∑ᵢ fᵢ`, and let
`R` be a commutative `k`-algebra. This file produces opers on the punctured disc over `R`.

Let `(2ρ^∨, e₀, f)` be an `sl₂` triple in the Lie algebra of `G`. A tangent vector in
`f + ker (ad e₀) ⊗ B` is an oper with symbol `1`, because the centralizer of `e₀` lies in the
nonnegative weight spaces of `2ρ^∨` (`Derivation.hasOperSymbol_one_of_sub_mem_ker_ad_e`). So the
reduction of a connection `d/dt + t ^ (-s) A` with a pole of order `s ≥ 1` and leading coefficient
`f = A(0)` to this slice makes it an oper on the punctured disc, whose symbol is `t ^ (-s)` at every
simple root (`Derivation.exists_mem_congruenceSubgroup_hasOperSymbol_pointGauge`). For `s = 0` there
is no pole, the connection can be carried to `d/dt + f`, and the same statement holds.

When the Lie algebra of `G` has nondegenerate Killing form, `k` is algebraically closed and `f` is
regular, the leading coefficient can be any regular nilpotent element
(`Derivation.exists_hasOperSymbol_pointGauge_of_isCentralizerRegular`). For a split semisimple group
`G` with its maximal torus and root datum, `f` is the nilnegative element of a principal `sl₂`
triple, which is regular. The regularity of `f` is a hypothesis here, because `π` and `P` are
arbitrary, and `P` can be the root datum of a smaller group than `G`: for the first factor of
`SL₂ × SL₂` the element `f` is not regular.

## Main results

* `Derivation.hasOperSymbol_one_of_sub_mem_ker_ad_e`: the slice `f + ker (ad e₀)` consists of opers.
* `Derivation.exists_mem_congruenceSubgroup_hasOperSymbol_pointGauge`: a connection with leading
  coefficient `f` becomes an oper after a gauge transformation in the congruence subgroup `K_1`.
* `Derivation.exists_hasOperSymbol_pointGauge_of_isCentralizerRegular` and
  `Derivation.exists_isOper_pointGauge_of_isCentralizerRegular`: a connection with regular nilpotent
  leading coefficient becomes an oper after a gauge transformation by a positive loop.

## References

* E. Frenkel and X. Zhu, *Any flat bundle on a punctured disc has an oper structure*,
  Math. Res. Lett. **17** (2010), 27–37.
* E. Frenkel, *Langlands Correspondence for Loop Groups*, Cambridge Studies in Advanced
  Mathematics 103 (2007), §4.2.
-/

public section

open LieAlgebra PowerSeries RootPairing TauCeti TauCeti.HopfAlgebra TensorProduct WithConv
open scoped LaurentSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace Derivation

attribute [local instance] adjointComodule

universe u v w x

variable {k H : Type u} {ι : Type v} {M : Type w} {N : Type x} [Field k] [CharZero k]
  [CommRing H] [HopfAlgebra k H] [AddCommGroup M] [AddCommGroup N]
  {π : H →ₐc[k] MonoidAlgebra k (Multiplicative M)} {P : RootDatum ι M N} {b : P.Base} [Finite ι]
  {R : Type*} [CommRing R] [Algebra k R]
  {A : Derivation k H (Bialgebra.CounitAlgebra k H R⟦X⟧)}

local notation "𝔤" => Module.Dual k (Bialgebra.CotangentSpace k H)

omit [CharZero k] in
/-- For `s ≥ 1` the derivation `X ^ s d/dX` of `R⟦X⟧` maps `X` into `(X)`. -/
private theorem X_dvd_X_pow_smul_derivative_X {s : ℕ} (hs : s ≠ 0) :
    (X : R⟦X⟧) ∣ ((X : R⟦X⟧) ^ s • d⁄dX.restrictScalars k : Derivation k R⟦X⟧ R⟦X⟧) X := by
  rw [_root_.smul_apply, smul_eq_mul]
  exact dvd_mul_of_dvd_left (dvd_pow_self X hs) _

section Finite

variable [Module.Finite k (Bialgebra.CotangentSpace k H)]
  {e : ∀ i : b.support,
    k ≃ₗ[k] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}

omit [CharZero k] in
/-- A connection `d/dX + A` without a pole is carried by some `g` in the congruence subgroup `K_1`
to the oper `d/dX + ∑ᵢ fᵢ`. -/
private theorem exists_mem_congruenceSubgroup_hasOperSymbol_pointGauge_zero [Algebra ℚ R] :
    ∃ g ∈ congruenceSubgroup k H (Ideal.span {(X : R⟦X⟧)}),
      HasOperSymbol e (((X : R⟦X⟧) ^ 0 • d⁄dX.restrictScalars k :
        Derivation k R⟦X⟧ R⟦X⟧).pointGauge g A) 1 := by
  obtain ⟨g, hg, h⟩ := exists_mem_congruenceSubgroup_pointGauge_eq A (negSimpleTangent e 1)
  exact ⟨g, hg, by rw [pow_zero, one_smul, h]; exact hasOperSymbol_negSimpleTangent 1⟩

/-- **The slice consists of opers.** Let `(2ρ^∨, e₀, f)` be an `sl₂` triple in the Lie algebra of
`G`, where `f = ∑ᵢ fᵢ` is the sum of the chosen generators. Every tangent vector in
`f + ker (ad e₀) ⊗ B` has symbol `1`. -/
theorem hasOperSymbol_one_of_sub_mem_ker_ad_e {B : Type*} [CommRing B] [Algebra k B] {e₀ : 𝔤}
    (t : IsSl2Triple ((cotangentDualLieEquiv (R := k) (H := H)).symm
      (derivationComp (B := k) (π.cocharacter (P.twoWeylCocharacter b))
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))
      e₀ (∑ i, (e i 1 : 𝔤)))
    {A : Derivation k H (Bialgebra.CounitAlgebra k H B)}
    (hA : tangentScalarExtensionEquiv.symm A - 1 ⊗ₜ (∑ i, (e i 1 : 𝔤)) ∈
      (ad k 𝔤 e₀).ker.baseChange B) :
    HasOperSymbol e A 1 := by
  have hle : (ad k 𝔤 e₀).ker ≤
      (π.cocharacter (P.twoWeylCocharacter b)).weightFiltration 𝔤 0 := by
    refine t.ker_ad_e_le_layer_zero.trans
      (LieFiltration.ofEigenspaceAd_layer_le_iff.2 fun j hj ↦ ?_)
    rw [← BialgHom.adjointWeightSpace_cocharacter_eq_eigenspace,
      BialgHom.adjointWeightSpace_eq_cocharacterWeightSpace]
    exact BialgHom.cocharacterWeightSpace_le_weightFiltration _ _ hj
  have hsymm : A - negSimpleTangent e 1 = tangentScalarExtensionEquiv
      (tangentScalarExtensionEquiv.symm A - 1 ⊗ₜ (∑ i, (e i 1 : 𝔤))) := by
    rw [map_sub, LinearEquiv.apply_symm_apply, negSimpleTangent_apply, tmul_sum]
    simp only [Pi.one_apply]
  rw [hasOperSymbol_iff, hsymm,
    BialgHom.tangentScalarExtensionEquiv_mem_lieSubalgebra_parabolicDefiningHopfIdeal_iff]
  exact Submodule.baseChange_mono B hle hA

omit [CharZero k] in
/-- Let `g` be a positive loop. If the gauge transform of `A` by `g` for the derivation `X ^ s d/dX`
of `R⟦X⟧` has symbol `1`, then the gauge transform of `d/dX + X ^ (-s) A` by `g` on the punctured
disc has symbol `X ^ (-s)` at every simple root. -/
theorem hasOperSymbol_relativeLaurentSeriesDerivation_pointGauge {s : ℕ}
    {g : WithConv (H →ₐ[k] R⟦X⟧)}
    (h : HasOperSymbol e (((X : R⟦X⟧) ^ s • d⁄dX.restrictScalars k :
      Derivation k R⟦X⟧ R⟦X⟧).pointGauge g A) 1) :
    HasOperSymbol e ((relativeLaurentSeriesDerivation k R).pointGauge
      (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) g)
      (HahnSeries.single (-s : ℤ) (1 : R) • mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) A))
      fun _ ↦ HahnSeries.single (-s : ℤ) (1 : R) := by
  rw [relativeLaurentSeriesDerivation_pointGauge_single_smul_mapValue]
  convert (h.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k)).smul (HahnSeries.single (-s : ℤ) (1 : R))
    using 1
  ext1 i
  simp

/-- **Leading coefficient `f`.** Let `(2ρ^∨, e₀, f)` be an `sl₂` triple in the Lie algebra of `G`,
where `f = ∑ᵢ fᵢ`. A connection `d/dX + X ^ (-s) A` on the punctured disc with leading
coefficient `A(0) = f` is carried by some `g` in the congruence subgroup `K_1` to an oper whose
symbol is `X ^ (-s)` at every simple root. The order `s` of the pole is arbitrary. -/
theorem exists_mem_congruenceSubgroup_hasOperSymbol_pointGauge {e₀ : 𝔤}
    (t : IsSl2Triple ((cotangentDualLieEquiv (R := k) (H := H)).symm
      (derivationComp (B := k) (π.cocharacter (P.twoWeylCocharacter b))
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))
      e₀ (∑ i, (e i 1 : 𝔤)))
    (s : ℕ) (hA : mapValue (constantCoeffAlgHom k) A = negSimpleTangent e 1) :
    ∃ g ∈ congruenceSubgroup k H (Ideal.span {(X : R⟦X⟧)}),
      HasOperSymbol e ((relativeLaurentSeriesDerivation k R).pointGauge
        (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) g)
        (HahnSeries.single (-s : ℤ) (1 : R) • mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) A))
        fun _ ↦ HahnSeries.single (-s : ℤ) (1 : R) := by
  let : Algebra ℚ R := ((algebraMap k R).comp (algebraMap ℚ k)).toAlgebra
  rcases eq_or_ne s 0 with rfl | hs
  · obtain ⟨g, hg, h⟩ :=
      exists_mem_congruenceSubgroup_hasOperSymbol_pointGauge_zero (e := e) (A := A)
    exact ⟨g, hg, hasOperSymbol_relativeLaurentSeriesDerivation_pointGauge h⟩
  obtain ⟨g, hg, h⟩ := t.exists_mem_congruenceSubgroup_pointGauge_sub_mem_ker_ad_e (A := A)
    (X_dvd_X_pow_smul_derivative_X hs)
    (by rw [hA, negSimpleTangent_apply, tmul_sum]; simp only [Pi.one_apply])
  exact ⟨g, hg, hasOperSymbol_relativeLaurentSeriesDerivation_pointGauge
    (hasOperSymbol_one_of_sub_mem_ker_ad_e t h)⟩

end Finite

variable [IsAlgClosed k] [Algebra.FiniteType k H]
  [IsKilling k (Module.Dual k (Bialgebra.CotangentSpace k H))]
  {e : ∀ i : b.support,
    k ≃ₗ[k] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}

/-- **Regular nilpotent leading coefficient.** Let the Lie algebra of `G` have nondegenerate Killing
form over an algebraically closed field of characteristic zero, and let `(2ρ^∨, e₀, f)` be an `sl₂`
triple in it, where `f = ∑ᵢ fᵢ` is regular. If the leading coefficient `x = A(0)` of a connection
`d/dX + X ^ (-s) A` on the punctured disc is regular nilpotent, then some positive loop `g` carries
the connection to an oper whose symbol is `X ^ (-s)` at every simple root. The order `s` of the pole
is arbitrary. -/
theorem exists_hasOperSymbol_pointGauge_of_isCentralizerRegular {e₀ : 𝔤}
    (t : IsSl2Triple ((cotangentDualLieEquiv (R := k) (H := H)).symm
      (derivationComp (B := k) (π.cocharacter (P.twoWeylCocharacter b))
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))
      e₀ (∑ i, (e i 1 : 𝔤)))
    (hf : IsCentralizerRegular k (∑ i, (e i 1 : 𝔤))) {x : 𝔤} (hx : IsNilpotent (ad k 𝔤 x))
    (hxr : IsCentralizerRegular k x) (s : ℕ)
    (hA : mapValue (constantCoeffAlgHom k) A = tangentScalarExtensionEquiv ((1 : R) ⊗ₜ[k] x)) :
    ∃ g : WithConv (H →ₐ[k] R⟦X⟧),
      HasOperSymbol e ((relativeLaurentSeriesDerivation k R).pointGauge
        (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) g)
        (HahnSeries.single (-s : ℤ) (1 : R) • mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) A))
        fun _ ↦ HahnSeries.single (-s : ℤ) (1 : R) := by
  let : Algebra ℚ R := ((algebraMap k R).comp (algebraMap ℚ k)).toAlgebra
  rcases eq_or_ne s 0 with rfl | hs
  · obtain ⟨g, -, h⟩ :=
      exists_mem_congruenceSubgroup_hasOperSymbol_pointGauge_zero (e := e) (A := A)
    exact ⟨g, hasOperSymbol_relativeLaurentSeriesDerivation_pointGauge h⟩
  · obtain ⟨g, h⟩ := t.exists_pointGauge_sub_mem_ker_ad_e_of_isCentralizerRegular hf (A := A)
      (X_dvd_X_pow_smul_derivative_X hs) hx hxr hA
    exact ⟨g, hasOperSymbol_relativeLaurentSeriesDerivation_pointGauge
      (hasOperSymbol_one_of_sub_mem_ker_ad_e t h)⟩

/-- **Connections with regular nilpotent leading coefficient are opers.** In the situation of
`Derivation.exists_hasOperSymbol_pointGauge_of_isCentralizerRegular`, a connection
`d/dX + X ^ (-s) A` with regular nilpotent leading coefficient `x = A(0)` is carried to an oper by
some positive loop `g`. -/
theorem exists_isOper_pointGauge_of_isCentralizerRegular {e₀ : 𝔤}
    (t : IsSl2Triple ((cotangentDualLieEquiv (R := k) (H := H)).symm
      (derivationComp (B := k) (π.cocharacter (P.twoWeylCocharacter b))
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))
      e₀ (∑ i, (e i 1 : 𝔤)))
    (hf : IsCentralizerRegular k (∑ i, (e i 1 : 𝔤))) {x : 𝔤} (hx : IsNilpotent (ad k 𝔤 x))
    (hxr : IsCentralizerRegular k x) (s : ℕ)
    (hA : mapValue (constantCoeffAlgHom k) A = tangentScalarExtensionEquiv ((1 : R) ⊗ₜ[k] x)) :
    ∃ g : WithConv (H →ₐ[k] R⟦X⟧),
      IsOper e ((relativeLaurentSeriesDerivation k R).pointGauge
        (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) g)
        (HahnSeries.single (-s : ℤ) (1 : R) • mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) A)) := by
  obtain ⟨g, h⟩ := exists_hasOperSymbol_pointGauge_of_isCentralizerRegular t hf hx hxr s hA
  refine ⟨g, h.isOper_iff.2 fun _ ↦ IsUnit.of_mul_eq_one (HahnSeries.single (s : ℤ) (1 : R)) ?_⟩
  simp

end Derivation
