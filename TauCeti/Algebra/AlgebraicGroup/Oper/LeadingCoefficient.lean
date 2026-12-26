/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.LeadingCoefficient
public import TauCeti.Algebra.AlgebraicGroup.Oper.Basic
public import TauCeti.RingTheory.LaurentSeries.Derivative
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Tangent.Weights
import TauCeti.Algebra.AlgebraicGroup.LoopGroup.RegularConnection
import TauCeti.Algebra.Lie.Sl2.DrinfeldSokolov
import TauCeti.RingTheory.PowerSeries.Derivation.Basic

/-!
# Connections with regular nilpotent leading coefficient are opers

Let `G` be an affine group over a field `k` of characteristic zero with a homomorphism `π` from a
split torus, a root datum `P` with a base `b`, and generators `fᵢ` of the weight spaces of the
negative simple roots, as in `TauCeti.Algebra.AlgebraicGroup.Oper.Basic`. Let `f = ∑ᵢ fᵢ`, and let
`R` be a commutative `k`-algebra. This file produces opers on the punctured disc over `R`.

Let `(2ρ^∨, e₀, f)` be an `sl₂` triple in the Lie algebra of `G`. A tangent vector in
`f + ker (ad e₀) ⊗ B` is an oper with symbol `1`, because the centralizer of `e₀` lies in the
nonnegative weight spaces of `2ρ^∨` (`IsSl2Triple.hasOperSymbol_one_of_sub_mem_ker_ad_e`). So the
reduction of a connection `d/dt + t ^ (-s) A` with a pole of order `s ≥ 1` and leading coefficient
`f = A(0)` to this slice makes it an oper on the punctured disc, whose symbol is `t ^ (-s)` at every
simple root (`IsSl2Triple.exists_mem_congruenceSubgroup_hasOperSymbol_pointGauge`). For `s = 0`
there is no pole, the connection can be carried to `d/dt + f`, and the same statement holds.

With positive loops instead of points of `K_1`, the leading coefficient can be any element `x` of
the `G(k)`-orbit of `f` in the Lie algebra `𝔤` of `G`, regarded as the constant element `1 ⊗ x` of
`𝔤 ⊗ R` (`IsSl2Triple.exists_hasOperSymbol_pointGauge_of_mk_eq_mk`). When `G` is of finite type,
`𝔤` has nondegenerate Killing form, `k` is algebraically closed and `f` is regular, every regular
nilpotent element of `𝔤` lies in this orbit, so `x` can be any of them
(`IsSl2Triple.exists_hasOperSymbol_pointGauge_of_isCentralizerRegular`). For a split semisimple
group `G` with its maximal torus and root datum, `f` is the nilnegative element of a principal `sl₂`
triple, which is regular. The regularity of `f` is a hypothesis here, because `π` and `P` are
arbitrary, and `P` can be the root datum of a smaller group than `G`: for the first factor of
`SL₂ × SL₂` the element `f` is not regular.

## Main results

* `IsSl2Triple.hasOperSymbol_one_of_sub_mem_ker_ad_e`: the slice `f + ker (ad e₀)` consists of
  opers.
* `IsSl2Triple.exists_mem_congruenceSubgroup_hasOperSymbol_pointGauge`: a connection with leading
  coefficient `f` becomes an oper after a gauge transformation in the congruence subgroup `K_1`.
* `IsSl2Triple.exists_hasOperSymbol_pointGauge_of_mk_eq_mk` and
  `IsSl2Triple.exists_isOper_pointGauge_of_mk_eq_mk`: a connection with leading coefficient `1 ⊗ x`,
  for `x` in the `G(k)`-orbit of `f`, becomes an oper after a gauge transformation by a positive
  loop.
* `IsSl2Triple.exists_hasOperSymbol_pointGauge_of_isCentralizerRegular` and
  `IsSl2Triple.exists_isOper_pointGauge_of_isCentralizerRegular`: the same for a leading coefficient
  `1 ⊗ x` with `x` in `𝔤` regular nilpotent.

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

section Finite

variable [Module.Finite k (Bialgebra.CotangentSpace k H)]
  {e : ∀ i : b.support,
    k ≃ₗ[k] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}

omit [CharZero k] in
/-- A connection `d/dX + A` without a pole is carried by some `g` in the congruence subgroup `K_1`
to an oper with symbol `1`. -/
private theorem exists_mem_congruenceSubgroup_hasOperSymbol_pointGauge_zero [Algebra ℚ R] :
    ∃ g ∈ congruenceSubgroup k H (Ideal.span {(X : R⟦X⟧)}),
      HasOperSymbol e (((X : R⟦X⟧) ^ 0 • d⁄dX.restrictScalars k :
        Derivation k R⟦X⟧ R⟦X⟧).pointGauge g A) 1 := by
  obtain ⟨g, hg, h⟩ := exists_mem_congruenceSubgroup_pointGauge_eq A (negSimpleTangent e 1)
  exact ⟨g, hg, by rw [pow_zero, one_smul, h]; exact hasOperSymbol_negSimpleTangent 1⟩

/-- **The slice consists of opers.** Let `(2ρ^∨, e₀, f)` be an `sl₂` triple in the Lie algebra of
`G`, where `f = ∑ᵢ fᵢ` is the sum of the chosen generators. Every tangent vector in
`f + ker (ad e₀) ⊗ B` has symbol `1`. -/
theorem _root_.IsSl2Triple.hasOperSymbol_one_of_sub_mem_ker_ad_e
    {B : Type*} [CommRing B] [Algebra k B] {e₀ : 𝔤}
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
of `R⟦X⟧` has symbol `ψ`, then the gauge transform of `d/dX + X ^ (-s) A` by `g` on the punctured
disc has symbol `X ^ (-s) ψ`. -/
theorem HasOperSymbol.relativeLaurentSeriesDerivation_pointGauge {s : ℕ}
    {g : WithConv (H →ₐ[k] R⟦X⟧)} {ψ : b.support → R⟦X⟧}
    (h : HasOperSymbol e (((X : R⟦X⟧) ^ s • d⁄dX.restrictScalars k :
      Derivation k R⟦X⟧ R⟦X⟧).pointGauge g A) ψ) :
    HasOperSymbol e ((relativeLaurentSeriesDerivation k R).pointGauge
      (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) g)
      (HahnSeries.single (-s : ℤ) (1 : R) •
        Derivation.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) A))
      fun i ↦ HahnSeries.single (-s : ℤ) (1 : R) * HahnSeries.ofPowerSeriesAlg ℤ k (ψ i) := by
  rw [relativeLaurentSeriesDerivation_pointGauge_single_smul_mapValue]
  simpa only [Pi.smul_def, smul_eq_mul, Function.comp_apply] using
    (h.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k)).smul (HahnSeries.single (-s : ℤ) (1 : R))

/-- **Leading coefficient `f`.** Let `(2ρ^∨, e₀, f)` be an `sl₂` triple in the Lie algebra of `G`,
where `f = ∑ᵢ fᵢ`. A connection `d/dX + X ^ (-s) A` on the punctured disc with leading
coefficient `A(0) = f` is carried by some `g` in the congruence subgroup `K_1` to an oper whose
symbol is `X ^ (-s)` at every simple root. The order `s` of the pole is arbitrary. -/
theorem _root_.IsSl2Triple.exists_mem_congruenceSubgroup_hasOperSymbol_pointGauge {e₀ : 𝔤}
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
    exact ⟨g, hg, by simpa only [Pi.one_apply, map_one, mul_one] using
      h.relativeLaurentSeriesDerivation_pointGauge⟩
  obtain ⟨g, hg, h⟩ := t.exists_mem_congruenceSubgroup_pointGauge_sub_mem_ker_ad_e (A := A)
    (X_dvd_X_pow_smul_derivative_X hs)
    (by rw [hA, negSimpleTangent_apply, tmul_sum]; simp only [Pi.one_apply])
  have h' := t.hasOperSymbol_one_of_sub_mem_ker_ad_e h
  exact ⟨g, hg, by simpa only [Pi.one_apply, map_one, mul_one] using
    h'.relativeLaurentSeriesDerivation_pointGauge⟩

/-- **Leading coefficients conjugate to `f`.** Let `(2ρ^∨, e₀, f)` be an `sl₂` triple in the Lie
algebra `𝔤` of `G`, where `f = ∑ᵢ fᵢ`. If the leading coefficient of a connection
`d/dX + X ^ (-s) A` on the punctured disc is `A(0) = 1 ⊗ x` with `x` in the `G(k)`-orbit of `f`,
then some positive loop `g` carries the connection to an oper whose symbol is `X ^ (-s)` at every
simple root. The order `s` of the pole is arbitrary. -/
theorem _root_.IsSl2Triple.exists_hasOperSymbol_pointGauge_of_mk_eq_mk {e₀ : 𝔤}
    (t : IsSl2Triple ((cotangentDualLieEquiv (R := k) (H := H)).symm
      (derivationComp (B := k) (π.cocharacter (P.twoWeylCocharacter b))
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))
      e₀ (∑ i, (e i 1 : 𝔤)))
    {x : 𝔤} (hx : (Comodule.VectorOrbit.mk x : Comodule.VectorOrbit k H 𝔤) =
      Comodule.VectorOrbit.mk (∑ i, (e i 1 : 𝔤))) (s : ℕ)
    (hA : mapValue (constantCoeffAlgHom k) A = tangentScalarExtensionEquiv ((1 : R) ⊗ₜ[k] x)) :
    ∃ g : WithConv (H →ₐ[k] R⟦X⟧),
      HasOperSymbol e ((relativeLaurentSeriesDerivation k R).pointGauge
        (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) g)
        (HahnSeries.single (-s : ℤ) (1 : R) • mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) A))
        fun _ ↦ HahnSeries.single (-s : ℤ) (1 : R) := by
  let : Algebra ℚ R := ((algebraMap k R).comp (algebraMap ℚ k)).toAlgebra
  obtain ⟨g, h⟩ : ∃ g : WithConv (H →ₐ[k] R⟦X⟧),
      HasOperSymbol e (((X : R⟦X⟧) ^ s • d⁄dX.restrictScalars k :
        Derivation k R⟦X⟧ R⟦X⟧).pointGauge g A) 1 := by
    rcases eq_or_ne s 0 with rfl | hs
    · obtain ⟨g, -, h⟩ :=
        exists_mem_congruenceSubgroup_hasOperSymbol_pointGauge_zero (e := e) (A := A)
      exact ⟨g, h⟩
    · obtain ⟨g, h⟩ := t.exists_pointGauge_sub_mem_ker_ad_e_of_mk_eq_mk
        (X_dvd_X_pow_smul_derivative_X hs) hx hA
      exact ⟨g, t.hasOperSymbol_one_of_sub_mem_ker_ad_e h⟩
  exact ⟨g, by simpa only [Pi.one_apply, map_one, mul_one] using
    h.relativeLaurentSeriesDerivation_pointGauge⟩

/-- **Connections with leading coefficient conjugate to `f` are opers.** In the situation of
`IsSl2Triple.exists_hasOperSymbol_pointGauge_of_mk_eq_mk`, a connection `d/dX + X ^ (-s) A` with
leading coefficient `A(0) = 1 ⊗ x`, for `x` in the `G(k)`-orbit of `f`, is carried to an oper by
some positive loop `g`. -/
theorem _root_.IsSl2Triple.exists_isOper_pointGauge_of_mk_eq_mk {e₀ : 𝔤}
    (t : IsSl2Triple ((cotangentDualLieEquiv (R := k) (H := H)).symm
      (derivationComp (B := k) (π.cocharacter (P.twoWeylCocharacter b))
        ((MultiplicativeGroup.tangentLinearEquiv (R := k) (B := k)).symm 1)))
      e₀ (∑ i, (e i 1 : 𝔤)))
    {x : 𝔤} (hx : (Comodule.VectorOrbit.mk x : Comodule.VectorOrbit k H 𝔤) =
      Comodule.VectorOrbit.mk (∑ i, (e i 1 : 𝔤))) (s : ℕ)
    (hA : mapValue (constantCoeffAlgHom k) A = tangentScalarExtensionEquiv ((1 : R) ⊗ₜ[k] x)) :
    ∃ g : WithConv (H →ₐ[k] R⟦X⟧),
      IsOper e ((relativeLaurentSeriesDerivation k R).pointGauge
        (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) g)
        (HahnSeries.single (-s : ℤ) (1 : R) • mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) A)) := by
  obtain ⟨g, h⟩ := t.exists_hasOperSymbol_pointGauge_of_mk_eq_mk hx s hA
  refine ⟨g, h.isOper_iff.2 fun _ ↦ IsUnit.of_mul_eq_one (HahnSeries.single (s : ℤ) (1 : R)) ?_⟩
  simp

end Finite

variable [IsAlgClosed k] [Algebra.FiniteType k H]
  [IsKilling k (Module.Dual k (Bialgebra.CotangentSpace k H))]
  {e : ∀ i : b.support,
    k ≃ₗ[k] Derivation.adjointWeightSpace π (Multiplicative.ofAdd (-(P.root i)))}

/-- **Regular nilpotent leading coefficient.** Let `G` be of finite type over an algebraically
closed field of characteristic zero, with nondegenerate Killing form on its Lie algebra, and let
`(2ρ^∨, e₀, f)` be an `sl₂` triple in the Lie algebra, where `f = ∑ᵢ fᵢ` is regular. If the leading
coefficient of a connection `d/dX + X ^ (-s) A` on the punctured disc is `A(0) = 1 ⊗ x` with `x` in
the Lie algebra of `G` regular nilpotent, then some positive loop `g` carries the connection to an
oper whose symbol is `X ^ (-s)` at every simple root. The order `s` of the pole is arbitrary. -/
theorem _root_.IsSl2Triple.exists_hasOperSymbol_pointGauge_of_isCentralizerRegular {e₀ : 𝔤}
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
  -- `ad` is by definition the action of `𝔤` on itself.
  have hfn : IsNilpotent (ad k 𝔤 (∑ i, (e i 1 : 𝔤))) := t.isNilpotent_toEnd_f (M := 𝔤)
  exact t.exists_hasOperSymbol_pointGauge_of_mk_eq_mk
    (Comodule.VectorOrbit.mk_eq_mk_of_isCentralizerRegular hx hfn hxr hf) s hA

/-- **Connections with regular nilpotent leading coefficient are opers.** In the situation of
`IsSl2Triple.exists_hasOperSymbol_pointGauge_of_isCentralizerRegular`, a connection
`d/dX + X ^ (-s) A` with leading coefficient `A(0) = 1 ⊗ x`, for a regular nilpotent element `x` of
the Lie algebra of `G`, is carried to an oper by some positive loop `g`. -/
theorem _root_.IsSl2Triple.exists_isOper_pointGauge_of_isCentralizerRegular {e₀ : 𝔤}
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
  -- `ad` is by definition the action of `𝔤` on itself.
  have hfn : IsNilpotent (ad k 𝔤 (∑ i, (e i 1 : 𝔤))) := t.isNilpotent_toEnd_f (M := 𝔤)
  exact t.exists_isOper_pointGauge_of_mk_eq_mk
    (Comodule.VectorOrbit.mk_eq_mk_of_isCentralizerRegular hx hfn hxr hf) s hA

end Derivation
