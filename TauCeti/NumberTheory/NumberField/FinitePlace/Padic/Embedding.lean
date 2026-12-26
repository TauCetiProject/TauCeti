/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import TauCeti.NumberTheory.NumberField.LocalGlobal.FinitePadicExtension
public import TauCeti.NumberTheory.NumberField.PlacesOver.Relative
public import TauCeti.NumberTheory.Padics.AbsoluteValue

import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.NumberTheory.NumberField.Embeddings
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Global.Places.Rat
import TauCeti.NumberTheory.NumberField.PlacesOver.FinitePlace
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Embeddings of a number field into a `p`-adic normed field

Let `E` be a number field, `p` a prime and `F` a normed field (or normed division ring) which is a
normed algebra over `ℚ_[p]`, not necessarily complete, such as `ℂ_[p]` or an algebraic closure of
`ℚ_[p]`. The norm of `F` is then ultrametric (Mathlib's `IsUltrametricDist.of_normedAlgebra`), and
a ring homomorphism `σ : E →+* F` is read at a finite place of `E`:

* the absolute value `x ↦ ‖σ x‖` lies over the `p`-adic absolute value of `ℚ`
  (`RingHom.place_liesOver_padic`), that is over the finite place of `ℚ` at `p`, and the prime
  `σ.padicPrime p` of `𝓞 E` is the prime `NumberField.primeOfLiesOver` attached to it: the
  integers `x` of `E` with `‖σ x‖ < 1`. It lies over `p`;
* the absolute value `x ↦ ‖σ x‖` is the finite place of that prime normalised on `ℚ`: its power by
  the local degree `e f` of the prime over `p` is the finite place;
* `σ` extends to a continuous ring homomorphism `σ.adicCompletionExtension p` from the completion
  `E_v` of `E` at that prime to `F`, with values in the `ℚ_[p]`-subalgebra `ℚ_[p](σ E)` generated
  by the image of `σ`. Its norm is the local-degree root of the norm of `E_v`, so it compares
  norms as the valuation `Valued.v` of `E_v` does. This valuation is multiplicative, with values
  in `ℤᵐ⁰`, and increases with the norm: `‖σ_v x‖ ≤ ‖σ_v y‖` exactly when `Valued.v x ≤ Valued.v y`,
  `‖σ_v x‖ ≤ 1` exactly when `x` is integral, and `‖σ_v x‖ = ‖σ_v y‖` exactly when
  `Valued.v x = Valued.v y`.

The extension of `σ` to the finite adeles, which reads the component of a finite adele at the
prime of `σ`, is in `TauCeti.NumberTheory.NumberField.Global.Adeles.PadicEmbedding`. For
`F = ℚ_[p]`, the prime of `σ` is the kernel of the reduction modulo `p` of `σ` on `𝓞 E`, and it
has residue degree one (`RingHom.inertiaDeg_padicPrime`).

The extension to `E_v` exists although `F` need not be complete: `ℚ_[p](σ E)` is finite
dimensional over the complete field `ℚ_[p]` (`RingHom.finiteDimensional_adjoin_range`), hence
complete, and `σ` is continuous for the `v`-adic topology because its norm is a power of the
`v`-adic absolute value.

## Main definitions

* `RingHom.padicPrime`: the prime of `𝓞 E` induced by `σ`.
* `RingHom.adicCompletionExtension`: the continuous extension `E_v →+* F` of `σ`.
* `RingHom.adicCompletionAlgHom`: the same extension as a homomorphism of `ℚ_p`-algebras, for the
  `ℚ_p`-algebra structure `IsDedekindDomain.HeightOneSpectrum.finitePadicExtensionOfLiesOver` on
  `E_v`.

## Main results

* `RingHom.mem_padicPrime_iff`, `RingHom.natCast_p_mem_padicPrime`, `RingHom.liesOver_padicPrime`,
  `RingHom.liesOver_span_padicPrime`: the prime of `σ` consists of the integers at which `σ` has
  norm less than `1`; it contains `p` and lies over the prime of `𝓞 ℚ` corresponding to `p` and
  over the ideal `(p)` of `ℤ`.
* `RingHom.place_eq_relativeAbsValue_padicPrime`, `RingHom.norm_pow_localDegree`,
  `RingHom.isEquiv_place_padicPrime`: the absolute value `x ↦ ‖σ x‖` is the local-degree root of
  the finite place of the prime of `σ`, in particular equivalent to it.
* `RingHom.norm_apply_le_norm_apply_iff`: `‖σ x‖ ≤ ‖σ y‖` exactly when the valuation of `x` at
  the prime of `σ` is at most that of `y`.
* `RingHom.continuous_adicCompletionExtension`,
  `RingHom.eq_adicCompletionExtension_of_continuous`: the extension to `E_v` is continuous, and it
  is the only continuous ring homomorphism `E_v →+* F` extending `σ`.
* `RingHom.adicCompletionExtension_mem_adjoin`: its values lie in `ℚ_[p](σ E)`.
* `RingHom.continuous_adicCompletionAlgHom`, `RingHom.adicCompletionAlgHom_algebraMap`: the
  `ℚ_p`-algebra form of the extension is continuous and extends `σ`.
* `RingHom.norm_adicCompletionExtension_pow_localDegree`,
  `RingHom.norm_adicCompletionExtension_le_iff`, `RingHom.norm_adicCompletionExtension_le_one_iff`,
  `RingHom.norm_adicCompletionExtension_eq_iff`: its norm is the local-degree root of the norm of
  `E_v`, so it compares norms as the valuation of `E_v` does.
* `RingHom.asIdeal_padicPrime_comp`, `RingHom.padicPrime_comp_ringEquiv`: the prime of `σ ∘ g`,
  for a field embedding (or isomorphism) `g`, is the contraction of the prime of `σ` along `g`.
* `RingHom.padicPrime_comp_algebraMap`: for number fields `K ⊆ E`, the prime of `σ ∘ (K → E)`
  is the contraction of the prime of `σ`.
* `RingHom.liesOver_padicPrime_comp_algebraMap`: for number fields `K ⊆ L` in `Ω` and
  `σ : Ω →+* F`, the prime of `L` induced by `σ` lies over the prime of `K` induced by `σ`.
* `RingHom.adicCompletionAlgHom_adicCompletionExtension`: the extension of `σ` to the completion
  `L_u`, restricted to `K_v` along `K_v → L_u`, is the extension of `σ` to `K_v`.

## References

* J. Neukirch, *Algebraic Number Theory*, Springer, 1999, Chapter II.
* J.-P. Serre, *Local Fields*, Springer, 1979, Chapter II.
* `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/ClassField/Places/ValuationSubrings.lean` (declarations `New.placeOfEmb` and
  `New.exists_placeOfEmb_extension`); Apache 2.0, Copyright 2026 Anthropic, PBC. The construction
  follows the method of that formalization: the embedding is uniformly continuous for the prime it
  induces and extends to the completion, with values in a field finite over `ℚ_[p]`.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField

namespace RingHom

variable {E : Type*} [Field E] [NumberField E] {F : Type*} [NormedDivisionRing F] (σ : E →+* F)
  (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]

/-! ### The prime of an embedding -/

/-- The prime of `𝓞 E` induced by an embedding `σ` of `E` into a normed division ring (such as a
normed field) over `ℚ_[p]`: the prime `NumberField.primeOfLiesOver` attached to the absolute value
`x ↦ ‖σ x‖`, which lies over the finite place of `ℚ` at `p`. It consists of the integers `x` with
`‖σ x‖ < 1` (`RingHom.mem_padicPrime_iff`), and `x ↦ ‖σ x‖` is the local-degree root of its finite
place (`RingHom.place_eq_relativeAbsValue_padicPrime`). -/
noncomputable def padicPrime : HeightOneSpectrum (𝓞 E) :=
  haveI := (place σ).liesOver_finitePlace_mk_primesEquiv_symm p
  primeOfLiesOver ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩) (place σ)

/-- The prime of `σ` lies over the prime of `𝓞 ℚ` corresponding to `p`. -/
instance liesOver_padicPrime : (σ.padicPrime p).asIdeal.LiesOver
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, Fact.out⟩).asIdeal := by
  have := (place σ).liesOver_finitePlace_mk_primesEquiv_symm p
  rw [padicPrime]
  infer_instance

/-- **The prime of a `p`-adic embedding.** An integer `x` of `E` lies in the prime of `σ` exactly
when `‖σ x‖ < 1`. -/
@[simp]
theorem mem_padicPrime_iff {x : 𝓞 E} : x ∈ (σ.padicPrime p).asIdeal ↔ ‖σ x‖ < 1 := by
  have := (place σ).liesOver_finitePlace_mk_primesEquiv_symm p
  rw [padicPrime, mem_primeOfLiesOver, place_apply]

/-- The prime of `σ` contains `p`. -/
theorem natCast_p_mem_padicPrime : (p : 𝓞 E) ∈ (σ.padicPrime p).asIdeal := by
  rw [mem_padicPrime_iff, RingOfIntegers.coe_eq_algebraMap, map_natCast, map_natCast,
    TauCeti.norm_natCast_p]
  exact inv_lt_one_of_one_lt₀ (mod_cast (Fact.out : p.Prime).one_lt)

/-- The prime of `σ` lies above the ideal `(p)` of `ℤ`. -/
instance liesOver_span_padicPrime : (σ.padicPrime p).asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
  (TauCeti.NumberField.liesOver_span_natCast_iff Ideal.IsPrime.ne_top').mpr
    (σ.natCast_p_mem_padicPrime p)

/-- **The absolute value of a `p`-adic embedding.** The absolute value `x ↦ ‖σ x‖` is the finite
place of the prime of `σ`, normalised on `ℚ`: its local-degree root over `ℚ`. -/
theorem place_eq_relativeAbsValue_padicPrime :
    place σ = (FinitePlace.mk (σ.padicPrime p)).relativeAbsValue ℚ := by
  have := (place σ).liesOver_finitePlace_mk_primesEquiv_symm p
  rw [padicPrime, relativeAbsValue_primeOfLiesOver]

/-- The local-degree power of `‖σ x‖` is the value at `x` of the finite place of the prime of
`σ`. -/
theorem norm_pow_localDegree (x : E) :
    ‖σ x‖ ^ (FinitePlace.mk (σ.padicPrime p)).localDegree ℚ =
      FinitePlace.mk (σ.padicPrime p) x := by
  rw [← place_apply, σ.place_eq_relativeAbsValue_padicPrime p,
    FinitePlace.relativeAbsValue_pow_localDegree]

/-- The absolute value `x ↦ ‖σ x‖` is equivalent to the finite place of the prime of `σ`. -/
theorem isEquiv_place_padicPrime : (place σ).IsEquiv (FinitePlace.mk (σ.padicPrime p)).val := by
  have := (place σ).liesOver_finitePlace_mk_primesEquiv_symm p
  rw [padicPrime]
  exact isEquiv_primeOfLiesOver.symm

/-! ### The extension to the completion -/

/-- `σ`, read on `E` with the `v`-adic uniform structure of its prime and with values in
`ℚ_[p](σ E)`. -/
private noncomputable def withValAdjoin :
    WithVal ((σ.padicPrime p).valuation E) →+* Algebra.adjoin ℚ_[p] (Set.range σ) :=
  (σ.codRestrict (Algebra.adjoin ℚ_[p] (Set.range σ)) fun x ↦
    Algebra.subset_adjoin (Set.mem_range_self x)).comp (WithVal.equiv _).toRingHom

private theorem coe_withValAdjoin (x : WithVal ((σ.padicPrime p).valuation E)) :
    (withValAdjoin σ p x : F) = σ x.ofVal := by
  simp [withValAdjoin]

private theorem continuous_withValAdjoin : Continuous (withValAdjoin σ p) := by
  set v := σ.padicPrime p
  set n := (FinitePlace.mk v).localDegree ℚ
  have hn : n ≠ 0 := (FinitePlace.localDegree_pos _).ne'
  -- the diagonal map `E → E_v`, read on `WithVal`: the coercion into the completion of `WithVal`,
  -- then into `E_v`
  let ι : WithVal (v.valuation E) → v.adicCompletion E :=
    adicCompletion.ofCompletion ∘ ((↑) : WithVal (v.valuation E) → (v.valuation E).Completion)
  have hι : Continuous ι :=
    (adicCompletion.continuous_ofCompletion E v).comp (UniformSpace.Completion.continuous_coe _)
  have hιx (x : WithVal (v.valuation E)) : ι x = algebraMap E (v.adicCompletion E) x.ofVal := by
    simp [ι, algebraMap_adicCompletion]
  -- the norm of `σ x` is the `n`-th root of the norm of `x` in `E_v`
  have hnorm (x : WithVal (v.valuation E)) : ‖σ x.ofVal‖ = ‖ι x‖ ^ (n : ℝ)⁻¹ := by
    rw [hιx, FinitePlace.norm_algebraMap_adicCompletion, ← σ.norm_pow_localDegree p,
      Real.pow_rpow_inv_natCast (norm_nonneg _) hn]
  refine continuous_induced_rng.mpr ?_
  -- an additive map, continuous at `0`
  let g : WithVal (v.valuation E) →+ F :=
    σ.toAddMonoidHom.comp (WithVal.equiv (v.valuation E)).toAddMonoidHom
  have hg : Subtype.val ∘ withValAdjoin σ p = g := funext (coe_withValAdjoin σ p)
  rw [hg]
  refine continuous_of_continuousAt_zero g ?_
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  have hι0 : ι 0 = 0 := by simp [hιx]
  have h := ((continuous_norm.comp hι).rpow_const (p := (n : ℝ)⁻¹)
    fun _ ↦ Or.inr (by positivity)).tendsto 0
  rw [Function.comp_apply, hι0, norm_zero,
    Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hn))] at h
  simpa [g, hnorm] using h

/-- **The extension of a `p`-adic embedding to the completion.** The continuous ring homomorphism
`E_v →+* F` extending `σ`, where `E_v` is the completion of `E` at the prime of `σ`
(`RingHom.adicCompletionExtension_coe`, `RingHom.continuous_adicCompletionExtension`). Its
values lie in the subalgebra `ℚ_[p](σ E)` generated by the image of `σ`, which is complete even
when `F` is not. -/
noncomputable def adicCompletionExtension : (σ.padicPrime p).adicCompletion E →+* F :=
  -- `ℚ_[p](σ E)` is complete, being finite dimensional over `ℚ_[p]`
  haveI := σ.finiteDimensional_adjoin_range (L := ℚ_[p])
  haveI := FiniteDimensional.completeSpace ℚ_[p] (Algebra.adjoin ℚ_[p] (Set.range σ))
  (Algebra.adjoin ℚ_[p] (Set.range σ)).val.toRingHom.comp <|
    (UniformSpace.Completion.extensionHom _ (continuous_withValAdjoin σ p)).comp
      (adicCompletion.equiv E (σ.padicPrime p)).toRingHom

/-- The extension of `σ` to `E_v` is the continuous extension of `withValAdjoin σ p` to the
completion, applied to the underlying element of the completion. -/
private theorem adicCompletionExtension_apply (x : (σ.padicPrime p).adicCompletion E) :
    σ.adicCompletionExtension p x =
      Subtype.val (UniformSpace.Completion.extension (⇑(withValAdjoin σ p)) x.toCompletion) :=
  -- Mathlib's `UniformSpace.Completion.extensionHom` is `UniformSpace.Completion.extension` as a
  -- ring homomorphism, and `adicCompletion.equiv` is `adicCompletion.toCompletion`
  rfl

/-- The values of the extension of `σ` to the completion lie in the subalgebra `ℚ_[p](σ E)`
generated by the image of `σ`. -/
theorem adicCompletionExtension_mem_adjoin (x : (σ.padicPrime p).adicCompletion E) :
    σ.adicCompletionExtension p x ∈ Algebra.adjoin ℚ_[p] (Set.range σ) := by
  rw [adicCompletionExtension_apply]
  exact Subtype.property _

/-- The extension of `σ` to the completion extends `σ`. -/
@[simp]
theorem adicCompletionExtension_coe (x : E) :
    σ.adicCompletionExtension p (x : (σ.padicPrime p).adicCompletion E) = σ x := by
  rw [adicCompletionExtension_apply, adicCompletion.coe_toCompletion,
    UniformSpace.Completion.extension_coe
      (uniformContinuous_addMonoidHom_of_continuous (continuous_withValAdjoin σ p)),
    coe_withValAdjoin, WithVal.ofVal_toVal]

/-- The extension of `σ` to the completion is continuous. -/
theorem continuous_adicCompletionExtension : Continuous (σ.adicCompletionExtension p) := by
  -- `ℚ_[p](σ E)` is complete, being finite dimensional over `ℚ_[p]`
  have := σ.finiteDimensional_adjoin_range (L := ℚ_[p])
  have := FiniteDimensional.completeSpace ℚ_[p] (Algebra.adjoin ℚ_[p] (Set.range σ))
  exact (continuous_subtypeVal.comp <| UniformSpace.Completion.continuous_extension.comp <|
    adicCompletion.continuous_toCompletion E _).congr
      fun x ↦ (adicCompletionExtension_apply σ p x).symm

section AlgHom

attribute [local instance] IsDedekindDomain.HeightOneSpectrum.finitePadicExtensionOfLiesOver

/-- **The extension of a `p`-adic embedding to the completion, over `ℚ_p`.** The extension
`RingHom.adicCompletionExtension` of `σ` to the completion `E_v` at the prime of `σ`, as a
homomorphism of `ℚ_p`-algebras. -/
noncomputable def adicCompletionAlgHom : (σ.padicPrime p).adicCompletion E →ₐ[ℚ_[p]] F where
  toRingHom := σ.adicCompletionExtension p
  commutes' r := DFunLike.congr_fun (RingHom.ext_padic_of_continuous
    ((σ.adicCompletionExtension p).comp (algebraMap ℚ_[p] ((σ.padicPrime p).adicCompletion E)))
    (algebraMap ℚ_[p] F) ((σ.continuous_adicCompletionExtension p).comp
      (continuous_algebraMap ℚ_[p] _)) (continuous_algebraMap ℚ_[p] _)) r

/-- `σ.adicCompletionAlgHom p` is the extension `σ.adicCompletionExtension p`. -/
theorem coe_adicCompletionAlgHom : ⇑(σ.adicCompletionAlgHom p) = σ.adicCompletionExtension p := by
  unfold adicCompletionAlgHom
  rfl

/-- `σ.adicCompletionAlgHom p` is continuous. -/
theorem continuous_adicCompletionAlgHom : Continuous (σ.adicCompletionAlgHom p) :=
  σ.continuous_adicCompletionExtension p

/-- `σ.adicCompletionAlgHom p` extends `σ`. -/
@[simp]
theorem adicCompletionAlgHom_algebraMap (x : E) :
    σ.adicCompletionAlgHom p (algebraMap E ((σ.padicPrime p).adicCompletion E) x) = σ x := by
  rw [coe_adicCompletionAlgHom, HeightOneSpectrum.algebraMap_adicCompletion]
  exact σ.adicCompletionExtension_coe p x

end AlgHom

/-- The extension of `σ` to the completion is the only continuous ring homomorphism `E_v →+* F`
extending `σ`. -/
theorem eq_adicCompletionExtension_of_continuous {f : (σ.padicPrime p).adicCompletion E →+* F}
    (hf : Continuous f)
    (hσ : ∀ x : E, f (x : (σ.padicPrime p).adicCompletion E) = σ x) :
    f = σ.adicCompletionExtension p :=
  DFunLike.coe_injective <|
    (HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 E) E (σ.padicPrime p)).equalizer hf
      (σ.continuous_adicCompletionExtension p)
      (funext fun x ↦ by simp [algebraMap_adicCompletion, hσ])

/-- The local-degree power of the norm of the extension of `σ` to the completion `E_v` is the norm
of `E_v`. -/
theorem norm_adicCompletionExtension_pow_localDegree (x : (σ.padicPrime p).adicCompletion E) :
    ‖σ.adicCompletionExtension p x‖ ^ (FinitePlace.mk (σ.padicPrime p)).localDegree ℚ = ‖x‖ := by
  induction x using
    (HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 E) E (σ.padicPrime p)).induction_on with
  | hp =>
    exact isClosed_eq
      ((continuous_norm.comp (σ.continuous_adicCompletionExtension p)).pow _) continuous_norm
  | ih x =>
    -- `algebraMap E E_v x` is the coercion of `x` (`algebraMap_adicCompletion`)
    rw [FinitePlace.norm_algebraMap_adicCompletion, ← σ.norm_pow_localDegree p,
      algebraMap_adicCompletion, Function.comp_apply, Algebra.algebraMap_self_apply,
      adicCompletionExtension_coe]

/-- **The extension to the completion compares norms as the valuation does.**
`‖σ_v x‖ ≤ ‖σ_v y‖` exactly when `Valued.v x ≤ Valued.v y`, for the multiplicative valuation
`Valued.v` of `E_v`, with values in `ℤᵐ⁰`. -/
@[simp]
theorem norm_adicCompletionExtension_le_iff (x y : (σ.padicPrime p).adicCompletion E) :
    ‖σ.adicCompletionExtension p x‖ ≤ ‖σ.adicCompletionExtension p y‖ ↔
      Valued.v x ≤ Valued.v y := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _)
      (FinitePlace.localDegree_pos (K := ℚ) (FinitePlace.mk (σ.padicPrime p))).ne',
    norm_adicCompletionExtension_pow_localDegree, norm_adicCompletionExtension_pow_localDegree]
  exact Valued.toNormedField.norm_le_iff

/-- The extension of `σ` to the completion has norm at most `1` exactly on the integers of
`E_v`. -/
@[simp]
theorem norm_adicCompletionExtension_le_one_iff (x : (σ.padicPrime p).adicCompletion E) :
    ‖σ.adicCompletionExtension p x‖ ≤ 1 ↔ x ∈ (σ.padicPrime p).adicCompletionIntegers E := by
  simpa [mem_adicCompletionIntegers] using σ.norm_adicCompletionExtension_le_iff p x 1

/-- Two elements of `E_v` have images of equal norm under the extension of `σ` exactly when they
have equal valuations. -/
@[simp]
theorem norm_adicCompletionExtension_eq_iff (x y : (σ.padicPrime p).adicCompletion E) :
    ‖σ.adicCompletionExtension p x‖ = ‖σ.adicCompletionExtension p y‖ ↔
      Valued.v x = Valued.v y := by
  simp only [le_antisymm_iff, norm_adicCompletionExtension_le_iff]

/-- **The valuation of `σ` is that of its prime.** `‖σ x‖ ≤ ‖σ y‖` exactly when the valuation of
`x` at the prime of `σ` is at most that of `y`. -/
theorem norm_apply_le_norm_apply_iff (x y : E) :
    ‖σ x‖ ≤ ‖σ y‖ ↔ (σ.padicPrime p).valuation E x ≤ (σ.padicPrime p).valuation E y := by
  simpa [valuedAdicCompletion_eq_valuation'] using
    σ.norm_adicCompletionExtension_le_iff p (x : (σ.padicPrime p).adicCompletion E) y

/-! ### Primes of embeddings along field embeddings -/

/-- **The prime of an embedding restricted along a field embedding.** For a ring homomorphism
`g : E' →+* E` of number fields, the prime of `σ ∘ g` is the contraction of the prime of `σ` along
`g` on rings of integers: `x ∈ v_{σ ∘ g}` exactly when `g x ∈ v_σ`. -/
theorem asIdeal_padicPrime_comp {E' : Type*} [Field E'] [NumberField E'] (g : E' →+* E) :
    ((σ.comp g).padicPrime p).asIdeal =
      (σ.padicPrime p).asIdeal.comap (RingOfIntegers.mapRingHom g) := by
  refine Ideal.ext fun x ↦ ?_
  simp only [Ideal.mem_comap, mem_padicPrime_iff, RingOfIntegers.mapRingHom_apply,
    RingHom.comp_apply]

/-- **The prime of an embedding precomposed with a field isomorphism.** For a ring isomorphism
`g : E' ≃+* E`, the prime of `σ ∘ g` is the pullback of the prime of `σ` along `g`; this is
`asIdeal_padicPrime_comp` for `g`, bundled as an equivalence of height one primes. -/
theorem padicPrime_comp_ringEquiv {E' : Type*} [Field E'] [NumberField E'] (g : E' ≃+* E) :
    (σ.comp (g : E' →+* E)).padicPrime p =
      (equivOfRingEquiv (RingOfIntegers.mapRingEquiv g)).symm (σ.padicPrime p) := by
  refine HeightOneSpectrum.ext ?_
  rw [HeightOneSpectrum.asIdeal_equivOfRingEquiv_symm, σ.asIdeal_padicPrime_comp p (g : E' →+* E)]
  rw [← RingOfIntegers.mapRingEquiv_toRingHom]

/-- **The prime of an embedding restricted to a subfield.** For number fields `K ⊆ E`, the prime
of `σ ∘ (K → E)` is the contraction to `𝓞 K` of the prime of `σ`. -/
@[simp]
theorem padicPrime_comp_algebraMap {K : Type*} [Field K] [NumberField K] [Algebra K E] :
    (σ.comp (algebraMap K E)).padicPrime p = (σ.padicPrime p).under (𝓞 K) :=
  -- the map `𝓞 K → 𝓞 E` induced by `algebraMap K E` is the algebra map of rings of integers
  HeightOneSpectrum.ext (σ.asIdeal_padicPrime_comp p (algebraMap K E))

section Tower

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {Ω : Type*} [Semiring Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω] (σ : Ω →+* F)

/-- For number fields `K ⊆ L` in `Ω` and `σ : Ω →+* F`, the prime of `L` induced by `σ` lies over
the prime of `K` induced by `σ`. -/
instance liesOver_padicPrime_comp_algebraMap :
    ((σ.comp (algebraMap L Ω)).padicPrime p).asIdeal.LiesOver
      ((σ.comp (algebraMap K Ω)).padicPrime p).asIdeal := by
  rw [IsScalarTower.algebraMap_eq K L Ω, ← RingHom.comp_assoc]
  exact ⟨(σ.comp (algebraMap L Ω)).asIdeal_padicPrime_comp p (algebraMap K L)⟩

attribute [local instance] IsDedekindDomain.HeightOneSpectrum.finitePadicExtensionOfLiesOver

/-- The extension of `σ` to the completion `L_u`, restricted to `K_v` along the extension of
completions `K_v → L_u`, is the extension of `σ` to `K_v`. -/
@[simp]
theorem adicCompletionAlgHom_adicCompletionExtension
    (x : ((σ.comp (algebraMap K Ω)).padicPrime p).adicCompletion K) :
    (σ.comp (algebraMap L Ω)).adicCompletionAlgHom p
        (HeightOneSpectrum.adicCompletionExtension K L _ _ x) =
      (σ.comp (algebraMap K Ω)).adicCompletionAlgHom p x := by
  have h := (σ.comp (algebraMap K Ω)).eq_adicCompletionExtension_of_continuous p
    (f := ((σ.comp (algebraMap L Ω)).adicCompletionAlgHom p :
      ((σ.comp (algebraMap L Ω)).padicPrime p).adicCompletion L →+* F).comp
        (HeightOneSpectrum.adicCompletionExtension K L _ _))
    (((σ.comp (algebraMap L Ω)).continuous_adicCompletionAlgHom p).comp
      (HeightOneSpectrum.continuous_adicCompletionExtension K L _ _))
    fun x ↦ by
      rw [RingHom.comp_apply, HeightOneSpectrum.adicCompletionExtension_coe]
      exact ((σ.comp (algebraMap L Ω)).adicCompletionAlgHom_algebraMap p _).trans
        (congrArg σ (IsScalarTower.algebraMap_apply K L Ω x).symm)
  exact (DFunLike.congr_fun h x).trans (by rw [RingHom.coe_adicCompletionAlgHom])

end Tower

end RingHom
