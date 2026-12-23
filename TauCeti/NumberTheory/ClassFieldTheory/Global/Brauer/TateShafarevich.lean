/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import TauCeti.FieldTheory.GaloisCohomology.Coefficients
public import TauCeti.FieldTheory.GaloisCohomology.TateShafarevich
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.BaseChange
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula

/-!
# Vanishing of `Sha²(K, μₙ)` for a number field

Let `K` be a number field and `n ≥ 1`. A class in `H²(G_K, μₙ)` whose localizations at all finite
and all infinite places vanish is zero. Indeed `H²(G_K, μₙ)` embeds into `Br K` (`h2MuToBr`), this
embedding commutes with localization (`brBaseChange_h2MuToBr_galRepOfModuleH2Equiv`), and a Brauer
class that vanishes at all places is zero (`brLocalization_injective`).

The kernels are Mathlib's `ContinuousCohomology.tateShafarevich`, for the family of the completions
`K_v` at the finite places and for the family of the completions `K_w` at the infinite places. Their
intersection is `Sha²(K, -)`, the kernel over all places.

If `K` contains a primitive `n`th root of unity, then `ℤ/n` with trivial action is isomorphic to
`μₙ`, so `Sha²(K, ℤ/n) = 0`. This applies to every number field for `n = 2`. Without the root of
unity the statement for `ℤ/n` can fail for composite `n`; for prime `n` it needs corestriction from
`K(μₙ)` and is not proved here.

## Main results

* `TauCeti.ClassFieldTheory.tateShafarevich_two_inf_eq_bot_of_equiv_kummerCoeff`: `Sha²(K, M) = 0`
  for a discrete `G_K`-module `M` isomorphic to `μₙ`.
* `TauCeti.ClassFieldTheory.tateShafarevich_two_kummerCoeff_inf_eq_bot`: `Sha²(K, μₙ) = 0`.
* `TauCeti.ClassFieldTheory.tateShafarevich_two_zmod_inf_eq_bot`: `Sha²(K, ℤ/n) = 0` if `K` contains
  a primitive `n`th root of unity.
* `TauCeti.ClassFieldTheory.tateShafarevich_two_zmod_two_inf_eq_bot`: `Sha²(K, ℤ/2) = 0`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., §8.6 and (9.1.3).
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.ClassFieldTheory

open ContCohomology
open _root_.ContinuousCohomology (tateShafarevich)

universe u v

/-- Let `M` be a discrete `G_K`-module isomorphic to `μₙ`. The Brauer class of a class of `H²(G_K,
M)` in the Tate–Shafarevich kernel of a family of extensions of `K` is split by each of them. -/
private theorem brBaseChange_h2MuToBr_eq_zero_of_mem_tateShafarevich {K : Type u} [Field K] {n : ℕ}
    {V : Type v} (E : V → Type u) [∀ v, Field (E v)] [∀ v, Algebra K (E v)]
    {M : Type u} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    (e : M ≃+ KummerCoeff K n) (he : ∀ (g : AbsoluteGaloisGroup K) (m : M), e (g • m) = g • e m)
    {x : H2 (AbsoluteGaloisGroup K) M}
    (hx : galRepOfModuleH2Equiv ℤ K M x ∈ tateShafarevich E (galRepOfModule ℤ K M) 2) (v : V) :
    brBaseChange K (E v) (h2MuToBr n K (galRepOfModuleH2Equiv (ZMod n) K (KummerCoeff K n)
      (explicitMap2Equiv (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup K) (KummerCoeff K n)
        (ContinuousMulEquiv.refl _) e continuous_of_discreteTopology
        continuous_of_discreteTopology (fun g m ↦ he g m) x))) = 0 := by
  obtain ⟨τ, hτ⟩ := exists_absoluteGaloisGroupMap_eq_map K (E v)
  have hzero := explicitMap2_eq_zero_of_mem_tateShafarevich E hx v hτ
    ((kummerCoeffBaseChange n τ).comp e.toAddMonoidHom) fun g m ↦
      (congrArg _ (he _ m)).trans (kummerCoeffBaseChange_smul n τ g (e m))
  have hcomp := explicitMap2_comp (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup K)
    (KummerCoeff K n) (ContinuousMulEquiv.refl _).toContinuousMonoidHom e.toAddMonoidHom
    continuous_of_discreteTopology (fun g m ↦ he g m) (AbsoluteGaloisGroup (E v))
    (KummerCoeff (E v) n) (absoluteGaloisGroupMap τ) (kummerCoeffBaseChange n τ)
    continuous_of_discreteTopology (kummerCoeffBaseChange_smul n τ)
  have hequiv := explicitMap2Equiv_apply (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup K)
    (KummerCoeff K n) (ContinuousMulEquiv.refl _) e continuous_of_discreteTopology
    continuous_of_discreteTopology (fun g m ↦ he g m) x
  have hlocal := (congrArg (explicitMap2 (AbsoluteGaloisGroup K) (KummerCoeff K n)
    (AbsoluteGaloisGroup (E v)) (KummerCoeff (E v) n) (absoluteGaloisGroupMap τ)
    (kummerCoeffBaseChange n τ) continuous_of_discreteTopology
    (kummerCoeffBaseChange_smul n τ)) hequiv).trans
      ((DFunLike.congr_fun hcomp x).symm.trans hzero)
  rw [brBaseChange_h2MuToBr_galRepOfModuleH2Equiv n τ, hlocal, map_zero, map_zero]

variable (K : Type) [Field K] [NumberField K] {n : ℕ} [NeZero n]

/-- **`Sha²(K, M) = 0` for a discrete Galois module `M` isomorphic to `μₙ`** over a number field
`K`: a class in `H²(G_K, M)` whose localizations at all finite places and at all infinite places
vanish is zero. -/
theorem tateShafarevich_two_inf_eq_bot_of_equiv_kummerCoeff
    {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (AbsoluteGaloisGroup K) M] [ContinuousSMul (AbsoluteGaloisGroup K) M]
    (e : M ≃+ KummerCoeff K n) (he : ∀ (g : AbsoluteGaloisGroup K) (m : M), e (g • m) = g • e m) :
    tateShafarevich (fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K)
        (galRepOfModule ℤ K M) 2 ⊓
      tateShafarevich (fun w : InfinitePlace K ↦ w.Completion) (galRepOfModule ℤ K M) 2 = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := (galRepOfModuleH2Equiv ℤ K M).surjective x
  -- The Brauer class of `y` vanishes at every place, so it is zero.
  have hbr : h2MuToBr n K (galRepOfModuleH2Equiv (ZMod n) K (KummerCoeff K n)
      (explicitMap2Equiv (AbsoluteGaloisGroup K) M (AbsoluteGaloisGroup K) (KummerCoeff K n)
        (ContinuousMulEquiv.refl _) e continuous_of_discreteTopology
        continuous_of_discreteTopology (fun g m ↦ he g m) y)) = 0 := by
    refine brLocalization_injective K (Eq.trans ?_ (map_zero _).symm)
    refine Prod.ext (DFinsupp.ext fun v ↦ ?_) (funext fun w ↦ ?_)
    · exact (brLocalization_fst_apply K _ v).trans
        (brBaseChange_h2MuToBr_eq_zero_of_mem_tateShafarevich _ e he hx.1 v)
    · exact (brLocalization_snd_apply K _ w).trans
        (brBaseChange_h2MuToBr_eq_zero_of_mem_tateShafarevich _ e he hx.2 w)
  have hn : IsUnit (n : K) := (Nat.cast_ne_zero.2 (NeZero.ne n)).isUnit
  have hy := h2MuToBr_injective n K hn (hbr.trans (map_zero _).symm)
  rw [EmbeddingLike.map_eq_zero_iff, EmbeddingLike.map_eq_zero_iff] at hy
  rw [hy, map_zero]

variable (n) in
/-- **`Sha²(K, μₙ) = 0` for a number field `K`**: a class in `H²(G_K, μₙ)` whose localizations at
all finite places and at all infinite places vanish is zero. -/
theorem tateShafarevich_two_kummerCoeff_inf_eq_bot :
    tateShafarevich (fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K)
        (galRepOfModule ℤ K (KummerCoeff K n)) 2 ⊓
      tateShafarevich (fun w : InfinitePlace K ↦ w.Completion)
        (galRepOfModule ℤ K (KummerCoeff K n)) 2 = ⊥ :=
  tateShafarevich_two_inf_eq_bot_of_equiv_kummerCoeff K (AddEquiv.refl _) fun _ _ ↦ rfl

variable {K} in
/-- **`Sha²(K, ℤ/n) = 0` for a number field `K` that contains a primitive `n`th root of unity**,
with the trivial action of `G_K` on `ℤ/n`: a class in `H²(G_K, ℤ/n)` whose localizations at all
finite places and at all infinite places vanish is zero. -/
theorem tateShafarevich_two_zmod_inf_eq_bot {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    [DistribMulAction (AbsoluteGaloisGroup K) (ZMod n)]
    [ContinuousSMul (AbsoluteGaloisGroup K) (ZMod n)]
    (htriv : ∀ (g : AbsoluteGaloisGroup K) (m : ZMod n), g • m = m) :
    tateShafarevich (fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K)
        (galRepOfModule ℤ K (ZMod n)) 2 ⊓
      tateShafarevich (fun w : InfinitePlace K ↦ w.Completion)
        (galRepOfModule ℤ K (ZMod n)) 2 = ⊥ :=
  have hn : IsUnit (n : K) := (Nat.cast_ne_zero.2 (NeZero.ne n)).isUnit
  tateShafarevich_two_inf_eq_bot_of_equiv_kummerCoeff K (kummerCoeffAddEquivZMod hn).symm
    fun g m ↦ by rw [htriv, smul_kummerCoeff_eq_self hζ]

/-- **`Sha²(K, ℤ/2) = 0` for every number field `K`**, for every action of `G_K` on `ℤ/2`: a
group acts trivially on a group of order two. -/
theorem tateShafarevich_two_zmod_two_inf_eq_bot
    [DistribMulAction (AbsoluteGaloisGroup K) (ZMod 2)]
    [ContinuousSMul (AbsoluteGaloisGroup K) (ZMod 2)] :
    tateShafarevich (fun v : HeightOneSpectrum (𝓞 K) ↦ v.adicCompletion K)
        (galRepOfModule ℤ K (ZMod 2)) 2 ⊓
      tateShafarevich (fun w : InfinitePlace K ↦ w.Completion)
        (galRepOfModule ℤ K (ZMod 2)) 2 = ⊥ :=
  tateShafarevich_two_zmod_inf_eq_bot (IsPrimitiveRoot.neg_one 0 two_ne_zero.symm) fun g m ↦ by
    have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    obtain rfl | rfl := hcases m
    · exact smul_zero g
    · exact (hcases (g • 1)).resolve_left ((smul_ne_zero_iff_ne g).2 one_ne_zero)

end TauCeti.ClassFieldTheory
