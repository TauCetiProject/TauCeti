/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.Coefficients
public import TauCeti.FieldTheory.GaloisCohomology.TateShafarevich
public import TauCeti.NumberTheory.NumberField.Global.Places.Completion
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.BaseChange
import TauCeti.NumberTheory.ClassFieldTheory.Global.Brauer.SumFormula
import TauCeti.RepresentationTheory.Homological.ContCohomology.TateShafarevich

/-!
# Vanishing of `Sha²(K, μₙ)` for a number field

Let `K` be a number field and `n ≥ 1`. A class in `H²(G_K, μₙ)` whose localizations at all finite
and all infinite places vanish is zero. Indeed `H²(G_K, μₙ)` embeds into `Br K` (`h2MuToBr`), this
embedding commutes with localization (`brBaseChange_h2MuToBr_galRepOfModuleH2Equiv`), and a Brauer
class that vanishes at all places is zero (`brLocalization_injective`).

The kernels are Mathlib's `ContinuousCohomology.tateShafarevich`, for the family
`TauCeti.GlobalNumberFields.Place.Completion` of the completions of `K` at all its places, finite
and infinite.

If `K` contains a primitive `n`th root of unity, then `ℤ/n` with trivial action is isomorphic to
`μₙ`, so `Sha²(K, ℤ/n) = 0`. This applies to every number field for `n = 2`. Without the root of
unity the statement for `ℤ/n` can fail for composite `n`; for prime `n` it needs corestriction from
`K(μₙ)` and is not proved here.

## Main results

* `TauCeti.ClassFieldTheory.tateShafarevich_two_eq_bot_of_equiv_kummerCoeff`: `Sha²(K, M) = 0`
  for a discrete `G_K`-module `M` isomorphic to `μₙ`.
* `TauCeti.ClassFieldTheory.tateShafarevich_two_kummerCoeff_eq_bot`: `Sha²(K, μₙ) = 0`.
* `TauCeti.ClassFieldTheory.tateShafarevich_two_zmod_eq_bot`: `Sha²(K, ℤ/n) = 0` if `K` contains
  a primitive `n`th root of unity.
* `TauCeti.ClassFieldTheory.tateShafarevich_two_zmod_two_eq_bot`: `Sha²(K, ℤ/2) = 0`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., §8.6 and (9.1.3).
-/

public section

open CategoryTheory IsDedekindDomain NumberField

namespace TauCeti.ClassFieldTheory

open ContCohomology
open _root_.ContinuousCohomology (tateShafarevich)

universe u v

/-- Let `y` be a class of `H²(Gal(Kˢ/K), μₙ)` whose image in `H²(G_K, μₙ)` restricts to zero
over an extension `L` of `K`. Then `L` splits the Brauer class of `y`. -/
private theorem brBaseChange_h2MuToBr_eq_zero_of_resMap_eq_zero {K L : Type u} [Field K] [Field L]
    [Algebra K L] {n : ℕ} {y : H2 (AbsoluteGaloisGroup K) (KummerCoeff K n)}
    (hy : (_root_.ContinuousCohomology.resMap (Field.absoluteGaloisGroup.map (algebraMap K L))
      (𝟙 _) 2).hom (galRepOfModuleH2Equiv ℤ K (KummerCoeff K n) y) = 0) :
    brBaseChange K L (h2MuToBr n K (galRepOfModuleH2Equiv (ZMod n) K (KummerCoeff K n) y)) = 0 := by
  obtain ⟨τ, hτ⟩ := exists_absoluteGaloisGroupMap_eq_map K L
  have hlocal : explicitMap2 (AbsoluteGaloisGroup K) (KummerCoeff K n) (AbsoluteGaloisGroup L)
      (KummerCoeff L n) (absoluteGaloisGroupMap τ) (kummerCoeffBaseChange n τ)
      continuous_of_discreteTopology (kummerCoeffBaseChange_smul n τ) y = 0 :=
    explicitMap2_eq_zero_of_resMap_eq_zero ℤ hτ (kummerCoeffBaseChange n τ).toIntLinearMap
      (kummerCoeffBaseChange_smul n τ) hy
  rw [brBaseChange_h2MuToBr_galRepOfModuleH2Equiv n τ, hlocal, map_zero, map_zero]

variable (K : Type) [Field K] [NumberField K] {n : ℕ} [NeZero n]

variable (n) in
/-- **`Sha²(K, μₙ) = 0` for a number field `K`**: a class in `H²(G_K, μₙ)` whose localizations at
all places, finite and infinite, vanish is zero. -/
theorem tateShafarevich_two_kummerCoeff_eq_bot :
    tateShafarevich (GlobalNumberFields.Place.Completion (K := K))
      (galRepOfModule ℤ K (KummerCoeff K n)) 2 = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx ↦ ?_
  obtain ⟨y, rfl⟩ := (galRepOfModuleH2Equiv ℤ K (KummerCoeff K n)).surjective x
  rw [_root_.ContinuousCohomology.mem_tateShafarevich] at hx
  -- The Brauer class of `y` vanishes at every place, so it is zero.
  have hbr : h2MuToBr n K (galRepOfModuleH2Equiv (ZMod n) K (KummerCoeff K n) y) = 0 := by
    refine brLocalization_injective K (Eq.trans ?_ (map_zero _).symm)
    refine Prod.ext (DFinsupp.ext fun v ↦ ?_) (funext fun w ↦ ?_)
    · exact (brLocalization_fst_apply K _ v).trans
        (brBaseChange_h2MuToBr_eq_zero_of_resMap_eq_zero (hx (.inl v)))
    · exact (brLocalization_snd_apply K _ w).trans
        (brBaseChange_h2MuToBr_eq_zero_of_resMap_eq_zero (hx (.inr w)))
  have hn : IsUnit (n : K) := (Nat.cast_ne_zero.2 (NeZero.ne n)).isUnit
  have hy := h2MuToBr_injective n K hn (hbr.trans (map_zero _).symm)
  rw [EmbeddingLike.map_eq_zero_iff] at hy
  rw [hy, map_zero]

/-- **`Sha²(K, M) = 0` for a discrete Galois module `M` isomorphic to `μₙ`** over a number field
`K`: a class in `H²(G_K, M)` whose localizations at all places, finite and infinite, vanish is
zero. -/
theorem tateShafarevich_two_eq_bot_of_equiv_kummerCoeff
    {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction (AbsoluteGaloisGroup K) M]
    (e : M ≃+ KummerCoeff K n) (he : ∀ (g : AbsoluteGaloisGroup K) (m : M), e (g • m) = g • e m) :
    tateShafarevich (GlobalNumberFields.Place.Completion (K := K))
      (galRepOfModule ℤ K M) 2 = ⊥ := by
  -- The action on `M` is continuous, because the action on `μₙ` is.
  have : ContinuousSMul (AbsoluteGaloisGroup K) M :=
    ⟨((continuous_of_discreteTopology (f := e.symm)).comp <| continuous_smul.comp <|
      continuous_id.prodMap (continuous_of_discreteTopology (f := e))).congr fun p ↦
        (congrArg e.symm (he p.1 p.2).symm).trans (e.symm_apply_apply _)⟩
  have he' (g : AbsoluteGaloisGroup K) (m : KummerCoeff K n) :
      e.symm (g • m) = g • e.symm m := by
    rw [e.symm_apply_eq, he, e.apply_symm_apply]
  refine _root_.TauCeti.ContinuousCohomology.tateShafarevich_eq_bot_of_iso _ 2
    (B := galRepOfModule ℤ K (KummerCoeff K n)) ?_ (tateShafarevich_two_kummerCoeff_eq_bot K n)
  let f : galRepOfModule ℤ K M ⟶ galRepOfModule ℤ K (KummerCoeff K n) :=
    galRepOfModuleMap e.toAddMonoidHom.toIntLinearMap fun g m ↦ he g m
  let f' : galRepOfModule ℤ K (KummerCoeff K n) ⟶ galRepOfModule ℤ K M :=
    galRepOfModuleMap e.symm.toAddMonoidHom.toIntLinearMap fun g m ↦ he' g m
  have hf (m : M) : f.hom (galRepOfModuleEquiv ℤ K M m) =
      galRepOfModuleEquiv ℤ K (KummerCoeff K n) (e m) :=
    galRepOfModuleMap_hom_galRepOfModuleEquiv _ _ _
  have hf' (m : KummerCoeff K n) : f'.hom (galRepOfModuleEquiv ℤ K (KummerCoeff K n) m) =
      galRepOfModuleEquiv ℤ K M (e.symm m) :=
    galRepOfModuleMap_hom_galRepOfModuleEquiv _ _ _
  refine
    { hom := f
      inv := f'
      hom_inv_id := galRepOfModule_hom_ext fun m ↦ ?_
      inv_hom_id := galRepOfModule_hom_ext fun m ↦ ?_ }
  · exact (congrArg f'.hom (hf m)).trans ((hf' _).trans (congrArg _ (e.symm_apply_apply m)))
  · exact (congrArg f.hom (hf' m)).trans ((hf _).trans (congrArg _ (e.apply_symm_apply m)))

variable {K} in
/-- **`Sha²(K, ℤ/n) = 0` for a number field `K` that contains a primitive `n`th root of unity**,
with the trivial action of `G_K` on `ℤ/n`: a class in `H²(G_K, ℤ/n)` whose localizations at all
places, finite and infinite, vanish is zero. -/
theorem tateShafarevich_two_zmod_eq_bot {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    [DistribMulAction (AbsoluteGaloisGroup K) (ZMod n)]
    (htriv : ∀ (g : AbsoluteGaloisGroup K) (m : ZMod n), g • m = m) :
    tateShafarevich (GlobalNumberFields.Place.Completion (K := K))
      (galRepOfModule ℤ K (ZMod n)) 2 = ⊥ :=
  have hn : IsUnit (n : K) := (Nat.cast_ne_zero.2 (NeZero.ne n)).isUnit
  tateShafarevich_two_eq_bot_of_equiv_kummerCoeff K (kummerCoeffAddEquivZMod hn).symm
    fun g m ↦ by rw [htriv, smul_kummerCoeff_eq_self hζ]

/-- **`Sha²(K, ℤ/2) = 0` for every number field `K`**, for every action of `G_K` on `ℤ/2`: a
group acts trivially on a group of order two. -/
theorem tateShafarevich_two_zmod_two_eq_bot
    [DistribMulAction (AbsoluteGaloisGroup K) (ZMod 2)] :
    tateShafarevich (GlobalNumberFields.Place.Completion (K := K))
      (galRepOfModule ℤ K (ZMod 2)) 2 = ⊥ :=
  tateShafarevich_two_zmod_eq_bot (IsPrimitiveRoot.neg_one 0 two_ne_zero.symm) fun g m ↦ by
    have hcases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    obtain rfl | rfl := hcases m
    · exact smul_zero g
    · exact (hcases (g • 1)).resolve_left ((smul_ne_zero_iff_ne g).2 one_ne_zero)

end TauCeti.ClassFieldTheory
