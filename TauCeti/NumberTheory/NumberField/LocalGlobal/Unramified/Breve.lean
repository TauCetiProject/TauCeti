/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Unramified.Frobenius
public import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import Mathlib.RingTheory.Valuation.Integral
import TauCeti.NumberTheory.LocalField.Unramified.DiscreteValuation
import TauCeti.NumberTheory.NumberField.LocalGlobal.Unramified.Embedding
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic

/-!
# Global fields in the completed maximal unramified extension of a completion

Let `L/K` be a finite Galois extension of number fields, let `v` be a finite place of `K`, and let
`Breve K_v` be the completion of the maximal unramified extension of `K_v`, with its Frobenius `φ`.
If `v` is unramified in `L`, then `L` embeds into `Breve K_v` over `K`, and `φ` preserves the image
of `L`, on which it acts by an element `σ` of `Gal(L/K)`.

Every embedding `ι` of `L` into `Breve K_v` over `K` determines a place `w` of `L` above `v`, by the
restriction of the valuation of `Breve K_v`. In particular the elements of `L` which are integral at
`w` have integral image. If `φ` acts on `L` by `σ`, then `σ` is an arithmetic Frobenius element at
`w`.

So the action of `φ` on objects over `Breve K_v` which are defined over `K` and split over `L` is
expressed by a Frobenius element of `Gal(L/K)`.

## Main results

* `TauCeti.exists_algHom_breve_of_notMem_ramifiedSupport`: the embedding of `L` for an unramified
  place `v`, with the action of `φ`.
* `AlgHom.exists_heightOneSpectrum_isEquiv_comap_valuation_breve`: the place `w` of `L` determined
  by an embedding.
* `TauCeti.apply_mem_integer_breve_iff_of_isEquiv_comap`: the elements of `L` with integral image
  are those which are integral at `w`.
* `TauCeti.isArithFrobAt_of_frobenius_comp_eq`: the automorphism by which `φ` acts on `L` is an
  arithmetic Frobenius element at `w`.

## References

* J.-P. Serre, *Local Fields*, Chapter I, §8 (Frobenius elements) and Chapter II, §3 (places and
  embeddings into completions).
-/

public section

open IsDedekindDomain NumberField ValuativeRel TauCeti.MaxUnramifiedCompletion
open scoped WithZero

namespace TauCeti

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- Let `L/K` be a Galois extension of number fields, and let `v` be a finite place of `K` which is
unramified in `L`. There is an embedding of `L` over `K` into the completed maximal unramified
extension of `K_v`, and the Frobenius of the latter acts on `L` by an element of `Gal(L/K)`. -/
theorem exists_algHom_breve_of_notMem_ramifiedSupport [IsGalois K L] {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ TauCeti.NumberField.ramifiedSupport K L) :
    ∃ (ι : L →ₐ[K] Breve (v.adicCompletion K)) (σ : L ≃ₐ[K] L),
      ∀ x, MaxUnramifiedCompletion.frobenius (v.adicCompletion K) (ι x) = ι (σ x) := by
  let E := v.adicCompletion K
  let φ : L →ₐ[K] AlgebraicClosure E := IsAlgClosed.lift
  obtain ⟨M, hM⟩ := φ.exists_finiteUnramifiedSubextension_of_notMem_ramifiedSupport hv
  -- `L` embeds into the maximal unramified extension, and is stable there since it is normal.
  -- `Unramified E` and its underlying `K`-subalgebra have the same elements by definition.
  let ψ : L →ₐ[K] Unramified E :=
    φ.codRestrict ((Unramified E).toSubalgebra.restrictScalars K)
      fun x ↦ M.le_maximalUnramifiedExtension (hM x)
  let _ : Algebra L (Unramified E) := ψ.toRingHom.toAlgebra
  -- The `L`-algebra structure of `K_v^{ur}` is defined from `ψ`.
  have halg (x : L) : algebraMap L (Unramified E) x = ψ x := rfl
  have : IsScalarTower K L (Unramified E) := .of_algebraMap_eq fun x ↦ (ψ.commutes x).symm
  let F : Unramified E ≃ₐ[K] Unramified E := (unramifiedFrobenius E).restrictScalars K
  refine ⟨((IsScalarTower.toAlgHom E (Unramified E) (Breve E)).restrictScalars K).comp ψ,
    F.restrictNormal L, fun x ↦ ?_⟩
  have h : ψ (F.restrictNormal L x) = unramifiedFrobenius E (ψ x) := by
    rw [← halg, ← halg, F.restrictNormal_commutes, AlgEquiv.restrictScalars_apply]
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, coe_toAlgHom, frobenius_coe]
  exact congrArg ((↑) : Unramified E → Breve E) h.symm

variable {v : HeightOneSpectrum (𝓞 K)}

omit [NumberField L] in
/-- For an embedding `ι` of `L` over `K` into `Breve K_v`, an integer of `K` has valuation less than
one along `ι` exactly when it lies in `v`. -/
private theorem comap_valuation_breve_algebraMap_lt_one_iff (ι : L →ₐ[K] Breve (v.adicCompletion K))
    (x : 𝓞 K) :
    (valuation (Breve (v.adicCompletion K))).comap ι.toRingHom
      (algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) x)) < 1 ↔ x ∈ v.asIdeal := by
  have hι : ι (algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) x)) =
      algebraMap (v.adicCompletion K) _ (algebraMap K _ (algebraMap (𝓞 K) K x)) := by
    rw [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L, IsScalarTower.algebraMap_apply (𝓞 K) K L,
      ι.commutes, IsScalarTower.algebraMap_apply K (v.adicCompletion K)]
  have hv : Valued.v (algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K x)) =
      v.valuation K (algebraMap (𝓞 K) K x) := by
    rw [HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      v.valuedAdicCompletion_eq_valuation', Algebra.algebraMap_self_apply]
  rw [Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hι,
    Valuation.HasExtension.val_map_lt_one_iff (valuation (v.adicCompletion K)),
    (ValuativeRel.isEquiv (valuation (v.adicCompletion K)) Valued.v).lt_one_iff_lt_one, hv,
    v.valuation_lt_one_iff_mem]

/-- Let `ι` be an embedding of `L` over `K` into the completed maximal unramified extension of
`K_v`, and let `w` be a place of `L` whose valuation is equivalent to the restriction along `ι`. An
element of `L` has integral image under `ι` exactly when it is integral at `w`. -/
theorem apply_mem_integer_breve_iff_of_isEquiv_comap {ι : L →ₐ[K] Breve (v.adicCompletion K)}
    {w : HeightOneSpectrum (𝓞 L)}
    (hw : (w.valuation L).IsEquiv ((valuation (Breve (v.adicCompletion K))).comap ι.toRingHom))
    {x : L} : ι x ∈ 𝒪[Breve (v.adicCompletion K)] ↔ w.valuation L x ≤ 1 := by
  rw [hw.le_one_iff_le_one, Valuation.comap_apply, Valuation.mem_integer_iff,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

/-- Let `ι` be an embedding of `L` over `K` into the completed maximal unramified extension of
`K_v`. A place `w` of `L` whose valuation is equivalent to the restriction along `ι` lies above `v`.
-/
theorem liesOver_of_isEquiv_comap_valuation_breve {ι : L →ₐ[K] Breve (v.adicCompletion K)}
    {w : HeightOneSpectrum (𝓞 L)}
    (hw : (w.valuation L).IsEquiv ((valuation (Breve (v.adicCompletion K))).comap ι.toRingHom)) :
    w.asIdeal.LiesOver v.asIdeal := by
  refine ⟨Ideal.ext fun x ↦ ?_⟩
  rw [Ideal.under_def, Ideal.mem_comap, ← w.valuation_lt_one_iff_mem (K := L),
    hw.lt_one_iff_lt_one, comap_valuation_breve_algebraMap_lt_one_iff]

/-- An embedding `ι` of `L` over `K` into the completed maximal unramified extension of `K_v`
determines a place `w` of `L` above `v`: the restriction of the valuation along `ι` is equivalent to
the `w`-adic valuation. -/
theorem _root_.AlgHom.exists_heightOneSpectrum_isEquiv_comap_valuation_breve
    (ι : L →ₐ[K] Breve (v.adicCompletion K)) :
    ∃ w : HeightOneSpectrum (𝓞 L), w.asIdeal.LiesOver v.asIdeal ∧
      (w.valuation L).IsEquiv ((valuation (Breve (v.adicCompletion K))).comap ι.toRingHom) := by
  let ν := (valuation (Breve (v.adicCompletion K))).comap ι.toRingHom
  let u : Valuation L ℤᵐ⁰ :=
    (valuation (Breve (v.adicCompletion K))).discreteNormalization.comap ι.toRingHom
  have hu : u.IsEquiv ν := (Valuation.isEquiv_discreteNormalization _).comap ι.toRingHom
  have hint (x : 𝓞 L) : u (algebraMap (𝓞 L) L x) ≤ 1 := hu.le_one_iff_le_one.2 <|
    (Valuation.integer.integers (valuation (Breve (v.adicCompletion K)))).mem_of_integral
      (x.isIntegral_coe.map_of_comp_eq (Int.castRingHom _) ι.toRingHom (RingHom.ext_int _ _))
  have : u.IsNontrivial := by
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    refine ⟨algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) x), u.ne_zero_iff.2 ?_,
      (hu.lt_one_iff_lt_one.2 ((comap_valuation_breve_algebraMap_lt_one_iff ι x).2 hx)).ne⟩
    simpa using hx0
  obtain ⟨w, hw, -⟩ := Valuation.exists_heightOneSpectrum_isEquiv_of_le_one (𝓞 L) u hint
  exact ⟨w, liesOver_of_isEquiv_comap_valuation_breve (hw.trans hu), hw.trans hu⟩

/-- Let `ι` be an embedding of `L` over `K` into the completed maximal unramified extension of
`K_v`, and let `w` be the place of `L` which it determines. If the Frobenius acts on `L` by `σ`,
then `σ` is an arithmetic Frobenius element at `w`. -/
theorem isArithFrobAt_of_frobenius_comp_eq {ι : L →ₐ[K] Breve (v.adicCompletion K)}
    {w : HeightOneSpectrum (𝓞 L)}
    (hw : (w.valuation L).IsEquiv ((valuation (Breve (v.adicCompletion K))).comap ι.toRingHom))
    {σ : L ≃ₐ[K] L}
    (hσ : ∀ x, MaxUnramifiedCompletion.frobenius (v.adicCompletion K) (ι x) = ι (σ x)) :
    IsArithFrobAt (𝓞 K) σ w.asIdeal := by
  have := liesOver_of_isEquiv_comap_valuation_breve hw
  intro x
  have hx : ι x ∈ 𝒪[Breve (v.adicCompletion K)] :=
    (apply_mem_integer_breve_iff_of_isEquiv_comap hw).2 (w.valuation_le_one x)
  have hcard : Nat.card (𝓞 K ⧸ w.asIdeal.under (𝓞 K)) = Nat.card 𝓀[v.adicCompletion K] := by
    rw [← w.asIdeal.over_def v.asIdeal]
    exact Nat.card_congr (v.residueFieldEquivAdicCompletion (K := K)).toEquiv
  rw [hcard, ← w.valuation_lt_one_iff_mem (K := L), hw.lt_one_iff_lt_one]
  have h := frobenius_congr hx
  rw [hσ, ← map_pow, ← map_sub] at h
  simpa only [Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, algebraMap.coe_sub,
    algebraMap.coe_pow, MulSemiringAction.toAlgHom_apply, algebraMap.coe_smul',
    AlgEquiv.smul_def] using h

end TauCeti
