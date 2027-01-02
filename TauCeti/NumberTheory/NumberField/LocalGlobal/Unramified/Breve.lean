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
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.NumberField.LocalGlobal.Unramified.Embedding
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic
import TauCeti.RingTheory.DedekindDomain.SInteger.FiniteSupport

/-!
# Global fields in the completed maximal unramified extension of a completion

Let `L/K` be an extension of number fields, let `v` be a finite place of `K`, and let `Breve K_v` be
the completion of the maximal unramified extension of `K_v`, with its Frobenius `φ`. If `v` is
unramified in `L`, then `L` embeds into `Breve K_v` over `K`. If `L/K` is Galois, then `φ` preserves
the image of `L` under every such embedding, and acts on it by an element `σ` of `Gal(L/K)`
(`AlgHom.restrictNormalHom`).

Every embedding `ι` of `L` into `Breve K_v` over `K` determines a place `w` of `L` above `v`, by the
restriction of the valuation of `Breve K_v`. In particular the elements of `L` which are integral at
`w` have integral image. If `φ` acts on `L` by `σ`, then `σ` is an arithmetic Frobenius element at
`w`.

So the action of `φ` on objects over `Breve K_v` which are defined over `K` and split over `L` is
expressed by a Frobenius element of `Gal(L/K)`.

## Main results

* `TauCeti.nonempty_algHom_breve_of_notMem_ramifiedSupport`: the embedding of `L` for an unramified
  place `v`.
* `AlgHom.exists_heightOneSpectrum_isEquiv_comap_valuation_breve`: the place `w` of `L` determined
  by an embedding.
* `TauCeti.apply_mem_integer_breve_iff_of_isEquiv_comap`: the elements of `L` with integral image
  are those which are integral at `w`.
* `TauCeti.eventually_nonempty_algHom_breve_and_forall_apply_mem_integer`: at almost all places `L`
  embeds into `Breve K_v`, and all embeddings are integral on a given finite subset of `L`.
* `AlgHom.exists_frobenius_breve_comp_eq`: for `L/K` normal, `φ` acts on `L` by an automorphism.
* `TauCeti.isArithFrobAt_of_frobenius_comp_eq`: the automorphism by which `φ` acts on `L` is an
  arithmetic Frobenius element at `w`.
* `TauCeti.exists_algHom_breve_of_isArithFrobAt`: for `L/K` Galois, every Frobenius element at a
  place above an unramified `v` arises in this way.

## References

* J.-P. Serre, *Local Fields*, Chapter I, §8 (Frobenius elements) and Chapter II, §3 (places and
  embeddings into completions).
-/

public section

open IsDedekindDomain NumberField ValuativeRel TauCeti.MaxUnramifiedCompletion
open scoped WithZero

namespace TauCeti

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- Let `L/K` be an extension of number fields, and let `v` be a finite place of `K` which is
unramified in `L`. There is an embedding of `L` over `K` into the completed maximal unramified
extension of `K_v`. -/
theorem nonempty_algHom_breve_of_notMem_ramifiedSupport {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∉ TauCeti.NumberField.ramifiedSupport K L) :
    Nonempty (L →ₐ[K] Breve (v.adicCompletion K)) := by
  let E := v.adicCompletion K
  let φ : L →ₐ[K] AlgebraicClosure E := IsAlgClosed.lift
  obtain ⟨M, hM⟩ := φ.exists_finiteUnramifiedSubextension_of_notMem_ramifiedSupport hv
  -- `Unramified E` and its underlying `K`-subalgebra have the same elements by definition.
  let ψ : L →ₐ[K] Unramified E :=
    φ.codRestrict ((Unramified E).toSubalgebra.restrictScalars K)
      fun x ↦ M.le_maximalUnramifiedExtension (hM x)
  exact ⟨((IsScalarTower.toAlgHom E (Unramified E) (Breve E)).restrictScalars K).comp ψ⟩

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
    rw [← IsScalarTower.algebraMap_apply K (v.adicCompletion K), ← ι.commutes]
    simp [← IsScalarTower.algebraMap_apply]
  simp only [Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hι]
  rw [Valuation.HasExtension.val_map_lt_one_iff (valuation (v.adicCompletion K)),
    (ValuativeRel.isEquiv (valuation (v.adicCompletion K)) Valued.v).lt_one_iff_lt_one,
    v.valuedAdicCompletion_algebraMap, v.valuation_lt_one_iff_mem]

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
  have hint (x : 𝓞 L) : u (algebraMap (𝓞 L) L x) ≤ 1 := by
    rw [hu.le_one_iff_le_one, Valuation.comap_apply, ← Valuation.mem_integer_iff]
    exact (Valuation.integer.integers (valuation (Breve (v.adicCompletion K)))).mem_of_integral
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
  simp only [AlgHom.IsArithFrobAt, MulSemiringAction.toAlgHom_apply]
  intro x
  have hx : ι x ∈ 𝒪[Breve (v.adicCompletion K)] :=
    (apply_mem_integer_breve_iff_of_isEquiv_comap hw).2 (w.valuation_le_one x)
  have hcard : Nat.card (𝓞 K ⧸ w.asIdeal.under (𝓞 K)) = Nat.card 𝓀[v.adicCompletion K] := by
    rw [← w.asIdeal.over_def v.asIdeal]
    exact Nat.card_congr (v.residueFieldEquivAdicCompletion (K := K)).toEquiv
  rw [hcard, ← w.valuation_lt_one_iff_mem (K := L), hw.lt_one_iff_lt_one]
  simpa [← hσ] using frobenius_congr hx

/-- Let `t` be a finite subset of `L`. For almost all finite places `v` of `K` there is an embedding
of `L` over `K` into the completed maximal unramified extension of `K_v`, and every such embedding
maps `t` to integral elements. -/
theorem eventually_nonempty_algHom_breve_and_forall_apply_mem_integer (t : Finset L) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      Nonempty (L →ₐ[K] Breve (v.adicCompletion K)) ∧
        ∀ ι : L →ₐ[K] Breve (v.adicCompletion K), ∀ l ∈ t, ι l ∈ 𝒪[Breve (v.adicCompletion K)] := by
  filter_upwards [t.eventually_forall_liesOver_valuation_le_one (A := 𝓞 K) (B := 𝓞 L),
    (TauCeti.NumberField.ramifiedSupport K L).finite_toSet.compl_mem_cofinite] with v hvt hvr
  refine ⟨nonempty_algHom_breve_of_notMem_ramifiedSupport hvr, fun ι l hl ↦ ?_⟩
  obtain ⟨w, hw, hwι⟩ := ι.exists_heightOneSpectrum_isEquiv_comap_valuation_breve
  exact (apply_mem_integer_breve_iff_of_isEquiv_comap hwι).mpr (hvt w hw l hl)

omit [NumberField L] in
/-- If `L/K` is normal, the Frobenius of `Breve K_v` acts on `L`, along every embedding of `L` over
`K` into `Breve K_v`, by an automorphism of `L` over `K`. -/
theorem _root_.AlgHom.exists_frobenius_breve_comp_eq [Normal K L]
    (ι : L →ₐ[K] Breve (v.adicCompletion K)) :
    ∃ σ : L ≃ₐ[K] L, ∀ x,
      MaxUnramifiedCompletion.frobenius (v.adicCompletion K) (ι x) = ι (σ x) :=
  ⟨ι.restrictNormalHom
    ((MaxUnramifiedCompletion.frobenius (v.adicCompletion K)).restrictScalars K), fun x ↦ by
      rw [AlgHom.restrictNormalHom_commutes, AlgEquiv.restrictScalars_apply]⟩

/-- **Every Frobenius element at an unramified place comes from an embedding.** Let `L/K` be a
finite Galois extension of number fields, let `v` be a finite place of `K` which is unramified in
`L`, and let `σ` be an arithmetic Frobenius element at a place `w` of `L` above `v`. There is an
embedding of `L` over `K` into the completed maximal unramified extension of `K_v` such that the
valuation of `Breve K_v` restricts to the place `w` and the Frobenius of `Breve K_v` acts on `L` by
`σ`. -/
theorem exists_algHom_breve_of_isArithFrobAt [IsGalois K L]
    (hv : v ∉ TauCeti.NumberField.ramifiedSupport K L) (w : HeightOneSpectrum (𝓞 L))
    [w.asIdeal.LiesOver v.asIdeal] {σ : L ≃ₐ[K] L} (hσ : IsArithFrobAt (𝓞 K) σ w.asIdeal) :
    ∃ ι : L →ₐ[K] Breve (v.adicCompletion K),
      (w.valuation L).IsEquiv ((valuation (Breve (v.adicCompletion K))).comap ι.toRingHom) ∧
        ∀ x, MaxUnramifiedCompletion.frobenius (v.adicCompletion K) (ι x) = ι (σ x) := by
  obtain ⟨ι₀⟩ := nonempty_algHom_breve_of_notMem_ramifiedSupport (L := L) hv
  obtain ⟨w₀, hw₀, hι₀⟩ := ι₀.exists_heightOneSpectrum_isEquiv_comap_valuation_breve
  -- The Galois group permutes the places above `v` transitively, so `ι₀` can be moved to `w`.
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w₀.asIdeal w.asIdeal Gal(L/K)
  let ι : L →ₐ[K] Breve (v.adicCompletion K) := ι₀.comp (τ⁻¹ : L ≃ₐ[K] L).toAlgHom
  have hι : (w.valuation L).IsEquiv
      ((valuation (Breve (v.adicCompletion K))).comap ι.toRingHom) := fun x y ↦ by
    have h (z : L) : w.valuation L z = w₀.valuation L (τ⁻¹ z) := by
      rw [← HeightOneSpectrum.valuation_apply_eq_of_asIdeal_eq_smul τ hτ.symm, ← AlgEquiv.mul_apply,
        mul_inv_cancel, AlgEquiv.one_apply]
    simpa [h, ι] using hι₀ (τ⁻¹ x) (τ⁻¹ y)
  obtain ⟨σ', hσ'⟩ := ι.exists_frobenius_breve_comp_eq
  have := TauCeti.NumberField.isUnramifiedAway_ramifiedSupport v hv w.asIdeal
  obtain rfl := NumberField.isArithFrobAt_eq_of_isUnramifiedAt
    (isArithFrobAt_of_frobenius_comp_eq hι hσ') hσ
  exact ⟨ι, hι, hσ'⟩

end TauCeti
