/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
public import TauCeti.NumberTheory.LocalField.Unramified.ReductiveGroup
public import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.Algebra.AlgebraicGroup.Borel.Descent
import TauCeti.Algebra.AlgebraicGroup.Borel.Dynamic
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.LocalField.Unramified.Lang
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ReductiveModel
import TauCeti.NumberTheory.NumberField.LocalGlobal.Unramified.Breve
import TauCeti.NumberTheory.NumberField.LocalGlobal.Unramified.Embedding
import TauCeti.RingTheory.DedekindDomain.AdicValuation.AlmostEverywhereIntegral
import TauCeti.RingTheory.DedekindDomain.SInteger.Breve

/-!
# Reductive groups over a number field are unramified at almost all places

Let `G` be an affine group of finite type over a number field `K`. Over a finite extension `E` of
`K` it has a split maximal torus. At a finite place `v` of `K` which is unramified in `E`, the field
`E` embeds in a finite unramified extension of the completion `K_v`, so `G_{K_v}` has a split
maximal torus over that extension. Hence `G_{K_v}` splits over an unramified extension for all but
finitely many `v`.

Let `G` now be connected and reductive. Then `G_{K_v}` is also quasi-split, that is, has a Borel
subgroup over `K_v`, for all but finitely many `v`. There is a Borel subgroup `B` over a finite
Galois extension `L` of `K` such that every `σ(B)`, for `σ` in the Galois group, is the conjugate of
`B` by a point `g_σ ∈ G(L)`. Let `v` be a place which is unramified in `L`, where `G` has a
reductive integral model and where the finitely many `g_σ` are integral. Lang's theorem over the
integers of the completed maximal unramified extension of `K_v` gives a conjugate of `B` which is
fixed by the Frobenius, and this conjugate descends to `K_v`.

So a connected reductive group over `K`, for example a torus, is unramified at all but finitely many
places.

## Main results

* `TauCeti.SplitMaximalTorus.splitsOverUnramified_adicCompletion`: a group which splits over `E`
  splits over an unramified extension of `K_v` for every `v` outside the ramified support of `E/K`.
* `TauCeti.FiniteTypeCommHopfAlgCat.eventually_splitsOverUnramified_adicCompletion`: an affine
  group of finite type over `K` splits over an unramified extension of `K_v` for almost all `v`.
* `TauCeti.reductiveCommHopfAlgProperty.eventually_exists_isBorel_adicCompletion`: a connected
  reductive group over `K` is quasi-split at almost all places.
* `TauCeti.reductiveCommHopfAlgProperty.eventually_isUnramifiedReductive_adicCompletion`: a
  connected reductive group over `K` is unramified at almost all places.
* `TauCeti.torusCommHopfAlgProperty.eventually_isUnramified_adicCompletion`: a torus over `K` is
  unramified at almost all places.

## References

* J. Arthur, *An introduction to the trace formula* (2005), §16.
* V. Platonov, A. Rapinchuk, *Algebraic Groups and Number Theory* (1994), Chapter 6.
-/

public section

open CategoryTheory IsDedekindDomain NumberField TauCeti.MaxUnramifiedCompletion ValuativeRel
open scoped TensorProduct

namespace TauCeti

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- **A group splitting over `E` splits over an unramified extension at every place unramified in
`E`.** Let `E/K` be an extension of number fields and `v` a finite place of `K` outside its ramified
support. If the base change to `E` of an affine group of finite type over `K` has a split maximal
torus, then the base change to `K_v` has one over a finite unramified extension of `K_v`. -/
theorem SplitMaximalTorus.splitsOverUnramified_adicCompletion {E : Type u} [Field E]
    [NumberField E] [Algebra K E] {H : FiniteTypeCommHopfAlgCat.{u, u} K} {r : ℕ}
    (T : SplitMaximalTorus E (CommHopfAlgCat.baseChange (K := E) H.obj) r)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v ∉ NumberField.ramifiedSupport K E) :
    (FiniteTypeCommHopfAlgCat.baseChange (K := v.adicCompletion K) H).SplitsOverUnramified := by
  let Ω := AlgebraicClosure (v.adicCompletion K)
  let φ : E →ₐ[K] Ω := IsAlgClosed.lift
  obtain ⟨M, hM⟩ := φ.exists_finiteUnramifiedSubextension_of_notMem_ramifiedSupport hv
  -- Regard `M` as an extension of `E`; the two structures of a `K`-algebra on `M` agree.
  let _ : Algebra E M.val := (φ.toRingHom.codRestrict M.val.toSubring hM).toAlgebra
  have : IsScalarTower K E M.val := .of_algebraMap_eq fun x ↦ Subtype.ext (φ.commutes x).symm
  exact FiniteTypeCommHopfAlgCat.splitsOverUnramified_iff.mpr
    ⟨M.val, inferInstance, M.le_maximalUnramifiedExtension, r, ⟨(T.baseChange M.val).comapOfIso
    (CommHopfAlgCat.baseChangeTowerIso (E := v.adicCompletion K) K M.val H.obj ≪≫
      (CommHopfAlgCat.baseChangeTowerIso (E := E) K M.val H.obj).symm)⟩⟩

/-- **An affine group over a number field splits over an unramified extension at almost all
places.** For all but finitely many finite places `v` of `K`, the base change to `K_v` of an affine
group of finite type over `K` has a split maximal torus over a finite unramified extension
of `K_v`. -/
theorem FiniteTypeCommHopfAlgCat.eventually_splitsOverUnramified_adicCompletion
    (H : FiniteTypeCommHopfAlgCat.{u, u} K) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      (baseChange (K := v.adicCompletion K) H).SplitsOverUnramified := by
  obtain ⟨E, _, r, ⟨T⟩⟩ :=
    SplitMaximalTorus.exists_finiteDimensional_nonempty_baseChange K H.obj
  have : NumberField E := .of_module_finite K E
  filter_upwards [(NumberField.ramifiedSupport K E).finite_toSet.compl_mem_cofinite] with v hv
  exact T.splitsOverUnramified_adicCompletion hv

/-- **A reductive group over a number field is quasi-split at almost all places.** For all but
finitely many finite places `v` of `K`, the base change to `K_v` of a connected reductive group over
`K` has a Borel subgroup over `K_v`. -/
theorem reductiveCommHopfAlgProperty.eventually_exists_isBorel_adicCompletion
    {H : FiniteTypeCommHopfAlgCat.{u, u} K} (hH : reductiveCommHopfAlgProperty K H) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      ∃ B : HopfIdeal (v.adicCompletion K)
          (FiniteTypeCommHopfAlgCat.baseChange (K := v.adicCompletion K) H).obj,
        HopfIdeal.IsBorel (v.adicCompletion K)
          (FiniteTypeCommHopfAlgCat.baseChange (K := v.adicCompletion K) H).obj B := by
  -- a Borel subgroup `B` over a finite Galois extension `L` with `σ(B) = g σ B (g σ)⁻¹`
  obtain ⟨L₀, _, r, ⟨T⟩⟩ :=
    SplitMaximalTorus.exists_finiteDimensional_nonempty_baseChange K H.obj
  obtain ⟨B₀, hB₀, -⟩ := T.exists_isBorel hH.baseChange
  obtain ⟨L, _, _, B, hB, hg⟩ := hB₀.exists_isGalois_mapScalarsHopfIdeal_eq_conjugate
  choose g hg using hg
  have : NumberField L := .of_module_finite K L
  -- a smooth model with connected fibres outside a finite set `S` of places
  obtain ⟨S, hS⟩ := IntegralModel.SIntegerModel.exists_finset_forall_exists_isReductive
    (R := 𝓞 K) (K := K) (H := H.obj) hH
  obtain ⟨M, hM⟩ := hS S subset_rfl
  obtain ⟨hsm, hred⟩ := M.isReductive_iff.mp hM
  obtain ⟨s, hs⟩ := (have := M.finitePresentation; inferInstance :
    Algebra.FiniteType ((S : Set (HeightOneSpectrum (𝓞 K))).integer K) M.coord)
  -- the points `g σ` are integral at almost all places
  have hint := Filter.eventually_all.mpr fun σ ↦ (Filter.eventually_all_finset s).mpr fun a _ ↦
    (Algebra.IsAlgebraic.isAlgebraic (R := K)
      ((g σ).ofConv (M.genericFiberEquiv (1 ⊗ₜ a)))).eventually_forall_valuation_algHom_le_one
        (R := 𝓞 K)
  filter_upwards [S.finite_toSet.compl_mem_cofinite, hint,
    (NumberField.ramifiedSupport K L).finite_toSet.compl_mem_cofinite] with v hvS hv hvL
  obtain ⟨ι⟩ := nonempty_algHom_breve_of_notMem_ramifiedSupport hvL
  -- the automorphism of `L` induced by the Frobenius
  let φ := MaxUnramifiedCompletion.frobenius (v.adicCompletion K)
  let σ : L ≃ₐ[K] L := ι.restrictNormalHom (φ.restrictScalars K)
  have hσ : (φ.toAlgHom.restrictScalars K).comp ι = ι.comp σ :=
    AlgHom.ext fun x ↦ (ι.restrictNormalHom_commutes (φ.restrictScalars K) x).symm
  have hle (a : K) (ha : v.valuation K a ≤ 1) :
      algebraMap K (Breve (v.adicCompletion K)) a ∈ 𝒪[Breve (v.adicCompletion K)] := by
    rw [IsScalarTower.algebraMap_apply K (v.adicCompletion K), v.algebraMap_mem_integer_breve_iff]
    exact (v.algebraMap_mem_adicCompletionIntegers_iff a).mpr ha
  have hR (r : (S : Set (HeightOneSpectrum (𝓞 K))).integer K) :
      algebraMap K (v.adicCompletion K) r ∈ 𝒪[v.adicCompletion K] := by
    rw [v.integer_eq_adicCompletionIntegers]
    exact (v.algebraMap_mem_adicCompletionIntegers_iff _).mpr (r.property v hvS)
  let _ : Algebra ((S : Set (HeightOneSpectrum (𝓞 K))).integer K) 𝒪[v.adicCompletion K] :=
    (((algebraMap K (v.adicCompletion K)).comp (algebraMap _ K)).codRestrict _ hR).toAlgebra
  exact exists_isBorel_of_mapScalarsHopfIdeal_eq_conjugate (fun _ ↦ rfl) M.coord
    (M.finiteTypeCoord_obj ▸ (hred _).geometricallyConnected) M.genericFiberEquiv hs hB hσ
    (hg σ) fun a ha ↦ hv σ a ha _ _ (valuation _) hle ι

/-- **A reductive group over a number field is unramified at almost all places.** For all but
finitely many finite places `v` of `K`, the base change to `K_v` of a connected reductive group over
`K` is an unramified reductive group. -/
theorem reductiveCommHopfAlgProperty.eventually_isUnramifiedReductive_adicCompletion
    {H : FiniteTypeCommHopfAlgCat.{u, u} K} (hH : reductiveCommHopfAlgProperty K H) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      (FiniteTypeCommHopfAlgCat.baseChange
        (K := v.adicCompletion K) H).IsUnramifiedReductive := by
  filter_upwards [H.eventually_splitsOverUnramified_adicCompletion,
    hH.eventually_exists_isBorel_adicCompletion] with v hv hB
  exact ⟨hH.baseChange, hB, hv⟩

/-- **A torus over a number field is unramified at almost all places**: for all but finitely many
finite places `v` of `K`, its base change to `K_v` splits over a finite unramified extension
of `K_v`. -/
theorem torusCommHopfAlgProperty.eventually_isUnramified_adicCompletion
    {H : FiniteTypeCommHopfAlgCat.{u, u} K} (hH : torusCommHopfAlgProperty K H) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      TorusCommHopfAlgCat.IsUnramified
        ⟨FiniteTypeCommHopfAlgCat.baseChange (K := v.adicCompletion K) H, hH.baseChange _⟩ := by
  filter_upwards [H.eventually_splitsOverUnramified_adicCompletion] with v hv
  exact TorusCommHopfAlgCat.splitsOverUnramified_iff_isUnramified.mp hv

end TauCeti
