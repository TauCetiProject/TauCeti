/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Meromorphic.Germ
public import TauCeti.Topology.OpenPartialHomeomorph.Continuity
import TauCeti.Analysis.Complex.LocalNormalForm

/-!
# Pullback of meromorphic germs

An analytic map which sends punctured neighbourhoods to punctured neighbourhoods induces a
field homomorphism on meromorphic germs. The punctured-neighbourhood condition is essential:
composition with a locally constant map would depend on the value of a representative at
its centre, which a meromorphic germ does not record.

Pullback depends only on the germ of the map and is contravariantly functorial. A local
homeomorphism analytic in both directions induces an equivalence of the meromorphic germ
fields. Its inverse is pullback by the inverse local homeomorphism.

Over `ℂ`, the local normal form of a nonconstant analytic function `f` says that a pullback takes
the germ of `f` at `z` to that of `f z + T ^ m`, where `m` is the ramification index
(`TauCeti.meromorphicGerms.exists_algHom_mk_eq_add_pow`).

The construction follows the analytic-germ pullback `TauCeti.analyticGerms.pullback`, using
Mathlib's `Filter.Germ.compTendsto` on punctured rather than ordinary neighbourhoods.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, §1.
-/

public noncomputable section

open Filter Topology Function

namespace TauCeti.meromorphicGerms

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {a b c : 𝕜}

/-- Pullback of meromorphic germs by an analytic map preserving punctured neighbourhoods. -/
def pullback (g : 𝕜 → 𝕜) (hg : AnalyticAt 𝕜 g a) (hga : g a = b)
    (ht : Tendsto g (𝓝[≠] a) (𝓝[≠] b)) :
    meromorphicGerms 𝕜 b →+* meromorphicGerms 𝕜 a where
  toFun φ := ⟨(φ : Germ (𝓝[≠] b) 𝕜).compTendsto g ht, by
    obtain ⟨f, hf, hφ⟩ := mem_meromorphicGerms_iff.mp φ.property
    rw [← hφ, Germ.coe_compTendsto, coe_mem_meromorphicGerms]
    rw [← hga] at hf
    exact hf.comp_analyticAt hg⟩
  map_zero' := Subtype.ext <| Germ.const_compTendsto 0 ht
  map_one' := Subtype.ext <| Germ.const_compTendsto 1 ht
  map_add' φ ψ := by
    obtain ⟨f, hf, hφ⟩ := mem_meromorphicGerms_iff.mp φ.property
    obtain ⟨h, hh, hψ⟩ := mem_meromorphicGerms_iff.mp ψ.property
    apply Subtype.ext
    simp only [Subring.coe_add, ← hφ, ← hψ, ← Germ.coe_add, Germ.coe_compTendsto]
    rfl
  map_mul' φ ψ := by
    obtain ⟨f, hf, hφ⟩ := mem_meromorphicGerms_iff.mp φ.property
    obtain ⟨h, hh, hψ⟩ := mem_meromorphicGerms_iff.mp ψ.property
    apply Subtype.ext
    simp only [Subring.coe_mul, ← hφ, ← hψ, ← Germ.coe_mul, Germ.coe_compTendsto]
    rfl

/-- Pullback is composition of the underlying punctured germs. -/
@[simp]
theorem coe_pullback (g : 𝕜 → 𝕜) (hg : AnalyticAt 𝕜 g a) (hga : g a = b)
    (ht : Tendsto g (𝓝[≠] a) (𝓝[≠] b)) (φ : meromorphicGerms 𝕜 b) :
    ((pullback g hg hga ht φ : meromorphicGerms 𝕜 a) : Germ (𝓝[≠] a) 𝕜) =
      (φ : Germ (𝓝[≠] b) 𝕜).compTendsto g ht := (rfl)

/-- Pullback fixes scalar germs. -/
@[simp]
theorem pullback_algebraMap (g : 𝕜 → 𝕜) (hg : AnalyticAt 𝕜 g a) (hga : g a = b)
    (ht : Tendsto g (𝓝[≠] a) (𝓝[≠] b)) (c : 𝕜) :
    pullback g hg hga ht (algebraMap 𝕜 _ c) = algebraMap 𝕜 _ c := by
  apply Subtype.ext
  rw [coe_pullback, coe_algebraMap, coe_algebraMap, Germ.const_compTendsto]

/-- Pullback of a representative is represented by composition. -/
@[simp]
theorem pullback_mk (g : 𝕜 → 𝕜) (hg : AnalyticAt 𝕜 g a) (hga : g a = b)
    (ht : Tendsto g (𝓝[≠] a) (𝓝[≠] b)) (f : 𝕜 → 𝕜) (hf : MeromorphicAt f b) :
    pullback g hg hga ht (mk f hf) =
      mk (f ∘ g) (by rw [← hga] at hf; exact hf.comp_analyticAt hg) := by
  apply Subtype.ext
  simp only [coe_pullback, coe_mk, Germ.coe_compTendsto]

/-- Pullback along the identity fixes every meromorphic germ. -/
@[simp]
theorem pullback_id (φ : meromorphicGerms 𝕜 a) :
    pullback (b := a) id analyticAt_id rfl tendsto_id φ = φ := by
  obtain ⟨f, _, hφ⟩ := mem_meromorphicGerms_iff.mp φ.property
  apply Subtype.ext
  rw [coe_pullback, ← hφ, Germ.coe_compTendsto]
  rfl

/-- Pullback depends only on the punctured germ of the analytic map. -/
theorem pullback_congr {g g' : 𝕜 → 𝕜} (hg : AnalyticAt 𝕜 g a)
    (hg' : AnalyticAt 𝕜 g' a) (hga : g a = b) (hg'a : g' a = b)
    (ht : Tendsto g (𝓝[≠] a) (𝓝[≠] b)) (ht' : Tendsto g' (𝓝[≠] a) (𝓝[≠] b))
    (h : g =ᶠ[𝓝[≠] a] g') : pullback g hg hga ht = pullback g' hg' hg'a ht' := by
  apply RingHom.ext
  intro φ
  obtain ⟨f, _, hφ⟩ := mem_meromorphicGerms_iff.mp φ.property
  apply Subtype.ext
  simp only [coe_pullback, ← hφ, Germ.coe_compTendsto]
  exact Germ.coe_eq.mpr (h.fun_comp f)

/-- Pullbacks compose in the opposite order to analytic maps. -/
@[simp]
theorem pullback_pullback (g : 𝕜 → 𝕜) (hg : AnalyticAt 𝕜 g a) (hga : g a = b)
    (ht : Tendsto g (𝓝[≠] a) (𝓝[≠] b)) (h : 𝕜 → 𝕜) (hh : AnalyticAt 𝕜 h b)
    (hhb : h b = c) (hu : Tendsto h (𝓝[≠] b) (𝓝[≠] c)) (φ : meromorphicGerms 𝕜 c) :
    pullback g hg hga ht (pullback h hh hhb hu φ) =
      pullback (h ∘ g) (hh.comp_of_eq hg hga) (by simp [hga, hhb]) (hu.comp ht) φ := by
  obtain ⟨f, _, hφ⟩ := mem_meromorphicGerms_iff.mp φ.property
  apply Subtype.ext
  simp only [coe_pullback, ← hφ, Germ.coe_compTendsto]
  rfl

/-- **The local normal form for meromorphic germs.** In a suitable coordinate `T`, a function `f` of
ramification index `m` at `z` is `f z + T ^ m`: a pullback from the germs at `z` to the germs at `0`
takes the germ of `f` to this one. -/
theorem exists_algHom_mk_eq_add_pow {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) {m : ℕ}
    (h : analyticOrderAt (fun w ↦ f w - f z) z = m) :
    ∃ φ : meromorphicGerms ℂ z →ₐ[ℂ] meromorphicGerms ℂ 0,
      φ (mk f hf.meromorphicAt) = algebraMap ℂ _ (f z) + coordinate 0 ^ m := by
  have hm : (m : ℕ∞) ≠ 0 :=
    h ▸ (hf.fun_sub analyticAt_const).analyticOrderAt_ne_zero.mpr (sub_self _)
  obtain ⟨e, hz, he, -, -, he', hpow⟩ :=
    hf.exists_openPartialHomeomorph_sub_eq_pow (Nat.pos_of_ne_zero (mod_cast hm)) h univ_mem
  have h0 : (0 : ℂ) ∈ e.target := he ▸ e.map_source hz
  have hs0 : e.symm 0 = z := he ▸ e.left_inv hz
  refine ⟨{ pullback e.symm (he' 0 h0) hs0 (hs0 ▸ e.symm.tendsto_nhdsNE h0) with
    commutes' := pullback_algebraMap _ _ _ _ }, Subtype.ext ?_⟩
  simp only [AlgHom.coe_mk, pullback_mk, coe_mk, Subring.coe_add, coe_algebraMap,
    SubmonoidClass.coe_pow, coe_coordinate, ← Germ.coe_pow]
  refine Germ.coe_eq.mpr (nhdsWithin_le_nhds ?_)
  filter_upwards [e.open_target.mem_nhds h0] with t ht
  have := hpow _ (e.map_target ht)
  rw [e.right_inv ht] at this
  simp [← this]

/-- A function `f` of ramification index `m d` at `z` is `f z + T ^ m` for a function `T` of
ramification index `d`: a pullback from the germs at `0` to the germs at `z` takes the germ
`f z + T ^ m` to that of `f`. -/
theorem exists_algHom_add_pow_eq_mk {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) {m d : ℕ}
    (h : analyticOrderAt (fun w ↦ f w - f z) z = (m * d : ℕ)) :
    ∃ φ : meromorphicGerms ℂ 0 →ₐ[ℂ] meromorphicGerms ℂ z,
      φ (algebraMap ℂ _ (f z) + coordinate 0 ^ m) = mk f hf.meromorphicAt := by
  have hm : ((m * d : ℕ) : ℕ∞) ≠ 0 :=
    h ▸ (hf.fun_sub analyticAt_const).analyticOrderAt_ne_zero.mpr (sub_self _)
  replace hm : m * d ≠ 0 := mod_cast hm
  have hd : d ≠ 0 := right_ne_zero_of_mul hm
  obtain ⟨e, hz, he, -, hea, -, hpow⟩ :=
    hf.exists_openPartialHomeomorph_sub_eq_pow (Nat.pos_of_ne_zero hm) h univ_mem
  have hg : AnalyticAt ℂ (fun w ↦ e w ^ d) z := (hea z hz).pow d
  have hg0 : e z ^ d = 0 := by rw [he, zero_pow hd]
  have ht : Tendsto (fun w ↦ e w ^ d) (𝓝[≠] z) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(hg0 ▸ hg.continuousAt.tendsto).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [e.tendsto_nhdsNE hz self_mem_nhdsWithin] with w hw
    exact pow_ne_zero d (he ▸ hw)
  refine ⟨{ pullback _ hg hg0 ht with commutes' := pullback_algebraMap _ _ _ _ }, ?_⟩
  rw [map_add, map_pow, AlgHom.commutes]
  refine Subtype.ext ?_
  simp only [AlgHom.coe_mk, Subring.coe_add, coe_algebraMap, SubmonoidClass.coe_pow, coe_pullback,
    coe_coordinate, Germ.coe_compTendsto, coe_mk, ← Germ.coe_pow]
  refine Germ.coe_eq.mpr (nhdsWithin_le_nhds ?_)
  filter_upwards [e.open_source.mem_nhds hz] with w hw
  simp [← pow_mul, mul_comm d, ← hpow w hw]

end TauCeti.meromorphicGerms

namespace OpenPartialHomeomorph

open TauCeti TauCeti.meromorphicGerms

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {a : 𝕜}

/-- A local homeomorphism analytic in both directions identifies the meromorphic germ fields
at corresponding points. The equivalence is contravariant. -/
def meromorphicGermsEquiv (e : OpenPartialHomeomorph 𝕜 𝕜) (ha : a ∈ e.source)
    (he : AnalyticAt 𝕜 e a) (he' : AnalyticAt 𝕜 e.symm (e a)) :
    meromorphicGerms 𝕜 (e a) ≃+* meromorphicGerms 𝕜 a where
  toFun := fun φ ↦ pullback e he rfl (e.tendsto_nhdsNE ha) φ
  map_mul' := map_mul (pullback e he rfl (e.tendsto_nhdsNE ha))
  map_add' := map_add (pullback e he rfl (e.tendsto_nhdsNE ha))
  invFun := pullback e.symm he' (e.left_inv ha) (e.tendsto_symm_nhdsNE ha)
  left_inv φ := by
    obtain ⟨f, _, hφ⟩ := mem_meromorphicGerms_iff.mp φ.property
    apply Subtype.ext
    simp only [coe_pullback, ← hφ, Germ.coe_compTendsto]
    apply Germ.coe_eq.mpr
    filter_upwards [nhdsWithin_le_nhds (e.open_target.mem_nhds (e.map_source ha))] with z hz
    exact congrArg f (e.right_inv hz)
  right_inv φ := by
    obtain ⟨f, _, hφ⟩ := mem_meromorphicGerms_iff.mp φ.property
    apply Subtype.ext
    simp only [coe_pullback, ← hφ, Germ.coe_compTendsto]
    apply Germ.coe_eq.mpr
    filter_upwards [nhdsWithin_le_nhds (e.open_source.mem_nhds ha)] with z hz
    exact congrArg f (e.left_inv hz)

/-- The local equivalence acts by the pullback homomorphism. -/
@[simp]
theorem meromorphicGermsEquiv_apply (e : OpenPartialHomeomorph 𝕜 𝕜) (ha : a ∈ e.source)
    (he : AnalyticAt 𝕜 e a) (he' : AnalyticAt 𝕜 e.symm (e a))
    (φ : meromorphicGerms 𝕜 (e a)) :
    e.meromorphicGermsEquiv ha he he' φ = pullback e he rfl (e.tendsto_nhdsNE ha) φ := (rfl)

/-- The inverse local equivalence is pullback by the inverse map. -/
@[simp]
theorem meromorphicGermsEquiv_symm_apply (e : OpenPartialHomeomorph 𝕜 𝕜) (ha : a ∈ e.source)
    (he : AnalyticAt 𝕜 e a) (he' : AnalyticAt 𝕜 e.symm (e a))
    (φ : meromorphicGerms 𝕜 a) :
    (e.meromorphicGermsEquiv ha he he').symm φ = pullback e.symm he' (e.left_inv ha)
      (e.tendsto_symm_nhdsNE ha) φ := (rfl)

end OpenPartialHomeomorph
