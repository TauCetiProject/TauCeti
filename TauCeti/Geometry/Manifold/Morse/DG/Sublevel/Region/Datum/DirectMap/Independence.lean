/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.DirectMap
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Parametrized.Perturbation
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Parametrized.Representing
import TauCeti.Topology.Homotopy.Family
import TauCeti.Topology.Homotopy.Trans

/-!
# Independence of the direct maps between DG Morse data

Let `D₀` and `D₁` be DG Morse data of regions `W₀` of `M` and `W₁` of `M'`, with maps `φ₀` and `φ₁`
to `(Y, y₀)` and coefficients in a ring whose only unit is `1`, such as `ZMod 2`. Let the continuous
map `g : M → M'` send `W₀` into `W₁`, and let `Hj` be a homotopy from `φ₀` to `φ₁` composed with the
restriction of `g` to `W₀`. The direct map from the DG Morse complex of `D₀` to that of `D₁` is
built from a direct map datum (`TauCeti.DGMorseRegionDatum.DirectMapDatum`): a Morse–Smale map, a
homotopy from `g` to it, and a continuation chain system. This file proves that two direct map data
`T` and `T'` with the same `g` and `Hj` have chain homotopic direct maps
(`TauCeti.DGMorseRegionDatum.DirectMapDatum.nonempty_homotopy_hom_app`), and so the same map in
homology (`TauCeti.DGMorseRegionDatum.DirectMapDatum.homologyMap_hom_app_eq`), when `W₁` is open
with no critical point of the Morse function of `D₁` on its frontier. Under this assumption, and if
`g` is moreover smooth, direct map data exist
(`TauCeti.DGMorseRegionDatum.nonempty_directMapDatum`).

Let `h` and `h'` be the homotopies from `g` to the Morse–Smale maps `ψ` and `ψ'` of `T` and `T'`.
The homotopy `h⁻¹ · h'` from `ψ` to `ψ'` can be perturbed, relative to its ends, to a smooth
Morse–Smale homotopy `Ψ` through maps sending `W₀` into `W₁`
(`TauCeti.IsAdaptedPseudoGradient.exists_isParametrizedMorseSmaleMap_mapsTo_homotopicWith`). The
parametrized spaces along `Ψ` have a representing chain system. To evaluate it, one needs homotopies
`H l` from `g` to `Ψ l`, depending continuously on `l`, with `H 0 = h` and `H 1 = h'`
(`TauCeti.DGMorseRegionDatum.DirectMapDatum.nonempty_parametrizedCocycle_of_homotopy`). Filling the
triangle of `h`, `h'` and `h⁻¹ · h'` (`ContinuousMap.Homotopy.exists_homotopy_symm_trans`) and then
following the perturbation gives such a family, except that `H 0` and `H 1` are `h` and `h'`
followed by constant homotopies. This last change is made along the constant homotopies at `ψ` and
at `ψ'`, which are Morse–Smale.

## Main results

In the namespace `TauCeti.DGMorseRegionDatum.DirectMapDatum`:

* `nonempty_parametrizedCocycle_of_homotopy`: a Morse–Smale homotopy between the maps of two direct
  map data, with a compatible family of homotopies from `g`, gives a parametrized cocycle between
  their direct cocycles.
* `nonempty_homotopy_hom_app`: the direct maps of two direct map data are chain homotopic.
* `homologyMap_hom_app_eq`: they induce the same map in homology.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapters 6 and 9 (the direct map
  does not depend on the auxiliary choices) and Chapter 13 (the direct system of a free loop space).
-/

public section

noncomputable section

open CategoryTheory Function Set
open scoped ContDiff Manifold

namespace TauCeti

universe uM

namespace DGMorseRegionDatum

namespace DirectMapDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M] {W₀ : Set M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M'] {W₁ : Set M'}
  {Y : Type*} [TopologicalSpace Y] {φ₀ : C(W₀, Y)} {φ₁ : C(W₁, Y)} {y₀ : Y}
  {k : Type} [CommRing k] [Subsingleton kˣ] {D₀ : DGMorseRegionDatum E φ₀ y₀ k}
  {D₁ : DGMorseRegionDatum E' φ₁ y₀ k} {g : C(M, M')} {hg : MapsTo g W₀ W₁}
  {Hj : φ₀.Homotopy (φ₁.comp (g.mapsToRestrict hg))} [DecidablePred (· ∈ W₀)]
  [DecidablePred (· ∈ W₁)]

/-! ### Direct map data joined by a Morse–Smale homotopy -/

omit [DecidablePred (· ∈ W₀)] [DecidablePred (· ∈ W₁)] [Subsingleton kˣ] in
/-- The homotopies of evaluation maps built from homotopies `H l` from `g` to `Φ l`, depending
continuously on `l`, depend continuously on `l`. -/
private theorem continuous_trans_family {Φ : C(unitInterval × M, M')}
    (hΦ : ∀ l, MapsTo (Φ.curry l) W₀ W₁) {H : ∀ l, g.Homotopy (Φ.curry l)}
    (hHW : ∀ l s, ∀ x ∈ W₀, H l (s, x) ∈ W₁)
    (hH : Continuous fun p : unitInterval × (unitInterval × M) ↦ H p.1 p.2) :
    Continuous fun p : unitInterval × (unitInterval × W₀) ↦
      (D₀.evalHomotopy.symm.trans (Hj.trans (((ContinuousMap.Homotopy.refl φ₁).comp
        ((H p.1).mapsToRestrict hg (hΦ p.1) (hHW p.1))).trans
          (D₁.evalHomotopy.compContinuousMap ((Φ.curry p.1).mapsToRestrict (hΦ p.1)))))) p.2 := by
  let K₁ (l : unitInterval) := (ContinuousMap.Homotopy.refl φ₁).comp
    ((H l).mapsToRestrict hg (hΦ l) (hHW l))
  let K₂ (l : unitInterval) := D₁.evalHomotopy.compContinuousMap ((Φ.curry l).mapsToRestrict (hΦ l))
  have hH' : Continuous fun p : unitInterval × (unitInterval × W₀) ↦
      (H p.1).mapsToRestrict hg (hΦ p.1) (hHW p.1) p.2 :=
    continuous_induced_rng.2 <| by
      simp only [comp_def, ContinuousMap.Homotopy.coe_mapsToRestrict_apply]
      exact hH.comp (f := fun p : unitInterval × (unitInterval × W₀) ↦
        (p.1, (p.2.1, (p.2.2 : M)))) (by fun_prop)
  have hΦ' : Continuous fun p : unitInterval × (unitInterval × W₀) ↦
      (Φ.curry p.1).mapsToRestrict (hΦ p.1) p.2.2 :=
    continuous_induced_rng.2 <| by
      simp only [comp_def, ContinuousMap.coe_mapsToRestrict_apply, ContinuousMap.curry_apply]
      fun_prop
  have hK₁ : Continuous fun p : unitInterval × (unitInterval × W₀) ↦ K₁ p.1 p.2 := by
    simp only [K₁, ContinuousMap.Homotopy.comp_apply, ContinuousMap.Homotopy.refl_apply]
    exact φ₁.continuous.comp hH'
  have hK₂ : Continuous fun p : unitInterval × (unitInterval × W₀) ↦ K₂ p.1 p.2 := by
    simp only [K₂, ContinuousMap.Homotopy.compContinuousMap_apply]
    exact D₁.evalHomotopy.continuous.comp (continuous_snd.fst.prodMk hΦ')
  have hK := Continuous.homotopy_trans (F := fun _ : unitInterval ↦ Hj)
    (G := fun l ↦ (K₁ l).trans (K₂ l)) ((map_continuous Hj).comp continuous_snd)
    (hK₁.homotopy_trans hK₂)
  exact Continuous.homotopy_trans (F := fun _ : unitInterval ↦ D₀.evalHomotopy.symm)
    (G := fun l ↦ Hj.trans ((K₁ l).trans (K₂ l)))
    ((map_continuous D₀.evalHomotopy.symm).comp continuous_snd) hK

/-- **Direct cocycles joined by a Morse–Smale homotopy are compared by a parametrized cocycle.** Let
`T` and `T'` be direct map data along the same map `g` and homotopy `Hj`. Let `Ψ` be a Morse–Smale
homotopy of class `C¹`, and let `G` be a homotopy from `(l, x) ↦ g x` to `(l, x) ↦ Ψ l x` through
maps sending `[0, 1] × W₀` into `W₁`, whose slices at `l = 0` and `l = 1` are the recorded
homotopies from `g` to the Morse–Smale maps of `T` and `T'`. Then a parametrized cocycle compares
the direct cocycles of `T` and `T'`. -/
theorem nonempty_parametrizedCocycle_of_homotopy (T T' : D₀.DirectMapDatum D₁ Hj)
    {Ψ : ℝ → M → M'} (hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') 1 (uncurry Ψ))
    (hMS : IsAdaptedPseudoGradient.IsParametrizedMorseSmaleMap D₀.isAdapted D₁.isAdapted Ψ)
    {Φ : C(unitInterval × M, M')} (hΨΦ : ∀ (l : unitInterval) x, Ψ l x = Φ (l, x))
    (G : (g.comp .snd : C(unitInterval × M, M')).Homotopy Φ)
    (hG : ∀ s l, ∀ x ∈ W₀, G (s, (l, x)) ∈ W₁)
    (hG₀ : ∀ s x, G (s, (0, x)) = T.mapHomotopy (s, x))
    (hG₁ : ∀ s x, G (s, (1, x)) = T'.mapHomotopy (s, x)) :
    Nonempty (ParametrizedCocycle T.cocycle T'.cocycle) := by
  have hΦ (l : unitInterval) : MapsTo (Φ.curry l) W₀ W₁ := fun x hx ↦ by
    simpa using hG 1 l x hx
  -- The homotopies from `g` to `Ψ l`, from which the homotopies of evaluation maps are built.
  let H (l : unitInterval) : g.Homotopy (Φ.curry l) :=
    { toFun p := G (p.1, (l, p.2))
      map_zero_left x := by simp
      map_one_left x := by simp }
  let K (l : unitInterval) := D₀.evalHomotopy.symm.trans (Hj.trans
    (((ContinuousMap.Homotopy.refl φ₁).comp ((H l).mapsToRestrict hg (hΦ l) fun s ↦ hG s l)).trans
      (D₁.evalHomotopy.compContinuousMap ((Φ.curry l).mapsToRestrict (hΦ l)))))
  have hK := continuous_trans_family (D₀ := D₀) (D₁ := D₁) (Hj := Hj) hΦ (H := H)
    (fun l s ↦ hG s l) (G.continuous.comp
      (f := fun p : unitInterval × (unitInterval × M) ↦ (p.2.1, (p.1, p.2.2))) (by fun_prop))
  -- The Morse–Smale maps of `T` and `T'` are the ends of the homotopy.
  obtain ⟨φ, hφ, hφW, h, hhW, ⟨hφMS, C, hC⟩⟩ := T
  obtain ⟨φ', hφ', hφW', h', hhW', ⟨hφMS', C', hC'⟩⟩ := T'
  obtain rfl : φ = Φ.curry 0 := ContinuousMap.ext fun x ↦ by simpa using (hG₀ 1 x).symm
  obtain rfl : φ' = Φ.curry 1 := ContinuousMap.ext fun x ↦ by simpa using (hG₁ 1 x).symm
  obtain rfl : h = H 0 := ContinuousMap.Homotopy.ext fun p ↦ (hG₀ p.1 p.2).symm
  obtain rfl : h' = H 1 := ContinuousMap.Homotopy.ext fun p ↦ (hG₁ p.1 p.2).symm
  have h0 : Ψ 0 = Φ.curry 0 := funext fun x ↦ by simpa using hΨΦ 0 x
  have h1 : Ψ 1 = Φ.curry 1 := funext fun x ↦ by simpa using hΨΦ 1 x
  obtain ⟨μ₀, hμ₀, hS₀⟩ := (D₀.isAdapted.representsFundamentalClasses_iff D₀.level_ne).1
    D₀.representsFundamentalClasses
  obtain ⟨μ₁, hμ₁, hS₁⟩ := (D₁.isAdapted.representsFundamentalClasses_iff D₁.level_ne).1
    D₁.representsFundamentalClasses
  obtain ⟨ν₀, hν₀, hT₀⟩ :=
    (D₀.isAdapted.continuationRepresentsFundamentalClasses_iff _ D₁.isAdapted D₁.isMorse
      D₀.level_ne D₁.level_ne).1 hC
  obtain ⟨ν₁, hν₁, hT₁⟩ :=
    (D₀.isAdapted.continuationRepresentsFundamentalClasses_iff _ D₁.isAdapted D₁.isMorse
      D₀.level_ne D₁.level_ne).1 hC'
  obtain ⟨-, -, η, -⟩ := hMS.exists_parametrizedChainSystem_isRepresenting hΨΦ (h0 ▸ hφMS)
    (h1 ▸ hφMS') D₀.isMorseSmale D₁.isMorseSmale D₀.isMorse D₀.level_ne D₁.level_ne
    D₀.subset_closure_range_level D₁.subset_closure_range_level hΨ k hμ₀ hS₀ hμ₁ hS₁
    (fun x r _ ↦ hν₀ x r) hT₀ (fun x r _ ↦ hν₁ x r) hT₁
  simp only [cocycle_def, evalHomotopy_def]
  exact ⟨D₀.isAdapted.regionParametrizedTrackCocycle D₁.isAdapted D₁.isMorse D₀.isSublevelSaturated
    D₁.isSublevelSaturated D₀.isMorseSmale D₁.isMorseSmale D₀.isMorse D₀.level_ne D₁.level_ne
    D₀.subset_closure_range_level D₁.subset_closure_range_level D₀.eval_eq D₁.eval_eq Φ hΦ K hK η⟩

/-! ### Independence -/

/-- A direct map datum with a constant homotopy put behind the homotopy from `g` to its Morse–Smale
map. -/
private def transRefl (T : D₀.DirectMapDatum D₁ Hj) : D₀.DirectMapDatum D₁ Hj :=
  { T with
    mapHomotopy := T.mapHomotopy.trans (.refl T.map)
    mapHomotopy_mem := ContinuousMap.Homotopy.trans_apply_mem
      (S := fun x ↦ {y | x ∈ W₀ → y ∈ W₁}) T.mapHomotopy_mem
      fun _ _ hx ↦ by simpa using T.mapsTo hx }

omit [DecidablePred (· ∈ W₀)] [DecidablePred (· ∈ W₁)] in
/-- The homotopy of `T.transRefl` is that of `T` followed by a constant homotopy. -/
private theorem transRefl_mapHomotopy_apply (T : D₀.DirectMapDatum D₁ Hj)
    (p : unitInterval × M) : T.transRefl.mapHomotopy p = T.mapHomotopy.trans (.refl T.map) p :=
  rfl

/-- Putting a constant homotopy behind the homotopy of a direct map datum changes its direct cocycle
by a parametrized cocycle. -/
private theorem nonempty_parametrizedCocycle_transRefl (T : D₀.DirectMapDatum D₁ Hj) :
    Nonempty (ParametrizedCocycle T.cocycle T.transRefl.cocycle) := by
  have hΨ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E') 1 (uncurry fun _ : ℝ ↦ (T.map : M → M')) :=
    (T.contMDiff_map.of_le (by simp)).comp contMDiff_snd
  -- At the parameter `l`, the homotopy is run at the speed `1 + l`, and stops at its end.
  let r : C(unitInterval × unitInterval, unitInterval) :=
    ⟨fun p ↦ projIcc 0 1 zero_le_one (p.1 * (1 + p.2)), by fun_prop⟩
  refine T.nonempty_parametrizedCocycle_of_homotopy T.transRefl hΨ
    (IsAdaptedPseudoGradient.isParametrizedMorseSmaleMap_of_isMorseSmaleMap
      (fun _ _ ↦ T.continuation.isMorseSmaleMap) fun z _ ↦ (hΨ z).mdifferentiableAt one_ne_zero)
    (Φ := T.map.comp .snd) (fun _ _ ↦ rfl)
    { toFun p := T.mapHomotopy (r (p.1, p.2.1), p.2.2)
      map_zero_left p := by simp [r]
      map_one_left p := ?_ } (fun s l x hx ↦ T.mapHomotopy_mem _ x hx) (fun s x ↦ ?_) fun s x ↦ ?_
  · have h : r (1, p.1) = 1 := projIcc_of_right_le zero_le_one (by simp [unitInterval.nonneg p.1])
    simp [h]
  · have h : r (s, 0) = s := by simp [r]
    exact congrArg (fun t ↦ T.mapHomotopy (t, x)) h
  · rw [transRefl_mapHomotopy_apply, ContinuousMap.Homotopy.trans_apply]
    split_ifs with hs
    · refine congrArg (fun t ↦ T.mapHomotopy (t, x)) (Subtype.ext ?_)
      have h : (s : ℝ) * (1 + 1) ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [unitInterval.nonneg s], by simp only at hs; linarith⟩
      simp only [r, ContinuousMap.coe_mk, Icc.coe_one]
      rw [projIcc_of_mem _ h]
      simp only
      ring
    · have h : r (s, 1) = 1 := projIcc_of_right_le zero_le_one (by
        simp only [not_le, Icc.coe_one] at hs ⊢
        linarith)
      exact (congrArg (fun t ↦ T.mapHomotopy (t, x)) h).trans (by simp)

/-- **The direct cocycles of two direct map data with normalized homotopies are compared by a
parametrized cocycle.** The Morse–Smale maps of `T` and `T'` are joined by the homotopies from `g`,
and this homotopy can be perturbed to a Morse–Smale one relative to its ends. -/
private theorem nonempty_parametrizedCocycle_transRefl_transRefl (T T' : D₀.DirectMapDatum D₁ Hj)
    (hW₁ : IsOpen W₁)
    (hfr : ∀ x ∈ frontier W₁, mfderiv 𝓘(ℝ, E') 𝓘(ℝ) D₁.morseFunction x ≠ 0) :
    Nonempty (ParametrizedCocycle T.transRefl.cocycle T'.transRefl.cocycle) := by
  obtain ⟨Q, hQ₀, hQ₁, hQ⟩ := T.mapHomotopy.exists_homotopy_symm_trans T'.mapHomotopy
  have hQW (s l : unitInterval) (x : M) (hx : x ∈ W₀) : Q (s, (l, x)) ∈ W₁ := by
    obtain ⟨r, h | h⟩ := hQ s l x
    exacts [h ▸ T.mapHomotopy_mem r x hx, h ▸ T'.mapHomotopy_mem r x hx]
  obtain ⟨Ψ, Φ, hΨ, hΨΦ, hMS, ⟨R⟩⟩ :=
    IsAdaptedPseudoGradient.exists_isParametrizedMorseSmaleMap_mapsTo_homotopicWith D₀.isAdapted
      D₁.isAdapted D₀.isMorse D₁.isMorse hW₁ D₁.isSublevelSaturated hfr T.contMDiff_map
      T'.contMDiff_map T.mapsTo_closure T'.mapsTo_closure
      (T.mapHomotopy.symm.trans T'.mapHomotopy) fun l x hx ↦ by simpa using hQW 1 l x hx
  refine T.transRefl.nonempty_parametrizedCocycle_of_homotopy T'.transRefl (hΨ.of_le (by simp)) hMS
    hΨΦ (Q.trans R.toHomotopy) (fun s l x hx ↦ ?_) (fun s x ↦ ?_) fun s x ↦ ?_
  · exact ContinuousMap.Homotopy.trans_apply_mem (S := fun q ↦ {y | q.2 ∈ W₀ → y ∈ W₁})
      (fun s q ↦ hQW s q.1 q.2) (fun s q ↦ (R.prop s).2.2 q.1 q.2) s (l, x) hx
  · simp only [transRefl_mapHomotopy_apply, ContinuousMap.Homotopy.trans_apply]
    split_ifs
    exacts [hQ₀ _ x, (R.prop _).1 x]
  · simp only [transRefl_mapHomotopy_apply, ContinuousMap.Homotopy.trans_apply]
    split_ifs
    exacts [hQ₁ _ x, (R.prop _).2.1 x]

/-- **The direct map between DG Morse data does not depend on the choices, up to chain homotopy.**
Let `W₁` be open, with no critical point of the Morse function of `D₁` on its frontier, and let `T`
and `T'` be direct map data from `D₀` to `D₁` along the same map `g` and the same homotopy `Hj`.
Their Morse–Smale maps, homotopies and chain systems can differ. Then their direct maps are chain
homotopic, for every DG local system `𝓕`. -/
theorem nonempty_homotopy_hom_app (T T' : D₀.DirectMapDatum D₁ Hj) (hW₁ : IsOpen W₁)
    (hfr : ∀ x ∈ frontier W₁, mfderiv 𝓘(ℝ, E') 𝓘(ℝ) D₁.morseFunction x ≠ 0)
    (𝓕 : DGLocalSystem.{uM} Y y₀ k) : Nonempty (Homotopy (T.hom.app 𝓕) (T'.hom.app 𝓕)) := by
  obtain ⟨η⟩ := T.nonempty_parametrizedCocycle_transRefl
  obtain ⟨η'⟩ := T'.nonempty_parametrizedCocycle_transRefl
  obtain ⟨ζ⟩ := T.nonempty_parametrizedCocycle_transRefl_transRefl T' hW₁ hfr
  rw [hom_app, hom_app]
  exact ⟨(η.homotopy 𝓕.isDGRightModule).symm.trans
    ((ζ.homotopy 𝓕.isDGRightModule).symm.trans (η'.homotopy 𝓕.isDGRightModule))⟩

/-- **The map in homology induced by the direct map between DG Morse data does not depend on the
choices.** Let `W₁` be open, with no critical point of the Morse function of `D₁` on its frontier,
and let `T` and `T'` be direct map data from `D₀` to `D₁` along the same map `g` and the same
homotopy `Hj`. Their Morse–Smale maps, homotopies and chain systems can differ. Then their direct
maps induce the same map in homology, for every DG local system `𝓕`. -/
theorem homologyMap_hom_app_eq (T T' : D₀.DirectMapDatum D₁ Hj) (hW₁ : IsOpen W₁)
    (hfr : ∀ x ∈ frontier W₁, mfderiv 𝓘(ℝ, E') 𝓘(ℝ) D₁.morseFunction x ≠ 0)
    (𝓕 : DGLocalSystem.{uM} Y y₀ k) (n : ℤ) :
    HomologicalComplex.homologyMap (T.hom.app 𝓕) n =
      HomologicalComplex.homologyMap (T'.hom.app 𝓕) n :=
  let ⟨h⟩ := T.nonempty_homotopy_hom_app T' hW₁ hfr 𝓕
  h.homologyMap_eq n

end DirectMapDatum

end DGMorseRegionDatum

end TauCeti
