/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.DirectMap
public import TauCeti.Topology.Homotopy.Homotopic.Homotopy
import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.DirectMap.Independence
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Parametrized.Perturbation
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Parametrized.Representing
import TauCeti.Topology.Homotopy.Family
import TauCeti.Topology.Homotopy.Trans

/-!
# Independence of the direct maps between DG Morse data

This file proves, with coefficients in a ring whose only unit is `1`, such as `ZMod 2`, that the two
kinds of direct maps between DG Morse data (`TauCeti.DGMorseRegionDatum`) do not depend on auxiliary
choices up to chain homotopy: the direct map of a direct map datum
(`TauCeti.DGMorseRegionDatum.DirectMapDatum`) and that of a direct datum
(`TauCeti.DGMorseRegionDatum.DirectDatum`). The two kinds of direct maps are not compared.

## Direct map data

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

## Direct data

Let `D₀` and `D₁` be DG Morse data (`TauCeti.DGMorseRegionDatum`) of regions `W₀` and `W₁` with
maps `φ₀ : W₀ → Y` and `φ₁ : W₁ → Y`, let `j : W₀ → W₁` be a map and let `K` be a homotopy from `φ₀`
to `φ₁ ∘ j`. The direct map of a direct datum `T` along `j`
(`TauCeti.DGMorseRegionDatum.DirectDatum.hom`) depends on a Morse–Smale map `ψ`, a homotopy from `j`
to `ψ`, a marked homotopy and a continuation chain system. With coefficients in a ring whose only
unit is `1`, the last two choices do not matter up to chain homotopy, and the homotopies matter only
up to homotopy relative to their ends.

Two direct data `T` and `T'` with the same Morse–Smale map have chain homotopic direct maps, for the
homotopies `K` and `K'`, as soon as the homotopies of evaluation maps that they define
(`TauCeti.DGMorseRegionDatum.DirectDatum.evalHomotopy`) are homotopic relative to their ends
(`TauCeti.DGMorseRegionDatum.DirectDatum.nonempty_homotopy_hom_app`), in particular if `K` is
homotopic to `K'` and the homotopy from `j` to `ψ` recorded by `T` to the one recorded by `T'`
(`TauCeti.DGMorseRegionDatum.DirectDatum.homotopic_evalHomotopy`). So they induce the same map in
homology (`TauCeti.DGMorseRegionDatum.DirectDatum.homologyMap_hom_app_eq`).

The dependence on the Morse–Smale map `ψ` within its homotopy class is not treated here.

## Main results

In the namespace `TauCeti.DGMorseRegionDatum.DirectMapDatum`:

* `nonempty_parametrizedCocycle_of_homotopy`: a Morse–Smale homotopy between the maps of two direct
  map data, with a compatible family of homotopies from `g`, gives a parametrized cocycle between
  their direct cocycles.
* `nonempty_homotopy_hom_app`: the direct maps of two direct map data are chain homotopic.
* `homologyMap_hom_app_eq`: they induce the same map in homology.

In the namespace `TauCeti.DGMorseRegionDatum.DirectDatum`:

* `homotopic_evalHomotopy`: the homotopy of evaluation maps depends on the recorded homotopies only
  up to homotopy relative to the ends.
* `nonempty_homotopy_hom_app`: direct data with the same Morse–Smale map and homotopic homotopies of
  evaluation maps have chain homotopic direct maps.
* `homologyMap_hom_app_eq`: so they induce the same map in homology.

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
  -- The concatenation with a constant homotopy is a reparametrization by `c`. At the parameter `l`,
  -- the time is moved towards its image under `c`.
  let c (s : unitInterval) : unitInterval :=
    ⟨Path.Homotopy.transReflReparamAux s, Path.Homotopy.transReflReparamAux_mem_I s⟩
  have hc : Continuous c := by fun_prop
  have hc₀ : c 0 = 0 := Subtype.ext Path.Homotopy.transReflReparamAux_zero
  have hc₁ : c 1 = 1 := Subtype.ext Path.Homotopy.transReflReparamAux_one
  refine T.nonempty_parametrizedCocycle_of_homotopy T.transRefl hΨ
    (IsAdaptedPseudoGradient.isParametrizedMorseSmaleMap_of_isMorseSmaleMap
      (fun _ _ ↦ T.continuation.isMorseSmaleMap) fun z _ ↦ (hΨ z).mdifferentiableAt one_ne_zero)
    (Φ := T.map.comp .snd) (fun _ _ ↦ rfl)
    { toFun p := T.mapHomotopy (Icc.convexComb p.1 (c p.1) p.2.1, p.2.2)
      map_zero_left p := by simp [hc₀]
      map_one_left p := by simp [hc₁] }
    (fun s l x hx ↦ T.mapHomotopy_mem _ x hx)
    (fun s x ↦ congrArg (fun t ↦ T.mapHomotopy (t, x)) (Icc.convexComb_zero s (c s))) fun s x ↦ ?_
  have h : T.mapHomotopy (c s, x) = T.transRefl.mapHomotopy (s, x) := by
    rw [transRefl_mapHomotopy_apply, ← ContinuousMap.Homotopy.evalAt_apply,
      ← ContinuousMap.Homotopy.evalAt_apply, ContinuousMap.Homotopy.evalAt_trans]
    exact (congrArg (· s) (Path.Homotopy.trans_refl_reparam (T.mapHomotopy.evalAt x))).symm
  exact (congrArg (fun t ↦ T.mapHomotopy (t, x)) (Icc.convexComb_one s (c s))).trans h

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

namespace DirectDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M]
  [T2Space M] {W₀ : Set M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') ∞ M']
  [CompactSpace M'] [T2Space M'] {W₁ : Set M'}
  {Y : Type*} [TopologicalSpace Y] {φ₀ : C(W₀, Y)} {φ₁ : C(W₁, Y)} {y₀ : Y} {k : Type} [CommRing k]
  {D₀ : DGMorseRegionDatum E φ₀ y₀ k} {D₁ : DGMorseRegionDatum E' φ₁ y₀ k} {j : C(W₀, W₁)}
  [DecidablePred (· ∈ W₀)] {T T' : DirectDatum D₀ D₁ j} {K K' : φ₀.Homotopy (φ₁.comp j)}

/-! ### Direct data with the same Morse–Smale map -/

/-- The restrictions to the regions of the Morse–Smale maps of two direct data agree if the
Morse–Smale maps do. -/
theorem mapsToRestrict_eq (hT : T.toMap = T'.toMap) :
    T.toMap.mapsToRestrict T.mapsTo = T'.toMap.mapsToRestrict T'.mapsTo := by
  congr 1

/-- **The homotopy of evaluation maps depends on the recorded homotopies only up to homotopy.** Let
`T` and `T'` be direct data with the same Morse–Smale map `ψ`. If the homotopies `K` and `K'` from
`φ₀` to `φ₁ ∘ j` are homotopic relative to their ends, and so are the homotopies from `j` to `ψ`
recorded by `T` and `T'`, then the homotopies between the evaluation maps of `D₀` and `D₁` that they
define are homotopic relative to their ends. -/
theorem homotopic_evalHomotopy (hT : T.toMap = T'.toMap)
    (hH : (T.homotopyMap.cast rfl (mapsToRestrict_eq hT)).Homotopic T'.homotopyMap)
    (hK : K.Homotopic K') :
    ((T.evalHomotopy K).cast rfl (congrArg D₁.eval.comp (mapsToRestrict_eq hT))).Homotopic
      (T'.evalHomotopy K') := by
  obtain ⟨ψ⟩ := T
  obtain ⟨ψ'⟩ := T'
  obtain rfl : ψ = ψ' := hT
  rw [evalHomotopy_def, evalHomotopy_def]
  exact .hcomp (.refl _) (.hcomp hK (.hcomp (hH.refl_comp φ₁) (.refl _)))

variable [DecidablePred (· ∈ W₁)] [DecidableEq (criticalPoints 𝓘(ℝ, E) D₀.morseFunction)]
  [Subsingleton kˣ]

/-- **The direct map does not depend on the chain-level choices, and depends on the homotopies only
up to homotopy.** Let the coefficient ring have `1` as its only unit, such as `ZMod 2`. Let `T` and
`T'` be direct data from `D₀` to `D₁` with the same Morse–Smale map, with any marked homotopies and
any continuation chain systems representing the fundamental classes. If the homotopies of evaluation
maps defined by `T` and `K` and by `T'` and `K'` are homotopic relative to their ends, then the two
direct maps are chain homotopic, for every DG local system. -/
theorem nonempty_homotopy_hom_app (hT : T.toMap = T'.toMap)
    (hK : ((T.evalHomotopy K).cast rfl
      (congrArg D₁.eval.comp (mapsToRestrict_eq hT))).Homotopic (T'.evalHomotopy K'))
    (𝓕 : DGLocalSystem.{uM} Y y₀ k) :
    Nonempty (Homotopy ((T.hom K).app 𝓕) ((T'.hom K').app 𝓕)) := by
  obtain ⟨ψ, hψ, hW, H, hy, Tm, hMS, C, hC⟩ := T
  obtain ⟨ψ', hψ', hW', H', hy', Tm', hMS', C', hC'⟩ := T'
  obtain rfl : ψ = ψ' := hT
  obtain ⟨ν, hν, hC⟩ :=
    (D₀.isAdapted.continuationRepresentsFundamentalClasses_iff ψ D₁.isAdapted D₁.isMorse _ _).1 hC
  obtain ⟨ν', hν', hC'⟩ :=
    (D₀.isAdapted.continuationRepresentsFundamentalClasses_iff ψ D₁.isAdapted D₁.isMorse _ _).1 hC'
  -- The fundamental classes are unique, so the two chain systems represent the same classes.
  obtain rfl : ν = ν' := funext₂ fun x y ↦
    (hMS.existsUnique_isFundamentalClassRel D₀.isMorseSmale D₁.isMorseSmale D₀.isMorse hψ
      D₀.level_ne D₁.level_ne k (D₀.subset_closure_range_level x)
      fun w ↦ D₁.subset_closure_range_level w y).unique (hν x y) (hν' x y)
  obtain ⟨η⟩ := hMS.nonempty_parametrizedCocycle_regionCollapseCocycle_comp hψ
    D₀.isSublevelSaturated D₁.isSublevelSaturated hW D₀.isMorseSmale D₁.isMorseSmale D₀.isMorse
    D₀.level_ne D₁.level_ne D₀.subset_closure_range_level D₁.subset_closure_range_level D₀.eval_eq
    hy D₁.eval_eq hC' hC Tm' Tm hK.symm
  have h := η.homotopy 𝓕.isDGRightModule
  rw [ContinuationCocycle.continuationHom_comp, ContinuationCocycle.continuationHom_comp] at h
  rw [hom_app, hom_app, IsAdaptedPseudoGradient.dgMorseRegionComplexCollapseHom_def,
    IsAdaptedPseudoGradient.dgMorseRegionComplexCollapseHom_def]
  -- The complexes of `h` are the twisted complexes of the Barraud–Cornea cocycles, which are the
  -- DG Morse complexes of `D₀` and `D₁` by `complexFunctor_eq_twistedCochainComplexFunctor` and
  -- `IsAdaptedPseudoGradient.dgMorseRegionComplex_def` (both `rfl`). The types of the goal and of
  -- `h` depend on these complexes, so the identification is made by `exact` rather than `rw`.
  exact ⟨h⟩

/-- **The direct maps of two direct data with the same Morse–Smale map agree in homology**, for
homotopies of evaluation maps which are homotopic relative to their ends and coefficients in a ring
whose only unit is `1`. -/
theorem homologyMap_hom_app_eq (hT : T.toMap = T'.toMap)
    (hK : ((T.evalHomotopy K).cast rfl
      (congrArg D₁.eval.comp (mapsToRestrict_eq hT))).Homotopic (T'.evalHomotopy K'))
    (𝓕 : DGLocalSystem.{uM} Y y₀ k) (n : ℤ) :
    HomologicalComplex.homologyMap ((T.hom K).app 𝓕) n =
      HomologicalComplex.homologyMap ((T'.hom K').app 𝓕) n :=
  let ⟨h⟩ := nonempty_homotopy_hom_app hT hK 𝓕
  h.homologyMap_eq n

end DirectDatum

end DGMorseRegionDatum

end TauCeti
