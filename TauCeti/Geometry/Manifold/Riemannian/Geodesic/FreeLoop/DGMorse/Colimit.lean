/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.DG.Sublevel.Region.Datum.DirectMap
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.Basic
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Homology.ShortComplex.Colimit
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Levels
import TauCeti.Geometry.Manifold.Morse.Stable.Continuation.Approximation
import TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.IntegralRepresenting

/-!
# DG Morse homology of the free loop space

Let `M` be a closed Riemannian manifold, `r` a radius at which every tangent ball is a normal
domain, `c > 0` a cut-off with `√(2c) < r`, and `γ₀` a free loop, for instance a constant loop. The
energy carriers `{E < c} ⊆ Mⁿ⁺¹` are finite-dimensional approximations of the free loop space `𝓛M`,
through the closed broken geodesics, and repeating the base vertex,
`ιⁿ(q₀, …, qₙ) = (q₀, q₀, q₁, …, qₙ)`, maps each of them to the next without changing the broken
geodesic. This file defines the DG Morse homology of the component of `γ₀` in `𝓛M`, with
coefficients in a DG local system on `(𝓛M, γ₀)`, as the colimit of the DG Morse homologies of the
parts of the carriers over this component (`TauCeti.Manifold.freeLoopRegion`). For `γ₀` constant
this is the DG Morse homology of the space `𝓛₀M` of contractible loops.

A **DG Morse datum of the free loop space** (`TauCeti.Manifold.FreeLoopDGMorseDatum`) consists of a
DG Morse datum of the region at each stage and of a direct datum along `ιⁿ` between consecutive
stages. The map `ιⁿ` is not transverse to the stable manifolds in general, so a direct datum
replaces it by a Morse–Smale map `ψⁿ` homotopic to it through maps between the regions. The direct
maps form a sequence of functors of the DG local system
(`TauCeti.Manifold.FreeLoopDGMorseDatum.complexSequence`). Its colimit is the **DG Morse complex of
the free loop space** (`TauCeti.Manifold.FreeLoopDGMorseDatum.complexFunctor`), whose homology is
the colimit of the DG Morse homologies of the stages
(`TauCeti.Manifold.FreeLoopDGMorseDatum.homologyIso`).

The evaluation maps `θⁿ` of the stages are only homotopic to the broken geodesic maps, and the
direct maps use the homotopies

`θⁿ ∼ geoⁿ = geoⁿ⁺¹ ∘ ιⁿ ∼ geoⁿ⁺¹ ∘ ψⁿ ∼ θⁿ⁺¹ ∘ ψⁿ`

recorded in the data. An arbitrary homotopy from `θⁿ` to `θⁿ⁺¹ ∘ ψⁿ` would not do: two of them
differ by an action of loops in `𝓛M`, and there is no reason that these actions extend compatibly
to the later stages.

With coefficients in a ring whose only unit is `1`, such as `ZMod 2`, DG Morse data exist for every
closed Riemannian manifold and every `γ₀`
(`TauCeti.Manifold.exists_nonempty_freeLoopDGMorseDatum`), at a level `c` in any prescribed interval
`(a, b)` with `0 ≤ a` and `2 b ≤ r²`
(`TauCeti.Manifold.exists_freeLoopDGMorseDatum`). The independence of the homology from the datum is
not proved here.

The file `TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.DGMorse.DirectLimit` constructs the
DG Morse homology as a direct limit of homologies, along direct maps which evaluate continuation
configurations along the track of a homotopy of evaluation maps, for coefficients in a ring whose
only unit is `1` (`TauCeti.Manifold.FreeLoopDGMorseSystem`). Here the colimit is taken on the level
of complexes, and the definitions allow any commutative ring. The two constructions are not compared
here.

## Main definitions

* `TauCeti.Manifold.FreeLoopDGMorseDatum`: a DG Morse datum of the free loop space.
* `TauCeti.Manifold.FreeLoopDGMorseDatum.complexSequence`: the sequence of the DG Morse complexes of
  its stages, as functors of the DG local system.
* `TauCeti.Manifold.FreeLoopDGMorseDatum.complexFunctor`: the DG Morse complex of the free loop
  space, the colimit of this sequence.

## Main results

* `TauCeti.Manifold.exists_isMorseSmaleMap_homotopic_repeatFirstVertex`: a Morse–Smale map
  homotopic to `ιⁿ` through maps between the regions.
* `TauCeti.Manifold.exists_freeLoopDGMorseDatum`,
  `TauCeti.Manifold.exists_nonempty_freeLoopDGMorseDatum`: existence of DG Morse data.
* `TauCeti.Manifold.FreeLoopDGMorseDatum.homologyIso`: the DG Morse homology of the free loop space
  is the colimit of the DG Morse homologies of the stages.
* `TauCeti.Manifold.FreeLoopDGMorseDatum.quasiIso_complexFunctor_map`: invariance under
  quasi-isomorphisms of DG local systems.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 13, Propositions 13.2.2
  and 13.2.3 and Definition 13.3.1.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §4.3.
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Metric Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

universe uM

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M] {r : ℝ}

/-! ### Morse–Smale maps homotopic to the repetition of the base vertex -/

/-- **Repeating the base vertex is homotopic to a Morse–Smale map, over every set of components of
the free loop space.** Let `S` be a union of path components of `𝓛M`, and let `f₀` and `f₁` be Morse
functions on `Mⁿ⁺¹` and `Mⁿ⁺²` with adapted pseudo-gradients, such that `f₁` has the energy carrier
as strict sublevel at a regular value. Then there is a smooth Morse–Smale map `ψ` which sends the
region over `S` in `Mⁿ⁺¹` to the one in `Mⁿ⁺²` and is homotopic to `ιⁿ` through maps between these
regions. -/
theorem exists_isMorseSmaleMap_homotopic_repeatFirstVertex
    (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r)) {c : ℝ} (hc : √(2 * c) < r) {n : ℕ}
    {S : Set (MooreFreeLoopSpace M)} (hS : ∀ γ ∈ S, pathComponent γ ⊆ S)
    {f₀ : VertexManifold I M n → ℝ} {f₁ : VertexManifold I M (n + 1) → ℝ}
    {X₀ : (x : VertexManifold I M n) → TangentSpace 𝓘(ℝ, Fin (n + 1) → E) x}
    {X₁ : (x : VertexManifold I M (n + 1)) → TangentSpace 𝓘(ℝ, Fin (n + 2) → E) x}
    (hX₀ : IsAdaptedPseudoGradient f₀ X₀) (hX₁ : IsAdaptedPseudoGradient f₁ X₁)
    (hf₀ : IsMorse 𝓘(ℝ, Fin (n + 1) → E) f₀) (hf₁ : IsMorse 𝓘(ℝ, Fin (n + 2) → E) f₁) {b : ℝ}
    (hb : IsRegularValue 𝓘(ℝ, Fin (n + 2) → E) 𝓘(ℝ) f₁ b)
    (hlt : {q | f₁ q < b} =
      (BoundarylessModel.homeomorph _ _).symm ⁻¹' cyclicDiscreteEnergyStrictSublevel 1 c) :
    ∃ ψ : C(VertexManifold I M n, VertexManifold I M (n + 1)),
      ContMDiff 𝓘(ℝ, Fin (n + 1) → E) 𝓘(ℝ, Fin (n + 2) → E) ∞ ψ ∧
      IsAdaptedPseudoGradient.IsMorseSmaleMap hX₀ hX₁ ψ ∧
      ∃ hψ : MapsTo ψ (freeLoopRegion hr hc n S) (freeLoopRegion hr hc (n + 1) S),
        ((repeatFirstVertex I M n).mapsToRestrict
          (mapsTo_repeatFirstVertex_freeLoopRegion hr hc n S)).Homotopic
            (ψ.mapsToRestrict hψ) := by
  obtain ⟨ψ, hψ, hMS, F, hF⟩ := IsAdaptedPseudoGradient.exists_isMorseSmaleMap_homotopy_apply_lt
    hX₀ hX₁ hf₀ hf₁ (repeatFirstVertex I M n) hb
  -- Along the homotopy, a tuple of the region stays in the energy carrier, hence in the region.
  have hmem (q : VertexManifold I M n) (hq : q ∈ freeLoopRegion hr hc n S) (s : unitInterval) :
      F (s, q) ∈ freeLoopRegion hr hc (n + 1) S := by
    have hq' := mapsTo_repeatFirstVertex_freeLoopRegion hr hc n S hq
    have hlt' : f₁ (repeatFirstVertex I M n q) < b :=
      hlt.symm.subset ((mem_freeLoopRegion hr hc).1 hq').choose
    obtain ⟨p⟩ := PathConnectedSpace.joined (0 : unitInterval) s
    -- The path `t ↦ F (p t, q)` joins `ιⁿ q` to `F (s, q)` inside the sublevel `{f₁ < b}`.
    have hjoin : JoinedIn {q | f₁ q < b} (repeatFirstVertex I M n q) (F (s, q)) := by
      refine ⟨(p.map (f := fun s ↦ F (s, q)) (by fun_prop)).cast (F.map_zero_left q).symm rfl,
        fun t ↦ ?_⟩
      simpa using hF _ q hlt'
    rw [hlt] at hjoin
    exact mem_freeLoopRegion_of_joinedIn hr hc hS hjoin hq'
  have hmaps : MapsTo ψ (freeLoopRegion hr hc n S) (freeLoopRegion hr hc (n + 1) S) :=
    fun q hq ↦ by simpa using hmem q hq 1
  exact ⟨ψ, hψ, hMS, hmaps, ⟨{
    toFun := fun p ↦ ⟨F (p.1, p.2), hmem _ p.2.property p.1⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun q ↦ Subtype.ext <| (F.map_zero_left _).trans
      (ContinuousMap.coe_mapsToRestrict_apply _ _ q).symm
    map_one_left := fun q ↦ Subtype.ext <| (F.map_one_left _).trans
      (ContinuousMap.coe_mapsToRestrict_apply ψ hmaps q).symm }⟩⟩

/-! ### DG Morse data of the free loop space -/

open scoped Classical in
/-- **A DG Morse datum of the free loop space**, for a cut-off `c > 0` with `√(2c) < r` and a base
loop `γ₀`: DG Morse data of the parts of the energy carriers `{E < c} ⊆ Mⁿ⁺¹` over the path
component of `γ₀`, for the closed broken geodesic maps to `(𝓛M, γ₀)`, and direct data between
consecutive ones along the repetition of the base vertex. The carriers are empty for `c ≤ 0`, which
is therefore excluded. -/
structure FreeLoopDGMorseDatum (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r)) {c : ℝ}
    (hc : √(2 * c) < r) (γ₀ : MooreFreeLoopSpace M) (k : Type) [CommRing k] where
  cutoff_pos : 0 < c
  /-- The DG Morse datum at each stage. -/
  stage (n : ℕ) :
    DGMorseRegionDatum (Fin (n + 1) → E) (freeLoopRegionMap hr hc n (pathComponent γ₀)) γ₀ k
  /-- The direct datum from each stage to the next. -/
  transition (n : ℕ) : (stage n).DirectDatum (stage (n + 1))
    ((repeatFirstVertex I M n).mapsToRestrict
      (mapsTo_repeatFirstVertex_freeLoopRegion hr hc n (pathComponent γ₀)))

namespace FreeLoopDGMorseDatum

variable {hr : ∀ q : M, IsNormalDomain I M q (ball 0 r)} {c : ℝ} {hc : √(2 * c) < r}
  {γ₀ : MooreFreeLoopSpace M} {k : Type} [CommRing k] (D : FreeLoopDGMorseDatum hr hc γ₀ k)

open scoped Classical in
/-- **The direct map between consecutive stages**, natural in the DG local system. The broken
geodesic maps are strictly compatible with the repetition of the base vertex, so the homotopy
between them is the constant one, `TauCeti.Manifold.repeatFirstVertexHomotopy`. -/
def transitionHom (n : ℕ) :
    (D.stage n).complexFunctor.{uM} ⟶ (D.stage (n + 1)).complexFunctor.{uM} :=
  (D.transition n).hom (repeatFirstVertexHomotopy hr hc n (pathComponent γ₀))

open scoped Classical in
/-- The direct map between consecutive stages is the direct map of the direct datum, for the
constant homotopy of the broken geodesic maps. -/
theorem transitionHom_def (n : ℕ) :
    D.transitionHom.{uM} n =
      (D.transition n).hom (repeatFirstVertexHomotopy hr hc n (pathComponent γ₀)) :=
  (rfl)

open scoped Classical in
/-- **The sequence of the DG Morse complexes of the stages** and of the direct maps between them, as
functors of the DG local system. It is exposed so that the direct maps
`TauCeti.Manifold.FreeLoopDGMorseDatum.transitionHom` typecheck as maps between its objects, as in
the statement of `TauCeti.Manifold.FreeLoopDGMorseDatum.complexSequence_map_succ`. -/
@[expose] def complexSequence :
    ℕ ⥤ DGLocalSystem.{uM} (MooreFreeLoopSpace M) γ₀ k ⥤ CochainComplex (ModuleCat k) ℤ :=
  Functor.ofSequence (X := fun n ↦ (D.stage n).complexFunctor) D.transitionHom

open scoped Classical in
@[simp]
theorem complexSequence_obj (n : ℕ) :
    D.complexSequence.{uM}.obj n = (D.stage n).complexFunctor :=
  (rfl)

@[simp]
theorem complexSequence_map_succ (n : ℕ) :
    D.complexSequence.{uM}.map (homOfLE n.le_succ) = D.transitionHom n :=
  Functor.ofSequence_map_homOfLE_succ _ n

/-- **The DG Morse complex of the free loop space**, as a functor of the DG local system on
`(𝓛M, γ₀)`: the colimit of the DG Morse complexes of the stages along the direct maps. Its homology
is the **DG Morse homology of the free loop space** on the component of `γ₀`. -/
abbrev complexFunctor :
    DGLocalSystem.{uM} (MooreFreeLoopSpace M) γ₀ k ⥤ CochainComplex (ModuleCat k) ℤ :=
  colimit D.complexSequence.{uM}

/-- The sequence of the DG Morse homologies of the stages in degree `q`, with coefficients in a DG
local system on `(𝓛M, γ₀)`. -/
abbrev homologySequence (𝓕 : DGLocalSystem.{uM} (MooreFreeLoopSpace M) γ₀ k) (q : ℤ) :
    ℕ ⥤ ModuleCat k :=
  D.complexSequence.{uM} ⋙ (evaluation _ _).obj 𝓕 ⋙ HomologicalComplex.homologyFunctor _ _ q

/-- **The DG Morse homology of the free loop space is the colimit of the DG Morse homologies of the
stages**, along the direct maps. -/
def homologyIso (𝓕 : DGLocalSystem.{uM} (MooreFreeLoopSpace M) γ₀ k) (q : ℤ) :
    colimit (D.homologySequence 𝓕 q) ≅ (D.complexFunctor.obj 𝓕).homology q :=
  (preservesColimitIso ((evaluation _ _).obj 𝓕 ⋙ HomologicalComplex.homologyFunctor _ _ q)
    D.complexSequence.{uM}).symm

/-- The identification of the DG Morse homology of the free loop space with the colimit of the DG
Morse homologies of the stages is induced by the maps from the stages. -/
@[reassoc (attr := simp)]
theorem ι_homologyIso_hom (𝓕 : DGLocalSystem.{uM} (MooreFreeLoopSpace M) γ₀ k) (q : ℤ) (n : ℕ) :
    colimit.ι (D.homologySequence 𝓕 q) n ≫ (D.homologyIso 𝓕 q).hom =
      HomologicalComplex.homologyMap ((colimit.ι D.complexSequence.{uM} n).app 𝓕) q :=
  ι_preservesColimitIso_inv _ _ _

open scoped Classical in
/-- **Quasi-isomorphic DG local systems have the same DG Morse homology on the free loop space**: a
quasi-isomorphism of DG local systems on `(𝓛M, γ₀)` induces a quasi-isomorphism of the DG Morse
complexes. -/
theorem quasiIso_complexFunctor_map {𝓕 𝓖 : DGLocalSystem.{uM} (MooreFreeLoopSpace M) γ₀ k}
    {ψ : 𝓕 ⟶ 𝓖} (hψ : DGRightModuleCat.IsQuasiIso ψ) : QuasiIso (D.complexFunctor.map ψ) := by
  have (n : ℕ) : QuasiIso
      ((Functor.whiskerLeft D.complexSequence.{uM} ((evaluation _ _).map ψ)).app n) :=
    (D.stage n).quasiIso_complexFunctor_map hψ
  have hc := colimit.isColimit D.complexSequence.{uM}
  exact quasiIso_of_isColimit (isColimitOfPreserves ((evaluation _ _).obj 𝓕) hc)
    (isColimitOfPreserves ((evaluation _ _).obj 𝓖) hc)
    (Functor.whiskerLeft D.complexSequence.{uM} ((evaluation _ _).map ψ)) _
    fun n ↦ ((colimit.ι D.complexSequence.{uM} n).naturality ψ).symm

end FreeLoopDGMorseDatum

/-! ### Existence -/

section Existence

variable (γ₀ : MooreFreeLoopSpace M) (k : Type) [CommRing k] [Subsingleton kˣ]

/-- **DG Morse data of the free loop space exist.** Let `M` be a closed Riemannian manifold whose
tangent balls of radius `r` are normal domains, and take coefficients in a ring whose only unit is
`1`, such as `ZMod 2`. For each base loop `γ₀`, every interval `(a, b)` with `0 ≤ a` and `2 b ≤ r²`
contains a cut-off `t` with a DG Morse datum of the free loop space at `γ₀`, whose Morse functions
on the manifolds `Mⁿ⁺¹` have the energy carriers as strict sublevels at `t`. -/
theorem exists_freeLoopDGMorseDatum (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r)) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : 2 * b ≤ r ^ 2) :
    ∃ t ∈ Ioo a b, ∃ ht : √(2 * t) < r, ∃ D : FreeLoopDGMorseDatum hr ht γ₀ k,
      ∀ n, {q | (D.stage n).morseFunction q < t} =
        (BoundarylessModel.homeomorph _ _).symm ⁻¹' cyclicDiscreteEnergyStrictSublevel 1 t := by
  classical
  have hr₀ : 0 < r := by simpa using (hr γ₀.basepoint).zero_mem
  obtain ⟨t, ht, htr, f, X, hX, h⟩ :=
    exists_forall_isMorseSmale_setOf_lt_eq_cyclicDiscreteEnergyStrictSublevel hr hr₀ hab hb one_pos
  choose hf hMS hreg hlt _ using h
  let S := pathComponent γ₀
  have hS : ∀ γ ∈ S, pathComponent γ ⊆ S := fun γ hγ ↦ (pathComponent_congr hγ).subset
  choose ψ hψs hψ hmaps hhom using fun n ↦ exists_isMorseSmaleMap_homotopic_repeatFirstVertex hr htr
    hS (hX n) (hX (n + 1)) (hf n) (hf (n + 1)) (hreg (n + 1)) (hlt (n + 1))
  obtain ⟨θ, hθ⟩ := exists_forall_homotopic_freeLoopRegionMap hr htr hS
    isPathConnected_pathComponent ⟨γ₀, mem_pathComponent_self γ₀⟩ hf hmaps hhom
  choose hθgeo hθγ hθψ _ using hθ
  choose lev hlev hdense using fun n ↦ (hf n).exists_levels
  have (n : ℕ) := (hf n).finite_criticalPoints.fintype
  choose T hT _ using fun n ↦
    (hMS n).exists_representsFundamentalClasses_and_hasRepresentingCellChains (hf n) (hlev n)
      (hdense n) k
  let val : C(S, MooreFreeLoopSpace M) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hgeo (n : ℕ) : (freeLoopRegionMap hr htr n S).Homotopic (val.comp (θ n)) := by
    have h : val.comp ((freeLoopRegionMap hr htr n S).codRestrict S
        (freeLoopRegionMap_mem hr htr)) = freeLoopRegionMap hr htr n S :=
      ContinuousMap.ext fun _ ↦ ContinuousMap.coe_codRestrict_apply _ _ _ _
    simpa only [h] using (ContinuousMap.Homotopic.refl val).comp (hθgeo n).symm
  let stage (n : ℕ) :
      DGMorseRegionDatum (Fin (n + 1) → E) (freeLoopRegionMap hr htr n S) γ₀ k :=
    { morseFunction := f n
      isMorse := hf n
      isSublevelSaturated := isSublevelSaturated_freeLoopRegion hr htr hS (hlt n)
      pseudoGradient := X n
      isAdapted := hX n
      isMorseSmale := hMS n
      level := lev n
      level_ne := hlev n
      subset_closure_range_level := hdense n
      eval := val.comp (θ n)
      evalHomotopy := (hgeo n).some
      eval_eq := fun x ↦ congrArg Subtype.val (hθγ n x)
      chainSystem := T n
      representsFundamentalClasses := hT n }
  choose U _ using fun n ↦ DGMorseRegionDatum.DirectDatum.exists_toMap_eq
    (D₀ := stage n) (D₁ := stage (n + 1)) (hψ n) ((hψs n).of_le (by simp)) (hmaps n) (hhom n)
    fun x ↦ congrArg Subtype.val (hθψ n x)
  exact ⟨t, ht, htr, ⟨ha.trans_lt ht.1, stage, U⟩, hlt⟩

/-- **Every closed Riemannian manifold has DG Morse data of its free loop space**, at every base
loop `γ₀`, with coefficients in a ring whose only unit is `1`, such as `ZMod 2`. -/
theorem exists_nonempty_freeLoopDGMorseDatum :
    ∃ (r : ℝ) (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r)) (c : ℝ) (hc : √(2 * c) < r),
      Nonempty (FreeLoopDGMorseDatum hr hc γ₀ k) := by
  obtain ⟨r, hr₀, hr, -⟩ :=
    exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog (I := I) (M := M)
  obtain ⟨t, -, ht, D, -⟩ := exists_freeLoopDGMorseDatum γ₀ k hr le_rfl
    (b := r ^ 2 / 2) (by positivity) (by linarith)
  exact ⟨r, hr, t, ht, ⟨D⟩⟩

end Existence

end TauCeti.Manifold
