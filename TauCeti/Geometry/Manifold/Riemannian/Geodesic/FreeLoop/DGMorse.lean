/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.IsManifold.Pi
public import TauCeti.Geometry.Manifold.ModelTransport.Boundaryless
public import TauCeti.Geometry.Manifold.Morse.Stable.Existence
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Morse
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.FreeLoop.Sublevel
public import TauCeti.Topology.Connected.SublevelSaturated
import TauCeti.Geometry.Manifold.CollapsePoints
import TauCeti.Geometry.Manifold.Morse.ModelTransport
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.PathComponent

/-!
# Morse data and evaluation maps on the finite approximations of the free loop space

Let `M` be a closed Riemannian manifold whose tangent balls of radius `r` are normal domains. A
tuple of `n + 1` vertices of energy `E(q) = ½ ∑ᵢ dist(qᵢ, qᵢ₋₁)² < c`, where `2 c < r²`, spans a
closed broken geodesic, and these give a map `geoⁿ` from the energy carrier `{E < c} ⊂ Mⁿ⁺¹` to the
free loop space. Repeating the base vertex, `ιⁿ(q₀, …, qₙ) = (q₀, q₀, q₁, …, qₙ)`, preserves the
energy and the broken geodesic. This file provides the Morse data and the evaluation maps which the
Morse complexes with DG coefficients of the energy carriers, and the direct maps along `ιⁿ` between
them, require:

* Morse functions on the closed manifolds `Mⁿ⁺¹` with Morse–Smale pseudo-gradients, whose strict
  sublevels at a common cut-off are the energy carriers;
* evaluation maps into the free loop space, homotopic to `geoⁿ` and hence compatible with `ιⁿ` up to
  homotopy, which send all the critical points to one base loop.

The direct maps also need continuation chain systems along `ιⁿ`, which are not constructed here.

Coefficients on the free loop space are modules over the chains on its loops based at one point, so
the evaluation maps take values in a path-connected union `S` of path components of the free loop
space, such as the contractible loops
(`TauCeti.MooreFreeLoopSpace.isPathConnected_contractibleLoops`). The energy carrier is cut down
accordingly to the tuples whose broken geodesic lies in `S`; this is a union of path components of
`{E < c}`, so no downward gradient trajectory leaves it.

## Main definitions

* `TauCeti.Manifold.VertexManifold`: the manifold `Mⁿ⁺¹`, with charts valued in `Eⁿ⁺¹`.
* `TauCeti.Manifold.repeatFirstVertex`: the map `ιⁿ : Mⁿ⁺¹ → Mⁿ⁺²`.
* `TauCeti.Manifold.energyCarrierOver`: the energy carrier over a set of free loops.
* `TauCeti.Manifold.energyCarrierOverGeodesic`: the closed broken geodesic of a tuple of vertices,
  as a map from the energy carrier over `S` to `S`.

## Main results

* `TauCeti.Manifold.energyCarrierOver_eq_image`: the energy carrier over `S` is the image in `Mⁿ⁺¹`
  of the preimage of `S` under the broken geodesics.
* `TauCeti.Manifold.energyCarrierOverGeodesic_comp_repeatFirstVertex`: `geoⁿ⁺¹ ∘ ιⁿ = geoⁿ`.
* `TauCeti.Manifold.isSublevelSaturated_energyCarrierOver`: the energy carrier over a union of path
  components is a saturated region of a Morse function with sublevel `{E < c}`.
* `TauCeti.Manifold.exists_forall_homotopic_energyCarrierOverGeodesic`: the evaluation maps sending
  the critical points to the base loop.
* `TauCeti.Manifold.exists_forall_isMorseSmale_setOf_lt_eq_cyclicDiscreteEnergyStrictSublevel`: the
  Morse–Smale data on all the manifolds `Mⁿ⁺¹`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 13.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with differential graded
  coefficients*, [arXiv:2404.07953](https://arxiv.org/abs/2404.07953).
* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §16.
-/

public section

open Bundle CategoryTheory Manifold Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Manifold

universe u

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-! ### The manifolds of vertex tuples -/

/-- **The manifold of `n + 1` vertices** in `M`: the power `Mⁿ⁺¹` with charts valued in the vector
space `Eⁿ⁺¹`, the form of charts on which the Morse complexes are built. -/
abbrev VertexManifold (I : ModelWithCorners ℝ E H) (M : Type*) (n : ℕ) : Type _ :=
  BoundarylessModel (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I) (Fin (n + 1) → M)

variable (I : ModelWithCorners ℝ E H) (M : Type u)

/-- **Repeating the base vertex**, `ιⁿ : Mⁿ⁺¹ → Mⁿ⁺²`, `(q₀, …, qₙ) ↦ (q₀, q₀, q₁, …, qₙ)`, as a
map of the manifolds of vertices. -/
def repeatFirstVertex [TopologicalSpace M] (n : ℕ) :
    C(VertexManifold I M n, VertexManifold I M (n + 1)) :=
  ContinuousMap.mk (X := Fin (n + 1) → M) (Y := Fin (n + 2) → M) (fun q ↦ Fin.cons (q 0) q)
    (by fun_prop)

@[simp]
theorem repeatFirstVertex_apply [TopologicalSpace M] {n : ℕ} (q : VertexManifold I M n) :
    repeatFirstVertex I M n q = (Fin.cons (q 0) q : Fin (n + 2) → M) :=
  (rfl)

variable {I M}

variable [FiniteDimensional ℝ E] [I.Boundaryless] [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {r : ℝ} (hr : ∀ q : M, IsNormalDomain I M q (ball 0 r))

/-! ### The energy carriers over a union of path components of the free loop space -/

section Carrier

variable {c : ℝ} (hc : √(2 * c) < r) (S : Set (MooreFreeLoopSpace M)) (n : ℕ)

/-- **The energy carrier over a set `S` of free loops**: the tuples of `n + 1` vertices of energy
less than `c`, for unit steps, whose closed broken geodesic lies in `S`. -/
def energyCarrierOver : Set (VertexManifold I M n) :=
  {q | ∃ h : (q : Fin (n + 1) → M) ∈ cyclicDiscreteEnergyStrictSublevel 1 c,
    ((cyclicDiscreteEnergyCocone hr hc).ι.app n).hom ⟨q, h⟩ ∈ S}

variable {S n}

theorem mem_energyCarrierOver {q : VertexManifold I M n} :
    q ∈ energyCarrierOver hr hc S n ↔
      ∃ h : (q : Fin (n + 1) → M) ∈ cyclicDiscreteEnergyStrictSublevel 1 c,
        ((cyclicDiscreteEnergyCocone hr hc).ι.app n).hom ⟨q, h⟩ ∈ S :=
  Iff.rfl

variable (S n)

/-- Over all free loops, the energy carrier is the strict sublevel of the energy. -/
@[simp]
theorem energyCarrierOver_univ :
    energyCarrierOver hr hc univ n =
      cyclicDiscreteEnergyStrictSublevel (X := M) (1 : Fin (n + 1) → ℝ) c :=
  Set.ext fun _ ↦ (mem_energyCarrierOver hr hc).trans ⟨fun h ↦ h.fst, fun h ↦ ⟨h, mem_univ _⟩⟩

/-- The energy carrier over `S` is the image in `Mⁿ⁺¹` of the preimage of `S` under the broken
geodesics. -/
theorem energyCarrierOver_eq_image :
    energyCarrierOver hr hc S n =
      (Subtype.val '' (((cyclicDiscreteEnergyCocone hr hc).ι.app n).hom ⁻¹' S :
        Set (cyclicDiscreteEnergyStrictSublevel (X := M) (1 : Fin (n + 1) → ℝ) c)) :
          Set (Fin (n + 1) → M)) := by
  ext q
  exact ⟨fun ⟨h, hq⟩ ↦ ⟨⟨q, h⟩, hq, rfl⟩, by rintro ⟨p, hp, rfl⟩; exact ⟨p.property, hp⟩⟩

/-- **The closed broken geodesics over `S`**, `geoⁿ`: the map sending a tuple of the energy carrier
over `S` to the closed broken geodesic through it. -/
def energyCarrierOverGeodesic : C(energyCarrierOver hr hc S n, S) where
  toFun q := ⟨((cyclicDiscreteEnergyCocone hr hc).ι.app n).hom ⟨q.val, q.property.choose⟩,
    q.property.choose_spec⟩
  continuous_toFun := ((map_continuous ((cyclicDiscreteEnergyCocone hr hc).ι.app n).hom).comp
    (continuous_subtypeVal.subtype_mk _)).subtype_mk _

variable {S n}

/-- The value of `geoⁿ` at a tuple is the leg of the cocone of broken geodesics at it. -/
theorem coe_energyCarrierOverGeodesic_apply_eq_ι_app (q : energyCarrierOver hr hc S n)
    (h : q.val ∈ cyclicDiscreteEnergyStrictSublevel (X := M) (1 : Fin (n + 1) → ℝ) c) :
    (energyCarrierOverGeodesic hr hc S n q : MooreFreeLoopSpace M) =
      ((cyclicDiscreteEnergyCocone hr hc).ι.app n).hom ⟨q.val, h⟩ :=
  (rfl)

/-- The value of `geoⁿ` at a tuple is the closed broken geodesic through it. -/
theorem coe_energyCarrierOverGeodesic_apply (q : energyCarrierOver hr hc S n)
    (h : ∀ i, dist (q.val i) (q.val (i - 1)) < r) :
    (energyCarrierOverGeodesic hr hc S n q : MooreFreeLoopSpace M) =
      brokenGeodesicLoop hr n q.val h :=
  (coe_energyCarrierOverGeodesic_apply_eq_ι_app hr hc q q.property.fst).trans
    (cyclicDiscreteEnergyCocone_ι_app_hom_apply hr hc n _ h)

variable (S n)

/-- Repeating the base vertex maps the energy carrier over `S` at each stage into the one at the
next stage: it changes neither the energy nor the broken geodesic. -/
theorem mapsTo_repeatFirstVertex_energyCarrierOver :
    MapsTo (repeatFirstVertex I M n) (energyCarrierOver hr hc S n)
      (energyCarrierOver hr hc S (n + 1)) := by
  rintro q ⟨h, hq⟩
  have h' : (repeatFirstVertex I M n q : Fin (n + 2) → M) ∈
      cyclicDiscreteEnergyStrictSublevel 1 c := by
    refine mem_cyclicDiscreteEnergyStrictSublevel.2 ?_
    rw [repeatFirstVertex_apply]
    exact (cyclicDiscreteEnergy_one_cons_self _).trans_lt
      (mem_cyclicDiscreteEnergyStrictSublevel.1 h)
  refine (mem_energyCarrierOver hr hc).2 ⟨h', ?_⟩
  simp only [repeatFirstVertex_apply] at h' ⊢
  rwa [cyclicDiscreteEnergyCocone_ι_app_succ_hom_cons hr hc n ⟨q, h⟩ h']

/-- **Repeating the base vertex does not change the broken geodesic**: `geoⁿ⁺¹ ∘ ιⁿ = geoⁿ`. -/
theorem energyCarrierOverGeodesic_comp_repeatFirstVertex :
    (energyCarrierOverGeodesic hr hc S (n + 1)).comp ((repeatFirstVertex I M n).mapsToRestrict
        (mapsTo_repeatFirstVertex_energyCarrierOver hr hc S n)) =
      energyCarrierOverGeodesic hr hc S n :=
  ContinuousMap.ext fun q ↦ Subtype.ext <| by
    have h := q.property.fst
    have h' := ((repeatFirstVertex I M n).mapsToRestrict
      (mapsTo_repeatFirstVertex_energyCarrierOver hr hc S n) q).property.fst
    rw [ContinuousMap.comp_apply, coe_energyCarrierOverGeodesic_apply_eq_ι_app hr hc _ h',
      coe_energyCarrierOverGeodesic_apply_eq_ι_app hr hc q h]
    simp only [ContinuousMap.coe_mapsToRestrict_apply, repeatFirstVertex_apply] at h' ⊢
    exact cyclicDiscreteEnergyCocone_ι_app_succ_hom_cons hr hc n ⟨q.val, h⟩ h'

variable {S}

/-- The energy carrier over a union of path components of the free loop space is open in `Mⁿ⁺¹`. -/
theorem isOpen_energyCarrierOver (hS : ∀ γ ∈ S, pathComponent γ ⊆ S) :
    IsOpen (energyCarrierOver hr hc S n) := by
  have := (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I).locallyPathConnectedSpace_of_chartedSpace
    (Fin (n + 1) → M)
  have hU := isOpen_cyclicDiscreteEnergyStrictSublevel (X := M) (1 : Fin (n + 1) → ℝ) c
  have := hU.locallyPathConnectedSpace
  rw [energyCarrierOver_eq_image]
  refine hU.isOpenMap_subtypeVal _ (isOpen_iff_mem_nhds.2 fun q hq ↦ ?_)
  exact Filter.mem_of_superset ((IsOpen.pathComponent q).mem_nhds (mem_pathComponent_self q))
    ((map_continuous _).pathComponent_subset_preimage hS hq)

/-- **The energy carrier over a union of path components of the free loop space is saturated** for
the sublevels of every function `f` on `Mⁿ⁺¹` whose strict sublevel `{f < t}` is the energy
sublevel `{E < c}`. So the broken trajectories of a pseudo-gradient of `f` which start in it stay
in it. -/
theorem isSublevelSaturated_energyCarrierOver (hS : ∀ γ ∈ S, pathComponent γ ⊆ S)
    {f : VertexManifold I M n → ℝ} {t : ℝ}
    (hf : {q | f q < t} = cyclicDiscreteEnergyStrictSublevel (X := M) (1 : Fin (n + 1) → ℝ) c) :
    IsSublevelSaturated f (energyCarrierOver hr hc S n) := by
  rw [energyCarrierOver_eq_image]
  exact (hf ▸ isSublevelSaturated_setOf_lt t).image_preimage _ hS

end Carrier

/-! ### Evaluation maps on the energy carriers -/

section Evaluation

variable [CompactSpace M] {c : ℝ} (hc : √(2 * c) < r) {S : Set (MooreFreeLoopSpace M)}

/-- **Evaluation maps of the energy carriers into the free loop space.** Let `M` be a closed
Riemannian manifold, `S` a path-connected union of path components of the free loop space, such as
the contractible loops, and `γ₀ ∈ S`. Let `f n` be Morse functions on the manifolds `Mⁿ⁺¹`. Then
there are maps `θ n` from the energy carriers over `S` to `S`, homotopic to the closed broken
geodesics `geoⁿ`, which send the critical points of `f n` to `γ₀`. They can be chosen such that
`θ (n + 1) ∘ ιⁿ` sends the critical points of `f n` to `γ₀` as well, and it is homotopic to
`θ n`. -/
theorem exists_forall_homotopic_energyCarrierOverGeodesic (hS : ∀ γ ∈ S, pathComponent γ ⊆ S)
    (hconn : IsPathConnected S) (γ₀ : S) {f : ∀ n, VertexManifold I M n → ℝ}
    (hf : ∀ n, IsMorse 𝓘(ℝ, Fin (n + 1) → E) (f n)) :
    ∃ θ : ∀ n, C(energyCarrierOver hr hc S n, S), ∀ n,
      (θ n).Homotopic (energyCarrierOverGeodesic hr hc S n) ∧
      (∀ x : criticalPointsIn 𝓘(ℝ, Fin (n + 1) → E) (f n) (energyCarrierOver hr hc S n),
        θ n ⟨x, x.property⟩ = γ₀) ∧
      (∀ x : criticalPointsIn 𝓘(ℝ, Fin (n + 1) → E) (f n) (energyCarrierOver hr hc S n),
        (θ (n + 1)).comp ((repeatFirstVertex I M n).mapsToRestrict
          (mapsTo_repeatFirstVertex_energyCarrierOver hr hc S n)) ⟨x, x.property⟩ = γ₀) ∧
      (θ n).Homotopic ((θ (n + 1)).comp ((repeatFirstVertex I M n).mapsToRestrict
        (mapsTo_repeatFirstVertex_energyCarrierOver hr hc S n))) := by
  have := isPathConnected_iff_pathConnectedSpace.1 hconn
  -- At the stage `n + 1`, the images under `ιⁿ` of the critical points of `f n` are moved as well.
  let A : ∀ n, Set (VertexManifold I M n) := fun
    | 0 => ∅
    | n + 1 => repeatFirstVertex I M n '' criticalPoints 𝓘(ℝ, Fin (n + 1) → E) (f n)
  have hA : ∀ n, (A n).Finite := fun
    | 0 => finite_empty
    | n + 1 => (hf n).finite_criticalPoints.image _
  choose θ hθ hθγ using fun n ↦
    (isOpen_energyCarrierOver hr hc n hS).exists_homotopic_apply_eq_of_joined
      𝓘(ℝ, Fin (n + 1) → E) ((hf n).finite_criticalPoints.union (hA n))
      (energyCarrierOverGeodesic hr hc S n) (y₀ := γ₀) fun _ _ ↦ PathConnectedSpace.joined _ _
  refine ⟨θ, fun n ↦ ⟨hθ n, fun x ↦ hθγ n _ (Or.inl x.val.property), fun x ↦ ?_, (hθ n).trans ?_⟩⟩
  · refine hθγ (n + 1) _ (Or.inr ⟨x, x.val.property, ?_⟩)
    rw [ContinuousMap.coe_mapsToRestrict_apply]
  · rw [← energyCarrierOverGeodesic_comp_repeatFirstVertex hr hc S n]
    exact (hθ (n + 1)).symm.comp (.refl _)

include hr in
/-- **Morse–Smale data on all finite approximations of the free loop space.** Let `M` be a closed
Riemannian manifold whose tangent balls of radius `r > 0` are normal domains. Every interval
`(a, b)` with `2 b ≤ r²` contains a cut-off `t`, for which there are Morse functions `f n` on the
manifolds `Mⁿ⁺¹` with Morse–Smale pseudo-gradients, whose strict sublevels `{f n < t}` are the
energy carriers `{E < t}` for unit steps, and which are within `δ` of the energy there. -/
theorem exists_forall_isMorseSmale_setOf_lt_eq_cyclicDiscreteEnergyStrictSublevel (hr₀ : 0 < r)
    {a b : ℝ} (hab : a < b) (hb : 2 * b ≤ r ^ 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Ioo a b, √(2 * t) < r ∧ ∃ (f : ∀ n, VertexManifold I M n → ℝ)
      (X : ∀ n, (x : VertexManifold I M n) → TangentSpace 𝓘(ℝ, Fin (n + 1) → E) x)
      (hX : ∀ n, IsAdaptedPseudoGradient (f n) (X n)), ∀ n,
        IsMorse 𝓘(ℝ, Fin (n + 1) → E) (f n) ∧ (hX n).IsMorseSmale ∧
        {q | f n q < t} = cyclicDiscreteEnergyStrictSublevel (X := M) (1 : Fin (n + 1) → ℝ) t ∧
        ∀ q ∈ cyclicDiscreteEnergyStrictSublevel (X := M) (1 : Fin (n + 1) → ℝ) t,
          |f n q - cyclicDiscreteEnergy 1 q| < δ := by
  obtain ⟨t, ht, f, hf⟩ := exists_forall_isMorse_sublevel_eq_cyclicDiscreteEnergy_one hr hab hb hδ
  choose _ hfMorse _ hlt _ hclose _ using hf
  -- The Morse functions, read on the copies of `Mⁿ⁺¹` with charts in `Eⁿ⁺¹`.
  have hf' (n : ℕ) : IsMorse (M := VertexManifold I M n) 𝓘(ℝ, Fin (n + 1) → E) (f n) := by
    simpa only [Function.comp_def, BoundarylessModel.homeomorph_symm_apply] using
      (BoundarylessModel.isMorse_iff (ModelWithCorners.pi fun _ : Fin (n + 1) ↦ I)
        (f n)).2 (hfMorse n)
  choose X hX hMS using fun n ↦ (hf' n).exists_isMorseSmale
  exact ⟨t, ht, (Real.sqrt_lt' hr₀).2 (by linarith [ht.2]), f, X, hX, fun n ↦
    ⟨hf' n, hMS n, hlt n, fun q hq ↦
      hclose n q (mem_cyclicDiscreteEnergyStrictSublevel.1 hq).le⟩⟩

end Evaluation

end TauCeti.Manifold
