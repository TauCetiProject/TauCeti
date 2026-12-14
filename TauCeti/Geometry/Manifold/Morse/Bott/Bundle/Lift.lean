/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.Topology.FiberBundle.Trivialization
public import TauCeti.Geometry.Manifold.IsManifold.Prod
public import TauCeti.Geometry.Manifold.Morse.Bott.PseudoGradient
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Manifold.FiberBundle.Trivialization
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Morse.Bott.Chart.Descent
import TauCeti.Geometry.Manifold.Morse.Bott.PseudoGradient.Prod
import TauCeti.Geometry.Manifold.Morse.Submersion

/-!
# Lifting a Morse–Bott pseudo-gradient to a fibre bundle

Let `π : Z → B` be a smooth fibre bundle with fibre `N`, presented by trivializations
`e_b : π⁻¹ U_b ≃ U_b × N` around the points `b` of the base, each smooth with smooth inverse. Let
`X` be a pseudo-gradient adapted in the Morse–Bott sense to a function `f` on `B` with finitely many
critical points, such as a pseudo-gradient of a Morse function on a compact manifold. This file
constructs a pseudo-gradient `Y` on `Z`, adapted to the pullback `f ∘ π` in the Morse–Bott sense,
which lifts `X`, `dπ (Y z) = X (π z)`, and which near the fibre over each critical point `a` of `f`
is the field `(X, 0)` in the coordinates of `e_a`
(`TauCeti.IsBottAdaptedPseudoGradient.exists_isBottAdaptedPseudoGradient_comp`). Near the critical
fibres, `Y` is therefore the horizontal lift of `X` for the product connection of `e_a`. The
critical submanifolds of `f ∘ π` are the fibres over the critical points of `f`, and `Y` has the
standard normal form of Morse–Bott theory near them. Such a lift is the input of the description
of the trajectories of a pulled-back Morse function in
`TauCeti.Geometry.Manifold.Morse.Bott.Bundle.Transversality`.

In the coordinates of a trivialization `e`, the field `(X, 0)` of `B × N` pulls back to the field
`de⁻¹ (X, 0)` on the source of `e`, which lifts `X`. These local lifts of the smooth field `X` are
glued by a smooth partition of unity on `Z` into a lift equal to the pullback of `(X, 0)` by `e_a`
over a closed neighbourhood `K_a` of each critical point `a`, the `K_a` being pairwise disjoint
(`TauCeti.exists_contMDiff_lift_eq_mpullback_prodVectorField`). Since `dπ` is onto, the critical
points of `f ∘ π` are the points over critical points of `f`
(`TauCeti.IsRegularPoint.mem_criticalPoints_comp_iff`). At a point `z` over a critical point `a`,
`(X, 0)` is linear in a Morse–Bott chart of `f ∘ Prod.fst` at `e_a z`
(`TauCeti.IsBottAdaptedPseudoGradient.comp_fst`), and this chart descends along the inverse of
`e_a` to a Morse–Bott chart of `f ∘ π` at `z` in which `Y` is linear
(`TauCeti.MorseBottChart.descend`).

The product `B × N` is charted by the product charts with values in `E × E'`
(`TauCeti.chartedSpaceProd`, a local instance), as for
`TauCeti.IsBottAdaptedPseudoGradient.comp_fst`.

## Main results

* `TauCeti.IsBottAdaptedPseudoGradient.exists_isBottAdaptedPseudoGradient_comp`: a Morse–Bott
  pseudo-gradient with finitely many zeros lifts to a pseudo-gradient adapted to the pullback, equal
  to `(X, 0)` in the given trivializations near the critical fibres.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §6.4 (the Morse–Bott function pulled back from the base of a
  fibre bundle, with a horizontally lifted gradient).
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped ContDiff Manifold

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {B N Z : Type*} [TopologicalSpace B] [ChartedSpace E B] [TopologicalSpace N]
  [ChartedSpace E' N] [TopologicalSpace Z] [ChartedSpace F Z]

attribute [local instance low] TauCeti.chartedSpaceProd

attribute [local instance] TauCeti.isManifold_chartedSpaceProd

open TauCeti

/-! ### Morse–Bott charts near the critical fibres -/

namespace TauCeti

variable [IsManifold 𝓘(ℝ, E) ∞ B] [IsManifold 𝓘(ℝ, E') ∞ N] [IsManifold 𝓘(ℝ, F) ∞ Z]
  {π : Z → B} {f : B → ℝ} {X : (b : B) → TangentSpace 𝓘(ℝ, E) b}

section Lift

variable {e : Bundle.Trivialization N π}
  (he : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E × E') ∞ e e.source)
  (he' : ContMDiffOn 𝓘(ℝ, E × E') 𝓘(ℝ, F) ∞ e.toOpenPartialHomeomorph.symm e.target)

/-- On an open set `G` of the target of `e`, a field `W` equal to `(X, 0)` is linear in a Morse–Bott
chart of `f ∘ π ∘ e⁻¹ = f ∘ Prod.fst` at each point of `G` over a critical point of `f`. -/
private theorem exists_morseBottChart_comp_symm [FiniteDimensional ℝ E']
    (hX : IsBottAdaptedPseudoGradient f X) {G : Set (B × N)} (hG : IsOpen G)
    (hGe : G ⊆ e.target) {W : (w : B × N) → TangentSpace 𝓘(ℝ, E × E') w}
    (hW : ∀ w ∈ G, W w = Manifold.prodVectorField X (0 : (y : N) → TangentSpace 𝓘(ℝ, E') y) w)
    {q : B × N} (hq : q ∈ G) (hcrit : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q.1 = 0) :
    ∃ φ : MorseBottChart (E × E') ((f ∘ π) ∘ e.toOpenPartialHomeomorph.symm) q,
      ∀ w ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E × E') 𝓘(ℝ, E × E') φ.toChart w (W w)) =
        fun i ↦ -(φ.weight i * φ.coord (φ.toChart w) i) := by
  -- `q` is a critical point of `f ∘ Prod.fst`, so `(X, 0)` is linear in a Morse–Bott chart there.
  have hcq : mfderiv 𝓘(ℝ, E × E') 𝓘(ℝ) (f ∘ Prod.fst) q = 0 := by
    have h0 : f ∘ Prod.fst + (fun _ : N ↦ (0 : ℝ)) ∘ Prod.snd = f ∘ Prod.fst := by
      ext
      simp
    rw [← h0, mfderiv_comp_fst_add_comp_snd_eq_zero_iff_chartedSpaceProd
      (hX.mdifferentiable _) mdifferentiableAt_const]
    exact ⟨hcrit, by simp⟩
  obtain ⟨φ, hφ⟩ := (hX.comp_fst (N := N)).exists_morseBottChart q hcq
  -- Restricted to `G`, it is a chart of `f ∘ π ∘ e⁻¹`, in which `W` is linear.
  have hfG : EqOn (f ∘ Prod.fst) ((f ∘ π) ∘ e.toOpenPartialHomeomorph.symm)
      (φ.restr hG hq).toChart.source := fun w hw ↦ by
    rw [MorseBottChart.restr_source] at hw
    simp [e.proj_symm_apply (hGe hw.2)]
  refine ⟨(φ.restr hG hq).congr hfG, fun w hw ↦ ?_⟩
  have hc : ⇑((φ.restr hG hq).congr hfG).toChart = ⇑φ.toChart := by
    simp
  have hs : ((φ.restr hG hq).congr hfG).toChart.source = φ.toChart.source ∩ G := by
    simp only [MorseBottChart.congr_toChart]
    exact MorseBottChart.restr_source _ _ _
  rw [hs] at hw
  simp only [MorseBottChart.congr_coord, MorseBottChart.congr_weight, MorseBottChart.restr_coord,
    MorseBottChart.restr_weight]
  rw [hc, hW w hw.2]
  exact hφ w hw.1

include he he' in
/-- Near a critical fibre over which `Y` is the pullback of `(X, 0)` along `e`, `Y` is linear in a
Morse–Bott chart of `f ∘ π`: a chart of `f ∘ Prod.fst` in which `(X, 0)` is linear descends along
the inverse of `e`. -/
private theorem exists_morseBottChart_comp [FiniteDimensional ℝ E']
    (hX : IsBottAdaptedPseudoGradient f X) {U : Set B} (hU : IsOpen U) (hUe : U ⊆ e.baseSet)
    {Y : (z : Z) → TangentSpace 𝓘(ℝ, F) z}
    (hY : ∀ z, π z ∈ U → Y z = VectorField.mpullback 𝓘(ℝ, F) 𝓘(ℝ, E × E') e
      (Manifold.prodVectorField X (0 : (y : N) → TangentSpace 𝓘(ℝ, E') y)) z)
    {z : Z} (hz : π z ∈ U) (hcrit : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (π z) = 0) :
    ∃ φ : MorseBottChart F (f ∘ π) z, ∀ y ∈ φ.toChart.source,
      φ.coord (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) φ.toChart y (Y y)) =
        fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i) := by
  have hzs : z ∈ e.source := e.mem_source.2 (hUe hz)
  set p := e.toOpenPartialHomeomorph.symm
  have hp : IsLocalDiffeomorphAt 𝓘(ℝ, E × E') 𝓘(ℝ, F) ∞ p (e z) :=
    e.toOpenPartialHomeomorph.isLocalDiffeomorphAt_symm_of_contMDiffOn he he' (e.map_source hzs)
  set σ := hp.localInverse
  -- The pushforward `W` of `Y` by the local inverse `σ` of `p` is `p`-related to `Y` ...
  let W : (w : B × N) → TangentSpace 𝓘(ℝ, E × E') w := fun w ↦
    mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E × E') σ (p w) (Y (p w))
  have hXY : ∀ w ∈ σ.target, mfderiv 𝓘(ℝ, E × E') 𝓘(ℝ, F) p w (W w) = Y (p w) := by
    intro w hw
    have hpw : p w ∈ σ.source := by
      rw [hp.eqOn_localInverse_symm hw]
      exact σ.map_target hw
    have h := hp.mfderiv_apply_mfderiv_localInverse_apply (by simp) hpw (Y (p w))
    rwa [hp.localInverse_left_inv hw] at h
  -- ... and is `(X, 0)` over `U`, where `σ` is defined.
  set G := (e.target ∩ Prod.fst ⁻¹' U) ∩ σ.target
  have hG : IsOpen G := (e.open_target.inter (hU.preimage continuous_fst)).inter σ.open_target
  have hW : ∀ w ∈ G,
      W w = Manifold.prodVectorField X (0 : (y : N) → TangentSpace 𝓘(ℝ, E') y) w := by
    intro w hw
    simp only [W]
    rw [hY _ (by rw [e.proj_symm_apply hw.1.1]; exact hw.1.2),
      e.mpullback_prodVectorField_symm_apply he he' (by simp) hw.1.1]
    exact (hp.mfderiv_localInverse_apply_mfderiv_apply (by simp) hw.2 _).trans
      (Prod.ext (Manifold.prodVectorField_fst X _ w).symm
        (Manifold.prodVectorField_snd X (0 : (y : N) → TangentSpace 𝓘(ℝ, E') y) w).symm)
  have hez : (e z).1 = π z := e.coe_fst hzs
  obtain ⟨φ, hφ⟩ := exists_morseBottChart_comp_symm hX hG (fun w hw ↦ hw.1.1) hW
    (q := e z) ⟨⟨e.map_source hzs, by rw [mem_preimage, hez]; exact hz⟩,
      hp.localInverse_mem_target⟩ (by rw [hez]; exact hcrit)
  -- The descended chart is centred at `p (e z) = z`.
  have key : ∀ z' : Z, z' = p (e z) → ∃ ψ : MorseBottChart F (f ∘ π) z', ∀ y ∈ ψ.toChart.source,
      ψ.coord (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) ψ.toChart y (Y y)) =
        fun i ↦ -(ψ.weight i * ψ.coord (ψ.toChart y) i) := by
    rintro _ rfl
    exact ⟨φ.descend hp, fun y hy ↦ MorseBottChart.coord_mfderiv_descend hp φ hXY hφ hy⟩
  exact key z (e.left_inv hzs).symm

end Lift

/-! ### The lift -/

/-- **Lifting a Morse–Bott pseudo-gradient to a fibre bundle.** Let `π : Z → B` be a fibre bundle
with fibre `N`, with a trivialization `e b` around each point `b` of the base which is smooth with
smooth inverse, and let `X` be a pseudo-gradient adapted to `f` on `B` in the Morse–Bott sense,
where `f` has finitely many critical points. Then there is a pseudo-gradient `Y` on `Z` adapted to
`f ∘ π` in the Morse–Bott sense which lifts `X`, `dπ (Y z) = X (π z)`, and which near the fibre over
each critical point `b` of `f` is the field `(X, 0)` in the coordinates of `e b`: it is the
horizontal lift of `X` for the product connection of `e b` there. -/
theorem IsBottAdaptedPseudoGradient.exists_isBottAdaptedPseudoGradient_comp
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F]
    [T2Space B] [T2Space Z] [SigmaCompactSpace Z]
    (hX : IsBottAdaptedPseudoGradient f X)
    (hcrit : (criticalPoints 𝓘(ℝ, E) f).Finite)
    (e : B → Bundle.Trivialization N π) (hmem : ∀ b, b ∈ (e b).baseSet)
    (he : ∀ b, ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E × E') ∞ (e b) (e b).source)
    (he' : ∀ b, ContMDiffOn 𝓘(ℝ, E × E') 𝓘(ℝ, F) ∞ (e b).toOpenPartialHomeomorph.symm
      (e b).target) :
    ∃ Y : (z : Z) → TangentSpace 𝓘(ℝ, F) z, IsBottAdaptedPseudoGradient (f ∘ π) Y ∧
      (∀ z, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π z (Y z) = X (π z)) ∧
      ∀ b ∈ criticalPoints 𝓘(ℝ, E) f, ∃ U ∈ 𝓝 b, ∀ z, π z ∈ U →
        mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E × E') (e b) z (Y z) = (X (π z), 0) := by
  have : LocallyCompactSpace B := ChartedSpace.locallyCompactSpace E B
  have hsrc : ∀ z, z ∈ (e (π z)).source := fun z ↦ (e (π z)).mem_source.2 (hmem _)
  have hπd : ∀ z, MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) π z := fun z ↦
    (e (π z)).mdifferentiableAt_proj_of_contMDiffOn (he (π z)) (by simp) (hsrc z)
  -- Since `dπ` is onto, `z` is critical for `f ∘ π` exactly when `π z` is critical for `f`.
  have hcomp : ∀ z, z ∈ criticalPoints 𝓘(ℝ, F) (f ∘ π) ↔ π z ∈ criticalPoints 𝓘(ℝ, E) f :=
    fun z ↦ ((e (π z)).isRegularPoint_proj_of_contMDiffOn (he (π z)) (he' (π z)) (by simp)
      (hsrc z)).mem_criticalPoints_comp_iff (hπd z) (hX.mdifferentiable (π z))
  -- Closed neighbourhoods `K a` of the critical points, pairwise disjoint and inside base sets.
  obtain ⟨U, hU, hUd⟩ := hcrit.t2_separation
  have hK : ∀ a, ∃ K ∈ 𝓝 a, IsClosed K ∧ K ⊆ U a ∩ (e a).baseSet := fun a ↦
    exists_mem_nhds_isClosed_subset (inter_mem ((hU a).2.mem_nhds (hU a).1)
      ((e a).open_baseSet.mem_nhds (hmem a)))
  choose K hKn hKc hKU using hK
  obtain ⟨Y, hYs, hYπ, hYK⟩ :=
    exists_contMDiff_lift_eq_mpullback_prodVectorField hX.contMDiff e hmem he he' hcrit
    (fun a _ ↦ hKc a) (fun a _ ↦ (hKU a).trans inter_subset_right)
    (hUd.mono fun a ↦ (hKU a).trans inter_subset_left)
  refine ⟨Y, ⟨hYs, fun z hz ↦ ?_, fun z hz ↦ ?_⟩, hYπ, fun b hb ↦ ⟨K b, hKn b, fun z hz ↦ ?_⟩⟩
  · -- `f ∘ π` decreases along `Y` since `dπ (Y z) = X (π z)`.
    have hfd := hX.mdifferentiable (π z)
    have hdf : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (π z) ≠ 0 := fun h0 ↦ hz <|
      mem_criticalPoints_iff_mfderiv_eq_zero.1 <|
        (hcomp z).2 (mem_criticalPoints_iff_mfderiv_eq_zero.2 h0)
    rw [mvfderiv_comp_apply z hfd (hπd z), hYπ]
    exact hX.mvfderiv_apply_lt_zero _ hdf
  · -- `π z` is critical for `f`, and near `π z` the field `Y` is `(X, 0)` in `e (π z)`.
    have hcrit' := (hcomp z).1 (mem_criticalPoints_iff_mfderiv_eq_zero.2 hz)
    exact exists_morseBottChart_comp (he (π z)) (he' (π z)) hX isOpen_interior
      (interior_subset.trans ((hKU (π z)).trans inter_subset_right))
      (fun z' hz' ↦ hYK (π z) hcrit' z' (interior_subset hz'))
      (mem_interior_iff_mem_nhds.2 (hKn (π z))) (mem_criticalPoints_iff_mfderiv_eq_zero.1 hcrit')
  · exact (congrArg (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E × E') (e b) z) (hYK b hb z hz)).trans
      ((e b).mfderiv_mpullback_prodVectorField (he b) (he' b) (by simp)
        ((e b).mem_source.2 (hKU b hz).2))

end TauCeti
