/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import TauCeti.Analysis.Sobolev.GraphStep.LineSuperposition
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.ExtChartAt.Centered
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Global
import TauCeti.Geometry.Manifold.SmoothIsotopy.Velocity.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-!
# Tubes around paths in a manifold

Let `N` be a manifold modelled on `E` and let `x, y ∈ N`. A *tube* from `x` to `y` is an open
embedding of a neighbourhood of `ℝ × {0}` in `ℝ × E` into `ℝ × N`, preserving the time coordinate,
which does not depend on the time near `±∞` and sends `(s, 0)` to `(s, x)` near `-∞` and to `(s, y)`
near `+∞` (`TauCeti.IsPathTube`). It is a time-dependent chart of `N` around the path
`s ↦ (Θ (s, 0)).2`, which runs from `x` to `y`. The paths in `N` close to this path are then
described by maps `ξ : ℝ → E`, through `s ↦ (Θ (s, ξ s)).2`.

Every smooth path which is constant near `-∞` and near `+∞` is the core of a tube
(`TauCeti.exists_isPathTube`). The classical construction trivializes the pullback of the tangent
bundle and applies the exponential map of a metric. Here a chart at the starting point is
transported along the path by the flow of a compactly supported time-dependent vector field having
the path as an integral curve, so no metric is needed.

The change of coordinates between two tubes with the same ends is smooth, stationary near `±∞`, and
fixes the origin there (`TauCeti.IsPathTube.exists_isStationaryAtEnds_pathTubeTransition`): these
are the maps whose superposition operators act smoothly on Sobolev paths.

## Main definitions

* `TauCeti.IsPathTube`: tubes from `x` to `y`.
* `TauCeti.pathTubeTransition`: the change of coordinates between two tubes, in the fibre `E`.

## Main results

* `TauCeti.exists_isPathTube`: a smooth path constant near `±∞` is the core of a tube.
* `TauCeti.IsPathTube.contDiffOn_pathTubeTransition`,
  `TauCeti.IsPathTube.exists_isStationaryAtEnds_pathTubeTransition`: the change of coordinates
  between two tubes with the same ends is smooth, stationary near `±∞`, and fixes the origin there.

## References

* M. Schwarz, *Morse Homology*, Progress in Mathematics 111, Birkhäuser, 1993, Section 2.1 and
  Appendix A.
-/

public section

noncomputable section

open Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] {x y : N}

/-- A **tube** from `x` to `y`: a smooth open embedding of a neighbourhood of `ℝ × {0}` in `ℝ × E`
into `ℝ × N` which preserves the time, does not depend on it for `s ≤ a` and for `s ≥ b`, for some
`a ≤ b`, and sends the origin of `E` to `x` at time `a` and to `y` at time `b`. -/
structure IsPathTube (J : ModelWithCorners ℝ E H) (x y : N)
    (Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N)) : Prop where
  /-- A tube preserves the time. -/
  fst_apply {z : ℝ × E} (hz : z ∈ Θ.source) : (Θ z).1 = z.1
  /-- A tube is smooth. -/
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod J) ∞ Θ Θ.source
  /-- The inverse of a tube is smooth. -/
  contMDiffOn_symm : ContMDiffOn (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ Θ.symm Θ.target
  /-- A tube is defined along `ℝ × {0}`. -/
  mk_zero_mem (s : ℝ) : (s, (0 : E)) ∈ Θ.source
  /-- A tube does not depend on the time near `±∞`, and joins `x` to `y`. -/
  exists_isStationaryAtEnds : ∃ a b : ℝ, IsStationaryAtEnds a b Θ.source (fun z ↦ (Θ z).2) ∧
    (Θ (a, 0)).2 = x ∧ (Θ (b, 0)).2 = y

/-- The change of coordinates between two tubes, in the fibre `E`. -/
def pathTubeTransition (Θ Θ' : OpenPartialHomeomorph (ℝ × E) (ℝ × N)) (z : ℝ × E) : E :=
  ((Θ.trans Θ'.symm) z).2

omit [NormedSpace ℝ E] in
/-- The change of coordinates between two tubes is the fibre component of `Θ'⁻¹ ∘ Θ`. -/
theorem pathTubeTransition_apply (Θ Θ' : OpenPartialHomeomorph (ℝ × E) (ℝ × N)) (z : ℝ × E) :
    pathTubeTransition Θ Θ' z = (Θ'.symm (Θ z)).2 :=
  (rfl)

namespace IsPathTube

variable {Θ Θ' : OpenPartialHomeomorph (ℝ × E) (ℝ × N)}

/-- A tube sends `(s, v)` to a point with time `s`. -/
theorem apply_mk (h : IsPathTube J x y Θ) {s : ℝ} {v : E} (hv : (s, v) ∈ Θ.source) :
    Θ (s, v) = (s, (Θ (s, v)).2) :=
  Prod.ext (h.fst_apply hv) rfl

/-- The inverse of a tube sends `(s, n)` to a point with time `s`. -/
theorem symm_apply_mk (h : IsPathTube J x y Θ) {s : ℝ} {n : N} (hn : (s, n) ∈ Θ.target) :
    Θ.symm (s, n) = (s, (Θ.symm (s, n)).2) := by
  refine Prod.ext ?_ rfl
  rw [← h.fst_apply (Θ.map_target hn), Θ.right_inv hn]

/-- The change of coordinates between two tubes preserves the time. -/
theorem trans_symm_apply_mk (h : IsPathTube J x y Θ) (h' : IsPathTube J x y Θ') {s : ℝ} {v : E}
    (hv : (s, v) ∈ (Θ.trans Θ'.symm).source) :
    (Θ.trans Θ'.symm) (s, v) = (s, pathTubeTransition Θ Θ' (s, v)) := by
  rw [Θ.trans_source, Θ'.symm_source, mem_inter_iff, mem_preimage] at hv
  have hv' : (s, (Θ (s, v)).2) ∈ Θ'.target := by rw [← h.apply_mk hv.1]; exact hv.2
  rw [pathTubeTransition, OpenPartialHomeomorph.trans_apply, h.apply_mk hv.1]
  exact h'.symm_apply_mk hv'

/-- The change of coordinates between two tubes is smooth. -/
theorem contDiffOn_pathTubeTransition (h : IsPathTube J x y Θ) (h' : IsPathTube J x y Θ') :
    ContDiffOn ℝ ∞ (pathTubeTransition Θ Θ') (Θ.trans Θ'.symm).source := by
  have hc : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (pathTubeTransition Θ Θ')
      (Θ.trans Θ'.symm).source :=
    contMDiff_snd.comp_contMDiffOn (h'.contMDiffOn_symm.comp
      (h.contMDiffOn.mono fun z hz ↦ hz.1) fun z hz ↦ hz.2)
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffOn_iff_contDiffOn] at hc

/-- The slices of the image of a tube are constant near `±∞`, and so is the inverse of the tube. -/
private theorem target_and_symm (h : IsPathTube J x y Θ) {a b : ℝ}
    (hs : IsStationaryAtEnds a b Θ.source (fun z ↦ (Θ z).2)) (s : ℝ) (n : N) :
    ((s, n) ∈ Θ.target ↔ (max a (min b s), n) ∈ Θ.target) ∧
      ((s, n) ∈ Θ.target → (Θ.symm (s, n)).2 = (Θ.symm (max a (min b s), n)).2) := by
  -- The tube takes the same value in `N` at two times with the same truncation to `[a, b]`.
  have key {s t : ℝ} (hst : max a (min b s) = max a (min b t)) (hn : (s, n) ∈ Θ.target) :
      (t, n) ∈ Θ.target ∧ (Θ.symm (t, n)).2 = (Θ.symm (s, n)).2 := by
    set v := (Θ.symm (s, n)).2
    have hsv : Θ.symm (s, n) = (s, v) := h.symm_apply_mk hn
    have hmem : (s, v) ∈ Θ.source := hsv ▸ Θ.map_target hn
    have hmem' : (t, v) ∈ Θ.source := by rwa [hs.mk_mem_iff, ← hst, ← hs.mk_mem_iff]
    have hval : Θ (t, v) = (t, n) := by
      rw [h.apply_mk hmem', hs.apply_mk hmem', ← hst, ← hs.apply_mk hmem, ← hsv, Θ.right_inv hn]
    exact ⟨hval ▸ Θ.map_source hmem', by rw [← hval, Θ.left_inv hmem']⟩
  have hidem : max a (min b s) = max a (min b (max a (min b s))) := by have := hs.le; grind
  exact ⟨⟨fun hn ↦ (key hidem hn).1, fun hn ↦ (key hidem.symm hn).1⟩,
    fun hn ↦ (key hidem hn).2.symm⟩

/-- The times past which a tube is stationary can be taken as large as wished. -/
private theorem exists_forall_isStationaryAtEnds (h : IsPathTube J x y Θ) :
    ∃ a b : ℝ, ∀ a' ≤ a, ∀ b', b ≤ b' → IsStationaryAtEnds a' b' Θ.source (fun z ↦ (Θ z).2) ∧
      Θ (a', 0) = (a', x) ∧ Θ (b', 0) = (b', y) := by
  obtain ⟨a, b, hs, hx, hy⟩ := h.exists_isStationaryAtEnds
  refine ⟨a, b, fun a' ha b' hb ↦ ⟨hs.mono ha hb, ?_, ?_⟩⟩
  · rw [h.apply_mk (h.mk_zero_mem a'), hs.apply_mk (h.mk_zero_mem a'),
      min_eq_right (ha.trans hs.le), max_eq_left ha, hx]
  · rw [h.apply_mk (h.mk_zero_mem b'), hs.apply_mk (h.mk_zero_mem b'),
      min_eq_left hb, max_eq_right hs.le, hy]

/-- **The change of coordinates between two tubes with the same ends is stationary near `±∞`**, and
it fixes the origin there. -/
theorem exists_isStationaryAtEnds_pathTubeTransition (h : IsPathTube J x y Θ)
    (h' : IsPathTube J x y Θ') :
    ∃ a b : ℝ, IsStationaryAtEnds a b (Θ.trans Θ'.symm).source (pathTubeTransition Θ Θ') ∧
      pathTubeTransition Θ Θ' (a, 0) = 0 ∧ pathTubeTransition Θ Θ' (b, 0) = 0 := by
  obtain ⟨a₁, b₁, h₁⟩ := h.exists_forall_isStationaryAtEnds
  obtain ⟨a₂, b₂, h₂⟩ := h'.exists_forall_isStationaryAtEnds
  obtain ⟨hs, hx, hy⟩ := h₁ (min a₁ a₂) (min_le_left _ _) (max b₁ b₂) (le_max_left _ _)
  obtain ⟨hs', hx', hy'⟩ := h₂ (min a₁ a₂) (min_le_right _ _) (max b₁ b₂) (le_max_right _ _)
  set a := min a₁ a₂
  set b := max b₁ b₂
  -- At the two ends the origin is sent to the common end point of the tubes.
  have hend {c : ℝ} {n : N} (hc : Θ (c, 0) = (c, n)) (hc' : Θ' (c, 0) = (c, n)) :
      (c, (0 : E)) ∈ (Θ.trans Θ'.symm).source ∧ pathTubeTransition Θ Θ' (c, 0) = 0 := by
    constructor
    · rw [Θ.trans_source, Θ'.symm_source, mem_inter_iff, mem_preimage, hc, ← hc']
      exact ⟨h.mk_zero_mem c, Θ'.map_source (h'.mk_zero_mem c)⟩
    · rw [pathTubeTransition, OpenPartialHomeomorph.trans_apply, hc, ← hc',
        Θ'.left_inv (h'.mk_zero_mem c)]
  have hval {s : ℝ} {v : E} (hv : (s, v) ∈ Θ.source) :
      Θ (max a (min b s), v) = (max a (min b s), (Θ (s, v)).2) := by
    rw [h.apply_mk ((hs.mk_mem_iff s v).1 hv), ← hs.apply_mk hv]
  refine ⟨a, b, ⟨hs.le, fun s v ↦ ?_, fun {s v} hv ↦ ?_, (hend hx hx').1, (hend hy hy').1⟩,
    (hend hx hx').2, (hend hy hy').2⟩
  · simp only [Θ.trans_source, Θ'.symm_source, mem_inter_iff, mem_preimage]
    rw [← hs.mk_mem_iff]
    refine and_congr_right fun hv ↦ ?_
    rw [hval hv, h.apply_mk hv]
    exact (h'.target_and_symm hs' s _).1
  · rw [Θ.trans_source, Θ'.symm_source, mem_inter_iff, mem_preimage] at hv
    have hv' : (s, (Θ (s, v)).2) ∈ Θ'.target := by rw [← h.apply_mk hv.1]; exact hv.2
    simp only [pathTubeTransition, OpenPartialHomeomorph.trans_apply]
    rw [hval hv.1, h.apply_mk hv.1]
    exact (h'.target_and_symm hs' s _).2 hv'

end IsPathTube

/-! ### Existence of tubes -/

section Existence

variable [FiniteDimensional ℝ E] [J.Boundaryless] [T2Space N] [SigmaCompactSpace N]
  [IsManifold J ∞ N]

/-- A smooth path constant near `±∞` is an integral curve of a smooth compactly supported
time-dependent vector field, which vanishes for large times. -/
private theorem exists_velocityField {γ : ℝ → N} (hγ : ContMDiff 𝓘(ℝ, ℝ) J ∞ γ) {a b : ℝ}
    (ha : ∀ s ≤ a, γ s = γ a) (hb : ∀ s, b ≤ s → γ s = γ b) :
    ∃ X : ℝ → (n : N) → TangentSpace J n, ∃ K : Set N, IsCompact K ∧ (∀ s, ∀ n ∉ K, X s n = 0) ∧
      (∀ s, s ≤ a - 1 ∨ b + 1 ≤ s → ∀ n, X s n = 0) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent ∞
        (fun p : ℝ × N ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle J N)) ∧
      ∀ s, HasMFDerivAt 𝓘(ℝ, ℝ) J γ s ((1 : ℝ →L[ℝ] ℝ).smulRight (X s (γ s))) := by
  -- The velocity of the motion of a single point, extended to the manifold.
  obtain ⟨X, K, hK, hXK, hX, hXγ⟩ := exists_ambientVelocityField (I := 𝓘(ℝ, PUnit.{1})) (J := J)
    (M := PUnit.{1}) (n := ⊤) (m := ⊤) (G := fun z : ℝ × PUnit ↦ γ z.1) (hγ.comp contMDiff_fst)
    (fun t ↦ ⟨(contMDiff_const (c := γ t)).isImmersion_of_injective_mfderiv (by simp)
      fun _ u v _ ↦ Subsingleton.elim (α := PUnit) u v, .of_subsingleton _⟩)
    (A := univ) isCompact_univ (a := a) (b := b) (fun t ht _ _ ↦ ha t ht) (fun t ht _ _ ↦ hb t ht)
    (by simp)
  -- Cut it off in time; the velocity of the path vanishes where the cutoff differs from one.
  set χ : ℝ → ℝ := fun s ↦ Real.smoothTransition (s - (a - 1)) * Real.smoothTransition (b + 1 - s)
  have hχ : ContDiff ℝ ∞ χ := (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))
  refine ⟨fun s n ↦ χ s • X s n, K, hK,
    fun s n hn ↦ (congrArg (χ s • ·) (hXK s n hn)).trans (smul_zero _),
    fun s hs n ↦ ?_, (hχ.contMDiff.comp contMDiff_fst).smul_totalSpace hX, fun s ↦ ?_⟩
  · have : χ s = 0 := by
      rcases hs with hs | hs
      · simp [χ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hs)]
      · simp [χ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hs)]
    exact (congrArg (· • X s n) this).trans (zero_smul ℝ _)
  · have hs := hXγ s PUnit.unit (mem_univ _)
    suffices h : X s (γ s) = χ s • X s (γ s) from
      hs.congr_mfderiv (congrArg (fun w : E ↦ (1 : ℝ →L[ℝ] ℝ).smulRight w) h)
    by_cases hmem : a ≤ s ∧ s ≤ b
    · have : χ s = 1 := by
        simp only [χ]
        rw [Real.smoothTransition.one_of_one_le (by linarith),
          Real.smoothTransition.one_of_one_le (by linarith), one_mul]
      rw [this, one_smul]
    · have hzero : mfderiv 𝓘(ℝ, ℝ) J γ s = 0 := by
        rcases not_and_or.1 hmem with h | h
        · exact Manifold.mfderiv_eq_zero_of_eqOn_Iic (p := γ a) (fun t ht ↦ ha t ht) (not_le.1 h)
        · exact Manifold.mfderiv_eq_zero_of_eqOn_Ici (p := γ b) (fun t ht ↦ hb t ht) (not_le.1 h)
      have h1 := congrArg (fun A : ℝ →L[ℝ] TangentSpace J (γ s) ↦ A 1) (hs.mfderiv.symm.trans hzero)
      have h2 : X s (γ s) = 0 := (one_smul ℝ _).symm.trans h1
      rw [h2, smul_zero]

/-- The motion of `N` along a smooth path constant near `±∞`: a smooth family of diffeomorphisms of
`N`, stationary for `s ≤ a - 1` and for `s ≥ b + 1`, moving the starting point of the path along the
path. -/
private theorem exists_homeomorph_apply_mk_eq {γ : ℝ → N} (hγ : ContMDiff 𝓘(ℝ, ℝ) J ∞ γ) {a b : ℝ}
    (hab : a ≤ b) (ha : ∀ s ≤ a, γ s = γ a) (hb : ∀ s, b ≤ s → γ s = γ b) :
    ∃ Φ : ℝ × N ≃ₜ ℝ × N, (∀ z, (Φ z).1 = z.1) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞ Φ ∧
      ContMDiff (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞ Φ.symm ∧
      (∀ s n, (Φ (s, n)).2 = (Φ (max (a - 1) (min (b + 1) s), n)).2) ∧
      ∀ s, Φ (s, γ a) = (s, γ s) := by
  obtain ⟨X, K, hK, hXK, hX₀, hX, hXγ⟩ := exists_velocityField hγ ha hb
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  have hX₁ := hX.of_le (m := 1) (by simp)
  have hc := isCompleteVectorField_timeDependentSuspensionField hX₁ hK hXK
  have hflow := contMDiff_timeDependentFlowOf (n := ⊤) hc (by simp) hX
  -- The motion is the flow of the field from time `a - 1`.
  set φ := timeDependentFlowOf X
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞
      fun z : ℝ × N ↦ (z.1, φ (a - 1) z.1 z.2) :=
    contMDiff_fst.prodMk (hflow.comp ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd))
  have hφ' : ContMDiff (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞
      fun z : ℝ × N ↦ (z.1, φ z.1 (a - 1) z.2) :=
    contMDiff_fst.prodMk (hflow.comp ((contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd))
  refine ⟨⟨⟨_, _, fun z ↦ Prod.ext rfl (timeDependentFlowOf_symm hc hX₁ _ _ _),
    fun z ↦ Prod.ext rfl (timeDependentFlowOf_symm hc hX₁ _ _ _)⟩, hφ.continuous, hφ'.continuous⟩,
    fun _ ↦ rfl, hφ, hφ', fun s n ↦ ?_, fun s ↦ Prod.ext rfl ?_⟩
  · -- The field vanishes for `s ≤ a - 1` and for `s ≥ b + 1`.
    dsimp only [Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]
    rcases le_total s (a - 1) with h | h
    · rw [min_eq_right (by linarith), max_eq_left h]
      refine Eq.trans ?_ (timeDependentFlowOf_self X (a - 1) n).symm
      exact timeDependentFlowOf_eq_self_of_forall_mem_uIcc_eq_zero hX₁ _ _ fun u hu ↦
        hX₀ u (.inl (by rw [uIcc_of_ge h] at hu; exact hu.2)) n
    rcases le_total s (b + 1) with h' | h'
    · rw [min_eq_right h', max_eq_right h]
    · rw [min_eq_left h', max_eq_right (by linarith)]
      refine (timeDependentFlowOf_trans hc hX₁ (a - 1) (b + 1) s n).symm.trans ?_
      exact timeDependentFlowOf_eq_self_of_forall_mem_uIcc_eq_zero hX₁ _ _ fun u hu ↦
        hX₀ u (.inr (by rw [uIcc_of_le h'] at hu; exact hu.1)) _
  · dsimp only [Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]
    rw [← ha (a - 1) (by linarith)]
    exact timeDependentFlowOf_eq_of_forall_hasMFDerivAt (fun _ ↦ hX₁.contMDiffAt) hXγ _ _

/-- **Tubes exist around every smooth path constant near `±∞`**: such a path is the core
`s ↦ (Θ (s, 0)).2` of a tube. -/
theorem exists_isPathTube {γ : ℝ → N} (hγ : ContMDiff 𝓘(ℝ, ℝ) J ∞ γ) {a b : ℝ}
    (ha : ∀ s ≤ a, γ s = γ a) (hb : ∀ s, b ≤ s → γ s = γ b) :
    ∃ Θ : OpenPartialHomeomorph (ℝ × E) (ℝ × N), IsPathTube J (γ a) (γ b) Θ ∧
      ∀ s, Θ (s, 0) = (s, γ s) := by
  have hb' : ∀ s, max a b ≤ s → γ s = γ (max a b) := fun s hs ↦ by
    rw [hb s ((le_max_right a b).trans hs), hb _ (le_max_right a b)]
  obtain ⟨Φ, hfst, hΦ, hΦ', hstat, hcore⟩ :=
    exists_homeomorph_apply_mk_eq hγ (le_max_left a b) ha hb'
  obtain ⟨φ, hγφ, hφ, hφs, hφs'⟩ := exists_openPartialHomeomorph_apply_eq_zero J ∞ (γ a)
  have hφ₀ : (0 : E) ∈ φ.target := hφ ▸ φ.map_source hγφ
  have hφ' : φ.symm 0 = γ a := by rw [← hφ, φ.left_inv hγφ]
  -- The tube is a chart at the starting point, moved along the path.
  set Θ := ((OpenPartialHomeomorph.refl ℝ).prod φ.symm).trans Φ.toOpenPartialHomeomorph with hΘ
  have hmem (z : ℝ × E) : z ∈ Θ.source ↔ z.2 ∈ φ.target := by simp [hΘ]
  have happly (z : ℝ × E) : Θ z = Φ (z.1, φ.symm z.2) := rfl
  have hzero (s : ℝ) : Θ (s, 0) = (s, γ s) := by rw [happly, hφ', hcore]
  refine ⟨Θ, ⟨fun _ ↦ hfst _, ?_, ?_, fun s ↦ (hmem _).2 hφ₀, a - 1, max a b + 1,
    ⟨by linarith [le_max_left a b], fun s v ↦ by simp only [hmem], fun {s v} _ ↦ hstat s _,
      (hmem _).2 hφ₀, (hmem _).2 hφ₀⟩, ?_, ?_⟩, hzero⟩
  · exact hΦ.comp_contMDiffOn (contMDiffOn_fst.prodMk
      (hφs'.comp contMDiffOn_snd fun z hz ↦ (hmem z).1 hz))
  · have hmem' (z : ℝ × N) (hz : z ∈ Θ.target) : (Φ.symm z).2 ∈ φ.source := by
      simpa [hΘ] using hz
    exact (contMDiff_fst.comp hΦ').contMDiffOn.prodMk
      (hφs.comp (contMDiff_snd.comp hΦ').contMDiffOn hmem')
  · rw [hzero, ha _ (by linarith)]
  · rw [hzero, hb _ (by linarith [le_max_right a b])]

end Existence

end TauCeti
