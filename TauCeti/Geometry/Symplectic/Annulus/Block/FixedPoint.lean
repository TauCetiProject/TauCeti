/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Annulus.Block.ClosingBlock
public import TauCeti.Geometry.Symplectic.Annulus.Block.QuotientFlow
import TauCeti.AlgebraicTopology.AlexanderSpanier.Cube
import TauCeti.Dynamics.Circle.RotationNumber.Displacement
import TauCeti.Dynamics.Flow.ExitTime.CupLength

/-!
# Two fixed points of a chain of twist maps

Let `F_0, …, F_(n-1)` be maps of the plane, injective on the strip `ℝ × [0, 1]` and mapping the
strip and each of its boundary lines into themselves, whose first components `X_k` are continuous
on the strip, commute there with the deck translation `(x, y) ↦ (x + 1, y)`, and are strictly
increasing in the position, strictly increasing in the momentum for the positive factors `k ∈ P`
and strictly decreasing for the others. Suppose that
the chain displaces the lower boundary line strictly to the left and the upper one strictly to the
right: the broken orbit with all momenta `0` ends to the left of its starting position, and the
one with all momenta `1` to the right. Let `S_k` be generating functions of the `F_k` over their
bands `W_k = {(x, X_k(x, y)) | y ∈ [0, 1]}`, in the convention `y = -∂₁ S_k(x, X)`,
`Y = ∂₂ S_k(x, X)`, invariant under `(x, X) ↦ (x + 1, X + 1)` and `C²` on open neighbourhoods
`U_k` of the bands in which the momentum `-∂₁ S_k` cuts out the band, and let them satisfy at the
faces `y_k ∈ {0, 1}` of the bands the pointwise conditions of the exit-time theorem
`TauCeti.exitTime_globalFlow_coe_eq_zero_iff`: the face identity of the second derivatives, and
mixed second derivatives `∂₁∂₂ S_k` negative for the positive factors and positive for the others,
no two cyclically consecutive factors being positive.

This file proves that the cyclic action `W(q) = Σ_k S_k(q_k, q_(k+1))`, descended to the diagonal
quotient of the configuration space, has at least two critical points in the compact block of
configurations whose every edge lies in its band
(`TauCeti.two_le_encard_setOf_mem_and_mvfderiv_quotientCyclicAction_eq_zero`). Consequently the
chain has two periodic chains `z_(k+1) = F_k(z_k)`, with momenta of `z_0` in the open interval
`(0, 1)`, whose initial points `z_0` are distinct points of the annulus `(ℝ / ℤ) × [0, 1]`
(`TauCeti.exists_periodic_prodMap_coe_ne_and_snd_mem_Ioo`): two fixed points of the composite
`F_(n-1) ∘ ⋯ ∘ F_0` in the interior of the annulus which are not deck translates of each other.

The proof is the count of Conley and Zehnder
(`Flow.two_le_encard_setOf_mem_and_forall_apply_eq_of_angleClass_ne_zero`), applied to the global
flow of a complete vector field equal to the negative gradient of `W` near the block
(`TauCeti.exists_isCompleteVectorField_eventuallyEq_neg_mgradient_quotientCyclicAction`). Its
inputs are:

* the exit time of the flow from the block is continuous on the block, and vanishes exactly at
  the configurations with the momentum of some negative factor on a face
  (`TauCeti.continuousOn_exitTime_globalFlow`, `TauCeti.exitTime_globalFlow_coe_eq_zero_iff`);
* this exit set is the preimage of `(ℝ / ℤ) × ∂[0, 1]^K`, `K` the number of negative factors,
  under the projection of the block recording the starting point and the negative momenta, along
  which the block is fibre homotopy equivalent to `(ℝ / ℤ) × [0, 1]^K`
  (`TauCeti.annulusQuotientCyclicBlockFiberHomotopyEquiv`), so the pair of the block and its exit
  set has a shifted cup module
  (`TauCeti.AlexanderSpanier.exists_bijective_relativeCohomologyCup_preimage_cubeBoundary`), and
  the circle coordinate of the block has a section, hence nonzero angle class;
* the action strictly decreases along the nonconstant orbits of the flow
  (`TauCeti.quotientCyclicAction_globalFlow_lt`).

The rest points of the flow in the block are critical points of `W`, and two critical points with
distinct classes in the diagonal quotient give periodic chains with distinct annulus points
(`TauCeti.exists_periodic_prodMap_coe_ne_of_isStripGenerating`). No critical point has a momentum
on a boundary line (`TauCeti.stripGeneratingSource_snd_mem_Ioo_of_fderiv_cyclicAction_eq_zero`).

The hypotheses on the first components are those of the deformation of the block onto its circle
of diagonal roots, with the boundary displacements strict. The strictness also shows that no
configuration of the block has all its momenta on one face. That the output momentum of a factor
lies on a face only when its input momentum does follows from injectivity of the factors on the
strip, each boundary line being mapped onto itself.

## Main results

* `TauCeti.two_le_encard_setOf_mem_and_mvfderiv_quotientCyclicAction_eq_zero`: the descended
  cyclic action has two critical points in the block.
* `TauCeti.exists_periodic_prodMap_coe_ne_and_snd_mem_Ioo`: the chain has two periodic chains
  with distinct interior annulus points.

## References

* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
-/

public section

open Set Function Topology TauCeti.Manifold TauCeti.AlexanderSpanier unitInterval
open scoped Manifold ContDiff

namespace TauCeti

variable {n : ℕ} [NeZero n] {F : ℕ → ℝ × ℝ → ℝ × ℝ}

/-! ### The factors -/

section Factors

variable (hc : ∀ k < n, ContinuousOn (fun q ↦ (F k q).1) (univ ×ˢ Icc 0 1))
  (hF : ∀ k < n, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (F k (x + 1, t)).1 = (F k (x, t)).1 + 1)

include hF in
/-- The band of a factor is the band of the map keeping its first component and the momentum,
which commutes with the deck translation on the strip. -/
private theorem band_eq_and_add_one_zero (k : ZMod n) :
    stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1) =
        stripTwistCoord (fun q ↦ ((F k.val q).1, q.2)) '' (Prod.snd ⁻¹' Icc 0 1) ∧
      ∀ q ∈ Prod.snd ⁻¹' Icc (0 : ℝ) 1, ((F k.val (q + (1, 0))).1, (q + (1, 0)).2) =
        ((F k.val q).1, q.2) + (1, 0) :=
  -- The twist coordinates only see the first component, which commutes with the translation.
  ⟨congrArg (· '' _) (funext fun _ ↦ by simp), fun q hq ↦ Prod.ext
    (by simpa [Prod.add_def] using hF k.val (ZMod.val_lt k) q.1 q.2 hq) (by simp)⟩

include hF in
/-- The band of a factor is invariant under the diagonal translation `(x, X) ↦ (x + 1, X + 1)`. -/
private theorem add_one_one_mem_band_iff (k : ZMod n) (z : ℝ × ℝ) :
    z + (1, 1) ∈ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1) ↔
      z ∈ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1) := by
  rw [(band_eq_and_add_one_zero hF k).1]
  exact add_mem_image_stripTwistCoord_iff (band_eq_and_add_one_zero hF k).2 z

include hc hF in
/-- The block of the bands of the factors is compact. -/
private theorem isCompact_quotientCyclicBlock_band :
    IsCompact (quotientCyclicBlock fun k : ZMod n ↦
      stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)) := by
  simp_rw [fun k : ZMod n ↦ (band_eq_and_add_one_zero hF k).1]
  exact isCompact_quotientCyclicBlock_image_stripTwistCoord isCompact_Icc
    (fun k ↦ (univ_prod ▸ hc _ (ZMod.val_lt k)).prodMk continuousOn_snd)
    fun k ↦ (band_eq_and_add_one_zero hF k).2

omit [NeZero n] in
include hc hF in
/-- A factor whose first component is strictly increasing in the position along a line `y = c` of
the strip maps that line onto all positions. -/
private theorem exists_fst_apply_eq {k : ℕ} (hk : k < n) {c : ℝ} (hc01 : c ∈ Icc (0 : ℝ) 1)
    (hx : StrictMono fun x ↦ (F k (x, c)).1) (X : ℝ) : ∃ s, (F k (s, c)).1 = X := by
  have hf : Continuous fun x ↦ (F k (x, c)).1 :=
    (hc k hk).comp_continuous (continuous_id.prodMk continuous_const)
      fun x ↦ ⟨mem_univ x, hc01⟩
  have hadd (x : ℝ) : (F k (x + 1, c)).1 = (F k (x, c)).1 + 1 := hF k hk x c hc01
  simpa only [CircleDeg1Lift.coe_ofInjective] using
    (CircleDeg1Lift.ofInjective _ hf hx.injective hadd).continuous_iff_surjective.1
      (CircleDeg1Lift.continuous_ofInjective hf hx.injective hadd) X

end Factors

/-! ### Orbits along the boundary lines -/

section Boundary

variable (h₀ : ∀ x, stripClosingDefect F n x 0 < 0) (h₁ : ∀ x, 0 < stripClosingDefect F n x 1)
  (hline₀ : ∀ k < n, ∀ x, (F k (x, 0)).2 = 0) (hline₁ : ∀ k < n, ∀ x, (F k (x, 1)).2 = 1)

omit [NeZero n] in
include h₀ hline₀ in
/-- An orbit of the chain along the lower boundary line ends to the left of its start. -/
private theorem fst_lt_of_orbit_zero (x : ℝ) (z : ℕ → ℝ × ℝ)
    (hz : ∀ k < n, z (k + 1) = F (k : ZMod n).val (z k)) (hz0 : z 0 = (x, 0)) : (z n).1 < x := by
  have h := stripBrokenOrbitEnd_const_eq_of_orbit hline₀
    (fun k hk ↦ by rw [hz k hk, ZMod.val_cast_of_lt hk]) hz0
  have h₀x := h₀ x
  rw [stripClosingDefect_def, Pi.zero_def, h] at h₀x
  linarith

omit [NeZero n] in
include h₁ hline₁ in
/-- An orbit of the chain along the upper boundary line ends to the right of its start. -/
private theorem lt_fst_of_orbit_one (x : ℝ) (z : ℕ → ℝ × ℝ)
    (hz : ∀ k < n, z (k + 1) = F (k : ZMod n).val (z k)) (hz0 : z 0 = (x, 1)) : x < (z n).1 := by
  have h := stripBrokenOrbitEnd_const_eq_of_orbit hline₁
    (fun k hk ↦ by rw [hz k hk, ZMod.val_cast_of_lt hk]) hz0
  have h₁x := h₁ x
  rw [stripClosingDefect_def, Pi.one_def, h] at h₁x
  linarith

end Boundary

/-! ### Two critical points of the cyclic action -/

section Count

variable {P : Set ℕ} [DecidablePred (· ∈ P)] {S : ZMod n → ℝ × ℝ → ℝ}
  {U : ZMod n → Set (ℝ × ℝ)}
  (hc : ∀ k < n, ContinuousOn (fun q ↦ (F k q).1) (univ ×ˢ Icc 0 1))
  (hF : ∀ k < n, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (F k (x + 1, t)).1 = (F k (x, t)).1 + 1)
  (hx : ∀ k < n, ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun x ↦ (F k (x, t)).1)
  (hP : ∀ k < n, k ∈ P → ∀ x, StrictMonoOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
  (hN : ∀ k < n, k ∉ P → ∀ x, StrictAntiOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
  (h₀ : ∀ x, stripClosingDefect F n x 0 < 0) (h₁ : ∀ x, 0 < stripClosingDefect F n x 1)
  (hmaps : ∀ k < n, ∀ p : ℝ × ℝ, p.2 ∈ Icc (0 : ℝ) 1 → (F k p).2 ∈ Icc (0 : ℝ) 1)
  (hinjF : ∀ k < n, InjOn (F k) (Prod.snd ⁻¹' Icc 0 1))
  (hline₀ : ∀ k < n, ∀ x, (F k (x, 0)).2 = 0) (hline₁ : ∀ k < n, ∀ x, (F k (x, 1)).2 = 1)
  (hS : ∀ k, Periodic (S k) (1, 1))
  (hgen : ∀ k : ZMod n, IsStripGenerating (S k) (F k.val) (Prod.snd ⁻¹' Icc 0 1)
    (stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)))
  (hU : ∀ k, IsOpen (U k))
  (hWU : ∀ k, stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1) ⊆ U k)
  (hSU : ∀ k, ContDiffOn ℝ 2 (S k) (U k))
  (hband : ∀ k, ∀ z ∈ U k, z ∈ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1) ↔
    (stripGeneratingSource (S k) z).2 ∈ Icc (0 : ℝ) 1)
  (hface : ∀ k, ∀ z ∈ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1),
    (stripGeneratingSource (S k) z).2 ∈ ({0, 1} : Set ℝ) →
      ∃ B, 0 < B ∧ ∀ v, B * fderiv ℝ (fderiv ℝ (S k)) z v (0, 1) =
        -fderiv ℝ (fderiv ℝ (S k)) z v (1, 0))
  (hpos : ∀ k : ZMod n, k.val ∈ P → ∀ z ∈ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1),
    (stripGeneratingSource (S k) z).2 ∈ ({0, 1} : Set ℝ) →
      fderiv ℝ (fderiv ℝ (S k)) z (0, 1) (1, 0) < 0)
  (hneg : ∀ k : ZMod n, k.val ∉ P → ∀ z ∈ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1),
    (stripGeneratingSource (S k) z).2 ∈ ({0, 1} : Set ℝ) →
      0 < fderiv ℝ (fderiv ℝ (S k)) z (0, 1) (1, 0))
  (hPP : ∀ k : ZMod n, k.val ∈ P → (k + 1).val ∉ P)

include hc hF hx hmaps hinjF hline₀ hline₁ hgen in
/-- Over a pair of positions in the band of a factor, the output momentum lies in `[0, 1]`, and it
is on a face exactly when the input momentum is. -/
private theorem stripGeneratingTarget_snd_mem_and_iff {k : ZMod n}
    {z : ℝ × ℝ} (hz : z ∈ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)) :
    (stripGeneratingTarget (S k) z).2 ∈ Icc (0 : ℝ) 1 ∧
      ∀ c ∈ ({0, 1} : Set ℝ), (stripGeneratingTarget (S k) z).2 = c ↔
        (stripGeneratingSource (S k) z).2 = c := by
  have hk := ZMod.val_lt k
  refine ⟨?_, fun c hc01 ↦ ?_⟩
  · rw [← (hgen k).apply_stripGeneratingSource hz]
    exact hmaps _ hk _ ((hgen k).stripGeneratingSource_mem hz)
  have hcI : c ∈ Icc (0 : ℝ) 1 := by
    rcases hc01 with rfl | rfl <;> simp
  have hline : ∀ s, (F k.val (s, c)).2 = c := by
    rcases hc01 with rfl | rfl
    exacts [hline₀ _ hk, hline₁ _ hk]
  refine ((hgen k).stripGeneratingSource_snd_eq_iff hz (hinjF _ hk) hline fun X ↦ ?_).symm
  obtain ⟨s, hs⟩ := exists_fst_apply_eq hc hF hk hcI (hx _ hk c hcI) X
  exact ⟨s, hcI, hs⟩

include h₀ h₁ hline₀ hline₁ hgen in
/-- No configuration of the block has all its momenta on one boundary line, since no orbit of the
chain along a boundary line closes up. -/
private theorem exists_stripGeneratingSource_snd_ne_of_mem_cyclicBlock {q : ZMod n → ℝ}
    (hq : q ∈ cyclicBlock fun k : ZMod n ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1))
    {c : ℝ} (hc : c ∈ ({0, 1} : Set ℝ)) :
    ∃ k, (stripGeneratingSource (S k) (q k, q (k + 1))).2 ≠ c := by
  rcases hc with rfl | rfl
  · exact exists_stripGeneratingSource_snd_ne hgen hq (fun i s ↦ hline₀ _ (ZMod.val_lt i) s)
      fun x z hz hz0 ↦ (fst_lt_of_orbit_zero h₀ hline₀ x z hz hz0).ne
  · exact exists_stripGeneratingSource_snd_ne hgen hq (fun i s ↦ hline₁ _ (ZMod.val_lt i) s)
      fun x z hz hz0 ↦ (lt_fst_of_orbit_one h₁ hline₁ x z hz hz0).ne'

include hc hF hP hN hgen in
/-- A point of the block lies over the faces of the cube of negative momenta exactly when the
momentum of some negative factor of a configuration over it is on a face. -/
private theorem annulusQuotientCyclicBlockProj_coe_mem_iff {q : ZMod n → ℝ}
    (hq : q ∈ cyclicBlock fun k : ZMod n ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)) :
    annulusQuotientCyclicBlockProj P hc hF (injOn_fst_of_strictMonoOn_of_strictAntiOn hP hN)
        ⟨q, coe_mem_quotientCyclicBlock hq⟩ ∈ univ ×ˢ Cube.boundary _ ↔
      ∃ k : ZMod n, k.val ∉ P ∧
        (stripGeneratingSource (S k) (q k, q (k + 1))).2 ∈ ({0, 1} : Set ℝ) := by
  rw [annulusQuotientCyclicBlockProj_apply, mem_prod, and_iff_right (mem_univ _),
    exists_stripGeneratingSource_snd_mem_iff_annulusClosingBlockHomeomorph_symm_mem hc hF _ hgen hq]

include hc hF hx hP hN h₀ h₁ hmaps hinjF hline₀ hline₁ hgen hU hWU hSU hband hface hpos hneg hPP in
/-- **The exit time from the block.** Let `V` be a complete `C¹` vector field on the diagonal
quotient which is the negative gradient of the cyclic action on an open set containing the block.
The exit time of its global flow from the block is continuous on the block, and vanishes exactly
at the points lying over the faces of the cube of negative momenta. -/
private theorem continuousOn_exitTime_and_mem_preimage_iff
    {V : (y : (ZMod n → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod n → ℝ)) →
      TangentSpace 𝓘(ℝ, ZMod n → ℝ) y}
    (hV : ContMDiff 𝓘(ℝ, ZMod n → ℝ) 𝓘(ℝ, ZMod n → ℝ).tangent 1
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, ZMod n → ℝ) _)))
    (hVc : IsCompleteVectorField V)
    {O : Set ((ZMod n → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod n → ℝ))} (hO : IsOpen O)
    (hKO : (quotientCyclicBlock fun k : ZMod n ↦
      stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)) ⊆ O)
    (hVO : letI := diagonalQuotientRiemannianBundle (ZMod n)
      ∀ y ∈ O, V y = -mgradient 𝓘(ℝ, ZMod n → ℝ) (quotientCyclicAction hS) y) :
    ContinuousOn ((globalFlow V hV hVc).exitTime (quotientCyclicBlock fun k : ZMod n ↦
        stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)))
      (quotientCyclicBlock fun k : ZMod n ↦
        stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)) ∧
    ∀ c, c ∈ annulusQuotientCyclicBlockProj P hc hF
        (injOn_fst_of_strictMonoOn_of_strictAntiOn hP hN) ⁻¹' (univ ×ˢ Cube.boundary _) ↔
      (globalFlow V hV hVc).exitTime (quotientCyclicBlock fun k : ZMod n ↦
        stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)) c = 0 := by
  set W := fun k : ZMod n ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc (0 : ℝ) 1)
  set K := quotientCyclicBlock W
  have hmemK (q : ZMod n → ℝ) :
      (q : (ZMod n → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod n → ℝ)) ∈ K ↔ q ∈ cyclicBlock W :=
    coe_mem_quotientCyclicBlock_iff (add_one_one_mem_band_iff hF) q
  have hedge {q : ZMod n → ℝ}
      (hq : (q : (ZMod n → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod n → ℝ)) ∈ K) (k : ZMod n) :
      (q k, q (k + 1)) ∈ W k :=
    mem_cyclicBlock.1 ((hmemK q).1 hq) k
  -- The configurations near the block, on which the lifted flow is the negative gradient flow.
  set Uc : Set (ZMod n → ℝ) := cyclicBlock U ∩ QuotientAddGroup.mk ⁻¹' O
  have hUc : IsOpen Uc := (isOpen_cyclicBlock hU).inter (hO.preimage continuous_quotient_mk')
  have hKUc : QuotientAddGroup.mk ⁻¹' K ⊆ Uc := fun q hq ↦
    ⟨cyclicBlock_mono hWU ((hmemK q).1 hq), hKO hq⟩
  have hK (q : ZMod n → ℝ) (hq : q ∈ Uc) :
      (q : (ZMod n → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod n → ℝ)) ∈ K ↔
        ∀ k, (stripGeneratingSource (S k) (q k, q (k + 1))).2 ∈ Icc (0 : ℝ) 1 := by
    rw [hmemK, mem_cyclicBlock]
    exact forall_congr' fun k ↦ hband k _ (mem_cyclicBlock.1 hq.1 k)
  have hS2 (q : ZMod n → ℝ) (hq : q ∈ Uc) (k : ZMod n) : ContDiffAt ℝ 2 (S k) (q k, q (k + 1)) :=
    (hSU k).contDiffAt ((hU k).mem_nhds (mem_cyclicBlock.1 hq.1 k))
  -- The face hypotheses of the exit-time theorem at the configurations over the block.
  have htgt (q : ZMod n → ℝ)
      (hq : (q : (ZMod n → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod n → ℝ)) ∈ K) (k : ZMod n) :=
    stripGeneratingTarget_snd_mem_and_iff hc hF hx hmaps hinjF hline₀ hline₁ hgen (hedge hq k)
  have hfull (q : ZMod n → ℝ)
      (hq : (q : (ZMod n → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod n → ℝ)) ∈ K) (c : ℝ)
      (hc : c ∈ ({0, 1} : Set ℝ)) :=
    exists_stripGeneratingSource_snd_ne_of_mem_cyclicBlock h₀ h₁ hline₀ hline₁ hgen
      ((hmemK q).1 hq) hc
  refine ⟨continuousOn_exitTime_globalFlow (P := {k : ZMod n | k.val ∈ P}) hS hV hVc hUc hKUc hK
    hS2 (fun q hq ↦ hVO _ hq.2) (fun q hq k ↦ (htgt q hq k).1) (fun q hq k ↦ (htgt q hq k).2)
    (fun q hq k ↦ hface k _ (hedge hq k)) (fun q hq k hk ↦ hpos k hk _ (hedge hq k))
    (fun q hq k hk ↦ hneg k hk _ (hedge hq k)) hPP hfull
    (isCompact_quotientCyclicBlock_band hc hF).isClosed, fun c ↦ ?_⟩
  -- The exit set is the preimage of the faces of the cube of negative momenta.
  obtain ⟨c, hcK⟩ := c
  obtain ⟨q, hq, rfl⟩ : c ∈ QuotientAddGroup.mk '' cyclicBlock W := by
    rw [← quotientCyclicBlock_def]
    exact hcK
  rw [mem_preimage, annulusQuotientCyclicBlockProj_coe_mem_iff hc hF hP hN hgen hq,
    exitTime_globalFlow_coe_eq_zero_iff (P := {k : ZMod n | k.val ∈ P}) hS hV hVc hUc hKUc hK hS2
      (fun q hq ↦ hVO _ hq.2) (fun q hq k ↦ (htgt q hq k).1) (fun q hq k ↦ (htgt q hq k).2)
      (fun q hq k ↦ hface k _ (hedge hq k)) (fun q hq k hk ↦ hpos k hk _ (hedge hq k))
      (fun q hq k hk ↦ hneg k hk _ (hedge hq k)) hPP hfull hcK]
  simp only [mem_ofPred_eq]

omit [DecidablePred (· ∈ P)] in
include hc hF hx hP hN h₀ h₁ hmaps hinjF hline₀ hline₁ hgen hU hWU hSU hband hface hpos hneg hPP in
/-- **The cyclic action has two critical points in the block.** Let `F_0, …, F_(n-1)` be maps of
the strip `ℝ × [0, 1]`, injective on it and mapping it and each of its boundary lines into
themselves, whose first components are continuous, commute with the deck translation, are strictly
increasing in the position, and strictly increasing in the momentum for the factors in `P` and
strictly decreasing for the others, such that the chain displaces the lower boundary line strictly
to the left and the upper one strictly to the right. Let `S_k` generate `F_k` over its band
`W_k = {(x, X_k(x, y)) | y ∈ [0, 1]}`, be invariant under `(x, X) ↦ (x + 1, X + 1)` and `C²` on an
open neighbourhood `U_k` of `W_k` in which the momentum `-∂₁ S_k` cuts out `W_k`, and let the face
conditions of `TauCeti.exitTime_globalFlow_coe_eq_zero_iff` hold on the bands, no two cyclically
consecutive factors being positive. Then the cyclic action, descended to the diagonal quotient,
has at least two critical points in the block of configurations with every edge in its band. -/
theorem two_le_encard_setOf_mem_and_mvfderiv_quotientCyclicAction_eq_zero :
    2 ≤ {y ∈ quotientCyclicBlock fun k : ZMod n ↦
        stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1) |
      mvfderiv 𝓘(ℝ, ZMod n → ℝ) (quotientCyclicAction hS) y = 0}.encard := by
  classical
  let := diagonalQuotientRiemannianBundle (ZMod n)
  set W := fun k : ZMod n ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc (0 : ℝ) 1)
  set K := quotientCyclicBlock W
  have hKc : IsCompact K := isCompact_quotientCyclicBlock_band hc hF
  -- The complete cut-off negative gradient field, equal to `-grad W` on an open set `O ⊇ K`.
  obtain ⟨V, hV, hVc, hVK, hVg, C, -, hCU, hV0⟩ :=
    exists_isCompleteVectorField_eventuallyEq_neg_mgradient_quotientCyclicAction hS le_rfl hU
      (fun k ↦ (hSU k).of_le (by norm_num)) hKc (quotientCyclicBlock_mono hWU)
  obtain ⟨O, hO, hKO, hVO⟩ := eventually_nhdsSet_iff_exists.1 hVK
  set φ := globalFlow V hV hVc
  obtain ⟨hτ, hL⟩ := continuousOn_exitTime_and_mem_preimage_iff hc hF hx hP hN h₀ h₁ hmaps hinjF
    hline₀ hline₁ hS hgen hU hWU hSU hband hface hpos hneg hPP hV hVc hO hKO hVO
  -- The cup module of the pair of the block and its exit set.
  set Φ := annulusQuotientCyclicBlockFiberHomotopyEquiv hc hF hx hP hN (fun x ↦ (h₀ x).le)
    (fun x ↦ (h₁ x).le)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  obtain ⟨u, hu⟩ := exists_bijective_relativeCohomologyCup_preimage_cubeBoundary (R := ℝ) (Λ := ℝ) Φ
  -- The circle coordinate of the block has a section, so its angle class is nonzero.
  have hf : angleClass ℝ (ContinuousMap.fst.comp (annulusQuotientCyclicBlockProj P hc hF
      (injOn_fst_of_strictMonoOn_of_strictAntiOn hP hN))) ≠ 0 :=
    angleClass_ne_zero_of_comp_eq_id ℝ (s := Φ.invFun.comp ⟨fun x ↦ (x, 0), by fun_prop⟩)
      (ContinuousMap.ext fun x ↦ congrArg Prod.fst (DFunLike.congr_fun Φ.comp_invFun (x, 0)))
  -- The action is continuous near the block and strictly decreases along nonconstant orbits.
  have hWc : ContinuousOn (quotientCyclicAction hS) {y | ∀ t, φ t y ∈ K} := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ : y ∈ QuotientAddGroup.mk '' cyclicBlock W := by
      rw [← quotientCyclicBlock_def]
      simpa using hy 0
    exact (contMDiffAt_quotientCyclicAction hS (n := 2) fun k ↦ (hSU k).contDiffAt
      ((hU k).mem_nhds (hWU k (mem_cyclicBlock.1 hq k)))).continuousAt.continuousWithinAt
  have hW (y : (ZMod n → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod n → ℝ)) (_ : ∀ t, φ t y ∈ K)
      (t : ℝ) (ht : 0 < t) (hty : φ t y ≠ y) :
      quotientCyclicAction hS (φ t y) < quotientCyclicAction hS y :=
    quotientCyclicAction_globalFlow_lt hS hV hVc hU (fun k ↦ (hSU k).of_le one_le_two)
      (fun y ↦ (hVg y).imp fun _ hc ↦ ⟨hc.1.1, hc.2⟩) (fun y hy ↦ hV0 y fun hyC ↦ hy (hCU hyC))
      ht hty
  -- The count of Conley and Zehnder; rest points of the flow in the block are critical points.
  refine (Flow.two_le_encard_setOf_mem_and_forall_apply_eq_of_angleClass_ne_zero hKc
    ⟨_, (Φ.invFun (0, 0)).property⟩ hτ hL u (fun j ↦ (hu j).2.injective) hWc hW hf).trans
    (encard_le_encard fun y ⟨hy, hrest⟩ ↦ ⟨hy, ?_⟩)
  have h := (forall_globalFlow_eq_self_iff hV hVc y).1 hrest
  rwa [hVO y (hKO hy), neg_eq_zero, mgradient_eq_zero_iff] at h

omit [DecidablePred (· ∈ P)] in
include hc hF hx hP hN h₀ h₁ hmaps hinjF hline₀ hline₁ hS hgen hU hWU hSU hband hface hpos hneg
  hPP in
/-- **Two fixed points of a chain of twist maps.** Under the hypotheses of
`TauCeti.two_le_encard_setOf_mem_and_mvfderiv_quotientCyclicAction_eq_zero`, the chain
`F_0, …, F_(n-1)` has two periodic chains `z_(k+1) = F_k(z_k)` in the strip `ℝ × [0, 1]`, with
initial momenta in the open interval `(0, 1)`, whose initial points are distinct points
`(x_0 mod 1, y_0)` of the annulus. Their initial points are fixed points of the composite
`F_(n-1) ∘ ⋯ ∘ F_0` in the interior of the annulus which are not deck translates of each other. -/
theorem exists_periodic_prodMap_coe_ne_and_snd_mem_Ioo :
    ∃ z z' : ZMod n → ℝ × ℝ,
      (∀ k, (z k).2 ∈ Icc (0 : ℝ) 1 ∧ F k.val (z k) = z (k + 1)) ∧
      (∀ k, (z' k).2 ∈ Icc (0 : ℝ) 1 ∧ F k.val (z' k) = z' (k + 1)) ∧
      (z 0).2 ∈ Ioo (0 : ℝ) 1 ∧ (z' 0).2 ∈ Ioo (0 : ℝ) 1 ∧
      Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) id (z 0) ≠ Prod.map (↑) id (z' 0) := by
  set W := fun k : ZMod n ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc (0 : ℝ) 1)
  obtain ⟨y, y', ⟨hy, hcy⟩, ⟨hy', hcy'⟩, hne⟩ := one_lt_encard_iff.1
    (lt_of_lt_of_le (by norm_num) (two_le_encard_setOf_mem_and_mvfderiv_quotientCyclicAction_eq_zero
      hc hF hx hP hN h₀ h₁ hmaps hinjF hline₀ hline₁ hS hgen hU hWU hSU hband hface hpos hneg hPP))
  rw [quotientCyclicBlock_def] at hy hy'
  obtain ⟨q, hq, rfl⟩ := hy
  obtain ⟨q', hq', rfl⟩ := hy'
  rw [mvfderiv_quotientCyclicAction_eq_zero_iff] at hcy hcy'
  obtain ⟨z, z', hz, hz', hzq, hzq', hzz'⟩ := exists_periodic_prodMap_coe_ne_of_isStripGenerating
    hgen hS (add_one_one_mem_band_iff hF) ⟨hq, hcy⟩ ⟨hq', hcy'⟩ hne
  -- The initial state of a periodic chain is the source point over its first two positions, whose
  -- momentum lies in the open interval at a critical point.
  have hIoo {q : ZMod n → ℝ} (hq : q ∈ cyclicBlock W) (hcrit : fderiv ℝ (cyclicAction S) q = 0)
      {z : ZMod n → ℝ × ℝ} (hz : ∀ k, (z k).2 ∈ Icc (0 : ℝ) 1 ∧ F k.val (z k) = z (k + 1))
      (hzq : ∀ k, (z k).1 = q k) : (z 0).2 ∈ Ioo (0 : ℝ) 1 := by
    have hsrc : stripGeneratingSource (S 0) (q 0, q (0 + 1)) = z 0 := by
      have h := (hgen 0).hasFDerivAt (z 0) (hz 0).1
      rw [(hz 0).2, hzq, hzq] at h
      exact (stripGeneratingSource_eq_of_hasFDerivAt h).trans (Prod.ext (hzq 0).symm rfl)
    rw [← hsrc]
    exact stripGeneratingSource_snd_mem_Ioo_of_fderiv_cyclicAction_eq_zero hgen hq hcrit
      (fun i s ↦ hline₀ _ (ZMod.val_lt i) s) (fun i s ↦ hline₁ _ (ZMod.val_lt i) s)
      (fun x z hz hz0 ↦ fst_lt_of_orbit_zero h₀ hline₀ x z hz hz0)
      (fun x z hz hz0 ↦ lt_fst_of_orbit_one h₁ hline₁ x z hz hz0) (hsrc ▸ (hz 0).1)
  exact ⟨z, z', hz, hz', hIoo hq hcy hz hzq, hIoo hq' hcy' hz' hzq', hzz'⟩

end Count

end TauCeti
