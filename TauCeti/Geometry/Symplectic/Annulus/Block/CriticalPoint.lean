/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.ExitTime.CupLength
public import TauCeti.Geometry.Manifold.Algebra.Quotient.Flow
public import TauCeti.Geometry.Symplectic.Annulus.Block.ClosingBlock
public import TauCeti.Geometry.Symplectic.Annulus.Block.ExitTime
import TauCeti.AlgebraicTopology.AlexanderSpanier.Circle
import TauCeti.AlgebraicTopology.AlexanderSpanier.Cube

/-!
# Two critical points of the cyclic action in the block of a chain of twist maps

Let `F_0, …, F_(n-1)` be maps of the strip `ℝ × [0, 1]` commuting with the deck translation, with
first components strictly increasing in the position, strictly increasing in the momentum for the
positive factors `k ∈ P` and strictly decreasing for the negative ones, whose chain displaces the
lower boundary line to the left and the upper one to the right. Let `S_k` generate `F_k` in the
convention `y = -∂₁ S_k(x, X)`, `Y = ∂₂ S_k(x, X)` (`TauCeti.IsStripGenerating`), and let
`W(q) = Σ_k S_k(q_k, q_(k+1))` be their cyclic action, descended to the quotient of the
configuration space `ℤ/n → ℝ` by the diagonal integers (`TauCeti.quotientCyclicAction`). The block
`K` of configurations whose every edge lies in the band of its factor
(`TauCeti.quotientCyclicBlock`) is compact.

This file proves the count of the generating-function proof of the Poincaré–Birkhoff theorem:
**`W` has at least two critical points in `K`**
(`TauCeti.two_le_encard_setOf_mem_quotientCyclicBlock_and_mvfderiv_eq_zero`). Consequently the
chain has two periodic orbits whose initial points are distinct points of the annulus
`(ℝ / ℤ) × [0, 1]` (`TauCeti.exists_periodic_prodMap_coe_ne_of_two_le_encard`), that is, two
fixed points of the composite `F_(n-1) ∘ ⋯ ∘ F_0` which are not deck translates of each other.

The proof applies the Conley–Zehnder count of rest points
(`Flow.two_le_encard_setOf_mem_and_forall_apply_eq_of_angleClass_ne_zero`) to the cut-off negative
gradient flow `ϕ` of `W` on the diagonal quotient
(`TauCeti.exists_isCompleteVectorField_eventuallyEq_neg_mgradient_quotientCyclicAction`), which is
the negative gradient flow near `K`. Its four inputs are assembled from earlier files.

* **The exit time.** The cut-off field lifts to a complete field on the configuration space whose
  flow `ψ` projects to `ϕ` (`AddSubgroup.quotientMk_globalFlow`), and near the block of
  configurations `ψ` moves with velocity `dq_k / dt = y_k - Y_(k-1)`. So the exit time of `ψ` is
  continuous on the block and vanishes exactly when the momentum of some negative factor is on a
  face (`TauCeti.continuousOn_exitTime_of_hasDerivAt_stripGeneratingSource`,
  `TauCeti.exitTime_eq_zero_iff_exists_stripGeneratingSource_snd_mem`), and the same holds for `ϕ`
  on `K` (`Flow.exitTime_preimage`, `Flow.continuousOn_exitTime_of_isLocalHomeomorph`).
* **The shifted cup module.** The exit set is the preimage of `(ℝ / ℤ) × ∂[0, 1]^(n ∖ P)` under the
  fibre homotopy equivalence of `K` with `(ℝ / ℤ) × [0, 1]^(n ∖ P)`
  (`TauCeti.annulusQuotientCyclicBlockProj_mem_iff`,
  `TauCeti.annulusQuotientCyclicBlockFiberHomotopyEquiv`), so cup product with the pulled-back
  class of the cube pair is injective on the cohomology of `K`
  (`TauCeti.AlexanderSpanier.exists_bijective_relativeCohomologyCup_preimage_cubeBoundary`).
* **The circle class.** The starting point `q_0 mod 1` maps `K` to the circle with a continuous
  section, so it has nonzero angle class.
* **The Lyapunov function.** `W` strictly decreases along every nonconstant trajectory of `ϕ`
  (`TauCeti.quotientCyclicAction_lt_of_ne_zero`).

The rest points of `ϕ` in `K` are the zeros of the cut-off field there, which are the critical
points of `W`. The pointwise hypotheses on the momenta and second derivatives of the `S_k` along the
block are those under which the block is an isolating block for the negative gradient flow, as in
`TauCeti.Geometry.Symplectic.Annulus.Block.ExitTime`.

## Main results

* `TauCeti.two_le_encard_setOf_mem_quotientCyclicBlock_and_mvfderiv_eq_zero`: the descended cyclic
  action has at least two critical points in the block.
* `TauCeti.exists_periodic_prodMap_coe_ne_of_two_le_encard`: the chain has two periodic orbits
  with distinct initial points of the annulus.

## References

* C. Conley and E. Zehnder, *The Birkhoff–Lewis fixed point theorem and a conjecture of
  V. I. Arnold*, Invent. Math. 73 (1983), 33–49.
* P. Le Calvez and J. Wang, *Some remarks on the Poincaré–Birkhoff theorem*, Proc. Amer. Math.
  Soc. 138 (2010), 703–715.
-/

public section

open Set Filter Topology Function TauCeti.AlexanderSpanier
open scoped Manifold ContDiff

namespace TauCeti

variable {F : ℕ → ℝ × ℝ → ℝ × ℝ} {n : ℕ} [NeZero n] {P : Set ℕ} [DecidablePred (· ∈ P)]
  {S : ZMod n → ℝ × ℝ → ℝ} {U : ZMod n → Set (ℝ × ℝ)}

/-! ### The band and the lifted flow -/

/-- The band of every factor is invariant under the diagonal translation `(x, X) ↦ (x + 1, X + 1)`,
since its first component commutes with the deck translation. Unlike
`TauCeti.add_mem_image_stripTwistCoord_iff`, this only asks the first components of the factors to
commute with the deck translation, as the closing block does. -/
private theorem add_one_one_mem_band_iff
    (hF : ∀ k < n, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (F k (x + 1, t)).1 = (F k (x, t)).1 + 1)
    (k : ZMod n) (z : ℝ × ℝ) :
    z + (1, 1) ∈ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1) ↔
      z ∈ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1) := by
  have hk := ZMod.val_lt k
  constructor
  · rintro ⟨⟨x, t⟩, ht, h⟩
    refine ⟨(x - 1, t), ht, ?_⟩
    have h1 := hF k.val hk (x - 1) t ht
    rw [sub_add_cancel] at h1
    simp only [stripTwistCoord_apply, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h ⊢
    constructor <;> linarith [h.1, h.2]
  · rintro ⟨⟨x, t⟩, ht, h⟩
    refine ⟨(x + 1, t), ht, ?_⟩
    have h1 := hF k.val hk x t ht
    simp only [stripTwistCoord_apply, Prod.ext_iff, Prod.fst_add, Prod.snd_add] at h ⊢
    constructor <;> linarith [h.1, h.2]

/-- **The velocity of the lifted cut-off flow.** Where a vector field `V` on the diagonal quotient
is the negative gradient of the descended cyclic action, the flow of its lift to the configuration
space moves the positions with velocities `dq_k / dt = y_k - Y_(k-1)`. -/
private theorem hasDerivAt_globalFlow_lift
    (hS : ∀ k, Function.Periodic (S k) (1, 1))
    {V : (y : (ZMod n → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod n → ℝ)) →
      TangentSpace 𝓘(ℝ, ZMod n → ℝ) y}
    (hV : ContMDiff 𝓘(ℝ, ZMod n → ℝ) 𝓘(ℝ, ZMod n → ℝ).tangent 1
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, ZMod n → ℝ) _)))
    (hV' : IsCompleteVectorField (I := 𝓘(ℝ, ZMod n → ℝ))
      (fun z : ZMod n → ℝ ↦ (V z : ZMod n → ℝ)))
    {O : Set ((ZMod n → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod n → ℝ))}
    (hVO : letI := diagonalQuotientRiemannianBundle (ZMod n)
      ∀ y ∈ O, V y = -Manifold.mgradient 𝓘(ℝ, ZMod n → ℝ) (quotientCyclicAction hS) y)
    {q : ZMod n → ℝ} (hqO : (q : (ZMod n → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod n → ℝ)) ∈ O)
    (hSq : ∀ i, DifferentiableAt ℝ (S i) (q i, q (i + 1))) :
    HasDerivAt (fun t ↦ globalFlow (fun z : ZMod n → ℝ ↦ (V z : ZMod n → ℝ))
        (AddSubgroup.contMDiff_vectorField_quotientMk hV) hV' t q) (fun i ↦
      (stripGeneratingSource (S i) (q i, q (i + 1))).2 -
        (stripGeneratingTarget (S (i - 1)) (q (i - 1), q i)).2) 0 := by
  let := diagonalQuotientRiemannianBundle (ZMod n)
  set ψ := globalFlow (fun z : ZMod n → ℝ ↦ (V z : ZMod n → ℝ))
    (AddSubgroup.contMDiff_vectorField_quotientMk hV) hV'
  have hv : (V (q : (ZMod n → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod n → ℝ)) : ZMod n → ℝ) =
      fun i ↦ (stripGeneratingSource (S i) (q i, q (i + 1))).2 -
        (stripGeneratingTarget (S (i - 1)) (q (i - 1), q i)).2 := by
    rw [hVO _ hqO, mgradient_quotientCyclicAction hS hSq]
    funext i
    -- the negation is that of the tangent space, which is `ZMod n → ℝ` by definition
    exact neg_sub _ _
  have h : HasFDerivAt (fun t ↦ ψ t q) ((1 : ℝ →L[ℝ] ℝ).smulRight
      (V (ψ 0 q : (ZMod n → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod n → ℝ)) : ZMod n → ℝ)) 0 :=
    hasMFDerivAt_iff_hasFDerivAt.1
      (isMIntegralCurve_globalFlow (AddSubgroup.contMDiff_vectorField_quotientMk hV) hV' q 0)
  rw [Flow.map_zero_apply, hv] at h
  simpa using h.hasDerivAt

/-! ### The count -/

section Count

variable (hc : ∀ k < n, ContinuousOn (fun q ↦ (F k q).1) (univ ×ˢ Icc 0 1))
  (hF : ∀ k < n, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (F k (x + 1, t)).1 = (F k (x, t)).1 + 1)
  (hx : ∀ k < n, ∀ t ∈ Icc (0 : ℝ) 1, StrictMono fun x ↦ (F k (x, t)).1)
  (hP : ∀ k < n, k ∈ P → ∀ x, StrictMonoOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
  (hN : ∀ k < n, k ∉ P → ∀ x, StrictAntiOn (fun t ↦ (F k (x, t)).1) (Icc 0 1))
  (h₀ : ∀ x, stripClosingDefect F n x 0 ≤ 0) (h₁ : ∀ x, 0 ≤ stripClosingDefect F n x 1)
  (hS : ∀ k, Function.Periodic (S k) (1, 1)) (hU : ∀ k, IsOpen (U k))
  (hSU : ∀ k, ContDiffOn ℝ 2 (S k) (U k))
  (hWU : ∀ k : ZMod n, stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1) ⊆ U k)
  (hgen : ∀ k : ZMod n, IsStripGenerating (S k) (F k.val) (Prod.snd ⁻¹' Icc 0 1)
    (stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)))
  (hUW : ∀ k, ∀ z ∈ U k, (stripGeneratingSource (S k) z).2 ∈ Icc (0 : ℝ) 1 →
    z ∈ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1))
  (htgt : ∀ q ∈ cyclicBlock fun k : ZMod n ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1),
    ∀ k, (stripGeneratingTarget (S k) (q k, q (k + 1))).2 ∈ Icc (0 : ℝ) 1)
  (hiff : ∀ q ∈ cyclicBlock fun k : ZMod n ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1),
    ∀ k, ∀ c ∈ ({0, 1} : Set ℝ), (stripGeneratingTarget (S k) (q k, q (k + 1))).2 = c ↔
      (stripGeneratingSource (S k) (q k, q (k + 1))).2 = c)
  (hface : ∀ q ∈ cyclicBlock fun k : ZMod n ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1),
    ∀ k, (stripGeneratingSource (S k) (q k, q (k + 1))).2 ∈ ({0, 1} : Set ℝ) →
      ∃ B, 0 < B ∧ ∀ v, B * fderiv ℝ (fderiv ℝ (S k)) (q k, q (k + 1)) v (0, 1) =
        -fderiv ℝ (fderiv ℝ (S k)) (q k, q (k + 1)) v (1, 0))
  (hpos : ∀ q ∈ cyclicBlock fun k : ZMod n ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1),
    ∀ k : ZMod n, k.val ∈ P →
      (stripGeneratingSource (S k) (q k, q (k + 1))).2 ∈ ({0, 1} : Set ℝ) →
        fderiv ℝ (fderiv ℝ (S k)) (q k, q (k + 1)) (0, 1) (1, 0) < 0)
  (hneg : ∀ q ∈ cyclicBlock fun k : ZMod n ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1),
    ∀ k : ZMod n, k.val ∉ P →
      (stripGeneratingSource (S k) (q k, q (k + 1))).2 ∈ ({0, 1} : Set ℝ) →
        0 < fderiv ℝ (fderiv ℝ (S k)) (q k, q (k + 1)) (0, 1) (1, 0))
  (hPP : ∀ k : ZMod n, k.val ∈ P → (k + 1).val ∉ P)
  (hfull : ∀ q ∈ cyclicBlock fun k : ZMod n ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1),
    ∀ c ∈ ({0, 1} : Set ℝ), ∃ k, (stripGeneratingSource (S k) (q k, q (k + 1))).2 ≠ c)

omit [DecidablePred (· ∈ P)] in
include hc hF hP hN in
/-- The block of configurations is compact in the diagonal quotient: it is homeomorphic to the
closing block (`TauCeti.annulusClosingBlockHomeomorph`), a closed subset of a compact space. -/
private theorem isCompact_quotientCyclicBlock_band :
    IsCompact (quotientCyclicBlock fun k : ZMod n ↦
      stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)) := by
  classical
  have : CompactSpace (cubeLevelSet (annulusClosingDefect F n P)) := isCompact_iff_compactSpace.1
    (isCompact_cubeLevelSet (continuous_uncurry_annulusClosingDefect hc hF))
  exact isCompact_iff_compactSpace.2 (annulusClosingBlockHomeomorph P hc hF
    (injOn_fst_of_strictMonoOn_of_strictAntiOn hP hN)).compactSpace

include hc hF hP hN hU hSU hWU hgen hUW htgt hiff hface hpos hneg hPP hfull in
/-- **The exit time of the cut-off flow from the block.** Let `V` be a complete `C¹` vector field
on the diagonal quotient, equal to the negative gradient of the descended cyclic action on an
open set `O` containing the block `K`, and vanishing off a compact set. Then the exit time of its
flow from `K` is continuous on `K`, and it vanishes exactly on the preimage of
`(ℝ / ℤ) × ∂[0, 1]^(n ∖ P)` under the projection of `K` recording the starting point and the
negative momenta. -/
private theorem continuousOn_exitTime_and_exitTime_eq_zero_iff
    {V : (y : (ZMod n → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod n → ℝ)) →
      TangentSpace 𝓘(ℝ, ZMod n → ℝ) y}
    (hV : ContMDiff 𝓘(ℝ, ZMod n → ℝ) 𝓘(ℝ, ZMod n → ℝ).tangent 1
      (fun y ↦ (⟨y, V y⟩ : TangentBundle 𝓘(ℝ, ZMod n → ℝ) _)))
    (hVc : IsCompleteVectorField V) {C : Set ((ZMod n → ℝ) ⧸ AddSubgroup.zmultiples 1)}
    (hC : IsCompact C) (hV0 : ∀ y ∉ C, V y = 0)
    {O : Set ((ZMod n → ℝ) ⧸ AddSubgroup.zmultiples (1 : ZMod n → ℝ))} (hO : IsOpen O)
    (hKO : quotientCyclicBlock (fun k : ZMod n ↦
      stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)) ⊆ O)
    (hVO : letI := diagonalQuotientRiemannianBundle (ZMod n)
      ∀ y ∈ O, V y = -Manifold.mgradient 𝓘(ℝ, ZMod n → ℝ) (quotientCyclicAction hS) y) :
    ContinuousOn ((globalFlow V hV hVc).exitTime (quotientCyclicBlock fun k : ZMod n ↦
        stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)))
      (quotientCyclicBlock fun k : ZMod n ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)) ∧
      ∀ x, x ∈ annulusQuotientCyclicBlockProj P hc hF
          (injOn_fst_of_strictMonoOn_of_strictAntiOn hP hN) ⁻¹' (univ ×ˢ Cube.boundary _) ↔
        (globalFlow V hV hVc).exitTime (quotientCyclicBlock fun k : ZMod n ↦
          stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)) x = 0 := by
  set W : ZMod n → Set (ℝ × ℝ) := fun k ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)
  have hinj := injOn_fst_of_strictMonoOn_of_strictAntiOn hP hN
  have hmk : QuotientAddGroup.mk ⁻¹' quotientCyclicBlock W = cyclicBlock W :=
    Set.ext (coe_mem_quotientCyclicBlock_iff (add_one_one_mem_band_iff hF))
  have hV' := AddSubgroup.isCompleteVectorField_quotientMk hV hC hV0
  have hproj := AddSubgroup.quotientMk_globalFlow hV hVc hV'
  -- the open set of configurations near the block on which the lifted field is `-grad W`
  set Uc : Set (ZMod n → ℝ) := cyclicBlock U ∩ QuotientAddGroup.mk ⁻¹' O
  have hUc : IsOpen Uc := (isOpen_cyclicBlock hU).inter (hO.preimage continuous_quotient_mk')
  have hKUc : cyclicBlock W ⊆ Uc := fun q hq ↦ ⟨cyclicBlock_mono hWU hq,
    hKO (by rw [← Set.mem_preimage (f := QuotientAddGroup.mk), hmk]; exact hq)⟩
  have hK (q) (hq : q ∈ Uc) : q ∈ cyclicBlock W ↔
      ∀ k, (stripGeneratingSource (S k) (q k, q (k + 1))).2 ∈ Icc (0 : ℝ) 1 :=
    ⟨fun hqW k ↦ ((hgen k).mem_image_stripTwistCoord_iff (hinj k.val (ZMod.val_lt k))
        (mem_cyclicBlock.1 hqW k) subset_rfl).1 (mem_cyclicBlock.1 hqW k),
      fun h ↦ mem_cyclicBlock.2 fun k ↦ hUW k _ (mem_cyclicBlock.1 hq.1 k) (h k)⟩
  have hSc (q) (hq : q ∈ Uc) (k) : ContDiffAt ℝ 2 (S k) (q k, q (k + 1)) :=
    (hSU k).contDiffAt ((hU k).mem_nhds (mem_cyclicBlock.1 hq.1 k))
  have hψ (q) (hq : q ∈ Uc) : HasDerivAt (fun t ↦ globalFlow (fun z : ZMod n → ℝ ↦
      (V z : ZMod n → ℝ)) (AddSubgroup.contMDiff_vectorField_quotientMk hV) hV' t q) (fun i ↦
        (stripGeneratingSource (S i) (q i, q (i + 1))).2 -
          (stripGeneratingTarget (S (i - 1)) (q (i - 1), q i)).2) 0 :=
    hasDerivAt_globalFlow_lift hS hV hV' hVO hq.2 fun i ↦
      (hSc q hq i).differentiableAt (by norm_num)
  refine ⟨Flow.continuousOn_exitTime_of_isLocalHomeomorph
    ((AddSubgroup.zmultiples (1 : ZMod n → ℝ)).isLocalDiffeomorph_quotientMk
      (I := 𝓘(ℝ, ZMod n → ℝ)) (n := 1)).isLocalHomeomorph hproj
    (fun y _ ↦ QuotientAddGroup.mk_surjective y) ?_, ?_⟩
  · rw [hmk]
    exact continuousOn_exitTime_of_hasDerivAt_stripGeneratingSource (P := {k | k.val ∈ P}) hUc
      hKUc hK hSc hψ htgt hiff hface hpos hneg hPP hfull
      (hmk ▸ (isCompact_quotientCyclicBlock_band hc hF hP hN).isClosed.preimage
        continuous_quotient_mk')
  · rintro ⟨y, hy⟩
    rw [quotientCyclicBlock_def] at hy
    obtain ⟨q, hq, rfl⟩ := hy
    rw [← Flow.exitTime_preimage hproj, hmk,
      exitTime_eq_zero_iff_exists_stripGeneratingSource_snd_mem (P := {k | k.val ∈ P}) hUc hKUc hK
        hSc hψ htgt hiff hface hpos hneg hPP hfull hq]
    simp only [mem_ofPred_eq]
    rw [exists_stripGeneratingSource_snd_mem_iff_annulusClosingBlockHomeomorph_symm_mem hc hF hinj
        hgen hq]
    simp only [mem_preimage, annulusQuotientCyclicBlockProj_apply, mem_prod, mem_univ, true_and]

include hc hF hx hP hN h₀ h₁ in
/-- **The cohomological inputs of the count.** The block carries a class `u` of its pair with the
exit set, cup product with which is injective on its cohomology, and its circle coordinate
`q_0 mod 1` has nonzero angle class. Both come from the fibre homotopy equivalence of the block
with `(ℝ / ℤ) × [0, 1]^(n ∖ P)`. -/
private theorem exists_injective_relativeCohomologyCup_and_angleClass_ne_zero :
    (∃ u : relativeCohomology ℝ ℝ (annulusQuotientCyclicBlockProj P hc hF
        (injOn_fst_of_strictMonoOn_of_strictAntiOn hP hN) ⁻¹' (univ ×ˢ Cube.boundary _))
        (Fintype.card {i : Fin n // (i : ℕ) ∉ P}),
      ∀ j, Function.Injective fun w : cohomology ℝ (quotientCyclicBlock fun k : ZMod n ↦
          stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)) ℝ j ↦
        relativeCohomologyCup ℝ ℝ _ j _ (j + Fintype.card {i : Fin n // (i : ℕ) ∉ P}) rfl w u) ∧
      angleClass ℝ (ContinuousMap.fst.comp (annulusQuotientCyclicBlockProj P hc hF
        (injOn_fst_of_strictMonoOn_of_strictAntiOn hP hN))) ≠ 0 := by
  set Φ := annulusQuotientCyclicBlockFiberHomotopyEquiv hc hF hx hP hN h₀ h₁
  have := isCompact_iff_compactSpace.1 (isCompact_quotientCyclicBlock_band hc hF hP hN)
  obtain ⟨u, hu⟩ := exists_bijective_relativeCohomologyCup_preimage_cubeBoundary (R := ℝ) (Λ := ℝ) Φ
  exact ⟨⟨u, fun j ↦ (hu j).2.injective⟩, angleClass_ne_zero_of_comp_eq_id ℝ
    (s := Φ.invFun.comp ⟨fun x ↦ (x, 0), by fun_prop⟩)
    (ContinuousMap.ext fun x ↦ congrArg Prod.fst (DFunLike.congr_fun Φ.comp_invFun (x, 0)))⟩

omit [DecidablePred (· ∈ P)] in
include hc hF hx hP hN h₀ h₁ hU hSU hWU hgen hUW htgt hiff hface hpos hneg hPP hfull in
/-- **The cyclic action has two critical points in the block.** For a chain of twist maps of the
strip, increasing in the momentum for the positive factors `k ∈ P` and decreasing for the others,
commuting with the deck translation and displacing the lower boundary line to the left and the
upper one to the right, generated by functions `S_k` along which the block of configurations is
an isolating block for the negative gradient flow, the descended cyclic action has at least two
critical points in the block. -/
theorem two_le_encard_setOf_mem_quotientCyclicBlock_and_mvfderiv_eq_zero :
    2 ≤ {y ∈ quotientCyclicBlock fun k : ZMod n ↦
        stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1) |
      mvfderiv 𝓘(ℝ, ZMod n → ℝ) (quotientCyclicAction hS) y = 0}.encard := by
  classical
  let := diagonalQuotientRiemannianBundle (ZMod n)
  set W : ZMod n → Set (ℝ × ℝ) := fun k ↦ stripTwistCoord (F k.val) '' (Prod.snd ⁻¹' Icc 0 1)
  have hKc := isCompact_quotientCyclicBlock_band hc hF hP hN
  -- the cut-off negative gradient field and its open set of agreement
  obtain ⟨V, hV, hVc, hVeq, hVmul, C, hC, hCU, hV0⟩ :=
    exists_isCompleteVectorField_eventuallyEq_neg_mgradient_quotientCyclicAction hS (n := 1) le_rfl
      hU (fun k ↦ (hSU k).of_le (by norm_num)) hKc (quotientCyclicBlock_mono hWU)
  obtain ⟨O, hO, hKO, hVO⟩ := mem_nhdsSet_iff_exists.1 hVeq
  replace hVO : ∀ y ∈ O, V y = -Manifold.mgradient 𝓘(ℝ, ZMod n → ℝ) (quotientCyclicAction hS) y :=
    fun y hy ↦ hVO hy
  set ϕ := globalFlow V hV hVc
  obtain ⟨hτ, hL⟩ := continuousOn_exitTime_and_exitTime_eq_zero_iff hc hF hP hN hS hU hSU hWU hgen
    hUW htgt hiff hface hpos hneg hPP hfull hV hVc hC hV0 hO hKO hVO
  obtain ⟨⟨u, hu⟩, hf⟩ :=
    exists_injective_relativeCohomologyCup_and_angleClass_ne_zero hc hF hx hP hN h₀ h₁
  have hne : (quotientCyclicBlock W).Nonempty := ⟨_,
    ((annulusQuotientCyclicBlockFiberHomotopyEquiv hc hF hx hP hN h₀ h₁).invFun (0, 0)).property⟩
  -- the descended action is a Lyapunov function for the cut-off flow
  have hWc : ContinuousOn (quotientCyclicAction hS) {x | ∀ t, ϕ t x ∈ quotientCyclicBlock W} := by
    rintro x hx
    have hxU := quotientCyclicBlock_mono hWU (Flow.map_zero_apply ϕ x ▸ hx 0)
    rw [quotientCyclicBlock_def] at hxU
    obtain ⟨q, hq, rfl⟩ := hxU
    exact (contMDiffAt_quotientCyclicAction hS (n := 0) fun k ↦ ((hSU k).contDiffAt
      ((hU k).mem_nhds (mem_cyclicBlock.1 hq k))).of_le (by norm_num)).continuousAt
      |>.continuousWithinAt
  have hW (x) (_ : ∀ t, ϕ t x ∈ quotientCyclicBlock W) (t : ℝ) (ht : 0 < t) (hxt : ϕ t x ≠ x) :
      quotientCyclicAction hS (ϕ t x) < quotientCyclicAction hS x := by
    have h := quotientCyclicAction_lt_of_ne_zero hS hU (fun k ↦ (hSU k).of_le (by norm_num)) hV
      (fun y ↦ (hVmul y).imp fun c hc ↦ ⟨hc.1.1, hc.2⟩) (fun y hy ↦ hV0 y fun hyC ↦ hy (hCU hyC))
      (isMIntegralCurve_globalFlow hV hVc x) (s := 0) (t := t) (by
        rw [Flow.map_zero_apply]
        exact fun h0 ↦ hxt ((forall_globalFlow_eq_self_iff hV hVc x).2 h0 t)) ht
    rwa [Flow.map_zero_apply] at h
  -- the rest points of the flow in the block are critical points of the descended action
  refine (Flow.two_le_encard_setOf_mem_and_forall_apply_eq_of_angleClass_ne_zero (R := ℝ) hKc hne
    hτ hL u hu hWc hW hf).trans (encard_le_encard fun x ⟨hxK, hx⟩ ↦ ⟨hxK, ?_⟩)
  have h0 := (forall_globalFlow_eq_self_iff hV hVc x).1 hx
  rwa [hVO x (hKO hxK), neg_eq_zero, Manifold.mgradient_eq_zero_iff] at h0

omit [DecidablePred (· ∈ P)] in
include hc hF hx hP hN h₀ h₁ hS hU hSU hWU hgen hUW htgt hiff hface hpos hneg hPP hfull in
/-- **Two periodic orbits of the chain.** Under the hypotheses of
`TauCeti.two_le_encard_setOf_mem_quotientCyclicBlock_and_mvfderiv_eq_zero`, the chain of twist maps
has two periodic orbits `z`, `z'` in the strip, `F_k(z_k) = z_(k+1)`, whose initial points are
distinct points of the annulus `(ℝ / ℤ) × [0, 1]`. Their initial points are fixed points of the
composite `F_(n-1) ∘ ⋯ ∘ F_0` which are not deck translates of each other. -/
theorem exists_periodic_prodMap_coe_ne_of_two_le_encard :
    ∃ z z' : ZMod n → ℝ × ℝ,
      (∀ k, z k ∈ Prod.snd ⁻¹' Icc 0 1 ∧ F k.val (z k) = z (k + 1)) ∧
      (∀ k, z' k ∈ Prod.snd ⁻¹' Icc 0 1 ∧ F k.val (z' k) = z' (k + 1)) ∧
      Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) id (z 0) ≠ Prod.map (↑) id (z' 0) := by
  have h := two_le_encard_setOf_mem_quotientCyclicBlock_and_mvfderiv_eq_zero hc hF hx hP hN h₀ h₁
    hS hU hSU hWU hgen hUW htgt hiff hface hpos hneg hPP hfull
  obtain ⟨y, y', ⟨hy, hcq⟩, ⟨hy', hcq'⟩, hne⟩ :=
    one_lt_encard_iff.1 (lt_of_lt_of_le (by norm_num) h)
  rw [quotientCyclicBlock_def] at hy hy'
  obtain ⟨q, hq, rfl⟩ := hy
  obtain ⟨q', hq', rfl⟩ := hy'
  obtain ⟨z, z', hz, hz', -, -, hzz'⟩ := exists_periodic_prodMap_coe_ne_of_isStripGenerating hgen hS
    (add_one_one_mem_band_iff hF) ⟨hq, (mvfderiv_quotientCyclicAction_eq_zero_iff hS q).1 hcq⟩
    ⟨hq', (mvfderiv_quotientCyclicAction_eq_zero_iff hS q').1 hcq'⟩ hne
  exact ⟨z, z', hz, hz', hzz'⟩

end Count

end TauCeti
