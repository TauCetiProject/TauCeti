/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.LocalSection
public import TauCeti.Geometry.Manifold.FiberBundle.GroupCocycle
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Flat
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.LocalPotential

/-!
# The flat principal bundle of a representation of the fundamental group

Let `X` be a path-connected manifold, with universal cover `UniversalCover x₀`, and let
`ρ : π₁(X, x₀) →* G` be a homomorphism into a Lie group. This file constructs the **flat principal
`G`-bundle** of `ρ`, a model of the quotient of `UniversalCover x₀ × G` by the diagonal action of
`π₁(X, x₀)`, with its flat connection, and proves that the holonomy of this connection is `ρ`.
This is the inverse of the holonomy construction for flat connections
(`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.holonomy`): every homomorphism
`π₁(X, x₀) →* G` is the holonomy representation of a flat connection on some principal bundle.

**The bundle.** Around every point `i` of `X` the universal cover has a continuous local section
`TauCeti.UniversalCover.localSection x₀ i` over an open set `localSectionSet x₀ i`, and two of these
sections differ by the locally constant deck transitions `TauCeti.UniversalCover.deckTransition`.
The flat bundle `MonoidHom.flatBundleCore ρ` is glued from these charts with the transition
functions `y ↦ ρ (deckTransition x₀ i j y)` (`TauCeti.fiberBundleCoreOfGroupCocycle`). It is a
principal bundle, smooth because its transition functions are locally constant, and the preferred
section of chart `i` is the right translate of that of chart `j` by the transition function
(`MonoidHom.preferredSection_flatBundleCore`). In the quotient model, the
preferred section of chart `i` is `y ↦ [localSection x₀ i y, 1]`.

**The flat connection.** Since the transition functions are locally constant, local potentials `0`
along all preferred sections transform correctly, so they glue to a unique connection form
(`MonoidHom.flatConnection`, from
`TauCeti.PrincipalBundle.existsUnique_isConnectionForm_mpullback_eq`). The preferred sections are
horizontal for it (`MonoidHom.isHorizontalSectionOn_preferredSection_flatConnection`), so it is
flat (`MonoidHom.gaugeCurvature_flatConnection`), and its total space with the leaf topology covers
`X` (`MonoidHom.isQuotientCoveringMap_flatConnection`).

**The holonomy.** The point `[e, 1]` of the flat bundle over a point `e` of the universal cover
(`MonoidHom.flatBundleLift`) satisfies `[g • e, 1] = [e, 1] · ρ(g)⁻¹`
(`MonoidHom.flatBundleLift_smul`). Near each point it is a fixed right translate of a horizontal
preferred section composed with the projection, so it is continuous for the leaf topology
(`MonoidHom.continuous_flatBundleLift`). Hence it carries the lift of a loop `γ` at `x₀` to the
universal cover, which runs from the constant-path point `e₀` to `γ⁻¹ • e₀`, to the horizontal
lift of `γ` from `[e₀, 1]`, which ends at `[e₀, 1] · ρ(γ)`. So the holonomy of the flat connection
based at `[e₀, 1]` is `ρ` (`MonoidHom.holonomy_flatConnection`).

The declarations are in the namespace `MonoidHom`, for dot notation on `ρ`.

## Main definitions

* `MonoidHom.flatBundleCore`: the flat principal bundle of `ρ`.
* `MonoidHom.flatConnection`: its flat connection.
* `MonoidHom.flatBundleLift`: the points `[e, 1]` over the universal cover.

## Main results

* `MonoidHom.preferredSection_flatBundleCore`: the preferred sections differ by the transition
  functions `ρ (deckTransition x₀ i j y)`.
* `MonoidHom.eq_flatConnection`: the flat connection is the unique connection form with vanishing
  potentials along the preferred sections.
* `MonoidHom.gaugeCurvature_flatConnection`: the flat connection is flat.
* `MonoidHom.holonomy_flatConnection`: its holonomy based at `[e₀, 1]` is `ρ`.

## References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry I*, Interscience, 1963, Ch. II,
  §9 (flat connections and their holonomy).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, Theorem 11.7 (flat principal bundles and representations of the fundamental group).
-/

public section
noncomputable section

open Bundle Set Function MulOpposite Topology Filter
open scoped Manifold ContDiff

namespace MonoidHom

open TauCeti TauCeti.UniversalCover TauCeti.PrincipalBundle

-- A connected manifold is path-connected, locally path-connected
-- (`ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace`) and semilocally simply connected
-- (`ModelWithCorners.semilocallySimplyConnectedSpace`); `ContinuousMul G` follows from a Lie group
-- structure, and is assumed to glue the bundle before any smooth structure enters.
variable {X G : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
  [TauCeti.SemilocallySimplyConnectedSpace X] [PathConnectedSpace X] {x₀ : X}
  [Group G] [TopologicalSpace G] [ContinuousMul G] (ρ : FundamentalGroup X x₀ →* G)

omit [ContinuousMul G] in
/-- The transitions `y ↦ ρ (δ i j y)` are continuous on the overlaps, being locally constant. -/
private theorem continuousOn_map_deckTransition (i j : X) :
    ContinuousOn (fun y ↦ ρ (deckTransition x₀ i j y))
      (localSectionSet x₀ i ∩ localSectionSet x₀ j) :=
  fun _ hy ↦ (continuousAt_const.congr ((eventually_deckTransition_eq hy.1 hy.2).mono
    fun _ h ↦ by rw [h])).continuousWithinAt

/-- The **flat principal bundle** of a homomorphism `ρ : π₁(X, x₀) →* G`, as a fibre bundle core
with fibre `G`: over the sets `localSectionSet x₀ i` of the local sections of the universal cover,
glued by the transition functions `y ↦ ρ (deckTransition x₀ i j y)`, the images under `ρ` of the
deck transitions between those local sections. The chart at a point `b` is the chart indexed by
`b`. -/
def flatBundleCore : FiberBundleCore X X G :=
  fiberBundleCoreOfGroupCocycle (localSectionSet x₀) (fun i j y ↦ ρ (deckTransition x₀ i j y))
    (fun _ _ _ _ hy ↦ by rw [← map_mul, deckTransition_mul_deckTransition hy]) G
    (isOpen_localSectionSet x₀) (fun b ↦ b) (mem_localSectionSet x₀)
    (continuousOn_map_deckTransition ρ)

/-- The base set of the chart `i` of the flat bundle is `localSectionSet x₀ i`. Not a simp lemma:
`FiberBundleCore.baseSet_at` rewrites the left side to the base set of the local trivialization,
which `MonoidHom.flatBundleCore_localTriv_baseSet` simplifies. -/
theorem flatBundleCore_baseSet (i : X) : ρ.flatBundleCore.baseSet i = localSectionSet x₀ i :=
  fiberBundleCoreOfGroupCocycle_baseSet _ _ _ _ _ _ _ _ i

/-- The base set of the local trivialization of chart `i` of the flat bundle is
`localSectionSet x₀ i`. -/
@[simp]
theorem flatBundleCore_localTriv_baseSet (i : X) :
    (ρ.flatBundleCore.localTriv i).baseSet = localSectionSet x₀ i := by
  rw [← FiberBundleCore.baseSet_at, flatBundleCore_baseSet]

/-- The chart of the flat bundle at a point `b` is the chart indexed by `b`. -/
@[simp]
theorem flatBundleCore_indexAt (b : X) : ρ.flatBundleCore.indexAt b = b := by
  simp [flatBundleCore]

/-- The coordinate changes of the flat bundle are left multiplications by the images under `ρ` of
the deck transitions. -/
@[simp]
theorem flatBundleCore_coordChange (i j y : X) (g : G) :
    ρ.flatBundleCore.coordChange i j y g = ρ (deckTransition x₀ i j y) * g := by
  simp [flatBundleCore]

/-- The fibres of the flat bundle carry the right action of `G` by right multiplication. -/
instance (b : X) : MulAction Gᵐᵒᵖ (ρ.flatBundleCore.Fiber b) :=
  inferInstanceAs (MulAction Gᵐᵒᵖ G)

/-- The fibres of the flat bundle are nonempty. -/
instance (b : X) : Nonempty (ρ.flatBundleCore.Fiber b) :=
  inferInstanceAs (Nonempty G)

/-- The flat bundle is a principal `G`-bundle. -/
instance : PrincipalBundle G ρ.flatBundleCore.Fiber :=
  principalBundle_fiberBundleCoreOfGroupCocycle _ _ _ _ _ _ _

/-- The preferred trivialization of the flat bundle at `b` is its chart indexed by `b`. -/
theorem trivializationAt_flatBundleCore (b : X) :
    trivializationAt G ρ.flatBundleCore.Fiber b = ρ.flatBundleCore.localTriv b := by
  conv_rhs => rw [← flatBundleCore_indexAt ρ b]
  rw [FiberBundleCore.localTrivAt_def]
  -- The preferred trivializations of a fibre bundle core are its charts `localTrivAt`.
  rfl

/-- The base set of the preferred trivialization of the flat bundle at `i` is
`localSectionSet x₀ i`. -/
@[simp]
theorem baseSet_trivializationAt_flatBundleCore (i : X) :
    (trivializationAt G ρ.flatBundleCore.Fiber i).baseSet = localSectionSet x₀ i := by
  rw [trivializationAt_flatBundleCore, flatBundleCore_localTriv_baseSet]

/-- **The preferred sections of the flat bundle differ by the transition functions.** Over the
overlap of the sets of two charts, the preferred section of chart `i` is the right translate of
that of chart `j` by `ρ (deckTransition x₀ i j y)`. -/
theorem preferredSection_flatBundleCore {i j y : X} (hi : y ∈ localSectionSet x₀ i)
    (hj : y ∈ localSectionSet x₀ j) :
    preferredSection G ρ.flatBundleCore.Fiber i y =
      MulOpposite.op (ρ (deckTransition x₀ i j y)) •
        preferredSection G ρ.flatBundleCore.Fiber j y := by
  apply (ManifoldTotalSpace.homeomorph G ρ.flatBundleCore.Fiber).symm.injective
  rw [ManifoldTotalSpace.homeomorph_symm_smul,
    homeomorph_symm_preferredSection (by rwa [baseSet_trivializationAt_flatBundleCore]),
    homeomorph_symm_preferredSection (by rwa [baseSet_trivializationAt_flatBundleCore])]
  -- In the chart at `y`, the preferred section of chart `k` has fibre coordinate `ρ (δ k y y)`.
  have hsymm (k : X) : (trivializationAt G ρ.flatBundleCore.Fiber k).toOpenPartialHomeomorph.symm
      (y, 1) = ⟨y, ρ (deckTransition x₀ k y y)⟩ := by
    rw [trivializationAt_flatBundleCore, FiberBundleCore.localTriv_symm_apply,
      flatBundleCore_indexAt, flatBundleCore_coordChange, mul_one]
  rw [hsymm i, hsymm j]
  refine congrArg (TotalSpace.mk y) ?_
  -- The right action of `G` on the fibre `G` of the flat bundle is right multiplication.
  change _ = ρ (deckTransition x₀ j y y) * ρ (deckTransition x₀ i j y)
  rw [← map_mul, deckTransition_mul_deckTransition ⟨⟨hi, hj⟩, mem_localSectionSet x₀ y⟩]

/-! ### The points of the flat bundle over the universal cover -/

/-- The point `[e, 1]` of the flat bundle of `ρ` over a point `e` of the universal cover: over
`b = e.proj`, the point with fibre coordinate `ρ (δ)⁻¹` in the chart at `b`, where `δ` is the deck
transformation carrying the local section of the universal cover at `b` to `e`. It intertwines
the deck action with the right action through `ρ`
(`MonoidHom.flatBundleLift_smul`), and is continuous for the leaf topology of the flat connection
(`MonoidHom.continuous_flatBundleLift`), so it lifts paths of `X` horizontally. -/
def flatBundleLift (e : UniversalCover x₀) : ManifoldTotalSpace G ρ.flatBundleCore.Fiber :=
  MulOpposite.op (ρ (Additive.toMul (fiberShift (AddMonoidHom.id _) e
      (localSection x₀ e.proj e.proj))))⁻¹ •
    preferredSection G ρ.flatBundleCore.Fiber e.proj e.proj

/-- The point `[e, 1]` of the flat bundle lies over the projection of `e`. -/
@[simp]
theorem proj_flatBundleLift (e : UniversalCover x₀) :
    ManifoldTotalSpace.proj G ρ.flatBundleCore.Fiber (ρ.flatBundleLift e) = e.proj := by
  rw [flatBundleLift, ManifoldTotalSpace.proj_smul, proj_preferredSection]
  rw [baseSet_trivializationAt_flatBundleCore]
  exact mem_localSectionSet x₀ _

/-- **Equivariance**: `[g • e, 1] = [e, 1] · ρ(g)⁻¹`. -/
theorem flatBundleLift_smul (g : FundamentalGroup X x₀) (e : UniversalCover x₀) :
    ρ.flatBundleLift (g • e) = MulOpposite.op (ρ g)⁻¹ • ρ.flatBundleLift e := by
  have he : e.proj = (localSection x₀ e.proj e.proj).proj :=
    (proj_localSection (mem_localSectionSet x₀ _)).symm
  simp only [flatBundleLift, proj_smul, smul_smul, ← MulOpposite.op_mul]
  rw [fiberShift_smul_left _ g he, AddMonoidHom.id_apply, toMul_add, toMul_ofMul, map_mul,
    mul_inv_rev]

/-- Over the set of the chart at `j`, the point `[e, 1]` is the right translate of the preferred
section of chart `j` by `ρ (δ)⁻¹`, for `δ` the deck transformation carrying the local section of
the universal cover at `j` to `e`. -/
theorem flatBundleLift_eq_op_smul_preferredSection {j : X} {e : UniversalCover x₀}
    (he : e.proj ∈ localSectionSet x₀ j) :
    ρ.flatBundleLift e = MulOpposite.op (ρ (Additive.toMul (fiberShift (AddMonoidHom.id _) e
      (localSection x₀ j e.proj))))⁻¹ • preferredSection G ρ.flatBundleCore.Fiber j e.proj := by
  set b := e.proj
  have hb : b ∈ localSectionSet x₀ b := mem_localSectionSet x₀ b
  -- `e = δ • s_b b` and `s_b b = D • s_j b`, so the deck transformation from `s_j b` is `δ * D`.
  have hδ := toMul_fiberShift_smul (p := e) (q := localSection x₀ b b) (proj_localSection hb).symm
  have hD := deckTransition_smul_localSection he hb
  have hδj : Additive.toMul (fiberShift (AddMonoidHom.id _) e (localSection x₀ j b)) =
      Additive.toMul (fiberShift (AddMonoidHom.id _) e (localSection x₀ b b)) *
        deckTransition x₀ j b b := by
    have hδD : (Additive.toMul (fiberShift (AddMonoidHom.id _) e (localSection x₀ b b)) *
        deckTransition x₀ j b b) • localSection x₀ j b = e := by
      rw [mul_smul, hD, hδ]
    conv_lhs => rw [← hδD]
    exact toMul_fiberShift_smul_self _ (localSection x₀ j b)
  rw [flatBundleLift, preferredSection_flatBundleCore ρ hb he, deckTransition_swap he hb, hδj,
    smul_smul, ← MulOpposite.op_mul, map_mul, map_inv, mul_inv_rev]

/-! ### The smooth structure and the flat connection -/

section Smooth

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X]
  {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]

/-- The flat bundle is a `C^n` fibre bundle for every `n`: its transition functions are locally
constant. -/
instance {n : ℕ∞ω} [ContMDiffMul IG n G] :
    ContMDiffFiberBundle n G ρ.flatBundleCore.Fiber IB IG := by
  unfold flatBundleCore
  refine contMDiffFiberBundle_fiberBundleCoreOfGroupCocycle (IG := IG) n IB IG G _ _ _ _ _ _ _ ?_
  intro i j y hy
  exact (contMDiffAt_const.congr_of_eventuallyEq
    ((eventually_deckTransition_eq hy.1 hy.2).mono fun _ h ↦ by rw [h])).contMDiffWithinAt

variable [IsManifold IB ∞ X] [LieGroup IG ∞ G] [FiniteDimensional ℝ EB] [T2Space X]
  [SigmaCompactSpace X]

variable (IB IG) in
/-- There is a unique connection form on the flat bundle whose local potential along the preferred
section of every chart vanishes. -/
theorem existsUnique_isConnectionForm_mpullback_preferredSection_eq_zero :
    ∃! A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G ρ.flatBundleCore.Fiber) EG 1,
      IsConnectionForm A ∧ ∀ i, ∀ b ∈ localSectionSet x₀ i, ∀ v : TangentSpace IB b,
        mpullback (F := EG) IB (IB.prod IG) (preferredSection G ρ.flatBundleCore.Fiber i) A.val b
          ![v] = 0 := by
  have hzero : ContMDiff IB (IB.prod 𝓘(ℝ, EB [⋀^Fin 1]→L[ℝ] EG)) ∞
      (fun b ↦ TotalSpace.mk' (EB [⋀^Fin 1]→L[ℝ] EG) b ((0 : RoughForm IB X EG 1) b)) := by
    have h := IsSmoothForm.zero (I := IB) (M := X) (F := EG) (k := 1) ∞
    rwa [isSmoothForm_def] at h
  have h := existsUnique_isConnectionForm_mpullback_eq (IB := IB) (IG := IG)
    (P := ρ.flatBundleCore.Fiber) (U := localSectionSet x₀) (isOpen_localSectionSet x₀)
    (fun b ↦ ⟨b, mem_localSectionSet x₀ b⟩)
    (σ := fun i y ↦ (trivializationAt G ρ.flatBundleCore.Fiber i).symm y 1)
    (fun i ↦ by
      simpa only [preferredSection_def, baseSet_trivializationAt_flatBundleCore] using
        contMDiffOn_preferredSection (n := ∞) (IB := IB) (IG := IG) (G := G)
          (P := ρ.flatBundleCore.Fiber) i)
    (a := fun _ ↦ 0) (fun _ ↦ hzero.contMDiffOn) fun i j g b hbi hbj _ hg v ↦ ?_
  · simpa only [preferredSection_def, Pi.zero_apply, FunLike.coe_zero] using h
  -- Near `b`, `g` is the transition function from `j` to `i`, which is locally constant.
  have hg' : g =ᶠ[𝓝 b] fun _ ↦ ρ (deckTransition x₀ j i b) := by
    filter_upwards [hg, eventually_deckTransition_eq hbj hbi,
      (isOpen_localSectionSet x₀ i).mem_nhds hbi, (isOpen_localSectionSet x₀ j).mem_nhds hbj]
      with y hy hδ hyi hyj
    have h₁ := preferredSection_flatBundleCore ρ hyj hyi
    simp only [preferredSection_def] at h₁
    rw [hy, ManifoldTotalSpace.smul_homeomorph] at h₁
    rw [← hδ]
    exact smul_eq_smul_iff.1 (TotalSpace.mk_inj.1
      ((ManifoldTotalSpace.homeomorph G ρ.flatBundleCore.Fiber).injective h₁))
  rw [hg'.mpullback_eq, mpullback_const one_ne_zero]
  simp only [Pi.zero_apply, FunLike.coe_zero, sub_zero]
  exact (map_zero _).symm

variable (IB IG) in
/-- The **flat connection** of the flat bundle of `ρ`: the unique connection form whose local
potential along the preferred section of every chart vanishes
(`MonoidHom.existsUnique_isConnectionForm_mpullback_preferredSection_eq_zero`). The preferred
sections are thus horizontal, so the connection is flat. -/
def flatConnection : SmoothForm (IB.prod IG) (ManifoldTotalSpace G ρ.flatBundleCore.Fiber) EG 1 :=
  (ρ.existsUnique_isConnectionForm_mpullback_preferredSection_eq_zero IB IG).exists.choose

/-- The flat connection is a connection form. -/
theorem isConnectionForm_flatConnection : IsConnectionForm (ρ.flatConnection IB IG) :=
  (ρ.existsUnique_isConnectionForm_mpullback_preferredSection_eq_zero IB IG).exists.choose_spec.1

/-- The local potential of the flat connection along the preferred section of every chart
vanishes. -/
theorem mpullback_preferredSection_flatConnection {i b : X} (hb : b ∈ localSectionSet x₀ i)
    (v : TangentSpace IB b) :
    mpullback (F := EG) IB (IB.prod IG) (preferredSection G ρ.flatBundleCore.Fiber i)
      (ρ.flatConnection IB IG).val b ![v] = 0 :=
  (ρ.existsUnique_isConnectionForm_mpullback_preferredSection_eq_zero IB IG).exists.choose_spec.2
    i b hb v

/-- **Uniqueness of the flat connection**: a connection form on the flat bundle whose local
potential along the preferred section of every chart vanishes is the flat connection. -/
theorem eq_flatConnection
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G ρ.flatBundleCore.Fiber) EG 1}
    (hA : IsConnectionForm A)
    (hpot : ∀ i, ∀ b ∈ localSectionSet x₀ i, ∀ v : TangentSpace IB b,
      mpullback (F := EG) IB (IB.prod IG) (preferredSection G ρ.flatBundleCore.Fiber i) A.val b
        ![v] = 0) :
    A = ρ.flatConnection IB IG :=
  (ρ.existsUnique_isConnectionForm_mpullback_preferredSection_eq_zero IB IG).unique ⟨hA, hpot⟩
    ⟨ρ.isConnectionForm_flatConnection, fun _ _ hb ↦ ρ.mpullback_preferredSection_flatConnection hb⟩

/-- **The preferred sections are horizontal** for the flat connection. -/
theorem isHorizontalSectionOn_preferredSection_flatConnection (i : X) :
    IsHorizontalSectionOn (ρ.flatConnection IB IG) (preferredSection G ρ.flatBundleCore.Fiber i)
      (localSectionSet x₀ i) where
  contMDiffOn := by
    simpa only [baseSet_trivializationAt_flatBundleCore] using
      contMDiffOn_preferredSection (n := ∞) (IB := IB) (IG := IG) (G := G)
        (P := ρ.flatBundleCore.Fiber) i
  proj_apply b hb := proj_preferredSection (by rwa [baseSet_trivializationAt_flatBundleCore])
  mfderiv_mem b hb v := by
    have h := ρ.mpullback_preferredSection_flatConnection (IB := IB) (IG := IG) hb v
    rwa [mpullback_apply_one, ← mem_horizontalDistribution] at h

/-- **The flat connection is flat.** Through every point passes a horizontal local section, a right
translate of the preferred section of a chart. -/
theorem gaugeCurvature_flatConnection [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) :
    gaugeCurvature β (ρ.flatConnection IB IG) = 0 := by
  refine (IsConnectionForm.gaugeCurvature_eq_zero_iff_forall_exists_isHorizontalSectionOn hβ
    ρ.isConnectionForm_flatConnection).2 fun p ↦ ?_
  set b := ManifoldTotalSpace.proj G ρ.flatBundleCore.Fiber p
  have hb : b ∈ (trivializationAt G ρ.flatBundleCore.Fiber b).baseSet :=
    mem_baseSet_trivializationAt G _ b
  exact ⟨localSectionSet x₀ b, isOpen_localSectionSet x₀ b, mem_localSectionSet x₀ b, _,
    (ρ.isHorizontalSectionOn_preferredSection_flatConnection b).op_smul
      ρ.isConnectionForm_flatConnection (isOpen_localSectionSet x₀ b)
      (ManifoldTotalSpace.fiberCoord G ρ.flatBundleCore.Fiber b p),
    op_fiberCoord_smul_preferredSection hb⟩

/-- With the leaf topology of the flat connection, the total space of the flat bundle is a
covering of `X` for the right action of `G`. -/
theorem isQuotientCoveringMap_flatConnection [FiniteDimensional ℝ EG] [IB.Boundaryless]
    [IG.Boundaryless] {β : EG →L[ℝ] EG →L[ℝ] EG}
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) :
    IsQuotientCoveringMap
      (WithHorizontalLeafTopology.proj : WithHorizontalLeafTopology (ρ.flatConnection IB IG) → X)
      Gᵐᵒᵖ :=
  WithHorizontalLeafTopology.isQuotientCoveringMap_proj hβ ρ.isConnectionForm_flatConnection
    (ρ.gaugeCurvature_flatConnection hβ)

variable (IB IG) in
/-- **The points `[e, 1]` vary continuously for the leaf topology of the flat connection.** Near
a point over the set of the chart at `j`, the map `e ↦ [e, 1]` is a fixed right translate of the
horizontal preferred section of chart `j`, composed with the projection, since the deck
transformation relating `e` to the local section of the universal cover is locally constant. -/
theorem continuous_flatBundleLift [IB.Boundaryless] :
    Continuous fun e : UniversalCover x₀ ↦
      (⟨ρ.flatBundleLift e⟩ : WithHorizontalLeafTopology (ρ.flatConnection IB IG)) := by
  refine continuous_iff_continuousAt.2 fun e ↦ ?_
  set j := e.proj
  have hj : j ∈ localSectionSet x₀ j := mem_localSectionSet x₀ j
  have hU : localSectionSet x₀ j ∈ 𝓝 j := (isOpen_localSectionSet x₀ j).mem_nhds hj
  have hpre : (fun e' : UniversalCover x₀ ↦ e'.proj) ⁻¹' localSectionSet x₀ j ∈ 𝓝 e :=
    (continuous_proj x₀).continuousAt.preimage_mem_nhds hU
  set c := ρ (Additive.toMul (fiberShift (AddMonoidHom.id _) e (localSection x₀ j j)))
  -- Near `e`, the deck transformation relating `e'` to the local section at `j` is constant.
  have hδ := eventually_fiberShift_eq (AddMonoidHom.id _) continuousAt_id
    (((continuousOn_localSection x₀ j).continuousAt hU).comp (continuous_proj x₀).continuousAt)
    (Filter.mem_of_superset hpre fun e' he' ↦ (proj_localSection he').symm)
  have hs := ((ρ.isHorizontalSectionOn_preferredSection_flatConnection (IB := IB) (IG := IG)
    j).op_smul ρ.isConnectionForm_flatConnection (isOpen_localSectionSet x₀ j)
    c⁻¹)
  have hcont := (WithHorizontalLeafTopology.continuousOn_mk ρ.isConnectionForm_flatConnection
    (isOpen_localSectionSet x₀ j) hs).continuousAt hU
  refine (hcont.comp (continuous_proj x₀).continuousAt).congr ?_
  filter_upwards [hδ, hpre] with e' he' hpe'
  simp only [Function.comp_apply, id_eq] at he'
  simp only [Function.comp_apply]
  rw [ρ.flatBundleLift_eq_op_smul_preferredSection hpe', he']

/-- **The holonomy of the flat connection is `ρ`.** Based at the point `[e₀, 1]` of the flat bundle
over the constant-path point `e₀` of the universal cover, the holonomy representation of the flat
connection of `ρ` is `ρ`. The lift of a loop `γ` through `[e₀, 1]` is `t ↦ [Γ t, 1]` for the lift
`Γ` of `γ` to the universal cover, which ends at `γ⁻¹ • e₀`, so its endpoint is
`[γ⁻¹ • e₀, 1] = [e₀, 1] · ρ(γ)`. -/
theorem holonomy_flatConnection [IB.Boundaryless]
    (hp : IsQuotientCoveringMap
      (WithHorizontalLeafTopology.proj : WithHorizontalLeafTopology (ρ.flatConnection IB IG) → X)
      Gᵐᵒᵖ) :
    WithHorizontalLeafTopology.holonomy hp (ρ.flatBundleLift (basepointLift x₀))
      ((ρ.proj_flatBundleLift _).trans (proj_basepointLift x₀)) = ρ := by
  refine MonoidHom.ext fun γ ↦ ?_
  obtain ⟨p, hpγ⟩ : ∃ p : Path x₀ x₀, Path.Homotopic.Quotient.mk p = γ.toPath :=
    Quotient.exists_rep _
  obtain rfl : FundamentalGroup.fromPath (.mk p) = γ := by rw [hpγ]
  let e₀ : UniversalCover x₀ := basepointLift x₀
  have hbase : e₀ = UniversalCover.mk x₀ (Path.Homotopic.Quotient.refl x₀) :=
    basepointLift_coe x₀
  have he₀ : p.toContinuousMap 0 = e₀.proj := by simp [hbase]
  -- The lift `Λ` of `p` to the universal cover through `e₀` ends at `[p] = γ⁻¹ • e₀`.
  set Λ := (isCoveringMap x₀).liftPath p.toContinuousMap e₀ he₀
  have hΛ (t : unitInterval) : (Λ t).proj = p t :=
    congrFun ((isCoveringMap x₀).liftPath_lifts p.toContinuousMap e₀ he₀) t
  have hΛ₀ : Λ 0 = e₀ := (isCoveringMap x₀).liftPath_zero p.toContinuousMap e₀ he₀
  have hΛ₁ : Λ 1 = (FundamentalGroup.fromPath (.mk p))⁻¹ • e₀ := by
    have h₀ : Λ 0 = ofBasedPath x₀ (BasedPath.refl x₀) := by
      rw [hΛ₀, hbase, BasedPath.refl, ofBasedPath_ofPath, Path.Homotopic.Quotient.mk_refl]
    rw [apply_one_eq_ofBasedPath Λ.continuous (BasedPath.ofPath p) hΛ h₀, ofBasedPath_ofPath,
      hbase, smul_mk, inv_inv, Path.Homotopic.Quotient.trans_refl]
  -- Its image `t ↦ [Λ t, 1]` is the lift of `p` through `[e₀, 1]` for the leaf covering.
  let Γ : C(unitInterval, WithHorizontalLeafTopology (ρ.flatConnection IB IG)) :=
    ⟨fun t ↦ ⟨ρ.flatBundleLift (Λ t)⟩, (ρ.continuous_flatBundleLift IB IG).comp Λ.continuous⟩
  have hΓ : WithHorizontalLeafTopology.proj ∘ Γ = p := funext fun t ↦ by
    simp [Γ, hΛ]
  rw [WithHorizontalLeafTopology.holonomy_eq_iff hp _ hΓ
    (congrArg (fun e ↦ (⟨ρ.flatBundleLift e⟩ : WithHorizontalLeafTopology _)) hΛ₀)]
  change (⟨ρ.flatBundleLift (Λ 1)⟩ : WithHorizontalLeafTopology (ρ.flatConnection IB IG)) = _
  rw [hΛ₁, flatBundleLift_smul, map_inv, inv_inv]

end Smooth

end MonoidHom
