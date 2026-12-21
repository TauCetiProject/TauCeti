/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.UniversalCover.Action
public import TauCeti.Geometry.Manifold.FiberBundle.GroupCocycle
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Gauge
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Holonomy.Naturality
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.LocalPotential
public import TauCeti.Topology.Covering.DeckChange
public import TauCeti.Topology.Homotopy.Monodromy.Functoriality

/-!
# The flat principal bundle of a representation of the deck group of a covering

Let `p : E → X` be a quotient covering for an action of a group `Γ`
(`IsQuotientCoveringMap p Γ`), for instance the universal cover `UniversalCover x₀` of `X` with the
action of `π₁(X, x₀)`, and let `ρ : Γ →* G` be a homomorphism into a Lie group. This file
constructs the **flat principal `G`-bundle** of `ρ`, a model of the quotient of `E × G` by the
diagonal action of `Γ`, with its flat connection. For the universal cover, it proves that the
holonomy of this connection is `ρ`. So the holonomy construction for flat connections
(`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.holonomy`) has a right inverse: every
homomorphism `π₁(X, x₀) →* G` is the holonomy representation of a flat connection on some
principal bundle.

**The bundle.** Write `eᵢ` for the chosen point `surjInv hp.surjective i` over a point `i` of `X`.
The local inverse `hp.isLocalHomeomorph.localInverseAt eᵢ` of `p` through `eᵢ` is a continuous
section over an open set around `i`, and two of these sections differ by the locally constant deck
transformations `IsQuotientCoveringMap.deckChange`. The flat bundle `MonoidHom.flatBundleCore ρ hp`
is glued from these charts with the transition functions `y ↦ ρ (hp.deckChange eᵢ eⱼ y)`
(`TauCeti.fiberBundleCoreOfGroupCocycle`, `MonoidHom.flatBundleCore_def`). It is a principal
bundle, smooth because its transition functions are locally constant, and the preferred section of
chart `i` is the right translate of that of chart `j` by the transition function
(`MonoidHom.preferredSection_flatBundleCore`). In the quotient model, the preferred section of
chart `i` is `y ↦ [localInverseAt eᵢ y, 1]` (`MonoidHom.flatBundleLift_localInverseAt`).

**The flat connection.** Since the transition functions are locally constant, local potentials `0`
along all preferred sections transform correctly, so they glue to a unique connection form
(`MonoidHom.flatConnection`, from
`TauCeti.PrincipalBundle.existsUnique_isConnectionForm_mpullback_eq`). The preferred sections are
horizontal for it (`MonoidHom.isHorizontalSectionOn_preferredSection_flatConnection`), so it is
flat (`MonoidHom.gaugeCurvature_flatConnection`), and its total space with the leaf topology covers
`X` (`MonoidHom.isQuotientCoveringMap_flatConnection`).

**The holonomy.** The point `[e, 1]` of the flat bundle over a point `e` of `E`
(`MonoidHom.flatBundleLift`) satisfies `[g • e, 1] = [e, 1] · ρ(g)⁻¹`
(`MonoidHom.flatBundleLift_smul`). Near each point it is a fixed right translate of a horizontal
preferred section composed with `p`, so it is continuous for the leaf topology
(`MonoidHom.continuous_flatBundleLift`). For the universal cover, it hence carries the lift of a
loop `γ` at `x₀`, which runs from the constant-path point `e₀` to `γ⁻¹ • e₀`
(`TauCeti.UniversalCover.monodromy_basepointLift`), to the horizontal lift of `γ` from `[e₀, 1]`,
which ends at `[e₀, 1] · ρ(γ)`. So the holonomy of the flat connection based at `[e₀, 1]` is `ρ`
(`MonoidHom.holonomy_flatConnection`).

**Other bundles.** Let `Ψ` be a smooth map from the total space of a principal `G`-bundle `P` over
`X` to the flat bundle of `ρ`, equivariant for the right actions and preserving the fibres. The
pullback by `Ψ` of the flat connection is a flat connection on `P`
(`MonoidHom.mpullback_flatConnection_mem_flatConnectionForms`), and by naturality of the holonomy
representation
(`TauCeti.PrincipalBundle.WithHorizontalLeafTopology.holonomy_mpullback_of_proj_apply`) its
holonomy based at a point `y₀` with `Ψ y₀ = [e₀, 1]` is `ρ`
(`MonoidHom.holonomy_mpullback_flatConnection`). So `ρ` lies in the image of the holonomy map of
the framed moduli space of flat connections on `P` at `y₀`
(`MonoidHom.mem_range_framedFlatModuliHolonomy`), and its conjugacy class lies in the image of the
holonomy map of the moduli space of flat connections on `P`
(`MonoidHom.conjugacyClass_mem_range_flatModuliHolonomy`). The converse, that a bundle carrying a
flat connection with holonomy `ρ` maps to the flat bundle of `ρ`, is not proved here.

The declarations are in the namespace `MonoidHom`, for dot notation on `ρ`.

## Main definitions

* `MonoidHom.flatBundleCore`: the flat principal bundle of `ρ`.
* `MonoidHom.flatConnection`: its flat connection.
* `MonoidHom.flatBundleLift`: the points `[e, 1]` over the points `e` of `E`.

## Main results

* `MonoidHom.preferredSection_flatBundleCore`: the preferred sections differ by the transition
  functions `ρ (hp.deckChange eᵢ eⱼ y)`.
* `MonoidHom.eq_flatConnection`: the flat connection is the unique connection form with vanishing
  potentials along the preferred sections.
* `MonoidHom.gaugeCurvature_flatConnection`: the flat connection is flat.
* `MonoidHom.holonomy_flatConnection`: for the universal cover, its holonomy based at `[e₀, 1]` is
  `ρ`.
* `MonoidHom.holonomy_mpullback_flatConnection`: the pullback of the flat connection along a smooth
  equivariant map `Ψ` of bundles over `X` has holonomy `ρ` at every point that `Ψ` sends to
  `[e₀, 1]`.
* `MonoidHom.mem_range_framedFlatModuliHolonomy`,
  `MonoidHom.conjugacyClass_mem_range_flatModuliHolonomy`: if a bundle `P` maps to the flat bundle
  of `ρ`, then `ρ` is the holonomy of a flat connection on `P`, and its conjugacy class lies in the
  image of the holonomy map of the moduli space of flat connections on `P`.

## References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry I*, Interscience, 1963, Ch. II,
  §9 (flat connections and their holonomy).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, Theorem 11.7 (flat principal bundles and representations of the fundamental group).
* J. Huebschmann, *The singularities of Yang–Mills connections for bundles on a surface. II. The
  stratification*, Math. Z. 221 (1996), 83–92, arXiv:dg-ga/9411007v1, Theorem 2.3 (the flat
  connections on a fixed bundle and the representations of the fundamental group).
-/

public section
noncomputable section

open Bundle Set Function MulOpposite Topology Filter
open scoped Manifold ContDiff

namespace MonoidHom

open TauCeti TauCeti.UniversalCover TauCeti.PrincipalBundle

-- `ContinuousMul G` follows from a Lie group structure, and is assumed to glue the bundle before
-- any smooth structure enters.
variable {X G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G] [ContinuousMul G]

section Covering

variable {E Γ : Type*} [TopologicalSpace E] [Group Γ] [MulAction Γ E] {p : E → X}
  (hp : IsQuotientCoveringMap p Γ) (ρ : Γ →* G)

/-- The **flat principal bundle** of a homomorphism `ρ : Γ →* G` from the group of a quotient
covering `p : E → X`, as a fibre bundle core with fibre `G`. Its chart `i` lives over the domain of
the local inverse of `p` through the chosen point `eᵢ = surjInv hp.surjective i` over `i`, and the
charts are glued by the transition functions `y ↦ ρ (hp.deckChange eᵢ eⱼ y)`, the images under `ρ`
of the deck transformations between those local inverses (`IsQuotientCoveringMap.deckChange`). The
chart at a point `b` is the chart indexed by `b`. -/
def flatBundleCore : FiberBundleCore X X G :=
  fiberBundleCoreOfGroupCocycle
    (fun i ↦ (hp.isLocalHomeomorph.localInverseAt (surjInv hp.surjective i)).source)
    (fun i j y ↦ ρ (hp.deckChange (surjInv hp.surjective i) (surjInv hp.surjective j) y))
    (fun _ _ _ _ hy ↦ by rw [← map_mul, hp.deckChange_mul_deckChange hy]) G
    (fun _ ↦ (IsLocalHomeomorph.localInverseAt _ _).open_source) (fun b ↦ b)
    (hp.isLocalHomeomorph.mem_localInverseAt_surjInv_source hp.surjective)
    (fun _ _ ↦ hp.continuousOn_comp_deckChange ρ _ _)

/-- The flat bundle is the bundle glued by `TauCeti.fiberBundleCoreOfGroupCocycle` from the
domains of the local inverses of `p` through the chosen points, with the transition functions
`y ↦ ρ (hp.deckChange eᵢ eⱼ y)`. -/
theorem flatBundleCore_def :
    ρ.flatBundleCore hp = fiberBundleCoreOfGroupCocycle
      (fun i ↦ (hp.isLocalHomeomorph.localInverseAt (surjInv hp.surjective i)).source)
      (fun i j y ↦ ρ (hp.deckChange (surjInv hp.surjective i) (surjInv hp.surjective j) y))
      (fun _ _ _ _ hy ↦ by rw [← map_mul, hp.deckChange_mul_deckChange hy]) G
      (fun _ ↦ (IsLocalHomeomorph.localInverseAt _ _).open_source) (fun b ↦ b)
      (hp.isLocalHomeomorph.mem_localInverseAt_surjInv_source hp.surjective)
      (fun _ _ ↦ hp.continuousOn_comp_deckChange ρ _ _) := by
  rw [flatBundleCore]

/-- The base set of the chart `i` of the flat bundle is the domain of the local inverse of `p`
through the chosen point over `i`. Not a simp lemma: `FiberBundleCore.baseSet_at` rewrites the left
side to the base set of the local trivialization, which
`MonoidHom.flatBundleCore_localTriv_baseSet` simplifies. -/
theorem flatBundleCore_baseSet (i : X) :
    (ρ.flatBundleCore hp).baseSet i =
      (hp.isLocalHomeomorph.localInverseAt (surjInv hp.surjective i)).source := by
  rw [flatBundleCore_def, fiberBundleCoreOfGroupCocycle_baseSet]

/-- The base set of the local trivialization of chart `i` of the flat bundle is the domain of the
local inverse of `p` through the chosen point over `i`. -/
@[simp]
theorem flatBundleCore_localTriv_baseSet (i : X) :
    ((ρ.flatBundleCore hp).localTriv i).baseSet =
      (hp.isLocalHomeomorph.localInverseAt (surjInv hp.surjective i)).source := by
  rw [← FiberBundleCore.baseSet_at, flatBundleCore_baseSet]

/-- The chart of the flat bundle at a point `b` is the chart indexed by `b`. -/
@[simp]
theorem flatBundleCore_indexAt (b : X) : (ρ.flatBundleCore hp).indexAt b = b := by
  simp [flatBundleCore_def]

/-- The coordinate changes of the flat bundle are left multiplications by the images under `ρ` of
the deck transformations between the local inverses of `p`. -/
@[simp]
theorem flatBundleCore_coordChange (i j y : X) (g : G) :
    (ρ.flatBundleCore hp).coordChange i j y g =
      ρ (hp.deckChange (surjInv hp.surjective i) (surjInv hp.surjective j) y) * g := by
  simp [flatBundleCore_def]

/-- The fibres of the flat bundle carry the right action of `G` by right multiplication. -/
instance (b : X) : MulAction Gᵐᵒᵖ ((ρ.flatBundleCore hp).Fiber b) :=
  inferInstanceAs (MulAction Gᵐᵒᵖ G)

/-- The right action of `G` on the fibres of the flat bundle is right multiplication. The product
is written with explicit types because the fibre `(ρ.flatBundleCore hp).Fiber b` is a type synonym
of `G` that carries no multiplication of its own. -/
@[simp]
theorem flatBundleCore_op_smul {b : X} (g : G) (v : (ρ.flatBundleCore hp).Fiber b) :
    MulOpposite.op g • v = @HMul.hMul G G G _ v g :=
  rfl

/-- The fibres of the flat bundle are nonempty. -/
instance (b : X) : Nonempty ((ρ.flatBundleCore hp).Fiber b) :=
  inferInstanceAs (Nonempty G)

/-- The flat bundle is a principal `G`-bundle. -/
instance : PrincipalBundle G (ρ.flatBundleCore hp).Fiber :=
  principalBundle_fiberBundleCoreOfGroupCocycle _ _ _ _ _ _ _

/-- The preferred trivialization of the flat bundle at `b` is its chart indexed by `b`. -/
@[simp]
theorem trivializationAt_flatBundleCore (b : X) :
    trivializationAt G (ρ.flatBundleCore hp).Fiber b = (ρ.flatBundleCore hp).localTriv b :=
  trivializationAt_fiberBundleCoreOfGroupCocycle _ _ _ _ _ _ _ _ b

/-- The base set of the preferred trivialization of the flat bundle at `i` is the domain of the
local inverse of `p` through the chosen point over `i`. Not a simp lemma: simp rewrites the left
side by `MonoidHom.trivializationAt_flatBundleCore` and then
`MonoidHom.flatBundleCore_localTriv_baseSet`. -/
theorem baseSet_trivializationAt_flatBundleCore (i : X) :
    (trivializationAt G (ρ.flatBundleCore hp).Fiber i).baseSet =
      (hp.isLocalHomeomorph.localInverseAt (surjInv hp.surjective i)).source := by
  rw [trivializationAt_flatBundleCore, flatBundleCore_localTriv_baseSet]

/-- **The preferred sections of the flat bundle differ by the transition functions.** Over the
overlap of the base sets of two charts, the preferred section of chart `i` is the right translate
of that of chart `j` by `ρ (hp.deckChange eᵢ eⱼ y)`. -/
theorem preferredSection_flatBundleCore {i j y : X}
    (hi : y ∈ (trivializationAt G (ρ.flatBundleCore hp).Fiber i).baseSet)
    (hj : y ∈ (trivializationAt G (ρ.flatBundleCore hp).Fiber j).baseSet) :
    preferredSection G (ρ.flatBundleCore hp).Fiber i y =
      MulOpposite.op (ρ (hp.deckChange (surjInv hp.surjective i) (surjInv hp.surjective j) y)) •
        preferredSection G (ρ.flatBundleCore hp).Fiber j y := by
  apply (ManifoldTotalSpace.homeomorph G (ρ.flatBundleCore hp).Fiber).symm.injective
  rw [ManifoldTotalSpace.homeomorph_symm_smul, homeomorph_symm_preferredSection hi,
    homeomorph_symm_preferredSection hj]
  rw [baseSet_trivializationAt_flatBundleCore] at hi hj
  -- The point with fibre coordinate `1` in chart `i` has fibre coordinate
  -- `ρ (hp.deckChange eᵢ eⱼ y)` in chart `j`.
  have hij : ((ρ.flatBundleCore hp).localTriv i).toOpenPartialHomeomorph.symm (y, 1) =
      ((ρ.flatBundleCore hp).localTriv j).toOpenPartialHomeomorph.symm
        (y, ρ (hp.deckChange (surjInv hp.surjective i) (surjInv hp.surjective j) y) • 1) := by
    rw [flatBundleCore_def]
    exact fiberBundleCoreOfGroupCocycle_localTriv_symm_apply _ _ _ _ _ _ _ _ j i ⟨hj, hi⟩ 1
  rw [trivializationAt_flatBundleCore, trivializationAt_flatBundleCore, hij,
    FiberBundleCore.localTriv_symm_apply, FiberBundleCore.localTriv_symm_apply]
  refine congrArg (TotalSpace.mk y) ?_
  rw [flatBundleCore_op_smul, flatBundleCore_coordChange, flatBundleCore_coordChange, smul_eq_mul,
    mul_one, mul_one]

/-! ### The points of the flat bundle over the covering space -/

/-- The point `[e, 1]` of the flat bundle of `ρ` over a point `e` of `E`: over `b = p e`, the point
with fibre coordinate `ρ (δ)⁻¹` in the chart at `b`, where `δ = hp.deckChange e_b e b` is the deck
transformation carrying the chosen point `e_b` over `b` to `e`
(`IsQuotientCoveringMap.deckChange_surjInv_left_smul_surjInv`). It intertwines the deck action
with the right action through `ρ` (`MonoidHom.flatBundleLift_smul`), and is continuous for the
leaf topology of the flat connection (`MonoidHom.continuous_flatBundleLift`), so it lifts paths of
`X` horizontally. -/
def flatBundleLift (e : E) : ManifoldTotalSpace G (ρ.flatBundleCore hp).Fiber :=
  MulOpposite.op (ρ (hp.deckChange (surjInv hp.surjective (p e)) e (p e)))⁻¹ •
    preferredSection G (ρ.flatBundleCore hp).Fiber (p e) (p e)

/-- The point `[e, 1]` of the flat bundle lies over `p e`. -/
@[simp]
theorem proj_flatBundleLift (e : E) :
    ManifoldTotalSpace.proj G (ρ.flatBundleCore hp).Fiber (ρ.flatBundleLift hp e) = p e := by
  rw [flatBundleLift, ManifoldTotalSpace.proj_smul,
    proj_preferredSection (mem_baseSet_trivializationAt G _ _)]

/-- **Equivariance**: `[g • e, 1] = [e, 1] · ρ(g)⁻¹`. -/
@[simp]
theorem flatBundleLift_smul (g : Γ) (e : E) :
    ρ.flatBundleLift hp (g • e) = MulOpposite.op (ρ g)⁻¹ • ρ.flatBundleLift hp e := by
  have hge : p e ∈ (hp.isLocalHomeomorph.localInverseAt (g • e)).source := by
    simpa only [hp.map_smul] using hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source
      (x := g • e)
  -- The deck transformation from the chosen point to `g • e` is `g` times that to `e`.
  have hδ := hp.deckChange_mul_deckChange (x := p e)
    ⟨⟨hp.isLocalHomeomorph.mem_localInverseAt_surjInv_source hp.surjective (p e),
      hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := e)⟩, hge⟩
  rw [hp.deckChange_self_smul] at hδ
  rw [flatBundleLift, flatBundleLift, hp.map_smul, ← hδ, smul_smul, ← MulOpposite.op_mul, map_mul,
    mul_inv_rev]

/-- Over the base set of the chart at `j`, the point `[e, 1]` is the right translate of the
preferred section of chart `j` by `ρ (δ)⁻¹`, for `δ = hp.deckChange eⱼ e (p e)` the deck
transformation carrying the local inverse of `p` through the chosen point `eⱼ` over `j` to `e`. -/
theorem flatBundleLift_eq_op_smul_preferredSection {j : X} {e : E}
    (he : p e ∈ (trivializationAt G (ρ.flatBundleCore hp).Fiber j).baseSet) :
    ρ.flatBundleLift hp e = MulOpposite.op (ρ (hp.deckChange (surjInv hp.surjective j) e (p e)))⁻¹ •
      preferredSection G (ρ.flatBundleCore hp).Fiber j (p e) := by
  set b := p e
  have hb : b ∈ (trivializationAt G (ρ.flatBundleCore hp).Fiber b).baseSet :=
    mem_baseSet_trivializationAt G _ b
  have hj := he
  rw [baseSet_trivializationAt_flatBundleCore] at hj
  -- The deck transformation from `eⱼ` to `e` is that from `eⱼ` to `e_b` followed by that from
  -- `e_b` to `e`.
  have hδj := hp.deckChange_mul_deckChange ⟨⟨hj,
    hp.isLocalHomeomorph.mem_localInverseAt_surjInv_source hp.surjective b⟩,
      hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := e)⟩
  rw [flatBundleLift, ρ.preferredSection_flatBundleCore hp hb he,
    hp.deckChange_symm (surjInv hp.surjective j) (surjInv hp.surjective b), ← hδj, smul_smul,
    ← MulOpposite.op_mul, map_mul, map_inv, mul_inv_rev]

/-- In the quotient model, the preferred section of chart `i` is `y ↦ [localInverseAt eᵢ y, 1]`,
for the chosen point `eᵢ` over `i`. -/
theorem flatBundleLift_localInverseAt {i y : X}
    (hy : y ∈ (hp.isLocalHomeomorph.localInverseAt (surjInv hp.surjective i)).source) :
    ρ.flatBundleLift hp (hp.isLocalHomeomorph.localInverseAt (surjInv hp.surjective i) y) =
      preferredSection G (ρ.flatBundleCore hp).Fiber i y := by
  have hpy := hp.isLocalHomeomorph.apply_localInverseAt_of_mem hy
  rw [ρ.flatBundleLift_eq_op_smul_preferredSection hp (j := i)
    (by rwa [hpy, baseSet_trivializationAt_flatBundleCore]), hpy,
    hp.deckChange_localInverseAt hy, map_one, inv_one, MulOpposite.op_one, one_smul]

/-! ### The smooth structure and the flat connection -/

section Smooth

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X]
  {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]

/-- The flat bundle is a `C^n` fibre bundle for every `n`: its transition functions are locally
constant. -/
instance {n : ℕ∞ω} [ContMDiffMul IG n G] :
    ContMDiffFiberBundle n G (ρ.flatBundleCore hp).Fiber IB IG := by
  rw [flatBundleCore_def]
  refine contMDiffFiberBundle_fiberBundleCoreOfGroupCocycle (IG := IG) n IB IG G _ _ _ _ _ _ _ ?_
  intro i j y hy
  exact (contMDiffAt_const.congr_of_eventuallyEq
    ((hp.eventually_deckChange_eq hy).mono fun _ h ↦ by rw [h])).contMDiffWithinAt

variable [IsManifold IB ∞ X] [LieGroup IG ∞ G] [FiniteDimensional ℝ EB] [T2Space X]
  [SigmaCompactSpace X]

variable (IB IG) in
/-- There is a unique connection form on the flat bundle whose local potential along the preferred
section of every chart vanishes. -/
theorem existsUnique_isConnectionForm_mpullback_preferredSection_eq_zero :
    ∃! A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G (ρ.flatBundleCore hp).Fiber) EG 1,
      IsConnectionForm A ∧ ∀ i, ∀ b ∈ (trivializationAt G (ρ.flatBundleCore hp).Fiber i).baseSet,
        ∀ v : TangentSpace IB b, mpullback (F := EG) IB (IB.prod IG)
          (preferredSection G (ρ.flatBundleCore hp).Fiber i) A.val b ![v] = 0 := by
  have hzero : ContMDiff IB (IB.prod 𝓘(ℝ, EB [⋀^Fin 1]→L[ℝ] EG)) ∞
      (fun b ↦ TotalSpace.mk' (EB [⋀^Fin 1]→L[ℝ] EG) b ((0 : RoughForm IB X EG 1) b)) := by
    have h := IsSmoothForm.zero (I := IB) (M := X) (F := EG) (k := 1) ∞
    rwa [isSmoothForm_def] at h
  have h := existsUnique_isConnectionForm_mpullback_eq (IB := IB) (IG := IG)
    (P := (ρ.flatBundleCore hp).Fiber)
    (U := fun i ↦ (trivializationAt G (ρ.flatBundleCore hp).Fiber i).baseSet)
    (fun i ↦ (trivializationAt G (ρ.flatBundleCore hp).Fiber i).open_baseSet)
    (fun b ↦ ⟨b, mem_baseSet_trivializationAt G _ b⟩)
    (σ := fun i y ↦ (trivializationAt G (ρ.flatBundleCore hp).Fiber i).symm y 1)
    (fun i ↦ by
      simpa only [preferredSection_def] using
        contMDiffOn_preferredSection (n := ∞) (IB := IB) (IG := IG) (G := G)
          (P := (ρ.flatBundleCore hp).Fiber) i)
    (a := fun _ ↦ 0) (fun _ ↦ hzero.contMDiffOn) fun i j g b hbi hbj _ hg v ↦ ?_
  · simpa only [preferredSection_def, Pi.zero_apply, FunLike.coe_zero] using h
  -- Near `b`, `g` is the transition function from `j` to `i`, which is locally constant.
  have hg' : g =ᶠ[𝓝 b] fun _ ↦
      ρ (hp.deckChange (surjInv hp.surjective j) (surjInv hp.surjective i) b) := by
    filter_upwards [hg, hp.eventually_deckChange_eq
        ⟨(ρ.baseSet_trivializationAt_flatBundleCore hp j).subset hbj,
          (ρ.baseSet_trivializationAt_flatBundleCore hp i).subset hbi⟩,
      (trivializationAt G (ρ.flatBundleCore hp).Fiber i).open_baseSet.mem_nhds hbi,
      (trivializationAt G (ρ.flatBundleCore hp).Fiber j).open_baseSet.mem_nhds hbj]
      with y hy hδ hyi hyj
    have h₁ := ρ.preferredSection_flatBundleCore hp hyj hyi
    simp only [preferredSection_def] at h₁
    rw [hy, ManifoldTotalSpace.smul_homeomorph] at h₁
    rw [← hδ]
    exact smul_eq_smul_iff.1 (TotalSpace.mk_inj.1
      ((ManifoldTotalSpace.homeomorph G (ρ.flatBundleCore hp).Fiber).injective h₁))
  rw [hg'.mpullback_eq, mpullback_const one_ne_zero]
  simp only [Pi.zero_apply, FunLike.coe_zero, sub_zero]
  exact (map_zero _).symm

variable (IB IG) in
/-- The **flat connection** of the flat bundle of `ρ`: the unique connection form whose local
potential along the preferred section of every chart vanishes
(`MonoidHom.existsUnique_isConnectionForm_mpullback_preferredSection_eq_zero`). The preferred
sections are thus horizontal, so the connection is flat. -/
def flatConnection :
    SmoothForm (IB.prod IG) (ManifoldTotalSpace G (ρ.flatBundleCore hp).Fiber) EG 1 :=
  (ρ.existsUnique_isConnectionForm_mpullback_preferredSection_eq_zero hp IB IG).exists.choose

/-- The flat connection is a connection form. -/
theorem isConnectionForm_flatConnection : IsConnectionForm (ρ.flatConnection hp IB IG) :=
  (ρ.existsUnique_isConnectionForm_mpullback_preferredSection_eq_zero hp IB
    IG).exists.choose_spec.1

/-- The local potential of the flat connection along the preferred section of every chart
vanishes. -/
theorem mpullback_preferredSection_flatConnection {i b : X}
    (hb : b ∈ (trivializationAt G (ρ.flatBundleCore hp).Fiber i).baseSet)
    (v : TangentSpace IB b) :
    mpullback (F := EG) IB (IB.prod IG) (preferredSection G (ρ.flatBundleCore hp).Fiber i)
      (ρ.flatConnection hp IB IG).val b ![v] = 0 :=
  (ρ.existsUnique_isConnectionForm_mpullback_preferredSection_eq_zero hp IB
    IG).exists.choose_spec.2 i b hb v

/-- **Uniqueness of the flat connection**: a connection form on the flat bundle whose local
potential along the preferred section of every chart vanishes is the flat connection. -/
theorem eq_flatConnection
    {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G (ρ.flatBundleCore hp).Fiber) EG 1}
    (hA : IsConnectionForm A)
    (hpot : ∀ i, ∀ b ∈ (trivializationAt G (ρ.flatBundleCore hp).Fiber i).baseSet,
      ∀ v : TangentSpace IB b, mpullback (F := EG) IB (IB.prod IG)
        (preferredSection G (ρ.flatBundleCore hp).Fiber i) A.val b ![v] = 0) :
    A = ρ.flatConnection hp IB IG :=
  (ρ.existsUnique_isConnectionForm_mpullback_preferredSection_eq_zero hp IB IG).unique ⟨hA, hpot⟩
    ⟨ρ.isConnectionForm_flatConnection hp,
      fun _ _ hb ↦ ρ.mpullback_preferredSection_flatConnection hp hb⟩

/-- **The preferred sections are horizontal** for the flat connection. -/
theorem isHorizontalSectionOn_preferredSection_flatConnection (i : X) :
    IsHorizontalSectionOn (ρ.flatConnection hp IB IG)
      (preferredSection G (ρ.flatBundleCore hp).Fiber i)
      (trivializationAt G (ρ.flatBundleCore hp).Fiber i).baseSet where
  contMDiffOn := contMDiffOn_preferredSection (n := ∞) (IB := IB) (IG := IG) (G := G)
    (P := (ρ.flatBundleCore hp).Fiber) i
  proj_apply _ hb := proj_preferredSection hb
  mfderiv_mem b hb v := by
    have h := ρ.mpullback_preferredSection_flatConnection hp (IB := IB) (IG := IG) hb v
    rwa [mpullback_apply_one, ← mem_horizontalDistribution] at h

/-- **The flat connection is flat.** Through every point passes a horizontal local section, a right
translate of the preferred section of a chart. -/
theorem gaugeCurvature_flatConnection [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
    {β : EG →L[ℝ] EG →L[ℝ] EG} (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) :
    gaugeCurvature β (ρ.flatConnection hp IB IG) = 0 := by
  refine (IsConnectionForm.gaugeCurvature_eq_zero_iff_forall_exists_isHorizontalSectionOn hβ
    (ρ.isConnectionForm_flatConnection hp)).2 fun x ↦ ?_
  set b := ManifoldTotalSpace.proj G (ρ.flatBundleCore hp).Fiber x
  have hb : b ∈ (trivializationAt G (ρ.flatBundleCore hp).Fiber b).baseSet :=
    mem_baseSet_trivializationAt G _ b
  exact ⟨_, (trivializationAt G (ρ.flatBundleCore hp).Fiber b).open_baseSet, hb, _,
    (ρ.isHorizontalSectionOn_preferredSection_flatConnection hp b).op_smul
      (ρ.isConnectionForm_flatConnection hp)
      (trivializationAt G (ρ.flatBundleCore hp).Fiber b).open_baseSet
      (ManifoldTotalSpace.fiberCoord G (ρ.flatBundleCore hp).Fiber b x),
    op_fiberCoord_smul_preferredSection hb⟩

/-- With the leaf topology of the flat connection, the total space of the flat bundle is a
covering of `X` for the right action of `G`. -/
theorem isQuotientCoveringMap_flatConnection [FiniteDimensional ℝ EG] [IB.Boundaryless]
    [IG.Boundaryless] {β : EG →L[ℝ] EG →L[ℝ] EG}
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆) :
    IsQuotientCoveringMap
      (WithHorizontalLeafTopology.proj :
        WithHorizontalLeafTopology (ρ.flatConnection hp IB IG) → X) Gᵐᵒᵖ :=
  WithHorizontalLeafTopology.isQuotientCoveringMap_proj hβ (ρ.isConnectionForm_flatConnection hp)
    (ρ.gaugeCurvature_flatConnection hp hβ)

variable (IB IG) in
/-- **The points `[e, 1]` vary continuously for the leaf topology of the flat connection.** Near
a point over the base set of the chart at `j`, the map `e ↦ [e, 1]` is a fixed right translate of
the horizontal preferred section of chart `j`, composed with `p`, since the deck transformation
from the chosen point over `j` to `e` is locally constant
(`IsQuotientCoveringMap.deckChange_localInverseAt_right`,
`IsQuotientCoveringMap.eventually_deckChange_eq`). -/
theorem continuous_flatBundleLift [IB.Boundaryless] :
    Continuous fun e : E ↦
      (⟨ρ.flatBundleLift hp e⟩ : WithHorizontalLeafTopology (ρ.flatConnection hp IB IG)) := by
  refine continuous_iff_continuousAt.2 fun e ↦ ?_
  have hpc := hp.isCoveringMap.continuous
  set j := p e
  set t := trivializationAt G (ρ.flatBundleCore hp).Fiber j
  have hU : t.baseSet ∈ 𝓝 j := t.open_baseSet.mem_nhds (mem_baseSet_trivializationAt G _ j)
  have hpre : p ⁻¹' t.baseSet ∈ 𝓝 e := hpc.continuousAt.preimage_mem_nhds hU
  set c := ρ (hp.deckChange (surjInv hp.surjective j) e j)
  -- Near `e`, the deck transformation from the chosen point over `j` to `e'` is constant: `e'`
  -- is the value at `p e'` of the local inverse through `e`, and the deck transformation
  -- between two local inverses is locally constant.
  have hj := hp.isLocalHomeomorph.mem_localInverseAt_surjInv_source hp.surjective j
  have he := hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := e)
  have hδ : ∀ᶠ e' in 𝓝 e,
      hp.deckChange (surjInv hp.surjective j) e' (p e') =
        hp.deckChange (surjInv hp.surjective j) e j := by
    filter_upwards [hp.isLocalHomeomorph.localInverseAt_comp_eventuallyEq (e := e) continuousAt_id
        hp.isLocalHomeomorph.self_mem_localInverseAt_target (Eventually.of_forall fun _ ↦ rfl),
      hpc.continuousAt.eventually (hp.eventually_deckChange_eq ⟨hj, he⟩),
      hpc.continuousAt.preimage_mem_nhds
        ((hp.isLocalHomeomorph.localInverseAt e).open_source.mem_nhds he)] with e' h₁ h₂ h₃
    simp only [Function.comp_apply, id_eq] at h₁
    have h := hp.deckChange_localInverseAt_right (e := surjInv hp.surjective j) h₃
    rw [h₁] at h
    exact h.trans h₂
  have hs := ((ρ.isHorizontalSectionOn_preferredSection_flatConnection hp (IB := IB) (IG := IG)
    j).op_smul (ρ.isConnectionForm_flatConnection hp) t.open_baseSet c⁻¹)
  have hcont := (WithHorizontalLeafTopology.continuousOn_mk (ρ.isConnectionForm_flatConnection hp)
    t.open_baseSet hs).continuousAt hU
  refine (hcont.comp hpc.continuousAt).congr ?_
  filter_upwards [hδ, hpre] with e' he' hpe'
  simp only [Function.comp_apply]
  rw [ρ.flatBundleLift_eq_op_smul_preferredSection hp hpe', he']

end Smooth

end Covering

/-! ### The holonomy of the flat bundle of a representation of the fundamental group -/

section UniversalCover

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB X]
  {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G]
  [LocallyPathConnectedSpace X] [TauCeti.SemilocallySimplyConnectedSpace X]
  [PathConnectedSpace X] {x₀ : X} (ρ : FundamentalGroup X x₀ →* G)
  [IsManifold IB ∞ X] [LieGroup IG ∞ G] [FiniteDimensional ℝ EB] [T2Space X] [SigmaCompactSpace X]

/-- **The holonomy of the flat connection is `ρ`.** For the universal cover of `X` and a
homomorphism `ρ : π₁(X, x₀) →* G`, the holonomy representation of the flat connection of `ρ`, based
at the point `[e₀, 1]` of the flat bundle over the constant-path point `e₀` of the universal cover,
is `ρ`. The map `e ↦ [e, 1]` is a map of coverings of `X`, so it intertwines monodromy
(`IsCoveringMap.fiberMap_monodromy`): the monodromy along a loop `γ` sends `e₀` to `γ⁻¹ • e₀`, so it
sends `[e₀, 1]` to `[γ⁻¹ • e₀, 1] = [e₀, 1] · ρ(γ)`. -/
theorem holonomy_flatConnection [IB.Boundaryless]
    (hq : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj :
      WithHorizontalLeafTopology (ρ.flatConnection isQuotientCoveringMap IB IG) → X) Gᵐᵒᵖ) :
    WithHorizontalLeafTopology.holonomy hq
      (ρ.flatBundleLift isQuotientCoveringMap (basepointLift x₀))
      ((ρ.proj_flatBundleLift _ _).trans (proj_basepointLift x₀)) = ρ := by
  refine MonoidHom.ext fun γ ↦ ?_
  -- The map `e ↦ [e, 1]` is a map of coverings of `X`, so it intertwines their monodromies, and
  -- the monodromy of the universal cover along `γ` sends `e₀` to `γ⁻¹ • e₀`.
  let f : C(UniversalCover x₀,
      WithHorizontalLeafTopology (ρ.flatConnection isQuotientCoveringMap IB IG)) :=
    ⟨fun e ↦ ⟨ρ.flatBundleLift isQuotientCoveringMap e⟩,
      ρ.continuous_flatBundleLift isQuotientCoveringMap IB IG⟩
  have hf : WithHorizontalLeafTopology.proj ∘ f = proj := funext fun e ↦ by simp [f]
  have h := congrArg Subtype.val ((isCoveringMap x₀).fiberMap_monodromy hq.isCoveringMap f hf
    γ.toPath (basepointLift x₀))
  have he₀ : Function.fiberMap f hf x₀ (basepointLift x₀) =
      ⟨⟨ρ.flatBundleLift isQuotientCoveringMap (basepointLift x₀)⟩,
        (WithHorizontalLeafTopology.proj_mk _).trans
          ((ρ.proj_flatBundleLift _ _).trans (proj_basepointLift x₀))⟩ :=
    Subtype.ext (Function.fiberMap_apply_coe _ _ _ _)
  rw [Function.fiberMap_apply_coe, monodromy_basepointLift, he₀] at h
  rw [WithHorizontalLeafTopology.holonomy_eq_iff_coe_monodromyPerm_eq hq,
    IsCoveringMap.coe_monodromyPerm, ← h]
  simp only [f, ContinuousMap.coe_mk, flatBundleLift_smul, map_inv, inv_inv]

/-! ### Flat connections with prescribed holonomy on other bundles -/

variable [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless] {β : EG →L[ℝ] EG →L[ℝ] EG}
  {P : X → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]
  {Ψ : ManifoldTotalSpace G P → ManifoldTotalSpace G (ρ.flatBundleCore isQuotientCoveringMap).Fiber}

/-- **Pulling back the flat connection of `ρ`.** For a smooth map `Ψ` from the total space of a
principal `G`-bundle `P` over `X` to the flat bundle of `ρ`, equivariant for the right actions and
preserving the fibres, the pullback by `Ψ` of the flat connection of `ρ` is a flat connection form
on `P`. -/
theorem mpullback_flatConnection_mem_flatConnectionForms
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hΨ : ContMDiff (IB.prod IG) (IB.prod IG) ∞ Ψ)
    (hΨg : ∀ (g : G) (x : ManifoldTotalSpace G P),
      Ψ (MulOpposite.op g • x) = MulOpposite.op g • Ψ x) :
    SmoothForm.mpullback Ψ hΨ (ρ.flatConnection isQuotientCoveringMap IB IG) ∈
      flatConnectionForms G P IB IG hβ := by
  refine (mem_flatConnectionForms_iff hβ).2
    ⟨(ρ.isConnectionForm_flatConnection isQuotientCoveringMap).mpullback hΨ hΨg, ?_⟩
  rw [← mpullback_gaugeCurvature, ρ.gaugeCurvature_flatConnection isQuotientCoveringMap hβ,
    map_zero]

/-- **The holonomy of the pulled back flat connection is `ρ`.** Let `Ψ` be a smooth map from the
total space of a principal `G`-bundle `P` over `X` to the flat bundle of `ρ`, equivariant for the
right actions and preserving the fibres, which sends a point `y₀` to the point `[e₀, 1]` over the
constant-path point `e₀` of the universal cover. Then the holonomy representation of the pullback
by `Ψ` of the flat connection of `ρ`, based at `y₀`, is `ρ`. -/
theorem holonomy_mpullback_flatConnection (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hΨ : ContMDiff (IB.prod IG) (IB.prod IG) ∞ Ψ)
    (hΨg : ∀ (g : G) (x : ManifoldTotalSpace G P),
      Ψ (MulOpposite.op g • x) = MulOpposite.op g • Ψ x)
    (hΨp : ∀ x, ManifoldTotalSpace.proj G _ (Ψ x) = ManifoldTotalSpace.proj G P x)
    {y₀ : ManifoldTotalSpace G P} (hy₀ : ManifoldTotalSpace.proj G P y₀ = x₀)
    (hΨy₀ : Ψ y₀ = ρ.flatBundleLift isQuotientCoveringMap (basepointLift x₀))
    (hp : IsQuotientCoveringMap (WithHorizontalLeafTopology.proj : WithHorizontalLeafTopology
      (SmoothForm.mpullback Ψ hΨ (ρ.flatConnection isQuotientCoveringMap IB IG)) → X) Gᵐᵒᵖ) :
    WithHorizontalLeafTopology.holonomy hp y₀ hy₀ = ρ := by
  have hq := ρ.isQuotientCoveringMap_flatConnection isQuotientCoveringMap (IB := IB) (IG := IG) hβ
  rw [WithHorizontalLeafTopology.holonomy_mpullback_of_proj_apply hβ
    (ρ.isConnectionForm_flatConnection isQuotientCoveringMap)
    (ρ.gaugeCurvature_flatConnection isQuotientCoveringMap hβ) hΨ hΨg hΨp hp hq hy₀]
  -- The base point `Ψ y₀` of the holonomy is `[e₀, 1]`, at which the holonomy is `ρ`.
  convert ρ.holonomy_flatConnection hq using 2

/-- **`ρ` is the holonomy of a flat connection on `P`, framed version.** Let `Ψ` be a smooth map
from the total space of a principal `G`-bundle `P` over `X` to the flat bundle of `ρ`, equivariant
for the right actions and preserving the fibres, which sends a point `y₀` to the point `[e₀, 1]`
over the constant-path point `e₀` of the universal cover. Then `ρ` lies in the image of the holonomy
map of the framed moduli space of flat connections on `P` at `y₀`: it is the holonomy of the
pullback by `Ψ` of the flat connection of `ρ`. -/
theorem mem_range_framedFlatModuliHolonomy (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hΨ : ContMDiff (IB.prod IG) (IB.prod IG) ∞ Ψ)
    (hΨg : ∀ (g : G) (x : ManifoldTotalSpace G P),
      Ψ (MulOpposite.op g • x) = MulOpposite.op g • Ψ x)
    (hΨp : ∀ x, ManifoldTotalSpace.proj G _ (Ψ x) = ManifoldTotalSpace.proj G P x)
    {y₀ : ManifoldTotalSpace G P} (hy₀ : ManifoldTotalSpace.proj G P y₀ = x₀)
    (hΨy₀ : Ψ y₀ = ρ.flatBundleLift isQuotientCoveringMap (basepointLift x₀)) :
    ρ ∈ Set.range (framedFlatModuliHolonomy IB IG hβ y₀ hy₀) := by
  set A : flatConnectionForms G P IB IG hβ :=
    ⟨_, ρ.mpullback_flatConnection_mem_flatConnectionForms hβ hΨ hΨg⟩
  have hA := (mem_flatConnectionForms_iff hβ).1 A.property
  refine ⟨Quotient.mk'' A, ?_⟩
  rw [framedFlatModuliHolonomy_mk, flatHolonomy_eq_holonomy hβ hy₀ A
    (WithHorizontalLeafTopology.isQuotientCoveringMap_proj hβ hA.1 hA.2)]
  exact ρ.holonomy_mpullback_flatConnection hβ hΨ hΨg hΨp hy₀ hΨy₀ _

/-- **The conjugacy class of `ρ` is the holonomy of a flat connection on `P`.** If there is a
smooth map from the total space of a principal `G`-bundle `P` over `X` to the flat bundle of `ρ`,
equivariant for the right actions and preserving the fibres, then the conjugacy class of `ρ` lies
in the image of the holonomy map of the moduli space of flat connections on `P`, based at any point
`y₀` over `x₀`. -/
theorem conjugacyClass_mem_range_flatModuliHolonomy
    (hβ : ∀ a b : GroupLieAlgebra IG G, β a b = ⁅a, b⁆)
    (hΨ : ContMDiff (IB.prod IG) (IB.prod IG) ∞ Ψ)
    (hΨg : ∀ (g : G) (x : ManifoldTotalSpace G P),
      Ψ (MulOpposite.op g • x) = MulOpposite.op g • Ψ x)
    (hΨp : ∀ x, ManifoldTotalSpace.proj G _ (Ψ x) = ManifoldTotalSpace.proj G P x)
    {y₀ : ManifoldTotalSpace G P} (hy₀ : ManifoldTotalSpace.proj G P y₀ = x₀) :
    ρ.conjugacyClass ∈ Set.range (flatModuliHolonomy IB IG hβ y₀ hy₀) := by
  -- Move `y₀` within its fibre to the point `y₁` that `Ψ` sends to `[e₀, 1]`; the holonomy map of
  -- the moduli space does not depend on the point of the fibre.
  obtain ⟨g, hg⟩ := exists_op_smul_eq_of_proj_eq (x := Ψ y₀)
    (y := ρ.flatBundleLift isQuotientCoveringMap (basepointLift x₀))
    (by rw [hΨp, hy₀, proj_flatBundleLift, proj_basepointLift])
  set y₁ := MulOpposite.op g • y₀
  have hy₁ : ManifoldTotalSpace.proj G P y₁ = x₀ := (ManifoldTotalSpace.proj_smul _ y₀).trans hy₀
  obtain ⟨c, hc⟩ := ρ.mem_range_framedFlatModuliHolonomy hβ hΨ hΨg hΨp hy₁ ((hΨg g y₀).trans hg)
  refine ⟨framedFlatModuliQuotientEquiv IB IG hβ y₁ (Quotient.mk'' c), ?_⟩
  rw [← flatModuliHolonomy_op_smul hβ hy₀ g, flatModuliHolonomy_framedFlatModuliQuotientEquiv, hc]

end UniversalCover

end MonoidHom
