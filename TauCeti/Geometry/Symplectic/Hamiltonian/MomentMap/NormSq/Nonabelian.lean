/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Kirwan.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq.Basic

import TauCeti.Geometry.Lie.Adjoint.Derivation
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.Subgroup.Torus.Conjugacy
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Invariant
import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Restrict
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq.CriticalValue
import TauCeti.LinearAlgebra.Dual.PosDef

/-!
# The critical values of the norm square of a nonabelian moment map

Let a compact Lie group `G`, not necessarily commutative or connected, act smoothly on a compact
finite-dimensional manifold `M` without boundary, preserving a nondegenerate two-form `σ`, with a
coadjoint-equivariant moment map `μ : M → 𝔤*`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`). Let `K : 𝔤* → 𝔤` be symmetric, positive
definite and `Ad`-equivariant, `K (Ad*_g ν) = Ad_g (K ν)`, such as the inverse of an
`Ad`-invariant inner product on `𝔤`. This file proves Kirwan's finiteness theorem for the norm
square `f = ‖μ‖² = ⟨μ, K μ⟩` (`TauCeti.momentNormSq`) of a nonabelian moment map: on the critical
set of `f`, the moment map meets only finitely many coadjoint orbits
(`finite_image_mk_orbitRel_criticalPoints_momentNormSq`, in the namespace
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`), so `f` has finitely many critical values
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.finite_image_momentNormSq_criticalPoints`). For a
compact connected `G` with a root-plane decomposition, the chamber map `μ₊ : M → t*₊`
(`TauCeti.IsRootPlaneDecomposition.chamberMap`) therefore takes only finitely many values on the
critical set
(`TauCeti.IsRootPlaneDecomposition.finite_image_chamberMap_criticalPoints_momentNormSq`): these
values are Kirwan's index set `𝓑 ⊆ t*₊` of the critical sets `G · (Z_β ∩ μ⁻¹(β))` and of the
strata of the norm-square stratification.

This file also proves Kirwan's description of that index set. Let `K` be the inverse of an
`Ad`-invariant inner product `B` on `𝔤`, and read `t*` in `t` through `B`. For every critical
point `x` of `f`, the chamber value `μ₊ x` is a closest point to the origin of the convex hull of a
set of points of `t` whose covectors restrict on `t` to values of `μ` at fixed points of `T`
(`TauCeti.IsRootPlaneDecomposition.exists_subset_isMinOn_convexHull_chamberMap`). So every element
of Kirwan's index set is the closest point to the origin of the convex hull of a subset of the
image `μ_T(M^T)` of the fixed-point set of `T` under the torus moment map, as in the abelian case
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_subset_image_fixedPoints_isMinOn_convexHull`).

## The reduction to a maximal torus

The critical set of `f` is `G`-invariant, since `f` is
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.momentNormSq_smul`,
`TauCeti.smul_mem_criticalPoints_iff`). Fix a
maximal torus `T` of `G` (`TauCeti.Lie.exists_isMaximalTorus`), with its closed-subgroup Lie
group structure, and write `ι : T → G` for the inclusion and `𝔱` for the Lie algebra of `T`, on
which `dι` is injective with image the Lie algebra of `T` in `𝔤`. Restriction of covectors gives
the moment map `μ_T = dι^* ∘ μ` of the action of `T`
(`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.comp_subtype`).

* **The norm on `𝔱*`.** Restricting the form `⟨K⁻¹ ·, ·⟩` of `𝔤` to `𝔱` and inverting gives a
  symmetric positive definite `L : 𝔱* → 𝔱` with `L (dι^* ν) = η` whenever `K ν = dι η`
  (`LinearMap.exists_symm_posDef_apply_comp_eq`).
* **Conjugation into `𝔱`.** Let `x` be critical for `f`. Every adjoint orbit meets the Lie algebra
  of `T` (`TauCeti.Lie.IsMaximalTorus.exists_Ad_mem_lieSubalgebraOfSubgroup`), so for some `g`
  the element `K (μ (g • x)) = Ad_g (K (μ x))` is `dι η` for some `η ∈ 𝔱`
  (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.exists_smul_apply_mem_range`), and `y = g • x` is
  again critical.
* **Criticality for the torus.** Since `σ` is nondegenerate, `y` is critical for `f` exactly when
  `(K (μ y))_M y = 0` (`TauCeti.SmoothTwoForm.IsMomentMap.mem_criticalPoints_momentNormSq_iff`).
  The fundamental vector field of `η` for the action of `T` is that of `dι η` for the action of
  `G` (`MonoidHom.fundamentalVectorField_groupLieAlgebraMap`), and `L (μ_T y) = η`. So `y` is
  critical for the norm square `‖μ_T‖² = ⟨μ_T, L μ_T⟩` of the torus moment map.
* **Finiteness.** By Kirwan's theorem for the torus
  (`finite_image_criticalPoints_momentNormSq_of_isNondegenerate`, in the namespace
  `TauCeti.SmoothTwoForm.IsMomentMap`), `μ_T y` lies in a finite set. A covector `ν` with
  `K ν ∈ dι 𝔱` is determined by its restriction `dι^* ν`
  (`LinearMap.injOn_comp_setOf_apply_mem_range`). So `μ y` lies in a finite set, and `μ x` in one
  of finitely many coadjoint orbits.
* **Closest points.** If `μ y = B p` with `p ∈ t`, Kirwan's closest-point description for the
  torus places `μ_T y` at a closest point to the origin, for `L`, of the convex hull of a
  set of values of `μ_T` on `M^T`. The map `dι ∘ L : 𝔱* → t` inverts `q ↦ B q ∘ dι`, sends `μ_T y`
  to `p` and satisfies `B (dι (L l)) (dι (L l)) = l (L l)`, so it transports this description to `p`
  (`TauCeti.SmoothTwoForm.IsMomentMap.exists_subset_isMinOn_convexHull_of_apply_eq`). Only the
  action of `T` is used here, so neither equivariance of `μ` nor invariance of `σ` under all of
  `G` is needed. For the chamber value, `y = g • x` with `μ (g • x) = B (μ₊ x)`.

## Main results

The first four are in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`; the others are
written in full.

* `finite_image_mk_orbitRel_criticalPoints_momentNormSq`: on the critical set of `‖μ‖²`, the
  moment map meets only finitely many coadjoint orbits.
* `finite_image_momentNormSq_criticalPoints`: `‖μ‖²` has finitely many critical values.
* `exists_smul_apply_mem_range`: every orbit of `G` contains a point `y` with `K (μ y)` in the
  Lie algebra of a given maximal torus.
* `mvfderiv_momentNormSq_comp_subtype`: at a point `y` with `K (μ y) = dι η` and
  `L (μ y ∘ dι) = η`, `‖μ‖²` has the differential of the norm square `⟨μ_T, L μ_T⟩` of the
  restricted moment map.
* `TauCeti.IsRootPlaneDecomposition.finite_image_chamberMap_criticalPoints_momentNormSq`: the
  chamber map takes finitely many values on the critical set of `‖μ‖²`.
* `TauCeti.SmoothTwoForm.IsMomentMap.exists_subset_isMinOn_convexHull_of_apply_eq`: if the moment
  map at a critical point of `‖μ‖²` is the covector `B p` of some `p ∈ t`, then `p` is the closest
  point to the origin of the convex hull of a set of fixed-point values of the moment map of a
  torus `T`.
* `TauCeti.IsRootPlaneDecomposition.exists_subset_isMinOn_convexHull_chamberMap`: the chamber
  values of the critical points of `‖μ‖²` are closest points of such convex hulls.

## References

* F. C. Kirwan, *Cohomology of Quotients in Symplectic and Algebraic Geometry*, Mathematical
  Notes 31, Princeton University Press, 1984, Sections 3 and 4 (the reduction to a maximal torus
  and the finite index set `𝓑` of closest points to the origin).
* E. Lerman, *Gradient flow of the norm squared of a moment map*, L'Enseignement
  Mathématique 51 (2005), 117–127.
-/

public section

noncomputable section

open Set Module
open scoped Manifold ContDiff IsMulCommutative

namespace TauCeti

namespace SmoothTwoForm.IsMomentMap

open Lie

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] {σ : SmoothTwoForm I' M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {μ : M → Dual ℝ (GroupLieAlgebra I G)}
  {K : Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] GroupLieAlgebra I G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **Criticality for a subgroup.** Let `μ` be a moment map for a nondegenerate
two-form `σ`, and let `K : 𝔤* → 𝔤` be symmetric. Let a subgroup `T` of `G` carry a Lie group
structure whose inclusion `ι` is differentiable at `1`, and let `L : 𝔱* → 𝔱` be symmetric. If
`y` is a critical point of `‖μ‖² = ⟨μ, K μ⟩` with `K (μ y) = dι η` and `L (μ y ∘ dι) = η`, then
`y` is a critical point of the norm square `⟨μ_T, L μ_T⟩` of the restricted moment map
`μ_T = μ ∘ dι`. -/
theorem mem_criticalPoints_momentNormSq_comp_subtype
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    (hK : ∀ ν ν' : Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    {F HF : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace HF]
    {J : ModelWithCorners ℝ F HF} {T : Subgroup G} [ChartedSpace HF T] [LieGroup J ∞ T]
    [ContMDiffSMul J I' ∞ T M] (hι : MDifferentiableAt J I (Subtype.val : T → G) 1)
    {L : Dual ℝ (GroupLieAlgebra J T) →ₗ[ℝ] GroupLieAlgebra J T}
    (hL : ∀ l l' : Dual ℝ (GroupLieAlgebra J T), l (L l') = l' (L l)) {y : M}
    (hy : y ∈ criticalPoints I' (momentNormSq μ K)) {η : GroupLieAlgebra J T}
    (hη : T.subtype.groupLieAlgebraMap J I η = K (μ y))
    (hLη : L ((μ y) ∘ₗ (T.subtype.groupLieAlgebraMap J I).toLinearMap) = η) :
    y ∈ criticalPoints I'
      (momentNormSq (fun x ↦ (μ x) ∘ₗ (T.subtype.groupLieAlgebraMap J I).toLinearMap) L) := by
  have hμT := h.comp_monoidHom T.subtype hι fun _ _ ↦ Subgroup.smul_def _ _
  rw [hμT.mem_criticalPoints_momentNormSq_iff hL (hσ.nondegenerate_bilinFormAt _), hLη,
    InfinitesimalAction.fundamental_apply,
    ← MonoidHom.fundamentalVectorField_groupLieAlgebraMap T.subtype hι
      (fun _ _ ↦ Subgroup.smul_def _ _) η, ← InfinitesimalAction.fundamental_apply, hη]
  exact (h.mem_criticalPoints_momentNormSq_iff hK
    (hσ.nondegenerate_bilinFormAt _)).1 hy

variable [I'.Boundaryless] [I.Boundaryless] [T2Space G] [T2Space M] [CompactSpace M]

/-- **Kirwan's closest-point description for a nonabelian norm square.** Let a Lie group
`G` act smoothly on a compact finite-dimensional manifold without boundary, with moment map `μ` for
a nondegenerate two-form `σ`. Let `T` be a torus of `G` preserving `σ`, with Lie algebra
`t ⊆ 𝔤`, let `B` be a symmetric positive definite form on `𝔤` and `K : 𝔤* → 𝔤` its inverse. If `y`
is a critical point of `‖μ‖² = ⟨μ, K μ⟩` at which `μ` is the covector `B p` of a point `p ∈ t`,
then `p` is a closest point to `0`, for `B`, of the convex hull of a set of points of `t` whose
covectors restrict on `t` to values of `μ` at fixed points of `T`. -/
theorem exists_subset_isMinOn_convexHull_of_apply_eq
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G I' M) μ) (hσ : σ.IsNondegenerate)
    {T : Subgroup G} (hT : IsTorus T)
    (hσT : ∀ g ∈ T, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)} (hBs : B.IsSymm)
    (hpos : ∀ a, a ≠ 0 → 0 < B a a) (hBK : ∀ ν, B (K ν) = ν)
    {t : Submodule ℝ (GroupLieAlgebra I G)}
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    {y : M} (hy : y ∈ criticalPoints I' (momentNormSq μ K)) {p : t} (hp : μ y = B p) :
    ∃ s : Set t,
      (∀ q ∈ s, ∃ z ∈ MulAction.fixedPoints T M, (μ z).domRestrict t = (B q).domRestrict t) ∧
      p ∈ convexHull ℝ s ∧ IsMinOn (fun q : t ↦ B q q) (convexHull ℝ s) p := by
  -- `K` is the inverse of `B`, and `K` is symmetric and positive definite.
  obtain ⟨hKB, hK, hKpos⟩ :=
    B.leftInverse_and_symm_and_posDef_of_rightInverse hBs hpos hBK
  -- Give `T` its closed-subgroup Lie group structure, with model its Lie algebra, and introduce
  -- the charts, the Lie group structure and the instances supplied by `IsTorus.elim`.
  refine hT.elim (I := I) fun d ↦ ?_
  intro _ _ _ _ _ _ _
  let Φ := T.subtype.groupLieAlgebraMap 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) I
  obtain ⟨L, hLs, hLpos, hL⟩ := K.exists_symm_posDef_apply_comp_eq hK hKpos (Φ := Φ.toLinearMap)
    d.injective_groupLieAlgebraMap_subtype
  -- The differential `Φ` of the inclusion `T → G` has image `t`.
  have hΦ : LinearMap.range Φ.toLinearMap = t := ht ▸ d.range_groupLieAlgebraMap_subtype_eq_map
  -- `T` acts on `M` through its inclusion, with moment map `μ_T = μ ∘ Φ`.
  let _ : ContMDiffSMul 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) I' ∞ T M :=
    MulAction.contMDiffSMul_compHom (f := T.subtype) d.contMDiff_subtypeVal
  have hι : MDifferentiableAt 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) I
      (Subtype.val : T → G) 1 :=
    d.contMDiff_subtypeVal.mdifferentiableAt (by simp)
  have hμT : σ.IsMomentMap (InfinitesimalAction.fundamental _ T I' M)
      fun x ↦ μ x ∘ₗ Φ.toLinearMap :=
    h.comp_monoidHom T.subtype hι fun _ _ ↦ Subgroup.smul_def _ _
  -- `K (μ y) = p = Φ η`, so `y` is critical for the norm square of `μ_T` defined by `L`.
  obtain ⟨η, hη⟩ : (p : GroupLieAlgebra I G) ∈ LinearMap.range Φ.toLinearMap := hΦ ▸ p.property
  have hKy : Φ η = K (μ y) := by rw [hp, hKB]; exact hη
  obtain ⟨s', hs', hys', hmin⟩ := hμT.exists_subset_image_fixedPoints_isMinOn_convexHull hσ
    (fun g ↦ hσT g g.property)
    hLs (fun l ↦ by rcases eq_or_ne l 0 with rfl | hl; exacts [by simp, (hLpos l hl).le])
    (h.mem_criticalPoints_momentNormSq_comp_subtype hσ hK hι hLs hy hKy (hL _ η hKy.symm))
  -- Transport the closest point `μ_T y = B p ∘ Φ` from `𝔱*` to `t`.
  rw [hp] at hys' hmin
  obtain ⟨hps, hpmin⟩ := LinearMap.mem_convexHull_and_isMinOn_setOf_comp_mem hKB hΦ
    (L.injective_of_posDef hLpos) hL hys' hmin
  refine ⟨_, fun q hq ↦ ?_, hps, hpmin⟩
  obtain ⟨z, hz, hzq⟩ := hs' hq
  refine ⟨z, hz, LinearMap.ext fun ⟨v, hv⟩ ↦ ?_⟩
  obtain ⟨w, rfl⟩ : v ∈ LinearMap.range Φ.toLinearMap := hΦ ▸ hv
  simpa only [LinearMap.domRestrict_apply, LinearMap.comp_apply] using LinearMap.congr_fun hzq w

end SmoothTwoForm.IsMomentMap

namespace SmoothTwoForm.IsEquivariantMomentMap

open Lie

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] {σ : SmoothTwoForm I' M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {μ : M → Dual ℝ (GroupLieAlgebra I G)}
  {K : Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] GroupLieAlgebra I G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **The norm square of a moment map agrees to first order with that of a subgroup.** Let `μ` be
an equivariant moment map and `K : 𝔤* → 𝔤` symmetric. Let a subgroup `T` of `G` carry a Lie group
structure whose inclusion `ι` is differentiable at `1`, and let `L : 𝔱* → 𝔱` be symmetric. At a
point `y` with `K (μ y) = dι η` and `L (μ y ∘ dι) = η`, the norm square `⟨μ_T, L μ_T⟩` of the
restricted moment map `μ_T = μ ∘ dι` has the same differential as `‖μ‖² = ⟨μ, K μ⟩`: both are
twice the differential of the component of `μ` along `K (μ y) = dι η`. -/
theorem mvfderiv_momentNormSq_comp_subtype (h : σ.IsEquivariantMomentMap μ)
    (hK : ∀ ν ν' : Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    {F HF : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace HF]
    {J : ModelWithCorners ℝ F HF} {T : Subgroup G} [ChartedSpace HF T] [LieGroup J ∞ T]
    [ContMDiffSMul J I' ∞ T M] (hι : MDifferentiableAt J I (Subtype.val : T → G) 1)
    {L : Dual ℝ (GroupLieAlgebra J T) →ₗ[ℝ] GroupLieAlgebra J T}
    (hL : ∀ l l' : Dual ℝ (GroupLieAlgebra J T), l (L l') = l' (L l)) {y : M}
    {η : GroupLieAlgebra J T} (hη : T.subtype.groupLieAlgebraMap J I η = K (μ y))
    (hLη : L ((μ y) ∘ₗ (T.subtype.groupLieAlgebraMap J I).toLinearMap) = η) :
    mvfderiv I' (momentNormSq (fun x ↦ (μ x) ∘ₗ (T.subtype.groupLieAlgebraMap J I).toLinearMap) L)
      y = mvfderiv I' (momentNormSq μ K) y := by
  rw [(h.comp_subtype hι).toIsMomentMap.mvfderiv_momentNormSq hL,
    h.toIsMomentMap.mvfderiv_momentNormSq hK, hLη, ← hη]
  simp

/-- **The norm square of an equivariant moment map is invariant.** If `μ` is
coadjoint-equivariant and `K : 𝔤* → 𝔤` is `Ad`-equivariant, then `‖μ‖² = ⟨μ, K μ⟩` is invariant
under `G`. -/
theorem momentNormSq_smul (h : σ.IsEquivariantMomentMap μ)
    (hKG : ∀ (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)),
      K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν))
    (g : G) (x : M) : momentNormSq μ K (g • x) = momentNormSq μ K x :=
  TauCeti.momentNormSq_smul (ρ := adjointRepresentation ℝ I G)
    (by simpa only [coadjointRepresentation_def] using h.apply_smul)
    (by simpa only [coadjointRepresentation_def] using hKG) g x

/-- **The norm square only depends on the coadjoint orbit.** If `μ` is coadjoint-equivariant and
`K : 𝔤* → 𝔤` is `Ad`-equivariant, then two points whose moment values lie in one coadjoint orbit
have the same value of `‖μ‖² = ⟨μ, K μ⟩`. -/
theorem momentNormSq_eq_of_orbitRel_mk_eq (h : σ.IsEquivariantMomentMap μ)
    (hKG : ∀ (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)),
      K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν))
    {x y : M} (hxy : Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (μ x) =
      Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (μ y)) :
    momentNormSq μ K x = momentNormSq μ K y := by
  obtain ⟨g, hg⟩ := (coadjointRepresentation ℝ I G).orbitRel_mk_eq_mk_iff.1 hxy
  rw [← h.momentNormSq_smul hKG g y, momentNormSq_apply, momentNormSq_apply, h.apply_smul g y, hg]

attribute [local instance] ContMDiffMul.boundarylessManifold in
/-- **Conjugation into a maximal torus.** For an equivariant moment map `μ` and an `Ad`-equivariant
`K : 𝔤* → 𝔤`, every orbit of `G` contains a point `y` at which `K (μ y)` lies in the Lie algebra
`dι 𝔱` of a given maximal torus `T`: every adjoint orbit meets `𝔱`, and
`K (μ (g • x)) = Ad_g (K (μ x))`. -/
theorem exists_smul_apply_mem_range [CompactSpace G] [T2Space G]
    (h : σ.IsEquivariantMomentMap μ)
    (hKG : ∀ (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)),
      K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν))
    {T : Subgroup G} (hT : IsMaximalTorus T)
    (d : EmbeddedLieSubgroupData I T (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) (x : M) :
    let _ := d.chartedSpace
    ∃ g : G, K (μ (g • x)) ∈ LinearMap.range (T.subtype.groupLieAlgebraMap
      𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) I).toLinearMap := by
  intro _
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    BoundarylessManifold.isInteriorPoint
  obtain ⟨g, hg⟩ := hT.exists_Ad_mem_lieSubalgebraOfSubgroup (I := I) (e.symm (K (μ x)))
  have hKy : K (μ (g • x)) = e (Ad (I := I) g (e.symm (K (μ x)))) := by
    rw [h.apply_smul, hKG, leftInvariantDerivationLieEquivGroupLieAlgebra_Ad,
      LieEquiv.apply_symm_apply, adjointRepresentation_apply, tangentAd_apply]
  refine ⟨g, ?_⟩
  rw [hKy, d.range_groupLieAlgebraMap_subtype_eq_map]
  exact ⟨_, hg, by simp only [e, LinearEquiv.coe_toLinearMap, LieEquiv.coe_toLinearEquiv]⟩

variable [I'.Boundaryless] [I.Boundaryless] [CompactSpace G] [T2Space G] [T2Space M]
  [CompactSpace M]

/-- **Reduction to a maximal torus.** Under the hypotheses of
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.finite_image_mk_orbitRel_criticalPoints_momentNormSq`,
some finite set of covectors meets the coadjoint orbit of `μ x` for every critical point `x` of
`‖μ‖²`. -/
private theorem exists_finite_forall_exists_apply_smul_mem (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsNondegenerate)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hK : ∀ ν ν' : Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Dual ℝ (GroupLieAlgebra I G), ν ≠ 0 → 0 < ν (K ν))
    (hKG : ∀ (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)),
      K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν)) :
    ∃ S : Set (Dual ℝ (GroupLieAlgebra I G)), S.Finite ∧
      ∀ x ∈ criticalPoints I' (momentNormSq μ K), ∃ g : G, μ (g • x) ∈ S := by
  obtain ⟨T, hT⟩ := exists_isMaximalTorus (I := I) (G := G)
  -- Give `T` its closed-subgroup Lie group structure, with model its Lie algebra, and introduce
  -- the charts, the Lie group structure and the instances supplied by `IsTorus.elim`.
  refine hT.isTorus.elim (I := I) fun d ↦ ?_
  intro _ _ _ _ _ _ _
  let Φ := T.subtype.groupLieAlgebraMap 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) I
  obtain ⟨L, hLs, hLpos, hL⟩ := K.exists_symm_posDef_apply_comp_eq hK hKpos (Φ := Φ.toLinearMap)
    d.injective_groupLieAlgebraMap_subtype
  -- `T` acts on `M` through its inclusion, with moment map `μ_T = μ ∘ dι`.
  let _ : ContMDiffSMul 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) I' ∞ T M :=
    MulAction.contMDiffSMul_compHom (f := T.subtype) d.contMDiff_subtypeVal
  have hι : MDifferentiableAt 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule) I
      (Subtype.val : T → G) 1 :=
    d.contMDiff_subtypeVal.mdifferentiableAt (by simp)
  -- `g • x` for `g : T` is `(g : G) • x` by the definition of the action of a subgroup.
  have hGT : ∀ g : T, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul
        (I := 𝓘(ℝ, (lieSubalgebraOfSubgroup (I := I) T).toSubmodule)) g) σ = σ :=
    fun g ↦ hG g
  have hfin := IsMomentMap.finite_image_criticalPoints_momentNormSq_of_isNondegenerate (G := T)
    (h.comp_subtype hι).toIsMomentMap hσ hGT hLs hLpos
  refine ⟨{ν | K ν ∈ LinearMap.range Φ.toLinearMap} ∩ (· ∘ₗ Φ.toLinearMap) ⁻¹'
      ((fun y ↦ (μ y) ∘ₗ Φ.toLinearMap) '' criticalPoints I'
        (momentNormSq (fun y ↦ (μ y) ∘ₗ Φ.toLinearMap) L)),
    Set.Finite.of_finite_image ((hfin.subset (image_preimage_subset _ _)).subset
      (image_mono inter_subset_right))
      ((K.injOn_comp_setOf_apply_mem_range hKpos).mono inter_subset_left),
    fun x hx ↦ ?_⟩
  -- Conjugate `K (μ x)` into the Lie algebra of `T`.
  obtain ⟨g, η, hη⟩ := h.exists_smul_apply_mem_range hKG hT d x
  -- `g • x` is again critical, as `‖μ‖²` is invariant.
  have hy : g • x ∈ criticalPoints I' (momentNormSq μ K) :=
    (smul_mem_criticalPoints_iff (J := I) (n := ∞) (by simp) (h.momentNormSq_smul hKG g)).2 hx
  exact ⟨g, ⟨⟨η, hη⟩, g • x, h.toIsMomentMap.mem_criticalPoints_momentNormSq_comp_subtype hσ hK
    hι hLs hy hη (hL _ η hη.symm), rfl⟩⟩

/-- **Kirwan's finiteness theorem for a nonabelian moment map.** Let a compact Lie group `G` act
smoothly on a compact finite-dimensional manifold `M` without boundary, preserving a nondegenerate
two-form `σ`, with coadjoint-equivariant moment map `μ`, and let `K : 𝔤* → 𝔤` be symmetric, positive
definite and `Ad`-equivariant, such as the inverse of an `Ad`-invariant inner product. Then on the
critical set of `‖μ‖² = ⟨μ, K μ⟩` the moment map meets only finitely many coadjoint orbits. -/
theorem finite_image_mk_orbitRel_criticalPoints_momentNormSq (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsNondegenerate)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hK : ∀ ν ν' : Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Dual ℝ (GroupLieAlgebra I G), ν ≠ 0 → 0 < ν (K ν))
    (hKG : ∀ (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)),
      K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν)) :
    ((fun x ↦ Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (μ x)) ''
      criticalPoints I' (momentNormSq μ K)).Finite := by
  obtain ⟨S, hS, hxS⟩ := h.exists_finite_forall_exists_apply_smul_mem hσ hG hK hKpos hKG
  refine (hS.image (Quotient.mk _)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨g, hg⟩ := hxS x hx
  exact ⟨μ (g • x), hg,
    Quotient.sound ((Representation.orbitRel_apply _).2 ⟨g, (h.apply_smul g x).symm⟩)⟩

/-- **The norm square of a nonabelian moment map has finitely many critical values.** Under the
hypotheses of
`TauCeti.SmoothTwoForm.IsEquivariantMomentMap.finite_image_mk_orbitRel_criticalPoints_momentNormSq`,
the function `‖μ‖² = ⟨μ, K μ⟩` takes only finitely many values on its critical set. -/
theorem finite_image_momentNormSq_criticalPoints (h : σ.IsEquivariantMomentMap μ)
    (hσ : σ.IsNondegenerate)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hK : ∀ ν ν' : Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Dual ℝ (GroupLieAlgebra I G), ν ≠ 0 → 0 < ν (K ν))
    (hKG : ∀ (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)),
      K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν)) :
    (momentNormSq μ K '' criticalPoints I' (momentNormSq μ K)).Finite := by
  obtain ⟨S, hS, hxS⟩ := h.exists_finite_forall_exists_apply_smul_mem hσ hG hK hKpos hKG
  refine (hS.image fun ν ↦ ν (K ν)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨g, hg⟩ := hxS x hx
  refine ⟨μ (g • x), hg, ?_⟩
  dsimp only
  rw [← momentNormSq_apply, h.momentNormSq_smul hKG]

end SmoothTwoForm.IsEquivariantMomentMap

/-! ### Kirwan's index set in the closed Weyl chamber -/

namespace IsRootPlaneDecomposition

open Lie

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  [CompactSpace M] {σ : SmoothTwoForm I' M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G] [ConnectedSpace G] [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {μ : M → Dual ℝ (GroupLieAlgebra I G)}
  {K : Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] GroupLieAlgebra I G}
  {T : Subgroup G} [IsMulCommutative T] {B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)}
  {t : Submodule ℝ (GroupLieAlgebra I G)} {ι : Type*} [Finite ι] {α : ι → Dual ℝ t}
  {F : ι → Submodule ℝ (GroupLieAlgebra I G)} {J : (i : ι) → End ℝ (F i)}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **Kirwan's index set is finite.** Let a compact connected Lie group `G` act smoothly on a
compact finite-dimensional manifold without boundary, preserving a nondegenerate two-form, with
coadjoint-equivariant moment map `μ`, and let `K : 𝔤* → 𝔤` be symmetric, positive definite
and `Ad`-equivariant. Then the chamber map `μ₊ : M → t*₊` takes only finitely many values on the
critical set of `‖μ‖² = ⟨μ, K μ⟩`. -/
theorem finite_image_chamberMap_criticalPoints_momentNormSq
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    {X : t} (hX : ∀ i, α i X ≠ 0) (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsNondegenerate)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hK : ∀ ν ν' : Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
    (hKpos : ∀ ν : Dual ℝ (GroupLieAlgebra I G), ν ≠ 0 → 0 < ν (K ν))
    (hKG : ∀ (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)),
      K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν)) :
    (hD.chamberMap hT hB hsep hF ht hX μ '' criticalPoints I' (momentNormSq μ K)).Finite := by
  -- `μ₊` factors through the coadjoint orbit of `μ`, which takes finitely many values.
  refine ((h.finite_image_mk_orbitRel_criticalPoints_momentNormSq hσ hG hK hKpos hKG).image
    (Quotient.lift (hD.chamberMap hT hB hsep hF ht hX id) fun _ _ hνν' ↦
      (hD.chamberMap_eq_chamberMap_iff hT hB hsep hF ht hX (μ := id)).2 hνν')).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, ⟨x, hx, rfl⟩, ((hD.chamberMap_eq_iff hT hB hsep hF ht hX (μ := μ)).2
    (hD.orbitRel_chamberMap hT hB hsep hF ht hX (μ := id) (μ x))).symm⟩

/-- **Kirwan's index set consists of closest points.** Let a compact connected Lie group `G` act
smoothly on a compact finite-dimensional manifold without boundary, preserving a nondegenerate
two-form, with coadjoint-equivariant moment map `μ`. Let `B` be an `Ad`-invariant inner product on
`𝔤` and `K : 𝔤* → 𝔤` its inverse. If `x` is a critical point of `‖μ‖² = ⟨μ, K μ⟩`, then its chamber
value `μ₊ x` is a closest point to `0`, for `B`, of the convex hull of a set of points of `t` whose
covectors restrict on `t` to values of `μ` at fixed points of the maximal torus `T`. -/
theorem exists_subset_isMinOn_convexHull_chamberMap
    (hD : IsRootPlaneDecomposition B t α F J) (hT : IsMaximalTorus T)
    (hB : Representation.IsInvariantForm (adjointRepresentation ℝ I G) B)
    (hsep : B.SeparatingLeft) (hF : ∀ i, finrank ℝ (F i) = 2)
    (ht : t = (lieSubalgebraOfSubgroup (I := I) T).toSubmodule.map
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
        BoundarylessManifold.isInteriorPoint).toLinearEquiv.toLinearMap)
    {X : t} (hX : ∀ i, α i X ≠ 0) (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsNondegenerate)
    (hσT : ∀ g ∈ T, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hBs : B.IsSymm) (hpos : ∀ a, a ≠ 0 → 0 < B a a) (hBK : ∀ ν, B (K ν) = ν) {x : M}
    (hx : x ∈ criticalPoints I' (momentNormSq μ K)) :
    ∃ s : Set t,
      (∀ q ∈ s, ∃ z ∈ MulAction.fixedPoints T M, (μ z).domRestrict t = (B q).domRestrict t) ∧
      (hD.chamberMap hT hB hsep hF ht hX μ x : t) ∈ convexHull ℝ s ∧
      IsMinOn (fun q : t ↦ B q q) (convexHull ℝ s) (hD.chamberMap hT hB hsep hF ht hX μ x) := by
  -- `K` is `Ad`-equivariant, as `B` is `Ad`-invariant, so `‖μ‖²` is invariant.
  have hKG (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)) :
      K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν) := by
    refine hsep.injective ?_
    rw [hBK, adjointRepresentation_apply, ← coadjointRepresentation_apply_bilinForm hB, hBK]
  -- Some translate `g • x`, again critical, has value the covector of `μ₊ x ∈ t`.
  obtain ⟨g, hg⟩ := hD.exists_apply_smul_eq_chamberMap hT hB hsep hF ht hX h.apply_smul x
  exact h.toIsMomentMap.exists_subset_isMinOn_convexHull_of_apply_eq hσ hT.isTorus hσT hBs hpos hBK
    ht
    ((smul_mem_criticalPoints_iff (J := I) (n := ∞) (by simp) (h.momentNormSq_smul hKG g)).2 hx)
    hg

end IsRootPlaneDecomposition

end TauCeti
