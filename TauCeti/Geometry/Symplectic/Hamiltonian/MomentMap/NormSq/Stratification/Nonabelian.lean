/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.GradientFlow.StableSet
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.NormSq.Lojasiewicz
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Invariant
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Basic

/-!
# The norm-square stratification of a nonabelian moment map

Let a compact Lie group `G`, not necessarily commutative or connected, act smoothly on a compact
finite-dimensional symplectic manifold `(M, σ)` without boundary, preserving `σ`, with a
coadjoint-equivariant moment map `μ : M → 𝔤*` (`TauCeti.SmoothTwoForm.IsEquivariantMomentMap`).
Let `K : 𝔤* → 𝔤` be symmetric, positive definite and `Ad`-equivariant, such as the inverse of an
`Ad`-invariant inner product on `𝔤`, put `f = ‖μ‖² = ⟨μ, K μ⟩` (`TauCeti.momentNormSq`), and equip
`M` with a `C¹` Riemannian metric. This file assembles **Kirwan's stratification** of `M` by the
negative gradient flow of `f`, extending the torus case
`TauCeti.SmoothTwoForm.IsMomentMap.existsUnique_mem_negGradientStableSet` and its companions.

Since `μ` is only equivariant, the strata are indexed by coadjoint orbits rather than by values of
`μ`. For an orbit `O ∈ 𝔤* / Ad* G` (the quotient by `Representation.orbitRel` of the coadjoint
representation) the critical set of index `O` is

`C_O = {x ∈ Crit f | μ x ∈ O}`,

and its stratum `S_O` is its stable set for the negative gradient flow of `f`
(`TauCeti.negGradientStableSet`), the set of points whose trajectory converges into `C_O`. The
orbits meeting `μ(Crit f)` form a finite set, Kirwan's index set
(`finite_image_mk_orbitRel_criticalPoints_momentNormSq`). Unqualified names below are in the
namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `f` is constant on each `C_O`: points whose moment values lie in one coadjoint orbit have the
  same norm square (`momentNormSq_eq_of_orbitRel_mk_eq`). Each `C_O` is compact
  (`isCompact_preimage_orbitRel_mk_inter_criticalPoints`), being the image of
  `G × (μ⁻¹(ν) ∩ Crit f)` under the action for any `ν ∈ O`.
* The strata partition `M`: every point lies in exactly one stratum
  (`existsUnique_mem_negGradientStableSet`), and the strata indexed by orbits meeting
  `μ(Crit f)` cover `M` (`biUnion_negGradientStableSet_eq_univ`), since every trajectory
  converges to a critical point (`exists_tendsto_maximalIntegralCurve_neg_mgradient`).
* The closure of the stratum of the orbit of `μ p` lies in the union of the strata of the orbits of
  `μ q` for critical points `q` with `f p ≤ f q` (`closure_negGradientStableSet_subset`). Indeed
  `f` decreases along trajectories, so it stays at least `f p` along trajectories starting in the
  stratum, and by continuity of the flow also along those starting in its closure
  (`TauCeti.le_apply_of_mapClusterPt_of_mem_closure_negGradientStableSet`).
* Consequently, for every `c`, the union of the strata whose critical value is at most `c` is open
  (`isOpen_biUnion_negGradientStableSet`): its complement is a finite union of strata, closed under
  taking closures. For `c = 0` this is the **openness of the semistable set**, the stable set of
  the zero level `μ⁻¹(0)` (`isOpen_negGradientStableSet_preimage_zero`).
* For a Riemannian metric preserved by `G`, every stratum is `G`-invariant
  (`smul_mem_negGradientStableSet_iff`): `G` acts by isometries preserving `f` and each `C_O`, so
  it carries trajectories to trajectories.

Each stratum strong deformation retracts onto its critical set, by
`exists_strong_deformation_retraction_negGradientStableSet` applied to the compact set `C_O`, on
which `f` is constant.

## Main results

All in the namespace `TauCeti.SmoothTwoForm.IsEquivariantMomentMap`.

* `isCompact_preimage_orbitRel_mk_inter_criticalPoints`: the critical set of an orbit is compact.
* `existsUnique_mem_negGradientStableSet`, `biUnion_negGradientStableSet_eq_univ`: the strata
  partition `M`.
* `closure_negGradientStableSet_subset`: the closure of a stratum lies in the union of the strata
  of no smaller critical value.
* `isOpen_biUnion_negGradientStableSet`: the union of the strata of critical value at most `c` is
  open.
* `isOpen_negGradientStableSet_preimage_zero`: the semistable stratum is open.
* `smul_mem_negGradientStableSet_iff`: for an invariant metric, the strata are `G`-invariant.

## References

* F. C. Kirwan, *Cohomology of Quotients in Symplectic and Algebraic Geometry*, Mathematical
  Notes 31, Princeton University Press, 1984, Sections 3–5 and 10 (the indexing set, the strata
  `S_β` and their closures, and the nonabelian case).
* E. Lerman, *Gradient flow of the norm squared of a moment map*, Enseign. Math. (2) 51 (2005),
  117–127, arXiv:math/0410568 (convergence of the gradient flow and the strata as stable sets).
-/

public section

open Bundle Filter Function Set Module Topology TauCeti.Manifold
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsEquivariantMomentMap

open Lie

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  {σ : SmoothTwoForm I' M}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [MulAction G M] [ContMDiffSMul I I' ∞ G M]
  {μ : M → Dual ℝ (GroupLieAlgebra I G)}
  {K : Dual ℝ (GroupLieAlgebra I G) →ₗ[ℝ] GroupLieAlgebra I G}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### The critical set of a coadjoint orbit -/

/-- **The critical set of a coadjoint orbit is compact.** For a compact group acting on a compact
manifold with coadjoint-equivariant moment map `μ` and an `Ad`-equivariant `K : 𝔤* → 𝔤`, the set
of critical points of `‖μ‖² = ⟨μ, K μ⟩` at which `μ` takes values in a given coadjoint orbit is
compact. -/
theorem isCompact_preimage_orbitRel_mk_inter_criticalPoints [CompactSpace G] [CompactSpace M]
    (h : σ.IsEquivariantMomentMap μ)
    (hKG : ∀ (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)),
      K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν))
    (O : Quotient (coadjointRepresentation ℝ I G).orbitRel) :
    IsCompact ((fun x ↦ Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (μ x)) ⁻¹' {O} ∩
      criticalPoints I' (momentNormSq μ K)) := by
  induction O using Quotient.inductionOn with | h ν => ?_
  have hcrit : ∀ (g : G) (x : M), g • x ∈ criticalPoints I' (momentNormSq μ K) ↔
      x ∈ criticalPoints I' (momentNormSq μ K) := fun g _ ↦
    smul_mem_criticalPoints_iff (J := I) (n := ∞) (by simp) (h.momentNormSq_smul hKG g)
  -- The critical set of the orbit of `ν` is `G` applied to the critical points of the level `ν`.
  have hset : (fun x ↦ Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (μ x)) ⁻¹'
      {Quotient.mk _ ν} ∩ criticalPoints I' (momentNormSq μ K) =
      (fun p : G × M ↦ p.1 • p.2) ''
        (univ ×ˢ (μ ⁻¹' {ν} ∩ criticalPoints I' (momentNormSq μ K))) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_image, mem_prod, mem_univ,
      true_and, Prod.exists]
    constructor
    · rintro ⟨hx, hxc⟩
      obtain ⟨g, hg⟩ := (coadjointRepresentation ℝ I G).orbitRel_mk_eq_mk_iff.1 hx
      refine ⟨g, g⁻¹ • x, ⟨?_, (hcrit g⁻¹ x).2 hxc⟩, smul_inv_smul g x⟩
      rw [h.apply_smul, ← hg, Representation.inv_self_apply]
    · rintro ⟨g, y, ⟨hy, hyc⟩, rfl⟩
      exact ⟨by rw [h.apply_smul, hy, Representation.orbitRel_mk_apply], (hcrit g y).2 hyc⟩
  rw [hset]
  refine (isCompact_univ.prod ?_).image
    (ContMDiffSMul.contMDiff_smul (I := I) (I' := I') (n := ∞)).continuous
  exact ((h.toIsMomentMap.isClosed_preimage_singleton ν).inter
    (isClosed_criticalPoints ((h.toIsMomentMap.contMDiff_momentNormSq (K := K)).of_le
      (by simp)))).isCompact

/-! ### Invariance of the strata -/

/-- **The strata are invariant.** Let `μ` be a coadjoint-equivariant moment
map, let `K : 𝔤* → 𝔤` be `Ad`-equivariant, and let the Riemannian metric be preserved by `G`.
Then every stratum of `f = ‖μ‖²`, the stable set of the critical points of `f` at which `μ` lies in
a coadjoint orbit `O`, is `G`-invariant: `g • x` lies in it exactly when `x` does. -/
theorem smul_mem_negGradientStableSet_iff [I'.Boundaryless] [T2Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
    [IsContMDiffRiemannianBundle I' 1 E' (fun x : M ↦ TangentSpace I' x)]
    (h : σ.IsEquivariantMomentMap μ) (hKG : ∀ (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)),
      K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν))
    (hinv : ∀ (g : G) (x : M) (v w : TangentSpace I' x),
      inner ℝ (mfderiv I' I' (g • ·) x v) (mfderiv I' I' (g • ·) x w) = inner ℝ v w)
    (O : Quotient (coadjointRepresentation ℝ I G).orbitRel) (g : G) {x : M} :
    g • x ∈ negGradientStableSet I' (momentNormSq μ K)
        ((fun y ↦ Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (μ y)) ⁻¹' {O} ∩
          criticalPoints I' (momentNormSq μ K)) ↔
      x ∈ negGradientStableSet I' (momentNormSq μ K)
        ((fun y ↦ Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (μ y)) ⁻¹' {O} ∩
          criticalPoints I' (momentNormSq μ K)) := by
  have : ContMDiffConstSMul I' ∞ G M := ContMDiffSMul.contMDiffConstSMul I
  set Φ := RiemannianIsometry.constSMul g (hinv g)
  -- `g` preserves `f`, hence its critical set, and the coadjoint orbit of `μ`.
  have hf : momentNormSq μ K ∘ Φ = momentNormSq μ K := by
    ext y
    simp only [Φ, comp_apply, RiemannianIsometry.coe_constSMul, h.momentNormSq_smul hKG]
  have hC : Φ ⁻¹' ((fun y ↦ Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (μ y)) ⁻¹' {O} ∩
      criticalPoints I' (momentNormSq μ K)) =
      (fun y ↦ Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (μ y)) ⁻¹' {O} ∩
        criticalPoints I' (momentNormSq μ K) := by
    ext y
    simp only [mem_preimage, mem_inter_iff, mem_singleton_iff, Φ,
      RiemannianIsometry.coe_constSMul, h.apply_smul, Representation.orbitRel_mk_apply,
      smul_mem_criticalPoints_iff (J := I) (n := ∞) (by simp) (h.momentNormSq_smul hKG g)]
  have hS := negGradientStableSet_comp_riemannianIsometry Φ
    ((h.toIsMomentMap.contMDiff_momentNormSq (K := K)).of_le (by simp))
    ((fun y ↦ Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (μ y)) ⁻¹' {O} ∩
      criticalPoints I' (momentNormSq μ K))
  rw [hf, hC, Set.ext_iff] at hS
  rw [hS x, mem_preimage, RiemannianIsometry.coe_constSMul]

/-! ### The strata -/

variable [I'.Boundaryless] [T2Space M] [CompactSpace G] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I' x)]
  [IsContMDiffRiemannianBundle I' 1 E' (fun x : M ↦ TangentSpace I' x)]

variable (h : σ.IsEquivariantMomentMap μ) (hσ : σ.IsSymplectic)
  (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
    (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
  (hK : ∀ ν ν' : Dual ℝ (GroupLieAlgebra I G), ν (K ν') = ν' (K ν))
  (hKpos : ∀ ν : Dual ℝ (GroupLieAlgebra I G), ν ≠ 0 → 0 < ν (K ν))
  (hKG : ∀ (g : G) (ν : Dual ℝ (GroupLieAlgebra I G)),
    K (coadjointRepresentation ℝ I G g ν) = adjointRepresentation ℝ I G g (K ν))
include h hσ hG hK hKpos hKG

/-- **Every point lies in the stratum of the limit of its trajectory.** In the setting of
`exists_tendsto_maximalIntegralCurve_neg_mgradient`, the trajectory of `-grad f` through `x`, for
`f = ‖μ‖²`, converges to a critical point `p` of `f`, and `x` lies in the stratum of the coadjoint
orbit of `μ p`: the stable set of the critical points of `f` at which `μ` lies in that orbit. -/
theorem exists_mem_criticalPoints_mem_negGradientStableSet (x : M) :
    ∃ p ∈ criticalPoints I' (momentNormSq μ K),
      x ∈ negGradientStableSet I' (momentNormSq μ K)
        ((fun y ↦ Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (μ y)) ⁻¹'
          {Quotient.mk _ (μ p)} ∩ criticalPoints I' (momentNormSq μ K)) ∧
      Tendsto (maximalIntegralCurve (-mgradient I' (momentNormSq μ K)) x) atTop (𝓝 p) := by
  obtain ⟨p, hp, hxp⟩ := h.exists_tendsto_maximalIntegralCurve_neg_mgradient hσ hG hK hKpos hKG x
  exact ⟨p, hp, mem_negGradientStableSet_of_tendsto ⟨rfl, hp⟩ hp hxp, hxp⟩

/-- **The strata of the norm square of a nonabelian moment map partition the manifold.** In the
setting of `exists_tendsto_maximalIntegralCurve_neg_mgradient`, every point lies in the stratum of
exactly one coadjoint orbit `O`: the stable set, for the negative gradient flow of `f = ‖μ‖²`, of
the critical points of `f` at which `μ` lies in `O`. -/
theorem existsUnique_mem_negGradientStableSet (x : M) :
    ∃! O : Quotient (coadjointRepresentation ℝ I G).orbitRel,
      x ∈ negGradientStableSet I' (momentNormSq μ K)
        ((fun y ↦ Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (μ y)) ⁻¹' {O} ∩
          criticalPoints I' (momentNormSq μ K)) := by
  obtain ⟨p, -, hx, -⟩ := h.exists_mem_criticalPoints_mem_negGradientStableSet hσ hG hK hKpos hKG x
  refine ⟨_, hx, fun O hO ↦ ?_⟩
  by_contra hne
  refine Set.disjoint_left.1 (disjoint_negGradientStableSet ?_) hO hx
  exact Set.disjoint_left.2 fun y hy hy' ↦ hne (hy.1.symm.trans hy'.1)

/-- **The strata of the norm square of a nonabelian moment map cover the manifold.** In the
setting of `exists_tendsto_maximalIntegralCurve_neg_mgradient`, the strata whose index is the
coadjoint orbit of a value of `μ` at a critical point of `f = ‖μ‖²` cover `M`. These orbits form a
finite set (`finite_image_mk_orbitRel_criticalPoints_momentNormSq`). -/
theorem biUnion_negGradientStableSet_eq_univ :
    ⋃ O ∈ (fun y ↦ Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (μ y)) ''
        criticalPoints I' (momentNormSq μ K),
      negGradientStableSet I' (momentNormSq μ K)
        ((fun y ↦ Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (μ y)) ⁻¹' {O} ∩
          criticalPoints I' (momentNormSq μ K)) = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨p, hp, hx, -⟩ := h.exists_mem_criticalPoints_mem_negGradientStableSet hσ hG hK hKpos hKG x
  exact mem_biUnion (mem_image_of_mem _ hp) hx

/-- **The closure of a stratum of the norm square of a nonabelian moment map.** In the setting of
`exists_tendsto_maximalIntegralCurve_neg_mgradient`, the closure of the stratum of the coadjoint
orbit of `μ p` lies in the union of the strata of the orbits of `μ q` for the critical points `q`
of `f = ‖μ‖²` with `f p ≤ f q`. -/
theorem closure_negGradientStableSet_subset (p : M) :
    closure (negGradientStableSet I' (momentNormSq μ K)
        ((fun y ↦ Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (μ y)) ⁻¹'
          {Quotient.mk _ (μ p)} ∩ criticalPoints I' (momentNormSq μ K))) ⊆
      ⋃ q ∈ criticalPoints I' (momentNormSq μ K),
        ⋃ (_ : momentNormSq μ K p ≤ momentNormSq μ K q),
          negGradientStableSet I' (momentNormSq μ K)
            ((fun y ↦ Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (μ y)) ⁻¹'
              {Quotient.mk _ (μ q)} ∩ criticalPoints I' (momentNormSq μ K)) := by
  intro x hx
  obtain ⟨q, hq, hxS, hxq⟩ :=
    h.exists_mem_criticalPoints_mem_negGradientStableSet hσ hG hK hKpos hKG x
  have hxI := Ici_subset_maximalIntegralCurveInterval_neg_mgradient_of_tendsto hq hxq
  -- Along the trajectory through `x`, `f` stays at least its value `f p` on the orbit of `μ p`.
  have hle : momentNormSq μ K p ≤ momentNormSq μ K q :=
    le_apply_of_mapClusterPt_of_mem_closure_negGradientStableSet
      ((h.toIsMomentMap.contMDiff_momentNormSq (K := K)).of_le (by simp))
      (fun y hy ↦ by exact (h.momentNormSq_eq_of_orbitRel_mk_eq hKG hy.1).ge) hx hxI
      hxq.mapClusterPt
  exact mem_biUnion hq (mem_iUnion.2 ⟨hle, hxS⟩)

/-- **The union of the strata of bounded critical value is open.** In the setting of
`exists_tendsto_maximalIntegralCurve_neg_mgradient`, for every `c`, the union of the strata of the
coadjoint orbits of `μ p` for the critical points `p` of `f = ‖μ‖²` with `f p ≤ c` is open: its
complement is the finite union of the strata of critical value greater than `c`, which contains
the closures of these strata (`closure_negGradientStableSet_subset`). -/
theorem isOpen_biUnion_negGradientStableSet [I.Boundaryless] (c : ℝ) :
    IsOpen (⋃ p ∈ criticalPoints I' (momentNormSq μ K), ⋃ (_ : momentNormSq μ K p ≤ c),
      negGradientStableSet I' (momentNormSq μ K)
        ((fun y ↦ Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (μ y)) ⁻¹'
          {Quotient.mk _ (μ p)} ∩ criticalPoints I' (momentNormSq μ K))) := by
  have : T2Space G := I.t2Space_of_lieGroup ∞
  set q : M → Quotient (coadjointRepresentation ℝ I G).orbitRel := fun y ↦ Quotient.mk _ (μ y)
  set S : Quotient (coadjointRepresentation ℝ I G).orbitRel → Set M := fun O ↦
    negGradientStableSet I' (momentNormSq μ K) (q ⁻¹' {O} ∩ criticalPoints I' (momentNormSq μ K))
  set A := {p ∈ criticalPoints I' (momentNormSq μ K) | c < momentNormSq μ K p}
  -- The complement of the union is the union of the strata of critical value greater than `c`.
  have hcompl : (⋃ p ∈ criticalPoints I' (momentNormSq μ K), ⋃ (_ : momentNormSq μ K p ≤ c),
      S (q p))ᶜ = ⋃ O ∈ q '' A, S O := by
    ext x
    obtain ⟨p₀, hp₀, hx₀, -⟩ :=
      h.exists_mem_criticalPoints_mem_negGradientStableSet hσ hG hK hKpos hKG x
    obtain ⟨O₀, -, huniq⟩ := h.existsUnique_mem_negGradientStableSet hσ hG hK hKpos hKG x
    simp only [biUnion_image, mem_compl_iff, mem_iUnion, exists_prop, mem_sep_iff, not_exists,
      not_and, A]
    refine ⟨fun hx ↦ ⟨p₀, ⟨hp₀, lt_of_not_ge fun hle ↦ hx p₀ hp₀ hle hx₀⟩, hx₀⟩, ?_⟩
    rintro ⟨p, ⟨-, hp⟩, hx⟩ p' - hp' hx'
    -- Both strata contain `x`, so their orbits agree, and so do their critical values.
    have hpp' := (huniq _ hx).trans (huniq _ hx').symm
    exact hp.not_ge ((h.momentNormSq_eq_of_orbitRel_mk_eq hKG hpp').trans_le hp')
  rw [← isClosed_compl_iff, hcompl, ← closure_subset_iff_isClosed,
    ((h.finite_image_mk_orbitRel_criticalPoints_momentNormSq hσ.isNondegenerate hG hK hKpos
      hKG).subset (image_mono (sep_subset _ _))).closure_biUnion, biUnion_image]
  refine iUnion₂_subset fun p hp ↦
    (h.closure_negGradientStableSet_subset hσ hG hK hKpos hKG p).trans ?_
  rw [biUnion_image]
  exact iUnion₂_subset fun p' hp' ↦ iUnion_subset fun hle ↦
    subset_biUnion_of_mem (u := fun p ↦ S (q p)) ⟨hp', hp.2.trans_le hle⟩

/-- **The semistable stratum is open.** In the setting of
`exists_tendsto_maximalIntegralCurve_neg_mgradient`, the set of points whose trajectory of
`-grad f`, for `f = ‖μ‖²`, converges into the zero level `μ⁻¹(0)` is open. -/
theorem isOpen_negGradientStableSet_preimage_zero [I.Boundaryless] :
    IsOpen (negGradientStableSet I' (momentNormSq μ K) (μ ⁻¹' {0})) := by
  -- The zero level is a coadjoint orbit's critical set: its points are minima of `f ≥ 0`.
  have hzero : (fun y ↦ Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (μ y)) ⁻¹'
      {Quotient.mk _ 0} ∩ criticalPoints I' (momentNormSq μ K) = μ ⁻¹' {0} := by
    have hmk : ∀ y, Quotient.mk (coadjointRepresentation ℝ I G).orbitRel (μ y) =
        Quotient.mk _ 0 ↔ μ y = 0 := fun y ↦ by
      simp [Representation.orbitRel_mk_eq_mk_iff, eq_comm]
    refine Subset.antisymm (fun y hy ↦ (hmk y).1 hy.1) fun y hy ↦ ⟨(hmk y).2 hy, ?_⟩
    refine IsMinOn.mem_criticalPoints (isMinOn_univ_iff.2 fun z ↦ ?_)
      BoundarylessManifold.isInteriorPoint
    rw [momentNormSq_apply, momentNormSq_apply, mem_singleton_iff.1 (mem_preimage.1 hy),
      LinearMap.zero_apply]
    by_cases hz : μ z = 0
    · simp [hz]
    · exact (hKpos _ hz).le
  convert h.isOpen_biUnion_negGradientStableSet hσ hG hK hKpos hKG 0 using 1
  ext x
  simp only [mem_iUnion, exists_prop]
  constructor
  · intro hx
    obtain ⟨-, p, hp, -⟩ := mem_negGradientStableSet.1 hx
    have hp0 : μ p = 0 := mem_singleton_iff.1 (mem_preimage.1 hp)
    rw [← hzero] at hp
    refine ⟨p, hp.2, by simp [hp0], ?_⟩
    rwa [hp0, hzero]
  · rintro ⟨p, -, hp, hx⟩
    have hp0 : μ p = 0 := by
      by_contra hne
      exact (hKpos _ hne).not_ge (by simpa using hp)
    rwa [hp0, hzero] at hx

end TauCeti.SmoothTwoForm.IsEquivariantMomentMap
