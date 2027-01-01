/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorField.Prod
public import TauCeti.Geometry.Symplectic.Liouville.RelativeSkeleton
public import TauCeti.Geometry.Symplectic.Manifold.Prod
import TauCeti.Geometry.Manifold.Flow.NormedSpace
import TauCeti.Geometry.Manifold.Flow.Prod
import TauCeti.Geometry.Manifold.IntegralCurve.Prod
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Symplectic.Liouville.SlopeHamiltonian

/-!
# Products of Liouville manifolds

Let `(M, ω = dα)` and `(N, τ = dβ)` be Liouville manifolds, the completions of compact Liouville
domains `W ⊆ M` and `V ⊆ N` (`TauCeti.IsLiouvilleCompletion`), with Liouville fields `X` and `Y`.
Then `M × N`, with the product form `ω ⊕ τ = pr₁*ω + pr₂*τ` and its primitive `pr₁*α + pr₂*β`, is
a Liouville manifold (`TauCeti.IsLiouvilleCompletion.exists_prod`). Its Liouville field is the
product field `(X, Y)` (`TauCeti.SmoothTwoForm.interior_prodVectorField_prod_of_interior_eq`), whose
flow is the product of the Liouville flows, and its skeleton is the product of the skeleta
(`TauCeti.liouvilleSkeleton_prodVectorField`).

The product `W × V` of the two domains is not a Liouville domain in the sense of
`TauCeti.IsLiouvilleDomain` when both have nonempty boundary: it has corners along `∂W × ∂V`. To
round them, take a smooth function `f ≥ 0` on `M` with compact sublevel sets that vanishes on `W`
and that the Liouville field `X` increases wherever `f` is positive, and a function `g` of the same
kind on `N`; suitable functions of the radial coordinates serve
(`TauCeti.IsLiouvilleCompletion.exists_contMDiff_isCompact_setOf_le`). Then `(X, Y)` increases
`f(x) + g(y)` wherever it is positive, so for every `c > 0` the sublevel set `{f(x) + g(y) ≤ c}` is
a Liouville domain with completion `M × N` (`TauCeti.IsLiouvilleCompletion.prod_setOf_add_le`). The
domain obtained in `TauCeti.IsLiouvilleCompletion.exists_prod` contains `W × V` in its interior.

The skeleton formula holds for arbitrary `C¹` vector fields, complete or not, on Hausdorff
boundaryless manifolds modelled on complete spaces, since a trajectory that stays in a compact set
is defined for all forward time. For the product with a symplectic
vector space, whose Liouville field `y / 2` has the origin as its skeleton, it says that the
skeleton of the stabilization of `M` is `𝔠 × {0}`, where `𝔠` is the skeleton of `M`
(`TauCeti.liouvilleSkeleton_prodVectorField_dilation`).

The stop of a product of stopped Liouville manifolds is the ideal boundary of the product of the
two relative skeleta, represented here by the trace of that product on the frontier of a Liouville
domain of `M × N`. The relative skeleton of this stop is the product of the relative skeleta.

## Main results

* `TauCeti.IsLiouvilleCompletion.prod_setOf_add_le`: a sublevel set `{f(x) + g(y) ≤ c}`, `c > 0`,
  of the sum of two such functions is a Liouville domain whose completion is `M × N`.
* `TauCeti.IsLiouvilleCompletion.exists_prod`: the product of two completions is the completion of
  a Liouville domain containing the product of the two domains in its interior.
* `TauCeti.liouvilleSkeleton_prodVectorField`: the skeleton of a product is the product of the
  skeleta.
* `TauCeti.IsLiouvilleCompletion.relativeLiouvilleSkeleton_prodVectorField_prod_inter_frontier`:
  the relative skeleton of the product stop is the product of the relative skeleta.

## References

* S. Ganatra, J. Pardon, V. Shende, *Covariantly functorial wrapped Floer theory on Liouville
  sectors*, Publ. Math. IHÉS 131 (2020), Section 2.
* S. Ganatra, J. Pardon, V. Shende, *Sectorial descent for wrapped Fukaya categories*, J. Amer.
  Math. Soc. 37 (2024), 499–635, §1.2, (1.5) (product stops).
* A. Oancea, *The Künneth formula in Floer homology for manifolds with restricted contact type
  boundary*, Math. Ann. 334 (2006), 65–89 (products of completions).
-/

public section

open Set
open scoped Manifold

namespace TauCeti

variable {E H M F H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace N] [ChartedSpace H' N]
  {X : (x : M) → TangentSpace I x} {Y : (y : N) → TangentSpace J y}

/-! ### The skeleton of a product field -/

section Skeleton

variable [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] [CompleteSpace E]

/-- **The skeleton of a product is the product of the skeleta.** For `C¹` vector fields `X` and `Y`
on Hausdorff boundaryless manifolds modelled on complete spaces, the forward trajectory of the
product field through `(x, y)` stays in a compact set exactly when those of `X` through `x` and of
`Y` through `y` do. The fields need not be complete. -/
theorem liouvilleSkeleton_prodVectorField [T2Space N] [IsManifold J 1 N] [BoundarylessManifold J N]
    [CompleteSpace F] (hX : ContMDiff I I.tangent 1 (T% X)) (hY : ContMDiff J J.tangent 1 (T% Y)) :
    liouvilleSkeleton (Manifold.prodVectorField X Y) =
      liouvilleSkeleton X ×ˢ liouvilleSkeleton Y := by
  ext ⟨x, y⟩
  -- Where the trajectory of the product field is defined, it is the pair of the trajectories.
  have hflow {t : ℝ} (ht : (t, (x, y)) ∈ flowDomain (Manifold.prodVectorField X Y)) :
      flowOf (Manifold.prodVectorField X Y) t (x, y) = (flowOf X t x, flowOf Y t y) := by
    simpa only [flowOf_apply] using
      Manifold.maximalIntegralCurve_prodVectorField hX hY (mem_flowDomain.1 ht)
  constructor
  · intro hp
    have hdom {t : ℝ} (ht : 0 ≤ t) :=
      mem_flowDomain_of_mem_liouvilleSkeleton (Manifold.contMDiff_prodVectorField hX hY) hp ht
    obtain ⟨K, hK, hpK⟩ := mem_liouvilleSkeleton.1 hp
    exact ⟨mem_liouvilleSkeleton.2 ⟨Prod.fst '' K, hK.image continuous_fst, fun t ht ↦
        ⟨_, hpK t ht, by rw [hflow (hdom ht)]⟩⟩,
      mem_liouvilleSkeleton.2 ⟨Prod.snd '' K, hK.image continuous_snd, fun t ht ↦
        ⟨_, hpK t ht, by rw [hflow (hdom ht)]⟩⟩⟩
  · rintro ⟨hx, hy⟩
    obtain ⟨K, hK, hxK⟩ := mem_liouvilleSkeleton.1 hx
    obtain ⟨L, hL, hyL⟩ := mem_liouvilleSkeleton.1 hy
    refine mem_liouvilleSkeleton.2 ⟨K ×ˢ L, hK.prod hL, fun t ht ↦ ?_⟩
    rw [hflow]
    · exact ⟨hxK t ht, hyL t ht⟩
    · rw [mem_flowDomain, Manifold.maximalIntegralCurveInterval_prodVectorField]
      exact ⟨mem_flowDomain.1 (mem_flowDomain_of_mem_liouvilleSkeleton hX hx ht),
        mem_flowDomain.1 (mem_flowDomain_of_mem_liouvilleSkeleton hY hy ht)⟩

/-- **The skeleton of a stabilization.** The skeleton of the product of a `C¹` vector field `X`
with the dilation field `y ↦ c • y`, `c > 0`, of a Banach space is the product of the skeleton of
`X` with the origin. For `c = 1 / 2` the second factor is the Liouville field of the radial
primitive of a symplectic vector space. -/
theorem liouvilleSkeleton_prodVectorField_dilation [CompleteSpace F]
    (hX : ContMDiff I I.tangent 1 (T% X)) {c : ℝ} (hc : 0 < c) :
    liouvilleSkeleton (Manifold.prodVectorField (J := 𝓘(ℝ, F)) X fun y : F ↦ c • y) =
      liouvilleSkeleton X ×ˢ {0} :=
  (liouvilleSkeleton_prodVectorField hX (contMDiff_dilation c 1)).trans
    (congrArg _ (liouvilleSkeleton_dilation hc))

end Skeleton

/-! ### The product of two completions -/

variable [IsManifold I (⊤ : ℕ∞) M] [IsManifold J (⊤ : ℕ∞) N]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {τ : SmoothTwoForm J N}
  {β : SmoothForm J N ℝ 1}

namespace IsLiouvilleCompletion

variable [T2Space M] [I.Boundaryless] [T2Space N] [J.Boundaryless] {W : Set M} {V : Set N}

/-- **Rounding the corners of a product of Liouville domains.** Let `M` and `N` be completions of
the Liouville domains `W` and `V`, with Liouville fields `X` and `Y`. Let `f ≥ 0` be a smooth
function on `M` that vanishes on `W` and that `X` increases wherever `f` is positive, and let `g` be
such a function on `N`, for `V` and `Y`. If `c > 0` and the sets `{f ≤ c}` and `{g ≤ c}` are
compact, then `{f(x) + g(y) ≤ c}` is a Liouville domain for the product form with the primitive
`pr₁*α + pr₂*β`, and `M × N` is its completion. -/
theorem prod_setOf_add_le (h : IsLiouvilleCompletion ω α W) (h' : IsLiouvilleCompletion τ β V)
    (hX : RoughForm.interior X ω.val = α.val) (hY : RoughForm.interior Y τ.val = β.val)
    {f : M → ℝ} {g : N → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ContMDiff I 𝓘(ℝ) (⊤ : ℕ∞) f) (hf₀ : ∀ x, 0 ≤ f x) (hfc : IsCompact {x | f x ≤ c})
    (hfW : ∀ x ∈ W, f x = 0) (hfX : ∀ x, 0 < f x → 0 < mvfderiv I f x (X x))
    (hg : ContMDiff J 𝓘(ℝ) (⊤ : ℕ∞) g) (hg₀ : ∀ y, 0 ≤ g y) (hgc : IsCompact {y | g y ≤ c})
    (hgV : ∀ y ∈ V, g y = 0) (hgY : ∀ y, 0 < g y → 0 < mvfderiv J g y (Y y)) :
    IsLiouvilleCompletion (ω.prod τ) (SmoothForm.mpullback Prod.fst contMDiff_fst α +
        SmoothForm.mpullback Prod.snd contMDiff_snd β) {p | f p.1 + g p.2 ≤ c} := by
  have hadd : (fun p : M × N ↦ f p.1 + g p.2) = f ∘ Prod.fst + g ∘ Prod.snd := by
    ext
    simp
  have hfg : ContMDiff (I.prod J) 𝓘(ℝ) (⊤ : ℕ∞) fun p : M × N ↦ f p.1 + g p.2 :=
    hadd ▸ (hf.comp contMDiff_fst).add (hg.comp contMDiff_snd)
  have hXY := SmoothTwoForm.interior_prodVectorField_prod_of_interior_eq hX hY
  have hXs := h.contMDiff_of_interior_eq hX
  have hYs := h'.contMDiff_of_interior_eq hY
  have hXc := h.isCompleteVectorField hX
  have hYc := h'.isCompleteVectorField hY
  exact
  { isNondegenerate := h.isNondegenerate.prod h'.isNondegenerate
    mextDeriv_eq := SmoothTwoForm.mextDeriv_mpullback_fst_add_mpullback_snd h.mextDeriv_eq
      h'.mextDeriv_eq
    -- Both summands are nonnegative, so each is at most `c` where the sum is.
    isCompact := (hfc.prod hgc).of_isClosed_subset (isClosed_le hfg.continuous continuous_const)
      fun p hp ↦
        ⟨(le_add_of_nonneg_right (hg₀ p.2)).trans hp, (le_add_of_nonneg_left (hf₀ p.1)).trans hp⟩
    subset_interior := by simp [ModelWithCorners.interior_eq_univ]
    exists_liouville_outward := by
      refine ⟨_, Manifold.contMDiff_prodVectorField hXs hYs, hXY, _, c, hfg.continuous, rfl,
        fun p hp ↦ ⟨hfg.contMDiffAt, ?_⟩⟩
      rw [hadd, mvfderiv_comp_fst_add_comp_snd_apply (hf.mdifferentiable (by simp) _)
        (hg.mdifferentiable (by simp) _), Manifold.prodVectorField_fst,
        Manifold.prodVectorField_snd]
      -- On the level `c > 0` one of the summands is positive. The other is positive too, or it is
      -- at its minimum `0`, where its derivative vanishes.
      have hsum : 0 < f p.1 + g p.2 := hc.trans_eq (Eq.symm hp)
      rcases (hf₀ p.1).eq_or_lt with hfp | hfp <;> rcases (hg₀ p.2).eq_or_lt with hgp | hgp
      · simp [← hfp, ← hgp] at hsum
      · rw [mvfderiv_eq_zero_iff.2 (mfderiv_eq_zero_of_nonneg_of_eq_zero hf₀ hfp.symm
          BoundarylessManifold.isInteriorPoint)]
        simpa using hgY _ hgp
      · rw [mvfderiv_eq_zero_iff.2 (mfderiv_eq_zero_of_nonneg_of_eq_zero hg₀ hgp.symm
          BoundarylessManifold.isInteriorPoint)]
        simpa using hfX _ hfp
      · exact add_pos (hfX _ hfp) (hgY _ hgp)
    exists_isCompleteVectorField := by
      refine ⟨_, hXY, hXc.prodVectorField hYc, fun p ↦ ?_⟩
      -- Far enough back in time, both trajectories lie in the two Liouville domains.
      obtain ⟨t, hx, hy⟩ :=
        ((h.eventually_flowOf_mem hX p.1).and (h'.eventually_flowOf_mem hY p.2)).exists
      refine ⟨t, ?_⟩
      rw [flowOf_apply, Manifold.maximalIntegralCurve_prodVectorField (hXs.of_le (by simp))
        (hYs.of_le (by simp)) (mem_flowDomain.1 ((hXc.prodVectorField hYc).mem_flowDomain t p)),
        ← flowOf_apply, ← flowOf_apply, mem_ofPred_eq, hfW _ hx, hgV _ hy, add_zero]
      exact hc.le }

/-- **The product of two Liouville manifolds is a Liouville manifold.** If `M` and `N` are
completions of the Liouville domains `W` and `V`, with primitives `α` and `β`, then `M × N`, with
the product form and the primitive `pr₁*α + pr₂*β`, is the completion of a Liouville domain that
contains `W × V` in its interior. The product `W × V` itself has corners when both boundaries are
nonempty. -/
theorem exists_prod [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : IsLiouvilleCompletion ω α W) (h' : IsLiouvilleCompletion τ β V) :
    ∃ U : Set (M × N), W ×ˢ V ⊆ interior U ∧
      IsLiouvilleCompletion (ω.prod τ) (SmoothForm.mpullback Prod.fst contMDiff_fst α +
        SmoothForm.mpullback Prod.snd contMDiff_snd β) U := by
  obtain ⟨X, -, hX, -⟩ := h.exists_liouville_outward
  obtain ⟨Y, -, hY, -⟩ := h'.exists_liouville_outward
  obtain ⟨f, hf, hf₀, hfc, hfW, hfX⟩ := h.exists_contMDiff_isCompact_setOf_le hX
  obtain ⟨g, hg, hg₀, hgc, hgV, hgY⟩ := h'.exists_contMDiff_isCompact_setOf_le hY
  refine ⟨{p | f p.1 + g p.2 ≤ 1}, fun p hp ↦ ?_, h.prod_setOf_add_le h' hX hY one_pos
    hf hf₀ (hfc 1) hfW hfX hg hg₀ (hgc 1) hgV hgY⟩
  have hfc' := hf.continuous
  have hgc' := hg.continuous
  have hfg : Continuous fun p : M × N ↦ f p.1 + g p.2 := by fun_prop
  refine lt_subset_interior_le hfg continuous_const ?_
  rw [mem_ofPred_eq, hfW _ hp.1, hgV _ hp.2, add_zero]
  exact one_pos

omit [T2Space M] [I.Boundaryless] [T2Space N] [J.Boundaryless] in
/-- Suppose `M` and `N` are both nonempty. If the Liouville field of a completion `M × N`
is a product `(X, Y)`, then `X` and `Y` are smooth. No Liouville structure on either factor
is assumed. -/
theorem contMDiff_of_interior_prodVectorField_eq [Nonempty M] [Nonempty N]
    {Ω : SmoothTwoForm (I.prod J) (M × N)} {Λ : SmoothForm (I.prod J) (M × N) ℝ 1}
    {U : Set (M × N)} (h : IsLiouvilleCompletion Ω Λ U)
    (hXY : RoughForm.interior (Manifold.prodVectorField X Y) Ω.val = Λ.val) :
    ContMDiff I I.tangent (⊤ : ℕ∞) (T% X) ∧ ContMDiff J J.tangent (⊤ : ℕ∞) (T% Y) := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨y₀⟩ := ‹Nonempty N›
  have hs := (contMDiff_equivTangentBundleProd (I := I) (M := M) (I' := J) (M' := N)
    (n := (⊤ : ℕ∞))).comp (h.contMDiff_of_interior_eq hXY)
  exact ⟨(contMDiff_fst.comp (hs.comp (contMDiff_id.prodMk (contMDiff_const (c := y₀))))).congr
      fun x ↦ by simp [equivTangentBundleProd_apply],
    (contMDiff_snd.comp (hs.comp ((contMDiff_const (c := x₀)).prodMk contMDiff_id))).congr
      fun y ↦ by simp [equivTangentBundleProd_apply]⟩

/-- **The relative skeleton of a product of stopped Liouville manifolds.** Let `M × N` be the
completion of a Liouville domain `U`, with a product `(X, Y)` as its Liouville field. The product
of the relative skeleta of `S` and `T` meets the frontier of `U` in the product stop, and the
relative skeleton of this stop is again the product of the two relative skeleta. The sets `S` and
`T` are arbitrary. For the product of two completions such a domain exists by
`TauCeti.IsLiouvilleCompletion.exists_prod`. -/
theorem relativeLiouvilleSkeleton_prodVectorField_prod_inter_frontier
    {Ω : SmoothTwoForm (I.prod J) (M × N)} {Λ : SmoothForm (I.prod J) (M × N) ℝ 1}
    {U : Set (M × N)} (h : IsLiouvilleCompletion Ω Λ U)
    (hXY : RoughForm.interior (Manifold.prodVectorField X Y) Ω.val = Λ.val)
    (S : Set M) (T : Set N) :
    relativeLiouvilleSkeleton (Manifold.prodVectorField X Y)
        ((relativeLiouvilleSkeleton X S ×ˢ relativeLiouvilleSkeleton Y T) ∩ frontier U) =
      relativeLiouvilleSkeleton X S ×ˢ relativeLiouvilleSkeleton Y T := by
  obtain _ | ⟨⟨x₀, y₀⟩⟩ := isEmpty_or_nonempty (M × N)
  · exact Subsingleton.elim _ _
  have : Nonempty M := ⟨x₀⟩
  have : Nonempty N := ⟨y₀⟩
  have : FiniteDimensional ℝ (E × F) := h.finiteDimensional (x₀, y₀)
  have : FiniteDimensional ℝ E := .of_surjective (LinearMap.fst ℝ E F) LinearMap.fst_surjective
  have : FiniteDimensional ℝ F := .of_surjective (LinearMap.snd ℝ E F) LinearMap.snd_surjective
  -- The factors inherit regularity and completeness from the product field.
  obtain ⟨hX', hY'⟩ := h.contMDiff_of_interior_prodVectorField_eq hXY
  have hX : ContMDiff I I.tangent 1 (T% X) := hX'.of_le (by simp)
  have hY : ContMDiff J J.tangent 1 (T% Y) := hY'.of_le (by simp)
  obtain ⟨hXc, hYc⟩ :=
    Manifold.isCompleteVectorField_prodVectorField_iff.1 (h.isCompleteVectorField hXY)
  refine h.relativeLiouvilleSkeleton_inter_frontier_eq_self_of_isInvariant hXY ?_ ?_
  · rw [liouvilleSkeleton_prodVectorField hX hY]
    exact prod_mono liouvilleSkeleton_subset_relativeLiouvilleSkeleton
      liouvilleSkeleton_subset_relativeLiouvilleSkeleton
  · rw [flowOf_eq_globalFlow (Manifold.contMDiff_prodVectorField hX hY)
      (hXc.prodVectorField hYc), Manifold.globalFlow_prodVectorField hX hXc hY hYc]
    intro t p hp
    rw [Flow.prod_apply]
    exact ⟨isInvariant_relativeLiouvilleSkeleton hX hXc t hp.1,
      isInvariant_relativeLiouvilleSkeleton hY hYc t hp.2⟩

/-- Three strata of a product stop (GPS24a §1.2, (1.5)). Flowing a pair by the negative
of its product boundary time gives a point in the product stop precisely when at least one
coordinate escapes and every escaping coordinate hits its own stop. If both escape, their
boundary times can differ arbitrarily. If both are trapped, the product boundary time defaults
to zero, so the pair stays off the frontier. -/
theorem flowOf_neg_liouvilleBoundaryTime_mem_prod_stop_iff
    {Ω : SmoothTwoForm (I.prod J) (M × N)} {Λ : SmoothForm (I.prod J) (M × N) ℝ 1}
    {U : Set (M × N)} (h : IsLiouvilleCompletion Ω Λ U)
    (hXY : RoughForm.interior (Manifold.prodVectorField X Y) Ω.val = Λ.val)
    (hM : IsLiouvilleCompletion ω α W) (hX : RoughForm.interior X ω.val = α.val)
    (hN : IsLiouvilleCompletion τ β V) (hY : RoughForm.interior Y τ.val = β.val)
    {S : Set M} {T : Set N} (hS : S ⊆ frontier W) (hT : T ⊆ frontier V)
    {x : M} {y : N} :
    flowOf (Manifold.prodVectorField X Y)
        (-liouvilleBoundaryTime (Manifold.prodVectorField X Y) U (x, y)) (x, y) ∈
        (relativeLiouvilleSkeleton X S ×ˢ relativeLiouvilleSkeleton Y T) ∩ frontier U ↔
      (flowOf X (-liouvilleBoundaryTime X W x) x ∈ S ∧ y ∈ liouvilleSkeleton Y) ∨
      (flowOf X (-liouvilleBoundaryTime X W x) x ∈ S ∧
        flowOf Y (-liouvilleBoundaryTime Y V y) y ∈ T) ∨
      (x ∈ liouvilleSkeleton X ∧ flowOf Y (-liouvilleBoundaryTime Y V y) y ∈ T) := by
  have : FiniteDimensional ℝ E := hM.finiteDimensional x
  have : FiniteDimensional ℝ F := hN.finiteDimensional y
  rw [h.flowOf_neg_liouvilleBoundaryTime_mem_stop_iff hXY inter_subset_right,
    hM.flowOf_neg_liouvilleBoundaryTime_mem_stop_iff hX hS,
    hN.flowOf_neg_liouvilleBoundaryTime_mem_stop_iff hY hT,
    h.relativeLiouvilleSkeleton_prodVectorField_prod_inter_frontier hXY,
    liouvilleSkeleton_prodVectorField
      ((hM.contMDiff_of_interior_eq hX).of_le (by simp))
      ((hN.contMDiff_of_interior_eq hY).of_le (by simp)), mem_prod, mem_prod]
  have hx : x ∈ liouvilleSkeleton X → x ∈ relativeLiouvilleSkeleton X S :=
    fun hx ↦ liouvilleSkeleton_subset_relativeLiouvilleSkeleton hx
  have hy : y ∈ liouvilleSkeleton Y → y ∈ relativeLiouvilleSkeleton Y T :=
    fun hy ↦ liouvilleSkeleton_subset_relativeLiouvilleSkeleton hy
  tauto

end IsLiouvilleCompletion

end TauCeti
