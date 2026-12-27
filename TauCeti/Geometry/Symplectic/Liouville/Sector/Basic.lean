/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.BoundaryCharacteristic
public import TauCeti.Geometry.Symplectic.Liouville.Homogeneous
import TauCeti.Geometry.Manifold.Boundary.Invariance
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Topology.Maps.Proper.Basic

/-!
# Liouville sectors

A **Liouville manifold-with-boundary** is an exact symplectic manifold with boundary `(M, ω = dα)`
which is cylindrical at infinity and whose Liouville field `Z`, `ι_Z ω = α`, is tangent to `∂M`
outside a compact set (`TauCeti.IsLiouvilleManifoldWithBoundary`). The field `Z` is not required to
be complete.

The cylindrical end is expressed by its radial coordinate: a continuous function `r : M → ℝ`,
tending to `+∞` at infinity, and smooth with `dr(Z) = r` outside a compact set. On the positive half
`[0, ∞) × Y` of the symplectization of a contact manifold `(Y, β)`, where `α = e^s β` and `Z = ∂_s`,
such a function is `r = e^s`. Conversely, `r` increases along the flow of `Z`, so near infinity
the trajectories of `Z` start on a level `{r = c}`, a compact hypersurface transverse to `Z`, and
`α = (r / c) β` for a one-form `β` pulled back from this level.

A Liouville manifold-with-boundary is a **Liouville sector** (`TauCeti.IsLiouvilleSector`) when for
some `a > 0` there is a function `F : ∂M → ℝ` such that

* `F` is `a`-linear at infinity, `Z F = a F` outside a compact set;
* `dF(C) > 0` along the characteristic foliation `C` of `∂M`, oriented by `ω(N, C) > 0` for `N`
  pointing into `M`.

Such an `F` is an **`a`-defining function**
(`TauCeti.SmoothTwoForm.IsSectorDefiningFunction`). If `F` is the restriction of a function on `M`,
the second condition says that the Hamiltonian vector field `X_F`, `ω(X_F, ·) = dF`, points into
`M` along `∂M` (`TauCeti.SmoothTwoForm.isSectorDefiningFunction_comp_subtypeVal_iff`).

The defining functions for a fixed `a` form a convex cone: they are stable under positive multiples
and sums. A Liouville manifold-with-boundary whose boundary is empty is a Liouville sector. In the
other direction the condition along the characteristic foliation is restrictive: a function on
a nonempty compact boundary has a critical point, so no compact Liouville manifold-with-boundary
with nonempty boundary is a Liouville sector
(`TauCeti.SmoothTwoForm.IsSectorDefiningFunction.isEmpty_boundary`).

## Main definitions

* `TauCeti.IsLiouvilleManifoldWithBoundary`: Liouville manifolds-with-boundary.
* `TauCeti.SmoothTwoForm.IsSectorDefiningFunction`: `a`-defining functions on `∂M`.
* `TauCeti.IsLiouvilleSector`: Liouville sectors.

## Main results

* `TauCeti.IsLiouvilleManifoldWithBoundary.isSymplectic`,
  `TauCeti.IsLiouvilleManifoldWithBoundary.contMDiff_of_interior_eq`: the form is symplectic, and
  the Liouville field is smooth.
* `TauCeti.IsLiouvilleManifoldWithBoundary.eventually_ne_zero`: the zeros of the Liouville field
  lie in a compact set.
* `TauCeti.isLiouvilleManifoldWithBoundary_mpullback`: pullbacks of an exact symplectic manifold
  with a radial coordinate, along maps with bijective differentials that tend to infinity at
  infinity.
* `TauCeti.SmoothTwoForm.IsSectorDefiningFunction.const_smul`,
  `TauCeti.SmoothTwoForm.IsSectorDefiningFunction.add`,
  `TauCeti.SmoothTwoForm.convex_setOf_isSectorDefiningFunction`: positive multiples, sums and
  convex combinations of defining functions.
* `TauCeti.SmoothTwoForm.isSectorDefiningFunction_comp_subtypeVal_iff`: the characterization by
  inward Hamiltonian vector fields, for functions defined on `M`.
* `TauCeti.SmoothTwoForm.IsSectorDefiningFunction.isEmpty_boundary`: a compact boundary with a
  defining function is empty.
* `TauCeti.SmoothTwoForm.IsSectorDefiningFunction.not_neg`: the negative of a defining function on
  a nonempty boundary is not a defining function.
* `TauCeti.IsLiouvilleManifoldWithBoundary.isLiouvilleSector`: a Liouville manifold-with-boundary
  with empty boundary is a Liouville sector.

## References

* S. Ganatra, J. Pardon, V. Shende, *Covariantly functorial wrapped Floer theory on Liouville
  sectors*, Publ. Math. IHÉS 131 (2020), Section 2.4: Definition 2.4 for Liouville sectors, the
  paragraph after it for `a`-defining functions, and Lemma 2.5 for the independence of `a`.
-/

public section

noncomputable section

open Set Filter
open scoped Manifold Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) (⊤ : ℕ∞) M] {ω : SmoothTwoForm (𝓡∂ (n + 1)) M}
  {α : SmoothForm (𝓡∂ (n + 1)) M ℝ 1} {Z : (x : M) → TangentSpace (𝓡∂ (n + 1)) x} {a : ℝ}

/-! ### Liouville manifolds-with-boundary -/

/-- The two-form `ω` and the one-form `α` make `M` a **Liouville manifold-with-boundary** when `ω`
is nondegenerate, `dα = ω`, and the Liouville field `Z` of `α`, `ι_Z ω = α`, satisfies the following
outside a compact set: it is tangent to the boundary of `M`, and `dr(Z) = r` for a continuous
function `r` which tends to `+∞` at infinity and is smooth outside a compact set. The function `r`
is the radial coordinate `e^s` of the cylindrical end. The nondegeneracy of `ω` makes `Z` unique. -/
structure IsLiouvilleManifoldWithBoundary (ω : SmoothTwoForm (𝓡∂ (n + 1)) M)
    (α : SmoothForm (𝓡∂ (n + 1)) M ℝ 1) : Prop where
  /-- The two-form is nondegenerate. -/
  isNondegenerate : ω.IsNondegenerate
  /-- The one-form is a primitive of the two-form. -/
  mextDeriv_eq : mextDeriv α.val = ω.val
  /-- Outside a compact set, the Liouville field is tangent to the boundary and there is a radial
  coordinate. -/
  exists_cylindricalEnd : ∃ Z : (x : M) → TangentSpace (𝓡∂ (n + 1)) x,
    RoughForm.interior Z ω.val = α.val ∧
      (∀ᶠ x in cocompact M, ∀ hx : x ∈ (𝓡∂ (n + 1)).boundary M,
        Z x ∈ boundaryTangentSpace ⟨x, hx⟩) ∧
      ∃ r : M → ℝ, Continuous r ∧ Tendsto r (cocompact M) atTop ∧
        (∀ᶠ x in cocompact M, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) (⊤ : ℕ∞) r x) ∧
        IsHomogeneousAtInfinity Z 1 r

namespace IsLiouvilleManifoldWithBoundary

/-- **The form of a Liouville manifold-with-boundary is symplectic**: it is nondegenerate by
definition, and closed because it is exact. -/
theorem isSymplectic (h : IsLiouvilleManifoldWithBoundary ω α) : ω.IsSymplectic where
  isClosed := by rw [SmoothForm.isClosed_def, ← h.mextDeriv_eq, SmoothForm.mextDeriv_mextDeriv]
  isNondegenerate := h.isNondegenerate

/-- The Liouville field of a Liouville manifold-with-boundary is smooth. -/
theorem contMDiff_of_interior_eq (h : IsLiouvilleManifoldWithBoundary ω α)
    (hZ : RoughForm.interior Z ω.val = α.val) :
    ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent (⊤ : ℕ∞) (T% Z) :=
  h.isNondegenerate.contMDiff_of_interior_eq hZ

/-- The Liouville field of a Liouville manifold-with-boundary is a Liouville vector field,
`L_Z ω = ω`. -/
theorem isLiouvilleVectorField (h : IsLiouvilleManifoldWithBoundary ω α)
    (hZ : RoughForm.interior Z ω.val = α.val) : IsLiouvilleVectorField ω.val Z := by
  have := isLiouvilleVectorField_mextDeriv_of_interior_eq (α.isSmoothForm.of_le (by simp))
    ((h.contMDiff_of_interior_eq hZ).mdifferentiable (by simp)) (by rw [h.mextDeriv_eq, hZ])
  rwa [h.mextDeriv_eq] at this

/-- Outside a compact set, the Liouville field is tangent to the boundary. -/
theorem eventually_mem_boundaryTangentSpace (h : IsLiouvilleManifoldWithBoundary ω α)
    (hZ : RoughForm.interior Z ω.val = α.val) :
    ∀ᶠ x in cocompact M, ∀ hx : x ∈ (𝓡∂ (n + 1)).boundary M,
      Z x ∈ boundaryTangentSpace ⟨x, hx⟩ := by
  obtain ⟨Z', hZ', htan, -⟩ := h.exists_cylindricalEnd
  rwa [h.isNondegenerate.interior_injective (hZ.trans hZ'.symm)]

/-- A Liouville manifold-with-boundary has a radial coordinate: a continuous function tending to
`+∞` at infinity which is smooth with `dr(Z) = r` outside a compact set. -/
theorem exists_radialCoordinate (h : IsLiouvilleManifoldWithBoundary ω α)
    (hZ : RoughForm.interior Z ω.val = α.val) :
    ∃ r : M → ℝ, Continuous r ∧ Tendsto r (cocompact M) atTop ∧
      (∀ᶠ x in cocompact M, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) (⊤ : ℕ∞) r x) ∧
      IsHomogeneousAtInfinity Z 1 r := by
  obtain ⟨Z', hZ', -, hr⟩ := h.exists_cylindricalEnd
  rwa [h.isNondegenerate.interior_injective (hZ.trans hZ'.symm)]

/-- **The zeros of the Liouville field lie in a compact set.** So an exact symplectic manifold with
boundary whose Liouville field has a noncompact closed set of zeros is not a Liouville
manifold-with-boundary: an example is `T^*[0, ∞)` with the field `p ∂_p`, which vanishes along the
zero section. -/
theorem eventually_ne_zero (h : IsLiouvilleManifoldWithBoundary ω α)
    (hZ : RoughForm.interior Z ω.val = α.val) : ∀ᶠ x in cocompact M, Z x ≠ 0 := by
  obtain ⟨r, -, hr, -, hZr⟩ := h.exists_radialCoordinate hZ
  filter_upwards [hr.eventually_gt_atTop 0, isHomogeneousAtInfinity_def.1 hZr] with x hx hZx h0
  rw [h0, map_zero, one_mul] at hZx
  exact hx.ne hZx

end IsLiouvilleManifoldWithBoundary

/-- **Pullbacks of cylindrical ends.** Let `σ` be a nondegenerate two-form on `N` with `dβ = σ`,
whose Liouville field `Y`, `ι_Y σ = β`, has a radial coordinate `r`: a continuous function tending
to `+∞` at infinity which is smooth with `dr(Y) = r` outside a compact set. Let `φ : M → N` be a
smooth map with bijective differentials from a manifold with boundary, which tends to infinity at
infinity. If the vectors of `TM` over `Y` are tangent to `∂M` outside a compact set, then the pulled
back forms make `M` a Liouville manifold-with-boundary, with radial coordinate `r ∘ φ`. -/
theorem isLiouvilleManifoldWithBoundary_mpullback {E H N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I (⊤ : ℕ∞) N] {σ : SmoothTwoForm I N} {β : SmoothForm I N ℝ 1}
    {Y : (y : N) → TangentSpace I y} {r : N → ℝ} {φ : M → N}
    (hσ : σ.IsNondegenerate) (hd : mextDeriv β.val = σ.val)
    (hY : RoughForm.interior Y σ.val = β.val) (hr : Continuous r)
    (hrc : Tendsto r (cocompact N) atTop)
    (hrs : ∀ᶠ y in cocompact N, ContMDiffAt I 𝓘(ℝ) (⊤ : ℕ∞) r y)
    (hYr : IsHomogeneousAtInfinity Y 1 r) (hφ : ContMDiff (𝓡∂ (n + 1)) I (⊤ : ℕ∞) φ)
    (hφd : ∀ x, Function.Bijective (mfderiv (𝓡∂ (n + 1)) I φ x))
    (hφc : Tendsto φ (cocompact M) (cocompact N))
    (htan : ∀ᶠ x in cocompact M, ∀ (hx : x ∈ (𝓡∂ (n + 1)).boundary M)
      (v : TangentSpace (𝓡∂ (n + 1)) x),
      mfderiv (𝓡∂ (n + 1)) I φ x v = Y (φ x) → v ∈ boundaryTangentSpace ⟨x, hx⟩) :
    IsLiouvilleManifoldWithBoundary (SmoothForm.mpullback φ hφ σ)
      (SmoothForm.mpullback φ hφ β) where
  isNondegenerate := SmoothTwoForm.isNondegenerate_iff_forall_ker_bilinFormAt_eq_bot.2 fun x ↦
    (SmoothForm.nondegenerate_bilinFormAt_iff_ker_eq_bot _ x).1 <|
      (SmoothTwoForm.nondegenerate_bilinFormAt_mpullback_iff hφ σ (hφd x)).2
        (hσ.nondegenerate_bilinFormAt (φ x))
  mextDeriv_eq := by
    rw [← mextDerivₗ_apply, SmoothForm.mextDerivₗ_mpullback, SmoothForm.coe_mpullback,
      mextDerivₗ_apply, hd, SmoothForm.coe_mpullback]
  exists_cylindricalEnd := by
    choose Z hZ using fun x ↦ (hφd x).surjective (Y (φ x))
    refine ⟨Z, ?_, htan.mono fun x hx hxb ↦ hx hxb _ (hZ x), r ∘ φ, hr.comp hφ.continuous,
      hrc.comp hφc, (hφc.eventually hrs).mono fun x hx ↦ hx.comp x (hφ x), ?_⟩
    · rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, ← hY]
      exact (mpullback_interior φ Z Y σ.val hZ).symm
    · rw [isHomogeneousAtInfinity_def] at hYr ⊢
      filter_upwards [hφc.eventually hrs, hφc.eventually hYr] with x hx hYx
      rw [mvfderiv_comp_apply x (hx.mdifferentiableAt (by simp))
        (hφ.mdifferentiableAt (by simp)), hZ, hYx, Function.comp_apply]

/-! ### Defining functions -/

namespace SmoothTwoForm

variable {F G : (𝓡∂ (n + 1)).boundary M → ℝ}

/-- A function `F` on the boundary of `M` is an **`a`-defining function** for the two-form `ω` and
the vector field `Z` when it is smooth, `Z F = a F` outside a compact subset of the boundary, and
`dF(C) > 0` for every positive characteristic vector `C` of the boundary. The derivative `Z F` is
read on the vector `u` of `T(∂M)` whose image in `TM` is `Z`; it exists outside a compact set when
`Z` is the Liouville field of a Liouville manifold-with-boundary. These are the `α`-defining
functions of Ganatra–Pardon–Shende, introduced after their Definition 2.4. -/
structure IsSectorDefiningFunction (ω : SmoothTwoForm (𝓡∂ (n + 1)) M)
    (Z : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) (a : ℝ)
    (F : (𝓡∂ (n + 1)).boundary M → ℝ) : Prop where
  /-- A defining function is smooth. -/
  contMDiff : ContMDiff (𝓡 n) 𝓘(ℝ) (⊤ : ℕ∞) F
  /-- A defining function is `a`-linear at infinity. -/
  eventually_mvfderiv_eq : ∀ᶠ q in cocompact ((𝓡∂ (n + 1)).boundary M), ∀ u : TangentSpace (𝓡 n) q,
    mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val q u = Z q → mvfderiv (𝓡 n) F q u = a * F q
  /-- A defining function increases along the oriented characteristic foliation. -/
  mvfderiv_pos : ∀ (q : (𝓡∂ (n + 1)).boundary M) (u : TangentSpace (𝓡 n) q),
    ω.IsPositiveCharacteristic q u → 0 < mvfderiv (𝓡 n) F q u

namespace IsSectorDefiningFunction

/-- A defining function is differentiable. -/
theorem mdifferentiableAt (hF : ω.IsSectorDefiningFunction Z a F)
    (q : (𝓡∂ (n + 1)).boundary M) : MDifferentiableAt (𝓡 n) 𝓘(ℝ) F q :=
  hF.contMDiff.mdifferentiableAt (by simp)

/-- A positive multiple of an `a`-defining function is an `a`-defining function. -/
theorem const_smul (hF : ω.IsSectorDefiningFunction Z a F) {c : ℝ} (hc : 0 < c) :
    ω.IsSectorDefiningFunction Z a (c • F) where
  contMDiff := (contDiff_const_smul c).comp_contMDiff hF.contMDiff
  eventually_mvfderiv_eq := by
    filter_upwards [hF.eventually_mvfderiv_eq] with q hq u hu
    rw [mvfderiv_const_smul_field, smul_apply, hq u hu, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_left_comm]
  mvfderiv_pos q u hu := by
    rw [mvfderiv_const_smul_field, smul_apply]
    exact smul_pos hc (hF.mvfderiv_pos q u hu)

/-- The sum of two `a`-defining functions is an `a`-defining function. -/
theorem add (hF : ω.IsSectorDefiningFunction Z a F) (hG : ω.IsSectorDefiningFunction Z a G) :
    ω.IsSectorDefiningFunction Z a (F + G) where
  contMDiff := hF.contMDiff.add hG.contMDiff
  eventually_mvfderiv_eq := by
    filter_upwards [hF.eventually_mvfderiv_eq, hG.eventually_mvfderiv_eq] with q hq hq' u hu
    rw [mvfderiv_add (hF.mdifferentiableAt q) (hG.mdifferentiableAt q), add_apply, hq u hu,
      hq' u hu, Pi.add_apply, mul_add]
  mvfderiv_pos q u hu := by
    rw [mvfderiv_add (hF.mdifferentiableAt q) (hG.mdifferentiableAt q), add_apply]
    exact add_pos (hF.mvfderiv_pos q u hu) (hG.mvfderiv_pos q u hu)

/-- **A compact boundary with a defining function is empty**, when the form is nondegenerate. A
function on a nonempty compact boundary has a critical point, and it does not increase along the
characteristic direction there. In particular a compact exact symplectic manifold with nonempty
boundary, such as a disc, is not a Liouville sector. -/
theorem isEmpty_boundary [CompactSpace ((𝓡∂ (n + 1)).boundary M)]
    (hF : ω.IsSectorDefiningFunction Z a F) (hω : ω.IsNondegenerate) :
    IsEmpty ((𝓡∂ (n + 1)).boundary M) := by
  by_contra! _
  obtain ⟨q, hq⟩ := criticalPoints_nonempty (I := 𝓡 n) (f := F)
  obtain ⟨u, hu⟩ := exists_isPositiveCharacteristic (hω.isInvertible_flat (q : M))
  simpa [mem_criticalPoints.1 hq] using hF.mvfderiv_pos q u hu

/-- **The sign of a defining function matters**: for a nondegenerate form and a nonempty boundary,
the negative of a defining function is not a `b`-defining function for any `b`. -/
theorem not_neg [Nonempty ((𝓡∂ (n + 1)).boundary M)] (hF : ω.IsSectorDefiningFunction Z a F)
    (hω : ω.IsNondegenerate) (b : ℝ) : ¬ω.IsSectorDefiningFunction Z b (-F) := fun hF' ↦ by
  obtain ⟨u, hu⟩ := exists_isPositiveCharacteristic
    (hω.isInvertible_flat (Classical.arbitrary ((𝓡∂ (n + 1)).boundary M) : M))
  have h := hF'.mvfderiv_pos _ u hu
  rw [mvfderiv_neg, _root_.neg_apply] at h
  exact (hF.mvfderiv_pos _ u hu).not_gt (neg_pos.1 h)

end IsSectorDefiningFunction

/-- **The `a`-defining functions form a convex set.** -/
theorem convex_setOf_isSectorDefiningFunction (ω : SmoothTwoForm (𝓡∂ (n + 1)) M)
    (Z : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) (a : ℝ) :
    Convex ℝ {F | ω.IsSectorDefiningFunction Z a F} :=
  convex_iff_forall_pos.2 fun _ hF _ hG _ _ hs ht _ ↦ (hF.const_smul hs).add (hG.const_smul ht)

/-- Every function on an empty boundary is a defining function. -/
theorem isSectorDefiningFunction_of_isEmpty [IsEmpty ((𝓡∂ (n + 1)).boundary M)]
    (ω : SmoothTwoForm (𝓡∂ (n + 1)) M) (Z : (x : M) → TangentSpace (𝓡∂ (n + 1)) x) (a : ℝ)
    (F : (𝓡∂ (n + 1)).boundary M → ℝ) : ω.IsSectorDefiningFunction Z a F where
  contMDiff q := isEmptyElim q
  eventually_mvfderiv_eq := .of_forall fun q ↦ isEmptyElim q
  mvfderiv_pos q := isEmptyElim q

/-- **Defining functions and inward Hamiltonian vector fields.** Let `ω` be nondegenerate and let
`Z` be tangent to the boundary outside a compact set. The restriction to `∂M` of a function `F` on
`M`, smooth at the boundary points, is an `a`-defining function exactly when `dF(Z) = a F` at the
boundary points outside a compact set and the Hamiltonian vector field `X_F`, `ω(X_F, ·) = dF`,
points into `M` at every boundary point. -/
theorem isSectorDefiningFunction_comp_subtypeVal_iff (hω : ω.IsNondegenerate)
    (hZ : ∀ᶠ x in cocompact M, ∀ hx : x ∈ (𝓡∂ (n + 1)).boundary M,
      Z x ∈ boundaryTangentSpace ⟨x, hx⟩) {F : M → ℝ}
    (hF : ∀ x ∈ (𝓡∂ (n + 1)).boundary M, ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) (⊤ : ℕ∞) F x) :
    ω.IsSectorDefiningFunction Z a (F ∘ Subtype.val) ↔
      (∀ᶠ x in cocompact M, x ∈ (𝓡∂ (n + 1)).boundary M →
        mvfderiv (𝓡∂ (n + 1)) F x (Z x) = a * F x) ∧
      ∀ x ∈ (𝓡∂ (n + 1)).boundary M, IsOutwardPointing x (-ω.hamiltonianVectorField F x) := by
  have hFd (q : (𝓡∂ (n + 1)).boundary M) : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ) F (q : M) :=
    (hF q q.property).mdifferentiableAt (by simp)
  have hι : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) (⊤ : ℕ∞)
    (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) := contMDiff_subtypeVal_boundary
  have hlin : (∀ᶠ q in cocompact ((𝓡∂ (n + 1)).boundary M), ∀ u : TangentSpace (𝓡 n) q,
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) Subtype.val q u = Z q →
        mvfderiv (𝓡 n) (F ∘ Subtype.val) q u = a * (F ∘ Subtype.val) q) ↔
      ∀ᶠ x in cocompact M, x ∈ (𝓡∂ (n + 1)).boundary M →
        mvfderiv (𝓡∂ (n + 1)) F x (Z x) = a * F x := by
    -- The boundary is closed, so its compact subsets are the traces of the compact subsets of `M`.
    rw [← ((𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional M).isClosedEmbedding_subtypeVal
      |>.isProperMap.comap_cocompact, eventually_comap]
    refine eventually_congr (hZ.mono fun x hx ↦ ⟨fun h hxb ↦ ?_, ?_⟩)
    · obtain ⟨u, hu⟩ := (boundaryTangentEquiv ⟨x, hxb⟩).surjective ⟨Z x, hx hxb⟩
      have hu' := (coe_boundaryTangentEquiv_apply _ u).symm.trans (congrArg Subtype.val hu)
      have := h ⟨x, hxb⟩ rfl u hu'
      rwa [mvfderiv_comp_apply _ (hFd _) (hι.mdifferentiableAt (by simp)), hu'] at this
    · rintro h q rfl u hu
      rw [mvfderiv_comp_apply q (hFd q) (hι.mdifferentiableAt (by simp)), hu, h q.property,
        Function.comp_apply]
  refine ⟨fun h ↦ ⟨hlin.1 h.eventually_mvfderiv_eq, fun x hx ↦ ?_⟩, fun h ↦
    ⟨fun q ↦ (hF q q.property).comp q (hι q), hlin.2 h.1, fun q u hu ↦
      (hu.mvfderiv_comp_subtypeVal_pos_iff (hFd q) (hω.isInvertible_flat _)).2
        (h.2 q q.property)⟩⟩
  obtain ⟨u, hu⟩ := exists_isPositiveCharacteristic (q := ⟨x, hx⟩) (hω.isInvertible_flat x)
  exact (hu.mvfderiv_comp_subtypeVal_pos_iff (hFd ⟨x, hx⟩) (hω.isInvertible_flat _)).1
    (h.mvfderiv_pos _ u hu)

end SmoothTwoForm

/-! ### Liouville sectors -/

/-- A **Liouville sector** is a Liouville manifold-with-boundary whose boundary carries an
`a`-defining function for some `a > 0`: a smooth function, `a`-linear at infinity for the Liouville
field, which increases along the characteristic foliation of the boundary, oriented by the inward
direction. This is the first of the equivalent conditions of Ganatra–Pardon–Shende, Definition 2.4;
by their Lemma 2.5 the existence of an `a`-defining function does not depend on `a > 0`. -/
structure IsLiouvilleSector (ω : SmoothTwoForm (𝓡∂ (n + 1)) M)
    (α : SmoothForm (𝓡∂ (n + 1)) M ℝ 1) : Prop
    extends IsLiouvilleManifoldWithBoundary ω α where
  /-- The boundary of a Liouville sector carries a defining function. -/
  exists_isSectorDefiningFunction : ∃ Z : (x : M) → TangentSpace (𝓡∂ (n + 1)) x,
    RoughForm.interior Z ω.val = α.val ∧
      ∃ a > 0, ∃ F : (𝓡∂ (n + 1)).boundary M → ℝ, ω.IsSectorDefiningFunction Z a F

/-- The boundary of a Liouville sector carries an `a`-defining function, `a > 0`, for its Liouville
field. -/
theorem IsLiouvilleSector.exists_isSectorDefiningFunction_of_interior_eq
    (h : IsLiouvilleSector ω α) (hZ : RoughForm.interior Z ω.val = α.val) :
    ∃ a > 0, ∃ F : (𝓡∂ (n + 1)).boundary M → ℝ, ω.IsSectorDefiningFunction Z a F := by
  obtain ⟨Z', hZ', hF⟩ := h.exists_isSectorDefiningFunction
  rwa [h.isNondegenerate.interior_injective (hZ.trans hZ'.symm)]

/-- **A Liouville manifold is a Liouville sector**: a Liouville manifold-with-boundary whose
boundary is empty is a Liouville sector, the conditions on a defining function being vacuous. -/
theorem IsLiouvilleManifoldWithBoundary.isLiouvilleSector
    [IsEmpty ((𝓡∂ (n + 1)).boundary M)] (h : IsLiouvilleManifoldWithBoundary ω α) :
    IsLiouvilleSector ω α where
  toIsLiouvilleManifoldWithBoundary := h
  exists_isSectorDefiningFunction :=
    let ⟨Z, hZ, _⟩ := h.exists_cylindricalEnd
    ⟨Z, hZ, 1, one_pos, 0, SmoothTwoForm.isSectorDefiningFunction_of_isEmpty ω Z 1 0⟩

/-- **A Liouville sector with compact boundary has empty boundary.** In particular a compact
Liouville sector has empty boundary. -/
theorem IsLiouvilleSector.boundary_eq_empty [CompactSpace ((𝓡∂ (n + 1)).boundary M)]
    (h : IsLiouvilleSector ω α) : (𝓡∂ (n + 1)).boundary M = ∅ := by
  obtain ⟨_, -, _, -, _, hF⟩ := h.exists_isSectorDefiningFunction
  exact isEmpty_coe_sort.1 (hF.isEmpty_boundary h.isNondegenerate)

end TauCeti
