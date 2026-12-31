/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.SchubertVariety.Basic
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Tangent.Subfunctor.CartanDirection
import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.SchubertVariety.Order

/-!
# Cartan directions of affine Schubert varieties

Let `T` be a split maximal torus of an affine group `G` of finite type over a commutative ring `k`,
with a system of root groups for a root datum `P` with a base. For a coweight `μ` let `S_μ` be the
affine Schubert variety of `μ`, the closure `TauCeti.HopfAlgebra.positiveLoopOrbitClosure` of the
orbit of `t^μ` under the positive loop group in the loop Grassmannian. For a dominant coweight `y`
let `C^cur_{y,μ}` be the span of the vectors `t⁻ⁿ H_i`, for the simple roots `α_i` and for
`1 ≤ n ≤ k_{-α_i}` (`TauCeti.SplitMaximalTorus.cartanCurveTangentSpan`). This file proves that
`C^cur_{y,μ}` lies in the span of the derivatives of formal curves in `S_μ` through `t^y`. In
particular its vectors are tangent to `S_μ` at `t^y`.

Two facts about `S_μ` are used. It contains the affine root curves through `t^y` which are bounded
by `μ`. It is stable under the root groups, regarded as groups of constant loops. For the second
fact no condition on the positive loop group is needed, because the coordinate ring of `𝔾ₐ` is free.
So there is no assumption on the commutative ring `k`, and in particular none on its characteristic.

The subfunctor `Gr_{≤μ}` of `TauCeti.SplitMaximalTorus.schubertSubfunctor` is defined by its points
over fields. The results for it are in
`TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Tangent.Subfunctor.CartanDirection`. Those
for `S_μ` do not follow from them, because curves in `Gr_{≤μ}` are not known here to lie in `S_μ`.

## Main results

All names are in the namespace `TauCeti.SplitMaximalTorus.RootGroups`.

* `isConstantLoopStable_rootHom_positiveLoopOrbitClosure`: the closure of the orbit of a loop is
  stable under the root groups.
* `single_neg_smul_corootVector_mem_loopGrassmannianCurveTangentSpan_positiveLoopOrbitClosure`: the
  vector `t⁻ⁿ H_i` lies in the curve span of `S_μ` at `t^y`, for every `y` in the saturated set of
  `μ` and every root `α_i`, if `n` is at most the string lengths of `y` in the directions `±α_i`.
* `cartanCurveTangentSpan_le_loopGrassmannianCurveTangentSpan_positiveLoopOrbitClosure`: the
  inclusion of `C^cur_{y,μ}` in the curve span of `S_μ` at `t^y`, for dominant `y`.

## References

* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum Math. Pi 14 (2026), e14, §4.3.1 and (4.3.6). They work over an
  algebraically closed field of positive characteristic.
-/

public section

open CategoryTheory Opposite RootPairing TauCeti.Cocharacter TauCeti.FunctorOfPoints
  TauCeti.HopfAlgebra
open scoped LaurentSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

universe u v w

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {k : Type u} [CommRing k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {T : SplitMaximalTorus k H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P)

/-- The closure of the orbit of a loop is stable under the root groups, regarded as groups of
constant loops. -/
theorem isConstantLoopStable_rootHom_positiveLoopOrbitClosure (i : ι)
    (x : WithConv (H →ₐ[k] k⸨X⸩)) :
    IsConstantLoopStable (D.rootHom i).hom (positiveLoopOrbitClosure x) :=
  isConstantLoopStable_positiveLoopOrbitClosure_of_projective _ x

include D

variable [Finite ι] {b : P.Base} {μ y : Y}

/-- **Cartan directions of the affine Schubert variety.** Let `y` lie in the saturated set of `μ`,
and let `n` be at most the string lengths of `y` in the directions `α_i` and `-α_i`. Then
`a t⁻ⁿ H_i` lies in the span of the derivatives of formal curves in the closure of the orbit of
`t^μ` through `t^y`, for every `a ∈ k`. -/
theorem single_neg_smul_corootVector_mem_loopGrassmannianCurveTangentSpan_positiveLoopOrbitClosure
    {i : ι} {n : ℤ} (hy : y ∈ P.flip.saturatedSet b.flip μ)
    (hn : n ≤ P.flip.saturatedStringLength b.flip μ y i)
    (hn' : n ≤ P.flip.saturatedStringLength b.flip μ y (P.reflectionPerm i i)) (a : k) :
    (HahnSeries.single (-n) a : k⸨X⸩) •
        Derivation.mapValue (Algebra.ofId k k⸨X⸩) (T.corootVector P i) ∈
      loopGrassmannianCurveTangentSpan (positiveLoopOrbitClosure (loopPoint k (T.cocharacter P μ)))
        (loopGrassmannianClass (loopPoint k (T.cocharacter P y))) := by
  -- The two string lengths differ by `⟨α_i, y⟩`.
  have hk : (P.flip.saturatedStringLength b.flip μ y i : ℤ) = P.toLinearMap (P.root i) y +
      P.flip.saturatedStringLength b.flip μ y (P.reflectionPerm i i) := by
    simpa only [flip_reflectionPerm] using
      saturatedStringLength_eq_add_reflectionPerm_self hy (by simp)
  exact D.single_neg_smul_corootVector_mem_loopGrassmannianCurveTangentSpan
    (D.isConstantLoopStable_rootHom_positiveLoopOrbitClosure i _)
    (D.isConstantLoopStable_rootHom_positiveLoopOrbitClosure (P.reflectionPerm i i) _)
    (D.range_affineRootCurve_le_positiveLoopOrbitClosure hy (by omega))
    (D.range_affineRootCurve_le_positiveLoopOrbitClosure hy (by omega)) a

/-- **The submodule `C^cur_{y,μ}` lies in the curve span of the affine Schubert variety.** If `y` is
a dominant coweight, then `C^cur_{y,μ}` lies in the span of the derivatives of formal curves in the
closure of the orbit of `t^μ` through `t^y`. -/
theorem cartanCurveTangentSpan_le_loopGrassmannianCurveTangentSpan_positiveLoopOrbitClosure
    (hy : y ∈ dominantChamber P.flip b.flip) :
    T.cartanCurveTangentSpan b μ y ≤
      loopGrassmannianCurveTangentSpan (positiveLoopOrbitClosure (loopPoint k (T.cocharacter P μ)))
        (loopGrassmannianClass (loopPoint k (T.cocharacter P y))) := by
  by_cases hmem : y ∈ P.flip.saturatedSet b.flip μ
  · exact D.cartanCurveTangentSpan_le_loopGrassmannianCurveTangentSpan
      (fun _ _ ↦ D.isConstantLoopStable_rootHom_positiveLoopOrbitClosure _ _)
      (fun _ _ _ ↦ D.range_affineRootCurve_le_positiveLoopOrbitClosure hmem)
      (fun _ _ _ ↦ D.range_affineRootCurve_le_positiveLoopOrbitClosure hmem) hy
  · rw [cartanCurveTangentSpan_eq_bot_of_notMem_saturatedSet hy hmem]
    exact bot_le

end TauCeti.SplitMaximalTorus.RootGroups
