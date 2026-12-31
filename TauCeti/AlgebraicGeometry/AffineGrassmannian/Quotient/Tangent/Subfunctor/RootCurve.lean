/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RootVector
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.CurveThroughPoint
public import TauCeti.AlgebraicGeometry.AffineGrassmannian.Quotient.Tangent.Subfunctor.Weight
import TauCeti.Algebra.Algebra.Tower

/-!
# Derivatives of affine root curves in subfunctors of the loop Grassmannian

Let `G` be an affine group of finite type over a commutative ring `k`, with a split maximal torus
`T` and a system of root groups `x_i : 𝔾ₐ → G` for a root datum `P`. For a coweight `y` the affine
root curve `a ↦ t^y x_i(t⁻ʲ a)` in the loop Grassmannian `Gr_G` passes through `t^y`, and its
derivative is `t^(⟨α_i, y⟩ - j) X_i`, for the root vector `X_i`
(`TauCeti.SplitMaximalTorus.RootGroups.affineRootCurve_app_inr`). This file shows that a subfunctor
`Z` of `Gr_G` which contains suitable affine root curves has the vectors `tⁿ X_i` among the
derivatives of its formal curves through `t^y`, and the vectors `t⁻ⁿ H_i` in the span of these
derivatives, for the coroot vectors `H_i`.

The vectors `t⁻ⁿ H_i` are not derivatives of affine root curves. They come from conjugation by a
constant loop. Assume `0 ≤ ⟨α_i, y⟩`. Then the constant loop `x_{-i}(1)` fixes `t^y`, so its adjoint
action preserves the curve span of `Z` at `t^y` if `Z` is stable under `x_{-i}`. Since
`Ad(x_{-i}(1)) X_i = X_i - H_i - X_{-i}`, the span contains `t⁻ⁿ H_i` as soon as it contains
`t⁻ⁿ X_i` and `t⁻ⁿ X_{-i}`. If `⟨α_i, y⟩ ≤ 0`, exchange `α_i` and `-α_i`. This argument does not
decompose the span into weight spaces of `T`, so it does not need enough points of `T` over `k`.

## Main results

* `TauCeti.SplitMaximalTorus.single_smul_corootVector_mem_adTangentValuedIn`: the loop `t^y` acts
  trivially on the coroot vectors.

The following declarations are in the namespace `TauCeti.SplitMaximalTorus.RootGroups`.

* `single_smul_rootVector_mem_loopGrassmannianCurveTangents`: the derivatives of an affine root
  curve in `Z`.
* `single_neg_smul_corootVector_mem_loopGrassmannianCurveTangentSpan_of_nonneg`: the vectors
  `t⁻ⁿ H_i` in the curve span of `Z`, if `0 ≤ ⟨α_i, y⟩` and `Z` is stable under `x_{-i}`.
* `single_neg_smul_corootVector_mem_loopGrassmannianCurveTangentSpan`: the same for every `y`, if
  `Z` is stable under `x_i` and `x_{-i}`.
* `single_neg_smul_corootVector_mem_loopGrassmannianCurveTangentSpan_of_le_saturatedStringLength`:
  the same if `Z` contains the affine root curves up to the string lengths of `y` for a coweight
  `μ`, and `n` is at most the string lengths in the directions `±α_i`.
* `single_smul_rootVector_mem_loopGrassmannianCurveTangents_schubertSubfunctor` and
  `single_neg_smul_corootVector_mem_loopGrassmannianCurveTangentSpan_schubertSubfunctor`: the case
  of the subfunctor `Gr_{≤μ}`.

## References

* M. Kisin, G. Pappas and R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Forum Math. Pi 14 (2026), e14, §4.2.1 for the root directions, and §4.3.1 and
  (4.3.6) for the Cartan directions. They take the component of weight `1` of a conjugate of a root
  direction, where this file subtracts the other two components.
-/

public section

open CategoryTheory Opposite RootPairing WithConv TrivSqZeroExt TauCeti.AdditiveGroup
  TauCeti.Cocharacter TauCeti.FunctorOfPoints TauCeti.HopfAlgebra
open scoped DualNumber LaurentSeries PowerSeries

-- The coefficientwise `k`-algebra structure on Laurent series, as in `loopGroup`.
attribute [local instance 1100] HahnSeries.instAlgebra

universe u v w

namespace TauCeti.SplitMaximalTorus

/-- **The loop `t^y` acts trivially on the coroot vectors.** If all `a tᵐ` with `a ∈ k` lie in the
submodule `V` of `k⸨t⸩`, then the vectors `a tᵐ H_i` lie in `Ad(t^y) Lie(G)(V)`. -/
theorem single_smul_corootVector_mem_adTangentValuedIn {k : Type u} [CommRing k]
    {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ} (T : SplitMaximalTorus k H r)
    {ι : Type v} {Y : Type w} [AddCommGroup Y] (P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y)
    (y : Y) (i : ι) {V : Submodule k k⸨X⸩} {m : ℤ} (hV : ∀ c : k, HahnSeries.single m c ∈ V)
    (a : k) :
    (HahnSeries.single m a : k⸨X⸩) •
        Derivation.mapValue (Algebra.ofId k k⸨X⸩) (T.corootVector P i) ∈
      Bialgebra.adTangentValuedIn (loopPoint k (T.cocharacter P y)) V := by
  rw [Bialgebra.mem_adTangentValuedIn_iff, cocharacter_def,
    ← BialgHom.mapDomain_loopPoint_cocharacter_id, ← map_inv, ← Derivation.adRepresentation_apply,
    map_smul, Derivation.adRepresentation_apply, adDerivation_mapDomain_mapValue_corootVector,
    Bialgebra.mem_tangentValuedIn_iff]
  intro h
  rw [← IsScalarTower.toAlgHom_eq_ofId, Derivation.algEquivSelf_single_smul_mapValue_toAlgHom_apply]
  exact hV _

namespace RootGroups

variable {k : Type u} [CommRing k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] {r : ℕ}
variable {ι : Type v} {Y : Type w} [AddCommGroup Y]
variable {T : SplitMaximalTorus k H r} {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}
  (D : T.RootGroups P) {Z : Subfunctor (loopGrassmannian k H).obj} {y : Y} {i : ι}

/-- **The derivatives of an affine root curve.** If `Z` contains the affine root curve
`a ↦ t^y x_i(t⁻ʲ a)`, then for every `a ∈ k` the vector `a t^(⟨α_i, y⟩ - j) X_i` is the derivative
of a formal curve in `Z` through `t^y`. -/
theorem single_smul_rootVector_mem_loopGrassmannianCurveTangents {j : ℤ}
    (h : Subfunctor.range (D.affineRootCurve y i j) ≤ Z) (a : k) :
    (HahnSeries.single (P.toLinearMap (P.root i) y - j) a : k⸨X⸩) •
        Derivation.mapValue (Algebra.ofId k k⸨X⸩) (D.rootVector i) ∈
      loopGrassmannianCurveTangents Z
        (loopGrassmannianClass (loopPoint k (T.cocharacter P y))) := by
  let γ (R : Type u) [CommRing R] [Algebra k R] (c : R) : LoopGrassmannianPoints k H R :=
    (D.affineRootCurve y i j).app (op (op (.of k R))) (ULift.up c)
  -- The formal curve is the point of the affine root curve with parameter `a X`.
  have hX : PowerSeries.aevalOfPowEqZero ε DualNumber.eps_pow_two
      (a • (PowerSeries.X : k⟦X⟧)) = (inr a : k[ε]) := by
    rw [map_smul, PowerSeries.aevalOfPowEqZero_X]
    ext <;> simp
  have hγ : loopGrassmannianMapValue (PowerSeries.aevalOfPowEqZero ε DualNumber.eps_pow_two)
      (γ k⟦X⟧ (a • PowerSeries.X)) = γ k[ε] (inr a) := by
    rw [loopGrassmannianMapValue_def, ← NatTrans.naturality_apply]
    -- `exact`, not `rw`: the affine line sends a homomorphism to the underlying map only after
    -- unfolding.
    exact congrArg (γ k[ε]) hX
  refine mem_loopGrassmannianCurveTangents_iff.2 ⟨γ k⟦X⟧ (a • PowerSeries.X), h _ ⟨_, rfl⟩, ?_⟩
  rw [hγ]
  refine (D.affineRootCurve_app_inr y i j (.of k k) a).trans ?_
  rw [loopGrassmannianDeformation_loopGrassmannianClass, mapValue_loopPoint, mapValue_rootVector,
    loopGrassmannianClass_def]

/-- **Cartan directions from conjugated root curves, for `0 ≤ ⟨α_i, y⟩`.** Let `Z` be stable under
the root group `x_{-i}`, regarded as a group of constant loops, and assume that `Z` contains the
affine root curves through `t^y` with derivatives `t⁻ⁿ X_i` and `t⁻ⁿ X_{-i}`. Then `a t⁻ⁿ H_i` lies
in the span of the derivatives of formal curves in `Z` through `t^y`, for every `a ∈ k`. -/
theorem single_neg_smul_corootVector_mem_loopGrassmannianCurveTangentSpan_of_nonneg {n : ℤ}
    (hZ : IsConstantLoopStable (D.rootHom (P.reflectionPerm i i)).hom Z)
    (hi : 0 ≤ P.toLinearMap (P.root i) y)
    (h : Subfunctor.range (D.affineRootCurve y i (P.toLinearMap (P.root i) y + n)) ≤ Z)
    (h' : Subfunctor.range (D.affineRootCurve y (P.reflectionPerm i i)
      (n - P.toLinearMap (P.root i) y)) ≤ Z) (a : k) :
    (HahnSeries.single (-n) a : k⸨X⸩) •
        Derivation.mapValue (Algebra.ofId k k⸨X⸩) (T.corootVector P i) ∈
      loopGrassmannianCurveTangentSpan Z
        (loopGrassmannianClass (loopPoint k (T.cocharacter P y))) := by
  have hneg : P.toLinearMap (P.root (P.reflectionPerm i i)) y = -P.toLinearMap (P.root i) y := by
    simp
  have hX := subset_loopGrassmannianCurveTangentSpan
    (D.single_smul_rootVector_mem_loopGrassmannianCurveTangents h a)
  have hX' := subset_loopGrassmannianCurveTangentSpan
    (D.single_smul_rootVector_mem_loopGrassmannianCurveTangents h' a)
  rw [sub_add_cancel_left] at hX
  rw [hneg, show -P.toLinearMap (P.root i) y - (n - P.toLinearMap (P.root i) y) = -n by ring] at hX'
  -- The constant loop `x_{-i}(1)` fixes `t^y`.
  have hp : AlgHom.mapValue (IsScalarTower.toAlgHom k k k⸨X⸩)
      (BialgHom.mapDomain (D.rootHom (P.reflectionPerm i i)).hom
        ((gaPointsMulEquiv (R := k)).symm (.ofAdd 1))) =
      D.rootPoints (P.reflectionPerm i i) (.ofAdd (algebraMap k k⸨X⸩ 1)) := by
    rw [← rootPoints_ofAdd, mapValue_rootPoints, IsScalarTower.toAlgHom_apply]
  have hAd := hZ.adDerivation_mem_loopGrassmannianCurveTangentSpan (by
    rw [hp]
    exact D.rootPoints_algebraMap_smul_loopGrassmannianClass_loopPoint
      (by rw [hneg]; exact neg_nonpos.mpr hi) 1) hX
  rw [hp, map_one, ← Derivation.adRepresentation_apply, map_smul, Derivation.adRepresentation_apply,
    adDerivation_opposite_rootPoints_rootVector, one_smul, one_pow, one_smul, smul_sub,
    smul_sub] at hAd
  convert sub_mem (sub_mem hX hX') hAd using 1
  abel

/-- **Cartan directions from conjugated root curves.** This is
`single_neg_smul_corootVector_mem_loopGrassmannianCurveTangentSpan_of_nonneg` without the condition
on `⟨α_i, y⟩`. Let `Z` be stable under the root groups `x_i` and `x_{-i}`, regarded as groups of
constant loops, and assume that `Z` contains the affine root curves through `t^y` with derivatives
`t⁻ⁿ X_i` and `t⁻ⁿ X_{-i}`. Then `a t⁻ⁿ H_i` lies in the span of the derivatives of formal curves in
`Z` through `t^y`, for every `a ∈ k`. -/
theorem single_neg_smul_corootVector_mem_loopGrassmannianCurveTangentSpan {n : ℤ}
    (hZ : IsConstantLoopStable (D.rootHom i).hom Z)
    (hZ' : IsConstantLoopStable (D.rootHom (P.reflectionPerm i i)).hom Z)
    (h : Subfunctor.range (D.affineRootCurve y i (P.toLinearMap (P.root i) y + n)) ≤ Z)
    (h' : Subfunctor.range (D.affineRootCurve y (P.reflectionPerm i i)
      (n - P.toLinearMap (P.root i) y)) ≤ Z) (a : k) :
    (HahnSeries.single (-n) a : k⸨X⸩) •
        Derivation.mapValue (Algebra.ofId k k⸨X⸩) (T.corootVector P i) ∈
      loopGrassmannianCurveTangentSpan Z
        (loopGrassmannianClass (loopPoint k (T.cocharacter P y))) := by
  obtain hi | hi := le_total 0 (P.toLinearMap (P.root i) y)
  · exact D.single_neg_smul_corootVector_mem_loopGrassmannianCurveTangentSpan_of_nonneg
      hZ' hi h h' a
  · -- Exchange `α_i` and `-α_i`, which replaces `H_i` by `-H_i`.
    have hneg : P.toLinearMap (P.root (P.reflectionPerm i i)) y =
        -P.toLinearMap (P.root i) y := by simp
    have hii : P.reflectionPerm (P.reflectionPerm i i) (P.reflectionPerm i i) = i := by simp
    have := D.single_neg_smul_corootVector_mem_loopGrassmannianCurveTangentSpan_of_nonneg
      (i := P.reflectionPerm i i) (n := n) (by rwa [hii])
      (by rw [hneg]; exact neg_nonneg.mpr hi) (by rwa [hneg, neg_add_eq_sub])
      (by rwa [hii, hneg, sub_neg_eq_add, add_comm]) a
    simpa using this

variable {b : P.Base} {μ : Y}

/-- **Cartan directions from affine root curves up to the string lengths.** Let `Z` be stable under
the root groups `x_i` and `x_{-i}`, regarded as groups of constant loops. Assume that `Z` contains
the affine root curves `a ↦ t^y x_i(t⁻ʲ a)` and `a ↦ t^y x_{-i}(t⁻ʲ a)` for all `j` up to the string
length of `y` in the direction `α_i` and `-α_i`, respectively. If `n` is at most both string
lengths, then `a t⁻ⁿ H_i` lies in the span of the derivatives of formal curves in `Z` through `t^y`,
for every `a ∈ k`. -/
theorem
    single_neg_smul_corootVector_mem_loopGrassmannianCurveTangentSpan_of_le_saturatedStringLength
    {n : ℤ} (hZ : IsConstantLoopStable (D.rootHom i).hom Z)
    (hZ' : IsConstantLoopStable (D.rootHom (P.reflectionPerm i i)).hom Z)
    (hcurve : ∀ j : ℤ, j ≤ P.flip.saturatedStringLength b.flip μ y i →
      Subfunctor.range (D.affineRootCurve y i j) ≤ Z)
    (hcurve' : ∀ j : ℤ, j ≤ P.flip.saturatedStringLength b.flip μ y (P.reflectionPerm i i) →
      Subfunctor.range (D.affineRootCurve y (P.reflectionPerm i i) j) ≤ Z)
    (hn : n ≤ P.flip.saturatedStringLength b.flip μ y i)
    (hn' : n ≤ P.flip.saturatedStringLength b.flip μ y (P.reflectionPerm i i)) (a : k) :
    (HahnSeries.single (-n) a : k⸨X⸩) •
        Derivation.mapValue (Algebra.ofId k k⸨X⸩) (T.corootVector P i) ∈
      loopGrassmannianCurveTangentSpan Z
        (loopGrassmannianClass (loopPoint k (T.cocharacter P y))) := by
  by_cases hy : y ∈ P.flip.saturatedSet b.flip μ
  · -- The two string lengths differ by `⟨α_i, y⟩`.
    have hk := saturatedStringLength_eq_add_reflectionPerm_self hy (i := i)
      (m := P.toLinearMap (P.root i) y) (by simp)
    rw [flip_reflectionPerm] at hk
    exact D.single_neg_smul_corootVector_mem_loopGrassmannianCurveTangentSpan hZ hZ'
      (hcurve _ (by omega)) (hcurve' _ (by omega)) a
  · -- One of the two string lengths is `0`, so the deformation of `t^y` by `t⁻ⁿ H_i` is constant.
    have hn0 : n ≤ 0 := by
      by_contra! h
      obtain ⟨m, hm | hm⟩ := (P.toLinearMap (P.root i) y).eq_nat_or_neg
      · exact hy <| mem_saturatedSet_of_saturatedStringLength_ne_zero
          (i := P.reflectionPerm i i) (m := m) (by simpa using hm) (by omega)
      · exact hy <| mem_saturatedSet_of_saturatedStringLength_ne_zero (i := i) (m := m)
          (by simpa using hm) (by omega)
    have h0 : loopGrassmannianClass (loopPoint k (T.cocharacter P y)) ∈
        Z.obj (op (op (.of k k))) := by
      rw [← constPt_self (loopGrassmannianClass (loopPoint k (T.cocharacter P y))),
        ← D.affineRootCurve_app_zero y i 0]
      exact hcurve 0 (by omega) _ ⟨_, rfl⟩
    exact adTangentValuedIn_lattice_le_loopGrassmannianCurveTangentSpan h0 <|
      T.single_smul_corootVector_mem_adTangentValuedIn P y i (fun c ↦ by
        rw [LaurentSeries.single_mem_lattice_iff]
        exact .inr (by omega)) a

/-- **Root directions of `Gr_{≤μ}`.** Let `y` lie in the saturated set of `μ`, and let `j` be at
most the string length of `y` in the direction `α_i`. Then `a t^(⟨α_i, y⟩ - j) X_i` is the
derivative of a formal curve in `Gr_{≤μ}` through `t^y`, for every `a ∈ k`. -/
theorem single_smul_rootVector_mem_loopGrassmannianCurveTangents_schubertSubfunctor {j : ℤ}
    (hy : y ∈ P.flip.saturatedSet b.flip μ)
    (hj : j ≤ P.flip.saturatedStringLength b.flip μ y i) (a : k) :
    (HahnSeries.single (P.toLinearMap (P.root i) y - j) a : k⸨X⸩) •
        Derivation.mapValue (Algebra.ofId k k⸨X⸩) (D.rootVector i) ∈
      loopGrassmannianCurveTangents (T.schubertSubfunctor b μ)
        (loopGrassmannianClass (loopPoint k (T.cocharacter P y))) :=
  D.single_smul_rootVector_mem_loopGrassmannianCurveTangents
    (D.range_affineRootCurve_le_schubertSubfunctor hy hj) a

include D in
/-- **Cartan directions of `Gr_{≤μ}`.** Let `y` lie in the saturated set of `μ`, and let `n` be at
most the string lengths of `y` in the directions `α_i` and `-α_i`. Then `a t⁻ⁿ H_i` lies in the span
of the derivatives of formal curves in `Gr_{≤μ}` through `t^y`, for every `a ∈ k`. -/
theorem single_neg_smul_corootVector_mem_loopGrassmannianCurveTangentSpan_schubertSubfunctor {n : ℤ}
    (hy : y ∈ P.flip.saturatedSet b.flip μ)
    (hn : n ≤ P.flip.saturatedStringLength b.flip μ y i)
    (hn' : n ≤ P.flip.saturatedStringLength b.flip μ y (P.reflectionPerm i i)) (a : k) :
    (HahnSeries.single (-n) a : k⸨X⸩) •
        Derivation.mapValue (Algebra.ofId k k⸨X⸩) (T.corootVector P i) ∈
      loopGrassmannianCurveTangentSpan (T.schubertSubfunctor b μ)
        (loopGrassmannianClass (loopPoint k (T.cocharacter P y))) :=
  D.single_neg_smul_corootVector_mem_loopGrassmannianCurveTangentSpan_of_le_saturatedStringLength
    (T.isConstantLoopStable_schubertSubfunctor b μ _)
    (T.isConstantLoopStable_schubertSubfunctor b μ _)
    (fun _ ↦ D.range_affineRootCurve_le_schubertSubfunctor hy)
    (fun _ ↦ D.range_affineRootCurve_le_schubertSubfunctor hy) hn hn' a

end RootGroups

end TauCeti.SplitMaximalTorus
