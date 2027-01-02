/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
public import TauCeti.Algebra.AlgebraicGroup.Frobenius.FiniteField
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.AlgHom
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsSepClosed
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.Conjugation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Descent
import TauCeti.AlgebraicGeometry.GroupScheme.Lang.Affine
import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Closed subgroups over a finite field and Lang's theorem

Let `k` be a finite field, `K` an algebraic extension of `k` and `σ` the Frobenius automorphism of
`K` over `k`. Let `G = Spec H` be an affine group over `k`. The automorphism `σ` acts on the closed
subgroups of `G_K`, and the ones defined over `k` are exactly the fixed ones. Lang's theorem turns
statements about conjugacy under `G(K)` into statements over `k`.

* *Existence.* Assume in addition that `K` is separably closed. Let `N` be a closed subgroup of
  `G_K` such that `σ(N)` is conjugate to `N` by a `K`-point of a geometrically connected closed
  subgroup `S` of `G`. Then some conjugate of `N` by a `K`-point of `S` is defined over `k`. More
  generally, if one `K`-point of `S` conjugates every member of a family of closed subgroups to its
  transform under `σ`, then one `K`-point of `S` conjugates all of them to subgroups defined over
  `k`.
* *Conjugacy.* Let `N` and `N'` be closed subgroups of `G` that are conjugate under `G(K)`. If the
  `K`-points normalizing `N` are the points of a geometrically connected closed subgroup of `G`,
  then `N` and `N'` are conjugate under `G(k)`.

Both are instances of the principle that a homogeneous space of a connected group over a finite
field has a rational point, and that the group of rational points acts transitively on the rational
points if the stabilizers are connected.

Closed subgroups are cut out by Hopf ideals, with the order reversed, and `I.conjugate g` cuts out
`g N g⁻¹` when `I` cuts out `N`. No finiteness hypothesis on `H` is needed.

## Main results

* `TauCeti.FiniteField.existsUnique_baseChangeHopfIdeal_eq_iff_mapScalarsHopfIdeal_eq`: a closed
  subgroup of `G_K` is defined over `k` exactly when it is fixed by the Frobenius.
* `TauCeti.FiniteField.mapScalarsHopfIdeal_frobenius_conjugate`: the Frobenius carries `g N g⁻¹`
  to `F(g) σ(N) F(g)⁻¹`.
* `TauCeti.FiniteField.exists_baseChangeHopfIdeal_eq_conjugate`: the existence statement.
* `TauCeti.FiniteField.exists_conjugate_eq_of_baseChangeHopfIdeal_conjugate_eq`: the conjugacy
  statement.

## References

* S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), 555-563.
* R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters*, §1.17.
* F. Digne and J. Michel, *Representations of Finite Groups of Lie Type*, 2nd ed., §4.2.
-/

public section

open WithConv
open _root_.FiniteField (frobeniusAlgEquivOfAlgebraic)
open scoped TensorProduct

namespace TauCeti.FiniteField

universe u

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k}
  {K : Type u} [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]

/-- **A closed subgroup of `G_K` is defined over the finite field `k` exactly when it is fixed by
the Frobenius automorphism of `K`.** It then comes from a unique closed subgroup of `G`. -/
theorem existsUnique_baseChangeHopfIdeal_eq_iff_mapScalarsHopfIdeal_eq [Fintype k]
    (I : HopfIdeal K (CommHopfAlgCat.baseChange (K := K) H)) :
    (∃! J : HopfIdeal k H, CommHopfAlgCat.baseChangeHopfIdeal (K := K) J = I) ↔
      CommHopfAlgCat.mapScalarsHopfIdeal (frobeniusAlgEquivOfAlgebraic k K : K →ₐ[k] K) I = I := by
  refine ⟨?_, fun h ↦
    (CommHopfAlgCat.existsUnique_baseChangeHopfIdeal_eq_iff_of_forall_apply_eq_imp_mem_range
      (fun x hx ↦ (pow_natCard_eq_self_iff_mem_range_algebraMap x).mp (by simpa using hx)) I).mpr
        h.le⟩
  rintro ⟨J, rfl, -⟩
  exact CommHopfAlgCat.mapScalarsHopfIdeal_baseChangeHopfIdeal _ J

/-- The Frobenius automorphism of `K` carries the conjugate of a closed subgroup of `G_K` by
`g ∈ G(K)` to the conjugate by `F(g)` of the transported subgroup. -/
theorem mapScalarsHopfIdeal_frobenius_conjugate [Fintype k]
    (I : HopfIdeal K (CommHopfAlgCat.baseChange (K := K) H)) (g : WithConv (H →ₐ[k] K)) :
    CommHopfAlgCat.mapScalarsHopfIdeal (frobeniusAlgEquivOfAlgebraic k K : K →ₐ[k] K)
        (I.conjugate (AlgHom.baseChangePointsMulEquiv g)) =
      (CommHopfAlgCat.mapScalarsHopfIdeal
        (frobeniusAlgEquivOfAlgebraic k K : K →ₐ[k] K) I).conjugate
          (AlgHom.baseChangePointsMulEquiv (frobeniusPoints k 1 g)) := by
  have hg : AlgHom.mapValue (frobeniusAlgEquivOfAlgebraic k K : K →ₐ[k] K) g =
      frobeniusPoints k 1 g := by
    ext a
    simp
  rw [CommHopfAlgCat.mapScalarsHopfIdeal_conjugate, hg]

/-- **Closed subgroups conjugate to their Frobenius transforms.** Let `S` be a geometrically
connected closed subgroup of an affine group `G` over a finite field `k`, let `K` be a separably
closed algebraic extension of `k`, and let `N i` be a family of closed subgroups of `G_K`, cut out
by the Hopf ideals `I i`. If one `K`-point `g` of `S` conjugates every `N i` to its transform under
the Frobenius automorphism of `K`, then one `K`-point of `S` conjugates every `N i` to a closed
subgroup defined over `k`. -/
theorem exists_baseChangeHopfIdeal_eq_conjugate [Fintype k] [IsSepClosed K] {ι : Type*}
    {S : HopfIdeal k H}
    (hS : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient H S))
    {I : ι → HopfIdeal K (CommHopfAlgCat.baseChange (K := K) H)}
    {g : WithConv (K ⊗[k] H →ₐ[K] K)}
    (hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup _
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) S) (.of K K))
    (hI : ∀ i, (I i).conjugate g =
      CommHopfAlgCat.mapScalarsHopfIdeal (frobeniusAlgEquivOfAlgebraic k K : K →ₐ[k] K) (I i)) :
    ∃ x : WithConv (K ⊗[k] H →ₐ[K] K),
      x ∈ CommHopfAlgCat.quotientPointsSubgroup _
        (CommHopfAlgCat.baseChangeHopfIdeal (K := K) S) (.of K K) ∧
      ∃ J : ι → HopfIdeal k H,
        ∀ i, CommHopfAlgCat.baseChangeHopfIdeal (K := K) (J i) = (I i).conjugate x := by
  obtain ⟨g, rfl⟩ := AlgHom.baseChangePointsMulEquiv.surjective g
  -- By Lang's theorem for `S`, there is `x ∈ S(K)` with `F(x) g = x`.
  obtain ⟨x, hx, hxg⟩ := exists_mem_quotientPointsSubgroup_inv_mul_frobeniusPoints_eq S hS
    (inv_mem ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem S g).mpr
      hg))
  have hstable (i) : CommHopfAlgCat.mapScalarsHopfIdeal
      (frobeniusAlgEquivOfAlgebraic k K : K →ₐ[k] K)
      ((I i).conjugate (AlgHom.baseChangePointsMulEquiv x)) =
        (I i).conjugate (AlgHom.baseChangePointsMulEquiv x) := by
    rw [mapScalarsHopfIdeal_frobenius_conjugate, ← hI, ← HopfIdeal.conjugate_mul, ← map_mul,
      eq_mul_of_inv_mul_eq hxg, inv_mul_cancel_right]
  choose J hJ _ using fun i ↦
    (existsUnique_baseChangeHopfIdeal_eq_iff_mapScalarsHopfIdeal_eq _).mpr (hstable i)
  exact ⟨_, (CommHopfAlgCat.mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem S x).mp hx,
    J, hJ⟩

/-- **Conjugacy over a finite field from conjugacy over an extension.** Let `N` and `N'` be closed
subgroups of an affine group `G` over a finite field `k`, cut out by `I` and `J`, which are
conjugate under `G(K)` for an algebraic extension `K` of `k`. Suppose that the `K`-points of `G`
normalizing `N` are the `K`-points of a geometrically connected closed subgroup `M` of `G`. Then `N`
and `N'` are conjugate under `G(k)`. -/
theorem exists_conjugate_eq_of_baseChangeHopfIdeal_conjugate_eq [Finite k] {I J M : HopfIdeal k H}
    (hM : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient H M))
    (hIM : ∀ n : WithConv (K ⊗[k] H →ₐ[K] K),
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I).conjugate n =
          CommHopfAlgCat.baseChangeHopfIdeal I ↔
        n ∈ CommHopfAlgCat.quotientPointsSubgroup _
          (CommHopfAlgCat.baseChangeHopfIdeal (K := K) M) (.of K K))
    (h : ∃ g, (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I).conjugate g =
      CommHopfAlgCat.baseChangeHopfIdeal J) :
    ∃ g, I.conjugate g = J := by
  have := Fintype.ofFinite k
  obtain ⟨g, hg⟩ := h
  obtain ⟨g, rfl⟩ := AlgHom.baseChangePointsMulEquiv.surjective g
  -- Both `g` and `F(g)` conjugate `N` to `N'`, so the coset `g M(K)` is stable under `F`.
  have hF := congrArg
    (CommHopfAlgCat.mapScalarsHopfIdeal (frobeniusAlgEquivOfAlgebraic k K : K →ₐ[k] K)) hg
  rw [mapScalarsHopfIdeal_frobenius_conjugate,
    CommHopfAlgCat.mapScalarsHopfIdeal_baseChangeHopfIdeal,
    CommHopfAlgCat.mapScalarsHopfIdeal_baseChangeHopfIdeal] at hF
  obtain ⟨g₀, hg₀⟩ := exists_inv_mul_mapValue_ofId_mem_of_inv_mul_frobeniusPoints_mem M hM
    (g := g) ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem M _).mpr
      ((hIM _).mp (by
        rw [map_mul, map_inv, HopfIdeal.conjugate_mul, hF, ← hg,
          HopfIdeal.conjugate_inv_conjugate])))
  -- A rational point `g₀` of this coset conjugates `N` to `N'`.
  have h := (hIM _).mpr
    ((CommHopfAlgCat.mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem M _).mp hg₀)
  refine ⟨g₀, CommHopfAlgCat.baseChangeHopfIdeal_injective (K := K) ?_⟩
  rw [map_mul, map_inv, HopfIdeal.conjugate_mul] at h
  rw [CommHopfAlgCat.baseChangeHopfIdeal_conjugate, ← hg, AlgHom.pointsBaseChange_apply,
    ← HopfIdeal.conjugate_conjugate_inv (HopfIdeal.conjugate _ _)
      (AlgHom.baseChangePointsMulEquiv g), h]

end TauCeti.FiniteField
