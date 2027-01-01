/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.BaseChange.PointsAction
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Over
import TauCeti.Algebra.AlgebraicGroup.Borel.Normalizer
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BaseChange.Ideals
import TauCeti.Algebra.AlgebraicGroup.Smooth.BaseChange

/-!
# Normalizers of parabolic subgroups and of their Levi subgroups over a field

Let `G` be a smooth geometrically connected affine group over a field `k`. A parabolic subgroup `P`
of `G` is its own normalizer on rational points: if `g ∈ G(k)` satisfies `g P g⁻¹ = P`, then
`g ∈ P(k)`. This follows from the case of an algebraically closed field, since a point of `G(k)`
lies in `P(k)` if it lies in `P` over an algebraic closure.

Let moreover `λ` be a cocharacter of `G` over `k` such that the dynamic subgroup `P(λ)` is
parabolic, and let `L / k` be a field extension. A point of `G(L)` that normalizes both `P(λ)_L` and
its Levi subgroup `Z(λ)_L` lies in `Z(λ)`. So the stabilizer of the pair `(P(λ)_L, Z(λ)_L)` in
`G(L)` is `Z(λ)(L)`.

## Main results

* `TauCeti.HopfIdeal.IsParabolicOver.conjugate_eq_self_iff`: parabolic subgroups over a field are
  self-normalizing on rational points.
* `TauCeti.HopfIdeal.IsParabolicOver.mem_quotientPointsSubgroup_leviDefiningHopfIdeal`: the
  stabilizer of the pair `(P(λ)_L, Z(λ)_L)` is contained in `Z(λ)(L)`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Theorem 11.16.
* J. S. Milne, *Algebraic Groups* (2017), Corollary 17.49.
* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open CategoryTheory WithConv TauCeti.Cocharacter TauCeti.CommHopfAlgCat

universe u

namespace TauCeti.HopfIdeal.IsParabolicOver

/-- **Parabolic subgroups over a field are self-normalizing** on rational points. Let `P` be a
parabolic subgroup of a smooth geometrically connected affine group over a field `k`. A point
`g ∈ G(k)` satisfies `g P g⁻¹ = P` exactly when `g ∈ P(k)`. -/
theorem conjugate_eq_self_iff {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k}
    [Algebra.Smooth k H] (hH : geometricallyConnectedCommHopfAlgProperty k H)
    {P : HopfIdeal k H} (hP : IsParabolicOver k H P) {g : WithConv (H →ₐ[k] k)} :
    P.conjugate g = P ↔ g ∈ quotientPointsSubgroup H P (CommAlgCat.of k k) := by
  refine ⟨fun hg ↦ ?_, P.conjugate_eq_self_of_mem_quotientPointsSubgroup⟩
  let Ω := AlgebraicClosure k
  have := (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace_baseChange k Ω H).mp hH
  obtain ⟨B, hB, hPB⟩ := (hP.geometricFiber Ω).exists_le_isBorelOverAlgClosed
  have hgΩ := (baseChangeHopfIdeal_conjugate_eq_smul (L := Ω) P g).symm.trans
    (congrArg (baseChangeHopfIdeal (K := Ω)) hg)
  rw [smul_hopfIdeal_def] at hgΩ
  have h := (hB.conjugate_eq_self_iff_of_le_of_smooth_of_connectedSpace hPB _).mp hgΩ
  exact (mapValue_mem_quotientPointsSubgroup_iff H P (algebraMap k Ω).injective g).mp
    ((mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem (K := Ω) (R := Ω) P _).mpr h)

/-- **The normalizer of a parabolic subgroup and its Levi subgroup.** Let `G` be a smooth
geometrically connected affine group over a field `k` and let `λ` be a cocharacter of `G` over `k`
such that `P(λ)` is parabolic. For a field extension `L / k`, a point `g ∈ G(L)` that normalizes
`P(λ)_L` and `Z(λ)_L` lies in `Z(λ)(L)`. -/
theorem mem_quotientPointsSubgroup_leviDefiningHopfIdeal {k H L : Type u} [Field k] [Field L]
    [Algebra k L] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
    (hH : geometricallyConnectedCommHopfAlgProperty k (.of k H))
    {l : H →ₐc[k] LaurentPolynomial k}
    (hP : IsParabolicOver k (.of k H) (parabolicDefiningHopfIdeal l))
    {g : WithConv (H →ₐ[k] L)}
    (hgP : g • baseChangeHopfIdeal (K := L) (H := .of k H) (parabolicDefiningHopfIdeal l) =
      baseChangeHopfIdeal (K := L) (H := .of k H) (parabolicDefiningHopfIdeal l))
    (hgM : g • baseChangeHopfIdeal (K := L) (H := .of k H) (leviDefiningHopfIdeal l) =
      baseChangeHopfIdeal (K := L) (H := .of k H) (leviDefiningHopfIdeal l)) :
    g ∈ quotientPointsSubgroup (.of k H) (leviDefiningHopfIdeal l) (CommAlgCat.of k L) := by
  rw [smul_hopfIdeal_def] at hgP hgM
  have hg := (conjugate_eq_self_iff (hH.baseChange k L _) (hP.baseChange L)).mp hgP
  rw [baseChangeHopfIdeal_parabolicDefiningHopfIdeal] at hg
  rw [baseChangeHopfIdeal_leviDefiningHopfIdeal] at hgM
  refine (mem_quotientPointsSubgroup_iff_baseChangePointsMulEquiv_mem (H := .of k H) (K := L)
    (R := L) _ g).mpr ?_
  rw [baseChangeHopfIdeal_leviDefiningHopfIdeal]
  rw [quotientPointsSubgroup_parabolicDefiningHopfIdeal] at hg
  rw [quotientPointsSubgroup_leviDefiningHopfIdeal]
  exact (BialgHom.conjugate_leviDefiningHopfIdeal_eq_self_iff _ hg).mp hgM

end TauCeti.HopfIdeal.IsParabolicOver
