/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Sl2
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint.Points
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.PointCentralizer
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Exponential

/-!
# Conjugacy of `sl₂` triples by points commuting with a given set

Let `G` be an affine group over a field `k` of characteristic zero with finite-dimensional Lie
algebra. By Kostant's theorem two `sl₂` triples `(h, e, f)` and `(h', e, f')` in `Lie(G)` with the
same nilpotent element are conjugate under the centralizer of `e`. If `h` and `h'` are fixed by the
adjoint action of a set `S` of rational points, then the conjugating point can be chosen to commute
with `S`, and to lie in any given closed subgroup whose Lie algebra contains `h` and `h'`.

This is the uniqueness half of the equivariant Jacobson–Morozov theorem.

## Main results

* `IsSl2Triple.exists_mem_quotientPointsSubgroup_forall_commute_adjointRepresentation_eq`: the
  equivariant conjugacy theorem.

## References

* B. H. Gross, M. Reeder, *Arithmetic invariants of discrete Langlands parameters*, Duke Math. J.
  **154** (2010), 431–508, Lemma 2.1.
* B. Kostant, *The principal three-dimensional subgroup and the Betti numbers of a complex simple
  Lie group*, Amer. J. Math. **81** (1959), 973–1032, §3.
-/

public section

open TauCeti WithConv

namespace IsSl2Triple

universe u

attribute [local instance] Derivation.adjointComodule

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Module.Finite k (Bialgebra.CotangentSpace k H)]
  {h h' e f f' : Derivation k H (Bialgebra.CounitAlgebra k H k)}

/-- **Equivariant conjugacy of `sl₂` triples.** Let `(h, e, f)` and `(h', e, f')` be `sl₂` triples
in `Lie(G)` such that the adjoint action of every element of a set `S` of rational points fixes `h`
and `h'`. Then a rational point that commutes with `S` carries the first triple to the second. It
can be taken in any closed subgroup whose Lie algebra contains `h` and `h'`. -/
theorem exists_mem_quotientPointsSubgroup_forall_commute_adjointRepresentation_eq
    (t : IsSl2Triple h e f) (t' : IsSl2Triple h' e f') {S : Set (WithConv (H →ₐ[k] k))}
    (hh : ∀ s ∈ S, Derivation.adjointRepresentation k H k s h = h)
    (hh' : ∀ s ∈ S, Derivation.adjointRepresentation k H k s h' = h')
    {J : HopfIdeal k H} (hhJ : h ∈ J.lieSubalgebra (B := k))
    (hhJ' : h' ∈ J.lieSubalgebra (B := k)) :
    ∃ g ∈ CommHopfAlgCat.quotientPointsSubgroup (.of k H) J (CommAlgCat.of k k),
      (∀ s ∈ S, Commute s g) ∧ Derivation.adjointRepresentation k H k g e = e ∧
        Derivation.adjointRepresentation k H k g h = h' ∧
        Derivation.adjointRepresentation k H k g f = f' := by
  let c := (Derivation.cotangentDualLieEquiv (R := k) (H := H)).symm
  -- Both neutral elements lie in the Lie algebra of the centralizer of `S` in the subgroup of `J`.
  have hmem {x : Derivation k H (Bialgebra.CounitAlgebra k H k)}
      (hxJ : x ∈ J.lieSubalgebra (B := k))
      (hx : ∀ s ∈ S, Derivation.adjointRepresentation k H k s x = x) :
      Derivation.cotangentDualLieEquiv (c x) ∈
        (J ⊔ HopfIdeal.pointCentralizer S).lieSubalgebra (B := k) := by
    rw [LieEquiv.apply_symm_apply, HopfIdeal.mem_lieSubalgebra_sup_iff,
      HopfIdeal.mem_lieSubalgebra_pointCentralizer_iff]
    exact ⟨hxJ, hx⟩
  obtain ⟨g, hg, hge, hgh, hgf⟩ :=
    (t.mapLieEquiv c).exists_mem_quotientPointsSubgroup_basePointsRepresentation_eq_of_h_mem
      (t'.mapLieEquiv c) (hmem hhJ hh) (hmem hhJ' hh')
  rw [CommHopfAlgCat.quotientPointsSubgroup_sup, Subgroup.mem_inf,
    HopfIdeal.quotientPointsSubgroup_pointCentralizer, Subgroup.mem_centralizer_iff] at hg
  have hAd {x y : Derivation k H (Bialgebra.CounitAlgebra k H k)}
      (hxy : Comodule.basePointsRepresentation (Module.Dual k (Bialgebra.CotangentSpace k H)) g
        (c x) = c y) : Derivation.adjointRepresentation k H k g x = y := by
    rw [Derivation.basePointsRepresentation_cotangentDualLieEquiv_symm] at hxy
    rw [Derivation.adjointRepresentation_apply,
      Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm]
    exact c.injective hxy
  exact ⟨g, hg.1, hg.2, hAd hge, hAd hgh, hAd hgf⟩

end IsSl2Triple
