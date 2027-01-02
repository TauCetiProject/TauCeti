/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteType
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.LeviDecomposition.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical
public import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive
import TauCeti.Algebra.AlgebraicGroup.Connected.Extension
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap
import TauCeti.Algebra.AlgebraicGroup.LinearlyReductive.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.PseudoReductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Reductive.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Coconnected
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Connected
import TauCeti.Algebra.AlgebraicGroup.Unipotent.GeometricPoints
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.AffineQuotient
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Candidate
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Descent
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Quotient
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Splitting

/-!
# Existence and uniqueness of Levi decompositions

Let `P` be a closed subgroup of a finite-type affine group `G` over a field `k`, and consider Levi
decompositions `P = N ⋊ M` as in `TauCeti.HopfIdeal.IsLeviDecomposition`.

If `P` is geometrically connected, the unipotent part `N` is the unipotent radical of `P`: the
projection `P → N` shows that `N` is connected, and `P ⧸ N ≅ M` is reductive. This holds over every
field. The reductive part `M` is unique if `P` is reductive (`M = P`) or unipotent (`M = 1`), but
not in general. In what sense two choices of `M` are conjugate is not treated here.

In characteristic zero `P` has a Levi decomposition if and only if it is geometrically connected.
The base field need not be algebraically closed: the quotient of `P` by its unipotent radical is
reductive, hence linearly reductive, and extensions of linearly reductive groups by unipotent groups
split over `k`. In positive characteristic a Levi decomposition need not exist.

## Main declarations

* `TauCeti.FiniteTypeCommHopfAlgCat.exists_isComplement_unipotentRadicalDefiningIdeal`: in
  characteristic zero the unipotent radical has a complement.
* `linearlyReductive_coinvariants_unipotentRadical` and
  `linearlyReductive_quotient_of_isComplement_unipotentRadicalDefiningIdeal`, in the namespace
  `TauCeti.FiniteTypeCommHopfAlgCat`: in characteristic zero the quotient by the unipotent radical
  and every complement of the unipotent radical are linearly reductive.
* `TauCeti.HopfIdeal.IsLeviDecomposition.reductive_coinvariants`: `P ⧸ N` is reductive.
* `TauCeti.HopfIdeal.IsLeviDecomposition.geometricallyConnected_iff`: `P` is geometrically connected
  if and only if `N` is, and in characteristic zero both are
  (`TauCeti.HopfIdeal.IsLeviDecomposition.geometricallyConnected`).
* `TauCeti.HopfIdeal.IsLeviDecomposition.eq_unipotentRadical`: `N` is the unipotent radical of `P`.
* `TauCeti.HopfIdeal.isLeviDecomposition_iff_of_reductive` and
  `TauCeti.HopfIdeal.isLeviDecomposition_iff_of_smoothUnipotent`: the Levi decompositions of
  reductive and of unipotent subgroups.
* `TauCeti.HopfIdeal.exists_isLeviDecomposition_unipotentRadical` and
  `TauCeti.HopfIdeal.exists_isLeviDecomposition_iff`: existence in characteristic zero.

## References

* A. Borel, *Some finiteness properties of adele groups over number fields*, Publ. Math. IHÉS 16
  (1963), §1.13, p. 11.
* G. D. Mostow, *Fully reducible subgroups of algebraic groups*, Amer. J. Math. 78 (1956), 200–221.
* J. S. Milne, *Algebraic Groups* (2017), Theorem 16.33, pp. 335–336.
* G. J. McNinch, *Levi decompositions of a linear algebraic group*, Transform. Groups 15 (2010),
  §3.1.
-/

public section

open CategoryTheory WithConv

namespace TauCeti

universe u

variable {k : Type u} [Field k]

namespace FiniteTypeCommHopfAlgCat

/-- In characteristic zero the quotient of a finite-type affine group by its unipotent radical is
linearly reductive. The group need not be connected. -/
theorem linearlyReductive_coinvariants_unipotentRadical [CharZero k]
    (G : FiniteTypeCommHopfAlgCat.{u, u} k) :
    linearlyReductiveCommHopfAlgProperty k
      (coinvariants (isNormal_unipotentRadicalDefiningIdeal G)).obj := by
  have := HopfAlgebra.smooth_of_charZero k G
  let Q := coinvariants (isNormal_unipotentRadicalDefiningIdeal G)
  have hred (H : FiniteTypeCommHopfAlgCat.{u, u} (AlgebraicClosure k)) : IsReduced H :=
    HopfAlgebra.isReduced_of_charZero (AlgebraicClosure k) H
  have := hred (baseChange Q)
  -- `Q` has trivial unipotent radical, so its geometric identity component is reductive.
  exact (linearlyReductiveCommHopfAlgProperty_iff_reductive_identityComponent Q).mpr
    (reductive_identityComponent_of_unipotentRadicalDefiningIdeal_eq_augmentation _
      ((unipotentRadicalDefiningIdeal_baseChange_eq_augmentation_iff Q).mpr
        (unipotentRadicalDefiningIdeal_coinvariants_eq_augmentation G)))

/-- **Levi complements in characteristic zero.** The unipotent radical of a finite-type affine group
over a field of characteristic zero has a complement defined over that field. The group need not be
connected. -/
theorem exists_isComplement_unipotentRadicalDefiningIdeal [CharZero k]
    (G : FiniteTypeCommHopfAlgCat.{u, u} k) :
    ∃ J : HopfIdeal k G, (unipotentRadicalDefiningIdeal G).IsComplement J :=
  have := HopfAlgebra.smooth_of_charZero k G
  (isNormal_unipotentRadicalDefiningIdeal G).exists_isComplement_of_linearlyReductive
    (G := G.obj) ((smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent _).mp
      (smoothUnipotent_unipotentRadical G)).2 (linearlyReductive_coinvariants_unipotentRadical G)

/-- In characteristic zero a complement of the unipotent radical of a finite-type affine group is
linearly reductive. The group need not be connected. -/
theorem linearlyReductive_quotient_of_isComplement_unipotentRadicalDefiningIdeal [CharZero k]
    {G : FiniteTypeCommHopfAlgCat.{u, u} k} {J : HopfIdeal k G}
    (hJ : (unipotentRadicalDefiningIdeal G).IsComplement J) :
    linearlyReductiveCommHopfAlgProperty k (CommHopfAlgCat.quotient G.obj J) :=
  (linearlyReductiveCommHopfAlgProperty k).prop_of_iso
    (hJ.coinvariantsIso (isNormal_unipotentRadicalDefiningIdeal G))
    (linearlyReductive_coinvariants_unipotentRadical G)

end FiniteTypeCommHopfAlgCat

namespace HopfIdeal

variable {G : FiniteTypeCommHopfAlgCat.{u, u} k} {P N M : HopfIdeal k G}

namespace IsLeviDecomposition

/-- The quotient of `P` by the unipotent part of a Levi decomposition is isomorphic to the reductive
part, so it is reductive. -/
theorem reductive_coinvariants (h : P.IsLeviDecomposition N M) :
    reductiveCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.coinvariants (G := FiniteTypeCommHopfAlgCat.quotient G P)
        h.isNormal_map_mkQuotient) :=
  (reductiveCommHopfAlgProperty k).prop_of_iso
    (ObjectProperty.isoMk _ h.coinvariantsIso.symm) h.reductive

/-- A closed subgroup with a Levi decomposition is geometrically connected if and only if its
unipotent part is. In positive characteristic both can fail: a finite étale `p`-group is
unipotent. -/
theorem geometricallyConnected_iff (h : P.IsLeviDecomposition N M) :
    geometricallyConnectedCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G P).obj ↔
      geometricallyConnectedCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G N).obj := by
  constructor
  · intro hP
    -- The first factor `r` of the universal point of `P` is a map of schemes `P → N`.
    obtain ⟨⟨n, m⟩, ⟨hn, hm, hnm⟩, -⟩ := h.existsUnique_mul_eq _ _
      (CommHopfAlgCat.universalPoint_mem_quotientPointsSubgroup G.obj P)
    obtain ⟨r, rfl⟩ :=
      (CommHopfAlgCat.mem_quotientPointsSubgroup_iff_exists_mapValue_universalPoint _ _ _ _).mp hn
    -- It restricts to the identity of `N`, since the points of `N` factor as `n * 1`.
    have hN := CommHopfAlgCat.universalPoint_mem_quotientPointsSubgroup G.obj N
    have hNP := CommHopfAlgCat.quotientPointsSubgroup_le_of_le G.obj h.le_left _ hN
    obtain ⟨s, hs⟩ :=
      (CommHopfAlgCat.mem_quotientPointsSubgroup_iff_exists_mapValue_universalPoint _ _ _ _).mp hNP
    have hrs := congr($((h.existsUnique_mul_eq _ _ hNP).unique
      (y₁ := (AlgHom.mapValue s (AlgHom.mapValue r (CommHopfAlgCat.universalPoint G.obj N)),
        AlgHom.mapValue s m)) (y₂ := (CommHopfAlgCat.universalPoint G.obj N, 1))
      ⟨CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup _ _ s hn,
        CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup _ _ s hm, by rw [← map_mul, hnm, hs]⟩
      ⟨hN, one_mem _, mul_one _⟩).1)
    -- So functions on `N` embed into functions on `P`.
    refine hP.of_injective r (Function.LeftInverse.injective (g := s) fun x ↦ ?_)
    obtain ⟨x, rfl⟩ := CommHopfAlgCat.mkQuotient_surjective G.obj N x
    simpa using congr($(hrs).ofConv x)
  · intro hN
    have hn := h.isNormal_map_mkQuotient
    -- `P` is an extension of a connected reductive group by `N`.
    refine h.reductive_coinvariants.geometricallyConnected.of_kernel
      (CommHopfAlgCat.coinvariantsι hn) (CommHopfAlgCat.faithfullyFlat_coinvariantsι hn) ?_
    rw [CommHopfAlgCat.kernelHopfIdeal_coinvariantsι]
    exact (geometricallyConnectedCommHopfAlgProperty k).prop_of_iso
      ((CommHopfAlgCat.mkQuotient G.obj P).quotientIsoQuotientQuotient rfl h.le_left) hN

/-- In characteristic zero, a closed subgroup with a Levi decomposition is geometrically
connected. -/
theorem geometricallyConnected [CharZero k] (h : P.IsLeviDecomposition N M) :
    geometricallyConnectedCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G P).obj :=
  h.geometricallyConnected_iff.mpr h.smoothUnipotent.geometricallyConnected

/-- **The unipotent part of a Levi decomposition of a geometrically connected closed subgroup is its
unipotent radical**, over every field. In characteristic zero the connectedness is automatic, by
`TauCeti.HopfIdeal.IsLeviDecomposition.geometricallyConnected`. -/
theorem eq_unipotentRadical (h : P.IsLeviDecomposition N M)
    (hP : geometricallyConnectedCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient G P).obj) : N = P.unipotentRadical := by
  have hn := h.isNormal_map_mkQuotient
  have hcand := IsUnipotentRadicalCandidate.of_isNormal_map_mkQuotient h.le_left hn
    (h.geometricallyConnected_iff.mp hP) h.smoothUnipotent
  have hker := CommHopfAlgCat.kernelHopfIdeal_coinvariantsι hn
  -- So the image of `N` in the coordinate algebra of `P` defines the unipotent radical of `P`.
  have heq := FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_kernelHopfIdeal_of_reductive
    (FiniteTypeCommHopfAlgCat.quotient G P) _ h.reductive_coinvariants
    (CommHopfAlgCat.coinvariantsι hn) (CommHopfAlgCat.faithfullyFlat_coinvariantsι hn).injective
    (hker.symm ▸ hcand)
  rw [unipotentRadical_def, heq, hker]
  exact (comapOfSurjective_map_mkBialgHom h.le_left).symm

end IsLeviDecomposition

/-- **Levi decompositions of a connected reductive closed subgroup.** The only one has trivial
unipotent part and reductive part the whole subgroup. -/
theorem isLeviDecomposition_iff_of_reductive
    (hP : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G P)) :
    P.IsLeviDecomposition N M ↔ N = augmentation k G ∧ M = P := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hN := (h.eq_unipotentRadical hP.geometricallyConnected).trans
      (unipotentRadical_eq_augmentation_iff.mpr hP.unipotentRadicalDefiningIdeal_eq_augmentation)
    exact ⟨hN, h.left_eq_augmentation_iff.mp hN⟩
  · rintro ⟨rfl, rfl⟩
    exact isLeviDecomposition_augmentation_self hP

/-- **Levi decompositions of a smooth unipotent closed subgroup.** The only one has unipotent part
the whole subgroup and trivial reductive part. -/
theorem isLeviDecomposition_iff_of_smoothUnipotent
    (hP : smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G P)) :
    P.IsLeviDecomposition N M ↔ N = P ∧ M = augmentation k G := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- The reductive part is unipotent as well, so it is both its own unipotent radical and trivial.
    have hMu : smoothUnipotentCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G M) := by
      rw [smoothUnipotentCommHopfAlgProperty_iff_smooth_and_unipotent] at hP ⊢
      exact ⟨h.reductive.smooth, hP.2.of_surjective
        (CommHopfAlgCat.quotientMapOfLe G.obj h.le_right).hom
        (CommHopfAlgCat.quotientMapOfLe_surjective _ _)⟩
    have hM : M = augmentation k G :=
      (unipotentRadical_eq_self_iff.mpr ⟨h.reductive.geometricallyConnected, hMu⟩).symm.trans
        (unipotentRadical_eq_augmentation_iff.mpr
          h.reductive.unipotentRadicalDefiningIdeal_eq_augmentation)
    exact ⟨h.right_eq_augmentation_iff.mp hM, hM⟩
  · rintro ⟨rfl, rfl⟩
    exact isLeviDecomposition_self_augmentation hP

/-- **Existence of Levi decompositions** (Borel, §1.13). A geometrically connected closed subgroup
`P` of an affine group over a field of characteristic zero has a Levi decomposition
`P = R_u(P) ⋊ M`. -/
theorem exists_isLeviDecomposition_unipotentRadical [CharZero k]
    (hP : geometricallyConnectedCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient G P).obj) :
    ∃ M : HopfIdeal k G, P.IsLeviDecomposition P.unipotentRadical M := by
  let H := FiniteTypeCommHopfAlgCat.quotient G P
  let r := CommHopfAlgCat.mkQuotient G.obj P
  have hr : Function.Surjective r.hom := CommHopfAlgCat.mkQuotient_surjective _ _
  have hR := FiniteTypeCommHopfAlgCat.isNormal_unipotentRadicalDefiningIdeal H
  have := HopfAlgebra.smooth_of_charZero k H
  obtain ⟨J, hJ⟩ := FiniteTypeCommHopfAlgCat.exists_isComplement_unipotentRadicalDefiningIdeal H
  have hPJ : P ≤ J.comapOfSurjective r.hom hr := CommHopfAlgCat.le_comapOfSurjective_mkQuotient J
  have hmapJ : (J.comapOfSurjective r.hom hr).map r.hom = J := map_comapOfSurjective _ _ hr
  have hmapR : P.unipotentRadical.map r.hom =
      FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal H := by
    rw [unipotentRadical_def]
    exact map_comapOfSurjective _ _ hr
  refine ⟨_, isLeviDecomposition_iff_isComplement.mpr
    ⟨P.le_unipotentRadical, hPJ, P.smoothUnipotent_unipotentRadical, ?_, hmapR ▸ hR,
      by rwa [hmapR, hmapJ]⟩⟩
  -- `M` is isomorphic to the quotient of `P` by its unipotent radical, which is reductive.
  exact (reductiveCommHopfAlgProperty k).prop_of_iso
    (ObjectProperty.isoMk _ (hJ.coinvariantsIso hR ≪≫ (r.quotientIsoOfSurjective hr J).symm))
    (FiniteTypeCommHopfAlgCat.reductive_coinvariants_unipotentRadical H hP)

/-- **Levi decompositions in characteristic zero.** A closed subgroup has a Levi decomposition if
and only if it is geometrically connected. -/
theorem exists_isLeviDecomposition_iff [CharZero k] :
    (∃ N M : HopfIdeal k G, P.IsLeviDecomposition N M) ↔
      geometricallyConnectedCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.quotient G P).obj :=
  ⟨fun ⟨_, _, h⟩ ↦ h.geometricallyConnected, fun hP ↦
    ⟨_, exists_isLeviDecomposition_unipotentRadical hP⟩⟩

end HopfIdeal

end TauCeti
