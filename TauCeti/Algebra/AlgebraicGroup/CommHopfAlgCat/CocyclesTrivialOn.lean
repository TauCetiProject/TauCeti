/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CrossedCocycle
public import TauCeti.Algebra.AlgebraicGroup.IdentityLocus
public import TauCeti.Algebra.Category.CommAlgCat.Quotient
public import TauCeti.GroupTheory.CrossedCocycle.QuotientCorepresentable
public import TauCeti.GroupTheory.CrossedCocycle.TrivialOn

/-!
# The scheme of crossed cocycles trivial on a subgroup

Let a group `Γ` act on an affine group `Spec H` over `k`. For a subgroup `N` of `Γ`, the crossed
cocycles that are trivial on `N` are a closed condition on the scheme of crossed cocycles.

Let `Spec H` be of finite type, and let `N' ≤ N` be subgroups such that `N` acts trivially and the
relative index of `N'` in `N` is invertible in `k`. On the cocycles that are trivial on `N'`, the
universal cocycle restricts to a homomorphism from `N` whose image is a group of invertible order,
so by rigidity of torsion points the condition to be trivial on `N` is open and closed.

The results are stated for the crossed cocycles in a subfunctor `T` of the functor of all crossed
cocycles. A continuity condition is an example of such a subfunctor, and `T = ⊤` gives all crossed
cocycles.

## Main definitions

* `TauCeti.CommHopfAlgCat.cocyclesTrivialOn`: the subfunctor of the cocycles trivial on `N`.
* `CategoryTheory.Functor.CorepresentableBy.infCocyclesTrivialOn`: the cocycles in `T`
  that are trivial on `N` are corepresented by a quotient of the coordinate ring of `T`.

## Main results

* `CategoryTheory.Functor.CorepresentableBy.exists_isIdempotentElem_mem_cocyclesTrivialOn_iff`:
  one idempotent cuts out the cocycles trivial on `N` among those trivial on `N'`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), proof of Theorem VIII.1.3.
-/

public section

open CategoryTheory WithConv

universe u v w w'

namespace TauCeti.CommHopfAlgCat

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{v} k} {Γ : Type w} [Group Γ]
  (ρ : Γ →* Aut H)

/-- The crossed cocycles with values in the points of `Spec H` that are trivial on `N`. -/
noncomputable abbrev cocyclesTrivialOn (N : Subgroup Γ) :
    Subfunctor (cocycleFunctor.{u, v, w, w'} ρ) :=
  crossedCocycleFunctor.trivialOn _ _ _ N

variable {ρ}

/-- A crossed cocycle lies in the part of `T` that is trivial on `N` when it lies in `T` and its
kernel contains `N`. -/
theorem mem_inf_cocyclesTrivialOn_iff {T : Subfunctor (cocycleFunctor ρ)} {N : Subgroup Γ}
    {B : CommAlgCat.{w'} k} {c : CrossedCocycle (pointsAction ρ B)} :
    c ∈ (T ⊓ cocyclesTrivialOn ρ N).obj B ↔ c ∈ T.obj B ∧ N ≤ c.ker := by
  rw [Subfunctor.min_obj]
  exact (Set.mem_inter_iff _ _ _).trans <|
    and_congr_right' crossedCocycleFunctor.mem_trivialOn_iff_le

end TauCeti.CommHopfAlgCat

namespace CategoryTheory.Functor.CorepresentableBy

open TauCeti TauCeti.CommHopfAlgCat

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{v} k} {Γ : Type w} [Group Γ]
  {ρ : Γ →* Aut H} {T : Subfunctor (cocycleFunctor ρ)} {A : CommAlgCat.{w'} k}
  (e : T.toFunctor.CorepresentableBy A)

/-- The locus where the universal cocycle is trivial on `N` is cut out by the sum of the ideals of
the loci where its values at the elements of `N` are the identity. -/
theorem homEquiv_mem_cocyclesTrivialOn_iff (N : Subgroup Γ) {B : CommAlgCat.{w'} k} (g : A ⟶ B) :
    (e.homEquiv g).val ∈ (cocyclesTrivialOn ρ N).obj B ↔
      ⨆ n : N, identityIdeal (e.universalCrossedCocycle n) ≤ RingHom.ker (g.hom : A →+* B) := by
  refine (e.coe_homEquiv_mem_trivialOn_iff N g).trans (Eq.to_iff (congrArg
    (fun c : CrossedCocycle (pointsAction ρ A) ↦
      ⨆ n : N, identityIdeal (c (n : Γ)) ≤ RingHom.ker (g.hom : A →+* B))
    e.coe_homEquiv_id_eq_universalCrossedCocycle))

/-- **The crossed cocycles trivial on a subgroup form a closed subscheme.** If `A` corepresents a
subfunctor `T` of the crossed cocycles, then the quotient of `A` by the ideal of the locus where the
universal cocycle is trivial on `N` corepresents the elements of `T` that are trivial on `N`. -/
noncomputable def infCocyclesTrivialOn (N : Subgroup Γ) :
    (T ⊓ cocyclesTrivialOn ρ N).toFunctor.CorepresentableBy
      (CommAlgCat.of k (A ⧸ ⨆ n : N, identityIdeal (e.universalCrossedCocycle n))) :=
  e.quotientOfLE inf_le_left fun _ g ↦ by
    rw [Subfunctor.min_obj, Set.mem_inter_iff, and_iff_right (e.homEquiv g).property,
      homEquiv_mem_cocyclesTrivialOn_iff]

/-- A map out of the quotient classifies the same cocycle as its composite with the quotient map. -/
theorem coe_infCocyclesTrivialOn_homEquiv (N : Subgroup Γ) {B : CommAlgCat.{w'} k}
    (g : CommAlgCat.of k (A ⧸ ⨆ n : N, identityIdeal (e.universalCrossedCocycle n)) ⟶ B) :
    ((e.infCocyclesTrivialOn N).homEquiv g).val =
      (e.homEquiv (CommAlgCat.quotientMk _ ≫ g)).val :=
  e.coe_quotientOfLE_homEquiv _ _ g

/-- The universal cocycle that is trivial on `N` is the image of the universal cocycle of `T` under
the quotient map. -/
theorem universalCrossedCocycle_infCocyclesTrivialOn (N : Subgroup Γ) :
    (e.infCocyclesTrivialOn N).universalCrossedCocycle =
      e.universalCrossedCocycle.map (AlgHom.mapValue (Ideal.Quotient.mkₐ k _))
        (mapValue_pointsAction ρ _) :=
  (coe_homEquiv_id_eq_universalCrossedCocycle _).symm.trans <|
    (e.coe_infCocyclesTrivialOn_homEquiv N _).trans <| by
      rw [Category.comp_id]
      simpa only [CommAlgCat.hom_quotientMk] using
        e.coe_homEquiv_eq_map_universalCrossedCocycle (CommAlgCat.quotientMk _)

/-- **Triviality on `N` is an open and closed condition on the cocycles trivial on `N'`.** Let `T`
be a subfunctor of the crossed cocycles that are trivial on `N'`, corepresented by `A`. If `H` is of
finite type over `k`, `N` acts trivially on `H` and the relative index of `N'` in `N` is invertible
in `k`, then one idempotent of `A` cuts out the elements of `T` that are trivial on `N`. -/
theorem exists_isIdempotentElem_mem_cocyclesTrivialOn_iff [Algebra.FiniteType k H]
    {N' N : Subgroup Γ} (hT : T ≤ cocyclesTrivialOn ρ N') (hN : N ≤ ρ.ker)
    (hu : IsUnit (N'.relIndex N : k)) :
    ∃ ε : A, IsIdempotentElem ε ∧ ∀ ⦃B : CommAlgCat.{w'} k⦄ (g : A ⟶ B),
      (e.homEquiv g).val ∈ (cocyclesTrivialOn ρ N).obj B ↔ g.hom ε = 0 := by
  -- The universal cocycle restricts to a homomorphism on `N`, since `N` acts trivially.
  let f : N →* WithConv (H →ₐ[k] A) := CrossedCocycle.equivMonoidHom <|
    e.universalCrossedCocycle.comapOfEq N.subtype (β := 1) <| MonoidHom.ext fun n ↦
      MonoidHom.mem_ker.1 (ker_le_ker_pointsAction ρ A (hN n.property))
  have hf (n : N) : f n = e.universalCrossedCocycle n := by simp [f]
  have hle : N'.subgroupOf N ≤ f.ker := fun n hn ↦ by
    rw [MonoidHom.mem_ker, hf]
    exact crossedCocycleFunctor.mem_trivialOn_iff.1 (hT A e.universalCrossedCocycle_mem) n
      (Subgroup.mem_subgroupOf.1 hn)
  have hcard : IsUnit (Nat.card f.range : A) := by
    rw [← Subgroup.index_ker]
    exact isUnit_of_dvd_unit (Nat.cast_dvd_cast (Subgroup.index_dvd_of_le hle))
      (by simpa [Subgroup.relIndex] using hu.map (algebraMap k A))
  obtain ⟨ε, hε, h⟩ :=
    MonoidHom.exists_isIdempotentElem_iSup_identityIdeal_eq_span hcard f.range.subtype
  refine ⟨ε, hε, fun B g ↦ ?_⟩
  have hs : ⨆ n : N, identityIdeal (e.universalCrossedCocycle n) = Ideal.span {ε} := by
    rw [← h, ← f.rangeRestrict_surjective.iSup_comp]
    simp only [Subgroup.subtype_apply, MonoidHom.coe_rangeRestrict, hf]
  rw [homEquiv_mem_cocyclesTrivialOn_iff, hs, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
    RingHom.coe_coe]

end CategoryTheory.Functor.CorepresentableBy
