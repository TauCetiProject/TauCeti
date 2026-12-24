/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CrossedCocycle
public import TauCeti.Algebra.AlgebraicGroup.IdentityLocus
public import TauCeti.Algebra.Category.CommAlgCat.Quotient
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
* `TauCeti.CommHopfAlgCat.corepresentableByInfTrivialOn`: the cocycles in `T` that are trivial on
  `N` are corepresented by a quotient of the coordinate ring of `T`.

## Main results

* `TauCeti.CommHopfAlgCat.exists_isIdempotentElem_mem_cocyclesTrivialOn_iff`: one idempotent cuts
  out the cocycles trivial on `N` among those trivial on `N'`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), proof of Theorem VIII.1.3.
-/

public section

open CategoryTheory WithConv

universe u

namespace TauCeti.CommHopfAlgCat

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {Γ : Type u} [Group Γ]
  (ρ : Γ →* Aut H)

/-- The crossed cocycles with values in the points of `Spec H` that are trivial on `N`. -/
noncomputable abbrev cocyclesTrivialOn (N : Subgroup Γ) : Subfunctor (cocycleFunctor ρ) :=
  crossedCocycleFunctor.trivialOn _ _ _ N

/-- A crossed cocycle lies in `cocyclesTrivialOn ρ N` when `N` lies in its kernel. -/
theorem mem_cocyclesTrivialOn_iff_le {N : Subgroup Γ} {B : CommAlgCat.{u} k}
    {c : CrossedCocycle (pointsAction ρ B)} :
    c ∈ (cocyclesTrivialOn ρ N).obj B ↔ N ≤ c.ker :=
  crossedCocycleFunctor.mem_trivialOn_iff_le

variable {ρ} in
/-- A crossed cocycle lies in the part of `T` that is trivial on `N` when it lies in `T` and its
kernel contains `N`. -/
theorem mem_inf_cocyclesTrivialOn_iff {T : Subfunctor (cocycleFunctor ρ)} {N : Subgroup Γ}
    {B : CommAlgCat.{u} k} {c : CrossedCocycle (pointsAction ρ B)} :
    c ∈ (T ⊓ cocyclesTrivialOn ρ N).obj B ↔ c ∈ T.obj B ∧ N ≤ c.ker := by
  rw [Subfunctor.min_obj]
  exact (Set.mem_inter_iff _ _ _).trans (and_congr_right' (mem_cocyclesTrivialOn_iff_le ρ))

variable {ρ} {T : Subfunctor (cocycleFunctor ρ)} {A : CommAlgCat.{u} k}
  (e : T.toFunctor.CorepresentableBy A)

/-- The locus where the universal cocycle is trivial on `N` is cut out by the sum of the ideals of
the loci where its values at the elements of `N` are the identity. -/
theorem homEquiv_mem_cocyclesTrivialOn_iff (N : Subgroup Γ) {B : CommAlgCat.{u} k} (g : A ⟶ B) :
    (e.homEquiv g).val ∈ (cocyclesTrivialOn ρ N).obj B ↔
      ⨆ n : N, identityIdeal (universalCocycle e n) ≤ RingHom.ker (g.hom : A →+* B) := by
  rw [coe_homEquiv_eq_map]
  refine (mem_cocyclesTrivialOn_iff_le ρ).trans ?_
  simp only [iSup_le_iff, identityIdeal_le_ker_iff, Subtype.forall]
  exact forall₂_congr fun n _ ↦ by
    rw [CrossedCocycle.mem_ker, CrossedCocycle.map_apply]

/-- **The crossed cocycles trivial on a subgroup form a closed subscheme.** If `A` corepresents a
subfunctor `T` of the crossed cocycles, then the quotient of `A` by the ideal of the locus where the
universal cocycle is trivial on `N` corepresents the elements of `T` that are trivial on `N`. -/
noncomputable def corepresentableByInfTrivialOn (N : Subgroup Γ) :
    (T ⊓ cocyclesTrivialOn ρ N).toFunctor.CorepresentableBy
      (CommAlgCat.of k (A ⧸ ⨆ n : N, identityIdeal (universalCocycle e n))) :=
  CommAlgCat.quotientCorepresentableBy e inf_le_left fun _ g ↦ by
    rw [Subfunctor.min_obj, Set.mem_inter_iff, and_iff_right (e.homEquiv g).property,
      homEquiv_mem_cocyclesTrivialOn_iff]

/-- A map out of the quotient classifies the same cocycle as its composite with the quotient map. -/
theorem coe_corepresentableByInfTrivialOn_homEquiv (N : Subgroup Γ) {B : CommAlgCat.{u} k}
    (g : CommAlgCat.of k (A ⧸ ⨆ n : N, identityIdeal (universalCocycle e n)) ⟶ B) :
    ((corepresentableByInfTrivialOn e N).homEquiv g).val =
      (e.homEquiv (CommAlgCat.quotientMk _ ≫ g)).val :=
  CommAlgCat.coe_quotientCorepresentableBy_homEquiv _ _ _ g

/-- The universal cocycle that is trivial on `N` is the image of the universal cocycle of `T` under
the quotient map. -/
theorem universalCocycle_corepresentableByInfTrivialOn (N : Subgroup Γ) :
    universalCocycle (corepresentableByInfTrivialOn e N) =
      (universalCocycle e).map (AlgHom.mapValue (Ideal.Quotient.mkₐ k _))
        (mapValue_pointsAction ρ _) :=
  (coe_homEquiv_id _).symm.trans <| (coe_corepresentableByInfTrivialOn_homEquiv e N _).trans <| by
    rw [Category.comp_id]
    simpa only [CommAlgCat.hom_quotientMk] using coe_homEquiv_eq_map e (CommAlgCat.quotientMk _)

/-- **Triviality on `N` is an open and closed condition on the cocycles trivial on `N'`.** Let `T`
be a subfunctor of the crossed cocycles that are trivial on `N'`, corepresented by `A`. If `N` acts
trivially on `H` and the relative index of `N'` in `N` is invertible in `k`, then one idempotent of
`A` cuts out the elements of `T` that are trivial on `N`. -/
theorem exists_isIdempotentElem_mem_cocyclesTrivialOn_iff [Algebra.FiniteType k H]
    {N' N : Subgroup Γ} (hT : T ≤ cocyclesTrivialOn ρ N') (hN : N ≤ ρ.ker)
    (hu : IsUnit (N'.relIndex N : k)) :
    ∃ ε : A, IsIdempotentElem ε ∧ ∀ ⦃B : CommAlgCat.{u} k⦄ (g : A ⟶ B),
      (e.homEquiv g).val ∈ (cocyclesTrivialOn ρ N).obj B ↔ g.hom ε = 0 := by
  -- The universal cocycle restricts to a homomorphism on `N`, since `N` acts trivially.
  let f : N →* WithConv (H →ₐ[k] A) :=
    { toFun n := universalCocycle e n
      map_one' := (universalCocycle e).apply_one
      map_mul' m n := by
        rw [Subgroup.coe_mul, CrossedCocycle.apply_mul,
          MonoidHom.mem_ker.1 (ker_le_ker_pointsAction ρ A (hN m.property)), MulAut.one_apply] }
  have hle : N'.subgroupOf N ≤ f.ker := fun n hn ↦
    MonoidHom.mem_ker.2 <| CrossedCocycle.mem_ker.1 <|
      (mem_cocyclesTrivialOn_iff_le ρ).1 (hT A (universalCocycle_mem e)) hn
  have hcard : IsUnit (Nat.card f.range : A) := by
    rw [← Subgroup.index_ker]
    exact isUnit_of_dvd_unit (Nat.cast_dvd_cast (Subgroup.index_dvd_of_le hle))
      (by simpa [Subgroup.relIndex] using hu.map (algebraMap k A))
  obtain ⟨ε, hε, h⟩ :=
    MonoidHom.exists_isIdempotentElem_iSup_identityIdeal_eq_span hcard f.range.subtype
  refine ⟨ε, hε, fun B g ↦ ?_⟩
  have hs : ⨆ n : N, identityIdeal (universalCocycle e n) = Ideal.span {ε} := by
    rw [← h]
    exact f.rangeRestrict_surjective.iSup_comp (g := fun x : f.range ↦ identityIdeal x.val)
  rw [homEquiv_mem_cocyclesTrivialOn_iff, hs, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
    RingHom.coe_coe]

end TauCeti.CommHopfAlgCat
