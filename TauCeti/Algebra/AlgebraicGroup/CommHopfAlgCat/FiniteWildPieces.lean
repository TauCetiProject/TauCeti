/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CocyclesTrivialOn
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.AffineClopenFiltration
public import TauCeti.GroupTheory.CrossedCocycle.WildCutoff
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
public import TauCeti.Topology.Algebra.Group.RelOpenNormalSubgroup
import TauCeti.Data.Nat.Cast.IsUnit

/-!
# The finite-wild pieces of the scheme of crossed cocycles

Let a topological group `Γ` act on an affine group `Spec H` of finite type over `k`. Let `P` be a
subgroup of `Γ` that acts trivially on `H` and whose pro-order is invertible in `k`
(`TauCeti.HasUnitProOrder`). By `TauCeti.IsProP.hasUnitProOrder`, a compact pro-`p` group has this
property if `p` is invertible in `k`. For the Weil group of a local field of residue characteristic
`p`, one takes for `P` the part of wild inertia that acts trivially.

The open subgroups `N` of `P` that are normal in `Γ` give a filtration of the crossed cocycles by
the **finite-wild pieces**, the cocycles trivial on `N`. Each piece is open and closed in the larger
ones, by
`CategoryTheory.Functor.CorepresentableBy.exists_isIdempotentElem_mem_cocyclesTrivialOn_iff`. If the
pieces are represented by affine schemes, the results on `TauCeti.AffineClopenFiltration` apply:
the pieces are open and closed in their union, and for compact `P` the union is the disjoint union
of affine strata. If `P` is moreover normal in `Γ`, the stratum of `N` is the locus where the wild
cutoff (`TauCeti.CrossedCocycle.wildCutoff`), here the subgroup of `P` on which the cocycle is
trivial, is equal to `N`.

The results are stated for the crossed cocycles in a subfunctor `T` of the functor of all crossed
cocycles. A continuity condition is an example of such a subfunctor, and `T = ⊤` gives all crossed
cocycles. If `T` itself is represented by an affine scheme, then so are all the pieces
(`CategoryTheory.Functor.CorepresentableBy.infCocyclesTrivialOn`).

## Main definitions

* `TauCeti.CommHopfAlgCat.wildFiltration`: the filtration by the finite-wild pieces.
* `TauCeti.CommHopfAlgCat.finiteWildFiltration`: the case `T = ⊤`, without a choice of coordinate
  rings: the functor of all crossed cocycles is corepresentable for every group `Γ`.

## Main results

* `TauCeti.CommHopfAlgCat.mem_iSup_wildFiltration_piece_iff`: a cocycle lies in the union of the
  pieces when it is trivial on some open subgroup of `P` that is normal in `Γ`.
* `TauCeti.CommHopfAlgCat.iSup_wildFiltration_piece`: if `P` is open and normal in `Γ`, the union of
  the pieces consists of the locally constant cocycles.
* `TauCeti.CommHopfAlgCat.finitePresentation_coordinateRing_wildFiltration`: for `T = ⊤`, the piece
  of `N` is finitely presented if `H` and `Γ ⧸ N` are.
* `TauCeti.CommHopfAlgCat.ι_mem_range_stratumι_wildFiltration_iff`: for compact `P` that is
  normal in `Γ`, the stratum of `N` is the locus where the wild cutoff is `N`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), proof of Theorem VIII.1.3.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.CommHopfAlgCat

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {Γ : Type u} [Group Γ]
  {ρ : Γ →* Aut H} {T : Subfunctor (cocycleFunctor ρ)} [TopologicalSpace Γ]
  {P : Subgroup Γ} [SeparatelyContinuousMul P] [Algebra.FiniteType k H]
  {A : P.relOpenNormal → CommAlgCat.{u} k}

variable (T) in
/-- **The filtration by the finite-wild pieces.** Let `P` be a subgroup of `Γ` that acts trivially
on `H` and whose pro-order is invertible in `k`, for example a compact pro-`p` group with `p`
invertible in `k`. Let `T` be a subfunctor of the crossed cocycles. The piece of `N`, an open
subgroup of `P` that is normal in `Γ`, consists of the cocycles in `T` that are trivial on `N`. The
order on the subgroups is reversed, so that a smaller subgroup gives a larger piece. -/
-- The body is exposed so that the coordinate ring of the piece of `N` is seen to be `A N`. The
-- statements of `wildFiltration_corepresentableBy` and of the stratum theorem need this.
@[expose] noncomputable def wildFiltration (hP : P ≤ ρ.ker) (hPk : HasUnitProOrder k P)
    (e : ∀ N : P.relOpenNormal, (T ⊓ cocyclesTrivialOn ρ N).toFunctor.CorepresentableBy (A N)) :
    AffineClopenFiltration (cocycleFunctor ρ) (P.relOpenNormal)ᵒᵈ where
  piece := ⟨fun N ↦ T ⊓ cocyclesTrivialOn ρ (N.ofDual : Subgroup Γ), fun _ _ h ↦
    inf_le_inf_left _ (crossedCocycleFunctor.trivialOn_antitone (OrderDual.ofDual_le_ofDual.2 h))⟩
  coordinateRing N := A N.ofDual
  corepresentableBy N := e N.ofDual
  -- The infimum of `N` and `M` in the reversed order is the subgroup `N ⊔ M`.
  inf_le_piece N M :=
    le_inf (inf_le_left.trans inf_le_left) ((inf_le_inf inf_le_right inf_le_right).trans
      (crossedCocycleFunctor.trivialOn_sup (N.ofDual : Subgroup Γ) M.ofDual).ge)
  exists_idempotent N M h := by
    -- The relative index divides the index of `M` in `P`, which is invertible.
    have hMN : (M.ofDual : Subgroup Γ) ≤ N.ofDual := OrderDual.ofDual_le_ofDual.2 h
    have hu : IsUnit ((M.ofDual : Subgroup Γ).relIndex N.ofDual : k) :=
      (hPk.isUnit_index_openNormalSubgroup
        ⟨⟨_, Subgroup.isOpen_subgroupOf_relOpenNormal M.ofDual⟩, inferInstance⟩).natCast_of_dvd
        (Dvd.intro _ (Subgroup.relIndex_mul_relIndex _ _ _ hMN (Subgroup.relOpenNormal_le _)))
    obtain ⟨ε, hε, hg⟩ := (e M.ofDual).exists_isIdempotentElem_mem_cocyclesTrivialOn_iff
      (N' := M.ofDual) (N := N.ofDual) inf_le_right ((Subgroup.relOpenNormal_le _).trans hP) hu
    exact ⟨ε, hε, fun B g ↦ mem_inf_cocyclesTrivialOn_iff.trans <|
      (and_iff_right
        (mem_inf_cocyclesTrivialOn_iff.1 ((e M.ofDual).homEquiv g).property).1).trans <|
        crossedCocycleFunctor.mem_trivialOn_iff_le.symm.trans (hg g)⟩

variable (hP : P ≤ ρ.ker) (hPk : HasUnitProOrder k P)
  (e : ∀ N : P.relOpenNormal, (T ⊓ cocyclesTrivialOn ρ N).toFunctor.CorepresentableBy (A N))

/-- The piece of `N` consists of the elements of `T` that are trivial on `N`. -/
@[simp]
theorem wildFiltration_piece (N : (P.relOpenNormal)ᵒᵈ) :
    (wildFiltration T hP hPk e).piece N = T ⊓ cocyclesTrivialOn ρ (N.ofDual : Subgroup Γ) :=
  rfl

/-- The coordinate ring of the piece of `N` is `A N`. -/
@[simp]
theorem wildFiltration_coordinateRing (N : (P.relOpenNormal)ᵒᵈ) :
    (wildFiltration T hP hPk e).coordinateRing N = A N.ofDual :=
  rfl

/-- The piece of `N` is corepresented as given by `e N`. -/
theorem wildFiltration_corepresentableBy (N : (P.relOpenNormal)ᵒᵈ) :
    (wildFiltration T hP hPk e).corepresentableBy N = e N.ofDual :=
  rfl

/-- A cocycle lies in the piece of `N` when it lies in `T` and its kernel contains `N`. -/
theorem mem_wildFiltration_piece_iff {N : (P.relOpenNormal)ᵒᵈ} {B : CommAlgCat.{u} k}
    {c : CrossedCocycle (pointsAction ρ B)} :
    c ∈ ((wildFiltration T hP hPk e).piece N).obj B ↔
      c ∈ T.obj B ∧ (N.ofDual : Subgroup Γ) ≤ c.ker := by
  rw [wildFiltration_piece, mem_inf_cocyclesTrivialOn_iff]

/-- The union of the pieces consists of the elements of `T` that are trivial on an open subgroup of
`P` that is normal in `Γ`. -/
theorem mem_iSup_wildFiltration_piece_iff {B : CommAlgCat.{u} k}
    {c : CrossedCocycle (pointsAction ρ B)} :
    c ∈ (⨆ N, (wildFiltration T hP hPk e).piece N).obj B ↔
      c ∈ T.obj B ∧ ∃ N : P.relOpenNormal, (N : Subgroup Γ) ≤ c.ker := by
  refine (Set.ext_iff.1 (Subfunctor.iSup_obj (wildFiltration T hP hPk e).piece B) c).trans
    (Set.mem_iUnion.trans ?_)
  exact (exists_congr fun N ↦ mem_wildFiltration_piece_iff hP hPk e).trans
    (exists_and_left.trans (and_congr_right' OrderDual.exists))

/-- **The strata are the loci of constant wild cutoff.** Let `P` be compact and normal in `Γ`. A
prime `x` of the coordinate ring of the piece `N` lies in the stratum of `N` exactly when `N` is the
wild cutoff in `P` of the universal cocycle modulo `x`. The wild cutoff is taken for the action on
points itself, `pointsAction ρ _`, which is trivial on `P`. So it is the subgroup of the elements of
`P` at which the cocycle is trivial. -/
theorem ι_mem_range_stratumι_wildFiltration_iff [CompactSpace P] [P.Normal] (N : P.relOpenNormal)
    (x : PrimeSpectrum (A N)) :
    ((wildFiltration T hP hPk e).ι (.toDual N)).left x ∈
        Set.range ((wildFiltration T hP hPk e).stratumι (.toDual N)).left ↔
      ((e N).universalCrossedCocycle.map (α' := (MonoidHom.id _).comp (pointsAction ρ _))
        (AlgHom.mapValue (Ideal.Quotient.mkₐ k x.asIdeal))
        (mapValue_pointsAction ρ _)).wildCutoff P = N := by
  set c := (e N).universalCrossedCocycle.map (α' := (MonoidHom.id _).comp (pointsAction ρ _))
    (AlgHom.mapValue (Ideal.Quotient.mkₐ k x.asIdeal)) (mapValue_pointsAction ρ _)
  set c' := (e N).universalCrossedCocycle.map (AlgHom.mapValue (Ideal.Quotient.mkₐ k x.asIdeal))
    (mapValue_pointsAction ρ _)
  -- `c` and `c'` have the same values. The type of `c` has the form that `wildCutoff` needs.
  have hker : c.ker = c'.ker := Subgroup.ext fun _ ↦ by
    simp only [c, c', CrossedCocycle.mem_ker, CrossedCocycle.map_apply]
  have hcut : c.wildCutoff P = P ⊓ c'.ker := by
    rw [CrossedCocycle.wildCutoff_eq_inf_ker_inf_ker,
      inf_eq_left.2 (hP.trans (ker_le_ker_pointsAction ρ _)), hker]
  have hx : ((e N).homEquiv (CommAlgCat.quotientMk x.asIdeal)).val = c' := by
    simpa only [CommAlgCat.hom_quotientMk] using
      (e N).coe_homEquiv_eq_map_universalCrossedCocycle (CommAlgCat.quotientMk x.asIdeal)
  have hcN : c' ∈ T.obj (.of k (A N ⧸ x.asIdeal)) ∧ (N : Subgroup Γ) ≤ c'.ker :=
    mem_inf_cocyclesTrivialOn_iff.1
      (hx ▸ ((e N).homEquiv (CommAlgCat.quotientMk x.asIdeal)).property)
  have key (M : (P.relOpenNormal)ᵒᵈ) :
      (((wildFiltration T hP hPk e).corepresentableBy (.toDual N)).homEquiv
          (CommAlgCat.quotientMk x.asIdeal)).val ∈
        ((wildFiltration T hP hPk e).piece M).obj _ ↔
          (M.ofDual : Subgroup Γ) ≤ c.wildCutoff P := by
    rw [hcut, le_inf_iff, and_iff_right (Subgroup.relOpenNormal_le M.ofDual)]
    rw [wildFiltration_corepresentableBy]
    exact (iff_of_eq (congrArg (· ∈ _) hx)).trans <|
      (mem_wildFiltration_piece_iff hP hPk e).trans (and_iff_right hcN.1)
  have hNc : (N : Subgroup Γ) ≤ c.wildCutoff P :=
    hcut ▸ le_inf (Subgroup.relOpenNormal_le N) hcN.2
  refine ((wildFiltration T hP hPk e).ι_mem_range_stratumι_iff x).trans <|
    (forall₂_congr fun M _ ↦ not_congr (key M)).trans ⟨fun h ↦ ?_, fun h M hM hMc ↦ ?_⟩
  · by_contra hne
    -- The wild cutoff is open in `P` and normal, so it is a larger element of the lattice.
    let K : P.relOpenNormal := ⟨c.wildCutoff P, Subgroup.mem_relOpenNormal.2
      ⟨inferInstance, CrossedCocycle.wildCutoff_le_left, Subgroup.isOpen_mono
        (Subgroup.comap_mono hNc) (Subgroup.isOpen_subgroupOf_relOpenNormal N)⟩⟩
    have hK : N < K := Subtype.coe_lt_coe.1 (hNc.lt_of_ne' hne)
    exact h (.toDual K) (OrderDual.toDual_lt_toDual.2 hK) le_rfl
  · exact (OrderDual.lt_toDual.1 hM).not_ge (Subtype.coe_le_coe.1 (hMc.trans h.le))

section LocallyConstant

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {Γ : Type u} [Group Γ]
  {ρ : Γ →* Aut H} [TopologicalSpace Γ] [SeparatelyContinuousMul Γ] {P : Subgroup Γ}
  [SeparatelyContinuousMul P] [P.Normal]

/-- Let `P` be an open normal subgroup of `Γ` that acts trivially. The kernel of a crossed cocycle
is open exactly when it contains an open subgroup of `P` that is normal in `Γ`. -/
private theorem exists_le_ker_iff_isOpen_ker (hP : P ≤ ρ.ker) (hPo : IsOpen (P : Set Γ))
    {B : CommAlgCat.{u} k} {c : CrossedCocycle (pointsAction ρ B)} :
    (∃ N : P.relOpenNormal, (N : Subgroup Γ) ≤ c.ker) ↔ IsOpen (c.ker : Set Γ) :=
  ⟨fun ⟨N, hN⟩ ↦ Subgroup.isOpen_mono hN (Subgroup.isOpen_of_relOpenNormal hPo N),
    fun h ↦ ⟨⟨P ⊓ c.ker, Subgroup.mem_relOpenNormal.2
      ⟨c.normal_inf_ker fun _ hx ↦ ker_le_ker_pointsAction ρ _ (hP hx), inf_le_left,
        (hPo.inter h).preimage continuous_subtypeVal⟩⟩, inf_le_right⟩⟩

/-- **The union of the finite-wild pieces consists of the locally constant crossed cocycles** in
`T`, if `P` is open and normal in `Γ`. In particular, the union does not depend on `P`. -/
theorem iSup_wildFiltration_piece [Algebra.FiniteType k H] {T : Subfunctor (cocycleFunctor ρ)}
    {A : P.relOpenNormal → CommAlgCat.{u} k} (hP : P ≤ ρ.ker) (hPk : HasUnitProOrder k P)
    (e : ∀ N : P.relOpenNormal, (T ⊓ cocyclesTrivialOn ρ N).toFunctor.CorepresentableBy (A N))
    (hPo : IsOpen (P : Set Γ)) :
    ⨆ N, (wildFiltration T hP hPk e).piece N = T ⊓ locallyConstantCocycles ρ := by
  ext B c
  refine (mem_iSup_wildFiltration_piece_iff hP hPk e).trans ?_
  rw [Subfunctor.min_obj]
  refine (and_congr_right' ?_).trans (Set.mem_inter_iff _ _ _).symm
  exact (exists_le_ker_iff_isOpen_ker hP hPo).trans
    mem_locallyConstantCocycles_iff_isOpen_ker.symm

end LocallyConstant

section Canonical

variable (ρ)

/-- **The filtration of all crossed cocycles by the finite-wild pieces.** This is
`TauCeti.CommHopfAlgCat.wildFiltration` for `T = ⊤`, with the coordinate rings that are quotients of
the algebra of all crossed cocycles. -/
noncomputable abbrev finiteWildFiltration :
    AffineClopenFiltration (cocycleFunctor ρ) (P.relOpenNormal)ᵒᵈ :=
  wildFiltration ⊤ hP hPk fun N ↦
    ((cocycleFunctor ρ).corepresentableBy.ofIso
      (asIso (⊤ : Subfunctor (cocycleFunctor ρ)).ι).symm).infCocyclesTrivialOn N

variable {ρ}

/-- The pieces of the filtration of all crossed cocycles are finitely presented if `H` and the
groups `Γ ⧸ N` are. -/
theorem finitePresentation_coordinateRing_wildFiltration {H : _root_.CommHopfAlgCat.{u} k}
    [Algebra.FinitePresentation k H] {ρ : Γ →* Aut H} (hP : P ≤ ρ.ker)
    {A : P.relOpenNormal → CommAlgCat.{u} k}
    (e : ∀ N : P.relOpenNormal, (⊤ ⊓ cocyclesTrivialOn ρ N).toFunctor.CorepresentableBy (A N))
    (N : (P.relOpenNormal)ᵒᵈ) [Group.IsFinitelyPresented (Γ ⧸ (N.ofDual : Subgroup Γ))] :
    Algebra.FinitePresentation k ((wildFiltration ⊤ hP hPk e).coordinateRing N) :=
  finitePresentation_of_cocyclesTrivialOn_corepresentableBy
    ((Subgroup.relOpenNormal_le N.ofDual).trans hP)
    (top_inf_eq (cocyclesTrivialOn ρ _) ▸ e N.ofDual)

end Canonical

end TauCeti.CommHopfAlgCat
