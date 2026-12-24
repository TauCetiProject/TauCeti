/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Action
public import TauCeti.Algebra.AlgebraicGroup.IdentityLocus
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.AffineClopenFiltration
public import TauCeti.GroupTheory.CrossedCocycle.TrivialOn
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
public import TauCeti.Topology.Algebra.Group.RelOpenNormalSubgroup

/-!
# The finite-wild pieces of the scheme of crossed cocycles

Let a group `Γ` act on an affine group `Spec H` of finite type over `k`. For a subgroup `N` of `Γ`,
the crossed cocycles that are trivial on `N` are a closed condition on the scheme of crossed
cocycles. Let `N' ≤ N` be subgroups such that `N` acts trivially and the relative index of `N'` in
`N` is invertible in `k`. On the cocycles that are trivial on `N'`, the universal cocycle restricts
to a homomorphism from `N` whose image is a group of invertible order, so by rigidity of torsion
points the condition to be trivial on `N` is open and closed.

Now let `P` be a compact pro-`p` subgroup of a topological group `Γ` that acts trivially on `H`, and
let `p` be invertible in `k`. For the Weil group of a local field of residue characteristic `p`, one
takes for `P` the part of wild inertia that acts trivially. The open subgroups `N` of `P` that are
normal in `Γ` give a filtration of the crossed cocycles by the **finite-wild pieces**, the cocycles
trivial on `N`. If the pieces are represented by affine schemes, the results on
`TauCeti.AffineClopenFiltration` apply: the pieces are open and closed in their union, and the union
is the disjoint union of affine strata. The stratum of `N` is the locus where the wild kernel, the
subgroup of `P` on which the cocycle is trivial, is equal to `N`.

The results are stated for the crossed cocycles in a subfunctor `T` of the functor of all crossed
cocycles. A continuity condition is an example of such a subfunctor, and `T = ⊤` gives all crossed
cocycles. If `T` itself is represented by an affine scheme, then so are all the pieces
(`TauCeti.CommHopfAlgCat.corepresentableByInfTrivialOn`).

## Main definitions

* `TauCeti.CommHopfAlgCat.cocycleFunctor`: the functor of crossed cocycles with values in the points
  of `Spec H`.
* `TauCeti.CommHopfAlgCat.cocyclesTrivialOn`: the subfunctor of the cocycles trivial on `N`.
* `TauCeti.CommHopfAlgCat.universalCocycle`: the universal cocycle of a corepresentable subfunctor.
* `TauCeti.CommHopfAlgCat.wildFiltration`: the filtration by the finite-wild pieces.

## Main results

* `TauCeti.CommHopfAlgCat.exists_isIdempotentElem_mem_cocyclesTrivialOn_iff`: one idempotent cuts
  out the cocycles trivial on `N` among those trivial on `N'`.
* `TauCeti.CommHopfAlgCat.mem_iSup_wildFiltration_piece_iff`: a cocycle lies in the union of the
  pieces when it is trivial on some open subgroup of `P` that is normal in `Γ`.
* `TauCeti.CommHopfAlgCat.ι_mem_range_stratumι_wildFiltration_iff`: the stratum of `N` is the locus
  where the wild kernel is `N`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459 (2021), proof of Theorem VIII.1.3.
-/

public section

open AlgebraicGeometry CategoryTheory WithConv

universe u

namespace TauCeti.CommHopfAlgCat

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {Γ : Type u} [Group Γ]
  (ρ : Γ →* Aut H)

/-- The functor of crossed cocycles of `Γ` with values in the points of the affine group `Spec H`,
on commutative `k`-algebras, for an action `ρ` of `Γ` on `H`. -/
noncomputable abbrev cocycleFunctor : CommAlgCat.{u} k ⥤ Type u :=
  crossedCocycleFunctor (HopfAlgebra.pointsFunctor (R := k) (H := H)) (fun S ↦ pointsAction ρ S)
    fun _ _ f γ x ↦ mapValue_pointsAction ρ f.hom γ x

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

/-- The universal crossed cocycle of a corepresentable subfunctor of the crossed cocycles. -/
def universalCocycle : CrossedCocycle (pointsAction ρ A) :=
  (e.homEquiv (𝟙 A)).val

/-- The universal cocycle is the cocycle classified by the identity. Not a `simp` lemma: `simp`
rewrites the type of the point through `CategoryTheory.Subfunctor.toFunctor_obj`. -/
theorem coe_homEquiv_id : (e.homEquiv (𝟙 A)).val = universalCocycle e :=
  (rfl)

/-- The universal cocycle lies in the subfunctor. -/
theorem universalCocycle_mem : universalCocycle e ∈ T.obj A :=
  (e.homEquiv (𝟙 A)).property

/-- The cocycle classified by `g` is the image of the universal cocycle under `g`. -/
theorem coe_homEquiv_eq_map {B : CommAlgCat.{u} k} (g : A ⟶ B) :
    (e.homEquiv g).val = (universalCocycle e).map (AlgHom.mapValue g.hom)
      (mapValue_pointsAction ρ g.hom) := by
  rw [e.homEquiv_eq g]
  -- The subfunctor `T` acts on morphisms as the functor of crossed cocycles does.
  exact crossedCocycleFunctor_map_eq_map (HopfAlgebra.pointsFunctor (R := k) (H := H))
    (fun S ↦ pointsAction ρ S) (fun _ _ f γ x ↦ mapValue_pointsAction ρ f.hom γ x) g
    (universalCocycle e)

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

section Union

variable [TopologicalSpace Γ] {P : Subgroup Γ} [SeparatelyContinuousMul P] [CompactSpace P]
  [Algebra.FiniteType k H] {p : ℕ} [Fact p.Prime] {A : P.relOpenNormal → CommAlgCat.{u} k}

variable (T) in
/-- **The filtration by the finite-wild pieces.** Let `P` be a compact pro-`p` subgroup of `Γ` that
acts trivially on `H`, with `p` invertible in `k`, and let `T` be a subfunctor of the crossed
cocycles. The piece of `N`, an open subgroup of `P` that is normal in `Γ`, consists of the cocycles
in `T` that are trivial on `N`. The order on the subgroups is reversed, so that a smaller subgroup
gives a larger piece. -/
@[expose] noncomputable def wildFiltration (hP : P ≤ ρ.ker) (hp : IsProP p P) (hpk : IsUnit (p : k))
    (e : ∀ N : P.relOpenNormal, (T ⊓ cocyclesTrivialOn ρ N).toFunctor.CorepresentableBy (A N)) :
    AffineClopenFiltration (cocycleFunctor ρ) (P.relOpenNormal)ᵒᵈ where
  piece := ⟨fun N ↦ T ⊓ cocyclesTrivialOn ρ (N.ofDual : Subgroup Γ), fun _ _ h ↦
    inf_le_inf_left _ (crossedCocycleFunctor.trivialOn_antitone h)⟩
  coordinateRing N := A N.ofDual
  corepresentableBy N := e N.ofDual
  inf_le_piece N M :=
    le_inf (inf_le_left.trans inf_le_left) ((inf_le_inf inf_le_right inf_le_right).trans
      (crossedCocycleFunctor.trivialOn_sup (N.ofDual : Subgroup Γ) M.ofDual).ge)
  exists_idempotent N M _ := by
    have := Subgroup.quotient_finite_of_isOpen _ (Subgroup.isOpen_subgroupOf_relOpenNormal M.ofDual)
    have := ((M.ofDual : Subgroup Γ).subgroupOf P).finiteIndex_of_finite_quotient
    obtain ⟨n, hn⟩ := hp.exists_relIndex_eq_pow
      (Subgroup.isOpen_subgroupOf_relOpenNormal M.ofDual) ((N.ofDual : Subgroup Γ).subgroupOf P)
    rw [Subgroup.relIndex_subgroupOf (Subgroup.relOpenNormal_le N.ofDual)] at hn
    obtain ⟨ε, hε, hg⟩ := exists_isIdempotentElem_mem_cocyclesTrivialOn_iff (e M.ofDual)
      (N' := M.ofDual) (N := N.ofDual) inf_le_right ((Subgroup.relOpenNormal_le _).trans hP)
      (by rw [hn, Nat.cast_pow]; exact hpk.pow n)
    exact ⟨ε, hε, fun B g ↦ mem_inf_cocyclesTrivialOn_iff.trans <|
      (and_iff_right
        (mem_inf_cocyclesTrivialOn_iff.1 ((e M.ofDual).homEquiv g).property).1).trans <|
        (mem_cocyclesTrivialOn_iff_le ρ).symm.trans (hg g)⟩

variable (hP : P ≤ ρ.ker) (hp : IsProP p P) (hpk : IsUnit (p : k))
  (e : ∀ N : P.relOpenNormal, (T ⊓ cocyclesTrivialOn ρ N).toFunctor.CorepresentableBy (A N))

/-- The piece of `N` consists of the elements of `T` that are trivial on `N`. -/
theorem wildFiltration_piece (N : (P.relOpenNormal)ᵒᵈ) :
    (wildFiltration T hP hp hpk e).piece N = T ⊓ cocyclesTrivialOn ρ (N.ofDual : Subgroup Γ) :=
  rfl

/-- A cocycle lies in the piece of `N` when it lies in `T` and its kernel contains `N`. -/
theorem mem_wildFiltration_piece_iff {N : (P.relOpenNormal)ᵒᵈ} {B : CommAlgCat.{u} k}
    {c : CrossedCocycle (pointsAction ρ B)} :
    c ∈ ((wildFiltration T hP hp hpk e).piece N).obj B ↔
      c ∈ T.obj B ∧ (N.ofDual : Subgroup Γ) ≤ c.ker := by
  rw [wildFiltration_piece, mem_inf_cocyclesTrivialOn_iff]

/-- The union of the pieces consists of the elements of `T` that are trivial on an open subgroup of
`P` that is normal in `Γ`. -/
theorem mem_iSup_wildFiltration_piece_iff {B : CommAlgCat.{u} k}
    {c : CrossedCocycle (pointsAction ρ B)} :
    c ∈ (⨆ N, (wildFiltration T hP hp hpk e).piece N).obj B ↔
      c ∈ T.obj B ∧ ∃ N : P.relOpenNormal, (N : Subgroup Γ) ≤ c.ker := by
  refine (Set.ext_iff.1 (Subfunctor.iSup_obj (wildFiltration T hP hp hpk e).piece B) c).trans
    (Set.mem_iUnion.trans ?_)
  exact (exists_congr fun N ↦ mem_wildFiltration_piece_iff hP hp hpk e).trans
    (exists_and_left.trans (and_congr_right' OrderDual.exists))

/-- **The strata are the loci of constant wild kernel.** A prime `x` of the coordinate ring of the
piece `N` lies in the stratum of `N` when `N` is exactly the subgroup of the elements of `P` at
which the universal cocycle is trivial modulo `x`. -/
theorem ι_mem_range_stratumι_wildFiltration_iff [P.Normal] (N : P.relOpenNormal)
    (x : PrimeSpectrum (A N)) :
    ((wildFiltration T hP hp hpk e).ι (.toDual N)).left x ∈
        Set.range ((wildFiltration T hP hp hpk e).stratumι (.toDual N)).left ↔
      P ⊓ ((universalCocycle (e N)).map (AlgHom.mapValue (Ideal.Quotient.mkₐ k x.asIdeal))
        (mapValue_pointsAction ρ _)).ker = N := by
  set c := (universalCocycle (e N)).map (AlgHom.mapValue (Ideal.Quotient.mkₐ k x.asIdeal))
    (mapValue_pointsAction ρ _)
  have hx : ((e N).homEquiv (CommAlgCat.quotientMk x.asIdeal)).val = c := by
    simpa only [CommAlgCat.hom_quotientMk] using
      coe_homEquiv_eq_map (e N) (CommAlgCat.quotientMk x.asIdeal)
  have hcN : c ∈ T.obj (.of k (A N ⧸ x.asIdeal)) ∧ (N : Subgroup Γ) ≤ c.ker :=
    mem_inf_cocyclesTrivialOn_iff.1
      (hx ▸ ((e N).homEquiv (CommAlgCat.quotientMk x.asIdeal)).property)
  have key (M : (P.relOpenNormal)ᵒᵈ) :
      (((wildFiltration T hP hp hpk e).corepresentableBy (.toDual N)).homEquiv
          (CommAlgCat.quotientMk x.asIdeal)).val ∈
        ((wildFiltration T hP hp hpk e).piece M).obj _ ↔ (M.ofDual : Subgroup Γ) ≤ c.ker := by
    -- By definition, `e N` corepresents the piece of `N`.
    exact (iff_of_eq (congrArg (· ∈ _) hx)).trans <|
      (mem_wildFiltration_piece_iff hP hp hpk e).trans (and_iff_right hcN.1)
  have hNc : (N : Subgroup Γ) ≤ P ⊓ c.ker := le_inf (Subgroup.relOpenNormal_le N) hcN.2
  refine ((wildFiltration T hP hp hpk e).ι_mem_range_stratumι_iff x).trans <|
    (forall₂_congr fun M _ ↦ not_congr (key M)).trans ⟨fun h ↦ ?_, fun h M hM hMc ↦ ?_⟩
  · by_contra hne
    -- The wild kernel is open in `P` and normal, so it is a larger element of the lattice.
    let K : P.relOpenNormal := ⟨P ⊓ c.ker, Subgroup.mem_relOpenNormal.2
      ⟨c.normal_inf_ker (hP.trans (ker_le_ker_pointsAction ρ _)),
        inf_le_left, Subgroup.isOpen_mono (Subgroup.comap_mono hNc)
          (Subgroup.isOpen_subgroupOf_relOpenNormal N)⟩⟩
    have hK : N < K := lt_of_le_of_ne hNc fun h ↦ hne (congrArg Subtype.val h).symm
    exact h (.toDual K) (OrderDual.toDual_lt_toDual.2 hK) inf_le_right
  · exact (OrderDual.lt_toDual.1 hM).not_ge
      ((le_inf (Subgroup.relOpenNormal_le M.ofDual) hMc).trans h.le)

end Union

end TauCeti.CommHopfAlgCat
