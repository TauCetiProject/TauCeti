/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Dimension.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.FieldIntersection
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Fibration
import TauCeti.FieldTheory.IntermediateField.Adjoin.AlgebraicIndependent

/-!
# Dimensions of fibres of maps of functors on perfect algebras

Let `k` be a field of characteristic `p` and `π : F ⟶ G` a map of functors on perfect `k`-algebras.
We compare the dimension of `F` with the dimension of `G` and the dimensions of the fibres of `π`
over points of `G` in algebraically closed fields `K`. These fibres are functors on perfect
`K`-algebras, and their dimensions are formed over `K`.

If all these fibres have dimension at most `d`, then `dim F ≤ dim G + d`. If they all have dimension
at least `d`, and `G` preserves intersections of perfect fields, for instance because it is a
perfect scheme, then `dim G + d ≤ dim F`. No finiteness of `F`, `G` or `π` is needed, because the
dimension is defined by the transcendence degrees of points and not by chains of closed subsets.
Some condition on `G` is needed for the second statement. For instance, let `F(A)` be the set of
elements of `A` whose image in every field is transcendental over `k`, and let `G(A)` be a point if
`F(A)` is not empty, and empty otherwise. Then `F`, `G` and all fibres of `F ⟶ G` have dimension
one.

For the proof of the second statement, let `z` be a point of the fibre over `g ∈ G(K)`. Suppose that
its image in `F` is defined over a perfect field `L`, and embed `K` and `L` in a perfect field `N`.
Then `g` is defined over the intersection `K₁` of `K` and `L`, and `z` is defined over the perfect
closure of the compositum `K L`, whose transcendence degree over `K` is at most that of `L` over
`K₁`.

## Main results

* `TauCeti.FunctorOfPoints.Perfect.dimension_le_dimension_add`,
  `TauCeti.FunctorOfPoints.Perfect.dimension_add_le_dimension`,
  `TauCeti.FunctorOfPoints.Perfect.dimension_eq_dimension_add`: upper bound, lower bound and formula
  for the dimension of `F`, in terms of the dimensions of `G` and of the geometric fibres.
* `TauCeti.FunctorOfPoints.Perfect.dimension_eq_dimension_add_of_bijOn`: the formula when the
  fibres are parametrised by functors of the same dimension, bijectively on perfect field points.
* `TauCeti.FunctorOfPoints.Perfect.dimension_preimage_eq_dimension_add_of_bijOn`: the same formula
  for the preimage of a subfunctor.
* `TauCeti.FunctorOfPoints.Perfect.pointSet.trdeg_mk_app_le`,
  `TauCeti.FunctorOfPoints.Perfect.IsFiber.trdeg_add_trdeg_le_trdeg_mk_app`: the transcendence
  degree of a point of `F` in the fibre over `g ∈ G(K)`, compared with that of the point of the
  fibre.
* `TauCeti.FunctorOfPoints.Perfect.exists_comp_map_eq_and_trdeg_add_le`: the perfect compositum of
  two perfect fields, with the bound on its transcendence degree.
* `TauCeti.FunctorOfPoints.Perfect.PreservesFieldIntersections.exists_comp_map_eq_and_trdeg_add_le`:
  the version of this bound for two representatives of the same point.

## References

* [Stacks Project, Lemma 29.29.2](https://stacks.math.columbia.edu/tag/02JS), for the transcendence
  degrees of points in the fibres of morphisms of schemes.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math. 185
  (2017), for the dimension of perfect schemes.
-/

public section

open CategoryTheory CommAlgCat TauCeti.CommAlgCat

universe v w u

namespace TauCeti.FunctorOfPoints.Perfect

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] {F G : PerfectFpAlgCat.{w} p k ⥤ Type v}

/-- **The perfect compositum.** Let `L` and `K` be subfields over `k` of a perfect extension field
`N` of `K`, and let `K₁` be a field contained in both. Then `L` is contained in a perfect extension
field `C` of `K` in `N` with `trdeg(K₁/k) + trdeg(C/K) ≤ trdeg(L/k)`. -/
theorem exists_comp_map_eq_and_trdeg_add_le {K : Type w} [Field K] [Algebra k K]
    {hK : CommAlgCat.isPerfectFpAlgebra p (of k K)} {K₁ L : PerfectFpAlgCat.{w} p k}
    {N : PerfectFpAlgCat.{w} p K} (hK₁ : IsField K₁.obj) (hL : IsField L.obj) (hN : IsField N.obj)
    {α : K₁ ⟶ L} {β : K₁ ⟶ ⟨of k K, hK⟩}
    {φ : L ⟶ (perfectRestrictScalars (algebraMap k K)).obj N}
    (h : α ≫ φ = β ≫ perfectStructureMap (S := ⟨of k K, hK⟩) N) :
    ∃ (C : PerfectFpAlgCat.{w} p K) (_ : IsField C.obj) (ι : C ⟶ N)
      (χ : L ⟶ (perfectRestrictScalars (algebraMap k K)).obj C),
      χ ≫ (perfectRestrictScalars (algebraMap k K)).map ι = φ ∧
        Algebra.trdeg k K₁.obj + Algebra.trdeg K C.obj ≤ Algebra.trdeg k L.obj := by
  obtain ⟨N, _, _, _, _, hN', rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hN
  obtain ⟨L, _, _, _, _, hL', rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hL
  obtain ⟨K₁, _, _, _, _, hK₁', rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hK₁
  -- Restriction of scalars to `k` does not change the underlying rings and maps.
  let α' : K₁ →+* L := α.hom.hom.toRingHom
  let β' : K₁ →+* K := β.hom.hom.toRingHom
  let φ' : L →+* N := φ.hom.hom.toRingHom
  algebraize [α', β', φ', φ'.comp α']
  have : IsScalarTower K₁ K N := .of_algebraMap_eq fun a ↦
    (DFunLike.congr_fun (congrArg (fun f ↦ f.hom.hom) h) a).trans
      (perfectStructureMap_hom_hom_apply _ _)
  have : IsScalarTower k K₁ L := .of_algebraMap_eq fun a ↦ (α.hom.hom.commutes a).symm
  obtain ⟨C, hLC, hC, hle⟩ :=
    exists_perfectRing_lift_trdeg_le (F := K₁) (K := K) (L := L) (E := N) p
  rw [Cardinal.lift_id, Cardinal.lift_id] at hle
  let ι : (⟨of K C, CommAlgCat.isPerfectFpAlgebra_iff.2 ⟨hC, CharP.cast_eq_zero C p⟩⟩ :
    PerfectFpAlgCat.{w} p K) ⟶ ⟨of K N, hN'⟩ := ObjectProperty.homMk (ofHom C.val)
  obtain ⟨χ, hχ⟩ := PerfectFpAlgCat.exists_comp_eq_of_injective (φ := φ)
    (ι := (perfectRestrictScalars (algebraMap k K)).map ι) Subtype.val_injective
    fun a ↦ ⟨⟨_, hLC a⟩, rfl⟩
  refine ⟨_, Field.toIsField C, ι, χ, hχ, ?_⟩
  rw [← trdeg_add_eq k K₁ (A := L)]
  gcongr

/-- **Two representatives of a point.** Let `F` preserve intersections of fields. Let `N` be a
perfect extension field of `K`, let `ψ : L ⟶ N` be a map of perfect fields over `k`, and let
`x ∈ F(K)` and `y ∈ F(L)` have the same image in `F(N)`. Then `L` is contained in a perfect
extension field `C` of `K` in `N` such that the transcendence degrees of the point `x` over `k` and
of `C` over `K` have at most the sum `trdeg(L/k)`. -/
theorem PreservesFieldIntersections.exists_comp_map_eq_and_trdeg_add_le
    (hF : PreservesFieldIntersections F) {K : Type w} [Field K] [Algebra k K]
    {hK : CommAlgCat.isPerfectFpAlgebra p (of k K)} {L : PerfectFpAlgCat.{w} p k}
    {N : PerfectFpAlgCat.{w} p K} (hL : IsField L.obj) (hN : IsField N.obj)
    {ψ : L ⟶ (perfectRestrictScalars (algebraMap k K)).obj N} {x : F.obj ⟨of k K, hK⟩}
    {y : F.obj L} (h : F.map (perfectStructureMap (S := ⟨of k K, hK⟩) N) x = F.map ψ y) :
    ∃ (C : PerfectFpAlgCat.{w} p K) (_ : IsField C.obj) (ι : C ⟶ N)
      (χ : L ⟶ (perfectRestrictScalars (algebraMap k K)).obj C),
      χ ≫ (perfectRestrictScalars (algebraMap k K)).map ι = ψ ∧
        (pointSet.mk (Field.toIsField K) x).trdeg + (Algebra.trdeg K C.obj).toENat ≤
          (Algebra.trdeg k L.obj).toENat := by
  obtain ⟨K₁, hK₁, α, β, z, hαβ, -, hz⟩ := hF.exists_map_eq hL (Field.toIsField K) hN ψ
    (perfectStructureMap (S := ⟨of k K, hK⟩) N) h.symm
  obtain ⟨C, hC, ι, χ, hχ, hle⟩ := Perfect.exists_comp_map_eq_and_trdeg_add_le hK₁ hL hN hαβ
  refine ⟨C, hC, ι, χ, hχ, ?_⟩
  rw [← hz, pointSet.mk_map hK₁]
  refine (add_le_add_left (pointSet.trdeg_mk_le hK₁ z) _).trans ?_
  rw [← map_add]
  exact OrderHomClass.mono _ hle

variable {K : Type w} [Field K] [Algebra k K] {H : PerfectFpAlgCat.{w} p K ⥤ Type v}
  {j : H ⟶ perfectRestrictScalars (algebraMap k K) ⋙ F}

namespace pointSet

/-- Let `H` be a functor on perfect `K`-algebras with a natural map `j` to the restriction of `F`,
for instance a fibre. Equal points of `H` have equal images among the points of `F`. -/
theorem mk_app_eq_mk_app {T T' : PerfectFpAlgCat.{w} p K} {hT : IsField T.obj}
    {hT' : IsField T'.obj} {z : H.obj T} {z' : H.obj T'}
    (h : mk hT z = mk hT' z') :
    mk (F := F) (K := (perfectRestrictScalars (algebraMap k K)).obj T) hT (j.app T z) =
      mk (K := (perfectRestrictScalars (algebraMap k K)).obj T') hT' (j.app T' z') := by
  obtain ⟨E, hE, φ, ψ, h⟩ := mk_eq_mk_iff.1 h
  refine mk_eq_mk_iff.2 ⟨(perfectRestrictScalars (algebraMap k K)).obj E, hE,
    (perfectRestrictScalars _).map φ, (perfectRestrictScalars _).map ψ, ?_⟩
  rw [← Functor.comp_map, ← Functor.comp_map, ← NatTrans.naturality_apply, h,
    NatTrans.naturality_apply]

/-- Let `H` be a functor on perfect `K`-algebras with a natural map `j` to the restriction of `F`,
for instance a fibre, and let `z` be a point of `H`. The transcendence degree over `k` of the image
of `z` in `F` is at most the sum of the transcendence degree of `K` over `k` and that of `z` over
`K`. -/
theorem trdeg_mk_app_le {T : PerfectFpAlgCat.{w} p K} (hT : IsField T.obj) (z : H.obj T) :
    (mk (F := F) (K := (perfectRestrictScalars (algebraMap k K)).obj T) hT
      (j.app T z)).trdeg ≤ (Algebra.trdeg k K).toENat + (mk hT z).trdeg := by
  obtain ⟨T', hT', z', hz, h⟩ := (mk hT z).exists_mk_eq_toENat_trdeg_eq
  rw [← h, ← mk_app_eq_mk_app hz]
  refine (trdeg_mk_le _ _).trans_eq ?_
  rw [trdeg_perfectRestrictScalars_obj hT', map_add]

end pointSet

namespace IsFiber

variable {π : F ⟶ G} {hK : CommAlgCat.isPerfectFpAlgebra p (of k K)} {g : G.obj ⟨of k K, hK⟩}

/-- Suppose that `G` preserves intersections of fields, and let `z` be a point of the fibre over
`g ∈ G(K)`. The transcendence degree over `k` of the image of `z` in `F` is at least the sum of the
transcendence degree of `g` over `k` and that of `z` over `K`. -/
theorem trdeg_add_trdeg_le_trdeg_mk_app (hj : IsFiber π g j) (hG : PreservesFieldIntersections G)
    {T : PerfectFpAlgCat.{w} p K} (hT : IsField T.obj) (z : H.obj T) :
    (pointSet.mk (Field.toIsField K) g).trdeg + (pointSet.mk hT z).trdeg ≤
    (pointSet.mk (F := F) (K := (perfectRestrictScalars (algebraMap k K)).obj T) hT
      (j.app T z)).trdeg := by
  refine pointSet.le_trdeg_iff.2 fun L hL x hx ↦ ?_
  obtain ⟨M, hM, φ, ψ, h⟩ := pointSet.mk_eq_mk_iff.1 hx
  -- Read `M` as an extension field `N` of `K`.
  obtain ⟨N, e, ψ', hψ'⟩ := exists_iso_perfectRestrictScalars_map_eq (S := ⟨of k K, hK⟩) ψ
  have hN : IsField N.obj :=
    (algEquivOfIso ((isPerfectFpAlgebra p).ι.mapIso e)).symm.toMulEquiv.isField hM
  have h' : F.map (φ ≫ e.hom) x = j.app N (H.map ψ' z) := by
    rw [NatTrans.naturality_apply, Functor.comp_map, hψ', Functor.map_comp_apply,
      Functor.map_comp_apply, h]
  generalize φ ≫ e.hom = φ at h'
  obtain ⟨C, hC, ι, χ, hχ, hle⟩ := hG.exists_comp_map_eq_and_trdeg_add_le hL hN (ψ := φ)
    (x := g) (y := π.app L x) (by rw [← NatTrans.naturality_apply, h', hj.app_app])
  have : Nontrivial ((perfectRestrictScalars (algebraMap k K)).obj N).obj := hN.nontrivial
  obtain ⟨z', hz'⟩ := hj.exists_map_eq (S := ⟨of k K, hK⟩) (T := C) ι
    (hG.map_injective hC _) (y := F.map χ x) (z := H.map ψ' z)
    (by rw [← Functor.map_comp_apply, hχ, h'])
  have hz : pointSet.mk hT z = pointSet.mk hC z' :=
    pointSet.mk_eq_mk_iff.2 ⟨_, hN, ψ', ι, hz'.symm⟩
  rw [hz]
  exact (add_le_add_right (pointSet.trdeg_mk_le hC z') _).trans hle

/-- A point of `F` with the same image in the points of `G` as `g ∈ G(K)` comes from a point of the
fibre over `g`. -/
theorem exists_mk_app_eq (hj : IsFiber π g j) {x : pointSet F}
    (hx : pointSet.map π x = pointSet.mk (Field.toIsField K) g) :
    ∃ (T : PerfectFpAlgCat.{w} p K) (hT : IsField T.obj) (z : H.obj T),
      pointSet.mk (K := (perfectRestrictScalars (algebraMap k K)).obj T) hT (j.app T z) = x := by
  induction x with | mk L hL x =>
  rw [pointSet.map_mk, pointSet.mk_eq_mk_iff] at hx
  obtain ⟨M, hM, φ, ψ, h⟩ := hx
  obtain ⟨T, e, z, -, hz⟩ := hj.exists_app_eq (y := F.map φ x) (θ := ψ)
    (by rw [NatTrans.naturality_apply, h])
  have hT : IsField T.obj :=
    (algEquivOfIso ((isPerfectFpAlgebra p).ι.mapIso e)).symm.toMulEquiv.isField hM
  exact ⟨T, hT, z, by rw [hz, pointSet.mk_map hM, pointSet.mk_map hL]⟩

end IsFiber

/-- **Upper bound for the dimension by the geometric fibres.** Let `π : F ⟶ G` be a map whose fibres
over all points of `G` in algebraically closed fields have dimension at most `d`. Then the dimension
of `F` is at most that of `G` plus `d`. -/
theorem dimension_le_dimension_add {π : F ⟶ G} {d : WithBot ℕ∞}
    (hπ : ∀ (K : Type w) [Field K] [IsAlgClosed K] [Algebra k K]
      (hK : CommAlgCat.isPerfectFpAlgebra p (of k K)) (g : G.obj ⟨of k K, hK⟩),
      ∃ (H : PerfectFpAlgCat.{w} p K ⥤ Type v)
        (j : H ⟶ perfectRestrictScalars (algebraMap k K) ⋙ F),
        IsFiber π g j ∧ dimension H ≤ d) :
    dimension F ≤ dimension G + d := by
  refine dimension_le_iff.2 fun x ↦ ?_
  obtain ⟨K, _, _, _, hK, g, hg, htr⟩ :=
    (pointSet.map π x).exists_isAlgClosed_mk_eq_toENat_trdeg_eq
  obtain ⟨H, j, hj, hd⟩ := hπ K hK g
  obtain ⟨T, hT, z, rfl⟩ := hj.exists_mk_app_eq hg.symm
  refine (WithBot.coe_le_coe.2 (pointSet.trdeg_mk_app_le hT z)).trans ?_
  rw [WithBot.coe_add, htr]
  exact add_le_add (trdeg_le_dimension _) ((trdeg_le_dimension _).trans hd)

/-- **Lower bound for the dimension by the geometric fibres.** Let `π : F ⟶ G` be a map whose fibres
over all points of `G` in algebraically closed fields have dimension at least `d`, and suppose that
`G` preserves intersections of fields, as every perfect scheme does. Then the dimension of `F` is at
least that of `G` plus `d`. For `d ≠ ⊥` the condition on the fibres contains the surjectivity of `π`
on points. -/
theorem dimension_add_le_dimension {π : F ⟶ G} (hG : PreservesFieldIntersections G)
    {d : WithBot ℕ∞}
    (hπ : ∀ (K : Type w) [Field K] [IsAlgClosed K] [Algebra k K]
      (hK : CommAlgCat.isPerfectFpAlgebra p (of k K)) (g : G.obj ⟨of k K, hK⟩),
      ∃ (H : PerfectFpAlgCat.{w} p K ⥤ Type v)
        (j : H ⟶ perfectRestrictScalars (algebraMap k K) ⋙ F),
        IsFiber π g j ∧ d ≤ dimension H) :
    dimension G + d ≤ dimension F := by
  rw [add_comm, add_dimension_le_iff]
  intro y
  obtain ⟨K, _, _, _, hK, g, rfl, -⟩ := y.exists_isAlgClosed_mk_eq_toENat_trdeg_eq
  obtain ⟨H, j, hj, hd⟩ := hπ K hK g
  rw [add_comm]
  refine (add_le_add_right hd _).trans (add_dimension_le_iff.2 fun z ↦ ?_)
  induction z with | mk T hT z =>
  rw [← WithBot.coe_add]
  exact (WithBot.coe_le_coe.2 (hj.trdeg_add_trdeg_le_trdeg_mk_app hG hT z)).trans
    (trdeg_le_dimension _)

/-- **The dimension of a map with equidimensional geometric fibres.** Let `π : F ⟶ G` be a map whose
fibres over all points of `G` in algebraically closed fields have dimension `d`, and suppose that
`G` preserves intersections of fields. Then the dimension of `F` is that of `G` plus `d`. -/
theorem dimension_eq_dimension_add {π : F ⟶ G} (hG : PreservesFieldIntersections G)
    {d : WithBot ℕ∞}
    (hπ : ∀ (K : Type w) [Field K] [IsAlgClosed K] [Algebra k K]
      (hK : CommAlgCat.isPerfectFpAlgebra p (of k K)) (g : G.obj ⟨of k K, hK⟩),
      ∃ (H : PerfectFpAlgCat.{w} p K ⥤ Type v)
        (j : H ⟶ perfectRestrictScalars (algebraMap k K) ⋙ F),
        IsFiber π g j ∧ dimension H = d) :
    dimension F = dimension G + d :=
  (dimension_le_dimension_add fun K _ _ _ hK g ↦
    let ⟨H, j, hj, h⟩ := hπ K hK g; ⟨H, j, hj, h.le⟩).antisymm <|
    dimension_add_le_dimension hG fun K _ _ _ hK g ↦
      let ⟨H, j, hj, h⟩ := hπ K hK g; ⟨H, j, hj, h.ge⟩

/-- **The dimension of a map in terms of parametrisations of its geometric fibres.** Let `π : F ⟶ G`
be a map such that `G` preserves intersections of fields. Suppose that for every point `g` of `G` in
an algebraically closed field `K`, there is a functor `H` of dimension `d` on perfect `K`-algebras
with a natural map to `F` which, over every perfect field, is a bijection onto the points of the
fibre over `g`. Then the dimension of `F` is that of `G` plus `d`. In contrast to
`TauCeti.FunctorOfPoints.Perfect.dimension_eq_dimension_add`, `H` need not be the fibre itself. -/
theorem dimension_eq_dimension_add_of_bijOn {π : F ⟶ G} (hG : PreservesFieldIntersections G)
    {d : WithBot ℕ∞}
    (hπ : ∀ (K : Type w) [Field K] [IsAlgClosed K] [Algebra k K]
      (hK : CommAlgCat.isPerfectFpAlgebra p (of k K)) (g : G.obj ⟨of k K, hK⟩),
      ∃ (H : PerfectFpAlgCat.{w} p K ⥤ Type v)
        (j : H ⟶ perfectRestrictScalars (algebraMap k K) ⋙ F),
        (∀ T : PerfectFpAlgCat.{w} p K, IsField T.obj →
          Set.BijOn (j.app T) Set.univ ((fiber (S := ⟨of k K, hK⟩) π g).obj T)) ∧
        dimension H = d) :
    dimension F = dimension G + d :=
  dimension_eq_dimension_add hG fun K _ _ _ hK g ↦ by
    obtain ⟨H, j, hj, hd⟩ := hπ K hK g
    exact ⟨_, _, isFiber_fiber_ι π g,
      (dimension_eq_dimension_toFunctor_of_bijOn j hj).symm.trans hd⟩

/-- **The dimension of a preimage in terms of parametrisations of the geometric fibres.** Let
`π : F ⟶ G` be a map such that `G` preserves intersections of fields, and whose fibres over the
points of `G` in algebraically closed fields are parametrised by functors of dimension `d` as in
`TauCeti.FunctorOfPoints.Perfect.dimension_eq_dimension_add_of_bijOn`. Then the preimage of every
subfunctor `Y` of `G` whose inclusion is a fieldwise embedding has the dimension of `Y` plus `d`. -/
theorem dimension_preimage_eq_dimension_add_of_bijOn {π : F ⟶ G}
    (hG : PreservesFieldIntersections G) {d : WithBot ℕ∞}
    (hπ : ∀ (K : Type w) [Field K] [IsAlgClosed K] [Algebra k K]
      (hK : CommAlgCat.isPerfectFpAlgebra p (of k K)) (g : G.obj ⟨of k K, hK⟩),
      ∃ (H : PerfectFpAlgCat.{w} p K ⥤ Type v)
        (j : H ⟶ perfectRestrictScalars (algebraMap k K) ⋙ F),
        (∀ T : PerfectFpAlgCat.{w} p K, IsField T.obj →
          Set.BijOn (j.app T) Set.univ ((fiber (S := ⟨of k K, hK⟩) π g).obj T)) ∧
        dimension H = d) {Y : Subfunctor G} (hY : IsFieldwiseEmbedding Y.ι) :
    dimension (Y.preimage π).toFunctor = dimension Y.toFunctor + d :=
  dimension_eq_dimension_add (π := Y.fromPreimage π) (hG.of_isFieldwiseEmbedding hY)
    fun K _ _ _ hK g ↦ by
      obtain ⟨H, j, hj, hd⟩ := hπ K hK g.val
      obtain ⟨j', hj'⟩ := (isFiber_fiber_ι π g.val).exists_isFiber_fromPreimage
      exact ⟨_, j', hj', (dimension_eq_dimension_toFunctor_of_bijOn j hj).symm.trans hd⟩

end TauCeti.FunctorOfPoints.Perfect
