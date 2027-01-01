/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Points
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import TauCeti.Data.ENat.Lattice
import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# The dimension of a functor on perfect algebras

Let `k` be a field, `p` a prime and `F` a functor on perfect `k`-algebras of characteristic `p`. The
*transcendence degree* of a point `x` of `F` is the smallest transcendence degree over `k` of a
perfect field over which `x` is defined, and the *dimension* of `F` is the supremum of the
transcendence degrees of its points. It is an element of `WithBot ℕ∞`, equal to `⊥` when `F` has no
points over perfect fields.

If `F` is a perfect scheme, the transcendence degree of a point is that of its residue field. If
moreover `F` is locally the perfection of a scheme of finite type over `k`, the supremum is the
Krull dimension of the underlying topological space; for affine schemes this is proved in
`TauCeti.AlgebraicGeometry.FunctorOfPoints.Perfect.Dimension.Affine`. Without this finiteness the
two numbers differ in general: the spectrum of a perfect field which is transcendental over `k` has
topological dimension zero, and positive dimension here.

The definition makes sense before `F` is known to be a perfect scheme. It only sees the points over
perfect fields, so it can be computed on a decomposition of `F` into loci which is only given on
such points, such as a stratification, and it does not change under maps which are bijective on such
points, such as universal homeomorphisms.

## Main definitions

* `TauCeti.FunctorOfPoints.Perfect.pointSet.trdeg x`: the transcendence degree of a point.
* `TauCeti.FunctorOfPoints.Perfect.dimension F`: the dimension of `F`.

## Main results

* `TauCeti.FunctorOfPoints.Perfect.pointSet.exists_isAlgClosed_mk_eq_toENat_trdeg_eq`: every point
  is defined over an algebraically closed field with the transcendence degree of the point.
* `TauCeti.FunctorOfPoints.Perfect.pointSet.trdeg_eq_zero_iff`: the points of transcendence degree
  `0` are those defined over an algebraic extension.
* `TauCeti.FunctorOfPoints.Perfect.IsFieldwiseEmbedding.dimension_le`: the dimension is monotone
  for fieldwise embeddings.
* `TauCeti.FunctorOfPoints.Perfect.IsFieldwiseEmbedding.dimension_le_of_range_subset`: the source
  of a fieldwise embedding into `F` whose points lift along `G ⟶ F` has at most the dimension of
  `G`.
* `TauCeti.FunctorOfPoints.Perfect.dimension_eq_iSup` and
  `TauCeti.FunctorOfPoints.Perfect.dimension_toFunctor_eq_iSup`: the dimension of `F` is the
  supremum of the dimensions of the members of a covering or stratification.
* `TauCeti.FunctorOfPoints.Perfect.dimension_eq_of_equiv`: the dimension only depends on the points
  over perfect fields; `TauCeti.FunctorOfPoints.Perfect.dimension_eq_of_bijective` is the case of a
  natural map which is bijective on these points, and
  `TauCeti.FunctorOfPoints.Perfect.dimension_eq_dimension_toFunctor_of_bijOn` and
  `TauCeti.FunctorOfPoints.Perfect.dimension_toFunctor_eq_of_bijOn` are versions for subfunctors.
* `TauCeti.FunctorOfPoints.Perfect.dimension_eq_of_surjective_of_mem_range` and
  `TauCeti.FunctorOfPoints.Perfect.dimension_preimage_eq`: a surjection with discrete geometric
  fibres preserves the dimension, also that of preimages.

## References

* [Stacks Project, Lemma 33.20.3](https://stacks.math.columbia.edu/tag/0A21), for the dimension of
  schemes locally of finite type over a field in terms of transcendence degrees.
* X. Zhu, *Affine Grassmannians and the geometric Satake in mixed characteristic*, Ann. of Math. 185
  (2017), for the dimension of perfect schemes and of affine Deligne-Lusztig varieties.
-/

public section

open CategoryTheory CommAlgCat TauCeti.CommAlgCat Opposite

universe v v' w u

namespace TauCeti.FunctorOfPoints.Perfect

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k]

omit [Fact p.Prime] in
/-- For a perfect extension field `T` of `K`, the transcendence degree over `k` is the sum of the
transcendence degrees of `K` over `k` and of `T` over `K`. -/
theorem trdeg_perfectRestrictScalars_obj {K : Type w} [Field K] [Algebra k K]
    {T : PerfectFpAlgCat.{w} p K} (hT : IsField T.obj) :
    Algebra.trdeg k ((perfectRestrictScalars (algebraMap k K)).obj T).obj =
      Algebra.trdeg k K + Algebra.trdeg K T.obj := by
  let := hT.toField
  -- The restriction of `T` to `k` has the underlying ring `T` and this algebra structure.
  let : Algebra k T.obj := Algebra.compHom _ (algebraMap k K)
  have : IsScalarTower k K T.obj := .of_algebraMap_eq' rfl
  exact (trdeg_add_eq k K (A := T.obj)).symm

/-! ### The transcendence degree of a point -/

namespace pointSet

variable {F G : PerfectFpAlgCat.{w} p k ⥤ Type v}

/-- If `F` has a point, then `k` has characteristic `p`, because it is contained in a field of
characteristic `p`. -/
protected theorem charP (x : pointSet F) : CharP k p := by
  obtain ⟨K, hK, -, -⟩ := x.exists_mk_eq
  have := hK.nontrivial
  exact K.property.charP_base

/-- The transcendence degree over `k` of a point `x` of `F`: the smallest transcendence degree of a
perfect field `K` such that `x` is represented by an element of `F(K)`. All infinite cardinals are
identified with `⊤`. -/
noncomputable def trdeg (x : pointSet F) : ℕ∞ :=
  ⨅ (K : PerfectFpAlgCat.{w} p k) (hK : IsField K.obj) (y : F.obj K) (_ : mk hK y = x),
    (Algebra.trdeg k K.obj).toENat

/-- The transcendence degree of a point is at least `n` exactly when every perfect field over which
the point is defined has transcendence degree at least `n`. -/
theorem le_trdeg_iff {x : pointSet F} {n : ℕ∞} : n ≤ x.trdeg ↔
    ∀ (K : PerfectFpAlgCat.{w} p k) (hK : IsField K.obj) (y : F.obj K), mk hK y = x →
      n ≤ (Algebra.trdeg k K.obj).toENat := by
  simp only [trdeg, le_iInf_iff]

/-- A point which is defined over `K` has at most the transcendence degree of `K`. -/
theorem trdeg_mk_le {K : PerfectFpAlgCat.{w} p k} (hK : IsField K.obj) (y : F.obj K) :
    (mk hK y).trdeg ≤ (Algebra.trdeg k K.obj).toENat :=
  le_trdeg_iff.1 le_rfl K hK y rfl

/-- The transcendence degree of a point is attained: the point is defined over a perfect field of
this transcendence degree. -/
theorem exists_mk_eq_toENat_trdeg_eq (x : pointSet F) :
    ∃ (K : PerfectFpAlgCat.{w} p k) (hK : IsField K.obj) (y : F.obj K),
      mk hK y = x ∧ (Algebra.trdeg k K.obj).toENat = x.trdeg := by
  let ι := {y : Σ K : PerfectFpAlgCat.{w} p k, F.obj K // ∃ hK : IsField y.1.obj, mk hK y.2 = x}
  have : Nonempty ι := by
    induction x with | mk K hK y => exact ⟨⟨K, y⟩, hK, rfl⟩
  obtain ⟨⟨⟨K, y⟩, hK, hy⟩, h⟩ :=
    ENat.exists_eq_iInf fun y : ι ↦ (Algebra.trdeg k y.val.fst.obj).toENat
  refine ⟨K, hK, y, hy, le_antisymm (le_trdeg_iff.2 fun L hL z hz ↦ ?_) (hy ▸ trdeg_mk_le hK y)⟩
  exact h.trans_le (iInf_le _ (⟨⟨L, z⟩, hL, hz⟩ : ι))

/-- Every point is defined over an algebraically closed field whose transcendence degree is that of
the point. -/
theorem exists_isAlgClosed_mk_eq_toENat_trdeg_eq (x : pointSet F) :
    ∃ (K : Type w) (_ : Field K) (_ : IsAlgClosed K) (_ : Algebra k K)
      (hK : CommAlgCat.isPerfectFpAlgebra p (of k K)) (y : F.obj ⟨of k K, hK⟩),
      mk (Field.toIsField K) y = x ∧ (Algebra.trdeg k K).toENat = x.trdeg := by
  obtain ⟨K, hK, y, rfl, h⟩ := x.exists_mk_eq_toENat_trdeg_eq
  obtain ⟨K, _, _, _, _, hK', rfl⟩ := PerfectFpAlgCat.exists_eq_mk_of_isField hK
  let Ω := AlgebraicClosure K
  let E : PerfectFpAlgCat.{w} p k :=
    ⟨of k Ω, CommAlgCat.isPerfectFpAlgebra_iff.2 ⟨inferInstance, CharP.cast_eq_zero Ω p⟩⟩
  let i : (⟨of k K, hK'⟩ : PerfectFpAlgCat.{w} p k) ⟶ E :=
    ObjectProperty.homMk (ofHom (IsScalarTower.toAlgHom k K Ω))
  exact ⟨Ω, inferInstance, inferInstance, inferInstance, E.property, F.map i y,
    pointSet.mk_map hK _ i y, by rw [← h, ← trdeg_eq_of_isAlgebraic_top (S := K)]⟩

/-- A point has transcendence degree `0` exactly when it is defined over a perfect field which is
algebraic over `k`. -/
protected theorem trdeg_eq_zero_iff {x : pointSet F} : x.trdeg = 0 ↔
    ∃ (K : PerfectFpAlgCat.{w} p k) (hK : IsField K.obj) (y : F.obj K),
      mk hK y = x ∧ Algebra.IsAlgebraic k K.obj := by
  have h {K : PerfectFpAlgCat.{w} p k} (hK : IsField K.obj) :
      (Algebra.trdeg k K.obj).toENat = 0 ↔ Algebra.IsAlgebraic k K.obj := by
    let := hK.toField
    rw [Cardinal.toENat_eq_zero, trdeg_eq_zero_iff]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨K, hK, y, hy, hKy⟩ := x.exists_mk_eq_toENat_trdeg_eq
    exact ⟨K, hK, y, hy, (h hK).1 (hKy.trans hx)⟩
  · rintro ⟨K, hK, y, rfl, hKalg⟩
    exact nonpos_iff_eq_zero.1 ((trdeg_mk_le hK y).trans_eq ((h hK).2 hKalg))

/-- Natural maps do not increase the transcendence degree of points. -/
theorem trdeg_map_le (f : G ⟶ F) (x : pointSet G) : (map f x).trdeg ≤ x.trdeg :=
  le_trdeg_iff.2 fun K hK y hy ↦ by
    rw [← hy, map_mk]
    exact trdeg_mk_le hK _

end pointSet

variable {F G : PerfectFpAlgCat.{w} p k ⥤ Type v}

/-- Fieldwise embeddings preserve the transcendence degree of points. -/
theorem IsFieldwiseEmbedding.trdeg_map {f : G ⟶ F} (hf : IsFieldwiseEmbedding f) (x : pointSet G) :
    (pointSet.map f x).trdeg = x.trdeg :=
  (pointSet.trdeg_map_le f x).antisymm <| pointSet.le_trdeg_iff.2 fun K hK y hy ↦ by
    obtain ⟨z, -, rfl⟩ := hf.exists_app_eq hK hy
    exact pointSet.trdeg_mk_le hK z

/-! ### The dimension -/

variable (F) in
/-- **The dimension of a functor on perfect `k`-algebras**: the supremum of the transcendence
degrees of its points over `k`, which is `⊥` if there are no points. For a perfect scheme which
is locally the perfection of a scheme of finite type over `k`, this is the dimension of the
underlying topological space. -/
noncomputable def dimension : WithBot ℕ∞ :=
  ⨆ x : pointSet F, (x.trdeg : WithBot ℕ∞)

/-- The dimension of `F` is at most `d` exactly when all points of `F` have transcendence degree at
most `d`. -/
theorem dimension_le_iff {d : WithBot ℕ∞} :
    dimension F ≤ d ↔ ∀ x : pointSet F, (x.trdeg : WithBot ℕ∞) ≤ d :=
  iSup_le_iff

/-- The sum of `a` and the dimension of `F` is at most `d` exactly when this holds for the sum of
`a` and the transcendence degree of every point of `F`. -/
theorem add_dimension_le_iff {a d : WithBot ℕ∞} :
    a + dimension F ≤ d ↔ ∀ x : pointSet F, a + x.trdeg ≤ d := by
  rw [dimension, WithBot.add_iSup_enat, iSup_le_iff]

/-- The transcendence degree of a point is at most the dimension. -/
theorem trdeg_le_dimension (x : pointSet F) : (x.trdeg : WithBot ℕ∞) ≤ dimension F :=
  le_iSup (fun x : pointSet F ↦ (x.trdeg : WithBot ℕ∞)) x

/-- The dimension of `F` is `⊥` exactly when `F` has no points over perfect fields. -/
theorem dimension_eq_bot_iff : dimension F = ⊥ ↔
    ∀ K : PerfectFpAlgCat.{w} p k, IsField K.obj → IsEmpty (F.obj K) := by
  rw [← pointSet.isEmpty_iff, ← le_bot_iff, dimension_le_iff]
  simp [isEmpty_iff]

/-- The dimension of `F` is nonnegative exactly when `F` has a point over some perfect field. -/
theorem dimension_nonneg_iff : 0 ≤ dimension F ↔
    ∃ K : PerfectFpAlgCat.{w} p k, IsField K.obj ∧ Nonempty (F.obj K) := by
  have h : 0 ≤ dimension F ↔ dimension F ≠ ⊥ := by
    cases dimension F with
    | bot => simp
    | coe d => exact iff_of_true (WithBot.coe_nonneg.2 zero_le) (WithBot.coe_ne_bot)
  rw [h, ne_eq, dimension_eq_bot_iff]
  push Not
  rfl

/-- If the dimension of `F` is not `⊥`, then `k` has characteristic `p`. Otherwise there are no
nonzero perfect `k`-algebras of characteristic `p`. -/
theorem charP_of_dimension_ne_bot (h : dimension F ≠ ⊥) : CharP k p := by
  rw [ne_eq, dimension_eq_bot_iff, ← pointSet.isEmpty_iff, not_isEmpty_iff] at h
  exact h.some.charP

/-- If `f : G ⟶ F` is surjective on points, then `F` has at most the dimension of `G`. -/
theorem dimension_le_of_map_surjective (f : G ⟶ F) (hf : Function.Surjective (pointSet.map f)) :
    dimension F ≤ dimension G :=
  dimension_le_iff.2 fun x ↦ by
    obtain ⟨y, rfl⟩ := hf x
    exact (WithBot.coe_le_coe.2 (pointSet.trdeg_map_le f y)).trans (trdeg_le_dimension y)

/-- If `G ⟶ F` is a fieldwise embedding, then `G` has at most the dimension of `F`. -/
theorem IsFieldwiseEmbedding.dimension_le {f : G ⟶ F} (hf : IsFieldwiseEmbedding f) :
    dimension G ≤ dimension F :=
  dimension_le_iff.2 fun x ↦ hf.trdeg_map x ▸ trdeg_le_dimension _

/-- Let `i : H ⟶ F` be a fieldwise embedding. If every point of `F` in the image of `i` is in the
image of `f : G ⟶ F`, then `H` has at most the dimension of `G`. The image of `f` may be larger
than that of `i`. -/
theorem IsFieldwiseEmbedding.dimension_le_of_range_subset {H : PerfectFpAlgCat.{w} p k ⥤ Type v}
    {i : H ⟶ F} (hi : IsFieldwiseEmbedding i) (f : G ⟶ F)
    (h : Set.range (pointSet.map i) ⊆ Set.range (pointSet.map f)) :
    dimension H ≤ dimension G :=
  dimension_le_iff.2 fun x ↦ by
    obtain ⟨y, hy⟩ := h ⟨x, rfl⟩
    rw [← hi.trdeg_map, ← hy]
    exact (WithBot.coe_le_coe.2 (pointSet.trdeg_map_le f _)).trans (trdeg_le_dimension _)

/-- **The dimension is the supremum over a covering.** If `F` is covered by the images of fieldwise
embeddings `G i ⟶ F`, in the sense that every point of `F` is in the image of some `G i`, then the
dimension of `F` is the supremum of the dimensions of the `G i`. -/
theorem dimension_eq_iSup {ι : Sort*} {G : ι → PerfectFpAlgCat.{w} p k ⥤ Type v}
    (f : ∀ i, G i ⟶ F) (hf : ∀ i, IsFieldwiseEmbedding (f i))
    (hcov : ∀ x : pointSet F, ∃ i, x ∈ Set.range (pointSet.map (f i))) :
    dimension F = ⨆ i, dimension (G i) := by
  refine le_antisymm (dimension_le_iff.2 fun x ↦ ?_) (iSup_le fun i ↦ (hf i).dimension_le)
  obtain ⟨i, y, rfl⟩ := hcov x
  rw [(hf i).trdeg_map]
  exact (trdeg_le_dimension y).trans (le_iSup (fun i ↦ dimension (G i)) i)

/-- **The dimension of a stratified locus.** Let `S` be a subfunctor of `F` and `G i ≤ S`
subfunctors whose inclusions into `F` are fieldwise embeddings. If the `G i` cover `S` on points
over perfect fields, the dimension of `S` is the supremum of the dimensions of the `G i`. -/
theorem dimension_toFunctor_eq_iSup {ι : Sort*} {S : Subfunctor F} {G : ι → Subfunctor F}
    (hG : ∀ i, IsFieldwiseEmbedding (G i).ι) (hle : ∀ i, G i ≤ S)
    (hcov : ∀ K : PerfectFpAlgCat.{w} p k, IsField K.obj → S.obj K ⊆ ⋃ i, (G i).obj K) :
    dimension S.toFunctor = ⨆ i, dimension (G i).toFunctor := by
  refine dimension_eq_iSup (fun i ↦ Subfunctor.homOfLe (hle i)) (fun i ↦ (hG i).homOfLe _)
    fun x ↦ ?_
  induction x with | mk K hK x =>
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov K hK x.property)
  exact ⟨i, pointSet.mk hK ⟨x.val, hi⟩, pointSet.map_mk ..⟩

/-- One inequality of `dimension_eq_of_equiv`. -/
private theorem dimension_le_of_equiv {F : PerfectFpAlgCat.{w} p k ⥤ Type v}
    {G : PerfectFpAlgCat.{w} p k ⥤ Type v'}
    (e : ∀ K : PerfectFpAlgCat.{w} p k, IsField K.obj → (F.obj K ≃ G.obj K))
    (he : ∀ ⦃K L : PerfectFpAlgCat.{w} p k⦄ (hK : IsField K.obj) (hL : IsField L.obj) (φ : K ⟶ L)
      (x : F.obj K), e L hL (F.map φ x) = G.map φ (e K hK x)) : dimension F ≤ dimension G :=
  dimension_le_iff.2 fun x ↦ by
    induction x with | mk K hK x =>
    refine le_trans (WithBot.coe_le_coe.2 ?_) (trdeg_le_dimension (pointSet.mk hK (e K hK x)))
    refine pointSet.le_trdeg_iff.2 fun L hL y hy ↦ ?_
    obtain ⟨E, hE, φ, ψ, h⟩ := pointSet.mk_eq_mk_iff.1 hy
    obtain ⟨z, rfl⟩ := (e L hL).surjective y
    rw [← he hL hE, ← he hK hE] at h
    rw [← pointSet.mk_eq_mk_iff.2 ⟨E, hE, φ, ψ, (e E hE).injective h⟩]
    exact pointSet.trdeg_mk_le hL z

/-- **The dimension only depends on the points over perfect fields.** If `F(K) ≃ G(K)` for all
perfect fields `K` over `k`, compatibly with field extensions, then `F` and `G` have the same
dimension. No map between the functors `F` and `G` is required, and they may take values in
different universes. -/
theorem dimension_eq_of_equiv {G : PerfectFpAlgCat.{w} p k ⥤ Type v'}
    (e : ∀ K : PerfectFpAlgCat.{w} p k, IsField K.obj → (F.obj K ≃ G.obj K))
    (he : ∀ ⦃K L : PerfectFpAlgCat.{w} p k⦄ (hK : IsField K.obj) (hL : IsField L.obj) (φ : K ⟶ L)
      (x : F.obj K), e L hL (F.map φ x) = G.map φ (e K hK x)) : dimension F = dimension G :=
  (dimension_le_of_equiv e he).antisymm <| dimension_le_of_equiv (fun K hK ↦ (e K hK).symm)
    fun K L hK hL φ x ↦ by rw [Equiv.symm_apply_eq, he hK hL, Equiv.apply_symm_apply]

/-- A natural map which is bijective on points over perfect fields preserves the dimension. -/
theorem dimension_eq_of_bijective (f : G ⟶ F)
    (hf : ∀ K : PerfectFpAlgCat.{w} p k, IsField K.obj → Function.Bijective (f.app K)) :
    dimension G = dimension F :=
  dimension_eq_of_equiv (fun K hK ↦ .ofBijective _ (hf K hK)) fun _ _ _ _ φ x ↦
    NatTrans.naturality_apply f φ x

/-- If a natural map `f : G ⟶ F` is, over every perfect field, a bijection onto the points of a
subfunctor `T` of `F`, then `G` and `T` have the same dimension. The map `f` need not take values in
`T` over other rings. -/
theorem dimension_eq_dimension_toFunctor_of_bijOn {T : Subfunctor F} (f : G ⟶ F)
    (hf : ∀ K : PerfectFpAlgCat.{w} p k, IsField K.obj →
      Set.BijOn (f.app K) Set.univ (T.obj K)) : dimension G = dimension T.toFunctor :=
  let e (K) (hK) : G.obj K ≃ T.toFunctor.obj K := (Equiv.Set.univ _).symm.trans (hf K hK).equiv
  have he (K hK) (x : G.obj K) : (e K hK x).val = f.app K x := rfl
  dimension_eq_of_equiv e fun K L hK hL φ x ↦ Subtype.ext <|
    (he L hL _).trans <| (NatTrans.naturality_apply f φ x).trans
      (congrArg (F.map φ) (he K hK x).symm)

/-- If a natural map `f : G ⟶ F` restricts, over every perfect field, to a bijection between the
points of the subfunctors `S` of `G` and `T` of `F`, then `S` and `T` have the same dimension. The
map `f` need not send `S` to `T` over other rings. -/
theorem dimension_toFunctor_eq_of_bijOn {S : Subfunctor G} {T : Subfunctor F} (f : G ⟶ F)
    (hf : ∀ K : PerfectFpAlgCat.{w} p k, IsField K.obj →
      Set.BijOn (f.app K) (S.obj K) (T.obj K)) : dimension S.toFunctor = dimension T.toFunctor :=
  dimension_eq_dimension_toFunctor_of_bijOn (S.ι ≫ f) fun K hK ↦
    (hf K hK).comp ⟨fun x _ ↦ x.property, Subtype.val_injective.injOn,
      fun x hx ↦ ⟨⟨x, hx⟩, trivial, rfl⟩⟩

/-- **The dimension and maps with discrete geometric fibres.** Let `f : G ⟶ F` be a map which is
surjective on points over algebraically closed fields `K`, and suppose that a point of `G` over an
extension field of `K` is defined over `K` if its image in `F` is. Then `G` and `F` have the same
dimension. The fibres may be infinite, as for the quotient by a profinite group. -/
theorem dimension_eq_of_surjective_of_mem_range {f : G ⟶ F}
    (hf : ∀ (K : Type w) [Field K] [IsAlgClosed K] [Algebra k K]
      (hK : CommAlgCat.isPerfectFpAlgebra p (of k K)), Function.Surjective (f.app ⟨of k K, hK⟩))
    (hf' : ∀ (K : Type w) [Field K] [IsAlgClosed K] [Algebra k K]
      (hK : CommAlgCat.isPerfectFpAlgebra p (of k K)) {L : PerfectFpAlgCat.{w} p k}
      (_ : IsField L.obj) (φ : ⟨of k K, hK⟩ ⟶ L) (x : G.obj L),
      f.app L x ∈ Set.range (F.map φ) → x ∈ Set.range (G.map φ)) :
    dimension G = dimension F := by
  refine le_antisymm (dimension_le_iff.2 fun x ↦ ?_) (dimension_le_of_map_surjective f fun y ↦ ?_)
  · obtain ⟨K, _, _, _, hK, g, hg, htr⟩ :=
      (pointSet.map f x).exists_isAlgClosed_mk_eq_toENat_trdeg_eq
    refine le_trans (WithBot.coe_le_coe.2 ?_) (trdeg_le_dimension (pointSet.map f x))
    rw [← htr]
    induction x with | mk L hL x =>
    rw [pointSet.map_mk, pointSet.mk_eq_mk_iff] at hg
    obtain ⟨M, hM, φ, ψ, h⟩ := hg
    -- The image of `x` over `M` comes from a point `z` over `K`.
    rw [← NatTrans.naturality_apply] at h
    obtain ⟨z, hz⟩ := hf' K hK hM φ _ ⟨_, h⟩
    have hzx : pointSet.mk (Field.toIsField K) z = pointSet.mk hL x :=
      pointSet.mk_eq_mk_iff.2 ⟨M, hM, φ, ψ, hz⟩
    rw [← hzx]
    exact pointSet.trdeg_mk_le _ _
  · obtain ⟨K, _, _, _, hK, g, rfl, -⟩ := y.exists_isAlgClosed_mk_eq_toENat_trdeg_eq
    obtain ⟨z, rfl⟩ := hf K hK g
    exact ⟨pointSet.mk (Field.toIsField K) z, pointSet.map_mk _ _ _⟩

/-- **The dimension of a preimage under a map with discrete geometric fibres.** Let `f : G ⟶ F` be
as in `TauCeti.FunctorOfPoints.Perfect.dimension_eq_of_surjective_of_mem_range`. Then the preimage
of every subfunctor `Y` of `F` whose inclusion is a fieldwise embedding has the dimension of `Y`. -/
theorem dimension_preimage_eq {f : G ⟶ F} {Y : Subfunctor F} (hY : IsFieldwiseEmbedding Y.ι)
    (hf : ∀ (K : Type w) [Field K] [IsAlgClosed K] [Algebra k K]
      (hK : CommAlgCat.isPerfectFpAlgebra p (of k K)), Function.Surjective (f.app ⟨of k K, hK⟩))
    (hf' : ∀ (K : Type w) [Field K] [IsAlgClosed K] [Algebra k K]
      (hK : CommAlgCat.isPerfectFpAlgebra p (of k K)) {L : PerfectFpAlgCat.{w} p k}
      (_ : IsField L.obj) (φ : ⟨of k K, hK⟩ ⟶ L) (x : G.obj L),
      f.app L x ∈ Set.range (F.map φ) → x ∈ Set.range (G.map φ)) :
    dimension (Y.preimage f).toFunctor = dimension Y.toFunctor := by
  refine dimension_eq_of_surjective_of_mem_range (f := Y.fromPreimage f)
    (fun K _ _ _ hK y ↦ ?_) fun K _ _ _ hK L hL φ x ⟨y, hy⟩ ↦ ?_
  · obtain ⟨z, hz⟩ := hf K hK y.val
    exact ⟨⟨z, by rw [Subfunctor.preimage_obj, Set.mem_preimage, hz]; exact y.property⟩,
      Subtype.ext hz⟩
  · have h : F.map φ y.val = f.app L x.val := congrArg Subtype.val hy
    obtain ⟨z, hz⟩ := hf' K hK hL φ _ ⟨_, h⟩
    refine ⟨⟨z, isFieldwiseEmbedding_ι_iff.1 hY (Field.toIsField K) hL φ _ ?_⟩, Subtype.ext hz⟩
    rw [← NatTrans.naturality_apply, hz, ← h]
    exact Y.map φ y.property

/-- Isomorphic functors have the same dimension. -/
theorem dimension_congr (e : F ≅ G) : dimension F = dimension G :=
  dimension_eq_of_equiv (fun K _ ↦ (e.app K).toEquiv) fun _ _ _ _ φ x ↦ e.hom.naturality_apply φ x

/-- The largest subfunctor of `F` has the dimension of `F`. -/
@[simp]
theorem dimension_toFunctor_top : dimension (⊤ : Subfunctor F).toFunctor = dimension F :=
  dimension_congr (asIso (⊤ : Subfunctor F).ι)

end TauCeti.FunctorOfPoints.Perfect
