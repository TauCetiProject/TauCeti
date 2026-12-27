/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicObject.Bar.CoordinateAxes.Basic
public import TauCeti.AlgebraicTopology.CyclicObject.Connes
public import TauCeti.AlgebraicTopology.CyclicObject.OrbitCell
public import TauCeti.AlgebraicTopology.SimplicialObject.ReducedHomology
public import TauCeti.Combinatorics.Words.Primitive
import TauCeti.Data.List.Chain
import TauCeti.Data.List.Rotate.Basic
import TauCeti.Logic.Equiv.Fin.Rotate

/-!
# The reduced homology of the word parts of the cyclic bar construction of the coordinate axes

Let `B(ω)` be the part of the reduced cyclic bar construction of the pointed monoid of the
coordinate axes given by a cyclic word `ω` without cyclic repetitions
(`TauCeti.CoordinateAxesMonoid.wordPart`). Let `m = s i` be the length of `ω` and let `s` be its
period, the number of its distinct rotations. This file computes the reduced homology of `B(ω)` over
a commutative ring `k`, with Connes' operator. It vanishes in the degrees other than `m - 1` and
`m`.

* If `s` is even or `i` is odd, it is `k` in both degrees, and Connes' operator is the
  multiplication by `i`.
* If `s` is odd and `i` is even, it is `k / 2` in degree `m - 1` and the `2`-torsion of `k` in
  degree `m`, and Connes' operator is zero.

The simplices of degree `m - 1` other than the basepoint form a single orbit of the cyclic operator
with `s` elements, and the other nondegenerate simplices are the values of the extra degeneracy on
it. So the mixed complex of `B(ω)` is given by `TauCeti.CyclicObject.quasiIso_orbitCellHom`.

The word `ω` is given by a representative `w : List ι` of length `n + 1`, so that `m - 1 = n`, and
its period is the length of the primitive root of `w`.

## Main definitions

* `TauCeti.CoordinateAxesMonoid.wordPartCyclic ω`: the cyclic pointed set `B(ω)`, as a simplicial
  pointed set with cyclic operators.
* `TauCeti.CoordinateAxesMonoid.wordSimplex w`: the simplex `(x_{w 0}, …, x_{w n})` of `B(w)`.
* `TauCeti.CoordinateAxesMonoid.wordPartHom`: the morphism from a two-term mixed complex to the
  mixed complex of `B(w)`.
* `TauCeti.CoordinateAxesMonoid.wordPartHomologyEquivOfEvenOrOdd`,
  `TauCeti.CoordinateAxesMonoid.wordPartHomologySuccEquivOfEvenOrOdd`,
  `TauCeti.CoordinateAxesMonoid.wordPartHomologyEquivOfOddOfEven`,
  `TauCeti.CoordinateAxesMonoid.wordPartHomologySuccEquivOfOddOfEven`: the reduced homology of
  `B(w)` in the degrees `n` and `n + 1`, in the two cases.

## Main results

* `TauCeti.CoordinateAxesMonoid.quasiIso_wordPartHom`: the morphism `wordPartHom` is a
  quasi-isomorphism.
* `TauCeti.CoordinateAxesMonoid.exists_iterate_t_wordPartCyclic_eq`,
  `TauCeti.CoordinateAxesMonoid.exists_wordPartCyclic_extraDegeneracy_eq_or_σ_eq`,
  `TauCeti.CoordinateAxesMonoid.eq_point_of_wordPartCyclic_extraDegeneracy_eq_σ`: the cells of
  `B(ω)`.
* `TauCeti.CoordinateAxesMonoid.wordPartHomologyEquiv_homologyπ`,
  `TauCeti.CoordinateAxesMonoid.wordPartHomologySuccEquiv_homologyπ`: the classes of explicit cycles
  in the degrees `n` and `n + 1`.
* `TauCeti.CoordinateAxesMonoid.isZero_reducedHomology_wordPartCyclic`: the vanishing in the
  other degrees.
* `TauCeti.CoordinateAxesMonoid.wordPartHomologySuccEquivOfEvenOrOdd_reducedHomologyB`,
  `TauCeti.CoordinateAxesMonoid.reducedHomologyB_wordPartCyclic_eq_zero_of_odd_of_even`: Connes'
  operator, in the two cases.

## References

* M. Speirs, *On the K-theory of coordinate axes in affine space*, Algebr. Geom. Topol. 21 (2021),
  137–171, [arXiv:1901.08550](https://arxiv.org/abs/1901.08550), §3, Proposition 12.
-/

public section

noncomputable section

open CategoryTheory Opposite Simplicial

universe u

namespace TauCeti

namespace CoordinateAxesMonoid

open reducedCyclicBar

variable {ι : Type u} [DecidableEq ι]

variable (ω : Cycle ι) in
/-- The cyclic pointed set `B(ω)` in the operator presentation. -/
abbrev wordPartCyclic : CyclicObject Pointed.{u} :=
  (ConnesCyclicObject.toCyclicObject _).obj (wordPart ω)

variable {ω : Cycle ι} {n : ℕ}

/-! ### Simplices and tuples

The simplices of `B(ω)` are written with `wordPart ω` in the results on tuples and with
`wordPartCyclic ω` in the results on cyclic objects. The two agree up to unfolding, and the lemmas
on the relation `IsTuple` pass from the first to the second, by the formulas
`ConnesCyclicObject.toCyclicObject_obj_t_asHom` and `wordPartCyclic_σ` for the operators. -/

/-- The degeneracies of `wordPartCyclic ω` are the action of those of the simplex category on
`wordPart ω`. -/
private lemma wordPartCyclic_σ (i : Fin (n + 1)) :
    (wordPartCyclic ω).toSimplicial.σ i =
      (wordPart ω).map (CyclicCategory.fromSimplex.map (SimplexCategory.σ i)).op :=
  SimplicialObject.σ_def _ i

/-- A tuple of nonzero elements whose word has no two equal consecutive letters and fewer letters
than the tuple has entries contains the entry `1`. -/
private lemma exists_eq_one_of_length_lt {m : ℕ} {x : Fin m → CoordinateAxesMonoid ι}
    (hx : ∀ i, x i ≠ 0) (h : (tupleWord x).IsChain (· ≠ ·)) (hm : (tupleWord x).length < m) :
    ∃ i, x i = 1 := by
  by_contra! h'
  simp [length_tupleWord_eq_card hx h, h'] at hm

/-- The simplex `z` of `B(ω)` is given by the tuple `x`. -/
private def IsTuple (z : (wordPartCyclic ω).toSimplicial _⦋n⦌)
    (x : Fin (n + 1) → CoordinateAxesMonoid ι) : Prop :=
  ((wordPartι ω).app (op (.mk n))).toFun z = mk (a := .mk n) x

namespace IsTuple

variable {z z' : (wordPartCyclic ω).toSimplicial _⦋n⦌} {x x' : Fin (n + 1) → CoordinateAxesMonoid ι}

private lemma eq_iff (hz : IsTuple z x) (hz' : IsTuple z' x') (hx : ∀ i, x i ≠ 0) :
    z = z' ↔ x = x' := by
  have hι : Function.Injective ((wordPartι ω).app (op (.mk n))).toFun :=
    Pointed.wedgeSummandι_app_injective _ _ _ _
  refine hι.eq_iff.symm.trans ?_
  refine (Eq.congr hz hz').trans (mk_eq_mk_iff.trans (or_iff_left ?_))
  exact fun h ↦ not_exists.2 hx h.1

private lemma t (hz : IsTuple z x) :
    IsTuple (((wordPartCyclic ω).t n).asHom.toFun z) (x ∘ (finRotate (n + 1)).symm) := by
  rw [ConnesCyclicObject.toCyclicObject_obj_t_asHom]
  exact (congrFun (congrArg Pointed.Hom.toFun
    ((wordPartι ω).naturality (CyclicCategory.τ n).op)) z).trans
      ((congrArg _ hz).trans (map_τ_mk x))

private lemma iterate_t (hz : IsTuple z x) (j : ℕ) :
    IsTuple (((wordPartCyclic ω).t n).asHom.toFun^[j] z)
      (x ∘ ⇑((finRotate (n + 1)).symm ^ j)) := by
  induction j with
  | zero => exact hz
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    exact ih.t

private lemma σ (hz : IsTuple z x) (i : Fin (n + 1)) :
    IsTuple (((wordPartCyclic ω).toSimplicial.σ i).toFun z) (i.succ.insertNth 1 x) := by
  rw [wordPartCyclic_σ]
  exact (congrFun (congrArg Pointed.Hom.toFun ((wordPartι ω).naturality
    (CyclicCategory.fromSimplex.map (SimplexCategory.σ i)).op)) z).trans
      ((congrArg _ hz).trans (map_σ_mk i x))

private lemma exists_σ_eq {z : (wordPartCyclic ω).toSimplicial _⦋n + 1⦌}
    {x : Fin (n + 2) → CoordinateAxesMonoid ι} (hz : IsTuple z x) {i : Fin (n + 1)}
    (hi : x i.succ = 1) : ∃ y, ((wordPartCyclic ω).toSimplicial.σ i).toFun y = z := by
  rw [wordPartCyclic_σ]
  exact exists_traceWeightPart_map_σ_eq hz hi

variable (z) in
private lemma exists_isTuple : ∃ x, IsTuple z x :=
  let ⟨x, hx⟩ := mk_surjective (((wordPartι ω).app (op (.mk n))).toFun z)
  ⟨x, hx.symm⟩

private lemma exists_of_ne_point (hz : z ≠ ((wordPartCyclic ω).toSimplicial _⦋n⦌).point) :
    ∃ x : Fin (n + 1) → CoordinateAxesMonoid ι,
      (∀ i, x i ≠ 0) ∧ (tupleWord x : Cycle ι) = ω ∧ IsTuple z x :=
  exists_wordPartι_app_eq_mk_of_ne_point hz

private lemma exists_X_of_ne_point (hω : ω.Chain (· ≠ ·)) (hn : ω.length = n + 1)
    (hz : z ≠ ((wordPartCyclic ω).toSimplicial _⦋n⦌).point) :
    ∃ v : Fin (n + 1) → ι, (List.ofFn v : Cycle ι) = ω ∧ IsTuple z fun i ↦ X (v i) :=
  (wordPart_ne_point_iff_exists_eq_mk_X hω (a := .mk n) hn.symm).1 hz

/-- Rotating the simplex `(x_{v 0}, …, x_{v n})` by `j` steps gives the simplex of `v'` exactly when
`v` is the rotation of the word `v'` by `j` steps. -/
private lemma iterate_t_eq_iff {v v' : Fin (n + 1) → ι} (hz : IsTuple z fun i ↦ X (v i))
    (hz' : IsTuple z' fun i ↦ X (v' i)) (j : ℕ) :
    ((wordPartCyclic ω).t n).asHom.toFun^[j] z = z' ↔ (List.ofFn v').rotate j = List.ofFn v := by
  have hσ : (finRotate (n + 1)).symm ^ j = (finRotate (n + 1) ^ j).symm := by
    rw [← Equiv.Perm.inv_def, ← Equiv.Perm.inv_def, inv_pow]
  rw [(hz.iterate_t j).eq_iff hz' fun i ↦ X_ne_zero _, ← List.ofFn_comp_finRotate_pow,
    List.ofFn_injective.eq_iff, eq_comm (b := v), hσ, ← Equiv.comp_symm_eq]
  exact ⟨fun h ↦ funext fun i ↦ X_injective (congrFun h i), fun h ↦ congrArg (X ∘ ·) h⟩

end IsTuple

/-! ### The cells of `B(ω)` -/

/-- For a cyclic word `ω` of length `n + 1` without cyclic repetitions, every simplex of `B(ω)` of
degree `n + 1` is degenerate or a value of the extra degeneracy. -/
lemma exists_wordPartCyclic_extraDegeneracy_eq_or_σ_eq (hω : ω.Chain (· ≠ ·))
    (hn : ω.length = n + 1) (z : (wordPartCyclic ω).toSimplicial _⦋n + 1⦌) :
    (∃ y, ((wordPartCyclic ω).extraDegeneracy n).toFun y = z) ∨
      ∃ i y, ((wordPartCyclic ω).toSimplicial.σ i).toFun y = z := by
  by_cases hz : z = ((wordPartCyclic ω).toSimplicial _⦋n + 1⦌).point
  · exact .inr ⟨0, Pointed.point _, (Pointed.Hom.map_point _).trans hz.symm⟩
  obtain ⟨w, rfl⟩ : ∃ w, ((wordPartCyclic ω).t (n + 1)).asHom.toFun w = z :=
    ⟨_, (Function.iterate_succ_apply' _ (n + 1) z).symm.trans
      (congrFun ((wordPartCyclic ω).iterate_t_toFun_eq_id (n + 1)) z)⟩
  have hw : w ≠ ((wordPartCyclic ω).toSimplicial _⦋n + 1⦌).point := by
    rintro rfl
    exact hz ((wordPartCyclic ω).t (n + 1)).asHom.map_point
  obtain ⟨x, hx, hxω, hwx⟩ := IsTuple.exists_of_ne_point hw
  by_cases hl : x (Fin.last (n + 1)) = 1
  · obtain ⟨y, rfl⟩ := hwx.exists_σ_eq (i := Fin.last n) hl
    exact .inl ⟨y, CyclicObject.extraDegeneracy_toFun _ y⟩
  · obtain ⟨j, hj⟩ := exists_eq_one_of_length_lt hx
      (List.isChain_append_self_iff.2 (hxω ▸ hω)).left_of_append
      (by rw [← Cycle.length_coe, hxω, hn]; exact Nat.lt_succ_self _)
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 fun h ↦ hl (h ▸ hj)
    exact .inr ⟨i, hwx.t.exists_σ_eq (by rwa [Function.comp_apply, Fin.finRotate_symm_succ])⟩

/-- For a cyclic word `ω` of length `n + 1` without cyclic repetitions, if the value of the extra
degeneracy at a simplex `y` of `B(ω)` of degree `n` is degenerate, then `y` is the basepoint. So
only the basepoint of degree `n + 1` is both degenerate and a value of the extra degeneracy. -/
lemma eq_point_of_wordPartCyclic_extraDegeneracy_eq_σ (hω : ω.Chain (· ≠ ·)) (hn : ω.length = n + 1)
    (y : (wordPartCyclic ω).toSimplicial _⦋n⦌) (i : Fin (n + 1))
    (y' : (wordPartCyclic ω).toSimplicial _⦋n⦌)
    (h : ((wordPartCyclic ω).extraDegeneracy n).toFun y =
      ((wordPartCyclic ω).toSimplicial.σ i).toFun y') :
    y = ((wordPartCyclic ω).toSimplicial _⦋n⦌).point := by
  by_contra hy
  obtain ⟨v, -, hv⟩ := IsTuple.exists_X_of_ne_point hω hn hy
  obtain ⟨x, hx⟩ := IsTuple.exists_isTuple y'
  have hne (j : Fin (n + 2)) :
      ((Fin.last n).succ.insertNth 1 fun i ↦ X (v i) : _ → CoordinateAxesMonoid ι) j ≠ 0 := by
    rw [Fin.succ_last, Fin.insertNth_last']
    cases j using Fin.lastCases <;> simp
  rw [CyclicObject.extraDegeneracy_toFun, (hv.σ (Fin.last n)).t.eq_iff (hx.σ i) fun j ↦ hne _] at h
  have hi := congrFun h i.succ
  rw [Function.comp_apply, Fin.finRotate_symm_succ, Fin.insertNth_apply_same, Fin.succ_last,
    Fin.insertNth_last', Fin.snoc_castSucc] at hi
  exact X_ne_one _ hi

/-- For a cyclic word `ω` of length `n + 1` without cyclic repetitions, the simplices of `B(ω)` of
degree `n` other than the basepoint form a single orbit of the cyclic operator. -/
lemma exists_iterate_t_wordPartCyclic_eq (hω : ω.Chain (· ≠ ·)) (hn : ω.length = n + 1)
    {y z : (wordPartCyclic ω).toSimplicial _⦋n⦌}
    (hy : y ≠ ((wordPartCyclic ω).toSimplicial _⦋n⦌).point)
    (hz : z ≠ ((wordPartCyclic ω).toSimplicial _⦋n⦌).point) :
    ∃ j, ((wordPartCyclic ω).t n).asHom.toFun^[j] y = z := by
  obtain ⟨v, hv, hyv⟩ := IsTuple.exists_X_of_ne_point hω hn hy
  obtain ⟨v', hv', hzv⟩ := IsTuple.exists_X_of_ne_point hω hn hz
  obtain ⟨j, hj⟩ := Cycle.coe_eq_coe.1 (hv'.trans hv.symm)
  exact ⟨j, (hyv.iterate_t_eq_iff hzv j).2 hj⟩

variable (w : List ι) (hn : w.length = n + 1)

private lemma exists_isTuple_get :
    ∃ z : (wordPartCyclic (w : Cycle ι)).toSimplicial _⦋n⦌,
      IsTuple z fun i : Fin (n + 1) ↦ X (w.get (i.cast hn.symm)) :=
  mk_mem_range_wordPartι_iff.2 <| .inr <| congrArg _ <|
    (tupleWord_X fun i : Fin (n + 1) ↦ w.get (i.cast hn.symm)).trans
      ((List.ofFn_congr hn w.get).symm.trans w.ofFn_get)

/-- The simplex `(x_{w 0}, …, x_{w n})` of `B(w)`, for a word `w` of length `n + 1`. -/
def wordSimplex : (wordPartCyclic (w : Cycle ι)).toSimplicial _⦋n⦌ :=
  (exists_isTuple_get w hn).choose

private lemma isTuple_wordSimplex :
    IsTuple (wordSimplex w hn) fun i ↦ X (w.get (i.cast hn.symm)) :=
  (exists_isTuple_get w hn).choose_spec

/-- The simplex `wordSimplex w` is given by the tuple of the coordinates in the word `w`. -/
@[simp]
lemma wordPartι_wordSimplex :
    ((wordPartι (w : Cycle ι)).app (op (.mk n))).toFun (wordSimplex w hn) =
      mk (a := .mk n) fun i : Fin (n + 1) ↦ X (w.get (i.cast hn.symm)) :=
  isTuple_wordSimplex w hn

/-- The simplex `wordSimplex w` is not the basepoint. -/
lemma wordSimplex_ne_point :
    wordSimplex w hn ≠ ((wordPartCyclic (w : Cycle ι)).toSimplicial _⦋n⦌).point := by
  intro h
  have h' := (isTuple_wordSimplex w hn).symm.trans
    ((congrArg _ h).trans ((wordPartι (w : Cycle ι)).app (op (.mk n))).map_point)
  obtain ⟨i, hi⟩ := mk_eq_point_iff.1 h'
  exact X_ne_zero _ hi

/-- The cyclic operator fixes the simplex `wordSimplex w` after `j` steps exactly when `j` is a
multiple of the length of the primitive root of `w`. -/
lemma iterate_t_wordSimplex_eq_iff (j : ℕ) :
    ((wordPartCyclic (w : Cycle ι)).t n).asHom.toFun^[j] (wordSimplex w hn) = wordSimplex w hn ↔
      w.primitiveRoot.length ∣ j := by
  have hw : w ≠ [] := List.ne_nil_of_length_eq_add_one hn
  have h := List.rotate_eq_rotate_iff_modEq_length_primitiveRoot hw (i := j) (j := 0)
  have hw' := isTuple_wordSimplex w hn
  rw [hw'.iterate_t_eq_iff hw', (List.ofFn_congr hn w.get).symm.trans w.ofFn_get,
    ← Nat.modEq_zero_iff_dvd, ← h, List.rotate_zero]

/-- The orbit of `wordSimplex w` under the cyclic operator has as many elements as the word `w` has
distinct rotations, the length of its primitive root. -/
lemma minimalPeriod_t_wordSimplex :
    Function.minimalPeriod ((wordPartCyclic (w : Cycle ι)).t n).asHom.toFun (wordSimplex w hn) =
      w.primitiveRoot.length :=
  Nat.dvd_antisymm
    (Function.IsPeriodicPt.minimalPeriod_dvd ((iterate_t_wordSimplex_eq_iff w hn _).2 dvd_rfl))
    ((iterate_t_wordSimplex_eq_iff w hn _).1 Function.iterate_minimalPeriod)

/-! ### The mixed complex of `B(ω)` -/

section Homology

variable (k : Type u) [CommRing k]

private lemma subsingleton_wordPartCyclic (hω : ω.Chain (· ≠ ·)) (hn : ω.length = n + 1) (m : ℕ)
    (hm : m + 1 = n) : Subsingleton ((wordPartCyclic ω).toSimplicial _⦋m⦌) :=
  subsingleton_wordPart_obj hω (a := .mk m) (by
    -- The length of the object `mk m` of the cyclic category is `m` by definition.
    change m + 1 < _
    omega)

variable {s i : ℕ} (hω : (w : Cycle ι).Chain (· ≠ ·)) (hs : w.primitiveRoot.length = s)
  (hi : n + 1 = s * i)

/-- Let `w` be a word of length `n + 1 = s i` without cyclic repetitions, where `s` is the length of
its primitive root. The rotations of the simplex `(x_{w 0}, …, x_{w n})` define a morphism to the
mixed complex of the reduced chains of `B(w)` from the two-term mixed complex `1 - ε : k ⟶ k` in the
degrees `n + 1` and `n` with `B = 1 + ε + ⋯ + ε ^ (i - 1)`, where `ε = (-1)ⁿˢ`. -/
def wordPartHom :
    MixedComplex.scalarDouble n
        (one_sub_mul_geom_sum_of_pow_eq_one (neg_one_pow_mul_pow_eq_one k hi)) ⟶
      ((wordPartCyclic (w : Cycle ι)).map (ModuleCat.reducedFree k)).mixedComplex :=
  CyclicObject.orbitCellHom k (subsingleton_wordPartCyclic hω hn) hi
    ((iterate_t_wordSimplex_eq_iff w hn _).2 hs.dvd)

/-- In degree `n`, the morphism `wordPartHom` sends `1` to the generator of `wordSimplex w`. -/
@[simp]
lemma wordPartHom_hom_f :
    (wordPartHom w hn k hω hs hi).hom.f n = (MixedComplex.doubleXIso ..).hom ≫
      ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (ModuleCat.reducedFreeMk (wordSimplex w hn))) ≫
        (((wordPartCyclic (w : Cycle ι)).map
          (ModuleCat.reducedFree k)).toPrecyclic.hochschildComplex.extendXIso _
            (ComplexShape.embeddingDownNatDownInt_f n)).inv :=
  CyclicObject.orbitCellHom_hom_f ..

/-- In degree `n + 1`, the morphism `wordPartHom` sends `1` to the value of `(1 - T) σ` at the sum
`∑_{j < s} Tʲ y`, where `y` is the generator of `wordSimplex w` and `σ` is the extra degeneracy. -/
@[simp]
lemma wordPartHom_hom_f_succ :
    (wordPartHom w hn k hω hs hi).hom.f (n + 1) = (MixedComplex.doubleXSuccIso ..).hom ≫
      ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (∑ j ∈ Finset.range s,
        ((wordPartCyclic (w : Cycle ι)).reducedCyclicOperator k n ^ j)
          (ModuleCat.reducedFreeMk (wordSimplex w hn)))) ≫
        ((wordPartCyclic (w : Cycle ι)).map (ModuleCat.reducedFree k)).extraDegeneracy n ≫
          (1 - ((wordPartCyclic (w : Cycle ι)).map
            (ModuleCat.reducedFree k)).toPrecyclic.cyclicOperator (n + 1)).asHom ≫
            (((wordPartCyclic (w : Cycle ι)).map
              (ModuleCat.reducedFree k)).toPrecyclic.hochschildComplex.extendXIso _
                (ComplexShape.embeddingDownNatDownInt_f (n + 1))).inv :=
  -- The casts `((n + 1 : ℕ) : ℤ)` and `(n : ℤ) + 1` agree by definition.
  CyclicObject.orbitCellHom_hom_f_succ ..

/-- **The mixed complex of `B(ω)`.** For a word without cyclic repetitions, the morphism
`wordPartHom` is a quasi-isomorphism. -/
theorem quasiIso_wordPartHom : MixedComplex.quasiIso _ (wordPartHom w hn k hω hs hi) :=
  CyclicObject.quasiIso_orbitCellHom k (subsingleton_wordPartCyclic hω hn)
    (wordSimplex_ne_point w hn)
    (fun _ hz ↦ exists_iterate_t_wordPartCyclic_eq hω hn (wordSimplex_ne_point w hn) hz)
    (exists_wordPartCyclic_extraDegeneracy_eq_or_σ_eq hω hn)
    (eq_point_of_wordPartCyclic_extraDegeneracy_eq_σ hω hn)
    (fun m hm z ↦ by
      simp only [wordPartCyclic_σ]
      exact exists_wordPart_map_σ_eq (n := m) (by rw [Cycle.length_coe]; omega) z)
    ((minimalPeriod_t_wordSimplex w hn).trans hs) hi

/-- The reduced homology of `B(ω)` is that of the two-term mixed complex of `wordPartHom`. -/
def wordPartHomologyIso (j : ℕ) :
    (MixedComplex.scalarDouble n
      (one_sub_mul_geom_sum_of_pow_eq_one (neg_one_pow_mul_pow_eq_one k hi))).complex.homology j ≅
    (SimplicialObject.reducedHomology k j).obj (wordPartCyclic (w : Cycle ι)).toSimplicial :=
  have := (MixedComplex.mem_quasiIso_iff_isIso_homologyMap _).1
    (quasiIso_wordPartHom w hn k hω hs hi) j
  asIso (HomologicalComplex.homologyMap (wordPartHom w hn k hω hs hi).hom j) ≪≫
    CyclicObject.mixedComplexHomologyIso _ j

/-- The isomorphism `wordPartHomologyIso` is induced by the morphism `wordPartHom`. -/
lemma wordPartHomologyIso_hom (j : ℕ) :
    (wordPartHomologyIso w hn k hω hs hi j).hom =
      HomologicalComplex.homologyMap (wordPartHom w hn k hω hs hi).hom j ≫
        (((wordPartCyclic (w : Cycle ι)).map
          (ModuleCat.reducedFree k)).mixedComplexHomologyIso j).hom :=
  (rfl)

/-- The isomorphism `wordPartHomologyIso` commutes with Connes' operators. -/
@[reassoc]
lemma wordPartHomologyIso_hom_reducedHomologyB (j : ℕ) :
    (wordPartHomologyIso w hn k hω hs hi j).hom ≫
        (wordPartCyclic (w : Cycle ι)).reducedHomologyB k j =
      (MixedComplex.scalarDouble n
          (one_sub_mul_geom_sum_of_pow_eq_one (neg_one_pow_mul_pow_eq_one k hi))).homologyB j
            (j + 1) ≫
        (wordPartHomologyIso w hn k hω hs hi (j + 1)).hom :=
  -- The casts `((j + 1 : ℕ) : ℤ)` and `(j : ℤ) + 1` agree by definition.
  (Category.assoc _ _ _).trans <|
    (congrArg (HomologicalComplex.homologyMap (wordPartHom w hn k hω hs hi).hom j ≫ ·)
      (CyclicObject.mixedComplexHomologyIso_hom_homologyB _ j)).trans
      (MixedComplex.homologyB_naturality_assoc j (j + 1) (wordPartHom w hn k hω hs hi) _)

include hn hs in
omit [DecidableEq ι] in
private lemma succ_eq_mul_div : n + 1 = s * (w.length / s) := by
  rw [← hs, Nat.mul_div_cancel' (List.length_primitiveRoot_dvd w), hn]

include hn hω in
/-- The reduced homology of `B(ω)`, for a word `ω` of length `n + 1` without cyclic repetitions,
vanishes in the degrees other than `n` and `n + 1`. -/
theorem isZero_reducedHomology_wordPartCyclic {j : ℕ} (h₀ : j ≠ n) (h₁ : j ≠ n + 1) :
    Limits.IsZero ((SimplicialObject.reducedHomology k j).obj
      (wordPartCyclic (w : Cycle ι)).toSimplicial) :=
  (MixedComplex.isZero_double_homology _ _ _ _ _ (by omega) (by omega)).of_iso
    (wordPartHomologyIso w hn k hω rfl (succ_eq_mul_div w hn rfl) j).symm

/-- The reduced homology of `B(ω)` in degree `n`, for a word `ω` of length `n + 1` and period `s`
without cyclic repetitions, is `k / (1 - (-1)ⁿˢ)`. -/
def wordPartHomologyEquiv :
    (SimplicialObject.reducedHomology k n).obj (wordPartCyclic (w : Cycle ι)).toSimplicial ≃ₗ[k]
      k ⧸ Ideal.span {1 - (-1 : k) ^ (n * s)} :=
  (wordPartHomologyIso w hn k hω hs (succ_eq_mul_div w hn hs) n).symm.toLinearEquiv ≪≫ₗ
    MixedComplex.scalarDoubleHomologyEquiv n _

/-- The reduced homology of `B(ω)` in degree `n + 1`, for a word `ω` of length `n + 1` and period
`s` without cyclic repetitions, is the `(1 - (-1)ⁿˢ)`-torsion of `k`. -/
def wordPartHomologySuccEquiv :
    (SimplicialObject.reducedHomology k (n + 1)).obj
      (wordPartCyclic (w : Cycle ι)).toSimplicial ≃ₗ[k]
      Submodule.torsionBy k k (1 - (-1 : k) ^ (n * s)) :=
  -- The casts `((n + 1 : ℕ) : ℤ)` and `(n : ℤ) + 1` agree by definition.
  (wordPartHomologyIso w hn k hω hs (succ_eq_mul_div w hn hs) (n + 1)).symm.toLinearEquiv ≪≫ₗ
    MixedComplex.scalarDoubleHomologySuccEquiv n _

include hn hs hi in
omit [DecidableEq ι] in
private lemma eq_length_div : i = w.length / s :=
  (Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero (by rintro rfl; omega)) (hn.trans hi)).symm

/-- The equivalence `wordPartHomologyEquiv` is that of the two-term mixed complex of `wordPartHom`,
under the isomorphism `wordPartHomologyIso`. -/
lemma wordPartHomologyEquiv_wordPartHomologyIso_hom
    (z : (MixedComplex.scalarDouble n
      (one_sub_mul_geom_sum_of_pow_eq_one (neg_one_pow_mul_pow_eq_one k hi))).complex.homology n) :
    wordPartHomologyEquiv w hn k hω hs ((wordPartHomologyIso w hn k hω hs hi n).hom z) =
      MixedComplex.scalarDoubleHomologyEquiv n _ z := by
  obtain rfl := eq_length_div w hn hs hi
  rw [wordPartHomologyEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply, Iso.symm_hom,
    Iso.hom_inv_id_apply]

/-- The equivalence `wordPartHomologySuccEquiv` is that of the two-term mixed complex of
`wordPartHom`, under the isomorphism `wordPartHomologyIso`. -/
lemma wordPartHomologySuccEquiv_wordPartHomologyIso_hom
    (z : (MixedComplex.scalarDouble n
      (one_sub_mul_geom_sum_of_pow_eq_one (neg_one_pow_mul_pow_eq_one k hi))).complex.homology
        (n + 1 : ℕ)) :
    wordPartHomologySuccEquiv w hn k hω hs ((wordPartHomologyIso w hn k hω hs hi (n + 1)).hom z) =
      MixedComplex.scalarDoubleHomologySuccEquiv n _ z := by
  -- The casts `((n + 1 : ℕ) : ℤ)` and `(n : ℤ) + 1` agree by definition.
  obtain rfl := eq_length_div w hn hs hi
  rw [wordPartHomologySuccEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply, Iso.symm_hom,
    Iso.hom_inv_id_apply]

/-- If a cycle `c` of the reduced chains of `B(ω)` is the image under `wordPartHom` of a cycle `z`
of the two-term mixed complex, then `wordPartHomologyIso` sends the class of `z` to that of `c`. -/
private lemma wordPartHomologyIso_hom_homologyπ {j : ℕ}
    (z : (MixedComplex.scalarDouble n
      (one_sub_mul_geom_sum_of_pow_eq_one (neg_one_pow_mul_pow_eq_one k hi))).complex.cycles j)
    (c : ((AlgebraicTopology.alternatingFaceMapComplex _).obj
      ((wordPartCyclic (w : Cycle ι)).map (ModuleCat.reducedFree k)).toSimplicial).cycles j)
    (hc : ((AlgebraicTopology.alternatingFaceMapComplex _).obj
      ((wordPartCyclic (w : Cycle ι)).map (ModuleCat.reducedFree k)).toSimplicial).iCycles j c =
        (((wordPartCyclic (w : Cycle ι)).map
          (ModuleCat.reducedFree k)).toPrecyclic.hochschildComplex.extendXIso _
            (ComplexShape.embeddingDownNatDownInt_f j)).hom
              ((wordPartHom w hn k hω hs hi).hom.f j
                ((MixedComplex.scalarDouble n (one_sub_mul_geom_sum_of_pow_eq_one
                  (neg_one_pow_mul_pow_eq_one k hi))).complex.iCycles j z))) :
    (wordPartHomologyIso w hn k hω hs hi j).hom ((MixedComplex.scalarDouble n
        (one_sub_mul_geom_sum_of_pow_eq_one
          (neg_one_pow_mul_pow_eq_one k hi))).complex.homologyπ j z) =
      ((AlgebraicTopology.alternatingFaceMapComplex _).obj ((wordPartCyclic (w : Cycle ι)).map
        (ModuleCat.reducedFree k)).toSimplicial).homologyπ j c := by
  have hπ := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (wordPartHom w hn k hω hs hi).hom j) z
  have hι := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (wordPartHom w hn k hω hs hi).hom j) z
  rw [wordPartHomologyIso_hom]
  -- The reduced homology of `B(ω)` is the homology of its reduced free cyclic module by definition.
  exact (congrArg _ hπ).trans (CyclicObject.mixedComplexHomologyIso_hom_homologyπ _ _ c
    (hc.trans (congrArg _ hι.symm)))

/-- The equivalence `wordPartHomologyEquiv` sends the class of the generator of `wordSimplex w` to
`1`. -/
lemma wordPartHomologyEquiv_homologyπ
    (c : ((AlgebraicTopology.alternatingFaceMapComplex _).obj
      ((wordPartCyclic (w : Cycle ι)).map (ModuleCat.reducedFree k)).toSimplicial).cycles n)
    (hc : ((AlgebraicTopology.alternatingFaceMapComplex _).obj
      ((wordPartCyclic (w : Cycle ι)).map (ModuleCat.reducedFree k)).toSimplicial).iCycles n c =
        ModuleCat.reducedFreeMk (wordSimplex w hn)) :
    wordPartHomologyEquiv w hn k hω hs
      (((AlgebraicTopology.alternatingFaceMapComplex _).obj ((wordPartCyclic (w : Cycle ι)).map
        (ModuleCat.reducedFree k)).toSimplicial).homologyπ n c) = 1 := by
  obtain ⟨z, hz⟩ := MixedComplex.exists_doubleXIso_hom_iCycles_eq (X₀ := .of k k) (X₁ := .of k k)
    n _ _ _ _ (1 : k)
  rw [← wordPartHomologyIso_hom_homologyπ w hn k hω hs (succ_eq_mul_div w hn hs) z c,
    wordPartHomologyEquiv_wordPartHomologyIso_hom,
    MixedComplex.scalarDoubleHomologyEquiv_homologyπ, hz, map_one]
  rw [wordPartHom_hom_f, ModuleCat.comp_apply]
  -- The terms of the reduced free cyclic module are the reduced free modules by definition.
  exact hc.trans ((Iso.inv_hom_id_apply _ _).trans ((congrArg (LinearMap.toSpanSingleton k _
    (ModuleCat.reducedFreeMk (wordSimplex w hn))) hz).trans (one_smul k _))).symm

/-- The equivalence `wordPartHomologySuccEquiv` sends the class of `a (1 - T) σ (∑_{j < s} Tʲ y)`,
where `a` is a `(1 - (-1)ⁿˢ)`-torsion element of `k`, `y` is the generator of `wordSimplex w` and
`σ` is the extra degeneracy, to `a`. -/
lemma wordPartHomologySuccEquiv_homologyπ (a : Submodule.torsionBy k k (1 - (-1 : k) ^ (n * s)))
    (c : ((AlgebraicTopology.alternatingFaceMapComplex _).obj
      ((wordPartCyclic (w : Cycle ι)).map (ModuleCat.reducedFree k)).toSimplicial).cycles (n + 1))
    (hc : ((AlgebraicTopology.alternatingFaceMapComplex _).obj ((wordPartCyclic (w : Cycle ι)).map
      (ModuleCat.reducedFree k)).toSimplicial).iCycles (n + 1) c =
        (a : k) • (1 - (wordPartCyclic (w : Cycle ι)).reducedCyclicOperator k (n + 1))
          ((ModuleCat.reducedFree k).map ((wordPartCyclic (w : Cycle ι)).extraDegeneracy n)
            (∑ j ∈ Finset.range s, ((wordPartCyclic (w : Cycle ι)).reducedCyclicOperator k n ^ j)
              (ModuleCat.reducedFreeMk (wordSimplex w hn))))) :
    wordPartHomologySuccEquiv w hn k hω hs
      (((AlgebraicTopology.alternatingFaceMapComplex _).obj ((wordPartCyclic (w : Cycle ι)).map
        (ModuleCat.reducedFree k)).toSimplicial).homologyπ (n + 1) c) = a := by
  have hi := succ_eq_mul_div w hn hs
  have h := one_sub_mul_geom_sum_of_pow_eq_one (neg_one_pow_mul_pow_eq_one k hi)
  obtain ⟨z, hz⟩ := (MixedComplex.scalarDouble n h).complex.moduleCat_homologyπ_surjective (n + 1)
    ((MixedComplex.scalarDoubleHomologySuccEquiv n h).symm a)
  have hz' := (LinearEquiv.eq_symm_apply _).1 hz
  have ha := (MixedComplex.coe_scalarDoubleHomologySuccEquiv_homologyπ n h z).symm.trans
    (congrArg Subtype.val hz')
  refine (congrArg _ (wordPartHomologyIso_hom_homologyπ w hn k hω hs hi z c ?_).symm).trans
    ((wordPartHomologySuccEquiv_wordPartHomologyIso_hom w hn k hω hs hi _).trans hz')
  have hσ := CyclicObject.map_extraDegeneracy (X := wordPartCyclic (w : Cycle ι)) (n := n)
    (ModuleCat.reducedFree k)
  -- The terms of the reduced free cyclic module are the reduced free modules by definition, and the
  -- casts `((n + 1 : ℕ) : ℤ)` and `(n : ℤ) + 1` agree by definition.
  refine hc.trans (.trans ?_ (congrArg _ (ConcreteCategory.congr_hom
    (wordPartHom_hom_f_succ w hn k hω hs hi) _)).symm)
  refine .trans ?_ (Iso.inv_hom_id_apply _ _).symm
  rw [← map_smul, ← map_smul, ← ha]
  exact ((congrArg _ (ConcreteCategory.congr_hom hσ _)).trans
    (LinearMap.congr_fun (PrecyclicObject.one_sub_cyclicOperator_asHom_hom _ _) _)).symm

include hi in
/-- **Connes' operator on the homology of `B(ω)`.** Let `ω` have length `n + 1 = s i` and period
`s`, without cyclic repetitions. Under the identifications `wordPartHomologyEquiv` and
`wordPartHomologySuccEquiv` of the reduced homology of `B(ω)` in the degrees `n` and `n + 1` with
`k / (1 - ε)` and the `(1 - ε)`-torsion of `k`, where `ε = (-1)ⁿˢ`, Connes' operator is the
multiplication by the sum `1 + ε + ⋯ + ε ^ (i - 1)`. -/
theorem coe_wordPartHomologySuccEquiv_reducedHomologyB (x : k) :
    (wordPartHomologySuccEquiv w hn k hω hs
      ((wordPartCyclic (w : Cycle ι)).reducedHomologyB k n
        ((wordPartHomologyEquiv w hn k hω hs).symm (Ideal.Quotient.mk _ x))) : k) =
      (∑ j ∈ Finset.range i, ((-1) ^ (n * s)) ^ j) * x := by
  have h := one_sub_mul_geom_sum_of_pow_eq_one (neg_one_pow_mul_pow_eq_one k hi)
  have hx : (wordPartHomologyEquiv w hn k hω hs).symm (Ideal.Quotient.mk _ x) =
      (wordPartHomologyIso w hn k hω hs hi n).hom
        ((MixedComplex.scalarDoubleHomologyEquiv n h).symm (Ideal.Quotient.mk _ x)) := by
    rw [LinearEquiv.symm_apply_eq, wordPartHomologyEquiv_wordPartHomologyIso_hom,
      LinearEquiv.apply_symm_apply]
  have hB := ConcreteCategory.congr_hom (wordPartHomologyIso_hom_reducedHomologyB w hn k hω hs hi n)
    ((MixedComplex.scalarDoubleHomologyEquiv n h).symm (Ideal.Quotient.mk _ x))
  rw [hx]
  -- The reduced homology of `B(ω)` is the homology of its reduced free cyclic module by definition.
  exact (congrArg (fun y ↦ (wordPartHomologySuccEquiv w hn k hω hs y : k)) hB).trans
    ((congrArg Subtype.val
      (wordPartHomologySuccEquiv_wordPartHomologyIso_hom w hn k hω hs hi _)).trans
        (MixedComplex.coe_scalarDoubleHomologySuccEquiv_homologyB n h x))

/-- **The homology of `B(ω)` in degree `m - 1`, for `s` even or `i` odd.** Let `ω` have length
`m = s i` and period `s`, without cyclic repetitions. If `s` is even or `i` is odd, then the reduced
homology of `B(ω)` in degree `m - 1` is `k`. -/
def wordPartHomologyEquivOfEvenOrOdd (h : Even s ∨ Odd i) :
    (SimplicialObject.reducedHomology k n).obj (wordPartCyclic (w : Cycle ι)).toSimplicial ≃ₗ[k]
      k :=
  wordPartHomologyEquiv w hn k hω hs ≪≫ₗ
    Submodule.quotEquivOfEqBot _ (by simp [neg_one_pow_mul_eq_one_of_even_or_odd k hi h])

/-- **The homology of `B(ω)` in degree `m`, for `s` even or `i` odd.** Let `ω` have length `m = s i`
and period `s`, without cyclic repetitions. If `s` is even or `i` is odd, then the reduced homology
of `B(ω)` in degree `m` is `k`. -/
def wordPartHomologySuccEquivOfEvenOrOdd (h : Even s ∨ Odd i) :
    (SimplicialObject.reducedHomology k (n + 1)).obj
      (wordPartCyclic (w : Cycle ι)).toSimplicial ≃ₗ[k] k :=
  wordPartHomologySuccEquiv w hn k hω hs ≪≫ₗ
    LinearEquiv.ofTop _ (by
      rw [neg_one_pow_mul_eq_one_of_even_or_odd k hi h, sub_self]
      exact Submodule.eq_top_iff'.2 fun x ↦ (Submodule.mem_torsionBy_iff _ _).2 (zero_smul k x))

/-- The equivalence `wordPartHomologyEquivOfEvenOrOdd` is `wordPartHomologyEquiv`, on the class of
`x : k`. -/
lemma wordPartHomologyEquivOfEvenOrOdd_symm_apply (h : Even s ∨ Odd i) (x : k) :
    (wordPartHomologyEquivOfEvenOrOdd w hn k hω hs hi h).symm x =
      (wordPartHomologyEquiv w hn k hω hs).symm (Ideal.Quotient.mk _ x) := by
  rw [LinearEquiv.symm_apply_eq, wordPartHomologyEquivOfEvenOrOdd, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, ← Ideal.Quotient.mk_eq_mk, Submodule.quotEquivOfEqBot_apply_mk]

/-- The equivalence `wordPartHomologySuccEquivOfEvenOrOdd` is `wordPartHomologySuccEquiv`, with
values in `k`. -/
lemma wordPartHomologySuccEquivOfEvenOrOdd_apply (h : Even s ∨ Odd i)
    (z : (SimplicialObject.reducedHomology k (n + 1)).obj
      (wordPartCyclic (w : Cycle ι)).toSimplicial) :
    wordPartHomologySuccEquivOfEvenOrOdd w hn k hω hs hi h z =
      (wordPartHomologySuccEquiv w hn k hω hs z : k) := by
  rw [wordPartHomologySuccEquivOfEvenOrOdd, LinearEquiv.trans_apply, LinearEquiv.ofTop_apply]

/-- **Connes' operator, first case.** Let `ω` have length `n + 1 = s i` and period `s`, without
cyclic repetitions. If `s` is even or `i` is odd, then Connes' operator from the reduced homology
of `B(ω)` in degree `n` to that in degree `n + 1` is the multiplication by `i`, under the
identifications `wordPartHomologyEquivOfEvenOrOdd` and `wordPartHomologySuccEquivOfEvenOrOdd` of
both with `k`. -/
theorem wordPartHomologySuccEquivOfEvenOrOdd_reducedHomologyB (h : Even s ∨ Odd i) (x : k) :
    wordPartHomologySuccEquivOfEvenOrOdd w hn k hω hs hi h
      ((wordPartCyclic (w : Cycle ι)).reducedHomologyB k n
        ((wordPartHomologyEquivOfEvenOrOdd w hn k hω hs hi h).symm x)) = i * x := by
  rw [wordPartHomologyEquivOfEvenOrOdd_symm_apply, wordPartHomologySuccEquivOfEvenOrOdd_apply]
  exact (coe_wordPartHomologySuccEquiv_reducedHomologyB w hn k hω hs hi x).trans
    (by simp [neg_one_pow_mul_eq_one_of_even_or_odd k hi h])

/-- **The homology of `B(ω)` in degree `m - 1`, for `s` odd and `i` even.** Let `ω` have length
`m = s i` and period `s`, without cyclic repetitions. If `s` is odd and `i` is even, then the
reduced homology of `B(ω)` in degree `m - 1` is `k / 2`. -/
def wordPartHomologyEquivOfOddOfEven (hs' : Odd s) (hi' : Even i) :
    (SimplicialObject.reducedHomology k n).obj (wordPartCyclic (w : Cycle ι)).toSimplicial ≃ₗ[k]
      k ⧸ Ideal.span {(2 : k)} :=
  wordPartHomologyEquiv w hn k hω hs ≪≫ₗ Submodule.quotEquivOfEq _ _
    (by rw [neg_one_pow_mul_eq_neg_one_of_odd_of_even k hi hs' hi', sub_neg_eq_add,
      one_add_one_eq_two])

/-- **The homology of `B(ω)` in degree `m`, for `s` odd and `i` even.** Let `ω` have length
`m = s i` and period `s`, without cyclic repetitions. If `s` is odd and `i` is even, then the
reduced homology of `B(ω)` in degree `m` is the `2`-torsion of `k`. -/
def wordPartHomologySuccEquivOfOddOfEven (hs' : Odd s) (hi' : Even i) :
    (SimplicialObject.reducedHomology k (n + 1)).obj
      (wordPartCyclic (w : Cycle ι)).toSimplicial ≃ₗ[k] Submodule.torsionBy k k (2 : k) :=
  wordPartHomologySuccEquiv w hn k hω hs ≪≫ₗ LinearEquiv.ofEq _ _
    (by rw [neg_one_pow_mul_eq_neg_one_of_odd_of_even k hi hs' hi', sub_neg_eq_add,
      one_add_one_eq_two])

/-- The equivalence `wordPartHomologyEquivOfOddOfEven` is `wordPartHomologyEquiv`, on the class of
`x : k`. -/
lemma wordPartHomologyEquivOfOddOfEven_symm_mk (hs' : Odd s) (hi' : Even i) (x : k) :
    (wordPartHomologyEquivOfOddOfEven w hn k hω hs hi hs' hi').symm (Ideal.Quotient.mk _ x) =
      (wordPartHomologyEquiv w hn k hω hs).symm (Ideal.Quotient.mk _ x) := by
  rw [LinearEquiv.symm_apply_eq, wordPartHomologyEquivOfOddOfEven, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, ← Ideal.Quotient.mk_eq_mk, ← Ideal.Quotient.mk_eq_mk,
    Submodule.quotEquivOfEq_mk]

/-- The equivalences `wordPartHomologySuccEquivOfOddOfEven` and `wordPartHomologySuccEquiv` have the
same values in `k`. -/
lemma coe_wordPartHomologySuccEquivOfOddOfEven (hs' : Odd s) (hi' : Even i)
    (z : (SimplicialObject.reducedHomology k (n + 1)).obj
      (wordPartCyclic (w : Cycle ι)).toSimplicial) :
    (wordPartHomologySuccEquivOfOddOfEven w hn k hω hs hi hs' hi' z : k) =
      (wordPartHomologySuccEquiv w hn k hω hs z : k) := by
  rw [wordPartHomologySuccEquivOfOddOfEven, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply]

include hn hω hs hi in
/-- **Connes' operator, second case.** Let `ω` have length `n + 1 = s i` and period `s`, without
cyclic repetitions. If `s` is odd and `i` is even, then Connes' operator from the reduced homology
of `B(ω)` in degree `n` to that in degree `n + 1` is zero. -/
theorem reducedHomologyB_wordPartCyclic_eq_zero_of_odd_of_even (hs' : Odd s) (hi' : Even i) :
    (wordPartCyclic (w : Cycle ι)).reducedHomologyB k n = 0 := by
  ext y
  obtain ⟨z, rfl⟩ := (wordPartHomologyEquiv w hn k hω hs).symm.surjective y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  refine (wordPartHomologySuccEquiv w hn k hω hs).injective (Subtype.ext ?_)
  -- The right hand side is the image of `0`, the value of the zero morphism, by definition.
  refine (coe_wordPartHomologySuccEquiv_reducedHomologyB w hn k hω hs hi x).trans
    (.trans ?_ (congrArg Subtype.val (map_zero (wordPartHomologySuccEquiv w hn k hω hs))).symm)
  simp [neg_one_pow_mul_eq_neg_one_of_odd_of_even k hi hs' hi', neg_one_geom_sum, hi']

end Homology

end CoordinateAxesMonoid

end TauCeti
