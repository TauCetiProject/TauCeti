/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import TauCeti.Algebra.Homology.OrderedCech.IntervalDiagram
public import TauCeti.Order.Interval.Basic

/-!
# The edges of the flag total of an interval diagram

Let `A` be an interval diagram of chain complexes on a partially ordered set `S`, and let
`I = [s, t]` be an interval with `s < t`. The two-vertex flag `s < t` spans `I`, and its summand
`A[s, t][1]` in the flag total `Tot A` (`TauCeti.IntervalDiagram.total`) is a homotopy between the
two ways of mapping `A[s, t]` to the total through a one-point interval: the arrow
`A[s, t] ⟶ A[t, t]` followed by the inclusion `IntervalDiagram.vertexι A t`, and the arrow
`A[s, t] ⟶ A[s, s]` followed by `IntervalDiagram.vertexι A s`
(`TauCeti.IntervalDiagram.edgeHomotopy`). The differential of the total sends the summand of the
flag `s < t` to the difference of these two vertex maps, by the alternating deletion sum, and the
internal differential of `A[s, t]` contributes the remaining terms of a chain homotopy
(`TauCeti.IntervalDiagram.edgeHomotopy_hom_of_lt`, stated with the flag
`TauCeti.IntervalDiagram.isFlag_edge` of the two ends of `I`). On a one-point interval the two maps
coincide, and the homotopy is zero (`TauCeti.IntervalDiagram.edgeHomotopy_hom_of_not_lt`).

So, through `Homotopy.homologyMap_eq`, the vertex inclusions of the total agree in homology after
the arrows of `A`: the total of an interval diagram glues its values along the edges of its flags.
In Pardon's pure gluing (Lemma A.8.2) this is what makes the local identifications of the
degree-zero cohomology of the total agree on overlaps.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. **20** (2016), 779–1034, Appendix A.7 (Definition A.7.2)
  and Appendix A.8 (Lemma A.8.2).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Finset

universe w v u

namespace TauCeti.IntervalDiagram

variable {S : Type w} [PartialOrder S]

/-- The two ends of an interval form a flag. -/
lemma isFlag_edge (I : NonemptyInterval S) :
    IsFlag ({toLinearExtension I.fst, toLinearExtension I.snd} : Finset (LinearExtension S)) where
  nonempty := insert_nonempty _ _
  total a ha b hb := by
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [ofLinearExtension_toLinearExtension, I.fst_le_snd]

/-- The two ends of an interval are distinct vertices of the linear extension when the interval
has more than one point. -/
private lemma toLinearExtension_fst_lt_snd {I : NonemptyInterval S} (h : I.fst < I.snd) :
    toLinearExtension I.fst < toLinearExtension I.snd :=
  lt_of_le_of_ne (toLinearExtension.monotone h.le) fun h' ↦ h.ne (by
    simpa [ofLinearExtension_toLinearExtension] using congrArg ofLinearExtension h')

/-- The flag of the two ends of an interval with more than one point has two vertices. -/
lemma card_edge {I : NonemptyInterval S} (h : I.fst < I.snd) :
    #({toLinearExtension I.fst, toLinearExtension I.snd} : Finset (LinearExtension S)) = 1 + 1 :=
  card_pair (toLinearExtension_fst_lt_snd h).ne

/-- The flag of the two ends of an interval spans the interval. -/
lemma flagInterval_edge (I : NonemptyInterval S) : flagInterval (isFlag_edge I) = I := by
  have hle := toLinearExtension (α := S).monotone I.fst_le_snd
  ext
  · simp [min'_insert, hle, ofLinearExtension_toLinearExtension]
  · simp [max'_insert, hle, ofLinearExtension_toLinearExtension]

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]

/-- The summand inclusion of the flag complex only depends on the flag. -/
private lemma flagComplexι_eq_map_comp (A : IntervalDiagram S C) {p : ℕ}
    {s t : Finset (LinearExtension S)} (hst : s = t) (hs : IsFlag s) (ht : IsFlag t)
    (hp : #s = p + 1) (hq : #t = p + 1) :
    A.flagComplexι hs hp =
      A.map (homOfLE (flagInterval_mono hs ht hst.ge)).op ≫ A.flagComplexι ht hq := by
  subst hst
  simp

/-- The inclusion of `A[I]` as the summand of the flag of the two ends of `I` in column `1` of the
flag complex. -/
private def edgeι (A : IntervalDiagram S C) {I : NonemptyInterval S} (h : I.fst < I.snd) :
    A.obj (op I) ⟶ A.flagComplex.X 1 :=
  A.map (homOfLE (flagInterval_edge I).le).op ≫ A.flagComplexι (isFlag_edge I) (card_edge h)

/-- The flag complex differential on the summand of a two-vertex flag `a < b` is the arrow to the
value on `b` minus the arrow to the value on `a`, followed by the summand inclusions of the
one-vertex flags. -/
private lemma flagComplexι_pair_d (A : IntervalDiagram S C) {a b : LinearExtension S} (hab : a < b)
    (hs : IsFlag ({a, b} : Finset (LinearExtension S))) (hp : #({a, b} : Finset _) = 1 + 1) :
    A.flagComplexι hs hp ≫ A.flagComplex.d 1 0 =
      A.map (homOfLE (flagInterval_mono hs (IsFlag.singleton b) (by simp))).op ≫
          A.flagComplexι (IsFlag.singleton b) (card_singleton _) -
        A.map (homOfLE (flagInterval_mono hs (IsFlag.singleton a) (by simp))).op ≫
          A.flagComplexι (IsFlag.singleton a) (card_singleton _) := by
  have hma : a ∈ ({a, b} : Finset (LinearExtension S)) := mem_insert_self _ _
  have hmb : b ∈ ({a, b} : Finset (LinearExtension S)) := mem_insert_of_mem (mem_singleton_self _)
  rw [A.flagComplexι_d, Fintype.sum_eq_add ⟨a, hma⟩ ⟨b, hmb⟩ (by simp [hab.ne])
    fun ⟨x, hx⟩ hne ↦ by simp at hx hne; tauto]
  -- deleting `a` leaves `b`, with sign `+`, and deleting `b` leaves `a`, with sign `-`
  have hea : ({a, b} : Finset (LinearExtension S)).erase a = {b} := by
    rw [erase_insert (by simp [hab.ne])]
  have heb : ({a, b} : Finset (LinearExtension S)).erase b = {a} := by
    rw [erase_insert_of_ne hab.ne, erase_singleton, insert_empty]
  have hsa : #{j ∈ ({a, b} : Finset (LinearExtension S)) | j < a} = 0 := by
    simp [filter_insert, filter_singleton, hab.not_gt]
  have hsb : #{j ∈ ({a, b} : Finset (LinearExtension S)) | j < b} = 1 := by
    simp [filter_insert, filter_singleton, hab]
  rw [hsa, hsb, pow_zero, pow_one, one_smul, neg_smul, ← sub_eq_add_neg,
    A.flagComplexι_eq_map_comp hea _ (IsFlag.singleton b) _ (card_singleton _),
    A.flagComplexι_eq_map_comp heb _ (IsFlag.singleton a) _ (card_singleton _), one_smul]
  simp only [← Category.assoc, ← A.map_comp, ← op_comp, homOfLE_comp]

/-- The flag complex differential on the summand of the flag of the two ends of an interval `I`
with `I.fst < I.snd` is the arrow to `A[I.snd, I.snd]` minus the arrow to `A[I.fst, I.fst]`,
followed by the summand inclusions of the one-vertex flags. -/
private lemma edgeι_d (A : IntervalDiagram S C) {I : NonemptyInterval S} (h : I.fst < I.snd) :
    A.edgeι h ≫ A.flagComplex.d 1 0 =
      A.map (homOfLE I.pure_snd_le).op ≫ A.vertexFlagι I.snd -
        A.map (homOfLE I.pure_fst_le).op ≫ A.vertexFlagι I.fst := by
  rw [edgeι, Category.assoc, A.flagComplexι_pair_d (toLinearExtension_fst_lt_snd h),
    Preadditive.comp_sub]
  simp only [vertexFlagι_def, ← Category.assoc, ← A.map_comp, ← op_comp, homOfLE_comp]

section Homotopy

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasFiniteCoproducts D]
  [HasCoproducts.{w} D]

/-- The total differential on the summand of the flag of the two ends of `I`, in degree `0` of
`A[I]`. -/
private lemma edgeι_ιTotal_d_zero (A : IntervalDiagram S (ChainComplex D ℕ))
    {I : NonemptyInterval S} (h : I.fst < I.snd) :
    (A.edgeι h).f 0 ≫ HomologicalComplex₂.ιTotal A.flagComplex (ComplexShape.down ℕ) 1 0 1
        (by simp) ≫ A.total.d 1 0 =
      (A.map (homOfLE I.pure_snd_le).op ≫ A.vertexι I.snd).f 0 -
        (A.map (homOfLE I.pure_fst_le).op ≫ A.vertexι I.fst).f 0 := by
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂, HomologicalComplex₂.d₂_eq_zero _ _ _ _ _ (by simp),
    add_zero, HomologicalComplex₂.d₁_eq _ _ (ComplexShape.down_mk 1 0 rfl) 0 0 (by simp)]
  dsimp
  rw [one_smul, ← HomologicalComplex.comp_f_assoc, edgeι_d]
  simp [vertexι_f]

/-- The total differential on the summand of the flag of the two ends of `I`, in degree `k + 1` of
`A[I]`: the vertex maps, and the internal differential of `A[I]` with the sign of column `1`. -/
private lemma edgeι_ιTotal_d_succ (A : IntervalDiagram S (ChainComplex D ℕ))
    {I : NonemptyInterval S} (h : I.fst < I.snd) (k : ℕ) :
    (A.edgeι h).f (k + 1) ≫ HomologicalComplex₂.ιTotal A.flagComplex (ComplexShape.down ℕ) 1
        (k + 1) (k + 2) (by simp; omega) ≫ A.total.d (k + 2) (k + 1) =
      (A.map (homOfLE I.pure_snd_le).op ≫ A.vertexι I.snd).f (k + 1) -
        (A.map (homOfLE I.pure_fst_le).op ≫ A.vertexι I.fst).f (k + 1) -
          (A.obj (op I)).d (k + 1) k ≫ (A.edgeι h).f k ≫
            HomologicalComplex₂.ιTotal A.flagComplex (ComplexShape.down ℕ) 1 k (k + 1)
              (by simp; omega) := by
  rw [HomologicalComplex₂.total_d, Preadditive.comp_add, HomologicalComplex₂.ι_D₁,
    HomologicalComplex₂.ι_D₂,
    HomologicalComplex₂.d₁_eq _ _ (ComplexShape.down_mk 1 0 rfl) (k + 1) (k + 1) (by simp),
    HomologicalComplex₂.d₂_eq _ _ 1 (ComplexShape.down_mk (k + 1) k rfl) (k + 1) (by simp; omega)]
  dsimp
  rw [one_smul, Preadditive.comp_add, ← HomologicalComplex.comp_f_assoc, edgeι_d,
    ← reassoc_of% (A.edgeι h).comm (k + 1) k]
  simp [vertexι_f, sub_eq_add_neg]

/-- On a one-point interval the two vertex maps agree. -/
private lemma map_comp_vertexι_snd_eq_of_not_lt (A : IntervalDiagram S (ChainComplex D ℕ))
    {I : NonemptyInterval S} (hI : ¬I.fst < I.snd) :
    A.map (homOfLE I.pure_snd_le).op ≫ A.vertexι I.snd =
      A.map (homOfLE I.pure_fst_le).op ≫ A.vertexι I.fst := by
  obtain ⟨⟨a, b⟩, hab⟩ := I
  obtain rfl : a = b := hab.eq_of_not_lt hI
  rfl

variable (A : IntervalDiagram S (ChainComplex D ℕ)) {I : NonemptyInterval S} (h : I.fst < I.snd)

/-- The components of the homotopy along the flag of the two ends of `I`: the inclusion of
`A[I]` as the summand of that flag, which raises the degree by one. -/
private def edgeHom (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel j i) :
    (A.obj (op I)).X i ⟶ A.total.X j :=
  (A.edgeι h).f i ≫ HomologicalComplex₂.ιTotal A.flagComplex (ComplexShape.down ℕ) 1 i j
    (by simp only [ComplexShape.down_Rel] at hij; simp; omega)

/-- The null-homotopic map given by the summand of the flag of the two ends of `I` is the
difference of the two vertex maps. -/
private lemma nullHomotopicMap'_edgeHom :
    Homotopy.nullHomotopicMap' (A.edgeHom h) =
      A.map (homOfLE I.pure_snd_le).op ≫ A.vertexι I.snd -
        A.map (homOfLE I.pure_fst_le).op ≫ A.vertexι I.fst := by
  ext (_ | k) : 1
  · rw [Homotopy.nullHomotopicMap'_f_of_not_rel_left (ComplexShape.down_mk 1 0 rfl)
      (fun l hl ↦ by simp at hl), edgeHom, Category.assoc, edgeι_ιTotal_d_zero,
      HomologicalComplex.sub_f_apply]
  · rw [Homotopy.nullHomotopicMap'_f (ComplexShape.down_mk (k + 2) (k + 1) rfl)
      (ComplexShape.down_mk (k + 1) k rfl), edgeHom, edgeHom, Category.assoc,
      edgeι_ιTotal_d_succ, HomologicalComplex.sub_f_apply]
    abel

variable (I) in
/-- **The edge homotopy of the flag total.** Let `I` be an interval of `S`. If `I.fst < I.snd`,
the inclusion of `A[I]` as the summand of the two-vertex flag `I.fst < I.snd` in the total of `A`
is a homotopy from the arrow `A[I] ⟶ A[I.snd, I.snd]` followed by the vertex inclusion
`IntervalDiagram.vertexι A I.snd` to the arrow `A[I] ⟶ A[I.fst, I.fst]` followed by
`IntervalDiagram.vertexι A I.fst`. If `I` has one point, these two maps are equal. -/
def edgeHomotopy :
    Homotopy (A.map (homOfLE I.pure_snd_le).op ≫ A.vertexι I.snd)
      (A.map (homOfLE I.pure_fst_le).op ≫ A.vertexι I.fst) :=
  open scoped Classical in
  if h : I.fst < I.snd then
    Homotopy.equivSubZero.symm
      ((Homotopy.ofEq (A.nullHomotopicMap'_edgeHom h).symm).trans
        (Homotopy.nullHomotopy' (A.edgeHom h)))
  else Homotopy.ofEq (A.map_comp_vertexι_snd_eq_of_not_lt h)

/-- If `I.fst < I.snd`, the component of the edge homotopy from degree `i` of `A[I]` to degree
`i + 1` of the total is the inclusion of `A[I]` as the summand of the two-vertex flag
`I.fst < I.snd` in column `1` of the flag complex, followed by the inclusion of column `1` in the
total. -/
lemma edgeHomotopy_hom_of_lt (h : I.fst < I.snd) {i j : ℕ} (hij : i + 1 = j) :
    (A.edgeHomotopy I).hom i j =
      (A.map (homOfLE (flagInterval_edge I).le).op ≫
          A.flagComplexι (isFlag_edge I) (card_edge h)).f i ≫
        HomologicalComplex₂.ιTotal A.flagComplex (ComplexShape.down ℕ) 1 i j
          (by simp; omega) := by
  have hij' : (ComplexShape.down ℕ).Rel j i := hij
  simp only [edgeHomotopy, h, ↓reduceDIte]
  -- the homotopy is the null homotopy of `edgeHom`, transported along an equation of chain maps
  change 0 + (Homotopy.nullHomotopy' (A.edgeHom h)).hom i j = _
  simp only [zero_add, Homotopy.nullHomotopy'_hom, hij', ↓reduceDIte, edgeHom, edgeι]

/-- On a one-point interval, the edge homotopy is zero. -/
lemma edgeHomotopy_hom_of_not_lt (h : ¬I.fst < I.snd) (i j : ℕ) :
    (A.edgeHomotopy I).hom i j = 0 := by
  simp only [edgeHomotopy, h, ↓reduceDIte, Homotopy.ofEq_hom, Pi.zero_apply]

end Homotopy

end TauCeti.IntervalDiagram
