/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.RingTheory.AlgebraicIndependent.Topological
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import Mathlib.Analysis.AbsoluteValue.Equivalence
import Mathlib.Analysis.Normed.Algebra.Ultra
import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
import TauCeti.Analysis.Normed.Field.TopologicalTrdeg.AlgClosure
import TauCeti.Analysis.Normed.Field.TopologicalTrdeg.Basic
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.FieldTheory.IsAlgClosed.ULift
import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# The modified topological transcendence degree

For a field extension `K → L` with `L` a nonarchimedean normed field, the *modified topological
transcendence degree* is the least value of `TauCeti.topologicalTrdeg K E` over the complete
algebraically closed nonarchimedean fields `E` extending `L`.

The topological transcendence degree of `L` over `K` is known to be monotone in `L` only when it is
finite. The modified degree is monotone in `L` by construction, because an extension of a larger
field is also an extension of the smaller one. Scholze introduces it in the paragraph before
*Étale cohomology of diamonds*, Definition 21.5, to bound dimensions at the points of diamonds.

The infimum in the definition runs over the fields `E` in the universe of `L` whose norm extends the
norm of `L`. Neither condition restricts the value.

* An extension `E` in any universe of finite topological transcendence degree over `K` is isomorphic
  to a field in the universe of `L`. The passage to the completed algebraic closure does not
  increase the degree either, so every nonarchimedean extension of `L` gives an upper bound
  (`TauCeti.modifiedTopologicalTrdeg_le`).
* If `L → E` is only a topological embedding, then a positive power of the norm of `E` extends the
  norm of `L` (`TauCeti.modifiedTopologicalTrdeg_le_topologicalTrdeg_of_isInducing`).

Hence the degree depends only on the topology of `L`, not on the normalization of its norm. No norm
on `K` is needed.

## Main declarations

* `TauCeti.modifiedTopologicalTrdeg`: the modified topological transcendence degree.
* `TauCeti.modifiedTopologicalTrdeg_le_natCast_iff`: it is at most `n` if and only if some
  extension `E` has topological transcendence degree at most `n`.
* `TauCeti.modifiedTopologicalTrdeg_le`: every nonarchimedean extension `E`, in any universe,
  bounds it.
* `TauCeti.modifiedTopologicalTrdeg_le_topologicalTrdeg_of_algHom`: every topological embedding
  `L → E` into a nonarchimedean field bounds it by the topological transcendence degree of `E`.
* `TauCeti.modifiedTopologicalTrdeg_le_of_isInducing`: monotonicity along topological embeddings.
* `AlgHom.modifiedTopologicalTrdeg_le_encard_of_isInducing`: a set in a complete algebraically
  closed nonarchimedean extension that topologically generates a field containing the image of
  `L` bounds the modified degree of `L` over `K`.
* `ContinuousAlgEquiv.modifiedTopologicalTrdeg_eq`,
  `TauCeti.modifiedTopologicalTrdeg_eq_of_ringEquiv`: invariance under topological isomorphisms.
* `TauCeti.modifiedTopologicalTrdeg_le_of_isScalarTower`,
  `TauCeti.modifiedTopologicalTrdeg_eq_of_isAlgebraic`: enlarging the base field does not increase
  the degree, and an algebraic extension of the base field does not change it.
* `TauCeti.modifiedTopologicalTrdeg_eq_zero_iff_denseRange`,
  `TauCeti.modifiedTopologicalTrdeg_eq_zero_iff_surjective`: over an algebraically closed field `K`,
  it vanishes if and only if `K` is dense in `L`; if `K` is closed in `L`, this means `L = K`.

## References

* P. Scholze, *Étale cohomology of diamonds*, Section 21.
-/

public section

open Topology

namespace TauCeti

universe u u' v w

section Definition

variable (K : Type u) (L : Type v) [Field K] [NormedField L] [Algebra K L]

/-- The **modified topological transcendence degree** of `L` over `K`: the least topological
transcendence degree over `K` of a complete algebraically closed nonarchimedean field extending
`L`. It is `⊤` when every such extension has infinite topological transcendence degree over `K`,
and also when there is no such extension because `L` is not nonarchimedean
(`TauCeti.modifiedTopologicalTrdeg_eq_top_of_not_isUltrametricDist`).
See `TauCeti.modifiedTopologicalTrdeg_le` for extensions in other universes. -/
noncomputable def modifiedTopologicalTrdeg : ℕ∞ :=
  ⨅ (E : Type v) (_ : NormedField E) (_ : IsUltrametricDist E) (_ : CompleteSpace E)
    (_ : IsAlgClosed E) (_ : Algebra K E) (_ : NormedAlgebra L E)
    (_ : IsScalarTower K L E), topologicalTrdeg K E

end Definition

variable {K : Type u} {L : Type v} [Field K] [NormedField L] [Algebra K L]

/-- A lower bound for the topological transcendence degrees of all extensions of `L` in its
universe is a lower bound for the modified degree. -/
theorem le_modifiedTopologicalTrdeg {n : ℕ∞}
    (h : ∀ (E : Type v) [NormedField E] [IsUltrametricDist E] [CompleteSpace E] [IsAlgClosed E]
      [Algebra K E] [NormedAlgebra L E] [IsScalarTower K L E], n ≤ topologicalTrdeg K E) :
    n ≤ modifiedTopologicalTrdeg K L :=
  le_iInf fun E ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦
    le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ h E

/-- The modified topological transcendence degree is at most a natural number `n` if and only if
some complete algebraically closed nonarchimedean field extending `L` has topological transcendence
degree at most `n` over `K`. -/
theorem modifiedTopologicalTrdeg_le_natCast_iff {n : ℕ} :
    modifiedTopologicalTrdeg K L ≤ n ↔
      ∃ (E : Type v) (_ : NormedField E) (_ : IsUltrametricDist E) (_ : CompleteSpace E)
        (_ : IsAlgClosed E) (_ : Algebra K E) (_ : NormedAlgebra L E) (_ : IsScalarTower K L E),
        topologicalTrdeg K E ≤ n := by
  simp_rw [← ENat.lt_natCast_add_one_iff, modifiedTopologicalTrdeg, iInf_lt_iff]

/-- The modified topological transcendence degree is finite if and only if some complete
algebraically closed nonarchimedean field extending `L` has finite topological transcendence degree
over `K`. -/
theorem modifiedTopologicalTrdeg_lt_top_iff :
    modifiedTopologicalTrdeg K L < ⊤ ↔
      ∃ (E : Type v) (_ : NormedField E) (_ : IsUltrametricDist E) (_ : CompleteSpace E)
        (_ : IsAlgClosed E) (_ : Algebra K E) (_ : NormedAlgebra L E) (_ : IsScalarTower K L E),
        topologicalTrdeg K E < ⊤ := by
  simp_rw [modifiedTopologicalTrdeg, iInf_lt_iff]

/-- The modified topological transcendence degree is infinite if and only if every complete
algebraically closed nonarchimedean field extending `L` has infinite topological transcendence
degree over `K`. -/
theorem modifiedTopologicalTrdeg_eq_top_iff :
    modifiedTopologicalTrdeg K L = ⊤ ↔
      ∀ (E : Type v) [NormedField E] [IsUltrametricDist E] [CompleteSpace E] [IsAlgClosed E]
        [Algebra K E] [NormedAlgebra L E] [IsScalarTower K L E], topologicalTrdeg K E = ⊤ := by
  simp_rw [modifiedTopologicalTrdeg, iInf_eq_top]

/-- If the norm of `L` is not ultrametric, then `L` has no nonarchimedean extension and the
modified topological transcendence degree is infinite. -/
theorem modifiedTopologicalTrdeg_eq_top_of_not_isUltrametricDist (h : ¬ IsUltrametricDist L) :
    modifiedTopologicalTrdeg K L = ⊤ :=
  modifiedTopologicalTrdeg_eq_top_iff.mpr fun E ↦ by
    intros
    exact absurd ((IsUltrametricDist.normedAlgebra_iff L E).mp ‹_›) h

section UpperBound

/-- The bound of `modifiedTopologicalTrdeg_le` for a field that occurs in the infimum. -/
private theorem modifiedTopologicalTrdeg_le_aux (E : Type v) [NormedField E]
    [hu : IsUltrametricDist E] [hc : CompleteSpace E] [ha : IsAlgClosed E] [hK : Algebra K E]
    [hL : NormedAlgebra L E] [ht : IsScalarTower K L E] :
    modifiedTopologicalTrdeg K L ≤ topologicalTrdeg K E :=
  iInf_le_of_le E <| iInf_le_of_le _ <| iInf_le_of_le hu <| iInf_le_of_le hc <|
    iInf_le_of_le ha <| iInf_le_of_le hK <| iInf_le_of_le hL <| iInf_le _ ht

/-- The bound of `modifiedTopologicalTrdeg_le` for a complete algebraically closed field in any
universe. -/
private theorem modifiedTopologicalTrdeg_le_of_isAlgClosed (E : Type w) [NormedField E]
    [IsUltrametricDist E] [CompleteSpace E] [IsAlgClosed E] [Algebra K E] [NormedAlgebra L E]
    [IsScalarTower K L E] : modifiedTopologicalTrdeg K L ≤ topologicalTrdeg K E := by
  rcases eq_top_or_lt_top (topologicalTrdeg K E) with htop | hfin
  · exact htop ▸ le_top
  have : Small.{v} K := small_of_injective (algebraMap K L).injective
  have : Small.{v} E := small_of_topologicalTrdeg_lt_top hfin
  -- Transport all structure of `E` to its model in the universe of `L`.
  let eK := Shrink.algEquiv.{v} K E
  let eL := Shrink.algEquiv.{v} L E
  -- Both maps are the underlying equivalence `(equivShrink E).symm`.
  have heKL (x : Shrink.{v} E) : eK x = eL x := rfl
  let : NormedField (Shrink.{v} E) := NormedField.induced (Shrink.{v} E) E eK eK.injective
  -- The norm of `Shrink E` is induced along `eK` by definition.
  have he : Isometry eK := AddMonoidHomClass.isometry_of_norm eK fun _ ↦ rfl
  let i : Shrink.{v} E ≃ᵢ E := ⟨eK.toEquiv, he⟩
  have : CompleteSpace (Shrink.{v} E) := i.completeSpace
  have : IsUltrametricDist (Shrink.{v} E) :=
    AddMonoidHomClass.isUltrametricDist_of_norm eK fun _ ↦ rfl
  have : IsAlgClosed (Shrink.{v} E) := .of_ringEquiv' eK.symm.toRingEquiv
  let : NormedAlgebra L (Shrink.{v} E) := NormedAlgebra.induced L (Shrink.{v} E) E eL
  have : IsScalarTower K L (Shrink.{v} E) := .of_algebraMap_eq fun x ↦ eL.injective <| by
    rw [← heKL, eK.commutes, eL.commutes, ← IsScalarTower.algebraMap_apply]
  let e : Shrink.{v} E ≃A[K] E :=
    { eK with
      continuous_toFun := i.continuous
      continuous_invFun := i.symm.continuous }
  exact (modifiedTopologicalTrdeg_le_aux (Shrink.{v} E)).trans_eq e.topologicalTrdeg_eq

variable (E : Type w) [NormedField E] [IsUltrametricDist E] [Algebra K E]

/-- Every nonarchimedean normed field `E` extending `L`, **in any universe**, bounds the modified
topological transcendence degree. The field `E` need not be complete or algebraically closed: the
passage to the completed algebraic closure does not increase the topological transcendence
degree. -/
theorem modifiedTopologicalTrdeg_le [NormedAlgebra L E] [IsScalarTower K L E] :
    modifiedTopologicalTrdeg K L ≤ topologicalTrdeg K E := by
  obtain ⟨C, _, _, _, _, _, hC⟩ := exists_isAlgClosed_topologicalTrdeg_eq_zero E
  let : Algebra K C := Algebra.compHom C (algebraMap K E)
  let : NormedAlgebra L C := NormedAlgebra.restrictScalars L E C
  have : IsScalarTower K E C := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower L E C := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K L C := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply K E C, IsScalarTower.algebraMap_apply K L E,
      ← IsScalarTower.algebraMap_apply L E C]
  calc modifiedTopologicalTrdeg K L ≤ topologicalTrdeg K C :=
      modifiedTopologicalTrdeg_le_of_isAlgClosed C
    _ ≤ topologicalTrdeg K E + topologicalTrdeg E C :=
      topologicalTrdeg_le_add (algebraMap_isometry E C).continuous
    _ = topologicalTrdeg K E := by rw [hC, add_zero]

/-- Every nonarchimedean normed field `E` with a topological embedding `L → E` over `K` bounds the
modified topological transcendence degree. The embedding need not preserve the norm: a positive
power of the norm of `E` extends the norm of `L`. -/
theorem modifiedTopologicalTrdeg_le_topologicalTrdeg_of_isInducing [Algebra L E]
    [IsScalarTower K L E] (h : IsInducing (algebraMap L E)) :
    modifiedTopologicalTrdeg K L ≤ topologicalTrdeg K E := by
  let a := NormedField.toAbsoluteValue E
  have ha : IsNonarchimedean a := NormedField.isNonarchimedean_toAbsoluteValue E
  -- The norms of `L` and `E` are equivalent on `L`, since the topology determines the open unit
  -- ball as the set of topologically nilpotent elements.
  have hequiv : (a.comp (algebraMap L E).injective).IsEquiv (NormedField.toAbsoluteValue L) := by
    refine AbsoluteValue.isEquiv_iff_lt_one_iff.mpr fun x ↦ ?_
    simp only [a, AbsoluteValue.comp_apply, NormedField.toAbsoluteValue_apply]
    rw [← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one,
      ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one, h.tendsto_nhds_iff]
    simp [Function.comp_def]
  obtain ⟨c, hc, hcL⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp hequiv
  let v := a.nonarchRpow ha hc
  have hvL (x : L) : v (algebraMap L E x) = ‖x‖ :=
    (a.nonarchRpow_apply ha hc _).trans (congrFun hcL x)
  have : IsUltrametricDist (WithAbs v) :=
    (a.isNonarchimedean_nonarchRpow ha hc).isUltrametricDist_withAbs
  -- The identity `E → WithAbs v` factors through the isometry `E → WithAbs a`.
  have hi : Isometry (WithAbs.equiv a).symm := by
    refine AddMonoidHomClass.isometry_of_norm _ fun x ↦ ?_
    rw [WithAbs.equiv_symm_apply, WithAbs.norm_toAbs_eq]
    exact NormedField.toAbsoluteValue_apply E x
  -- The composite is definitionally `toAbs v`: the inverse equivalence wraps the element in
  -- `WithAbs a`, and `WithAbs.congr` for the identity sends that same element to `WithAbs v`.
  have hv : IsHomeomorph (WithAbs.toAbs v) :=
    ((AbsoluteValue.isEquiv_iff_isHomeomorph a v).mp (a.isEquiv_nonarchRpow ha hc)).comp
      (IsometryEquiv.mk (WithAbs.equiv a).symm.toEquiv hi).toHomeomorph.isHomeomorph
  let e : E ≃A[K] WithAbs v :=
    { (WithAbs.algEquiv K v).symm with
      continuous_toFun := hv.continuous
      continuous_invFun := hv.isInducing.continuous_iff.mpr
        (continuous_id.congr fun x ↦ (WithAbs.toAbs_ofAbs v x).symm) }
  let : NormedAlgebra L (WithAbs v) :=
    { norm_smul_le r x := by
        rw [Algebra.smul_def, norm_mul, WithAbs.algebraMap_right_apply, WithAbs.norm_toAbs_eq,
          hvL] }
  have : IsScalarTower K L (WithAbs v) := .of_algebraMap_eq fun x ↦
    by rw [WithAbs.algebraMap_right_apply, WithAbs.algebraMap_right_apply,
      IsScalarTower.algebraMap_apply K L E]
  exact (modifiedTopologicalTrdeg_le (WithAbs v)).trans_eq e.topologicalTrdeg_eq.symm

variable {E} in
/-- Every nonarchimedean normed field `E` with a topological embedding `f : L →ₐ[K] E` bounds the
modified topological transcendence degree. This is
`TauCeti.modifiedTopologicalTrdeg_le_topologicalTrdeg_of_isInducing` for a bundled embedding. -/
theorem modifiedTopologicalTrdeg_le_topologicalTrdeg_of_algHom (f : L →ₐ[K] E)
    (hf : IsInducing f) : modifiedTopologicalTrdeg K L ≤ topologicalTrdeg K E := by
  let : Algebra L E := f.toRingHom.toAlgebra
  have : IsScalarTower K L E := .of_algHom f
  exact modifiedTopologicalTrdeg_le_topologicalTrdeg_of_isInducing E hf

end UpperBound

/-- For a nonarchimedean field `L` the modified degree is at most the topological transcendence
degree. -/
theorem modifiedTopologicalTrdeg_le_topologicalTrdeg [IsUltrametricDist L] :
    modifiedTopologicalTrdeg K L ≤ topologicalTrdeg K L :=
  modifiedTopologicalTrdeg_le L

section Functoriality

variable {L' : Type w} [NormedField L']

/-- The modified topological transcendence degree is monotone along topological embeddings of
fields over `K`, in particular along isometric ones, also between fields in different universes. -/
theorem modifiedTopologicalTrdeg_le_of_isInducing [Algebra K L'] (f : L →ₐ[K] L')
    (hf : IsInducing f) : modifiedTopologicalTrdeg K L ≤ modifiedTopologicalTrdeg K L' :=
  le_modifiedTopologicalTrdeg fun E ↦ by
    intros
    exact modifiedTopologicalTrdeg_le_topologicalTrdeg_of_algHom
      ((IsScalarTower.toAlgHom K L' E).comp f)
      ((algebraMap_isometry L' E).isUniformInducing.isInducing.comp hf)

open IntermediateField in
/-- Let `f : L → E` be a topological embedding over `K` into a complete algebraically closed
nonarchimedean normed field. If every complete algebraically closed intermediate field containing
`s` contains the image of `f`, the modified topological transcendence degree of `L` over `K` is at
most the cardinality of `s`. The elements of `s` need not belong to the image of `f`. -/
theorem _root_.AlgHom.modifiedTopologicalTrdeg_le_encard_of_isInducing [Algebra K L']
    [CompleteSpace L'] [IsAlgClosed L'] [IsUltrametricDist L'] (f : L →ₐ[K] L')
    (hf : IsInducing f) {s : Set L'}
    (hs : ∀ F : IntermediateField K L', s ⊆ F → IsComplete (F : Set L') → IsAlgClosed F →
      f.fieldRange ≤ F) :
    modifiedTopologicalTrdeg K L ≤ s.encard := by
  -- Adapt the closure argument of `TauCeti.dense_setOf_isAlgebraic_adjoin_iff` and the
  -- generator bound of `TauCeti.topologicalTrdeg_le_iff_exists_encard_le` to the image of f.
  let B := adjoin K s
  -- Keep the B-algebra on the relative closure explicit for the transcendence degree bound.
  let A := (algebraicClosure B L').restrictScalars K
  have hA : algebraicClosureAdjoin K s = A :=
    SetLike.ext fun _ ↦ mem_algebraicClosureAdjoin_iff.trans mem_algebraicClosure_iff.symm
  have hclosed := algebraicClosureAdjoin_topologicalClosure K s
  rw [hA] at hclosed
  obtain ⟨hsA, hc, ha⟩ := hclosed
  have hF := hs _ hsA hc ha
  have h : ∀ x, f x ∈ A.topologicalClosure := fun x ↦ hF (AlgHom.mem_fieldRange.mpr ⟨x, rfl⟩)
  let g : L →ₐ[K] A.topologicalClosure := f.codRestrict A.topologicalClosure.toSubalgebra h
  have hg : IsInducing g := hf.codRestrict h
  refine (modifiedTopologicalTrdeg_le_of_isInducing g hg).trans ?_
  refine modifiedTopologicalTrdeg_le_topologicalTrdeg.trans
    ((topologicalTrdeg_le_of_denseRange _ A.denseRange_inclusion_topologicalClosure).trans ?_)
  have : Algebra.IsAlgebraic B A := algebraicClosure.isAlgebraic B L'
  rw [← trdeg_eq_of_isAlgebraic_top (S := B)]
  exact Cardinal.toENat.monotone' (trdeg_adjoin_le s)

/-- The modified topological transcendence degree is invariant under isomorphisms over `K` that
are homeomorphisms. In particular it does not change when the norm of `L` is replaced by a positive
power of it. -/
theorem _root_.ContinuousAlgEquiv.modifiedTopologicalTrdeg_eq [Algebra K L'] (e : L ≃A[K] L') :
    modifiedTopologicalTrdeg K L = modifiedTopologicalTrdeg K L' :=
  le_antisymm
    (modifiedTopologicalTrdeg_le_of_isInducing (e : L ≃ₐ[K] L').toAlgHom
      e.toHomeomorph.isInducing)
    (modifiedTopologicalTrdeg_le_of_isInducing (e.symm : L' ≃ₐ[K] L).toAlgHom
      e.symm.toHomeomorph.isInducing)

variable {K' : Type u'} [Field K']

/-- Enlarging the base field does not increase the modified topological transcendence degree. -/
theorem modifiedTopologicalTrdeg_le_of_isScalarTower [Algebra K K'] [Algebra K' L]
    [IsScalarTower K K' L] :
    modifiedTopologicalTrdeg K' L ≤ modifiedTopologicalTrdeg K L :=
  le_modifiedTopologicalTrdeg fun E ↦ by
    intros
    let : Algebra K' E := Algebra.compHom E (algebraMap K' L)
    have : IsScalarTower K' L E := .of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower K K' E := .of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply K' L E, ← IsScalarTower.algebraMap_apply K K' L,
        ← IsScalarTower.algebraMap_apply K L E]
    refine (modifiedTopologicalTrdeg_le E).trans
      (topologicalTrdeg_le_of_continuous_of_dense_setOf_isAlgebraic (K' := E) continuous_id ?_)
    refine dense_univ.mono fun y _ ↦ isAlgebraic_algebraMap
      (⟨y, IntermediateField.subset_adjoin K' _ ⟨y, rfl⟩⟩ :
        IntermediateField.adjoin K' (Set.range (algebraMap E E)))

/-- The modified topological transcendence degree does not change when the base field is replaced by
an algebraic extension inside `L`. -/
theorem modifiedTopologicalTrdeg_eq_of_isAlgebraic [Algebra K K'] [Algebra K' L]
    [IsScalarTower K K' L] [Algebra.IsAlgebraic K K'] :
    modifiedTopologicalTrdeg K L = modifiedTopologicalTrdeg K' L := by
  refine le_antisymm (le_modifiedTopologicalTrdeg fun E ↦ ?_)
    modifiedTopologicalTrdeg_le_of_isScalarTower
  intros
  let : Algebra K E := Algebra.compHom E (algebraMap K K')
  have : IsScalarTower K K' E := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower K L E := .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply K K' E, IsScalarTower.algebraMap_apply K K' L,
      ← IsScalarTower.algebraMap_apply K' L E]
  let : TopologicalSpace K' := ⊥
  have : DiscreteTopology K' := ⟨rfl⟩
  calc modifiedTopologicalTrdeg K L ≤ topologicalTrdeg K E := modifiedTopologicalTrdeg_le E
    _ ≤ topologicalTrdeg K K' + topologicalTrdeg K' E :=
      topologicalTrdeg_le_add continuous_of_discreteTopology
    _ = topologicalTrdeg K' E := by rw [topologicalTrdeg_eq_zero_of_isAlgebraic, zero_add]

/-- The modified topological transcendence degree is invariant under compatible isomorphisms
`K ≃ K'` and `L ≃ L'`, the second of which is a homeomorphism. In particular it is invariant under
isomorphisms that rescale the norms by a common positive power. -/
theorem modifiedTopologicalTrdeg_eq_of_ringEquiv [Algebra K' L'] (σ : K ≃+* K') (τ : L ≃+* L')
    (hτ : IsHomeomorph τ) (h : ∀ x, τ (algebraMap K L x) = algebraMap K' L' (σ x)) :
    modifiedTopologicalTrdeg K L = modifiedTopologicalTrdeg K' L' := by
  let : Algebra K K' := σ.toRingHom.toAlgebra
  let : Algebra K L' := Algebra.compHom L' (algebraMap K K')
  have : IsScalarTower K K' L' := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsAlgebraic K K' :=
    ⟨fun y ↦ σ.apply_symm_apply y ▸ isAlgebraic_algebraMap (σ.symm y)⟩
  let e : L ≃A[K] L' :=
    { AlgEquiv.ofCommutes τ h with
      continuous_toFun := hτ.continuous
      continuous_invFun := hτ.isInducing.continuous_iff.mpr <|
        continuous_id.congr fun x ↦ (τ.apply_symm_apply x).symm }
  exact e.modifiedTopologicalTrdeg_eq.trans modifiedTopologicalTrdeg_eq_of_isAlgebraic

end Functoriality

section Zero

/-- A nonarchimedean field has modified topological transcendence degree zero over itself. -/
@[simp]
theorem modifiedTopologicalTrdeg_self (K : Type u) [NormedField K] [IsUltrametricDist K] :
    modifiedTopologicalTrdeg K K = 0 :=
  nonpos_iff_eq_zero.mp <|
    modifiedTopologicalTrdeg_le_topologicalTrdeg.trans_eq (topologicalTrdeg_self K)

/-- Over an algebraically closed field `K`, the modified topological transcendence degree of a
nonarchimedean field `L` vanishes if and only if the image of `K` in `L` is dense. -/
theorem modifiedTopologicalTrdeg_eq_zero_iff_denseRange [IsUltrametricDist L] [IsAlgClosed K] :
    modifiedTopologicalTrdeg K L = 0 ↔ DenseRange (algebraMap K L) := by
  refine ⟨fun h ↦ ?_, fun h ↦ nonpos_iff_eq_zero.mp <|
    modifiedTopologicalTrdeg_le_topologicalTrdeg.trans_eq <|
      topologicalTrdeg_eq_zero_iff_denseRange.mpr h⟩
  obtain ⟨E, _, _, _, _, _, _, _, hE⟩ :=
    modifiedTopologicalTrdeg_le_natCast_iff.mp (h.trans Nat.cast_zero.symm).le
  have hd : DenseRange (algebraMap K E) := topologicalTrdeg_eq_zero_iff_denseRange.mp
    (nonpos_iff_eq_zero.mp (hE.trans_eq Nat.cast_zero))
  -- `K` is dense in `E`, hence in the subspace `L` that contains it.
  rw [DenseRange, (algebraMap_isometry L E).isUniformInducing.isInducing.dense_iff]
  intro x
  rw [← Set.range_comp, ← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
  exact hd _

/-- Over an algebraically closed field `K` whose image in a nonarchimedean field `L` is closed (for
instance, a complete field embedded isometrically), the modified topological transcendence degree
vanishes if and only if the extension is trivial. -/
theorem modifiedTopologicalTrdeg_eq_zero_iff_surjective [IsUltrametricDist L] [IsAlgClosed K]
    (h : IsClosed (Set.range (algebraMap K L))) :
    modifiedTopologicalTrdeg K L = 0 ↔ Function.Surjective (algebraMap K L) := by
  rw [modifiedTopologicalTrdeg_eq_zero_iff_denseRange, DenseRange, h.dense_iff, Set.range_eq_univ]

end Zero

end TauCeti
