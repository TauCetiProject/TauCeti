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

/-!
# The modified topological transcendence degree

For an extension `K → L` of nonarchimedean normed fields, the *modified topological
transcendence degree* is the least value of `TauCeti.topologicalTrdeg K E` over the complete
algebraically closed nonarchimedean fields `E` extending `L`.

The infimum in the definition runs over the fields `E` in the universe of `L`. This does not
restrict the value: an extension `E` in any universe over which `K` has finite topological
transcendence degree is isomorphic to a field in the universe of `L`
(`TauCeti.modifiedTopologicalTrdeg_le`).

## Main declarations

* `TauCeti.modifiedTopologicalTrdeg`
* `TauCeti.modifiedTopologicalTrdeg_le`: every extension `E`, in any universe, bounds it.
* `TauCeti.le_modifiedTopologicalTrdeg`: the lower bound given by the definition.
* `TauCeti.modifiedTopologicalTrdeg_mono`, `TauCeti.modifiedTopologicalTrdeg_congr`:
  monotonicity along isometric embeddings and invariance under isometric isomorphisms.

## References

* P. Scholze, *Étale cohomology of diamonds*, Section 21.
-/

public section

open Filter Topology Polynomial

namespace TauCeti

universe u v w

section Small

variable (K : Type u) {E : Type w} [Field K] [NormedField E] [Algebra K E]

/-- A normed field over which a field small in the universe `v` has finite topological
transcendence degree is itself small in the universe `v`: it consists of limits of sequences
of elements algebraic over finitely many generators. -/
private theorem small_of_topologicalTrdeg_lt_top [Small.{v} K]
    (h : topologicalTrdeg K E < ⊤) : Small.{v} E := by
  obtain ⟨A, hA, htr⟩ := topologicalTrdeg_lt_top_iff.mp h
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K A
  have : Finite s := Cardinal.mk_lt_aleph0_iff.mp (hs.1.cardinalMk_le_trdeg.trans_lt htr)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin s
  let f : MvPolynomial (Fin n) K →ₐ[K] A := MvPolynomial.aeval fun i ↦ (e.symm i : A)
  have hf : f.range = Algebra.adjoin K (Set.range ((↑) : s → A)) := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact congrArg _ (e.symm.surjective.range_comp ((↑) : s → A))
  have : Small.{v} (MvPolynomial (Fin n) K) :=
    small_of_injective (β := (Fin n →₀ ℕ) → K) (f := fun p m ↦ p.coeff m)
      fun p q hpq ↦ MvPolynomial.ext p q (congrFun hpq)
  have : Small.{v} (Algebra.adjoin K (Set.range ((↑) : s → A))) := by
    rw [← hf]
    exact small_of_surjective f.rangeRestrict_surjective
  set R := Algebra.adjoin K (Set.range ((↑) : s → A))
  have : Algebra.IsAlgebraic R A := hs.isAlgebraic
  have : Small.{v} R[X] := small_of_injective (β := ℕ → R) (f := fun p m ↦ p.coeff m)
    fun p q h ↦ AddMonoidAlgebra.coeff_injective <| DFunLike.ext _ _ fun m ↦ congrFun h m
  have (p : R[X]) : Finite {a : A // a ∈ p.aroots A} := (Multiset.finite_toSet _).to_subtype
  have hroot (a : A) : ∃ p : R[X], a ∈ p.aroots A := by
    obtain ⟨p, hp, hpa⟩ := Algebra.IsAlgebraic.isAlgebraic (R := R) a
    exact ⟨p, mem_aroots'.mpr
      ⟨(Polynomial.map_ne_zero_iff Subtype.val_injective).mpr hp, hpa⟩⟩
  choose p hp using hroot
  have : Small.{v} A :=
    small_of_injective (β := Σ p : R[X], {a : A // a ∈ p.aroots A})
      (f := fun a ↦ ⟨p a, a, hp a⟩) fun a b hab ↦ congrArg (fun x ↦ (x.2 : A)) hab
  have hlim (x : E) : ∃ a : ℕ → A, Tendsto (fun m ↦ (a m : E)) atTop (𝓝 x) := by
    obtain ⟨b, hb, hbx⟩ := mem_closure_iff_seq_limit.mp (hA x)
    exact ⟨fun m ↦ ⟨b m, hb m⟩, hbx⟩
  choose a ha using hlim
  exact small_of_injective (f := a) fun x y hxy ↦ tendsto_nhds_unique (ha x) (hxy ▸ ha y)

end Small

variable (K : Type u) (L : Type v) [NormedField K] [NormedField L] [NormedAlgebra K L]

/-- The **modified topological transcendence degree** of `L` over `K`: the least topological
transcendence degree over `K` of a complete algebraically closed nonarchimedean field extending
`L`. See `TauCeti.modifiedTopologicalTrdeg_le` for extensions in other universes. -/
noncomputable def modifiedTopologicalTrdeg : ℕ∞ :=
  ⨅ (E : Type v) (_ : NormedField E) (_ : IsUltrametricDist E) (_ : CompleteSpace E)
    (_ : IsAlgClosed E) (_ : NormedAlgebra K E) (_ : NormedAlgebra L E)
    (_ : IsScalarTower K L E), topologicalTrdeg K E

variable {K L}

/-- A lower bound for the topological transcendence degrees of all extensions of `L` in its
universe is a lower bound for the modified degree. -/
theorem le_modifiedTopologicalTrdeg {n : ℕ∞}
    (h : ∀ (E : Type v) [NormedField E] [IsUltrametricDist E] [CompleteSpace E] [IsAlgClosed E]
      [NormedAlgebra K E] [NormedAlgebra L E] [IsScalarTower K L E], n ≤ topologicalTrdeg K E) :
    n ≤ modifiedTopologicalTrdeg K L :=
  le_iInf fun E ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦
    le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ h E

/-- Every complete algebraically closed nonarchimedean field `E` extending `L`, **in any
universe**, bounds the modified topological transcendence degree. -/
theorem modifiedTopologicalTrdeg_le (E : Type w) [NormedField E] [IsUltrametricDist E]
    [CompleteSpace E] [IsAlgClosed E] [NormedAlgebra K E] [NormedAlgebra L E]
    [IsScalarTower K L E] : modifiedTopologicalTrdeg K L ≤ topologicalTrdeg K E := by
  rcases eq_top_or_lt_top (topologicalTrdeg K E) with htop | hfin
  · exact htop ▸ le_top
  have : Small.{v} K := small_of_injective (algebraMap K L).injective
  have : Small.{v} E := small_of_topologicalTrdeg_lt_top K hfin
  -- Transport all structure of `E` to its model in the universe of `L`.
  let e := Shrink.ringEquiv.{v} E
  let : NormedField (Shrink.{v} E) := NormedField.induced (Shrink.{v} E) E e e.injective
  have he : Isometry e := Isometry.of_dist_eq fun _ _ ↦ rfl
  have : CompleteSpace (Shrink.{v} E) := (IsometryEquiv.mk e.toEquiv he).completeSpace
  have : IsUltrametricDist (Shrink.{v} E) := ⟨fun x y z ↦ dist_triangle_max (e x) (e y) (e z)⟩
  have : IsAlgClosed (Shrink.{v} E) := IsAlgClosed.of_exists_root _ fun p _ hp ↦ by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (p.map e.toRingHom)
      ((degree_map p _).trans_ne (degree_pos_of_irreducible hp).ne')
    refine ⟨e.symm x, e.injective ?_⟩
    rw [map_zero]
    change e.toRingHom (p.eval (e.symm x)) = 0
    rw [← eval_map_apply]
    simpa using hx
  let eK := Shrink.algEquiv.{v} K E
  let eL := Shrink.algEquiv.{v} L E
  let : NormedAlgebra K (Shrink.{v} E) :=
    ⟨fun r x ↦ (congrArg norm (map_smul eK r x)).trans_le (norm_smul_le r (eK x))⟩
  let : NormedAlgebra L (Shrink.{v} E) :=
    ⟨fun r x ↦ (congrArg norm (map_smul eL r x)).trans_le (norm_smul_le r (eL x))⟩
  have : IsScalarTower K L (Shrink.{v} E) := .of_algebraMap_eq fun x ↦ eL.injective <| by
    rw [eL.commutes, ← IsScalarTower.algebraMap_apply K L E, ← eK.commutes x]
    rfl
  have heq : topologicalTrdeg K (Shrink.{v} E) = topologicalTrdeg K E :=
    ContinuousAlgEquiv.topologicalTrdeg_eq
      { eK with
        continuous_toFun := he.continuous
        continuous_invFun := (IsometryEquiv.mk e.toEquiv he).symm.continuous }
  rw [← heq]
  refine (iInf_le _ (Shrink.{v} E)).trans ?_
  refine (iInf_le _ (inferInstanceAs (NormedField (Shrink.{v} E)))).trans ?_
  refine (iInf_le _ (inferInstanceAs (IsUltrametricDist (Shrink.{v} E)))).trans ?_
  refine (iInf_le _ (inferInstanceAs (CompleteSpace (Shrink.{v} E)))).trans ?_
  refine (iInf_le _ (inferInstanceAs (IsAlgClosed (Shrink.{v} E)))).trans ?_
  refine (iInf_le _ (inferInstanceAs (NormedAlgebra K (Shrink.{v} E)))).trans ?_
  refine (iInf_le _ (inferInstanceAs (NormedAlgebra L (Shrink.{v} E)))).trans ?_
  exact iInf_le _ (inferInstanceAs (IsScalarTower K L (Shrink.{v} E)))

/-- On a complete algebraically closed nonarchimedean field `L` the modified degree is at most
the topological transcendence degree. -/
theorem modifiedTopologicalTrdeg_le_topologicalTrdeg [IsUltrametricDist L] [CompleteSpace L]
    [IsAlgClosed L] : modifiedTopologicalTrdeg K L ≤ topologicalTrdeg K L :=
  modifiedTopologicalTrdeg_le L

/-- The modified topological transcendence degree is monotone along isometric embeddings of
fields over `K`, also between fields in different universes. -/
theorem modifiedTopologicalTrdeg_mono {L' : Type w} [NormedField L'] [NormedAlgebra K L']
    (f : L →ₐ[K] L') (hf : Isometry f) :
    modifiedTopologicalTrdeg K L ≤ modifiedTopologicalTrdeg K L' :=
  le_modifiedTopologicalTrdeg fun E ↦ by
    intros
    let : Algebra L E := ((algebraMap L' E).comp f.toRingHom).toAlgebra
    let : NormedAlgebra L E := ⟨fun r x ↦ by
      rw [Algebra.smul_def]
      change ‖algebraMap L' E (f r) * x‖ ≤ ‖r‖ * ‖x‖
      rw [norm_mul, norm_algebraMap', (AddMonoidHomClass.isometry_iff_norm f).mp hf r]⟩
    have : IsScalarTower K L E := .of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply K L' E, ← f.commutes x]
      rfl
    exact modifiedTopologicalTrdeg_le E

/-- The modified topological transcendence degree is invariant under isometric isomorphisms
over `K`. -/
theorem modifiedTopologicalTrdeg_congr {L' : Type w} [NormedField L'] [NormedAlgebra K L']
    (e : L ≃ₐ[K] L') (he : Isometry e) :
    modifiedTopologicalTrdeg K L = modifiedTopologicalTrdeg K L' :=
  le_antisymm (modifiedTopologicalTrdeg_mono e.toAlgHom he)
    (modifiedTopologicalTrdeg_mono e.symm.toAlgHom (he.right_inv e.right_inv))

end TauCeti
