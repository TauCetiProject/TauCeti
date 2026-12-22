/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Defs
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Reach
import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.TensorFunctor

/-!
# Reducing the pentagon equations of F-matrices to generators

Let `P` be pre-F-symbols: invertible F-matrices satisfying the triangle, for which the pentagon is
not assumed. If the pentagon equations hold whenever the fourth outer index lies in a set `G` of
labels, then they hold whenever the fourth outer index is reachable from `G`, that is, occurs in a
nonempty word in `G` (`TauCeti.FusionRules.reach`). The same is true for the first outer index. So
the pentagon can be discharged from a small part of the equations when `G` generates. The two
reductions use the inverse laws of the F-matrices but not the triangle, which is assumed only
because it is part of the structure `TauCeti.PreFSymbols`.

The proof works in the model category `TauCeti.FSymbols.Model P`, which has a tensor product and a
natural associator but is not known to be monoidal. The five-object associahedron
(`CategoryTheory.Functor.pentagonAt_tensor_outer_iff_of_pentagonAt`) propagates the pentagon from
`d` and `v` to `d ⊗ v`, and `TauCeti.FSymbols.Model.pentagon_iff` passes to the summands of
`d ⊗ v` and back to the F-matrices. The tensor functor and natural associator are those of
`TauCeti.CategoryTheory.Monoidal.FSymbols.Model.TensorFunctor`.

## Main definitions

* `TauCeti.FSymbols.ofGenerators` and `TauCeti.FSymbols.ofGeneratorsFirst`: F-symbols from
  pre-F-symbols satisfying the pentagons with a generator in the fourth, respectively first, slot.

## Main results

* `TauCeti.PreFSymbols.pentagonAt_of_generators` and
  `TauCeti.PreFSymbols.pentagonAt_of_generators_first`: the two reductions.
* `TauCeti.PreFSymbols.pentagonAt_unit_fourth` and `TauCeti.PreFSymbols.pentagonAt_unit_first`: the
  pentagons with the unit in the fourth, respectively first, slot hold when the F-matrices with the
  unit in the third, respectively first, slot are identity matrices. They are needed only when the
  unit is not reachable from the generators.

## References

* J. D. Stasheff, *Homotopy associativity of H-spaces I*, Trans. Amer. Math. Soc. 108 (1963),
  275–292, for the associahedron.
* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.1, eq. (177) and Fig. 17a, for the pentagon equation of F-matrices.
-/

public section

noncomputable section

open CategoryTheory

open scoped MonoidalCategory

namespace TauCeti

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommSemiring R]
  {N : FusionRules ι}

namespace FSymbols.Model

variable {P : PreFSymbols R N}

/-- A grade of `simple a` with a basis vector is `a`. -/
private theorem eq_of_nonempty_simple_basis {a b : ι} (h : Nonempty ((simple P a).basis b)) :
    b = a :=
  h.elim eq_of_simple_basis

/-- A label occurring in the product of two labels is a grade of the tensor product of the two
simple objects. -/
private theorem nonempty_simple_tensor_simple_basis {a b c : ι} (h : N.N a b c ≠ 0) :
    Nonempty ((simple P a ⊗ simple P b).basis c) :=
  ⟨⟨a, b, default, default, ⟨0, Nat.pos_of_ne_zero h⟩⟩⟩

end FSymbols.Model

namespace PreFSymbols

open FSymbols.Model

variable (P : PreFSymbols R N)

/-- **Fourth-slot reduction of the pentagon.** If the pentagon equations of the F-matrices hold
whenever the fourth outer index lies in `G`, then they hold whenever it is reachable from `G`. -/
theorem pentagonAt_of_generators (G : Set ι)
    (h : ∀ a b c e, ∀ v ∈ G, P.PentagonAt a b c v e) {D : ι} (hD : D ∈ N.reach G) :
    ∀ A B C E, P.PentagonAt A B C D E := by
  induction hD using FusionRules.reach_induction with
  | of_mem v hv => exact fun A B C E ↦ h A B C E v hv
  | step d v e _ ih hv he =>
    intro A B C
    -- Every pentagon whose fourth object is the generator `v` holds in the model.
    have hv' (W X Y : FSymbols.Model P) :
        (tensorFunctor P).PentagonAt (associatorNatIso P) W X Y (simple P v) :=
      (pentagonAt_tensorFunctor_iff ..).mpr fun a b c _ _ _ _ hv₀ E ↦ by
        rw [eq_of_nonempty_simple_basis hv₀]
        exact h a b c E v hv
    have key := ((tensorFunctor P).pentagonAt_tensor_outer_iff_of_pentagonAt (associatorNatIso P)
      (simple P A) (simple P B) (simple P C) (simple P d) (simple P v)
      ((pentagonAt_tensorFunctor_simple_iff ..).mpr (ih A B C))
      (hv' _ _ _) (hv' _ _ _) (hv' _ _ _)).mp (hv' _ _ _)
    exact (pentagonAt_tensorFunctor_iff ..).mp key A B C e ⟨default⟩ ⟨default⟩ ⟨default⟩
      (nonempty_simple_tensor_simple_basis he)

/-- **First-slot reduction of the pentagon.** If the pentagon equations of the F-matrices hold
whenever the first outer index lies in `G`, then they hold whenever it is reachable from `G`. -/
theorem pentagonAt_of_generators_first (G : Set ι)
    (h : ∀ b c d e, ∀ v ∈ G, P.PentagonAt v b c d e) {A : ι} (hA : A ∈ N.reach G) :
    ∀ B C D E, P.PentagonAt A B C D E := by
  induction hA using FusionRules.reach_induction with
  | of_mem v hv => exact fun B C D E ↦ h B C D E v hv
  | step a v e _ ih hv he =>
    intro B C D
    -- Every pentagon whose first object is `a` holds in the model.
    have ha (X Y Z : FSymbols.Model P) :
        (tensorFunctor P).PentagonAt (associatorNatIso P) (simple P a) X Y Z :=
      (pentagonAt_tensorFunctor_iff ..).mpr fun _ b c d ha₀ _ _ _ E ↦ by
        rw [eq_of_nonempty_simple_basis ha₀]
        exact ih b c d E
    have key := ((tensorFunctor P).pentagonAt_tensor_outer_iff_of_pentagonAt (associatorNatIso P)
      (simple P a) (simple P v) (simple P B) (simple P C) (simple P D)
      (ha _ _ _)
      ((pentagonAt_tensorFunctor_simple_iff ..).mpr fun E ↦ h B C D E v hv)
      (ha _ _ _) (ha _ _ _)).mpr (ha _ _ _)
    exact (pentagonAt_tensorFunctor_iff ..).mp key e B C D
      (nonempty_simple_tensor_simple_basis he) ⟨default⟩ ⟨default⟩ ⟨default⟩

/-- If the F-matrices with the unit in the third slot are identity matrices, for the canonical
identification of their rows and columns, then the pentagon equations with the unit in the fourth
slot hold. -/
theorem pentagonAt_unit_fourth
    (h : ∀ (a b d : ι) (i l : Fin (N.N a b d)),
      P.F a b N.unit d ⟨d, i, N.unitRight d⟩ ⟨b, N.unitRight b, l⟩ = if i = l then 1 else 0)
    (A B C E : ι) : P.PentagonAt A B C N.unit E := by
  rw [pentagonAt_iff]
  intro p q r s i₁ i₂ i₃ k m n
  obtain rfl := N.eq_of_unit_right i₃
  obtain rfl := N.eq_of_unit_right k
  rw [Subsingleton.elim i₃ (N.unitRight _), Subsingleton.elim k (N.unitRight _)]
  rw [Fintype.sum_eq_single s fun t ht ↦ Fintype.sum_eq_zero _ fun _ ↦ Fintype.sum_eq_zero _
    fun _ ↦ Fintype.sum_eq_zero _ fun z ↦ absurd (N.eq_of_unit_right z) ht]
  have hd (a : ι) : (default : Fin (N.N a N.unit a)) = N.unitRight a := Subsingleton.elim _ _
  simp [hd, h]

/-- If the F-matrices with the unit in the first slot are identity matrices, for the canonical
identification of their rows and columns, then the pentagon equations with the unit in the first
slot hold. -/
theorem pentagonAt_unit_first
    (h : ∀ (b c d : ι) (j k : Fin (N.N b c d)),
      P.F N.unit b c d ⟨b, N.unitLeft b, j⟩ ⟨d, k, N.unitLeft d⟩ = if j = k then 1 else 0)
    (B C D E : ι) : P.PentagonAt N.unit B C D E := by
  rw [pentagonAt_iff]
  intro p q r s i₁ i₂ i₃ k m n
  obtain rfl := N.eq_of_unit_left i₁
  obtain rfl := N.eq_of_unit_left n
  rw [Subsingleton.elim i₁ (N.unitLeft _), Subsingleton.elim n (N.unitLeft _)]
  rw [Fintype.sum_eq_single q fun t ht ↦ Fintype.sum_eq_zero _ fun _ ↦ Fintype.sum_eq_zero _
    fun y ↦ absurd (N.eq_of_unit_left y) ht]
  have hd (a : ι) : (default : Fin (N.N N.unit a a)) = N.unitLeft a := Subsingleton.elim _ _
  simp [hd, h]

end PreFSymbols

namespace FSymbols

/-- F-symbols from pre-F-symbols whose pentagon equations hold when the fourth outer index lies in a
set `G` of labels from which every label other than the unit is reachable. If the unit is not
reachable, the F-matrices with the unit in the third slot must be identity matrices. -/
def ofGenerators (P : PreFSymbols R N) (G : Set ι) (hG : ∀ d, d ≠ N.unit → d ∈ N.reach G)
    (h : ∀ a b c e, ∀ v ∈ G, P.PentagonAt a b c v e)
    (hu : N.unit ∉ N.reach G → ∀ (a b d : ι) (i l : Fin (N.N a b d)),
      P.F a b N.unit d ⟨d, i, N.unitRight d⟩ ⟨b, N.unitRight b, l⟩ = if i = l then 1 else 0) :
    FSymbols R N where
  toPreFSymbols := P
  pentagon A B C D E := by
    by_cases hD : D ∈ N.reach G
    · exact P.pentagonAt_of_generators G h hD A B C E
    · obtain rfl : D = N.unit := by_contra fun hne ↦ hD (hG D hne)
      exact P.pentagonAt_unit_fourth (hu hD) A B C E

@[simp]
theorem ofGenerators_toPreFSymbols (P : PreFSymbols R N) (G : Set ι) (hG h hu) :
    (ofGenerators P G hG h hu).toPreFSymbols = P := by
  rw [ofGenerators]

/-- F-symbols from pre-F-symbols whose pentagon equations hold when the first outer index lies in a
set `G` of labels from which every label other than the unit is reachable. If the unit is not
reachable, the F-matrices with the unit in the first slot must be identity matrices. -/
def ofGeneratorsFirst (P : PreFSymbols R N) (G : Set ι) (hG : ∀ d, d ≠ N.unit → d ∈ N.reach G)
    (h : ∀ b c d e, ∀ v ∈ G, P.PentagonAt v b c d e)
    (hu : N.unit ∉ N.reach G → ∀ (b c d : ι) (j k : Fin (N.N b c d)),
      P.F N.unit b c d ⟨b, N.unitLeft b, j⟩ ⟨d, k, N.unitLeft d⟩ = if j = k then 1 else 0) :
    FSymbols R N where
  toPreFSymbols := P
  pentagon A B C D E := by
    by_cases hA : A ∈ N.reach G
    · exact P.pentagonAt_of_generators_first G h hA B C D E
    · obtain rfl : A = N.unit := by_contra fun hne ↦ hA (hG A hne)
      exact P.pentagonAt_unit_first (hu hA) B C D E

@[simp]
theorem ofGeneratorsFirst_toPreFSymbols (P : PreFSymbols R N) (G : Set ι) (hG h hu) :
    (ofGeneratorsFirst P G hG h hu).toPreFSymbols = P := by
  rw [ofGeneratorsFirst]

end FSymbols

end TauCeti
