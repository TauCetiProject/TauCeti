/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Defs
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Reach
import TauCeti.CategoryTheory.Monoidal.Braided.HexagonTensor
import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Braiding.Unit

/-!
# Reducing the hexagon equations of R-matrices to generators

Let `X` be pre-R-symbols for F-symbols `P`: invertible R-matrices, for which no hexagon is assumed.
If the forward hexagon equations hold whenever the third outer index lies in a set `G` of labels,
then they hold whenever the third outer index is reachable from `G`, that is, occurs in a nonempty
word in `G` (`TauCeti.FusionRules.reach`). The same holds for the second outer index, and for the
reverse hexagon in the first and in the second outer index.

The proof works in the model category of `P`, which is monoidal, with the natural isomorphism built
from `X` (`TauCeti.PreRSymbols.braiding`). The lemmas on hexagons at tensor products propagate a
hexagon from `d` and `v` to `d ⊗ v`, and `TauCeti.PreRSymbols.braiding_hexagon_forward_iff` and
`TauCeti.PreRSymbols.braiding_hexagon_reverse_iff` pass to the summands of `d ⊗ v` and back to the
R-matrices.

## Main definitions

* `TauCeti.RSymbols.ofGenerators`: R-symbols from pre-R-symbols satisfying the forward hexagons with
  a generator in the third slot and the reverse hexagons with a generator in the first slot.
* `TauCeti.RSymbols.ofGeneratorsSecond`: the same with a generator in the second slot of both
  hexagons.

## Main results

* `TauCeti.PreRSymbols.hexagonForwardAt_of_generators` and
  `TauCeti.PreRSymbols.hexagonForwardAt_of_generators_second`.
* `TauCeti.PreRSymbols.hexagonReverseAt_of_generators` and
  `TauCeti.PreRSymbols.hexagonReverseAt_of_generators_second`.
* `TauCeti.PreRSymbols.hexagonForwardAt_unit`, `TauCeti.PreRSymbols.hexagonReverseAt_unit` and their
  variants for the second slot: the equations at the unit, if `R^{au}_a = 1` or `R^{ua}_a = 1`.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.3, eq. (207) and Fig. 20, for the hexagon equations of R-matrices.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.PreRSymbols

open FSymbols FSymbols.Model

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {K : Type v} [CommSemiring K]
  {N : FusionRules ι} {P : FSymbols K N} (X : PreRSymbols P)

/-- The forward hexagon in the model, for the isomorphism given by `X`. -/
private abbrev HexF (U V W : Model P.toPreFSymbols) : Prop :=
  (α_ U V W).hom ≫ (X.braiding U (V ⊗ W)).hom ≫ (α_ V W U).hom =
    ((X.braiding U V).hom ▷ W) ≫ (α_ V U W).hom ≫ (V ◁ (X.braiding U W).hom)

/-- The reverse hexagon in the model, for the isomorphism given by `X`. -/
private abbrev HexR (U V W : Model P.toPreFSymbols) : Prop :=
  (α_ U V W).inv ≫ (X.braiding (U ⊗ V) W).hom ≫ (α_ W U V).inv =
    (U ◁ (X.braiding V W).hom) ≫ (α_ U W V).inv ≫ ((X.braiding U W).hom ▷ V)

variable {X}

private theorem hexF_tensor_iff {U A B D : Model P.toPreFSymbols} (hAB : X.HexF U A B)
    (hBD : X.HexF U B D) : X.HexF U (A ⊗ B) D ↔ X.HexF U A (B ⊗ D) :=
  hexagon_forward_tensor_iff (fun Y ↦ (X.braiding U Y).hom)
    (X.braiding_naturality_right U) hAB hBD

private theorem hexR_tensor_iff {W A B D : Model P.toPreFSymbols} (hAB : X.HexR A B W)
    (hBD : X.HexR B D W) : X.HexR (A ⊗ B) D W ↔ X.HexR A (B ⊗ D) W :=
  hexagon_reverse_tensor_iff (fun Y ↦ (X.braiding Y W).hom)
    (X.braiding_naturality_left · W) hAB hBD

-- The tensor unit of the model unfolds to the simple object at the unit label.
private theorem nonempty_tensorUnit_basis :
    Nonempty ((𝟙_ (Model P.toPreFSymbols)).basis N.unit) :=
  ⟨(default : (simple P.toPreFSymbols N.unit).basis N.unit)⟩

variable (X)

/-- **Forward hexagon, third slot.** If the forward hexagon equations hold whenever the third outer
index lies in `G`, then they hold whenever it is reachable from `G`. -/
theorem hexagonForwardAt_of_generators (G : Set ι)
    (h : ∀ a b, ∀ v ∈ G, X.HexagonForwardAt a b v) {c : ι} (hc : c ∈ N.reach G) :
    ∀ a b, X.HexagonForwardAt a b c := by
  induction hc using FusionRules.reach_induction with
  | of_mem v hv => exact fun a b ↦ h a b v hv
  | step d v e _ ih hv he =>
    intro a b
    have hv' (U V : Model P.toPreFSymbols) : X.HexF U V (simple _ v) :=
      (X.braiding_hexagon_forward_iff ..).mpr fun a b c _ _ hc ↦
        hc.elim eq_of_simple_basis ▸ h a b v hv
    have hd : X.HexF (simple _ a) (simple _ b) (simple _ d) :=
      (X.braiding_hexagon_forward_iff ..).mpr fun a b c _ _ hc ↦ hc.elim eq_of_simple_basis ▸ ih a b
    exact (X.braiding_hexagon_forward_iff ..).mp ((hexF_tensor_iff hd (hv' _ _)).mp (hv' _ _))
      a b e ⟨default⟩ ⟨default⟩ ⟨simpleTensorIndexEquiv _ _ _ ⟨0, Nat.pos_of_ne_zero he⟩⟩

/-- **Forward hexagon, second slot.** If the forward hexagon equations hold whenever the second
outer index lies in `G`, then they hold whenever it is reachable from `G`. -/
theorem hexagonForwardAt_of_generators_second (G : Set ι)
    (h : ∀ a c, ∀ v ∈ G, X.HexagonForwardAt a v c) {b : ι} (hb : b ∈ N.reach G) :
    ∀ a c, X.HexagonForwardAt a b c := by
  induction hb using FusionRules.reach_induction with
  | of_mem v hv => exact fun a c ↦ h a c v hv
  | step d v e _ ih hv he =>
    intro a c
    have hd (U W : Model P.toPreFSymbols) : X.HexF U (simple _ d) W :=
      (X.braiding_hexagon_forward_iff ..).mpr fun a b c _ hb _ ↦ hb.elim eq_of_simple_basis ▸ ih a c
    have hv' : X.HexF (simple _ a) (simple _ v) (simple _ c) :=
      (X.braiding_hexagon_forward_iff ..).mpr fun a b c _ hb _ ↦
        hb.elim eq_of_simple_basis ▸ h a c v hv
    exact (X.braiding_hexagon_forward_iff ..).mp ((hexF_tensor_iff (hd _ _) hv').mpr (hd _ _))
      a e c ⟨default⟩ ⟨simpleTensorIndexEquiv _ _ _ ⟨0, Nat.pos_of_ne_zero he⟩⟩ ⟨default⟩

/-- **Reverse hexagon, first slot.** If the reverse hexagon equations hold whenever the first outer
index lies in `G`, then they hold whenever it is reachable from `G`. -/
theorem hexagonReverseAt_of_generators (G : Set ι)
    (h : ∀ b c, ∀ v ∈ G, X.HexagonReverseAt v b c) {a : ι} (ha : a ∈ N.reach G) :
    ∀ b c, X.HexagonReverseAt a b c := by
  induction ha using FusionRules.reach_induction with
  | of_mem v hv => exact fun b c ↦ h b c v hv
  | step d v e _ ih hv he =>
    intro b c
    have hd (V W : Model P.toPreFSymbols) : X.HexR (simple _ d) V W :=
      (X.braiding_hexagon_reverse_iff ..).mpr fun a b c ha _ _ ↦ ha.elim eq_of_simple_basis ▸ ih b c
    have hv' : X.HexR (simple _ v) (simple _ b) (simple _ c) :=
      (X.braiding_hexagon_reverse_iff ..).mpr fun a b c ha _ _ ↦
        ha.elim eq_of_simple_basis ▸ h b c v hv
    exact (X.braiding_hexagon_reverse_iff ..).mp ((hexR_tensor_iff (hd _ _) hv').mpr (hd _ _))
      e b c ⟨simpleTensorIndexEquiv _ _ _ ⟨0, Nat.pos_of_ne_zero he⟩⟩ ⟨default⟩ ⟨default⟩

/-- **Reverse hexagon, second slot.** If the reverse hexagon equations hold whenever the second
outer index lies in `G`, then they hold whenever it is reachable from `G`. -/
theorem hexagonReverseAt_of_generators_second (G : Set ι)
    (h : ∀ a c, ∀ v ∈ G, X.HexagonReverseAt a v c) {b : ι} (hb : b ∈ N.reach G) :
    ∀ a c, X.HexagonReverseAt a b c := by
  induction hb using FusionRules.reach_induction with
  | of_mem v hv => exact fun a c ↦ h a c v hv
  | step d v e _ ih hv he =>
    intro a c
    have hv' (U W : Model P.toPreFSymbols) : X.HexR U (simple _ v) W :=
      (X.braiding_hexagon_reverse_iff ..).mpr fun a b c _ hb _ ↦
        hb.elim eq_of_simple_basis ▸ h a c v hv
    have hd : X.HexR (simple _ a) (simple _ d) (simple _ c) :=
      (X.braiding_hexagon_reverse_iff ..).mpr fun a b c _ hb _ ↦ hb.elim eq_of_simple_basis ▸ ih a c
    exact (X.braiding_hexagon_reverse_iff ..).mp ((hexR_tensor_iff hd (hv' _ _)).mp (hv' _ _))
      a e c ⟨default⟩ ⟨simpleTensorIndexEquiv _ _ _ ⟨0, Nat.pos_of_ne_zero he⟩⟩ ⟨default⟩

/-- If `R^{au}_a = 1`, then the forward hexagon equations with the unit in the third slot hold. -/
theorem hexagonForwardAt_unit (a b : ι)
    (h : X.R a N.unit a (N.unitRight a) (N.unitLeft a) = 1) : X.HexagonForwardAt a b N.unit := by
  refine (X.braiding_hexagon_forward_iff (simple _ a) (simple _ b) (𝟙_ _)).mp ?_ a b N.unit
    ⟨default⟩ ⟨default⟩ nonempty_tensorUnit_basis
  refine hexagon_forward_tensorUnit_right (fun Y ↦ (X.braiding (simple _ a) Y).hom)
    (X.braiding_naturality_right _)
    ((X.braiding_tensorUnit_right_iff _).mpr fun a' ha ↦ ?_) (simple _ b)
  obtain rfl := ha.elim eq_of_simple_basis
  exact h

/-- If `R^{au}_a = 1`, then the forward hexagon equations with the unit in the second slot hold. -/
theorem hexagonForwardAt_unit_second (a c : ι)
    (h : X.R a N.unit a (N.unitRight a) (N.unitLeft a) = 1) : X.HexagonForwardAt a N.unit c := by
  refine (X.braiding_hexagon_forward_iff (simple _ a) (𝟙_ _) (simple _ c)).mp ?_ a N.unit c
    ⟨default⟩ nonempty_tensorUnit_basis ⟨default⟩
  refine hexagon_forward_tensorUnit_left (fun Y ↦ (X.braiding (simple _ a) Y).hom)
    (X.braiding_naturality_right _)
    ((X.braiding_tensorUnit_right_iff _).mpr fun a' ha ↦ ?_) (simple _ c)
  obtain rfl := ha.elim eq_of_simple_basis
  exact h

/-- If `R^{uc}_c = 1`, then the reverse hexagon equations with the unit in the first slot hold. -/
theorem hexagonReverseAt_unit (b c : ι)
    (h : X.R N.unit c c (N.unitLeft c) (N.unitRight c) = 1) : X.HexagonReverseAt N.unit b c := by
  refine (X.braiding_hexagon_reverse_iff (𝟙_ _) (simple _ b) (simple _ c)).mp ?_ N.unit b c
    nonempty_tensorUnit_basis ⟨default⟩ ⟨default⟩
  refine hexagon_reverse_tensorUnit_left (fun Y ↦ (X.braiding Y (simple _ c)).hom)
    (X.braiding_naturality_left · _)
    ((X.braiding_tensorUnit_left_iff _).mpr fun a' ha ↦ ?_) (simple _ b)
  obtain rfl := ha.elim eq_of_simple_basis
  exact h

/-- If `R^{uc}_c = 1`, then the reverse hexagon equations with the unit in the second slot hold. -/
theorem hexagonReverseAt_unit_second (a c : ι)
    (h : X.R N.unit c c (N.unitLeft c) (N.unitRight c) = 1) : X.HexagonReverseAt a N.unit c := by
  refine (X.braiding_hexagon_reverse_iff (simple _ a) (𝟙_ _) (simple _ c)).mp ?_ a N.unit c
    ⟨default⟩ nonempty_tensorUnit_basis ⟨default⟩
  refine hexagon_reverse_tensorUnit_right (fun Y ↦ (X.braiding Y (simple _ c)).hom)
    (X.braiding_naturality_left · _)
    ((X.braiding_tensorUnit_left_iff _).mpr fun a' ha ↦ ?_) (simple _ a)
  obtain rfl := ha.elim eq_of_simple_basis
  exact h

end TauCeti.PreRSymbols

namespace TauCeti.RSymbols

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {K : Type v} [CommSemiring K]
  {N : FusionRules ι} {P : FSymbols K N}

/-- R-symbols from pre-R-symbols for which the forward hexagon equations hold when the third outer
index lies in `G` and the reverse ones when the first outer index does, where every label other than
the unit is reachable from `G`. If the unit is not reachable, the entries `R^{au}_a` and `R^{ua}_a`
must be `1`. -/
def ofGenerators (X : PreRSymbols P) (G : Set ι) (hG : ∀ c, c ≠ N.unit → c ∈ N.reach G)
    (hf : ∀ a b, ∀ v ∈ G, X.HexagonForwardAt a b v)
    (hr : ∀ b c, ∀ v ∈ G, X.HexagonReverseAt v b c)
    (hu : N.unit ∉ N.reach G → ∀ a, X.R a N.unit a (N.unitRight a) (N.unitLeft a) = 1 ∧
      X.R N.unit a a (N.unitLeft a) (N.unitRight a) = 1) : RSymbols P where
  toPreRSymbols := X
  hexagon_forward a b c := by
    by_cases hc : c ∈ N.reach G
    · exact X.hexagonForwardAt_of_generators G hf hc a b
    · obtain rfl : c = N.unit := by_contra fun hne ↦ hc (hG c hne)
      exact X.hexagonForwardAt_unit a b (hu hc a).1
  hexagon_reverse a b c := by
    by_cases ha : a ∈ N.reach G
    · exact X.hexagonReverseAt_of_generators G hr ha b c
    · obtain rfl : a = N.unit := by_contra fun hne ↦ ha (hG a hne)
      exact X.hexagonReverseAt_unit b c (hu ha c).2

@[simp]
theorem ofGenerators_toPreRSymbols (X : PreRSymbols P) (G : Set ι)
    (hG : ∀ c, c ≠ N.unit → c ∈ N.reach G) (hf : ∀ a b, ∀ v ∈ G, X.HexagonForwardAt a b v)
    (hr : ∀ b c, ∀ v ∈ G, X.HexagonReverseAt v b c)
    (hu : N.unit ∉ N.reach G → ∀ a, X.R a N.unit a (N.unitRight a) (N.unitLeft a) = 1 ∧
      X.R N.unit a a (N.unitLeft a) (N.unitRight a) = 1) :
    (ofGenerators X G hG hf hr hu).toPreRSymbols = X := (rfl)

/-- R-symbols from pre-R-symbols for which both hexagon equations hold when the second outer index
lies in `G`, where every label other than the unit is reachable from `G`. If the unit is not
reachable, the entries `R^{au}_a` and `R^{ua}_a` must be `1`. -/
def ofGeneratorsSecond (X : PreRSymbols P) (G : Set ι) (hG : ∀ c, c ≠ N.unit → c ∈ N.reach G)
    (hf : ∀ a c, ∀ v ∈ G, X.HexagonForwardAt a v c)
    (hr : ∀ a c, ∀ v ∈ G, X.HexagonReverseAt a v c)
    (hu : N.unit ∉ N.reach G → ∀ a, X.R a N.unit a (N.unitRight a) (N.unitLeft a) = 1 ∧
      X.R N.unit a a (N.unitLeft a) (N.unitRight a) = 1) : RSymbols P where
  toPreRSymbols := X
  hexagon_forward a b c := by
    by_cases hb : b ∈ N.reach G
    · exact X.hexagonForwardAt_of_generators_second G hf hb a c
    · obtain rfl : b = N.unit := by_contra fun hne ↦ hb (hG b hne)
      exact X.hexagonForwardAt_unit_second a c (hu hb a).1
  hexagon_reverse a b c := by
    by_cases hb : b ∈ N.reach G
    · exact X.hexagonReverseAt_of_generators_second G hr hb a c
    · obtain rfl : b = N.unit := by_contra fun hne ↦ hb (hG b hne)
      exact X.hexagonReverseAt_unit_second a c (hu hb c).2

@[simp]
theorem ofGeneratorsSecond_toPreRSymbols (X : PreRSymbols P) (G : Set ι)
    (hG : ∀ c, c ≠ N.unit → c ∈ N.reach G) (hf : ∀ a c, ∀ v ∈ G, X.HexagonForwardAt a v c)
    (hr : ∀ a c, ∀ v ∈ G, X.HexagonReverseAt a v c)
    (hu : N.unit ∉ N.reach G → ∀ a, X.R a N.unit a (N.unitRight a) (N.unitLeft a) = 1 ∧
      X.R N.unit a a (N.unitLeft a) (N.unitRight a) = 1) :
    (ofGeneratorsSecond X G hG hf hr hu).toPreRSymbols = X := (rfl)

end TauCeti.RSymbols
