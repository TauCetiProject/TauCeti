/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Braiding.Unit
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Reach
import TauCeti.CategoryTheory.Monoidal.Braided.HexagonTensor

/-!
# Reducing the hexagon equations of R-matrices to generators

Let `X` be pre-R-symbols for F-symbols `P`: invertible R-matrices, for which no hexagon is assumed.
Fix the first outer index. If the forward hexagon equations hold whenever the third outer index lies
in a set `G` of labels, then they hold whenever the third outer index is reachable from `G`, that
is, occurs in a nonempty word in `G` (`TauCeti.FusionRules.reach`). The same is true for the second
outer index, and, with the third outer index fixed, for the reverse hexagon equations with the
generator in the first or the second slot. So the hexagons can be discharged from a small part of
the equations when `G` generates.

The proof works in the model category `TauCeti.FSymbols.Model P`, where `X` defines a natural
isomorphism `V ⊗ W ≅ W ⊗ V` (`TauCeti.PreRSymbols.braiding`) whose hexagons at three objects are the
hexagon equations at the grades of their basis vectors
(`TauCeti.PreRSymbols.braiding_hexagon_forward_iff`). The hexagons at the two bracketings of three
objects imply each other (`CategoryTheory.MonoidalCategory.hexagon_forward_tensor_iff`), and this
propagates the hexagons from `s` and `v` to the summands of `s ⊗ v`.

The constructors of R-symbols assume that every label other than the unit is reachable from `G`.
The unit need not be, but the hexagons with the unit in one slot hold as soon as the R-matrices are
normalized there: `R^{au}_a = 1` for the forward hexagons and `R^{ua}_a = 1` for the reverse ones.

## Main definitions

* `TauCeti.RSymbols.ofGenerators`: R-symbols from pre-R-symbols satisfying the forward hexagons with
  a generator in the third slot and the reverse hexagons with a generator in the first slot.
* `TauCeti.RSymbols.ofGeneratorsSecond`: R-symbols from pre-R-symbols satisfying both hexagons
  with a generator in the second slot.

## Main results

* `TauCeti.PreRSymbols.hexagonForwardAt_of_generators` and
  `TauCeti.PreRSymbols.hexagonForwardAt_of_generators_second`: the reductions of the forward
  hexagon to a generator in the third, respectively second, slot.
* `TauCeti.PreRSymbols.hexagonReverseAt_of_generators` and
  `TauCeti.PreRSymbols.hexagonReverseAt_of_generators_second`: the reductions of the reverse
  hexagon to a generator in the first, respectively second, slot.
* `TauCeti.PreRSymbols.hexagonForwardAt_unit_third`,
  `TauCeti.PreRSymbols.hexagonForwardAt_unit_second`,
  `TauCeti.PreRSymbols.hexagonReverseAt_unit_first` and
  `TauCeti.PreRSymbols.hexagonReverseAt_unit_second`: the hexagons with the unit in the third or
  second, respectively first or second, slot.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.3, eq. (207) and Fig. 20, for the hexagon equations of R-matrices.
-/

public section

open CategoryTheory

open scoped MonoidalCategory

namespace TauCeti

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommSemiring R]
  {N : FusionRules ι} {P : FSymbols R N}

namespace PreRSymbols

open FSymbols FSymbols.Model MonoidalCategory

variable (X : PreRSymbols P)

/-- A basis vector of `V ⊗ W` in a grade `c` with `N_{ab}^c ≠ 0`, from basis vectors of `V` and `W`
in the grades `a` and `b`. -/
private theorem nonempty_tensor_basis {V W : Model P.toPreFSymbols} {a b c : ι} (v : V.basis a)
    (w : W.basis b) (h : N.N a b c ≠ 0) : Nonempty ((V ⊗ W).basis c) :=
  ⟨⟨a, b, v, w, ⟨0, Nat.pos_of_ne_zero h⟩⟩⟩

/-- The unit of the model has a basis vector in the unit grade. -/
private theorem nonempty_tensorUnit_basis :
    Nonempty ((𝟙_ (Model P.toPreFSymbols)).basis N.unit) :=
  ⟨(default : (simple P.toPreFSymbols N.unit).basis N.unit)⟩

/-- The forward hexagon of the model at `simple a` and two objects with basis vectors only in grades
where the forward hexagon equations with first outer index `a` hold. -/
private theorem braiding_hexagon_forward_simple {a : ι} {V W : Model P.toPreFSymbols}
    (h : ∀ b c, Nonempty (V.basis b) → Nonempty (W.basis c) → X.HexagonForwardAt a b c) :
    (α_ (simple _ a) V W).hom ≫ (X.braiding (simple _ a) (V ⊗ W)).hom ≫ (α_ V W (simple _ a)).hom =
      ((X.braiding (simple _ a) V).hom ▷ W) ≫ (α_ V (simple _ a) W).hom ≫
        (V ◁ (X.braiding (simple _ a) W).hom) :=
  (X.braiding_hexagon_forward_iff _ _ _).mpr fun _ b c ⟨x⟩ hb hc ↦ by
    obtain rfl := eq_of_simple_basis x
    exact h b c hb hc

/-- The reverse hexagon of the model at two objects and `simple c`, where the first two objects have
basis vectors only in grades where the reverse hexagon equations with third outer index `c`
hold. -/
private theorem braiding_hexagon_reverse_simple {c : ι} {U V : Model P.toPreFSymbols}
    (h : ∀ a b, Nonempty (U.basis a) → Nonempty (V.basis b) → X.HexagonReverseAt a b c) :
    (α_ U V (simple _ c)).inv ≫ (X.braiding (U ⊗ V) (simple _ c)).hom ≫
        (α_ (simple _ c) U V).inv =
      (U ◁ (X.braiding V (simple _ c)).hom) ≫ (α_ U (simple _ c) V).inv ≫
        ((X.braiding U (simple _ c)).hom ▷ V) :=
  (X.braiding_hexagon_reverse_iff _ _ _).mpr fun a b _ ha hb ⟨z⟩ ↦ by
    obtain rfl := eq_of_simple_basis z
    exact h a b ha hb

/-- The forward hexagon of the model at three simple objects, from the forward hexagon equations at
their grades. -/
private theorem braiding_hexagon_forward_simples {a b c : ι} (h : X.HexagonForwardAt a b c) :
    (α_ (simple _ a) (simple _ b) (simple _ c)).hom ≫
        (X.braiding (simple _ a) (simple _ b ⊗ simple _ c)).hom ≫
        (α_ (simple _ b) (simple _ c) (simple _ a)).hom =
      ((X.braiding (simple _ a) (simple _ b)).hom ▷ simple _ c) ≫
        (α_ (simple _ b) (simple _ a) (simple _ c)).hom ≫
        (simple _ b ◁ (X.braiding (simple _ a) (simple _ c)).hom) :=
  X.braiding_hexagon_forward_simple fun _ _ ⟨y⟩ ⟨z⟩ ↦ by
    rwa [eq_of_simple_basis y, eq_of_simple_basis z]

/-- The reverse hexagon of the model at three simple objects, from the reverse hexagon equations at
their grades. -/
private theorem braiding_hexagon_reverse_simples {a b c : ι} (h : X.HexagonReverseAt a b c) :
    (α_ (simple _ a) (simple _ b) (simple _ c)).inv ≫
        (X.braiding (simple _ a ⊗ simple _ b) (simple _ c)).hom ≫
        (α_ (simple _ c) (simple _ a) (simple _ b)).inv =
      (simple _ a ◁ (X.braiding (simple _ b) (simple _ c)).hom) ≫
        (α_ (simple _ a) (simple _ c) (simple _ b)).inv ≫
        ((X.braiding (simple _ a) (simple _ c)).hom ▷ simple _ b) :=
  X.braiding_hexagon_reverse_simple fun _ _ ⟨x⟩ ⟨y⟩ ↦ by
    rwa [eq_of_simple_basis x, eq_of_simple_basis y]

/-! ### Reductions to generators -/

/-- **Third-slot reduction of the forward hexagon.** Fix the first outer index `a`. If the forward
hexagon equations of the R-matrices hold whenever the third outer index lies in `G`, then they hold
whenever it is reachable from `G`. -/
theorem hexagonForwardAt_of_generators (G : Set ι) {a : ι}
    (h : ∀ b, ∀ v ∈ G, X.HexagonForwardAt a b v) {c : ι} (hc : c ∈ N.reach G) :
    ∀ b, X.HexagonForwardAt a b c := by
  induction hc using FusionRules.reach_induction with
  | of_mem v hv => exact fun b ↦ h b v hv
  | step s v e _ ih hv he =>
    intro b
    -- The hexagon braiding `a` past `(b ⊗ s) ⊗ v` gives the one past `b ⊗ (s ⊗ v)`.
    have key := (hexagon_forward_tensor_iff (fun Y ↦ (X.braiding (simple _ a) Y).hom)
      (X.braiding_naturality_right _) (A := simple _ b) (B := simple _ s) (D := simple _ v)
      (X.braiding_hexagon_forward_simples (ih b))
      (X.braiding_hexagon_forward_simples (h s v hv))).mp
      (X.braiding_hexagon_forward_simple fun b' _ _ ⟨z⟩ ↦ by
        rw [eq_of_simple_basis z]
        exact h b' v hv)
    exact (X.braiding_hexagon_forward_iff _ _ _).mp key a b e ⟨default⟩ ⟨default⟩
      (nonempty_tensor_basis default default he)

/-- **Second-slot reduction of the forward hexagon.** Fix the first outer index `a`. If the forward
hexagon equations of the R-matrices hold whenever the second outer index lies in `G`, then they hold
whenever it is reachable from `G`. -/
theorem hexagonForwardAt_of_generators_second (G : Set ι) {a : ι}
    (h : ∀ c, ∀ v ∈ G, X.HexagonForwardAt a v c) {b : ι} (hb : b ∈ N.reach G) :
    ∀ c, X.HexagonForwardAt a b c := by
  induction hb using FusionRules.reach_induction with
  | of_mem v hv => exact fun c ↦ h c v hv
  | step s v e _ ih hv he =>
    intro c
    -- The hexagon braiding `a` past `s ⊗ (v ⊗ c)` gives the one past `(s ⊗ v) ⊗ c`.
    have key := (hexagon_forward_tensor_iff (fun Y ↦ (X.braiding (simple _ a) Y).hom)
      (X.braiding_naturality_right _) (A := simple _ s) (B := simple _ v) (D := simple _ c)
      (X.braiding_hexagon_forward_simples (ih v))
      (X.braiding_hexagon_forward_simples (h c v hv))).mpr
      (X.braiding_hexagon_forward_simple fun _ c' ⟨y⟩ _ ↦ by
        rw [eq_of_simple_basis y]
        exact ih c')
    exact (X.braiding_hexagon_forward_iff _ _ _).mp key a e c ⟨default⟩
      (nonempty_tensor_basis default default he) ⟨default⟩

/-- **First-slot reduction of the reverse hexagon.** Fix the third outer index `c`. If the reverse
hexagon equations of the R-matrices hold whenever the first outer index lies in `G`, then they hold
whenever it is reachable from `G`. -/
theorem hexagonReverseAt_of_generators (G : Set ι) {c : ι}
    (h : ∀ b, ∀ v ∈ G, X.HexagonReverseAt v b c) {a : ι} (ha : a ∈ N.reach G) :
    ∀ b, X.HexagonReverseAt a b c := by
  induction ha using FusionRules.reach_induction with
  | of_mem v hv => exact fun b ↦ h b v hv
  | step s v e _ ih hv he =>
    intro b
    -- The hexagon braiding `s ⊗ (v ⊗ b)` past `c` gives the one braiding `(s ⊗ v) ⊗ b`.
    have key := (hexagon_reverse_tensor_iff (fun Y ↦ (X.braiding Y (simple _ c)).hom)
      (fun f ↦ X.braiding_naturality_left f _) (A := simple _ s) (B := simple _ v) (D := simple _ b)
      (X.braiding_hexagon_reverse_simples (ih v))
      (X.braiding_hexagon_reverse_simples (h b v hv))).mpr
      (X.braiding_hexagon_reverse_simple fun _ b' ⟨x⟩ _ ↦ by
        rw [eq_of_simple_basis x]
        exact ih b')
    exact (X.braiding_hexagon_reverse_iff _ _ _).mp key e b c
      (nonempty_tensor_basis default default he) ⟨default⟩ ⟨default⟩

/-- **Second-slot reduction of the reverse hexagon.** Fix the third outer index `c`. If the reverse
hexagon equations of the R-matrices hold whenever the second outer index lies in `G`, then they hold
whenever it is reachable from `G`. -/
theorem hexagonReverseAt_of_generators_second (G : Set ι) {c : ι}
    (h : ∀ a, ∀ v ∈ G, X.HexagonReverseAt a v c) {b : ι} (hb : b ∈ N.reach G) :
    ∀ a, X.HexagonReverseAt a b c := by
  induction hb using FusionRules.reach_induction with
  | of_mem v hv => exact fun a ↦ h a v hv
  | step s v e _ ih hv he =>
    intro a
    -- The hexagon braiding `(a ⊗ s) ⊗ v` past `c` gives the one braiding `a ⊗ (s ⊗ v)`.
    have key := (hexagon_reverse_tensor_iff (fun Y ↦ (X.braiding Y (simple _ c)).hom)
      (fun f ↦ X.braiding_naturality_left f _) (A := simple _ a) (B := simple _ s) (D := simple _ v)
      (X.braiding_hexagon_reverse_simples (ih a))
      (X.braiding_hexagon_reverse_simples (h s v hv))).mp
      (X.braiding_hexagon_reverse_simple fun a' _ _ ⟨y⟩ ↦ by
        rw [eq_of_simple_basis y]
        exact h a' v hv)
    exact (X.braiding_hexagon_reverse_iff _ _ _).mp key a e c ⟨default⟩
      (nonempty_tensor_basis default default he) ⟨default⟩

/-! ### The hexagons with the unit in one slot -/

/-- The isomorphism given by pre-R-symbols at `simple a` and the unit is the canonical one if
`R^{au}_a = 1`. -/
private theorem braiding_simple_tensorUnit {a : ι}
    (h : X.R a N.unit a (N.unitRight a) (N.unitLeft a) = 1) :
    (X.braiding (simple _ a) (𝟙_ _)).hom = (ρ_ (simple _ a)).hom ≫ (λ_ (simple _ a)).inv :=
  (X.braiding_tensorUnit_right_iff _).mpr fun _ ⟨x⟩ ↦ by
    obtain rfl := eq_of_simple_basis x
    exact h

/-- The isomorphism given by pre-R-symbols at the unit and `simple c` is the canonical one if
`R^{uc}_c = 1`. -/
private theorem braiding_tensorUnit_simple {c : ι}
    (h : X.R N.unit c c (N.unitLeft c) (N.unitRight c) = 1) :
    (X.braiding (𝟙_ _) (simple _ c)).hom = (λ_ (simple _ c)).hom ≫ (ρ_ (simple _ c)).inv :=
  (X.braiding_tensorUnit_left_iff _).mpr fun _ ⟨x⟩ ↦ by
    obtain rfl := eq_of_simple_basis x
    exact h

/-- If `R^{au}_a = 1`, then the forward hexagon equations hold at `(a, b, u)`. -/
theorem hexagonForwardAt_unit_third {a : ι}
    (h : X.R a N.unit a (N.unitRight a) (N.unitLeft a) = 1) (b : ι) :
    X.HexagonForwardAt a b N.unit :=
  (X.braiding_hexagon_forward_iff _ _ _).mp
    (hexagon_forward_tensorUnit_right (fun Y ↦ (X.braiding (simple _ a) Y).hom)
      (X.braiding_naturality_right _) (X.braiding_simple_tensorUnit h) (simple _ b))
    a b N.unit ⟨default⟩ ⟨default⟩ nonempty_tensorUnit_basis

/-- If `R^{au}_a = 1`, then the forward hexagon equations hold at `(a, u, c)`. -/
theorem hexagonForwardAt_unit_second {a : ι}
    (h : X.R a N.unit a (N.unitRight a) (N.unitLeft a) = 1) (c : ι) :
    X.HexagonForwardAt a N.unit c :=
  (X.braiding_hexagon_forward_iff _ _ _).mp
    (hexagon_forward_tensorUnit_left (fun Y ↦ (X.braiding (simple _ a) Y).hom)
      (X.braiding_naturality_right _) (X.braiding_simple_tensorUnit h) (simple _ c))
    a N.unit c ⟨default⟩ nonempty_tensorUnit_basis ⟨default⟩

/-- If `R^{uc}_c = 1`, then the reverse hexagon equations hold at `(u, b, c)`. -/
theorem hexagonReverseAt_unit_first {c : ι}
    (h : X.R N.unit c c (N.unitLeft c) (N.unitRight c) = 1) (b : ι) :
    X.HexagonReverseAt N.unit b c :=
  (X.braiding_hexagon_reverse_iff _ _ _).mp
    (hexagon_reverse_tensorUnit_left (fun Y ↦ (X.braiding Y (simple _ c)).hom)
      (fun f ↦ X.braiding_naturality_left f _) (X.braiding_tensorUnit_simple h) (simple _ b))
    N.unit b c nonempty_tensorUnit_basis ⟨default⟩ ⟨default⟩

/-- If `R^{uc}_c = 1`, then the reverse hexagon equations hold at `(a, u, c)`. -/
theorem hexagonReverseAt_unit_second {c : ι}
    (h : X.R N.unit c c (N.unitLeft c) (N.unitRight c) = 1) (a : ι) :
    X.HexagonReverseAt a N.unit c :=
  (X.braiding_hexagon_reverse_iff _ _ _).mp
    (hexagon_reverse_tensorUnit_right (fun Y ↦ (X.braiding Y (simple _ c)).hom)
      (fun f ↦ X.braiding_naturality_left f _) (X.braiding_tensorUnit_simple h) (simple _ a))
    a N.unit c ⟨default⟩ nonempty_tensorUnit_basis ⟨default⟩

end PreRSymbols

namespace RSymbols

/-- R-symbols from pre-R-symbols whose forward hexagon equations hold when the third outer index
lies in a set `G` of labels, and whose reverse hexagon equations hold when the first outer index
lies in `G`, where every label other than the unit is reachable from `G`. If the unit is not
reachable, the R-matrices must be normalized at the unit: `R^{au}_a = R^{ua}_a = 1`. -/
def ofGenerators (X : PreRSymbols P) (G : Set ι) (hG : ∀ d, d ≠ N.unit → d ∈ N.reach G)
    (hF : ∀ a b, ∀ v ∈ G, X.HexagonForwardAt a b v)
    (hR : ∀ b c, ∀ v ∈ G, X.HexagonReverseAt v b c)
    (hu : N.unit ∉ N.reach G → ∀ a, X.R a N.unit a (N.unitRight a) (N.unitLeft a) = 1 ∧
      X.R N.unit a a (N.unitLeft a) (N.unitRight a) = 1) :
    RSymbols P where
  toPreRSymbols := X
  hexagon_forward a b c := by
    by_cases hc : c ∈ N.reach G
    · exact X.hexagonForwardAt_of_generators G (hF a) hc b
    · obtain rfl : c = N.unit := by_contra fun hne ↦ hc (hG c hne)
      exact X.hexagonForwardAt_unit_third (hu hc a).1 b
  hexagon_reverse a b c := by
    by_cases ha : a ∈ N.reach G
    · exact X.hexagonReverseAt_of_generators G (fun b ↦ hR b c) ha b
    · obtain rfl : a = N.unit := by_contra fun hne ↦ ha (hG a hne)
      exact X.hexagonReverseAt_unit_first (hu ha c).2 b

@[simp]
theorem ofGenerators_toPreRSymbols (X : PreRSymbols P) (G : Set ι) (hG hF hR hu) :
    (ofGenerators X G hG hF hR hu).toPreRSymbols = X := (rfl)

/-- R-symbols from pre-R-symbols whose forward and reverse hexagon equations hold when the second
outer index lies in a set `G` of labels, where every label other than the unit is reachable from
`G`. If the unit is not reachable, the R-matrices must be normalized at the unit:
`R^{au}_a = R^{ua}_a = 1`. -/
def ofGeneratorsSecond (X : PreRSymbols P) (G : Set ι) (hG : ∀ d, d ≠ N.unit → d ∈ N.reach G)
    (hF : ∀ a c, ∀ v ∈ G, X.HexagonForwardAt a v c)
    (hR : ∀ a c, ∀ v ∈ G, X.HexagonReverseAt a v c)
    (hu : N.unit ∉ N.reach G → ∀ a, X.R a N.unit a (N.unitRight a) (N.unitLeft a) = 1 ∧
      X.R N.unit a a (N.unitLeft a) (N.unitRight a) = 1) :
    RSymbols P where
  toPreRSymbols := X
  hexagon_forward a b c := by
    by_cases hb : b ∈ N.reach G
    · exact X.hexagonForwardAt_of_generators_second G (hF a) hb c
    · obtain rfl : b = N.unit := by_contra fun hne ↦ hb (hG b hne)
      exact X.hexagonForwardAt_unit_second (hu hb a).1 c
  hexagon_reverse a b c := by
    by_cases hb : b ∈ N.reach G
    · exact X.hexagonReverseAt_of_generators_second G (fun a ↦ hR a c) hb a
    · obtain rfl : b = N.unit := by_contra fun hne ↦ hb (hG b hne)
      exact X.hexagonReverseAt_unit_second (hu hb c).2 a

@[simp]
theorem ofGeneratorsSecond_toPreRSymbols (X : PreRSymbols P) (G : Set ι) (hG hF hR hu) :
    (ofGeneratorsSecond X G hG hF hR hu).toPreRSymbols = X := (rfl)

end RSymbols

end TauCeti
