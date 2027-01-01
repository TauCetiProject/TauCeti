/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.ShimuraData.Level
public import TauCeti.Geometry.Shimura.ShimuraData.PointTopology
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.LocallySymmetric.Basic

/-!
# The analytic points of a Shimura variety at finite level

Let `(G, X)` be a pure Shimura datum and `K` a subgroup of `G(𝔸_f)`. The rational points `G(ℚ)` act
diagonally on `X × G(𝔸_f)/K`, by conjugation on `X` and by left multiplication on `G(𝔸_f)/K`. This
file defines the orbit space

`Sh_K(G, X) = G(ℚ)\(X × G(𝔸_f)/K)`

with its quotient topology, where `X` has the topology of a homogeneous space of `G(ℝ)`. The case of
interest is that of a compact open `K`, for which `G(𝔸_f)/K` is discrete. No complex structure is
constructed here. The space is the arithmetic locally symmetric space
`TauCeti.AdelicPoints.LocallySymmetricSpace X K` of `G` with archimedean factor `X`, and its basic
properties are those of such spaces.

The class of `(x, a)` is written `[x, a]_K`. Two classes `[x, a]_K` and `[y, b]_K` agree exactly
when `y = q x` and `b = q a k` for some `q ∈ G(ℚ)` and `k ∈ K`.

## Main definitions

* `TauCeti.Shimura.AnalyticPoints D K`: the space `Sh_K(G, X)`.
* `TauCeti.Shimura.AnalyticPoints.mk K x a`: the class `[x, a]_K`.
* `TauCeti.Shimura.AnalyticPoints.lift`: the function on `Sh_K(G, X)` induced by an invariant
  function of `x` and `a`.
* `TauCeti.Shimura.AnalyticPoints.levelMap`: the map `Sh_{K'}(G, X) → Sh_K(G, X)`,
  `[x, a]_{K'} ↦ [x, a]_K`, for `K' ≤ K`.

## Main results

* `TauCeti.Shimura.AnalyticPoints.mk_eq_mk_iff`: equality of classes.
* `TauCeti.Shimura.AnalyticPoints.isOpenQuotientMap_mk`: the projection `X × G(𝔸_f) → Sh_K(G, X)`
  is an open quotient map.
* `TauCeti.Shimura.AnalyticPoints.continuous_iff_forall_continuous_mk`: for open `K`, continuity on
  `Sh_K(G, X)` is continuity in `x` for each fixed `a`.
* `TauCeti.Shimura.AnalyticPoints.levelMap_eq_mk_iff`: the fibres of the change-of-level maps.
* `TauCeti.Shimura.AnalyticPoints.isOpenQuotientMap_levelMap`: the change-of-level maps are open
  quotient maps.

## References

* J. S. Milne, *Introduction to Shimura varieties*, revision of 16 September 2017, §5, pp. 57–58.
-/

public section

open scoped TauCeti.PointTopology

namespace TauCeti.Shimura

noncomputable section

/-- **The analytic points of a Shimura variety at level `K`**: the orbit space
`Sh_K(G, X) = G(ℚ)\(X × G(𝔸_f)/K)` of the diagonal action of the rational points, with the quotient
topology. -/
abbrev AnalyticPoints (D : PureDatum) (K : Subgroup D.FiniteAdelicPoints) : Type :=
  AdelicPoints.LocallySymmetricSpace D.Point K

open AdelicPoints (LocallySymmetricSpace)

namespace AnalyticPoints

variable {D : PureDatum} {K K' K'' : Subgroup D.FiniteAdelicPoints} {Z : Type*}

/-- The class `[x, a]_K` of a point `x` of `X` and a finite adelic point `a`. -/
def mk (K : Subgroup D.FiniteAdelicPoints) (x : D.Point) (a : D.FiniteAdelicPoints) :
    AnalyticPoints D K :=
  LocallySymmetricSpace.mk K x a

/-- The class `[x, a]_K` is the class of `(x, a K)` in the balanced product. -/
theorem mk_def (x : D.Point) (a : D.FiniteAdelicPoints) :
    mk K x a = BalancedProduct.mk D.RationalPoints x (a : D.FiniteAdelicPoints ⧸ K) :=
  LocallySymmetricSpace.mk_def x a

/-- A property of the points of `Sh_K(G, X)` holds once it holds for every class `[x, a]_K`. -/
@[elab_as_elim, cases_eliminator, induction_eliminator]
theorem ind {motive : AnalyticPoints D K → Prop} (mk : ∀ x a, motive (mk K x a))
    (s : AnalyticPoints D K) : motive s :=
  LocallySymmetricSpace.ind mk s

/-- **Equality of classes.** `[x, a]_K = [y, b]_K` exactly when `y = q x` and `b = q a k` for some
`q ∈ G(ℚ)` and `k ∈ K`. -/
theorem mk_eq_mk_iff {x y : D.Point} {a b : D.FiniteAdelicPoints} :
    mk K x a = mk K y b ↔ ∃ q : D.RationalPoints, ∃ k ∈ K, y = q • x ∧ b = q • a * k :=
  LocallySymmetricSpace.mk_eq_mk_iff

/-- The class is unchanged under right translation of the finite adelic point by the level. -/
theorem mk_mul_of_mem (x : D.Point) (a : D.FiniteAdelicPoints) {k : D.FiniteAdelicPoints}
    (hk : k ∈ K) : mk K x (a * k) = mk K x a :=
  LocallySymmetricSpace.mk_mul_of_mem x a hk

/-- The class is unchanged under the diagonal action of the rational points. -/
@[simp]
theorem mk_smul_smul (q : D.RationalPoints) (x : D.Point) (a : D.FiniteAdelicPoints) :
    mk K (q • x) (q • a) = mk K x a :=
  LocallySymmetricSpace.mk_smul_smul q x a

/-! ### Functions on the analytic points -/

/-- A function of `x ∈ X` and `a ∈ G(𝔸_f)` that is invariant under the diagonal action of `G(ℚ)`
and under right translation by `K` descends to `Sh_K(G, X)`. -/
def lift (f : D.Point → D.FiniteAdelicPoints → Z)
    (hf : ∀ (q : D.RationalPoints) (x : D.Point) (a : D.FiniteAdelicPoints), ∀ k ∈ K,
      f (q • x) (q • a * k) = f x a) : AnalyticPoints D K → Z :=
  LocallySymmetricSpace.lift f hf

/-- The descended function has value `f x a` at `[x, a]_K`. -/
@[simp]
theorem lift_mk (f : D.Point → D.FiniteAdelicPoints → Z)
    (hf : ∀ (q : D.RationalPoints) (x : D.Point) (a : D.FiniteAdelicPoints), ∀ k ∈ K,
      f (q • x) (q • a * k) = f x a) (x : D.Point) (a : D.FiniteAdelicPoints) :
    lift f hf (mk K x a) = f x a :=
  LocallySymmetricSpace.lift_mk f hf x a

/-- Functions on `Sh_K(G, X)` agree when they agree on every class `[x, a]_K`. -/
@[ext]
protected theorem funext {f g : AnalyticPoints D K → Z}
    (h : ∀ x a, f (mk K x a) = g (mk K x a)) : f = g :=
  funext (ind h)

/-- **Descent of invariant functions.** An invariant function of `x` and `a` comes from exactly one
function on `Sh_K(G, X)`. -/
theorem existsUnique_forall_mk_eq (f : D.Point → D.FiniteAdelicPoints → Z)
    (hf : ∀ (q : D.RationalPoints) (x : D.Point) (a : D.FiniteAdelicPoints), ∀ k ∈ K,
      f (q • x) (q • a * k) = f x a) :
    ∃! F : AnalyticPoints D K → Z, ∀ x a, F (mk K x a) = f x a :=
  LocallySymmetricSpace.existsUnique_forall_mk_eq f hf

/-! ### The topology -/

variable (K) in
/-- The projection `X × G(𝔸_f) → Sh_K(G, X)`, `(x, a) ↦ [x, a]_K`, is an open quotient map. -/
theorem isOpenQuotientMap_mk :
    IsOpenQuotientMap fun p : D.Point × D.FiniteAdelicPoints ↦ mk K p.1 p.2 :=
  LocallySymmetricSpace.isOpenQuotientMap_mk D.Point K

/-- The class `[x, a]_K` depends continuously on `x` and `a`. -/
@[fun_prop]
theorem continuous_mk {Y : Type*} [TopologicalSpace Y] {x : Y → D.Point}
    {a : Y → D.FiniteAdelicPoints} (hx : Continuous x) (ha : Continuous a) :
    Continuous fun y ↦ mk K (x y) (a y) :=
  LocallySymmetricSpace.continuous_mk hx ha

/-- A map from `Sh_K(G, X)` is continuous exactly when it is so as a function of `x` and `a`. -/
theorem continuous_iff [TopologicalSpace Z] {f : AnalyticPoints D K → Z} :
    Continuous f ↔ Continuous fun p : D.Point × D.FiniteAdelicPoints ↦ f (mk K p.1 p.2) :=
  LocallySymmetricSpace.continuous_iff

/-- For an open level `K`, a map from `Sh_K(G, X)` is continuous exactly when `x ↦ f [x, a]_K` is
continuous for each `a`. -/
theorem continuous_iff_forall_continuous_mk [TopologicalSpace Z]
    (hK : IsOpen (K : Set D.FiniteAdelicPoints)) {f : AnalyticPoints D K → Z} :
    Continuous f ↔ ∀ a, Continuous fun x ↦ f (mk K x a) :=
  LocallySymmetricSpace.continuous_iff_forall_continuous_mk hK

/-! ### Change of level -/

/-- **Change of level.** For `K' ≤ K`, the map `Sh_{K'}(G, X) → Sh_K(G, X)`,
`[x, a]_{K'} ↦ [x, a]_K`. -/
def levelMap (h : K' ≤ K) : AnalyticPoints D K' → AnalyticPoints D K :=
  LocallySymmetricSpace.levelMap h

/-- The change-of-level map is the map of balanced products induced by `G(𝔸_f)/K' → G(𝔸_f)/K`. -/
theorem levelMap_def (h : K' ≤ K) (s : AnalyticPoints D K') :
    levelMap h s = BalancedProduct.mapRight (Subgroup.quotientMapOfLE h)
      (Subgroup.quotientMapOfLE_smul h) s :=
  LocallySymmetricSpace.levelMap_def h s

/-- The change-of-level map sends `[x, a]_{K'}` to `[x, a]_K`. -/
@[simp]
theorem levelMap_mk (h : K' ≤ K) (x : D.Point) (a : D.FiniteAdelicPoints) :
    levelMap h (mk K' x a) = mk K x a :=
  LocallySymmetricSpace.levelMap_mk h x a

/-- The change-of-level map from a level to itself is the identity. -/
@[simp]
theorem levelMap_refl : levelMap (le_refl K) = id :=
  LocallySymmetricSpace.levelMap_refl

/-- Change of level is transitive. -/
@[simp]
theorem levelMap_levelMap (h : K'' ≤ K') (h' : K' ≤ K) (s : AnalyticPoints D K'') :
    levelMap h' (levelMap h s) = levelMap (h.trans h') s :=
  LocallySymmetricSpace.levelMap_levelMap h h' s

/-- The change-of-level maps compose. -/
theorem levelMap_comp_levelMap (h : K'' ≤ K') (h' : K' ≤ K) :
    levelMap h' ∘ levelMap h = levelMap (D := D) (h.trans h') :=
  funext (levelMap_levelMap h h')

/-- The fibre of the change-of-level map over `[x, a]_K` consists of the classes `[x, a k]_{K'}` for
`k ∈ K`. -/
theorem levelMap_eq_mk_iff (h : K' ≤ K) {s : AnalyticPoints D K'} {x : D.Point}
    {a : D.FiniteAdelicPoints} : levelMap h s = mk K x a ↔ ∃ k ∈ K, mk K' x (a * k) = s :=
  LocallySymmetricSpace.levelMap_eq_mk_iff h

/-- The change-of-level maps are open quotient maps; in particular they are continuous and
surjective. -/
theorem isOpenQuotientMap_levelMap (h : K' ≤ K) : IsOpenQuotientMap (levelMap (D := D) h) :=
  LocallySymmetricSpace.isOpenQuotientMap_levelMap h

end AnalyticPoints

end

end TauCeti.Shimura
