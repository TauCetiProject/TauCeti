/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Shimura.ShimuraData.Level
public import TauCeti.Geometry.Shimura.ShimuraData.PointTopology
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.LevelArithmetic
public import TauCeti.Topology.Covering.BalancedProduct.Basic

/-!
# The analytic points of a Shimura variety at finite level

Let `(G, X)` be a pure Shimura datum and `K` a subgroup of `G(𝔸_f)`. The rational points `G(ℚ)` act
diagonally on `X × G(𝔸_f)/K`, by conjugation on `X` and by left multiplication on `G(𝔸_f)/K`. This
file defines the orbit space

`Sh_K(G, X) = G(ℚ)\(X × G(𝔸_f)/K)`

with its quotient topology, where `X` has the topology of a homogeneous space of `G(ℝ)`. The case of
interest is that of a compact open `K`, for which `G(𝔸_f)/K` is discrete. No complex structure is
constructed here.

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
  BalancedProduct D.RationalPoints D.Point (D.FiniteAdelicPoints ⧸ K)

namespace AnalyticPoints

variable {D : PureDatum} {K K' K'' : Subgroup D.FiniteAdelicPoints} {Z : Type*}

/-- The class `[x, a]_K` of a point `x` of `X` and a finite adelic point `a`. -/
def mk (K : Subgroup D.FiniteAdelicPoints) (x : D.Point) (a : D.FiniteAdelicPoints) :
    AnalyticPoints D K :=
  BalancedProduct.mk D.RationalPoints x (a : D.FiniteAdelicPoints ⧸ K)

/-- The class `[x, a]_K` is the class of `(x, a K)` in the balanced product. -/
theorem mk_def (x : D.Point) (a : D.FiniteAdelicPoints) :
    mk K x a = BalancedProduct.mk D.RationalPoints x (a : D.FiniteAdelicPoints ⧸ K) :=
  (rfl)

/-- A property of the points of `Sh_K(G, X)` holds once it holds for every class `[x, a]_K`. -/
@[elab_as_elim, cases_eliminator, induction_eliminator]
theorem ind {motive : AnalyticPoints D K → Prop} (mk : ∀ x a, motive (mk K x a))
    (s : AnalyticPoints D K) : motive s :=
  BalancedProduct.ind (fun x ↦ Quotient.ind (mk x)) s

/-- For any `G(ℚ)`-set `E`, two classes `[e, a K]` and `[f, b K]` in `G(ℚ)\(E × G(𝔸_f)/K)` agree
exactly when `f = q e` and `b = q a k` for some `q ∈ G(ℚ)` and `k ∈ K`. -/
theorem balancedProduct_mk_eq_mk_iff {E : Type*} [MulAction D.RationalPoints E] {e f : E}
    {a b : D.FiniteAdelicPoints} :
    BalancedProduct.mk D.RationalPoints e (a : D.FiniteAdelicPoints ⧸ K) =
        BalancedProduct.mk D.RationalPoints f (b : D.FiniteAdelicPoints ⧸ K) ↔
      ∃ q : D.RationalPoints, ∃ k ∈ K, f = q • e ∧ b = q • a * k := by
  rw [eq_comm, BalancedProduct.mk_eq_mk_iff]
  refine exists_congr fun q ↦ ?_
  rw [AdelicPoints.rational_smul_mk, QuotientGroup.eq, ← AdelicPoints.rational_smul_def]
  exact ⟨fun ⟨he, hk⟩ ↦ ⟨_, hk, he.symm, by group⟩,
    by rintro ⟨k, hk, rfl, rfl⟩; exact ⟨rfl, by simpa using hk⟩⟩

/-- **Equality of classes.** `[x, a]_K = [y, b]_K` exactly when `y = q x` and `b = q a k` for some
`q ∈ G(ℚ)` and `k ∈ K`. -/
theorem mk_eq_mk_iff {x y : D.Point} {a b : D.FiniteAdelicPoints} :
    mk K x a = mk K y b ↔ ∃ q : D.RationalPoints, ∃ k ∈ K, y = q • x ∧ b = q • a * k := by
  rw [mk_def, mk_def, balancedProduct_mk_eq_mk_iff]

/-- The class is unchanged under right translation of the finite adelic point by the level. -/
theorem mk_mul_of_mem (x : D.Point) (a : D.FiniteAdelicPoints) {k : D.FiniteAdelicPoints}
    (hk : k ∈ K) : mk K x (a * k) = mk K x a :=
  (mk_eq_mk_iff.2 ⟨1, k, hk, by simp, by simp⟩).symm

/-- The class is unchanged under the diagonal action of the rational points. -/
@[simp]
theorem mk_smul_smul (q : D.RationalPoints) (x : D.Point) (a : D.FiniteAdelicPoints) :
    mk K (q • x) (q • a) = mk K x a :=
  (mk_eq_mk_iff.2 ⟨q, 1, one_mem K, rfl, by simp⟩).symm

/-! ### Functions on the analytic points -/

/-- A function of `x ∈ X` and `a ∈ G(𝔸_f)` that is invariant under the diagonal action of `G(ℚ)`
and under right translation by `K` descends to `Sh_K(G, X)`. -/
def lift (f : D.Point → D.FiniteAdelicPoints → Z)
    (hf : ∀ (q : D.RationalPoints) (x : D.Point) (a : D.FiniteAdelicPoints), ∀ k ∈ K,
      f (q • x) (q • a * k) = f x a) : AnalyticPoints D K → Z :=
  Quotient.lift
    (fun p : D.Point × D.FiniteAdelicPoints ⧸ K ↦ Quotient.liftOn' p.2 (f p.1) fun a b h ↦ by
      simpa using (hf 1 p.1 a _ (QuotientGroup.leftRel_apply.1 h)).symm)
    fun ⟨x, a⟩ ⟨y, b⟩ h ↦ by
      induction a using QuotientGroup.induction_on with | _ a
      induction b using QuotientGroup.induction_on with | _ b
      obtain ⟨q, k, hk, rfl, rfl⟩ := mk_eq_mk_iff.1 (Quotient.sound h)
      exact (hf q x a k hk).symm

/-- The descended function has value `f x a` at `[x, a]_K`. -/
@[simp]
theorem lift_mk (f : D.Point → D.FiniteAdelicPoints → Z)
    (hf : ∀ (q : D.RationalPoints) (x : D.Point) (a : D.FiniteAdelicPoints), ∀ k ∈ K,
      f (q • x) (q • a * k) = f x a) (x : D.Point) (a : D.FiniteAdelicPoints) :
    lift f hf (mk K x a) = f x a :=
  (rfl)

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
  ⟨lift f hf, lift_mk f hf, fun _ hF ↦
    AnalyticPoints.funext fun x a ↦ (hF x a).trans (lift_mk f hf x a).symm⟩

/-! ### The topology -/

variable (K) in
/-- The projection `X × G(𝔸_f) → Sh_K(G, X)`, `(x, a) ↦ [x, a]_K`, is an open quotient map. -/
theorem isOpenQuotientMap_mk :
    IsOpenQuotientMap fun p : D.Point × D.FiniteAdelicPoints ↦ mk K p.1 p.2 :=
  MulAction.isOpenQuotientMap_quotientMk.comp
    (IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk)

/-- The class `[x, a]_K` depends continuously on `x` and `a`. -/
@[fun_prop]
theorem continuous_mk {Y : Type*} [TopologicalSpace Y] {x : Y → D.Point}
    {a : Y → D.FiniteAdelicPoints} (hx : Continuous x) (ha : Continuous a) :
    Continuous fun y ↦ mk K (x y) (a y) :=
  (isOpenQuotientMap_mk K).continuous.comp (hx.prodMk ha)

/-- A map from `Sh_K(G, X)` is continuous exactly when it is so as a function of `x` and `a`. -/
theorem continuous_iff [TopologicalSpace Z] {f : AnalyticPoints D K → Z} :
    Continuous f ↔ Continuous fun p : D.Point × D.FiniteAdelicPoints ↦ f (mk K p.1 p.2) :=
  (isOpenQuotientMap_mk K).isQuotientMap.continuous_iff

/-- For an open level `K`, a map from `Sh_K(G, X)` is continuous exactly when `x ↦ f [x, a]_K` is
continuous for each `a`. -/
theorem continuous_iff_forall_continuous_mk [TopologicalSpace Z]
    (hK : IsOpen (K : Set D.FiniteAdelicPoints)) {f : AnalyticPoints D K → Z} :
    Continuous f ↔ ∀ a, Continuous fun x ↦ f (mk K x a) := by
  have := QuotientGroup.discreteTopology hK
  rw [isQuotientMap_quotient_mk'.continuous_iff, continuous_prod_of_discrete_right]
  exact QuotientGroup.mk_surjective.forall

/-! ### Change of level -/

/-- **Change of level.** For `K' ≤ K`, the map `Sh_{K'}(G, X) → Sh_K(G, X)`,
`[x, a]_{K'} ↦ [x, a]_K`. -/
def levelMap (h : K' ≤ K) : AnalyticPoints D K' → AnalyticPoints D K :=
  BalancedProduct.mapRight (Subgroup.quotientMapOfLE h) fun q a ↦
    QuotientGroup.induction_on a fun a ↦ by
      simp only [AdelicPoints.rational_smul_mk, Subgroup.quotientMapOfLE_apply_mk]

/-- The change-of-level map is the map of balanced products induced by `G(𝔸_f)/K' → G(𝔸_f)/K`. -/
theorem levelMap_def (h : K' ≤ K) (s : AnalyticPoints D K') :
    levelMap h s = BalancedProduct.mapRight (Subgroup.quotientMapOfLE h) (fun q a ↦ by
      induction a using QuotientGroup.induction_on
      simp only [AdelicPoints.rational_smul_mk, Subgroup.quotientMapOfLE_apply_mk]) s :=
  (rfl)

/-- The change-of-level map sends `[x, a]_{K'}` to `[x, a]_K`. -/
@[simp]
theorem levelMap_mk (h : K' ≤ K) (x : D.Point) (a : D.FiniteAdelicPoints) :
    levelMap h (mk K' x a) = mk K x a :=
  BalancedProduct.mapRight_mk _ _ x (a : D.FiniteAdelicPoints ⧸ K')

/-- The change-of-level map from a level to itself is the identity. -/
@[simp]
theorem levelMap_refl : levelMap (le_refl K) = id := by
  ext x a
  simp

/-- Change of level is transitive. -/
@[simp]
theorem levelMap_levelMap (h : K'' ≤ K') (h' : K' ≤ K) (s : AnalyticPoints D K'') :
    levelMap h' (levelMap h s) = levelMap (h.trans h') s := by
  cases s
  simp

/-- The change-of-level maps compose. -/
theorem levelMap_comp_levelMap (h : K'' ≤ K') (h' : K' ≤ K) :
    levelMap h' ∘ levelMap h = levelMap (D := D) (h.trans h') :=
  funext (levelMap_levelMap h h')

/-- The fibre of the change-of-level map over `[x, a]_K` consists of the classes `[x, a k]_{K'}` for
`k ∈ K`. -/
theorem levelMap_eq_mk_iff (h : K' ≤ K) {s : AnalyticPoints D K'} {x : D.Point}
    {a : D.FiniteAdelicPoints} : levelMap h s = mk K x a ↔ ∃ k ∈ K, mk K' x (a * k) = s := by
  refine ⟨fun hs ↦ ?_, ?_⟩
  · cases s with | _ y b
    rw [levelMap_mk, eq_comm, mk_eq_mk_iff] at hs
    obtain ⟨q, k, hk, rfl, rfl⟩ := hs
    exact ⟨k, hk, by rw [← mk_smul_smul q, AdelicPoints.rational_smul_def,
      AdelicPoints.rational_smul_def, mul_assoc]⟩
  · rintro ⟨k, hk, rfl⟩
    rw [levelMap_mk, mk_mul_of_mem x a hk]

/-- The change-of-level maps are open quotient maps; in particular they are continuous and
surjective. -/
theorem isOpenQuotientMap_levelMap (h : K' ≤ K) : IsOpenQuotientMap (levelMap (D := D) h) :=
  (isOpenQuotientMap_mk K').of_comp_iff.1 <| by
    simpa only [Function.comp_def, levelMap_mk] using isOpenQuotientMap_mk K

end AnalyticPoints

end

end TauCeti.Shimura
