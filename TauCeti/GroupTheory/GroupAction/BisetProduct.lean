/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Opposite
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Balanced products of bisets

Let `G` be a group, `U` a set with a right action of `G` and `W` a set with a left action of `G`.
Following the convention of the bordered gradings of Lipshitz, Ozsváth and Thurston, the right
action is written as a left action of the opposite group, `u · g = op g • u`. The **balanced
product** `U ×_G W` (`TauCeti.BisetProduct G U W`) is the quotient of `U × W` by the relation
`(u · g, w) ∼ (u, g • w)`. It is the composition of bisets: a left action on `U` commuting with
the right action of `G` descends to `U ×_G W`, and so does a right action on `W` commuting with the
left action of `G`, so the balanced product of an `(H, G)`-biset with a `(G, K)`-biset is an
`(H, K)`-biset. Both residual actions are instances: the left one for any monoid acting on `U`, the
right one for the opposite `Kᵐᵒᵖ` of a monoid acting on `W`. A monoid acting both on `U` on the left
and on `W` through its opposite would receive two actions, so the two acting monoids should be
different, as they are for the grading groups of distinct bordered algebras.

The balanced product is the universal balanced map out of `U × W`: a map `π : U → W → V` with
`π (u · g) w = π u (g • w)` factors uniquely through the class map
(`TauCeti.BisetProduct.lift`, `TauCeti.BisetProduct.eq_lift_iff`), equivariantly when `π` is. Up
to equivariant bijection the composition is associative, `(U ×_G W) ×_K X ≃ U ×_G (W ×_K X)`
(`TauCeti.BisetProduct.assoc`), and the regular biset `G` is a unit on either side,
`G ×_G W ≃ W` and `U ×_G G ≃ U` (`TauCeti.BisetProduct.lid`, `TauCeti.BisetProduct.rid`).

In bordered Floer homology the grading sets of type `DA` bimodules are such bisets, and the box
tensor product of two bimodules, or of a bimodule with a type `D` structure, is graded by the
balanced product of their grading sets
(`TauCeti.LowDimTopology.Bordered.Grading.TypeDA.Basic`,
`TauCeti.LowDimTopology.Bordered.Grading.BoxTypeDA`). The associator carries the grading
`⟦⟦gr y, gr z⟧, gr x⟧` of a generator of an iterated box tensor product `(P ⊠ Q) ⊠ N` to the grading
`⟦gr y, ⟦gr z, gr x⟧⟧` of the corresponding generator of `P ⊠ (Q ⊠ N)`
(`TauCeti.BisetProduct.assoc_mk_mk`), and the left unitor carries the grading `⟦1, gr x⟧` of a
generator of a box tensor product with the identity bimodule, graded by the regular biset in
degree `1`, to `gr x` (`TauCeti.BisetProduct.lid_mk`).

`TauCeti.BalancedProduct` is the analogous quotient of `E × A` for two *left* `G`-sets, by the
diagonal action. A biset carries its right action as an action of `Gᵐᵒᵖ`, so `U × W` has no
diagonal `G`-action; the relation is instead the orbit relation of the action
`g • (u, w) = (u · g⁻¹, g • w)`, which turns the right action into a left one through
`MulEquiv.inv'` without making it an instance on `U`.

## Main definitions

* `TauCeti.BisetProduct G U W`: the balanced product `U ×_G W`.
* `TauCeti.BisetProduct.mk`: the class of a pair.
* `TauCeti.BisetProduct.lift`: the map induced by a balanced map.
* The left action `h • ⟦u, w⟧ = ⟦h • u, w⟧` (`TauCeti.BisetProduct.smul_mk`) and the right action
  `⟦u, w⟧ · k = ⟦u, w · k⟧` (`TauCeti.BisetProduct.op_smul_mk`).
* `TauCeti.BisetProduct.assoc`, `TauCeti.BisetProduct.lid`, `TauCeti.BisetProduct.rid`: the
  associator and the unitors.

## References

* R. Lipshitz, P. S. Ozsváth and D. P. Thurston, *Bimodules in bordered Heegaard Floer homology*,
  Geom. Topol. **19** (2015), [arXiv:1003.0598](https://arxiv.org/abs/1003.0598), Section 2
  (gradings by sets with commuting left and right actions, and the balanced products grading box
  tensor products).
* S. Bouc, *Biset functors for finite groups*, Lecture Notes in Math. **1990**, Springer, 2010,
  Chapter 2 (the composition `U ×_G W` of bisets, its associativity and the identity bisets).
-/

public section

open MulOpposite

namespace TauCeti

variable (G : Type*) [Group G] (U W : Type*) [MulAction Gᵐᵒᵖ U] [MulAction G W]

/-- The relation identifying `(u · g, w)` with `(u, g • w)`, where `u · g = op g • u`: the orbit
relation of the action `g • (u, w) = (u · g⁻¹, g • w)` of `G` on `U × W`. -/
private def bisetProductSetoid : Setoid (U × W) :=
  letI : MulAction G U := MulAction.compHom U (MulEquiv.inv' G).toMonoidHom
  MulAction.orbitRel G (U × W)

variable {G U W} in
private theorem bisetProductSetoid_iff {p q : U × W} :
    bisetProductSetoid G U W p q ↔ ∃ g : G, op g • q.1 = p.1 ∧ q.2 = g • p.2 := by
  -- Unfold the orbit relation of the action transported through `MulEquiv.inv'`.
  unfold bisetProductSetoid
  simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, Prod.ext_iff, Prod.smul_fst,
    Prod.smul_snd, MulAction.compHom_smul_def, MulEquiv.coe_toMonoidHom, MulEquiv.inv'_apply,
    Function.comp_apply]
  refine ⟨fun ⟨k, h₁, h₂⟩ ↦ ⟨k⁻¹, h₁, eq_inv_smul_iff.mpr h₂⟩,
    fun ⟨g, h₁, h₂⟩ ↦ ⟨g⁻¹, by rwa [inv_inv], by rw [h₂, inv_smul_smul]⟩⟩

/-- The **balanced product** `U ×_G W` of a right `G`-set `U`, whose right action is written as a
left action of `Gᵐᵒᵖ`, and a left `G`-set `W`: the quotient of `U × W` by the relation
`(u · g, w) ∼ (u, g • w)`. -/
def BisetProduct : Type _ :=
  Quotient (bisetProductSetoid G U W)

namespace BisetProduct

variable {U W}

/-- The class of a pair in the balanced product. -/
def mk (u : U) (w : W) : BisetProduct G U W :=
  Quotient.mk _ (u, w)

variable {G}

/-- **The balancing relation**: moving `g` across the balanced product, `⟦u · g, w⟧ = ⟦u, g • w⟧`.
-/
@[simp]
theorem mk_op_smul (g : G) (u : U) (w : W) : mk G (op g • u) w = mk G u (g • w) :=
  Quotient.sound (bisetProductSetoid_iff.mpr ⟨g, rfl, rfl⟩)

/-- Two pairs have the same class exactly when they differ by the balancing relation. -/
theorem mk_eq_mk_iff {u u' : U} {w w' : W} :
    mk G u w = mk G u' w' ↔ ∃ g : G, op g • u' = u ∧ w' = g • w :=
  Quotient.eq.trans bisetProductSetoid_iff

/-- Every element of the balanced product is the class of a pair. -/
theorem mk_surjective : Function.Surjective (Function.uncurry (mk G) : U × W → _) :=
  Quotient.mk_surjective

/-- A property of the balanced product holds everywhere once it holds for the class of every pair.
-/
@[elab_as_elim]
theorem ind {motive : BisetProduct G U W → Prop} (h : ∀ u w, motive (mk G u w))
    (x : BisetProduct G U W) : motive x :=
  Quotient.ind (fun p ↦ h p.1 p.2) x

/-! ### The universal property -/

section Lift

variable {V : Type*} (π : U → W → V) (hπ : ∀ (g : G) u w, π (op g • u) w = π u (g • w))

/-- A balanced map `π`, with `π (u · g) w = π u (g • w)`, induces a map on the balanced product.
-/
def lift : BisetProduct G U W → V :=
  Quotient.lift (fun p ↦ π p.1 p.2) fun p q hpq ↦ by
    obtain ⟨g, h₁, h₂⟩ := bisetProductSetoid_iff.mp hpq
    simp only [← h₁, hπ, h₂]

@[simp]
theorem lift_mk (u : U) (w : W) : lift π hπ (mk G u w) = π u w :=
  (rfl)

/-- **The universal property**: a map out of the balanced product is the one induced by a balanced
map `π` exactly when it sends the class of every pair `(u, w)` to `π u w`. -/
theorem eq_lift_iff {f : BisetProduct G U W → V} :
    f = lift π hπ ↔ ∀ u w, f (mk G u w) = π u w := by
  refine ⟨fun h u w ↦ by rw [h, lift_mk], fun h ↦ funext fun x ↦ ?_⟩
  induction x using ind with
  | h u w => rw [h, lift_mk]

end Lift

/-! ### The residual actions -/

section Left

variable {H : Type*} [Monoid H] [MulAction H U] [SMulCommClass H Gᵐᵒᵖ U]

/-- A left action on `U` commuting with the right action of `G` acts on the balanced product
through the first factor. -/
instance : SMul H (BisetProduct G U W) where
  smul h := lift (fun u w ↦ mk G (h • u) w) fun g u w ↦ by rw [smul_comm h (op g) u, mk_op_smul]

@[simp]
theorem smul_mk (h : H) (u : U) (w : W) : h • mk G u w = mk G (h • u) w :=
  (rfl)

/-- An element `h` acting on `u` as `g` does from the right moves across the balanced product: if
`u · g = h • u` then `⟦u, g • w⟧ = h • ⟦u, w⟧`. -/
theorem mk_smul_of_op_smul_eq {g : G} {h : H} {u : U} (hgh : op g • u = h • u) (w : W) :
    mk G u (g • w) = h • mk G u w := by
  rw [← mk_op_smul, hgh, smul_mk]

/-- The left action on the balanced product induced by a left action on `U` commuting with the
right action of `G`. -/
instance : MulAction H (BisetProduct G U W) where
  one_smul x := by
    induction x using ind with
    | h u w => rw [smul_mk, one_smul]
  mul_smul h h' x := by
    induction x using ind with
    | h u w => rw [smul_mk, smul_mk, smul_mk, mul_smul]

end Left

section Right

variable {K : Type*} [Monoid K] [MulAction Kᵐᵒᵖ W] [SMulCommClass G Kᵐᵒᵖ W]

/-- A right action on `W`, written as a left action of `Kᵐᵒᵖ`, commuting with the left action of
`G` acts on the balanced product through the second factor. -/
instance : SMul Kᵐᵒᵖ (BisetProduct G U W) where
  smul k := lift (fun u w ↦ mk G u (k • w)) fun g u w ↦ by rw [mk_op_smul, smul_comm g k w]

@[simp]
theorem op_smul_mk (k : Kᵐᵒᵖ) (u : U) (w : W) : k • mk G u w = mk G u (k • w) :=
  (rfl)

/-- The right action on the balanced product induced by a right action on `W` commuting with the
left action of `G`. -/
instance : MulAction Kᵐᵒᵖ (BisetProduct G U W) where
  one_smul x := by
    induction x using ind with
    | h u w => rw [op_smul_mk, one_smul]
  mul_smul k k' x := by
    induction x using ind with
    | h u w => rw [op_smul_mk, op_smul_mk, op_smul_mk, mul_smul]

/-- The two residual actions on the balanced product commute: it is a biset. -/
instance {H : Type*} [Monoid H] [MulAction H U] [SMulCommClass H Gᵐᵒᵖ U] :
    SMulCommClass H Kᵐᵒᵖ (BisetProduct G U W) where
  smul_comm h k x := by
    induction x using ind with
    | h u w => rw [smul_mk, op_smul_mk, op_smul_mk, smul_mk]

end Right

section LiftSMul

variable {V : Type*} {π : U → W → V} (hπ : ∀ (g : G) u w, π (op g • u) w = π u (g • w))

/-- The map induced by a balanced map equivariant for a left action on the first factor is
equivariant. -/
theorem lift_smul {H : Type*} [Monoid H] [MulAction H U] [SMulCommClass H Gᵐᵒᵖ U] [SMul H V]
    (hπH : ∀ (h : H) u w, π (h • u) w = h • π u w) (h : H) (x : BisetProduct G U W) :
    lift π hπ (h • x) = h • lift π hπ x := by
  induction x using ind with
  | h u w => rw [smul_mk, lift_mk, lift_mk, hπH]

/-- The map induced by a balanced map equivariant for a right action on the second factor is
equivariant. -/
theorem lift_op_smul {K : Type*} [Monoid K] [MulAction Kᵐᵒᵖ W] [SMulCommClass G Kᵐᵒᵖ W]
    [SMul Kᵐᵒᵖ V] (hπK : ∀ (k : Kᵐᵒᵖ) u w, π u (k • w) = k • π u w) (k : Kᵐᵒᵖ)
    (x : BisetProduct G U W) : lift π hπ (k • x) = k • lift π hπ x := by
  induction x using ind with
  | h u w => rw [op_smul_mk, lift_mk, lift_mk, hπK]

end LiftSMul

/-! ### The associator -/

section Assoc

variable {K : Type*} [Group K] [MulAction Kᵐᵒᵖ W] [SMulCommClass G Kᵐᵒᵖ W] {X : Type*}
  [MulAction K X]

variable (G K) in
/-- **Associativity of the balanced product**: `(U ×_G W) ×_K X ≃ U ×_G (W ×_K X)`, sending
`⟦⟦u, w⟧, x⟧` to `⟦u, ⟦w, x⟧⟧`. -/
def assoc : BisetProduct K (BisetProduct G U W) X ≃ BisetProduct G U (BisetProduct K W X) where
  toFun := lift (fun v x ↦ lift (fun u w ↦ mk G u (mk K w x))
      (fun g u w ↦ by rw [mk_op_smul, smul_mk]) v)
    fun k v x ↦ by
      induction v using ind with
      | h u w => rw [op_smul_mk, lift_mk, lift_mk, mk_op_smul]
  invFun := lift (fun u y ↦ lift (fun w x ↦ mk K (mk G u w) x)
      (fun k w x ↦ by rw [← op_smul_mk, mk_op_smul]) y)
    fun g u y ↦ by
      induction y using ind with
      | h w x => rw [smul_mk, lift_mk, lift_mk, mk_op_smul]
  left_inv z := by
    induction z using ind with
    | h v x =>
      induction v using ind with
      | h u w => simp only [lift_mk]
  right_inv z := by
    induction z using ind with
    | h u y =>
      induction y using ind with
      | h w x => simp only [lift_mk]

@[simp]
theorem assoc_mk_mk (u : U) (w : W) (x : X) :
    assoc G K (mk K (mk G u w) x) = mk G u (mk K w x) :=
  (rfl)

@[simp]
theorem assoc_symm_mk_mk (u : U) (w : W) (x : X) :
    (assoc G K).symm (mk G u (mk K w x)) = mk K (mk G u w) x :=
  (rfl)

/-- The associator is equivariant for the left actions through `U`. -/
theorem assoc_smul {H : Type*} [Monoid H] [MulAction H U] [SMulCommClass H Gᵐᵒᵖ U] (h : H)
    (z : BisetProduct K (BisetProduct G U W) X) :
    assoc G K (h • z) = h • assoc G K z := by
  induction z using ind with
  | h v x =>
    induction v using ind with
    | h u w => rw [smul_mk, smul_mk, assoc_mk_mk, assoc_mk_mk, smul_mk]

/-- The associator is equivariant for the right actions through `X`. -/
theorem assoc_op_smul {L : Type*} [Monoid L] [MulAction Lᵐᵒᵖ X] [SMulCommClass K Lᵐᵒᵖ X]
    (k : Lᵐᵒᵖ) (z : BisetProduct K (BisetProduct G U W) X) :
    assoc G K (k • z) = k • assoc G K z := by
  induction z using ind with
  | h v x =>
    induction v using ind with
    | h u w => rw [op_smul_mk, assoc_mk_mk, assoc_mk_mk, op_smul_mk, op_smul_mk]

end Assoc

/-! ### The unitors -/

section Unitors

variable (G W) in
/-- **The left unitor** `G ×_G W ≃ W` of the regular biset, sending `⟦g, w⟧` to `g • w`. -/
def lid : BisetProduct G G W ≃ W where
  toFun := lift (fun g w ↦ g • w) fun g a w ↦ by rw [op_smul_eq_mul, mul_smul]
  invFun w := mk G 1 w
  left_inv z := by
    induction z using ind with
    | h a w =>
      simp only [lift_mk]
      rw [← mk_op_smul, op_smul_eq_mul, one_mul]
  right_inv w := by simp only [lift_mk, one_smul]

@[simp]
theorem lid_mk (g : G) (w : W) : lid G W (mk G g w) = g • w :=
  (rfl)

@[simp]
theorem lid_symm_apply (w : W) : (lid G W).symm w = mk G 1 w :=
  (rfl)

/-- The left unitor is equivariant for the left actions of `G`. -/
theorem lid_smul (g : G) (z : BisetProduct G G W) : lid G W (g • z) = g • lid G W z := by
  induction z using ind with
  | h a w => rw [smul_mk, lid_mk, lid_mk, smul_eq_mul, mul_smul]

/-- The left unitor is equivariant for the right actions through `W`. -/
theorem lid_op_smul {K : Type*} [Monoid K] [MulAction Kᵐᵒᵖ W] [SMulCommClass G Kᵐᵒᵖ W]
    (k : Kᵐᵒᵖ) (z : BisetProduct G G W) : lid G W (k • z) = k • lid G W z := by
  induction z using ind with
  | h a w => rw [op_smul_mk, lid_mk, lid_mk, smul_comm a k w]

variable (G U) in
/-- **The right unitor** `U ×_G G ≃ U` of the regular biset, sending `⟦u, g⟧` to `u · g`. -/
def rid : BisetProduct G U G ≃ U where
  toFun := lift (fun u g ↦ op g • u) fun g u a ↦ by rw [smul_smul, ← op_mul, smul_eq_mul]
  invFun u := mk G u 1
  left_inv z := by
    induction z using ind with
    | h u a =>
      simp only [lift_mk]
      rw [mk_op_smul, smul_eq_mul, mul_one]
  right_inv u := by simp only [lift_mk, op_one, one_smul]

@[simp]
theorem rid_mk (u : U) (g : G) : rid G U (mk G u g) = op g • u :=
  (rfl)

@[simp]
theorem rid_symm_apply (u : U) : (rid G U).symm u = mk G u 1 :=
  (rfl)

/-- The right unitor is equivariant for the left actions through `U`. -/
theorem rid_smul {H : Type*} [Monoid H] [MulAction H U] [SMulCommClass H Gᵐᵒᵖ U] (h : H)
    (z : BisetProduct G U G) : rid G U (h • z) = h • rid G U z := by
  induction z using ind with
  | h u a => rw [smul_mk, rid_mk, rid_mk, smul_comm h (op a) u]

/-- The right unitor is equivariant for the right actions of `G`. -/
theorem rid_op_smul (g : Gᵐᵒᵖ) (z : BisetProduct G U G) : rid G U (g • z) = g • rid G U z := by
  induction g using MulOpposite.rec' with
  | _ g =>
    induction z using ind with
    | h u a => rw [op_smul_mk, rid_mk, rid_mk, op_smul_eq_mul, op_mul, mul_smul]

end Unitors

end BisetProduct

end TauCeti
