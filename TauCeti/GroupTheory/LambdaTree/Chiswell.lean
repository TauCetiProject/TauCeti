/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.LambdaTree.Action
public import TauCeti.GroupTheory.LambdaTree.SpannedTree

/-!
# Chiswell's tree of a Lyndon length function

Let `l : G → Λ` be a Lyndon length function, with Gromov products
`c(g, f) = (l g + l f - l (g⁻¹ * f)) / 2`. Chiswell's construction attaches to `l` a `Λ`-metric
space: the quotient `l.ChiswellTree` of the set of pairs `(g, a)` with `g : G` and `0 ≤ a ≤ l g`
by the equivalence relation

`(g, a) ∼ (f, b)` if and only if `a = b ≤ c(g, f)`,

with the distance

`d (g, a) (f, b) = a + b - 2 min (a, b, c(g, f))`.

One thinks of the class of `(g, a)` as the point at distance `a` from the base point on a segment
of length `l g` from the base point to its translate by `g`; the segments attached to `g` and `f`
are glued along their initial parts of length `c(g, f)`. All pairs `(g, 0)` give the same point,
the *root* (`ChiswellTree.root l`), the distance from the root to the class of `(g, a)` is `a`, and
each `a ↦ (g, a)` is an isometric embedding of `[0, l g]`.

This is the construction of `PseudoMetric.SpannedTree` for the pseudometric `(g, f) ↦ l (g⁻¹ * f)`
on `G` and the point `1`, whose Gromov products are those of `l`. The metric properties below come
from there; the action of `G` and the embeddings into `Λ`-trees are specific to length functions.

Neither the carrier, the geodesic `Λ`-metric (`TauCeti.LyndonLength.isGeodesic_chiswellMetric`), nor
the isometric `G`-action (`TauCeti.LyndonLength.isIsometricAction_chiswellMetric`) requires axiom
(L4), since all comparisons with `c(g, f)` are stated for the doubled Gromov product
`l g + l f - l (g⁻¹ * f)` in `Λ`. The space `l.ChiswellTree` is a `Λ`-tree, with based length
function `l` at its root, if and only if the Gromov products of `l` lie in `Λ`
(`TauCeti.LyndonLength.isTree_chiswellMetric_iff`).

Moreover, for any isometric action of `G` on a `Λ`-tree `X` with a base point `x₀` whose based
length function is `l`, there is a unique `G`-equivariant isometric embedding `l.chiswellEmbed` of
`l.ChiswellTree` into `X` sending `ChiswellTree.root l` to `x₀`, with range the union of segments
`⋃ g : G, [x₀, g • x₀]`. Combining Chiswell's construction with
`TauCeti.LambdaMetric.IsTree.isFree_basedLength_iff` shows that a group has a free `Λ`-valued
Lyndon length function if and only if it acts freely on a `Λ`-tree
(`TauCeti.LyndonLength.exists_isFree_iff`).

## Main definitions

* `TauCeti.LyndonLength.toPseudoMetric l`: the pseudometric `(g, f) ↦ l (g⁻¹ * f)` on `G`.
* `TauCeti.LyndonLength.ChiswellTree l`: the quotient of `{(g, a) | 0 ≤ a ≤ l g}`, equipped with an
  isometric `G`-action.
* `TauCeti.LyndonLength.ChiswellTree.mk`: the class of `(g, a)`.
* `TauCeti.LyndonLength.ChiswellTree.root`: the class of the pairs `(g, 0)`.
* `TauCeti.LyndonLength.ChiswellTree.lift`: the function on the quotient induced by a function
  of the pairs that is constant on classes (`ChiswellTree.lift_mk`, `ChiswellTree.lift_unique`).
* `TauCeti.LyndonLength.chiswellMetric l`: the geodesic `Λ`-metric of the quotient.
* `TauCeti.LyndonLength.chiswellEmbed`: the `G`-equivariant isometric embedding of
  `l.ChiswellTree` onto `⋃ g : G, [x₀, g • x₀]` in any based `G`-`Λ`-tree realising `l`.

## Main results

* `TauCeti.LyndonLength.ChiswellTree.mk_eq_mk_iff`: the classes of `(g, a)` and `(f, b)` are equal
  if and only if `a = b ≤ c(g, f)`.
* `TauCeti.LyndonLength.chiswellMetric_mk_mk`,
  `TauCeti.LyndonLength.chiswellMetric_mk_mk_of_coe_eq`: the distance between two classes.
* `TauCeti.LyndonLength.chiswellMetric_root_mk`: the class of `(g, a)` is at distance `a` from the
  root; in particular `g • root l`, the class of `(g, l g)`, is at distance `l g`
  (`TauCeti.LyndonLength.chiswellMetric_root_smul`).
* `TauCeti.LyndonLength.isGeodesic_chiswellMetric`: `l.chiswellMetric` is geodesic.
* `TauCeti.LyndonLength.isIsometricAction_chiswellMetric`: `G` acts on `l.ChiswellTree` by
  isometries (`TauCeti.LyndonLength.ChiswellTree.smul_mk_of_two_nsmul_le`,
  `TauCeti.LyndonLength.ChiswellTree.smul_mk_of_lt`).
* `TauCeti.LyndonLength.isTree_chiswellMetric`, `TauCeti.LyndonLength.isTree_chiswellMetric_iff`:
  `l.chiswellMetric` is a `Λ`-tree if and only if the Gromov products of `l` lie in `Λ`.
* `TauCeti.LyndonLength.basedLength_chiswellTree_root`: at `ChiswellTree.root l`, the based length
  function of `l.ChiswellTree` is `l`.
* `TauCeti.LyndonLength.isFreeAction_chiswellTree_iff`: when `l` satisfies (L4), the action of `G`
  on `l.ChiswellTree` is free if and only if `l` is free.
* `TauCeti.LyndonLength.chiswellEmbed_unique`, `TauCeti.LyndonLength.range_chiswellEmbed`:
  uniqueness and range of the equivariant isometric embedding.
* `TauCeti.LyndonLength.exists_basedLength_eq_iff`, `TauCeti.LyndonLength.exists_isFree_iff`:
  Chiswell's characterisations of based and free `Λ`-valued Lyndon length functions.
* For the zero length function the quotient is a point (a `Subsingleton` instance).

## References

* I. Chiswell, *Abstract length functions in groups*, Math. Proc. Cambridge Philos. Soc. 80
  (1976), 451–463.
* I. Chiswell, *Introduction to Λ-trees*, World Scientific, 2001, §§2.2, 2.4, and 3.1.
* R. C. Lyndon, *Length functions in groups*, Math. Scand. 12 (1963), 209–234.
* O. Kharlampovich, A. Myasnikov, V. Remeslennikov, D. Serbin, *Groups with free regular length
  functions in `ℤⁿ`*, Trans. Amer. Math. Soc. 364 (2012), §2.1, Theorem 1.
* O. Kharlampovich, A. Myasnikov, D. Serbin, *Actions, length functions, and non-Archimedean
  words*, Internat. J. Algebra Comput. 23 (2013), §5 and §7.1, Theorem 23.
-/

public section

namespace TauCeti.LyndonLength

open Set LambdaMetric

universe u v

variable {G : Type u} {Λ : Type v} [Group G] [AddCommGroup Λ] [LinearOrder Λ]
  [IsOrderedAddMonoid Λ] (l : LyndonLength G Λ)

/-- The pseudometric `(g, f) ↦ l (g⁻¹ * f)` on `G` given by a Lyndon length function `l`. -/
def toPseudoMetric : PseudoMetric G Λ where
  toFun g f := l (g⁻¹ * f)
  refl' g := by simp
  symm' g f := by rw [← map_inv_eq_map l, mul_inv_rev, inv_inv]
  triangle' g f h := by simpa [mul_assoc] using map_mul_le_add l (g⁻¹ * f) (f⁻¹ * h)

@[simp]
theorem toPseudoMetric_apply (g f : G) : l.toPseudoMetric g f = l (g⁻¹ * f) :=
  (rfl)

/-- The pseudometric of `l` is `0`-hyperbolic with respect to `1`, because the Gromov products of
`l` are `0`-hyperbolic. -/
private theorem min_toPseudoMetric_le (g f h : G) :
    min (l.toPseudoMetric 1 g + l.toPseudoMetric 1 f - l.toPseudoMetric g f)
        (l.toPseudoMetric 1 f + l.toPseudoMetric 1 h - l.toPseudoMetric f h) ≤
      l.toPseudoMetric 1 g + l.toPseudoMetric 1 h - l.toPseudoMetric g h := by
  simpa using l.min_map_add_map_sub_map_le g f h

/-- Chiswell's tree of a Lyndon length function `l : G → Λ`: the quotient of the set of pairs
`(g, a)` with `0 ≤ a ≤ l g` by the relation `(g, a) ∼ (f, b)` if and only if `a = b ≤ c(g, f)`,
where `c` is the Gromov product. It is the space spanned by the pseudometric `(g, f) ↦ l (g⁻¹ * f)`
and the point `1` (`PseudoMetric.SpannedTree`). With `TauCeti.LyndonLength.chiswellMetric` it is a
`Λ`-metric space, and a `Λ`-tree when the Gromov products of `l` lie in `Λ`
(`TauCeti.LyndonLength.isTree_chiswellMetric`). -/
def ChiswellTree : Type _ :=
  l.toPseudoMetric.SpannedTree 1

namespace ChiswellTree

variable {l}

/-- The class of the pair `(g, a)`, for `0 ≤ a ≤ l g`, in Chiswell's tree. -/
def mk (g : G) (a : Icc (0 : Λ) (l g)) : l.ChiswellTree :=
  PseudoMetric.SpannedTree.mk g ⟨a, by simp⟩

/-- Every point of Chiswell's tree is the class of a pair `(g, a)`. -/
@[elab_as_elim, induction_eliminator]
protected theorem ind {motive : l.ChiswellTree → Prop} (mk : ∀ g a, motive (mk g a))
    (x : l.ChiswellTree) : motive x :=
  PseudoMetric.SpannedTree.ind (fun g a => mk g ⟨a, by simpa using a.property⟩) x

/-- The classes of `(g, a)` and `(f, b)` are equal if and only if `a = b ≤ c(g, f)`. -/
theorem mk_eq_mk_iff {g f : G} {a : Icc (0 : Λ) (l g)} {b : Icc (0 : Λ) (l f)} :
    mk g a = mk f b ↔
      (a : Λ) = b ∧ ((a : Λ) : DivisibleHull Λ) ≤ l.gromovProduct g f := by
  rw [coe_le_gromovProduct_iff]
  exact (PseudoMetric.SpannedTree.mk_eq_mk_iff l.min_toPseudoMetric_le).trans (by simp)

section lift

variable {β : Sort*}

/-- A function of the pairs `(g, a)` taking the same value on `(g, a)` and `(f, b)` whenever
`a = b ≤ c(g, f)` descends to a function on Chiswell's tree. -/
def lift (φ : ∀ g : G, Icc (0 : Λ) (l g) → β)
    (hφ : ∀ ⦃g f : G⦄ ⦃a : Icc (0 : Λ) (l g)⦄ ⦃b : Icc (0 : Λ) (l f)⦄, (a : Λ) = b →
      ((a : Λ) : DivisibleHull Λ) ≤ l.gromovProduct g f → φ g a = φ f b) :
    l.ChiswellTree → β :=
  PseudoMetric.SpannedTree.lift (fun g a => φ g ⟨a, by simpa using a.property⟩)
    fun _ _ _ _ hab h => hφ hab (l.coe_le_gromovProduct_iff.2 (by simpa using h))

/-- The function induced by `φ` on Chiswell's tree takes the value `φ g a` at the class
of `(g, a)`. -/
@[simp]
theorem lift_mk (φ : ∀ g : G, Icc (0 : Λ) (l g) → β) (hφ) (g : G) (a : Icc (0 : Λ) (l g)) :
    lift φ hφ (mk g a) = φ g a :=
  PseudoMetric.SpannedTree.lift_mk ..

/-- A function on Chiswell's tree taking the value `φ g a` at the class of each pair `(g, a)` is
the function induced by `φ`. -/
theorem lift_unique {φ : ∀ g : G, Icc (0 : Λ) (l g) → β} (hφ) {ψ : l.ChiswellTree → β}
    (hψ : ∀ g a, ψ (mk g a) = φ g a) : ψ = lift φ hφ :=
  PseudoMetric.SpannedTree.lift_unique _ fun g a => hψ g ⟨a, by simpa using a.property⟩

end lift

variable (l) in
/-- The root of Chiswell's tree: the common class of the pairs `(g, 0)`. -/
def root : l.ChiswellTree :=
  mk 1 ⟨0, le_rfl, apply_nonneg l 1⟩

instance : Inhabited l.ChiswellTree :=
  ⟨root l⟩

/-- All pairs `(g, 0)` have the same class, the root. -/
@[simp]
theorem mk_zero (g : G) (h : (0 : Λ) ∈ Icc 0 (l g)) : mk g ⟨0, h⟩ = root l :=
  mk_eq_mk_iff.2 ⟨rfl, by simp⟩

/-- Chiswell's tree of the zero length function is a point. -/
instance : Subsingleton (0 : LyndonLength G Λ).ChiswellTree where
  allEq x y := by
    induction x with | mk g a
    induction y with | mk f b
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    obtain rfl : a = 0 := le_antisymm ha.2 ha.1
    obtain rfl : b = 0 := le_antisymm hb.2 hb.1
    rw [mk_zero, mk_zero]

end ChiswellTree

open ChiswellTree

/-- The `Λ`-metric of Chiswell's tree: the distance between the classes of `(g, a)` and `(f, b)`
is `a + b - 2 min (a, b, c(g, f))`, where `c` is the Gromov product
(`TauCeti.LyndonLength.chiswellMetric_mk_mk`). -/
def chiswellMetric : LambdaMetric Λ l.ChiswellTree :=
  l.toPseudoMetric.spannedMetric l.min_toPseudoMetric_le

/-- The distance between the classes of `(g, a)` and `(f, b)` in Chiswell's tree is
`a + b - 2 min (a, b, c(g, f))`; here twice the minimum is written out in `Λ`. -/
theorem chiswellMetric_mk_mk (g f : G) (a : Icc (0 : Λ) (l g)) (b : Icc (0 : Λ) (l f)) :
    l.chiswellMetric (ChiswellTree.mk g a) (ChiswellTree.mk f b) =
      a + b - min (2 • (a : Λ)) (min (2 • (b : Λ)) (l g + l f - l (g⁻¹ * f))) :=
  (PseudoMetric.spannedMetric_mk_mk l.min_toPseudoMetric_le g f _ _).trans (by simp)

/-- The distance between the classes of `(g, a)` and `(f, b)` in Chiswell's tree is
`a + b - 2 min (a, b, c)` when the Gromov product `c = c(g, f)` lies in `Λ`. -/
theorem chiswellMetric_mk_mk_of_coe_eq {g f : G} (a : Icc (0 : Λ) (l g)) (b : Icc (0 : Λ) (l f))
    {c : Λ} (hc : (c : DivisibleHull Λ) = l.gromovProduct g f) :
    l.chiswellMetric (ChiswellTree.mk g a) (ChiswellTree.mk f b) =
      a + b - 2 • min (a : Λ) (min (b : Λ) c) := by
  rw [coe_eq_gromovProduct_iff] at hc
  rw [chiswellMetric_mk_mk, ← hc]
  simp only [two_nsmul]
  grind

/-- The class of `(g, a)` is at distance `a` from the root of Chiswell's tree. -/
@[simp]
theorem chiswellMetric_root_mk (g : G) (a : Icc (0 : Λ) (l g)) :
    l.chiswellMetric (root l) (ChiswellTree.mk g a) = a := by
  have := a.property.1
  simp only [root, chiswellMetric_mk_mk, map_one_eq_zero, inv_one, one_mul, two_nsmul]
  grind

/-- Along the pairs `(g, a)` with `g` fixed, the distance in Chiswell's tree is `|a - b|`. -/
@[simp]
theorem chiswellMetric_mk_mk_self (g : G) (a b : Icc (0 : Λ) (l g)) :
    l.chiswellMetric (ChiswellTree.mk g a) (ChiswellTree.mk g b) = |(a : Λ) - b| :=
  PseudoMetric.spannedMetric_mk_mk_self l.min_toPseudoMetric_le g _ _

/-! ### Isometric group action on `l.ChiswellTree` -/

private theorem doubleGromov_comm (g f : G) :
    l g + l f - l (g⁻¹ * f) = l f + l g - l (f⁻¹ * g) :=
  l.gromovProduct_eq_gromovProduct_iff.1 (l.gromovProduct_comm g f)

private theorem doubleGromov_le_two_nsmul_left (g f : G) :
    l g + l f - l (g⁻¹ * f) ≤ 2 • l g :=
  (l.gromovProduct_le_coe_iff (c := l g)).1 (l.gromovProduct_le_left g f)

private theorem map_le_map_add_map_mul (k g : G) : l g ≤ l k + l (k * g) := by
  simpa [map_inv_eq_map] using map_mul_le_add l k⁻¹ (k * g)

private theorem sub_mem_Icc_of_two_nsmul_le {k g : G} {a : Icc (0 : Λ) (l g)}
    (h : 2 • (a : Λ) ≤ l k + l g - l (k * g)) :
    l k - (a : Λ) ∈ Icc 0 (l k) :=
  ⟨by have := map_le_map_add_map_mul l k g; rw [two_nsmul] at h; grind,
    sub_le_self (l k) a.property.1⟩

private theorem add_sub_mem_Icc_of_lt {k g : G} {a : Icc (0 : Λ) (l g)}
    (h : l k + l g - l (k * g) < 2 • (a : Λ)) :
    (a : Λ) + l (k * g) - l g ∈ Icc 0 (l (k * g)) :=
  ⟨by have := map_le_map_add_map_mul l k g; rw [two_nsmul] at h; grind,
    by have := a.property.2; grind⟩

/-- The class of `(h, l h)`, which is `h • root l` for the action defined below. -/
private def vertex (h : G) : l.ChiswellTree :=
  ChiswellTree.mk h ⟨l h, apply_nonneg l h, le_rfl⟩

private theorem chiswellMetric_vertex_mk (h g : G) (a : Icc (0 : Λ) (l g)) :
    l.chiswellMetric (vertex l h) (ChiswellTree.mk g a) =
      l h + a - min (2 • (a : Λ)) (l h + l g - l (h⁻¹ * g)) := by
  have hle := doubleGromov_le_two_nsmul_left l h g
  rw [vertex, chiswellMetric_mk_mk]
  grind

/-- A point of `l.ChiswellTree` is determined by its distances to the points `vertex l h`. -/
private theorem eq_of_forall_chiswellMetric_vertex {x y : l.ChiswellTree}
    (hxy : ∀ h : G, l.chiswellMetric (vertex l h) x = l.chiswellMetric (vertex l h) y) :
    x = y := by
  induction x with | mk g a
  induction y with | mk f b
  have hab : (a : Λ) = b := by
    simpa [chiswellMetric_vertex_mk, nsmul_nonneg a.property.1 2, nsmul_nonneg b.property.1 2]
      using hxy 1
  refine mk_eq_mk_iff.2 ⟨hab, l.coe_le_gromovProduct_iff.2 ?_⟩
  have hf := hxy f
  have hff : l f + l f - l (f⁻¹ * f) = 2 • l f := by simp [two_nsmul]
  rw [chiswellMetric_vertex_mk, chiswellMetric_vertex_mk, hff, hab,
    min_eq_left (nsmul_le_nsmul_right b.property.2 2), doubleGromov_comm l f g] at hf
  grind

/-- Left multiplication by `k : G` on the class of `(g, a)`: along the triangle `1, k, k * g`, the
first `c(k⁻¹, g)` of `[k, k * g]` folds onto `[k, 1]` and the remainder runs along `[1, k * g]`. -/
private def smulMk (k g : G) (a : Icc (0 : Λ) (l g)) : l.ChiswellTree :=
  if h : 2 • (a : Λ) ≤ l k + l g - l (k * g) then
    ChiswellTree.mk k ⟨l k - a, sub_mem_Icc_of_two_nsmul_le l h⟩
  else
    ChiswellTree.mk (k * g) ⟨(a : Λ) + l (k * g) - l g, add_sub_mem_Icc_of_lt l (lt_of_not_ge h)⟩

/-- Equivariance of distances from vertices: `d(h, k • x) = d(k⁻¹ * h, x)`. -/
private theorem chiswellMetric_vertex_smulMk (k h g : G) (a : Icc (0 : Λ) (l g)) :
    l.chiswellMetric (vertex l h) (smulMk l k g a) =
      l.chiswellMetric (vertex l (k⁻¹ * h)) (ChiswellTree.mk g a) := by
  have u₁ := l.min_map_add_map_sub_map_le (k⁻¹ * h) k⁻¹ g
  have u₂ := l.min_map_add_map_sub_map_le k⁻¹ (k⁻¹ * h) g
  have u₃ := l.min_map_add_map_sub_map_le k⁻¹ g (k⁻¹ * h)
  rw [doubleGromov_comm l (k⁻¹ * h) k⁻¹] at u₁
  rw [doubleGromov_comm l g (k⁻¹ * h)] at u₃
  have e₁ : l k⁻¹ + l (k⁻¹ * h) - l (k⁻¹⁻¹ * (k⁻¹ * h)) = l k + l (k⁻¹ * h) - l h := by
    simp [← mul_assoc]
  have e₂ : l k⁻¹ + l g - l (k⁻¹⁻¹ * g) = l k + l g - l (k * g) := by simp
  have e₃ : l h + l k - l (h⁻¹ * k) = l h + l k - l (k⁻¹ * h) := by
    rw [← map_inv_eq_map l (h⁻¹ * k), mul_inv_rev, inv_inv]
  have e₄ : l h + l (k * g) - l (h⁻¹ * (k * g)) =
      (l (k⁻¹ * h) + l g - l ((k⁻¹ * h)⁻¹ * g)) + l h + l (k * g) - l (k⁻¹ * h) - l g := by
    simp only [mul_inv_rev, inv_inv, mul_assoc]
    grind
  rw [chiswellMetric_vertex_mk, smulMk]
  split_ifs with hbranch
  · rw [chiswellMetric_vertex_mk]
    simp only [two_nsmul] at hbranch ⊢
    grind
  · rw [chiswellMetric_vertex_mk]
    simp only [two_nsmul] at hbranch ⊢
    grind

private theorem smulMk_congr (k : G) {g f : G} {a : Icc (0 : Λ) (l g)} {b : Icc (0 : Λ) (l f)}
    (hab : (a : Λ) = b) (hle : ((a : Λ) : DivisibleHull Λ) ≤ l.gromovProduct g f) :
    smulMk l k g a = smulMk l k f b :=
  eq_of_forall_chiswellMetric_vertex l fun h => by
    rw [chiswellMetric_vertex_smulMk, chiswellMetric_vertex_smulMk, mk_eq_mk_iff.2 ⟨hab, hle⟩]

namespace ChiswellTree

variable {l}

/-- Left multiplication by `G` on `l.ChiswellTree`. -/
protected def smul (k : G) : l.ChiswellTree → l.ChiswellTree :=
  lift (smulMk l k) fun _ _ _ _ => smulMk_congr l k

instance : SMul G l.ChiswellTree :=
  ⟨ChiswellTree.smul⟩

private theorem smul_mk (k g : G) (a : Icc (0 : Λ) (l g)) : k • mk g a = smulMk l k g a :=
  lift_mk (smulMk l k) (fun _ _ _ _ => smulMk_congr l k) g a

private theorem chiswellMetric_vertex_smul (k h : G) (x : l.ChiswellTree) :
    l.chiswellMetric (vertex l h) (k • x) = l.chiswellMetric (vertex l (k⁻¹ * h)) x := by
  induction x with | mk g a => rw [smul_mk, chiswellMetric_vertex_smulMk]

instance instMulAction : MulAction G l.ChiswellTree where
  one_smul x := by
    refine eq_of_forall_chiswellMetric_vertex l fun h => ?_
    rw [chiswellMetric_vertex_smul, inv_one, one_mul]
  mul_smul k₁ k₂ x := by
    refine eq_of_forall_chiswellMetric_vertex l fun h => ?_
    rw [chiswellMetric_vertex_smul, chiswellMetric_vertex_smul, chiswellMetric_vertex_smul,
      mul_inv_rev, mul_assoc]

/-- Left multiplication by `k : G` on the class of `(g, a)` in the initial branch
`2 • a ≤ l k + l g - l (k * g)`, which folds onto `[0, l k]` toward `k`. -/
@[simp]
theorem smul_mk_of_two_nsmul_le {k g : G} {a : Icc (0 : Λ) (l g)}
    (h : 2 • (a : Λ) ≤ l k + l g - l (k * g)) :
    k • mk g a = mk k ⟨l k - (a : Λ), by exact sub_mem_Icc_of_two_nsmul_le l h⟩ := by
  rw [smul_mk, smulMk, dite_eq_left h]

/-- Left multiplication by `k : G` on the class of `(g, a)` beyond the branch point,
`l k + l g - l (k * g) < 2 • a`, which runs along `[0, l (k * g)]` toward `k * g`. -/
@[simp]
theorem smul_mk_of_lt {k g : G} {a : Icc (0 : Λ) (l g)}
    (h : l k + l g - l (k * g) < 2 • (a : Λ)) :
    k • mk g a = mk (k * g) ⟨(a : Λ) + l (k * g) - l g, by exact add_sub_mem_Icc_of_lt l h⟩ := by
  rw [smul_mk, smulMk, dite_eq_right h.not_ge]

/-- Acting by `g : G` sends the root of Chiswell's tree to the class of `(g, l g)`. -/
theorem smul_root (g : G) :
    g • root l = mk g ⟨l g, apply_nonneg l g, le_rfl⟩ := by
  rw [root, smul_mk_of_two_nsmul_le (by simp)]
  simp

end ChiswellTree

/-- The distance between the root and its translate by `g` in Chiswell's tree is `l g`. -/
@[simp]
theorem chiswellMetric_root_smul (g : G) :
    l.chiswellMetric (root l) (g • root l) = l g := by
  rw [ChiswellTree.smul_root, chiswellMetric_root_mk]

private theorem chiswellMetric_smulMk_smulMk (k g f : G) (s : Icc (0 : Λ) (l g))
    (t : Icc (0 : Λ) (l f)) :
    l.chiswellMetric (smulMk l k g s) (smulMk l k f t) =
      l.chiswellMetric (ChiswellTree.mk g s) (ChiswellTree.mk f t) := by
  obtain ⟨s, hs₀, hs⟩ := s
  obtain ⟨t, ht₀, ht⟩ := t
  have u₁ := l.min_map_add_map_sub_map_le g k⁻¹ f
  have u₂ := l.min_map_add_map_sub_map_le k⁻¹ g f
  have u₃ := l.min_map_add_map_sub_map_le k⁻¹ f g
  rw [doubleGromov_comm l g k⁻¹] at u₁
  rw [doubleGromov_comm l f g] at u₃
  have e₁ : l k⁻¹ + l g - l (k⁻¹⁻¹ * g) = l k + l g - l (k * g) := by simp
  have e₂ : l k⁻¹ + l f - l (k⁻¹⁻¹ * f) = l k + l f - l (k * f) := by simp
  have ekf : l k + l (k * f) - l (k⁻¹ * (k * f)) = l k + l (k * f) - l f := by simp [← mul_assoc]
  have ekg : l (k * g) + l k - l ((k * g)⁻¹ * k) = l (k * g) + l k - l g := by
    rw [doubleGromov_comm l (k * g) k, add_comm (l k)]
    simp [← mul_assoc]
  have ekgf : l (k * g) + l (k * f) - l ((k * g)⁻¹ * (k * f)) =
      (l g + l f - l (g⁻¹ * f)) + l (k * g) + l (k * f) - l g - l f := by
    simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    grind
  have hkk : l k + l k - l (k⁻¹ * k) = 2 • l k := by simp [two_nsmul]
  rw [smulMk, smulMk]
  split_ifs with hp hq hq
  · simp only [chiswellMetric_mk_mk, two_nsmul] at hp hq hkk ⊢
    grind
  · simp only [chiswellMetric_mk_mk, two_nsmul] at hp hq ⊢
    grind
  · simp only [chiswellMetric_mk_mk, two_nsmul] at hp hq ⊢
    grind
  · simp only [chiswellMetric_mk_mk, two_nsmul] at hp hq ⊢
    grind

/-- `G` acts on `l.ChiswellTree` by isometries of `l.chiswellMetric`. -/
theorem isIsometricAction_chiswellMetric : l.chiswellMetric.IsIsometricAction G :=
  l.chiswellMetric.isIsometricAction_iff.2 fun k x y => by
    induction x with | mk g a =>
    induction y with | mk f b =>
    rw [smul_mk, smul_mk, chiswellMetric_smulMk_smulMk]

/-! ### Geodesicity and the `Λ`-tree property -/

/-- Chiswell's metric `l.chiswellMetric` is geodesic (without assuming axiom (L4)). -/
theorem isGeodesic_chiswellMetric : l.chiswellMetric.IsGeodesic :=
  PseudoMetric.isGeodesic_spannedMetric l.min_toPseudoMetric_le

/-- `l.chiswellMetric` makes `l.ChiswellTree` a `Λ`-tree if and only if the Gromov products of `l`
lie in `Λ`. -/
theorem isTree_chiswellMetric_iff :
    l.chiswellMetric.IsTree ↔
      ∀ g f : G, ∃ c : Λ, (c : DivisibleHull Λ) = l.gromovProduct g f := by
  refine (PseudoMetric.isTree_spannedMetric_iff l.min_toPseudoMetric_le).trans ?_
  simp [even_iff_exists_two_nsmul, coe_eq_gromovProduct_iff, eq_comm]

/-- **Chiswell's theorem**, the metric part: the tree of a Lyndon length function whose Gromov
products lie in `Λ`, axiom (L4), is a `Λ`-tree. -/
theorem isTree_chiswellMetric
    (hl : ∀ g f, ∃ c : Λ, (c : DivisibleHull Λ) = l.gromovProduct g f) :
    l.chiswellMetric.IsTree :=
  l.isTree_chiswellMetric_iff.2 hl

/-- At `ChiswellTree.root l`, the based length function of any `Λ`-tree and isometric action
witnesses on `l.ChiswellTree` is `l` itself. -/
@[simp]
theorem basedLength_chiswellTree_root {hd : l.chiswellMetric.IsTree}
    {hG : l.chiswellMetric.IsIsometricAction G} :
    hd.basedLength hG (root l) = l := by
  ext g
  simp

/-- When `l` satisfies (L4), the action of `G` on `l.ChiswellTree` is free if and only if `l` is a
free Lyndon length function. -/
theorem isFreeAction_chiswellTree_iff
    (hl : ∀ g f : G, ∃ c : Λ, (c : DivisibleHull Λ) = l.gromovProduct g f) :
    LambdaMetric.IsFreeAction G l.ChiswellTree ↔ l.IsFree := by
  rw [← (l.isTree_chiswellMetric hl).isFree_basedLength_iff l.isIsometricAction_chiswellMetric
    (root l), l.basedLength_chiswellTree_root]

/-! ### Universal equivariant isometric embedding and Chiswell's theorem -/

section Embed

variable {l} {X : Type*} [MulAction G X] {d : LambdaMetric Λ X}
  (hd : d.IsTree) (hG : d.IsIsometricAction G) (x₀ : X) (hlen : hd.basedLength hG x₀ = l)
include hd hG hlen

private theorem exists_mem_segment_dist_eq (g : G) (a : Icc (0 : Λ) (l g)) :
    ∃ u ∈ hd.segment x₀ (g • x₀), d x₀ u = a := by
  have ha : (a : Λ) ≤ d x₀ (g • x₀) := by simpa [← hlen] using a.property.2
  exact (hd.isSegment_segment x₀ (g • x₀)).exists_dist_eq
    (hd.left_mem_segment x₀ _) (hd.right_mem_segment x₀ _) a.property.1 ha

private noncomputable def embedMk (g : G) (a : Icc (0 : Λ) (l g)) : X :=
  (exists_mem_segment_dist_eq hd hG x₀ hlen g a).choose

private theorem embedMk_mem_segment (g : G) (a : Icc (0 : Λ) (l g)) :
    embedMk hd hG x₀ hlen g a ∈ hd.segment x₀ (g • x₀) :=
  (exists_mem_segment_dist_eq hd hG x₀ hlen g a).choose_spec.1

private theorem dist_embedMk (g : G) (a : Icc (0 : Λ) (l g)) :
    d x₀ (embedMk hd hG x₀ hlen g a) = a :=
  (exists_mem_segment_dist_eq hd hG x₀ hlen g a).choose_spec.2

private theorem dist_embedMk_embedMk (g f : G) (a : Icc (0 : Λ) (l g)) (b : Icc (0 : Λ) (l f)) :
    d (embedMk hd hG x₀ hlen g a) (embedMk hd hG x₀ hlen f b) =
      l.chiswellMetric (ChiswellTree.mk g a) (ChiswellTree.mk f b) := by
  rw [hd.dist_of_mem_segment (embedMk_mem_segment hd hG x₀ hlen g a)
    (embedMk_mem_segment hd hG x₀ hlen f b), dist_embedMk, dist_embedMk,
    ← hG.dist_inv_mul_smul]
  have hg : d x₀ (g • x₀) = l g := by simp [← hlen]
  have hf : d x₀ (f • x₀) = l f := by simp [← hlen]
  have hgf : d x₀ ((g⁻¹ * f) • x₀) = l (g⁻¹ * f) := by simp [← hlen]
  rw [hg, hf, hgf, chiswellMetric_mk_mk]

/-- For any isometric action of `G` on a `Λ`-tree `X` with base point `x₀` whose based length
function is `l`, `l.ChiswellTree` embeds `G`-equivariantly and isometrically into `X`, sending
`ChiswellTree.root l` to `x₀` and having range `⋃ g : G, [x₀, g • x₀]`. -/
noncomputable def chiswellEmbed : l.ChiswellTree → X :=
  ChiswellTree.lift (embedMk hd hG x₀ hlen) fun _ _ _ _ hab hle =>
    d.eq_zero_iff.1 <| (dist_embedMk_embedMk hd hG x₀ hlen _ _ _ _).trans <|
      l.chiswellMetric.eq_zero_iff.2 <| mk_eq_mk_iff.2 ⟨hab, hle⟩

private theorem chiswellEmbed_mk (g : G) (a : Icc (0 : Λ) (l g)) :
    chiswellEmbed hd hG x₀ hlen (ChiswellTree.mk g a) = embedMk hd hG x₀ hlen g a :=
  lift_mk ..

@[simp]
theorem dist_chiswellEmbed (x y : l.ChiswellTree) :
    d (chiswellEmbed hd hG x₀ hlen x) (chiswellEmbed hd hG x₀ hlen y) =
      l.chiswellMetric x y := by
  induction x with | mk g a
  induction y with | mk f b
  rw [chiswellEmbed_mk, chiswellEmbed_mk, dist_embedMk_embedMk]

theorem chiswellEmbed_injective : Function.Injective (chiswellEmbed hd hG x₀ hlen) := fun x y h =>
  l.chiswellMetric.eq_zero_iff.1 <| by rw [← dist_chiswellEmbed hd hG x₀ hlen, h, d.refl]

private theorem chiswellEmbed_vertex (h : G) :
    chiswellEmbed hd hG x₀ hlen (vertex l h) = h • x₀ := by
  rw [vertex, chiswellEmbed_mk]
  refine hd.eq_of_mem_segment_of_dist_eq (embedMk_mem_segment hd hG x₀ hlen h _)
    (hd.right_mem_segment x₀ (h • x₀)) ?_
  rw [dist_embedMk]
  simp [← hlen]

@[simp]
theorem chiswellEmbed_root : chiswellEmbed hd hG x₀ hlen (root l) = x₀ := by
  have hv : vertex l 1 = root l := mk_eq_mk_iff.2 ⟨map_one_eq_zero l, by simp⟩
  rw [← hv, chiswellEmbed_vertex, one_smul]

@[simp]
theorem chiswellEmbed_smul (k : G) (x : l.ChiswellTree) :
    chiswellEmbed hd hG x₀ hlen (k • x) = k • chiswellEmbed hd hG x₀ hlen x := by
  set u := chiswellEmbed hd hG x₀ hlen x
  have hdist (h : G) : d (h • x₀) (k • u) = d (h • x₀) (chiswellEmbed hd hG x₀ hlen (k • x)) := by
    calc d (h • x₀) (k • u)
      _ = d ((k⁻¹ * h) • x₀) u := by rw [← hG.dist_smul_smul k⁻¹, inv_smul_smul, mul_smul]
      _ = l.chiswellMetric (vertex l (k⁻¹ * h)) x := by
        rw [← chiswellEmbed_vertex hd hG x₀ hlen (k⁻¹ * h), dist_chiswellEmbed]
      _ = l.chiswellMetric (vertex l h) (k • x) := (chiswellMetric_vertex_smul k h x).symm
      _ = d (h • x₀) (chiswellEmbed hd hG x₀ hlen (k • x)) := by
        rw [← chiswellEmbed_vertex hd hG x₀ hlen h, dist_chiswellEmbed]
  -- `k • x` is the class of a pair `(q, b)`, so its image is determined by the distances to `x₀`
  -- and to `q • x₀`.
  revert hdist
  generalize k • x = y
  intro hdist
  induction y with | mk q b
  rw [chiswellEmbed_mk] at hdist ⊢
  set v := embedMk hd hG x₀ hlen q b
  have h₁ : d x₀ (k • u) = d x₀ v := by simpa only [one_smul] using hdist 1
  have h₂ : d (k • u) (q • x₀) = d v (q • x₀) := by
    rw [d.symm (k • u), d.symm v, hdist q]
  have hmem : k • u ∈ hd.segment x₀ (q • x₀) := by
    rw [hd.mem_segment_iff, h₁, h₂]
    exact (hd.isSegment_segment x₀ (q • x₀)).dist_add_dist
      (embedMk_mem_segment hd hG x₀ hlen q b)
  exact (hd.eq_of_mem_segment_of_dist_eq hmem (embedMk_mem_segment hd hG x₀ hlen q b) h₁).symm

/-- The image of `ChiswellTree.mk g a` under `chiswellEmbed` lies on the segment `[x₀, g • x₀]`. -/
theorem chiswellEmbed_mk_mem_segment (g : G) (a : Icc (0 : Λ) (l g)) :
    chiswellEmbed hd hG x₀ hlen (ChiswellTree.mk g a) ∈ hd.segment x₀ (g • x₀) := by
  rw [chiswellEmbed_mk]
  exact embedMk_mem_segment hd hG x₀ hlen g a

/-- `chiswellEmbed` is the unique `G`-equivariant isometric map `l.ChiswellTree → X` sending
`ChiswellTree.root l` to `x₀`. -/
theorem chiswellEmbed_unique {f : l.ChiswellTree → X}
    (hf_dist : ∀ x y : l.ChiswellTree, d (f x) (f y) = l.chiswellMetric x y)
    (hf_root : f (root l) = x₀)
    (hf_smul : ∀ (g : G) (x : l.ChiswellTree), f (g • x) = g • f x) :
    f = chiswellEmbed hd hG x₀ hlen := by
  ext x
  induction x with | mk g a =>
  have hfx₀ : d x₀ (f (ChiswellTree.mk g a)) = a := by
    rw [← hf_root, hf_dist, chiswellMetric_root_mk]
  have hfg : d (f (ChiswellTree.mk g a)) (g • x₀) = l g - a := by
    rw [← hf_root, ← hf_smul, hf_dist, ChiswellTree.smul_root, chiswellMetric_mk_mk_self,
      abs_sub_comm, abs_of_nonneg (sub_nonneg.2 a.property.2)]
  have hmem : f (ChiswellTree.mk g a) ∈ hd.segment x₀ (g • x₀) := by
    rw [hd.mem_segment_iff, hfx₀, hfg]
    have hg : d x₀ (g • x₀) = l g := by simp [← hlen]
    rw [hg, add_sub_cancel]
  refine hd.eq_of_mem_segment_of_dist_eq hmem (chiswellEmbed_mk_mem_segment hd hG x₀ hlen g a) ?_
  have hemb := dist_chiswellEmbed hd hG x₀ hlen (root l) (ChiswellTree.mk g a)
  rw [chiswellEmbed_root, chiswellMetric_root_mk] at hemb
  exact hfx₀.trans hemb.symm

/-- The range of `chiswellEmbed` is the union of the segments `[x₀, g • x₀]` in `X`. -/
theorem range_chiswellEmbed :
    range (chiswellEmbed hd hG x₀ hlen) = ⋃ g : G, hd.segment x₀ (g • x₀) := by
  refine Set.ext fun u => ?_
  simp only [mem_range, mem_iUnion]
  refine ⟨?_, fun ⟨g, hu⟩ => ?_⟩
  · rintro ⟨x, rfl⟩
    induction x with | mk g a => exact ⟨g, chiswellEmbed_mk_mem_segment hd hG x₀ hlen g a⟩
  · have hs : d x₀ u ≤ l g := by
      have hsum := (hd.isSegment_segment x₀ (g • x₀)).dist_add_dist hu
      have hg : d x₀ (g • x₀) = l g := by simp [← hlen]
      have hnn := d.nonneg u (g • x₀)
      grind
    refine ⟨ChiswellTree.mk g ⟨d x₀ u, d.nonneg x₀ u, hs⟩, ?_⟩
    rw [chiswellEmbed_mk]
    exact hd.eq_of_mem_segment_of_dist_eq (embedMk_mem_segment hd hG x₀ hlen g _) hu
      (dist_embedMk hd hG x₀ hlen g _)

end Embed

/-- Chiswell's theorem on based length functions: a Lyndon length function `l : LyndonLength G Λ` is
the based length function of an isometric action of `G` on a `Λ`-tree if and only if its Gromov
products lie in `Λ` (axiom (L4)). -/
theorem exists_basedLength_eq_iff :
    (∃ (X : Type (max u v)) (_ : MulAction G X) (d : LambdaMetric Λ X) (hd : d.IsTree)
      (hG : d.IsIsometricAction G) (x : X), hd.basedLength hG x = l) ↔
      ∀ g f : G, ∃ c : Λ, (c : DivisibleHull Λ) = l.gromovProduct g f :=
  ⟨fun ⟨_, _, _, hd, hG, x, hlen⟩ => hlen ▸ hd.exists_coe_eq_gromovProduct_basedLength hG x,
    fun hl => ⟨l.ChiswellTree, inferInstance, l.chiswellMetric, l.isTree_chiswellMetric hl,
      l.isIsometricAction_chiswellMetric, root l, l.basedLength_chiswellTree_root⟩⟩

/-- Chiswell's theorem on free length functions: a group `G` has a free `Λ`-valued Lyndon length
function if and only if `G` acts freely by isometries on a `Λ`-tree. -/
theorem exists_isFree_iff (G : Type u) (Λ : Type v) [Group G] [AddCommGroup Λ] [LinearOrder Λ]
    [IsOrderedAddMonoid Λ] :
    (∃ l : LyndonLength G Λ, l.IsFree) ↔
      ∃ (X : Type (max u v)) (_ : MulAction G X) (d : LambdaMetric Λ X),
        d.IsTree ∧ d.IsIsometricAction G ∧ LambdaMetric.IsFreeAction G X := by
  refine ⟨fun ⟨l, hl⟩ => ⟨l.ChiswellTree, inferInstance, l.chiswellMetric,
    l.isTree_chiswellMetric hl.exists_coe_eq_gromovProduct, l.isIsometricAction_chiswellMetric,
    (l.isFreeAction_chiswellTree_iff hl.exists_coe_eq_gromovProduct).2 hl⟩, ?_⟩
  rintro ⟨X, _, d, hd, hG, hfree⟩
  obtain ⟨x⟩ := hd.nonempty
  exact ⟨hd.basedLength hG x, (hd.isFree_basedLength_iff hG x).2 hfree⟩

end TauCeti.LyndonLength
