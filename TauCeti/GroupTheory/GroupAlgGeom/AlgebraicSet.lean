/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Data.ZMod.Defs
public import TauCeti.GroupTheory.GroupAlgGeom.VarSubgroup
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import TauCeti.GroupTheory.FreeGroup.Centralizer
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Order.Concept

/-!
# Algebraic sets, ideals and radicals over a group

Let `H` be a group receiving the coefficients `G` through `ι : G →* H`. A system of equations
over `G` in the variables `X` is a subset `S ⊆ G[X]`, and its solutions in `H` form the
*algebraic set* `V_H(S) ⊆ H^X`. Conversely the equations vanishing on a set of points
`Y ⊆ H^X` form a normal subgroup `I_H(Y)` of `G[X]`, the *ideal* of `Y`. These two operations are
the upper and lower polars of the relation `eval ι v s = 1`, so they form an antitone Galois
connection. The *radical* `Rad_H(S) = I_H(V_H(S))` of `S` is the largest
system with the same solutions as `S`; it contains the normal closure of `S`, generally strictly.

The radical genuinely depends on the group `H` in which the solutions are taken, and differs from
the normal closure: over a torsion-free `H` with injective coefficients, the radical of the
one-variable system `x ^ n = 1` (`n ≠ 0`) is the normal closure of `x`, which does not lie in the
normal closure of `x ^ n` when `n ≠ 1`.

For quotients of `G[X]`, coordinate groups `G_{R(S)} = G[X] ⧸ Rad_H(S)`, and system groups
`G_S = G[X] ⧸ ncl(S)`, see `TauCeti.GroupTheory.GroupAlgGeom.CoordGroup`.

## Main definitions

* `TauCeti.GroupAlgGeom.V ι S`: the algebraic set `V_H(S)` of a system `S ⊆ G[X]`.
* `TauCeti.GroupAlgGeom.I ι Y`: the ideal `I_H(Y)`, a normal subgroup of `G[X]`.
* `TauCeti.GroupAlgGeom.Rad ι S`: the radical `Rad_H(S) = I_H(V_H(S))`.

## Main results

* `TauCeti.GroupAlgGeom.galoisConnection_V_I`: `V` and `I` form an antitone Galois connection.
* `TauCeti.GroupAlgGeom.V_normalClosure`, `TauCeti.GroupAlgGeom.normalClosure_le_Rad`: a system
  and its normal closure have the same solutions, so `ncl(S) ≤ Rad_H(S)`.
* `TauCeti.GroupAlgGeom.V_I_V`: `V(I(V(S))) = V(S)`.
* `TauCeti.GroupAlgGeom.preimage_wordMap_V`: inverse images of algebraic sets under word maps
  are algebraic.
* `TauCeti.GroupAlgGeom.mem_V_congr`,
  `TauCeti.GroupAlgGeom.update_mem_V_iff_of_occurrences_eq_zero`: solution-set membership depends
  only on the coordinates of variables that occur in the equations.
* `TauCeti.GroupAlgGeom.exists_finite_V_eq_of_finite`,
  `TauCeti.GroupAlgGeom.exists_subsingleton_V_eq`: with finitely many points, every system has a
  finite subsystem with the same solutions; with at most one point, for instance with no
  variables, a single equation suffices.
* `TauCeti.GroupAlgGeom.exists_empty_eq_V_iff`: the empty set is algebraic exactly when some
  coefficient remains nontrivial in `H`.
* `TauCeti.GroupAlgGeom.mul_inv_mul_mem_V`, `TauCeti.GroupAlgGeom.not_exists_pair_eq_V`: in a
  commutative group an algebraic set is closed under `(u, v, w) ↦ u * v⁻¹ * w`, so two tuples with
  different squares do not form an algebraic set.
* `TauCeti.GroupAlgGeom.I_singleton_comp`: the ideal of a point with coordinates `ι (g x)` is the
  normal closure of the equations `x (g x)⁻¹`, for injective `ι`.
* `TauCeti.GroupAlgGeom.Rad_range_inr_of_mul_inv_inl`: the system `x (g x)⁻¹`, `x ∈ X`, is radical
  for injective `ι`.
* `TauCeti.GroupAlgGeom.V_eq_empty_of_inl_mem`, `TauCeti.GroupAlgGeom.Rad_eq_top_of_V_eq_empty`:
  a system containing a constant that is nontrivial in `H` has no solutions, and its radical is
  everything.
* `TauCeti.GroupAlgGeom.Rad_pow_eq_normalClosure`,
  `TauCeti.GroupAlgGeom.normalClosure_pow_ne_normalClosure`: over a torsion-free `H` with
  injective coefficients, the radical of `x ^ n` (`n ≠ 0`) is the normal closure of `x`, which
  differs from that of `x ^ n` when `n ≠ 1`.
* `TauCeti.GroupAlgGeom.Rad_pow_mul_inl_pow_eq_normalClosure`,
  `TauCeti.GroupAlgGeom.inr_of_mul_inl_notMem_normalClosure_pow_mul_inl`: over a group `H` with
  unique roots and injective coefficients, the radical of the one-variable equation
  `x ^ n * b ^ n` (`n ≠ 0`) is the normal closure of `x * b`. For `n ≠ 1`, the element `x * b`
  does not lie in the normal closure of `x ^ n * d`, whatever the coefficients `b` and `d`.
* `TauCeti.GroupAlgGeom.Rad_pow_eq_I_univ`, `TauCeti.GroupAlgGeom.inr_of_mem_Rad_pow_iff`: over a
  group `H` all of whose elements have `n`-th power `1`, every point solves `x ^ n = 1` and its
  radical is the ideal of all points; in general `x` lies in the radical of `x ^ n` exactly when
  `H` has no nonidentity element of `n`-th power `1`.
* `TauCeti.GroupAlgGeom.V_image_commutatorElement`,
  `TauCeti.GroupAlgGeom.V_singleton_commutatorElement_of`: centralizers of sets of coefficients
  are algebraic, cut out by the commutator equations `[x, m] = 1`; over a free group, the
  solutions of `[x, a] = 1` for a free generator `a` are the powers of `a`.

## References

* G. Baumslag, A. Myasnikov, V. Remeslennikov, *Algebraic geometry over groups I. Algebraic sets
  and ideal theory*, J. Algebra 219 (1999), §1 and §§3.1–3.4
  (Example 4 of §3.2 for algebraic sets in abelian groups).
* O. Kharlampovich, A. Myasnikov, *Implicit function theorem over free groups*, J. Algebra 290
  (2005), §2.4.
-/

public section

namespace TauCeti.GroupAlgGeom

open Monoid.Coprod Subgroup

variable {G H X : Type*} [Group G] [Group H]

variable (ι : G →* H)

/-! ### Algebraic sets and ideals -/

/-- The algebraic set `V_H(S) ⊆ H^X` of a system of equations `S ⊆ G[X]`: the points `v : X → H`
at which every equation of `S` evaluates to `1`. -/
def V (S : Set (GX G X)) : Set (X → H) := upperPolar (fun s v => eval ι v s = 1) S

/-- The ideal `I_H(Y)` of a set of points `Y ⊆ H^X`: the equations of `G[X]` vanishing at every
point of `Y`. It is a normal subgroup of `G[X]`. -/
def I (Y : Set (X → H)) : Subgroup (GX G X) where
  carrier := lowerPolar (fun s v => eval ι v s = 1) Y
  mul_mem' ha hb v hv := by simp [ha hv, hb hv]
  one_mem' _ _ := map_one _
  inv_mem' ha v hv := by simp [ha hv]

variable {ι} {S : Set (GX G X)} {Y : Set (X → H)} {v : X → H} {w : GX G X}

@[simp]
theorem mem_V : v ∈ V ι S ↔ ∀ s ∈ S, eval ι v s = 1 := Iff.rfl

@[simp]
theorem mem_I : w ∈ I ι Y ↔ ∀ v ∈ Y, eval ι v w = 1 := Iff.rfl

instance (Y : Set (X → H)) : (I ι Y).Normal where
  conj_mem w hw g v hv := by simp [(mem_I.1 hw) v hv]

/-- The ideal of `Y` is the intersection of the kernels of evaluation at the points of `Y`. -/
theorem I_eq_iInf_ker (Y : Set (X → H)) : I ι Y = ⨅ v ∈ Y, (eval ι v).ker := by
  ext w; simp

/-- A system vanishes on a set of points if and only if the points solve the system. -/
theorem subset_I_iff : S ⊆ I ι Y ↔ Y ⊆ V ι S :=
  subset_upperPolar_iff_subset_lowerPolar.symm

variable (ι) in
/-- Algebraic sets and ideals form an antitone Galois connection between systems of equations in
`G[X]` and sets of points in `H^X`. -/
theorem galoisConnection_V_I :
    GaloisConnection (fun S : Set (GX G X) => OrderDual.toDual (V ι S))
      (fun Y => (I ι (OrderDual.ofDual Y) : Set (GX G X))) :=
  gc_upperPolar_lowerPolar _

variable (ι) in
theorem V_antitone : Antitone (V ι : Set (GX G X) → Set (X → H)) := upperPolar_anti _

variable (ι) in
theorem I_antitone : Antitone (I ι : Set (X → H) → Subgroup (GX G X)) :=
  fun _ _ h => lowerPolar_anti _ h

theorem subset_V_I (Y : Set (X → H)) : Y ⊆ V ι (I ι Y) := subset_upperPolar_lowerPolar _ Y

/-- The algebraic set of the equations vanishing on an algebraic set is that algebraic set. -/
@[simp]
theorem V_I_V (S : Set (GX G X)) : V ι (I ι (V ι S)) = V ι S := upperPolar_lowerPolar_upperPolar _ S

@[simp]
theorem I_V_I (Y : Set (X → H)) : I ι (V ι (I ι Y)) = I ι Y :=
  SetLike.coe_injective (lowerPolar_upperPolar_lowerPolar _ Y)

@[simp]
theorem V_empty : V ι (∅ : Set (GX G X)) = Set.univ := upperPolar_empty _

@[simp]
theorem I_empty : I ι (∅ : Set (X → H)) = ⊤ :=
  SetLike.coe_injective ((lowerPolar_empty _).trans coe_top.symm)

@[simp]
theorem V_union (S T : Set (GX G X)) : V ι (S ∪ T) = V ι S ∩ V ι T := upperPolar_union _ S T

@[simp]
theorem V_iUnion {κ : Sort*} (S : κ → Set (GX G X)) : V ι (⋃ k, S k) = ⋂ k, V ι (S k) :=
  upperPolar_iUnion _ S

/-- Pulling an algebraic set back along a tuple of words substitutes those words into its
equations. -/
theorem preimage_wordMap_V {Y : Type*} (w : Y → GX G X) (S : Set (GX G Y)) :
    wordMap ι w ⁻¹' V ι S =
      V ι ((eval (inl : G →* GX G X) w) '' S) := by
  ext v
  simp only [Set.mem_preimage, mem_V, Set.mem_image]
  constructor
  · intro hv s hs
    obtain ⟨t, ht, rfl⟩ := hs
    rw [← MonoidHom.comp_apply, eval_comp_eval]
    exact hv t ht
  · intro hv t ht
    have := hv _ ⟨t, ht, rfl⟩
    rwa [← MonoidHom.comp_apply, eval_comp_eval] at this

/-- The inverse image of a solution set under the tuple word map is the solution set
of the image system. -/
theorem preimage_wordMap_V_eq_V_image {Y : Type*} (ι : G →* H)
    (σ : GHom (inl : G →* GX G Y) (inl : G →* GX G X))
    (T : Set (GX G Y)) :
    wordMap ι (fun y => σ (inr (FreeGroup.of y))) ⁻¹' V ι T = V ι (σ '' T) := by
  ext v; simp [eval_wordMap]

/-- A word map sends solutions to solutions of the inverse-image system. -/
theorem wordMap_mem_V {Y : Type*} (ι : G →* H)
    (σ : GHom (inl : G →* GX G Y) (inl : G →* GX G X))
    (S : Set (GX G X)) (v : X → H) (hv : v ∈ V ι S) :
    wordMap ι (fun y => σ (inr (FreeGroup.of y))) v ∈ V ι (σ ⁻¹' S) := by
  have h := (Set.ext_iff.mp (preimage_wordMap_V_eq_V_image ι σ (σ ⁻¹' S))) v
  exact h.mpr (V_antitone ι (Set.image_preimage_subset σ S) hv)

/-- When `σ` is surjective, a tuple solves `S` exactly when its word map solves the inverse-image
system. -/
theorem wordMap_mem_V_iff {Y : Type*} (ι : G →* H)
    (σ : GHom (inl : G →* GX G Y) (inl : G →* GX G X))
    (hσ : Function.Surjective σ) (S : Set (GX G X)) (v : X → H) :
    wordMap ι (fun y => σ (inr (FreeGroup.of y))) v ∈ V ι (σ ⁻¹' S) ↔ v ∈ V ι S := by
  simpa only [Set.mem_preimage, Set.image_preimage_eq S hσ] using
    (Set.ext_iff.mp (preimage_wordMap_V_eq_V_image ι σ (σ ⁻¹' S))) v

/-- For a surjective `σ`, a point `(v', w)` with `v'` the image of `v` under the word map of `σ`
solves the transformed system `sumExtend Y σ ⁻¹' T` exactly when `(v, w)` solves `T`. -/
theorem sumElim_wordMap_mem_V_preimage_iff {X' Y : Type*} (ι : G →* H)
    {σ : GHom (inl : G →* GX G X') (inl : G →* GX G X)} (hσ : Function.Surjective σ)
    {T : Set (GX G (X ⊕ Y))} {v : X → H} {w : Y → H} :
    Sum.elim (wordMap ι (fun x' => σ (inr (FreeGroup.of x'))) v) w ∈
        V ι (sumExtend Y σ ⁻¹' T) ↔ Sum.elim v w ∈ V ι T := by
  rw [← wordMap_sumExtend]
  exact wordMap_mem_V_iff ι (sumExtend Y σ) (sumExtend_surjective hσ) T _

/-- The singleton of a tuple of coefficients is the solution set of the equations specifying
all its coordinates. -/
theorem singleton_comp_eq_V (g : X → G) :
    ({(ι ∘ g : X → H)} : Set (X → H)) =
      V ι (Set.range fun x => inr (FreeGroup.of x) * (inl (g x))⁻¹) := by
  ext v
  simp only [Set.mem_singleton_iff, mem_V, Set.mem_range]
  constructor
  · rintro rfl s ⟨x, rfl⟩
    simp
  · intro hv
    funext x
    have hx := hv _ ⟨x, rfl⟩
    simpa only [Function.comp_apply, map_mul, map_inv, eval_inl, eval_inr_of,
      mul_inv_eq_one] using hx

/-- If a coefficient becomes trivial in `H`, every point is a solution of the equation with that
constant. -/
theorem V_singleton_inl_eq_univ {g : G} (hg : ι g = 1) :
    V ι ({inl g} : Set (GX G X)) = Set.univ := by
  ext v; simp [hg]

/-- If some coefficient remains nontrivial in `H`, an equation with that constant has no
solutions. -/
theorem V_singleton_inl_eq_empty {g : G} (hg : ι g ≠ 1) :
    V ι ({inl g} : Set (GX G X)) = ∅ := by
  ext v; simp [hg]

/-- A system containing a constant that remains nontrivial in `H` has no solutions. -/
theorem V_eq_empty_of_inl_mem {g : G} (hg : ι g ≠ 1) (hS : inl g ∈ S) : V ι S = ∅ :=
  Set.subset_empty_iff.1 <|
    (V_antitone ι (Set.singleton_subset_iff.2 hS)).trans (V_singleton_inl_eq_empty hg).subset

open scoped commutatorElement in
/-- A point solves the equation `[x, y] = 1` if and only if its coordinates at `x` and `y`
commute. -/
theorem mem_V_commutator_iff {x y : X} :
    v ∈ V ι {⁅(inr (FreeGroup.of x) : GX G X), inr (FreeGroup.of y)⁆} ↔ Commute (v x) (v y) := by
  simp [commutatorElement_eq_one_iff_commute]

/-- If a coefficient `c` remains nontrivial in `H`, an equation `u⁻¹ c u = 1` saying that a
conjugate of `c` is trivial has no solutions; `V_singleton_inl_eq_empty` is the case `u = 1`. In
particular, for a variable `z`, the equation `z⁻¹ c z = 1` has no solutions. -/
theorem V_singleton_inv_mul_inl_mul_eq_empty (u : GX G X) {c : G} (hc : ι c ≠ 1) :
    V ι {u⁻¹ * inl c * u} = ∅ := by
  ext v; simp [mul_eq_one_iff_eq_inv, hc]

/-- If no coefficient survives in `H`, the trivial tuple solves every system. -/
theorem one_mem_V (hι : ∀ g, ι g = 1) (S : Set (GX G X)) : (1 : X → H) ∈ V ι S := by
  obtain rfl : ι = 1 := MonoidHom.ext hι
  simp

/-- The empty set is algebraic exactly when some coefficient remains nontrivial in `H`. -/
theorem exists_empty_eq_V_iff :
    (∃ S : Set (GX G X), (∅ : Set (X → H)) = V ι S) ↔ ∃ g, ι g ≠ 1 := by
  refine ⟨?_, fun ⟨g, hg⟩ => ⟨{inl g}, (V_singleton_inl_eq_empty hg).symm⟩⟩
  rintro ⟨S, hS⟩
  by_contra! h
  exact Set.notMem_empty _ (hS ▸ one_mem_V h S)

/-- Over a trivial group every tuple solves every system. -/
theorem V_eq_univ_of_subsingleton [Subsingleton H] (S : Set (GX G X)) : V ι S = Set.univ :=
  Set.eq_univ_of_forall fun _ => mem_V.2 fun _ _ => Subsingleton.elim _ _

/-- Over a torsion-free group in which no coefficient survives, a system in at most one variable
with a nontrivial solution is solved by every tuple: each equation is then a power of the
variable. -/
theorem V_eq_univ_of_mem_of_ne_one [IsMulTorsionFree H] [Subsingleton X] (hι : ∀ g, ι g = 1)
    (hvS : v ∈ V ι S) (hv : v ≠ 1) : V ι S = Set.univ := by
  obtain rfl : ι = 1 := MonoidHom.ext hι
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hv
  -- Every word evaluates to a fixed power of the value of the variable.
  have key (u : X → H) : eval (1 : G →* H) u =
      (zpowersHom H (u x₀)).comp (eval 1 fun _ => Multiplicative.ofAdd 1) :=
    hom_ext (MonoidHom.ext fun g => by simp)
      (FreeGroup.ext_hom _ _ fun x => by simp [Subsingleton.elim x x₀])
  refine Set.eq_univ_of_forall fun u => mem_V.2 fun s hs => ?_
  have h := mem_V.1 hvS s hs
  rw [key, MonoidHom.comp_apply, zpowersHom_apply,
    IsMulTorsionFree.zpow_eq_one_iff_right hx₀] at h
  rw [key, MonoidHom.comp_apply, zpowersHom_apply, h, zpow_zero]

/-- In a commutative group an algebraic set is closed under `(u, v, w) ↦ u * v⁻¹ * w`, which
is the sense in which a nonempty algebraic set is a coset of a subgroup of tuples. -/
theorem mul_inv_mul_mem_V {A : Type*} [CommGroup A] {ι : G →* A} {u v w : X → A} (hu : u ∈ V ι S)
    (hv : v ∈ V ι S) (hw : w ∈ V ι S) : u * v⁻¹ * w ∈ V ι S :=
  mem_V.2 fun s hs => by
    simp [eval_mul_inv_mul, mem_V.1 hu s hs, mem_V.1 hv s hs, mem_V.1 hw s hs]

/-- In a commutative group a set of two tuples with different squares is not algebraic: an
algebraic set containing `a` and `b` also contains `a * b⁻¹ * a`. -/
theorem not_exists_pair_eq_V {A : Type*} [CommGroup A] (ι : G →* A) {a b : X → A}
    (hab : a ^ 2 ≠ b ^ 2) : ¬∃ S : Set (GX G X), ({a, b} : Set (X → A)) = V ι S := by
  rintro ⟨S, hS⟩
  have ha : a ∈ V ι S := hS ▸ Set.mem_insert a {b}
  have hb : b ∈ V ι S := hS ▸ Set.mem_insert_of_mem a rfl
  have h : a * b⁻¹ * a ∈ ({a, b} : Set (X → A)) := hS ▸ mul_inv_mul_mem_V ha hb ha
  rcases h with h | h
  · exact hab (by rw [mul_inv_eq_one.1 (mul_eq_right.1 h)])
  · have h' : a * a = b * b := by
      rw [← mul_inv_eq_iff_eq_mul, mul_right_comm]
      exact h
    exact hab (by rw [pow_two, pow_two, h'])

@[simp]
theorem I_union (Y Z : Set (X → H)) : I ι (Y ∪ Z) = I ι Y ⊓ I ι Z :=
  SetLike.coe_injective ((lowerPolar_union _ Y Z).trans (coe_inf (I ι Y) (I ι Z)).symm)

@[simp]
theorem I_iUnion {κ : Sort*} (Y : κ → Set (X → H)) : I ι (⋃ k, Y k) = ⨅ k, I ι (Y k) :=
  SetLike.coe_injective ((lowerPolar_iUnion _ Y).trans (coe_iInf (S := fun k => I ι (Y k))).symm)

/-- Conjugating an equation does not change its solutions. -/
@[simp]
theorem V_singleton_conj (u w : GX G X) : V ι {u * w * u⁻¹} = V ι {w} := by
  ext v; simp

/-- A system and its normal closure have the same solutions. -/
@[simp]
theorem V_normalClosure (S : Set (GX G X)) : V ι (normalClosure S : Set (GX G X)) = V ι S := by
  refine (V_antitone ι subset_normalClosure).antisymm fun v hv => ?_
  have : normalClosure S ≤ (eval ι v).ker := normalClosure_le_normal fun s hs => mem_V.1 hv s hs
  exact mem_V.2 fun s hs => this hs

/-- A `G`-homomorphism maps solutions of a system to solutions of the same system. -/
theorem GHom.comp_mem_V {K : Type*} [Group K] {κ : G →* K} (φ : GHom ι κ) (hv : v ∈ V ι S) :
    φ ∘ v ∈ V κ S :=
  mem_V.2 fun s hs => by rw [← map_eval, mem_V.1 hv s hs, map_one]

/-- Membership in `V ι T` depends only on the coordinates of the variables that occur in the
equations of `T`. -/
theorem mem_V_congr (ι : G →* H) {T : Set (GX G X)} {v v' : X → H}
    (h : ∀ w ∈ T, ∀ x, GX.occurrences x w ≠ 0 → v x = v' x) : v ∈ V ι T ↔ v' ∈ V ι T := by
  simp only [mem_V]; exact forall₂_congr fun w hw => by rw [GX.eval_congr ι (h w hw)]

/-- Updating a coordinate that occurs in no equation of `T` leaves membership in `V ι T`
unchanged. -/
theorem update_mem_V_iff_of_occurrences_eq_zero [DecidableEq X] (ι : G →* H) {T : Set (GX G X)}
    {x : X} (hx : ∀ w ∈ T, GX.occurrences x w = 0) (v : X → H) (c : H) :
    Function.update v x c ∈ V ι T ↔ v ∈ V ι T :=
  mem_V_congr ι fun w hw _ hy => Function.update_of_ne (by rintro rfl; exact hy (hx w hw)) c v

/-! ### Finite subsystems -/

/-- A map `m : G[X] → G'[Y]` together with a map of points `θ` compatible with
evaluation carries finite subsystems of `m(S)` with the same solutions back to finite subsystems
of `S` with the same solutions. -/
theorem exists_finite_V_eq_of_map {G' Y : Type*} [Group G'] {ι : G →* H} {ι' : G' →* H}
    (m : GX G X → GX G' Y) (θ : (X → H) → (Y → H))
    (hθ : ∀ v s, eval ι' (θ v) (m s) = eval ι v s) {S : Set (GX G X)}
    (h : ∃ T ⊆ m '' S, T.Finite ∧ V ι' T = V ι' (m '' S)) :
    ∃ S₀ ⊆ S, S₀.Finite ∧ V ι S₀ = V ι S := by
  obtain ⟨S₀, hS₀, hfin, hV⟩ := Set.exists_subset_image_finite_and.1 h
  have key (T : Set (GX G X)) : V ι T = θ ⁻¹' V ι' (m '' T) := by
    ext v
    simp [hθ]
  exact ⟨S₀, hS₀, hfin, by rw [key, key, hV]⟩

/-- If there are only finitely many points `X → H`, every system is equivalent to a finite
subsystem: one equation failing at each non-solution suffices. -/
theorem exists_finite_V_eq_of_finite {ι : G →* H} [Finite (X → H)] (S : Set (GX G X)) :
    ∃ S₀ ⊆ S, S₀.Finite ∧ V ι S₀ = V ι S := by
  have hw (v : ↥(V ι S)ᶜ) : ∃ s ∈ S, eval ι v s ≠ 1 := by
    have hv := v.property
    simpa only [Set.mem_compl_iff, mem_V, not_forall, exists_prop] using hv
  choose w hwS hw using hw
  have hsub : Set.range w ⊆ S := Set.range_subset_iff.2 hwS
  refine ⟨Set.range w, hsub, Set.finite_range w, (V_antitone ι hsub).antisymm' fun v hv => ?_⟩
  by_contra hvS
  exact hw ⟨v, hvS⟩ (mem_V.1 hv _ ⟨⟨v, hvS⟩, rfl⟩)

/-- If there is at most one point `X → H`, for instance when there are no variables, a single
equation suffices: a system with a solution is equivalent to the empty subsystem, and a system
without one is equivalent to any of its equations that fails at the point. -/
theorem exists_subsingleton_V_eq {ι : G →* H} [Subsingleton (X → H)] (S : Set (GX G X)) :
    ∃ S₀ ⊆ S, S₀.Subsingleton ∧ V ι S₀ = V ι S := by
  by_cases hS : ∃ s ∈ S, ∃ v, eval ι v s ≠ 1
  · obtain ⟨s, hs, v, hv⟩ := hS
    have hs₀ : V ι {s} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun u hu => hv (Subsingleton.elim v u ▸ mem_V.1 hu s rfl)
    refine ⟨{s}, Set.singleton_subset_iff.2 hs, Set.subsingleton_singleton, ?_⟩
    rw [hs₀, eq_comm, ← Set.subset_empty_iff, ← hs₀]
    exact V_antitone ι (Set.singleton_subset_iff.2 hs)
  · refine ⟨∅, Set.empty_subset S, Set.subsingleton_empty, ?_⟩
    simp only [not_exists, not_and, not_not] at hS
    rw [V_empty]
    exact (Set.eq_univ_of_forall fun v => mem_V.2 fun s hs => hS s hs v).symm

/-! ### Radicals -/

variable (ι) in
/-- The radical `Rad_H(S) = I_H(V_H(S))` of a system `S ⊆ G[X]` over `H`: the equations satisfied
by every solution of `S` in `H`. -/
def Rad (S : Set (GX G X)) : Subgroup (GX G X) := I ι (V ι S)

theorem Rad_def (S : Set (GX G X)) : Rad ι S = I ι (V ι S) := (rfl)

@[simp]
theorem mem_Rad : w ∈ Rad ι S ↔ ∀ v ∈ V ι S, eval ι v w = 1 := Iff.rfl

instance (S : Set (GX G X)) : (Rad ι S).Normal := inferInstanceAs (I ι (V ι S)).Normal

theorem subset_Rad (S : Set (GX G X)) : S ⊆ Rad ι S := subset_I_iff.2 subset_rfl

/-- The radical of `S` contains the normal closure of `S`. -/
theorem normalClosure_le_Rad (S : Set (GX G X)) : normalClosure S ≤ Rad ι S :=
  normalClosure_le_normal (subset_Rad S)

variable (ι) in
theorem Rad_monotone : Monotone (Rad ι : Set (GX G X) → Subgroup (GX G X)) :=
  fun _ _ h => I_antitone ι (V_antitone ι h)

@[simp]
theorem V_Rad (S : Set (GX G X)) : V ι (Rad ι S : Set (GX G X)) = V ι S := V_I_V S

/-- Taking radicals is idempotent. -/
@[simp]
theorem Rad_Rad (S : Set (GX G X)) : Rad ι (Rad ι S : Set (GX G X)) = Rad ι S := by
  rw [Rad_def, V_Rad, Rad_def]

/-- Conjugating an equation does not change its radical. -/
@[simp]
theorem Rad_singleton_conj (u w : GX G X) : Rad ι {u * w * u⁻¹} = Rad ι {w} := by
  rw [Rad_def, V_singleton_conj, Rad_def]

@[simp]
theorem Rad_normalClosure (S : Set (GX G X)) :
    Rad ι (normalClosure S : Set (GX G X)) = Rad ι S := by
  rw [Rad_def, V_normalClosure, Rad_def]

@[simp]
theorem Rad_empty : Rad ι (∅ : Set (GX G X)) = I ι Set.univ := by
  rw [Rad_def, V_empty]

/-- The radical of `S` is the whole of `G[X]` if and only if evaluation at every solution of `S` in
`H` is trivial. -/
theorem Rad_eq_top_iff : Rad ι S = ⊤ ↔ ∀ v ∈ V ι S, eval ι v = 1 := by
  simp only [eq_top_iff', mem_Rad, MonoidHom.ext_iff, MonoidHom.one_apply]
  exact ⟨fun h v hv w => h w v hv, fun h w v hv => h v hv w⟩

/-- The radical of a system without solutions in `H` is the whole of `G[X]`. -/
theorem Rad_eq_top_of_V_eq_empty (hS : V ι S = ∅) : Rad ι S = ⊤ := by
  rw [Rad_def, hS, I_empty]

variable (ι) in
/-- A word map between sets of points pulls equations vanishing on the target back to equations
vanishing on the source. -/
theorem I_le_comap_of_mapsTo_wordMap {Y : Type*} {s : Set (X → H)} {t : Set (Y → H)}
    {w : Y → GX G X} (hw : Set.MapsTo (wordMap ι w) s t) :
    I ι t ≤ (I ι s).comap (eval (inl : G →* GX G X) w) := by
  intro u hu
  rw [Subgroup.mem_comap, mem_I]
  intro v hv
  rw [← MonoidHom.comp_apply, eval_comp_eval]
  exact (mem_I.mp hu) _ (hw hv)

variable (ι) in
/-- A word map between algebraic sets pulls equations vanishing on the target back to
equations vanishing on the source. -/
theorem Rad_le_comap_of_mapsTo_wordMap {Y : Type*} (S : Set (GX G X)) (T : Set (GX G Y))
    (w : Y → GX G X) (hw : Set.MapsTo (wordMap ι w) (V ι S) (V ι T)) :
    Rad ι T ≤ (Rad ι S).comap (eval (inl : G →* GX G X) w) :=
  I_le_comap_of_mapsTo_wordMap ι hw

/-- The word homomorphism `σ` maps the radical of the inverse-image system into the
radical of the original system. -/
theorem Rad_preimage_le_comap {Y : Type*} (ι : G →* H)
    (σ : GHom (inl : G →* GX G Y) (inl : G →* GX G X)) (S : Set (GX G X)) :
    Rad ι (σ ⁻¹' S) ≤ (Rad ι S).comap σ.toMonoidHom := by
  have h := Rad_le_comap_of_mapsTo_wordMap ι S (σ ⁻¹' S)
    (fun y => σ (inr (FreeGroup.of y))) (fun v hv => wordMap_mem_V ι σ S v hv)
  have heval : eval (inl : G →* GX G X) (fun y => σ (inr (FreeGroup.of y))) =
      σ.toMonoidHom := eval_eq_of_comp_inl σ.comp_coeff
  rwa [heval] at h

/-- For injective coefficients, the ideal of a point `ι ∘ g` with coordinates in the image of `G`
is the normal closure of the equations `x (g x)⁻¹`, `x ∈ X`. -/
theorem I_singleton_comp (hι : Function.Injective ι) (g : X → G) :
    I ι {ι ∘ g} = normalClosure (Set.range fun x => inr (FreeGroup.of x) * (inl (g x))⁻¹) := by
  refine le_antisymm (fun w hw => ?_) (normalClosure_le_normal ?_)
  · -- Modulo the normal closure `N` of the equations `x (g x)⁻¹`, every element of `G[X]` is
    -- congruent to the coefficient given by evaluation at `g`.
    set N := normalClosure (Set.range fun x => inr (FreeGroup.of x) * (inl (g x))⁻¹)
    have hπ : QuotientGroup.mk' N =
        ((QuotientGroup.mk' N).comp inl).comp (eval (.id G) g) := by
      refine hom_ext (MonoidHom.ext fun _ => by simp) (FreeGroup.ext_hom _ _ fun x => ?_)
      have : inr (FreeGroup.of x) * (inl (g x))⁻¹ ∈ N := subset_normalClosure ⟨x, rfl⟩
      simpa [QuotientGroup.eq_iff_div_mem, div_eq_mul_inv] using this
    have hw : eval (.id G) g w = 1 := by
      apply hι
      rw [map_one, ← MonoidHom.comp_apply, MonoidHom.comp_eval, MonoidHom.comp_id]
      exact mem_I.1 hw _ rfl
    rw [← QuotientGroup.eq_one_iff (N := N), ← QuotientGroup.mk'_apply, hπ]
    simp [hw]
  · rintro _ ⟨x, rfl⟩ v rfl
    simp

/-- For injective coefficients, the system of equations `x (g x)⁻¹`, `x ∈ X`, whose only solution
is the point `ι ∘ g`, is radical: its radical is its normal closure. -/
theorem Rad_range_inr_of_mul_inv_inl (hι : Function.Injective ι) (g : X → G) :
    Rad ι (Set.range fun x => inr (FreeGroup.of x) * (inl (g x))⁻¹) =
      normalClosure (Set.range fun x => inr (FreeGroup.of x) * (inl (g x))⁻¹) := by
  rw [Rad_def, ← singleton_comp_eq_V, I_singleton_comp hι]

/-- For injective coefficients, the radical of the one-variable equation `x * b = 1` is its
normal closure: the quotient `G[x] ⧸ ncl(x b)` is `G` itself. -/
theorem Rad_inr_of_mul_inl [Subsingleton X] (hι : Function.Injective ι) (x : X) (b : G) :
    Rad ι {(inr (FreeGroup.of x) : GX G X) * inl b} =
      normalClosure {inr (FreeGroup.of x) * inl b} := by
  have := uniqueOfSubsingleton x
  simpa [Set.range_unique, Subsingleton.elim default x] using
    Rad_range_inr_of_mul_inv_inl hι fun _ : X => b⁻¹

/-- For injective coefficients, the radical of the one-variable equation `x = 1` is its normal
closure. -/
theorem Rad_singleton_inr_of [Subsingleton X] (hι : Function.Injective ι) (x : X) :
    Rad ι {(inr (FreeGroup.of x) : GX G X)} = normalClosure {inr (FreeGroup.of x)} := by
  simpa using Rad_inr_of_mul_inl hι x 1

/-! ### The radical is not the normal closure -/

section Pow

open FreeGroup

/-- Over a group `H` without nonidentity elements of `n`-th power `1` (for instance, a
torsion-free group and `n ≠ 0`) and with injective coefficients, the radical of the one-variable
equation `x ^ n = 1` is the normal closure of `x`. -/
theorem Rad_pow_eq_normalClosure (hι : Function.Injective ι) {n : ℕ}
    (hH : ∀ h : H, h ^ n = 1 → h = 1) :
    Rad ι {(inr (of ()) : GX G Unit) ^ n} = normalClosure {inr (of ())} := by
  have hV : V ι {(inr (of ()) : GX G Unit) ^ n} = {ι ∘ fun _ => 1} := by
    ext v
    simp only [mem_V, Set.mem_singleton_iff, forall_eq, map_pow, eval_inr, lift_apply_of,
      funext_iff, Unique.forall_iff]
    simp only [Function.comp_apply, PUnit.default_eq_unit]
    exact ⟨fun h => (hH _ h).trans ι.map_one.symm, fun h => by simp [h]⟩
  rw [Rad_def, hV, I_singleton_comp hι]
  simp [Set.range_unique]

/-- In a group `H` with unique roots, the equation `u ^ n * w ^ n = 1` (`n ≠ 0`) in two words `u`
and `w` has the same solutions as `u * w = 1`: the only `n`-th root of `(w ^ n)⁻¹` is `w⁻¹`. -/
theorem V_pow_mul_pow [HasUniqueRoots H] {n : ℕ} (hn : n ≠ 0) (u w : GX G X) :
    V ι {u ^ n * w ^ n} = V ι {u * w} := by
  ext v; simp [mul_eq_one_iff_eq_inv, ← inv_pow, pow_left_inj hn]

/-- In a group `H` with unique roots, the equation `x ^ n * b ^ n = 1` (`n ≠ 0`) has the same
solutions as `x * b = 1`: the only `n`-th root of `(b ^ n)⁻¹` is `b⁻¹`. -/
theorem V_pow_mul_inl_pow [HasUniqueRoots H] {n : ℕ} (hn : n ≠ 0) (x : X) (b : G) :
    V ι {(inr (of x) : GX G X) ^ n * inl (b ^ n)} = V ι {inr (of x) * inl b} := by
  rw [map_pow, V_pow_mul_pow hn]

/-- In a group `H` with unique roots, the equations `x ^ n * b ^ n = 1` (`n ≠ 0`) and `x * b = 1`
have the same radical. -/
theorem Rad_pow_mul_inl_pow [HasUniqueRoots H] {n : ℕ} (hn : n ≠ 0) (x : X) (b : G) :
    Rad ι {(inr (of x) : GX G X) ^ n * inl (b ^ n)} = Rad ι {inr (of x) * inl b} := by
  rw [Rad_def, V_pow_mul_inl_pow hn, Rad_def]

/-- Over a group `H` with unique roots and injective coefficients, the radical of the
one-variable equation `x ^ n * b ^ n = 1` (`n ≠ 0`) is the normal closure of `x * b`. -/
theorem Rad_pow_mul_inl_pow_eq_normalClosure [Subsingleton X] [HasUniqueRoots H]
    (hι : Function.Injective ι) {n : ℕ} (hn : n ≠ 0) (x : X) (b : G) :
    Rad ι {(inr (of x) : GX G X) ^ n * inl (b ^ n)} = normalClosure {inr (of x) * inl b} := by
  rw [Rad_pow_mul_inl_pow hn, Rad_inr_of_mul_inl hι]

/-- When `n ≠ 1`, the normal closure of the equation `x ^ n * d` does not contain `x * b`, for
any coefficients `b` and `d`. -/
theorem inr_of_mul_inl_notMem_normalClosure_pow_mul_inl {n : ℕ} (hn : n ≠ 1) (x : X) (b d : G) :
    (inr (of x) * inl b : GX G X) ∉ normalClosure {inr (of x) ^ n * inl d} := by
  -- Send the coefficients to `1` and the variables to a generator of `ℤ / n`.
  let f : GX G X →* Multiplicative (ZMod n) := eval 1 fun _ => .ofAdd 1
  have hle : normalClosure {(inr (of x) : GX G X) ^ n * inl d} ≤ f.ker := by
    refine normalClosure_le_normal ?_
    rintro _ rfl
    simp [f, ← ofAdd_nsmul]
  intro h
  have : (Multiplicative.ofAdd 1 : Multiplicative (ZMod n)) = 1 := by simpa [f] using hle h
  exact hn (ZMod.one_eq_zero_iff.1 this)

/-- The normal closure of the one-variable equation `x ^ n` does not contain `x` when `n ≠ 1`. -/
theorem inr_of_notMem_normalClosure_pow {n : ℕ} (hn : n ≠ 1) (x : X) :
    (inr (of x) : GX G X) ∉ normalClosure {inr (of x) ^ n} := by
  simpa using inr_of_mul_inl_notMem_normalClosure_pow_mul_inl hn x (1 : G) 1

/-- For `n ≠ 1`, the normal closure of `x ^ n` differs from the normal closure of `x`. -/
theorem normalClosure_pow_ne_normalClosure {n : ℕ} (hn : n ≠ 1) (x : X) :
    normalClosure {(inr (of x) : GX G X) ^ n} ≠ normalClosure {inr (of x)} := fun h =>
  inr_of_notMem_normalClosure_pow hn x (by rw [h]; exact subset_normalClosure rfl)

/-- Over `G = F(a, b)` with one variable `x`, the radical of `x²` is the normal closure of `x`,
which is not the normal closure of `x²`. -/
theorem rad_sq :
    Rad (.id (FreeGroup (Fin 2))) {(inr (of ()) : GX (FreeGroup (Fin 2)) Unit) ^ 2} =
        normalClosure {inr (of ())} ∧
      normalClosure {(inr (of ()) : GX (FreeGroup (Fin 2)) Unit) ^ 2} ≠
        normalClosure {inr (of ())} :=
  ⟨Rad_pow_eq_normalClosure Function.injective_id
      fun _ h => (pow_eq_one_iff_left two_ne_zero).1 h,
    normalClosure_pow_ne_normalClosure (by decide) ()⟩

end Pow

/-! ### Equations of exponent type over a group with torsion -/

section Torsion

open FreeGroup

/-- The solutions of the equation `x ^ n = 1` in the variable `x` are the points whose
`x`-coordinate has `n`-th power `1`. -/
theorem V_singleton_inr_of_pow (x : X) (n : ℕ) :
    V ι {(inr (of x) : GX G X) ^ n} = {v | v x ^ n = 1} := by
  ext; simp

/-- Every point solves `x ^ n = 1` exactly when every element of `H` has `n`-th power `1`. -/
theorem V_singleton_inr_of_pow_eq_univ_iff (x : X) {n : ℕ} :
    V ι {(inr (of x) : GX G X) ^ n} = Set.univ ↔ ∀ h : H, h ^ n = 1 := by
  rw [V_singleton_inr_of_pow, Set.eq_univ_iff_forall]
  exact ⟨fun hV h => hV fun _ => h, fun hH v => hH (v x)⟩

/-- Over a group `H` all of whose elements have `n`-th power `1`, the radical of `x ^ n = 1` is
the ideal of all points: the equation carries no information. -/
theorem Rad_pow_eq_I_univ {n : ℕ} (hH : ∀ h : H, h ^ n = 1) (x : X) :
    Rad ι {(inr (of x) : GX G X) ^ n} = I ι Set.univ := by
  rw [Rad_def, (V_singleton_inr_of_pow_eq_univ_iff x).2 hH]

/-- The variable `x` lies in the radical of `x ^ n = 1` over `H` exactly when `H` has no
nonidentity element of `n`-th power `1`. -/
theorem inr_of_mem_Rad_pow_iff (x : X) {n : ℕ} :
    (inr (of x) : GX G X) ∈ Rad ι {(inr (of x) : GX G X) ^ n} ↔ ∀ h : H, h ^ n = 1 → h = 1 := by
  simp only [mem_Rad, V_singleton_inr_of_pow, Set.mem_ofPred_eq, eval_inr_of]
  exact ⟨fun hV h hn => hV (fun _ => h) hn, fun hH v hn => hH (v x) hn⟩

/-- The radical depends on the group in which solutions are taken: over `G = F(a, b)`, the
variable `x` lies in the radical of `x²` over `G`, but not over `G × ℤ/2`, where `(1, 1)` is a
nontrivial solution of `x² = 1`. -/
theorem rad_sq_prod_zmod_two :
    (inr (of ()) : GX (FreeGroup (Fin 2)) Unit) ∈
        Rad (.id (FreeGroup (Fin 2))) {inr (of ()) ^ 2} ∧
      (inr (of ()) : GX (FreeGroup (Fin 2)) Unit) ∉
        Rad (.inl (FreeGroup (Fin 2)) (Multiplicative (ZMod 2))) {inr (of ()) ^ 2} := by
  refine ⟨rad_sq.1 ▸ subset_normalClosure rfl, fun h => ?_⟩
  have := (inr_of_mem_Rad_pow_iff ()).1 h (1, .ofAdd 1) (by decide)
  exact absurd this (by decide)

/-- Over `G = ℤ/2` with one variable `x`, every point solves `x² = 1`, so the radical of `x²` is
the ideal of all points. -/
theorem Rad_sq_zmod_two :
    Rad (.id (Multiplicative (ZMod 2))) {(inr (of ()) : GX (Multiplicative (ZMod 2)) Unit) ^ 2} =
      I (.id (Multiplicative (ZMod 2))) Set.univ :=
  Rad_pow_eq_I_univ (by decide) ()

/-- Over `G = ℤ/2` with one variable `x`, the radical of `x²` is not the normal closure of `x`,
in contrast with the torsion-free case. -/
theorem Rad_sq_zmod_two_ne_normalClosure :
    Rad (.id (Multiplicative (ZMod 2))) {(inr (of ()) : GX (Multiplicative (ZMod 2)) Unit) ^ 2} ≠
      normalClosure {inr (of ())} := fun h =>
  absurd ((inr_of_mem_Rad_pow_iff ()).1 (h ▸ subset_normalClosure rfl) (.ofAdd 1) (by decide))
    (by decide)

end Torsion

/-! ### Centralizers as algebraic sets -/

section Centralizer

open FreeGroup
open scoped commutatorElement

/-- The centralizer of a set of coefficients is algebraic: the solutions of the commutator
equations `[x, m] = 1`, `m ∈ M`, in the variable `x` are the points whose `x`-coordinate
centralizes the image of `M` in `H`. -/
theorem V_image_commutatorElement (x : X) (M : Set G) :
    V ι ((fun m => ⁅(inr (of x) : GX G X), inl m⁆) '' M) = {v | v x ∈ centralizer (ι '' M)} := by
  ext v
  simp only [mem_V, Set.forall_mem_image, map_commutatorElement, eval_inr_of, eval_inl,
    commutatorElement_eq_one_iff_mul_comm, Set.mem_ofPred_eq, mem_centralizer_iff]
  exact forall₂_congr fun _ _ => eq_comm

/-- The solutions of the commutator equation `[x, g] = 1` in the variable `x` are the points whose
`x`-coordinate centralizes the image of the coefficient `g` in `H`. -/
theorem V_singleton_commutatorElement (x : X) (g : G) :
    V ι {⁅(inr (of x) : GX G X), inl g⁆} = {v | v x ∈ centralizer {ι g}} := by
  simpa using V_image_commutatorElement (ι := ι) x {g}

/-- Over a free group `F`, the solutions of the commutator equation `[x, a] = 1` for a free
generator `a` are the points whose `x`-coordinate is a power of `a`. -/
theorem V_singleton_commutatorElement_of {α : Type*} (x : X) (a : α) :
    V (.id (FreeGroup α)) {⁅(inr (of x) : GX (FreeGroup α) X), inl (of a)⁆} =
      {v | v x ∈ zpowers (of a)} := by
  rw [V_singleton_commutatorElement, MonoidHom.id_apply, centralizer_of]

end Centralizer

end TauCeti.GroupAlgGeom
