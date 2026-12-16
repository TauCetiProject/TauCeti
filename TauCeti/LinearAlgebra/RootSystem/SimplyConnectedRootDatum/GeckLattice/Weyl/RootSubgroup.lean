/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.GeckLattice.ClosedRootSubgroup
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.GeckLattice.Weyl.Action
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-!
# Root subgroups of the Geck carrier at every root

The Geck carrier of a valid Dynkin type comes with root subgroups `x_{±i}` only at the numbered
simple roots `±α_i`. Every root of the pinned simply connected root datum is a Weyl-group image
`w α_i` of a simple root, and the Weyl words of the carrier supply representatives `n_w` of the
Weyl group. Conjugating the simple root subgroup at node `i` by the representative of a word `l`
spelling `w` therefore gives a copy of the additive group

```text
x_{l,i}(u) = n_l xᵢ(u) n_l⁻¹
```

inside the carrier, and the split weight torus rescales its parameter through the character
`w α_i`:

```text
s x_{l,i}(u) s⁻¹ = x_{l,i}((w α_i)(s) u).
```

That is the pinning equation of a root subgroup at the root `w α_i`, and every root arises this
way. The construction is indexed by the word and the node, like the Weyl representatives it is
built from. Two presentations `(l, i)` of the same root give root subgroups with the same image in
a Chevalley group, with parametrizations that agree up to the sign of the parameter; no
comparison between different presentations is made here.

## Main definitions

* `TauCeti.DynkinType.geckWeylRootIndex`: the root index `w α_i` attached to a word `l` spelling
  `w` and a node `i`.
* `TauCeti.DynkinType.geckWeylRootSubgroupPoints`: the root subgroup `x_{l,i}` in the points of the
  Geck carrier over a commutative ring.
* `TauCeti.DynkinType.geckRootSubgroupPresentation`: a selected Weyl-word presentation of every
  root index, pinned to the empty word at positive simple roots.

## Main results

* `TauCeti.DynkinType.exists_geckWeylRootIndex_eq`: every root index is `w α_i` for some word and
  node, with `TauCeti.DynkinType.root_geckWeylRootIndex` identifying the root.
* `TauCeti.DynkinType.geckWeightTorusPoints_conj_geckWeylRootSubgroupPoints`: the weight torus
  rescales the parameter of `x_{l,i}` through the root at `geckWeylRootIndex l i`.
* `TauCeti.DynkinType.geckWeylRootSubgroupPoints_nil`,
  `TauCeti.DynkinType.geckWeylRootSubgroupPoints_singleton_self`, and
  `TauCeti.DynkinType.geckWeylRootSubgroupPoints_append_singleton_self`: the empty word gives the
  raising subgroup at node `i`, the word `[i]` gives the lowering subgroup at node `i` with negated
  parameter (at the root `-α_i` by `TauCeti.DynkinType.root_geckWeylRootIndex_singleton_self`), and
  `l ++ [i]` conjugates that lowering subgroup to the opposite root
  (`TauCeti.DynkinType.root_geckWeylRootIndex_append_singleton_self`).
* `TauCeti.DynkinType.geckWeylWordTorusAction_mulSingle`: a Weyl word `l` maps `Pi.mulSingle i u`
  to the coroot torus point at `geckWeylRootIndex l i`.
* `TauCeti.DynkinType.geckWeylRootSubgroupPoints_injective` and
  `TauCeti.DynkinType.map_geckWeylRootSubgroupPoints`: each `x_{l,i}` is injective and natural in
  the value ring.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, §3.
* R. W. Carter, *Simple Groups of Lie Type*, §§6.4 and 7.2.
* J. E. Humphreys, *Linear Algebraic Groups*, §26.3.
-/

public section

namespace TauCeti.DynkinType

universe v v'

noncomputable section

-- Matrices form a Lie ring through their commutator in the defining Geck representation.
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] TauCeti.moduleNNRat
-- Match tensor products to the `ℤ`-algebra structure used by scalar extension.
attribute [local instance high] Algebra.toModule

variable (t : DynkinType) (ht : t.Valid)

/-! ## The root attached to a word and a node -/

/-- **The root index attached to a Weyl word and a node**: the index of `w α_i`, for `w` the
Weyl-group element spelled by `l` and `α_i` the simple root at the Bourbaki node `i` of the pinned
simply connected root datum. -/
def geckWeylRootIndex (l : List (Fin t.rank)) (i : Fin t.rank) : Fin t.numRoots :=
  (t.simplyConnectedRootDatum ht).weylGroupToPerm (t.simplyConnectedWeylWordProd ht l)
    (t.simpleIndex ht i)

/-- The root at `geckWeylRootIndex l i` is the image of the simple root `α_i` under the Weyl-group
element spelled by `l`. -/
theorem root_geckWeylRootIndex (l : List (Fin t.rank)) (i : Fin t.rank) :
    (t.simplyConnectedRootDatum ht).root (t.geckWeylRootIndex ht l i) =
      t.simplyConnectedWeylWordProd ht l •
        (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) :=
  (RootPairing.weylGroup_apply_root _ _ _).symm

/-- The simple root at `i`, evaluated on the inverse Weyl translate of `s`, is the root at
`geckWeylRootIndex l i` evaluated on `s`. -/
theorem torusCharacter_geckWeylTorusAction_inv_root_simpleIndex (l : List (Fin t.rank))
    (i : Fin t.rank) (A : Type v) [CommRing A] (s : Fin t.rank → Aˣ) :
    torusCharacter (t.geckWeylTorusAction ht A (t.simplyConnectedWeylWordProd ht l)⁻¹ s)
        ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i)) =
      torusCharacter s ((t.simplyConnectedRootDatum ht).root (t.geckWeylRootIndex ht l i)) := by
  rw [torusCharacter_geckWeylTorusAction, inv_inv, root_geckWeylRootIndex]

/-- The root at `geckWeylRootIndex [j] i`, the reflection of the simple root at `i` in the simple
root at `j`, evaluated on `s`, is the simple root at `i` evaluated on the reflection of `s` at the
node `j`. -/
theorem torusCharacter_root_geckWeylRootIndex_singleton (j i : Fin t.rank) (A : Type v)
    [CommRing A] (s : Fin t.rank → Aˣ) :
    torusCharacter s ((t.simplyConnectedRootDatum ht).root (t.geckWeylRootIndex ht [j] i)) =
      torusCharacter (t.geckSimpleReflectionTorusPoint ht j A s)
        ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i)) := by
  rw [← t.torusCharacter_geckWeylTorusAction_inv_root_simpleIndex ht [j] i A s,
    simplyConnectedWeylWordProd_cons, simplyConnectedWeylWordProd_nil, mul_one,
    RootPairing.weylGroup.ofIdx_inv_eq]
  exact congrArg (torusCharacter · _) (DFunLike.congr_fun (t.geckWeylTorusAction_ofIdx ht j A) s)

/-- **Weyl-word transport of a simple-coroot torus point.** Acting on `Pi.mulSingle i u` by a Weyl
word `l` yields the cocharacter torus point of the coroot at `geckWeylRootIndex l i`; in
particular, it depends on `(l, i)` only through the attached root index. -/
theorem geckWeylWordTorusAction_mulSingle (l : List (Fin t.rank)) (i : Fin t.rank)
    (A : Type v) [CommRing A] (u : Aˣ) :
    t.geckWeylWordTorusAction ht l A (Pi.mulSingle i u) =
      fun k ↦ u ^ ((t.simplyConnectedRootDatum ht).coroot (t.geckWeylRootIndex ht l i) k) := by
  rw [← t.geckWeylTorusAction_apply_eq_word ht rfl, geckWeylRootIndex]
  exact t.geckWeylTorusAction_mulSingle ht (t.simplyConnectedWeylWordProd ht l) i A u

/-- The empty word attaches the simple root itself. -/
@[simp]
theorem geckWeylRootIndex_nil (i : Fin t.rank) :
    t.geckWeylRootIndex ht [] i = t.simpleIndex ht i := by
  simp [geckWeylRootIndex]

/-- Prepending a node reflects the attached root in the corresponding simple root. -/
theorem geckWeylRootIndex_cons (j : Fin t.rank) (l : List (Fin t.rank)) (i : Fin t.rank) :
    t.geckWeylRootIndex ht (j :: l) i =
      (t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht j)
        (t.geckWeylRootIndex ht l i) := by
  rw [geckWeylRootIndex, simplyConnectedWeylWordProd_cons,
    RootPairing.weylGroupToPerm_ofIdx_mul_apply, geckWeylRootIndex]

/-- The one-letter word `[i]` attaches to the node `i` the negative of the simple root `α_i`. -/
@[simp]
theorem root_geckWeylRootIndex_singleton_self (i : Fin t.rank) :
    (t.simplyConnectedRootDatum ht).root (t.geckWeylRootIndex ht [i] i) =
      -(t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) := by
  rw [root_geckWeylRootIndex, simplyConnectedWeylWordProd_cons, simplyConnectedWeylWordProd_nil,
    mul_one, RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
    RootPairing.reflection_apply_self]

/-- Appending `[i]` to a Weyl word `l` negates the root attached at node `i`. -/
@[simp]
theorem root_geckWeylRootIndex_append_singleton_self (l : List (Fin t.rank)) (i : Fin t.rank) :
    (t.simplyConnectedRootDatum ht).root (t.geckWeylRootIndex ht (l ++ [i]) i) =
      -(t.simplyConnectedRootDatum ht).root (t.geckWeylRootIndex ht l i) := by
  rw [root_geckWeylRootIndex, simplyConnectedWeylWordProd_append, mul_smul,
    ← root_geckWeylRootIndex, root_geckWeylRootIndex_singleton_self, smul_neg,
    ← root_geckWeylRootIndex]

/-- **Every root is attached to some word and node**: each root index of the pinned simply
connected root datum is `w α_i` for a Weyl word spelling `w` and a Bourbaki node `i`. -/
theorem exists_geckWeylRootIndex_eq (k : Fin t.numRoots) :
    ∃ (l : List (Fin t.rank)) (i : Fin t.rank), t.geckWeylRootIndex ht l i = k := by
  let _ := t.isReduced_simplyConnectedRootDatum ht
  obtain ⟨j, hj, w, hw⟩ := exists_mem_support_weylGroupToPerm_eq (t.simplyConnectedBase ht) k
  obtain ⟨l, rfl⟩ := t.simplyConnectedWeylWordProd_surjective ht w
  refine ⟨l, (t.simpleSupportEquivSimplyConnectedBase ht).symm ⟨j, hj⟩, ?_⟩
  rw [geckWeylRootIndex, ← coe_simpleSupportEquivSimplyConnectedBase_apply, Equiv.apply_symm_apply]
  exact hw

/-- The map sending a Weyl word and a node to their root index is surjective. -/
theorem geckWeylRootIndex_surjective : Function.Surjective
    (fun p : List (Fin t.rank) × Fin t.rank ↦ t.geckWeylRootIndex ht p.1 p.2) := by
  intro k
  obtain ⟨l, i, hli⟩ := t.exists_geckWeylRootIndex_eq ht k
  exact ⟨(l, i), hli⟩

/-- A selected Weyl-word presentation `(l, i)` of each root index. At a positive simple-root
index this is the pinned presentation `([], i)`; elsewhere the selection fixes a usable
root-indexed family without asserting that different presentations give the same parametrization. -/
def geckRootSubgroupPresentation (k : Fin t.numRoots) :
    List (Fin t.rank) × Fin t.rank :=
  if hk : (k : ℕ) < t.rank then
    ([], ⟨k, hk⟩)
  else
    Function.surjInv (t.geckWeylRootIndex_surjective ht) k

/-- The selected presentation at a positive simple-root index is the pinned empty-word
presentation. -/
@[simp]
theorem geckRootSubgroupPresentation_simpleIndex (i : Fin t.rank) :
    t.geckRootSubgroupPresentation ht (t.simpleIndex ht i) = ([], i) := by
  simp [geckRootSubgroupPresentation]

/-- The selected presentation of `k` represents `k`. -/
@[simp]
theorem geckWeylRootIndex_geckRootSubgroupPresentation (k : Fin t.numRoots) :
    t.geckWeylRootIndex ht (t.geckRootSubgroupPresentation ht k).1
        (t.geckRootSubgroupPresentation ht k).2 = k := by
  rw [geckRootSubgroupPresentation]
  split_ifs with hk
  · rw [geckWeylRootIndex_nil]
    apply Fin.ext
    exact t.val_simpleIndex ht ⟨k, hk⟩
  · exact Function.surjInv_eq (t.geckWeylRootIndex_surjective ht) k

/-! ## The root subgroup attached to a word and a node -/

/-- **The root subgroup of the Geck carrier attached to a Weyl word and a node**: the conjugate
`x_{l,i}(u) = n_l xᵢ(u) n_l⁻¹` of the numbered raising subgroup at node `i` by the Weyl
representative of the word `l`. Its root is `geckWeylRootIndex l i`, by
`geckWeightTorusPoints_conj_geckWeylRootSubgroupPoints`. -/
def geckWeylRootSubgroupPoints (l : List (Fin t.rank)) (i : Fin t.rank) (A : Type v)
    [CommRing A] : Multiplicative A →* t.geckPoints ht A :=
  (MulAut.conj (t.geckWeylWordPoint ht l A)).toMonoidHom.comp
    (t.geckRootSubgroupPoints ht (.inl i) A)

/-- The root subgroup attached to a word is the conjugate of the numbered raising subgroup by the
word's Weyl representative. -/
@[simp]
theorem geckWeylRootSubgroupPoints_apply (l : List (Fin t.rank)) (i : Fin t.rank)
    (A : Type v) [CommRing A] (u : Multiplicative A) :
    t.geckWeylRootSubgroupPoints ht l i A u =
      t.geckWeylWordPoint ht l A * t.geckRootSubgroupPoints ht (.inl i) A u *
        (t.geckWeylWordPoint ht l A)⁻¹ :=
  (rfl)

/-- The empty word gives the numbered raising subgroup at node `i`. -/
@[simp]
theorem geckWeylRootSubgroupPoints_nil (i : Fin t.rank) (A : Type v) [CommRing A] :
    t.geckWeylRootSubgroupPoints ht [] i A = t.geckRootSubgroupPoints ht (.inl i) A := by
  ext u
  simp

/-- Prepending a node conjugates by the corresponding simple Weyl representative. -/
theorem geckWeylRootSubgroupPoints_cons (j : Fin t.rank) (l : List (Fin t.rank))
    (i : Fin t.rank) (A : Type v) [CommRing A] (u : Multiplicative A) :
    t.geckWeylRootSubgroupPoints ht (j :: l) i A u =
      t.geckSimpleWeylPoint ht j A * t.geckWeylRootSubgroupPoints ht l i A u *
        (t.geckSimpleWeylPoint ht j A)⁻¹ := by
  simp only [geckWeylRootSubgroupPoints_apply, geckWeylWordPoint_cons]
  group

/-- **The word `[i]` gives the lowering subgroup at node `i`**, with negated parameter: the simple
Weyl representative at `i` conjugates `xᵢ(u)` to `x₋ᵢ(-u)`. -/
theorem geckWeylRootSubgroupPoints_singleton_self (i : Fin t.rank) (A : Type v) [CommRing A]
    (u : A) :
    t.geckWeylRootSubgroupPoints ht [i] i A (Multiplicative.ofAdd u) =
      t.geckRootSubgroupPoints ht (.inr i) A (Multiplicative.ofAdd (-u)) := by
  rw [geckWeylRootSubgroupPoints_cons, geckWeylRootSubgroupPoints_nil,
    geckSimpleWeylPoint_conj_geckRootSubgroupPoints]

/-- Appending `[i]` to a Weyl word `l` conjugates the lowering root subgroup at node `i` with
negated parameter. -/
theorem geckWeylRootSubgroupPoints_append_singleton_self (l : List (Fin t.rank))
    (i : Fin t.rank) (A : Type v) [CommRing A] (b : A) :
    t.geckWeylRootSubgroupPoints ht (l ++ [i]) i A (Multiplicative.ofAdd b) =
      t.geckWeylWordPoint ht l A *
        t.geckRootSubgroupPoints ht (.inr i) A (Multiplicative.ofAdd (-b)) *
        (t.geckWeylWordPoint ht l A)⁻¹ := by
  calc
    t.geckWeylRootSubgroupPoints ht (l ++ [i]) i A (Multiplicative.ofAdd b)
      = t.geckWeylWordPoint ht l A *
          t.geckWeylRootSubgroupPoints ht [i] i A (Multiplicative.ofAdd b) *
          (t.geckWeylWordPoint ht l A)⁻¹ := by
        simp only [geckWeylRootSubgroupPoints_apply, geckWeylWordPoint_append]
        group
    _ = t.geckWeylWordPoint ht l A *
          t.geckRootSubgroupPoints ht (.inr i) A (Multiplicative.ofAdd (-b)) *
          (t.geckWeylWordPoint ht l A)⁻¹ := by
        rw [geckWeylRootSubgroupPoints_singleton_self]

/-- Each root subgroup attached to a word is injective on parameters. -/
theorem geckWeylRootSubgroupPoints_injective (l : List (Fin t.rank)) (i : Fin t.rank)
    (A : Type v) [CommRing A] : Function.Injective (t.geckWeylRootSubgroupPoints ht l i A) :=
  (MulAut.conj (t.geckWeylWordPoint ht l A)).injective.comp
    (t.geckRootSubgroupPoints_injective ht (.inl i) A)

/-- **The root subgroup attached to a word is natural in the value ring**: a ring homomorphism
`f : A →+* B` carries `x_{l,i}(u)` over `A` to `x_{l,i}(f u)` over `B`. -/
theorem map_geckWeylRootSubgroupPoints {A : Type v} {B : Type v'} [CommRing A] [CommRing B]
    (f : A →+* B) (l : List (Fin t.rank)) (i : Fin t.rank) (u : Multiplicative A) :
    (t.geckPointsPresentation ht A).map (t.geckPointsPresentation ht B) f
        (t.geckWeylRootSubgroupPoints ht l i A u) =
      t.geckWeylRootSubgroupPoints ht l i B
        (Multiplicative.ofAdd (f (Multiplicative.toAdd u))) := by
  rw [geckWeylRootSubgroupPoints_apply, geckWeylRootSubgroupPoints_apply, map_mul, map_mul,
    map_inv, map_geckWeylWordPoint, map_geckRootSubgroupPoints]

/-! ## The pinning equation at every root -/

/-- **Weyl transport of a pinning equation in any group.** Suppose `W` conjugates `T s` to the
image under `T` of the action of the word `l` on `s`, and `x` satisfies the pinning equation at
the simple root `α_i`. Then the conjugate `u ↦ W * x u * W⁻¹` satisfies the pinning equation at
the root `geckWeylRootIndex l i`. -/
theorem conj_conj_eq_torusCharacter_root_geckWeylRootIndex {G : Type*} [Group G] {A : Type v}
    [CommRing A] (T : (Fin t.rank → Aˣ) → G) (x : Multiplicative A → G) (W : G)
    (l : List (Fin t.rank)) (i : Fin t.rank)
    (hW : ∀ s, W * T s * W⁻¹ = T (t.geckWeylWordTorusAction ht l A s))
    (hx : ∀ s u, T s * x u * (T s)⁻¹ =
      x (Multiplicative.ofAdd
        ((torusCharacter s ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i)) : A) *
          Multiplicative.toAdd u)))
    (s : Fin t.rank → Aˣ) (u : Multiplicative A) :
    T s * (W * x u * W⁻¹) * (T s)⁻¹ =
      W * x (Multiplicative.ofAdd
        ((torusCharacter s
            ((t.simplyConnectedRootDatum ht).root (t.geckWeylRootIndex ht l i)) : A) *
          Multiplicative.toAdd u)) * W⁻¹ := by
  -- Write `s` as the word's action on `s' = w⁻¹ • s`, so that `T s` is the conjugate of `T s'`
  -- by `W`.
  set s' := t.geckWeylTorusAction ht A (t.simplyConnectedWeylWordProd ht l)⁻¹ s
  have hT : W * T s' * W⁻¹ = T s :=
    (hW s').trans (congrArg T (t.geckWeylWordTorusAction_geckWeylTorusAction_inv ht l A s))
  rw [← t.torusCharacter_geckWeylTorusAction_inv_root_simpleIndex ht l i A s, ← hx s' u, ← hT]
  group

/-- **The pinning equation of the root subgroup attached to a word.** Conjugation by a weight-torus
point `s` rescales the parameter of `x_{l,i}` by `α(s)`, for `α` the root at
`geckWeylRootIndex l i`, that is `w α_i` with `w` the Weyl-group element spelled by `l`. -/
theorem geckWeightTorusPoints_conj_geckWeylRootSubgroupPoints (l : List (Fin t.rank))
    (i : Fin t.rank) (A : Type v) [CommRing A] (s : Fin t.rank → Aˣ) (u : Multiplicative A) :
    t.geckWeightTorusPoints ht A s * t.geckWeylRootSubgroupPoints ht l i A u *
        (t.geckWeightTorusPoints ht A s)⁻¹ =
      t.geckWeylRootSubgroupPoints ht l i A
        (Multiplicative.ofAdd
          ((torusCharacter s
              ((t.simplyConnectedRootDatum ht).root (t.geckWeylRootIndex ht l i)) : A) *
            Multiplicative.toAdd u)) :=
  t.conj_conj_eq_torusCharacter_root_geckWeylRootIndex ht _ _ _ l i
    (t.geckWeylWordPoint_conj_geckWeightTorusPoints ht l A)
    (t.geckWeightTorusPoints_conj_geckRootSubgroupPoints_root_simpleIndex ht i A) s u

end

end TauCeti.DynkinType
