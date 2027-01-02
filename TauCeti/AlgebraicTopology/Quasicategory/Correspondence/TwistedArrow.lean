/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Correspondence.Basic

/-!
# The right twisted arrow shape of correspondences

The simplices of the interval poset are chains of nested intervals. Reading their
lower endpoints in order, then their upper endpoints in reverse order, identifies
them naturally in both variables with maps out of the ordinal sum `[m] ⋆ [m]ᵒᵖ`.

## References

* Haugseng, Hebestreit, Linskens, Nuiten, *Two-variable fibrations, factorisation
  systems and ∞-categories of spans*, Example 2.9.
-/

@[expose] public section

universe u

open CategoryTheory Simplicial Opposite

namespace SSet.corr

variable {m n k : SimplexCategory}

namespace Double

/-- The ordinal sum of a finite ordinal with its reverse. -/
def ord (m : SimplexCategory) := ⦋m.len + 1 + m.len⦌

/-- The first copy, in its original order. -/
def lo (m : SimplexCategory) (i : Fin (m.len + 1)) : Fin ((ord m).len + 1) :=
  i.castAdd (m.len + 1)

/-- The second copy, in reverse order. -/
def hi (m : SimplexCategory) (i : Fin (m.len + 1)) : Fin ((ord m).len + 1) :=
  i.rev.natAdd (m.len + 1)

lemma lo_mono (m : SimplexCategory) : Monotone (lo m) := fun _ _ h ↦ h

lemma hi_anti (m : SimplexCategory) : Antitone (hi m) :=
  fun _ _ h ↦ (Fin.natAdd_le_natAdd_iff _).mpr (Fin.rev_le_rev.mpr h)

lemma lo_le_hi (i j : Fin (m.len + 1)) : lo m i ≤ hi m j :=
  i.isLt.le.trans (Nat.le_add_right _ _)

/-- Concatenate two ordered blocks at their common bound. -/
def combine (a b : Fin (m.len + 1) → Fin (n.len + 1))
    (ha : Monotone a) (hb : Antitone b) (h : ∀ i j, a i ≤ b j) : ord m ⟶ n :=
  SimplexCategory.Hom.mk ⟨Fin.addCases (m := m.len + 1) (n := m.len + 1)
    (motive := fun _ ↦ Fin (n.len + 1)) a
    (fun i ↦ b i.rev), by
    intro i j hij
    change Fin (m.len + 1 + (m.len + 1)) at i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.addCases_left, Fin.addCases_right]
    · exact ha hij
    · exact h _ _
    · rename_i i j
      change m.len + 1 + i.val ≤ j.val at hij
      omega
    · exact hb (Fin.rev_le_rev.mpr ((Fin.natAdd_le_natAdd_iff _).mp hij))⟩

lemma combine_lo {a b : Fin (m.len + 1) → Fin (n.len + 1)}
    {ha : Monotone a} {hb : Antitone b} {h : ∀ i j, a i ≤ b j} (i : Fin (m.len + 1)) :
    (combine (m := m) (n := n) a b ha hb h).toOrderHom (lo m i) = a i :=
  Fin.addCases_left (motive := fun _ ↦ Fin (n.len + 1)) (left := a) (right := fun j ↦ b j.rev) i

lemma combine_hi {a b : Fin (m.len + 1) → Fin (n.len + 1)}
    {ha : Monotone a} {hb : Antitone b} {h : ∀ i j, a i ≤ b j} (i : Fin (m.len + 1)) :
    (combine (m := m) (n := n) a b ha hb h).toOrderHom (hi m i) = b i := by
  exact (Fin.addCases_right (motive := fun _ ↦ Fin (n.len + 1)) (left := a)
    (right := fun j ↦ b j.rev) i.rev).trans (congrArg b (Fin.rev_rev i))

lemma ext {f g : ord m ⟶ n}
    (hl : ∀ i, f.toOrderHom (lo m i) = g.toOrderHom (lo m i))
    (hr : ∀ i, f.toOrderHom (hi m i) = g.toOrderHom (hi m i)) : f = g := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  change Fin (m.len + 1 + (m.len + 1)) at i
  induction i using Fin.addCases with
  | left i => exact hl i
  | right i => simpa only [hi, Fin.rev_rev] using hr i.rev

/-- The map induced by a monotone map on both blocks of the ordinal sum. -/
def map (f : m ⟶ n) : ord m ⟶ ord n :=
  combine (m := m) (n := ord n) _ _ ((lo_mono n).comp f.toOrderHom.monotone)
    ((hi_anti n).comp_monotone f.toOrderHom.monotone) (fun _ _ ↦ lo_le_hi _ _)

lemma map_lo (f : m ⟶ n) (i : Fin (m.len + 1)) :
    (map f).toOrderHom (lo m i) = lo n (f.toOrderHom i) := combine_lo i

lemma map_hi (f : m ⟶ n) (i : Fin (m.len + 1)) :
    (map f).toOrderHom (hi m i) = hi n (f.toOrderHom i) := combine_hi i

/-- Read the ends of a simplex in the twisted arrow object as a chain of intervals. -/
def chain (f : ord m ⟶ n) : (shape.{u}.obj n).obj (op m) :=
  (show Monotone (fun i ↦ interval (n := n) (f.toOrderHom (lo m i)) (f.toOrderHom (hi m i))
    (f.toOrderHom.monotone (lo_le_hi i i))) from fun _ _ h ↦
      ⟨f.toOrderHom.monotone (lo_mono m h), f.toOrderHom.monotone (hi_anti m h)⟩).functor

/-- The bijection between nested intervals and strings of their endpoints. -/
def chainEquiv : (ord m ⟶ n) ≃ (shape.{u}.obj n).obj (op m) where
  toFun := chain
  invFun s := combine (m := m) (n := n) (fun i ↦ (OrderDual.ofDual (s.obj i).down).fst)
    (fun i ↦ (OrderDual.ofDual (s.obj i).down).snd)
    (fun _ _ h ↦ (s.monotone h).1) (fun _ _ h ↦ (s.monotone h).2)
    (fun i j ↦ (s.monotone (Fin.le_last i)).1.trans
      ((OrderDual.ofDual (s.obj (Fin.last m.len)).down).fst_le_snd.trans
        (s.monotone (Fin.le_last j)).2))
  left_inv _ := ext (fun i ↦ combine_lo i) (fun i ↦ combine_hi i)
  right_inv _ := by
    refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    apply ULift.ext
    apply OrderDual.ofDual.injective
    apply NonemptyInterval.toProd_injective
    exact Prod.ext (combine_lo i) (combine_hi i)

lemma chain_pre (f : k ⟶ m) (g : ord m ⟶ n) :
    chain.{u} (map f ≫ g) = (shape.obj n).map f.op (chain g) := by
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  apply ULift.ext
  apply OrderDual.ofDual.injective
  apply NonemptyInterval.toProd_injective
  exact Prod.ext (congrArg g.toOrderHom (map_lo f i)) (congrArg g.toOrderHom (map_hi f i))

end Double

/-- The ordinal functor `[m] ↦ [m] ⋆ [m]ᵒᵖ`. -/
def double : SimplexCategory ⥤ SimplexCategory where
  obj := Double.ord
  map := Double.map
  map_id m := Double.ext (Double.map_lo (𝟙 m)) (Double.map_hi (𝟙 m))
  map_comp f g := by
    apply Double.ext
    · intro i
      exact (Double.map_lo _ i).trans ((Double.map_lo g _).symm.trans
        (congrArg (Double.map g).toOrderHom (Double.map_lo f i).symm))
    · intro i
      exact (Double.map_hi _ i).trans ((Double.map_hi g _).symm.trans
        (congrArg (Double.map g).toOrderHom (Double.map_hi f i).symm))

/-- The right twisted arrow simplicial set functor. -/
def twistedArrow : SSet.{u} ⥤ SSet.{u} :=
  (Functor.whiskeringLeft _ _ _).obj double.op

/-- On a standard simplex the right twisted arrows are precisely the interval poset. -/
def twistedArrowIso : stdSimplex ⋙ twistedArrow.{u} ≅ shape :=
  NatIso.ofComponents (fun _ ↦ NatIso.ofComponents
    (fun _ ↦ (stdSimplex.objEquiv.trans Double.chainEquiv).toIso)
    (fun f ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Double.chain_pre f.unop x.down))
    (fun _ ↦ rfl)

end SSet.corr
