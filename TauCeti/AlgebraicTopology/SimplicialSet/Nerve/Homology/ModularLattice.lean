/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.Order.ModularLattice
public import TauCeti.Order.ProperPart
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Terminal
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Finite
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Homology.Homotopy
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Homology.Maximal
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.PiZero
import TauCeti.Order.ModularLattice.Basic

/-!
# The homology of the proper part of a modular lattice

Let `L` be a bounded modular lattice of finite length `m ≥ 2`, for instance the lattice of
subspaces of an `m`-dimensional vector space. The order complex of its proper part, that is of the
poset of elements other than `⊥` and `⊤`, has the homology of a point in every degree other than
`m - 2`. For lattices of subspaces this is the Solomon–Tits theorem. Folkman proved the analogous
statement for geometric lattices, which need not be modular and are not covered here.

In degrees above `m - 2` the homology vanishes because the order complex has dimension `m - 2`.
In a degree `n` below `m - 2` the proof is by induction on `n`, and applies to all atomic modular
lattices of length greater than `n + 2`, finite or not. Choose an atom `a`. The elements `x` of the
proper part with `x ⊔ a ≠ ⊤` form a conically contractible poset, by the comparisons
`x ≤ x ⊔ a ≥ a`. By modularity the remaining elements, the complements of `a`, are coatoms, hence
maximal in the proper part. Below such an `x` lies the proper part of the lattice `[⊥, x]`, which is
shorter by one.

## Main results

* `TauCeti.isIso_homologyMap_terminal_nerve_properPart_of_lt_krullDim`: the map from the order
  complex of the proper part of `L` to a point is an isomorphism on homology in degree `n` if `L` is
  atomic and modular of Krull dimension greater than `n + 2`.
* `TauCeti.isIso_homologyMap_terminal_nerve_properPart_of_krullDim_lt`: the same for `n > 0` and
  any bounded partially ordered set of Krull dimension less than `n + 2`.
* `TauCeti.isConnected_nerve_properPart`: the order complex of the proper part of a modular
  lattice of Krull dimension greater than two is connected.

## References

* J. Folkman, *The homology groups of a lattice*, J. Math. Mech. 15 (1966), 631–636.
* L. Solomon, *The Steinberg character of a finite group with BN-pair*, Theory of Finite Groups
  (Harvard, 1968), 213–221.
* D. Quillen, *Finite generation of the groups Kᵢ of rings of algebraic integers*, Lecture Notes in
  Math. 341 (1973), 179–198, Theorem 2.
-/

public section

noncomputable section

open CategoryTheory Limits Order

universe u v' u'

namespace TauCeti

variable {L : Type u} [Lattice L] [BoundedOrder L]

/-- The order complex of the proper part of a modular lattice of Krull dimension greater than two is
connected. -/
theorem isConnected_nerve_properPart [IsModularLattice L] (h : 2 < krullDim L) :
    SSet.IsConnected (nerve (ProperPart L)) := by
  -- If `x` and `y` are complements and `x` is not an atom, take `⊥ < z < x`; then
  -- `x ≥ z ≤ z ⊔ y ≥ y`, where `z ⊔ y ≠ ⊤` by modularity.
  have hcompl {x y : ProperPart L} (hxy : IsCompl x.val y.val) (hx : ¬ IsAtom x.val) :
      Zigzag x y := by
    obtain ⟨z, hzx, hz⟩ : ∃ z < x.val, z ≠ ⊥ := by simpa [IsAtom, x.property.1] using hx
    have hzy : z ⊔ y.val ≠ ⊤ := fun htop ↦ hzx.ne' <| by
      simpa [htop, hxy.symm.inf_eq_bot] using sup_inf_assoc_of_le y.val hzx.le
    let z' : ProperPart L := ⟨z, hz, (hzx.trans_le le_top).ne⟩
    let s : ProperPart L := ⟨z ⊔ y.val, ne_bot_of_le_ne_bot hz le_sup_left, hzy⟩
    exact ((Zigzag.of_inv (homOfLE hzx.le : z' ⟶ x)).trans
      (Zigzag.of_hom (homOfLE le_sup_left : z' ⟶ s))).trans
        (Zigzag.of_inv (homOfLE le_sup_right : y ⟶ s))
  -- Elements that are not complements are joined through `x ⊓ y` or `x ⊔ y`, and complements are not
  -- both atoms since the Krull dimension is greater than two.
  have hzigzag (x y : ProperPart L) : Zigzag x y := by
    by_cases hinf : x.val ⊓ y.val = ⊥
    · by_cases hsup : x.val ⊔ y.val = ⊤
      · have hxy : IsCompl x.val y.val := ⟨disjoint_iff.2 hinf, codisjoint_iff.2 hsup⟩
        by_cases hx : IsAtom x.val
        · refine (hcompl hxy.symm fun hy ↦ ?_).symm
          have := Set.isSimpleOrder_Iic_iff_isAtom.2 hy
          rw [← krullDim_Iic_add_one_of_isCoatom (hxy.isAtom_iff_isCoatom.1 hx),
            krullDim_of_isSimpleOrder, one_add_one_eq_two] at h
          exact h.false
        · exact hcompl hxy hx
      · let s : ProperPart L := ⟨_, ne_bot_of_le_ne_bot x.property.1 le_sup_left, hsup⟩
        exact (Zigzag.of_hom (homOfLE le_sup_left : x ⟶ s)).trans
          (Zigzag.of_inv (homOfLE le_sup_right : y ⟶ s))
    · let i : ProperPart L := ⟨_, hinf, ne_top_of_le_ne_top x.property.2 inf_le_left⟩
      exact (Zigzag.of_inv (homOfLE inf_le_left : i ⟶ x)).trans
        (Zigzag.of_hom (homOfLE inf_le_right : i ⟶ y))
  refine (SSet.isConnected_iff _).2 ⟨⟨fun p q ↦ ?_⟩, nerveEquiv.nonempty_congr.2
    (ProperPart.nonempty_iff.2 (lt_trans (by norm_num) h))⟩
  obtain ⟨x, rfl⟩ := (nerve.π₀Equiv _).symm.surjective p
  obtain ⟨y, rfl⟩ := (nerve.π₀Equiv _).symm.surjective q
  exact congrArg _ (Quotient.inductionOn₂ x y fun x y ↦ Quotient.sound (hzigzag x y))

variable {A : Type u'} [Category.{v'} A] [HasCoproducts.{u} A]

section

variable [Preadditive A] [CategoryWithHomology A] (R : A)

/-- The proper elements that do not join with a given proper element `a` to `⊤` form a conically
contractible poset. -/
private lemma isIso_homologyMap_terminal_nerve_sup_ne_top (a : ProperPart L) (n : ℕ) :
    IsIso (SSet.homologyMap (terminal.from
      (nerve {x : ProperPart L // x ∉ {x : ProperPart L | x.val ⊔ a.val = ⊤}})) R n) := by
  let a' : {x : ProperPart L // x ∉ {x : ProperPart L | x.val ⊔ a.val = ⊤}} :=
    ⟨a, by simpa using a.property.2⟩
  let g : {x : ProperPart L // x ∉ {x : ProperPart L | x.val ⊔ a.val = ⊤}} →o
      {x : ProperPart L // x ∉ {x : ProperPart L | x.val ⊔ a.val = ⊤}} :=
    { toFun x := ⟨⟨x.val.val ⊔ a.val, ne_bot_of_le_ne_bot a.property.1 le_sup_right,
        x.property⟩, by simpa using x.property⟩
      monotone' _ _ h := sup_le_sup_right h _ }
  have h₁ : 𝟭 _ ⟶ g.monotone.functor :=
    { app x := homOfLE (Subtype.mk_le_mk.2 (Subtype.mk_le_mk.2 le_sup_left)) }
  have h₂ : (Functor.const _).obj a' ⟶ g.monotone.functor :=
    { app x := homOfLE (Subtype.mk_le_mk.2 (Subtype.mk_le_mk.2 le_sup_right)) }
  exact ((Zigzag.of_hom h₁).trans (Zigzag.of_inv h₂)).isIso_homologyMap_terminal_nerve R n

/-- The order complex of the proper part of a bounded partially ordered set of Krull dimension less
than `n + 2` has the homology of a point in degree `n` if `n` is positive. -/
theorem isIso_homologyMap_terminal_nerve_properPart_of_krullDim_lt {P : Type u} [PartialOrder P]
    [BoundedOrder P] {n : ℕ} (hn : n ≠ 0) (h : krullDim P < (n + 2 : ℕ)) :
    IsIso (SSet.homologyMap (terminal.from (nerve (ProperPart P))) R n) := by
  have : (nerve (ProperPart P)).HasDimensionLT n :=
    PartialOrder.hasDimensionLT_nerve_of_krullDim_lt <| lt_of_not_ge fun hle ↦ h.not_ge <|
      (add_le_add_left hle 2).trans ProperPart.krullDim_add_two_le
  -- Both homology objects vanish, since the order complex has dimension less than `n`.
  exact ⟨0, (SSet.isZero_homology_of_hasDimensionLT _ R n n).eq_of_src _ _,
    (SSet.isZero_homology_terminal R hn).eq_of_src _ _⟩

end

variable [Abelian A] [AB4OfSize.{u} A] (R : A)

/-- The inductive step: the proper part of `L` has the homology of a point in degree `n` if, for
every coatom `x`, the map to a point from the elements of the proper part below `x` is an
epimorphism on homology in degree `n` and a monomorphism in degree `n - 1`. -/
private lemma isIso_homologyMap_terminal_nerve_properPart_of_isCoatom
    [IsModularLattice L] [IsAtomic L] [Nonempty (ProperPart L)] {n : ℕ}
    (hepi : ∀ x : ProperPart L, IsCoatom x.val →
      Epi (SSet.homologyMap (terminal.from (nerve (Set.Iio x))) R n))
    (hmono : ∀ x : ProperPart L, IsCoatom x.val → ∀ k, k + 1 = n →
      Mono (SSet.homologyMap (terminal.from (nerve (Set.Iio x))) R k)) :
    IsIso (SSet.homologyMap (terminal.from (nerve (ProperPart L))) R n) := by
  obtain ⟨y⟩ := ‹Nonempty (ProperPart L)›
  obtain ⟨a, ha, hay⟩ := (eq_bot_or_exists_atom_le y.val).resolve_left y.property.1
  let a' : ProperPart L := ⟨a, ha.1, ne_top_of_le_ne_top y.property.2 hay⟩
  have hM (x : ProperPart L) (hx : x ∈ {x : ProperPart L | x.val ⊔ a'.val = ⊤}) :
      IsCoatom x.val :=
    have hax : ¬ a ≤ x.val := fun h ↦ x.property.2 (sup_eq_left.2 h ▸ hx)
    (IsCompl.isAtom_iff_isCoatom ⟨ha.not_le_iff_disjoint.1 hax,
      codisjoint_iff.2 ((sup_comm _ _).trans hx)⟩).1 ha
  exact nerve.isIso_homologyMap_terminal_of_isMax
    (fun x hx z hz ↦ ((hM x hx).le_iff_eq z.property.2 |>.1 hz).le) R
    (isIso_homologyMap_terminal_nerve_sup_ne_top R a' n)
    (fun x hx ↦ hepi x (hM x hx)) (fun x hx ↦ hmono x (hM x hx))

/-- **The Solomon–Tits theorem for modular lattices.** Let `L` be an atomic bounded modular lattice
of Krull dimension greater than `n + 2`, possibly infinite. The map from the order complex of the
proper part of `L` to a point induces an isomorphism on homology in degree `n`. -/
theorem isIso_homologyMap_terminal_nerve_properPart_of_lt_krullDim {L : Type u} [Lattice L]
    [BoundedOrder L] [IsModularLattice L] [IsAtomic L] {n : ℕ} (h : (n + 2 : ℕ) < krullDim L) :
    IsIso (SSet.homologyMap (terminal.from (nerve (ProperPart L))) R n) := by
  have : Nonempty (ProperPart L) :=
    ProperPart.nonempty_iff.2 (lt_of_le_of_lt (by norm_cast; lia) h)
  have hdim (x : ProperPart L) (hx : IsCoatom x.val) : (n + 1 : ℕ) < krullDim (Set.Iic x.val) := by
    refine lt_of_not_ge fun hle ↦ h.not_ge ?_
    rw [← krullDim_Iic_add_one_of_isCoatom hx]
    exact (add_le_add_left hle 1).trans_eq (by norm_cast)
  refine isIso_homologyMap_terminal_nerve_properPart_of_isCoatom R
    (fun x hx ↦ ?_) fun x hx k hk ↦ ?_
  · have : Nonempty (Set.Iio x) := (ProperPart.nonempty_iff.2
      (lt_of_le_of_lt (by norm_cast; lia) (hdim x hx))).map x.iicEquiv
    exact SSet.epi_homologyMap_terminal _ R n
  · subst hk
    have := isIso_homologyMap_terminal_nerve_properPart_of_lt_krullDim (hdim x hx)
    let e : nerve (Set.Iio x) ≅ nerve (ProperPart (Set.Iic x.val)) :=
      PartOrd.nerveFunctor.mapIso
        (PartOrd.Iso.mk (α := .of (Set.Iio x)) (β := .of _) x.iicEquiv.symm)
    rw [← SSet.homologyMap_comp_homologyMap_terminal e.hom]
    infer_instance

end TauCeti
