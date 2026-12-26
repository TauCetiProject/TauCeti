/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Order.ProperPart
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Length
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.Homology.ModularLattice

/-!
# The Tits building of a vector space

The Tits building of a vector space `V` over a division ring `K` is the nerve of the partially
ordered set of nonzero proper subspaces of `V`. Its nondegenerate simplices are the flags
`0 < W₀ < ⋯ < Wₙ < V`, so its realization is the flag complex of `V`. Linear equivalences, and more
generally semilinear ones, act on it by transport of flags.

The Solomon–Tits theorem says that, for `V` of finite dimension `m ≥ 2`, the building has the
homology of a point in every degree other than `m - 2`. Its reduced homology in degree `m - 2` is
the Steinberg module of `V`. The building is empty when `m ≤ 1`.

## Main declarations

* `TauCeti.titsBuilding K V`: the Tits building of `V`.
* `TauCeti.titsBuilding.congr`: the isomorphism of buildings given by a semilinear equivalence.
* `TauCeti.titsBuilding.autHom`: the action of the general linear group of `V` on its building.
* `TauCeti.titsBuilding.nonempty_iff`: the building is nonempty exactly when `dim V > 1`.
* `TauCeti.titsBuilding.isConnected`: the building is connected when `dim V > 2`.
* `TauCeti.solomonTits`: the Solomon–Tits theorem in its homological form.

## References

* D. Quillen, *Finite generation of the groups Kᵢ of rings of algebraic integers*, Lecture Notes in
  Math. 341 (1973), 179–198, Theorem 2.
* A. Putman, D. Studenmund, *The dualizing module and top-dimensional cohomology group of
  `GLₙ(𝒪)`*, Math. Z. 300 (2022), 1–31, Section 1.
* L. Solomon, *The Steinberg character of a finite group with BN-pair*, Theory of Finite Groups
  (Harvard, 1968), 213–221.
-/

public section

noncomputable section

open CategoryTheory Limits Module

universe v v' u'

namespace TauCeti

/-- The Tits building of a vector space `V` over a division ring `K`: the nerve of the partially
ordered set of nonzero proper subspaces of `V`. Its realization is the flag complex of `V`. -/
abbrev titsBuilding (K : Type*) (V : Type v) [DivisionRing K] [AddCommGroup V] [Module K V] :
    SSet.{v} :=
  nerve (ProperPart (Submodule K V))

namespace titsBuilding

variable {K L M : Type*} [DivisionRing K] [DivisionRing L] [DivisionRing M]
  {V W X : Type v} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W]
  [AddCommGroup X] [Module M X]
  {σ : K →+* L} {σ' : L →+* K} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  {τ : L →+* M} {τ' : M →+* L} [RingHomInvPair τ τ'] [RingHomInvPair τ' τ]
  {ρ : K →+* M} {ρ' : M →+* K} [RingHomInvPair ρ ρ'] [RingHomInvPair ρ' ρ]
  [RingHomCompTriple σ τ ρ] [RingHomCompTriple τ' σ' ρ']

/-- A semilinear equivalence induces an isomorphism of Tits buildings, sending a flag of subspaces
to the flag of their images. -/
def congr (e : V ≃ₛₗ[σ] W) : titsBuilding K V ≅ titsBuilding L W :=
  PartOrd.nerveFunctor.mapIso (PartOrd.Iso.mk (α := .of (ProperPart (Submodule K V)))
    (β := .of (ProperPart (Submodule L W))) (Submodule.orderIsoMapComap e).properPart)

/-- The isomorphism of Tits buildings given by a semilinear equivalence `e` is the map of nerves
induced by the monotone map sending a subspace to its image under `e`. -/
lemma congr_hom (e : V ≃ₛₗ[σ] W) :
    (congr e).hom = nerveMap (OrderHom.ofClass
      (Submodule.orderIsoMapComap e).properPart).monotone.functor := (rfl)

/-- The `i`-th subspace of the image of a flag under `titsBuilding.congr e` is the image under `e`
of its `i`-th subspace. -/
@[simp]
lemma coe_congr_hom_app_obj (e : V ≃ₛₗ[σ] W) {n : SimplexCategoryᵒᵖ}
    (s : (titsBuilding K V).obj n) (i : Fin (n.unop.len + 1)) :
    (((congr e).hom.app n s).obj i : Submodule L W) =
      (s.obj i : Submodule K V).map (e : V →ₛₗ[σ] W) :=
  -- `PartOrd.nerveFunctor` sends a monotone map to its nerve by definition.
  (congrArg Subtype.val (nerve.nerveMap_app_obj
    (Submodule.orderIsoMapComap e).properPart.monotone.functor s i)).trans
      ((Submodule.orderIsoMapComap e).coe_properPart_apply (s.obj i))

@[simp]
lemma congr_refl : congr (LinearEquiv.refl K V) = .refl (titsBuilding K V) := by
  refine Iso.ext (SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    nerve.ext_of_isThin (funext fun i ↦ Subtype.ext ?_))
  rw [coe_congr_hom_app_obj, LinearEquiv.refl_toLinearMap, Submodule.map_id, Iso.refl_hom,
    NatTrans.id_app, ConcreteCategory.id_apply]

@[simp]
lemma congr_trans (e : V ≃ₛₗ[σ] W) (e' : W ≃ₛₗ[τ] X) :
    congr (e.trans e' : V ≃ₛₗ[ρ] X) = congr e ≪≫ congr e' := by
  refine Iso.ext (SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun s ↦
    nerve.ext_of_isThin (funext fun i ↦ Subtype.ext ?_))
  rw [coe_congr_hom_app_obj, LinearEquiv.coe_trans, Submodule.map_comp, Iso.trans_hom,
    NatTrans.comp_app, ConcreteCategory.comp_apply, coe_congr_hom_app_obj, coe_congr_hom_app_obj]

@[simp]
lemma congr_symm (e : V ≃ₛₗ[σ] W) : (congr e).symm = congr e.symm := by
  have h : congr e ≪≫ congr e.symm = .refl _ := by
    rw [← congr_trans (ρ := .id K) (ρ' := .id K), LinearEquiv.self_trans_symm, congr_refl]
  exact Iso.ext (Iso.inv_ext (by rw [← Iso.trans_hom, h, Iso.refl_hom]))

/-- The `i`-th subspace of the image of a flag under the inverse of `titsBuilding.congr e` is the
image under `e.symm` of its `i`-th subspace. -/
@[simp]
lemma coe_congr_inv_app_obj (e : V ≃ₛₗ[σ] W) {n : SimplexCategoryᵒᵖ}
    (s : (titsBuilding L W).obj n) (i : Fin (n.unop.len + 1)) :
    (((congr e).inv.app n s).obj i : Submodule K V) =
      (s.obj i : Submodule L W).map (e.symm : W →ₛₗ[σ'] V) := by
  rw [← Iso.symm_hom, congr_symm, coe_congr_hom_app_obj]

variable (K V) in
/-- The action of the linear automorphisms of `V` on the Tits building of `V`. -/
def autHom : (V ≃ₗ[K] V) →* Aut (titsBuilding K V) where
  toFun e := .of (congr e)
  map_one' := Aut.ext <| by rw [LinearEquiv.one_eq_refl, congr_refl, Aut.one_asIso]
  map_mul' e e' := Aut.ext <| by
    rw [LinearEquiv.mul_eq_trans, congr_trans, Aut.mul_asIso]

@[simp]
lemma autHom_apply_asIso (e : V ≃ₗ[K] V) : (autHom K V e).asIso = congr e := (rfl)

/-- The Tits building of `V` is nonempty exactly when `V` has dimension greater than one. -/
lemma nonempty_iff : (titsBuilding K V).Nonempty ↔ 1 < Module.rank K V := by
  refine (nerveEquiv (C := ProperPart (Submodule K V))).nonempty_congr.trans ?_
  rw [ProperPart.nonempty_iff, ← Module.coe_length,
    Module.length_eq_rank, ← Cardinal.one_lt_toENat]
  norm_cast

/-- The Tits building of a vector space of dimension greater than two is connected. -/
lemma isConnected (h : 2 < Module.rank K V) : SSet.IsConnected (titsBuilding K V) := by
  refine isConnected_nerve_properPart ?_
  rw [← Module.coe_length, Module.length_eq_rank]
  exact WithBot.coe_lt_coe.2 (Cardinal.ofNat_lt_toENat.2 h)

end titsBuilding

variable (K : Type*) (V : Type v) [DivisionRing K] [AddCommGroup V] [Module K V]
  {A : Type u'} [Category.{v'} A] [HasCoproducts.{v} A] [Abelian A] [AB4OfSize.{v} A] (R : A)

/-- **The Solomon–Tits theorem**, in its homological form. The map from the Tits building of an
`m`-dimensional vector space `V` to a point induces an isomorphism on homology in every degree other
than `m - 2`, where the subtraction is truncated at zero. The coefficients are an arbitrary object
`R` of an abelian category with exact coproducts; `R = ℤ` gives integral homology.

For `m ≥ 3` the case of degree zero says that the building has the zeroth homology of a point. For
`m = 2` the building is the discrete set of lines of `V`, and only positive degrees are covered.
For `m ≤ 1` the building is empty, and again only positive degrees are covered.
If `V` is infinite-dimensional, then `finrank K V = 0` and the statement covers all positive
degrees; for degree zero see `TauCeti.titsBuilding.isConnected`. -/
theorem solomonTits {k : ℕ} (hk : k ≠ finrank K V - 2) :
    IsIso (SSet.homologyMap (terminal.from (titsBuilding K V)) R k) := by
  have hdim : Order.krullDim (Submodule K V) = (Cardinal.toENat (Module.rank K V) : ℕ∞) := by
    rw [← Module.coe_length, Module.length_eq_rank]
  obtain h | h | h := lt_trichotomy (Module.rank K V) (k + 2 : ℕ)
  · refine isIso_homologyMap_terminal_nerve_properPart_of_krullDim_lt R (fun hk₀ ↦ hk ?_) ?_
    · have := finrank_lt_of_rank_lt h
      lia
    · rw [hdim]
      exact WithBot.coe_lt_coe.2 (Cardinal.toENat_lt_natCast.2 h)
  · have := finrank_eq_of_rank_eq h
    lia
  · refine isIso_homologyMap_terminal_nerve_properPart_of_lt_krullDim R ?_
    rw [hdim]
    exact WithBot.coe_lt_coe.2 (Cardinal.natCast_lt_toENat.2 h)

end TauCeti
