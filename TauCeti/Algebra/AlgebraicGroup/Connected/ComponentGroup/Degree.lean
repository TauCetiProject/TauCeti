/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.Galois
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Components
import TauCeti.Algebra.AlgebraicGroup.Connected.Descent
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Points
import TauCeti.Topology.ConnectedComponents

/-!
# The degree of the component group

Let `G` be an affine group of finite type over a field `k`, with coordinate Hopf algebra `O(G)`
and identity component `G°`, cut out by `TauCeti.HopfAlgebra.identityComponentHopfIdeal`. The
coordinate algebra of the component group `π₀(G) = G ⧸ G°` is the algebra `O(G)^{G°}` of functions
on `G` invariant under right translation by `G°`, the right coinvariants of that Hopf ideal.

This file computes its dimension, the degree of the finite étale group `π₀(G)`.

* It is the number of connected components of `G_K` for every algebraically closed field `K`
  over `k` (`TauCeti.FiniteTypeCommHopfAlgCat.
  finrank_coinvariants_identityComponentHopfIdeal_eq_natCard_connectedComponents`), that is, the
  order of the geometric component group
  (`TauCeti.FiniteTypeCommHopfAlgCat.finrank_coinvariants_identityComponentHopfIdeal`).
* In particular `π₀(G)` is trivial exactly when `G` is geometrically connected
  (`TauCeti.FiniteTypeCommHopfAlgCat.
  coinvariants_identityComponentHopfIdeal_eq_bot_iff_geometricallyConnected`).
* A group with trivial identity component has as many geometric components as the dimension of
  its coordinate algebra.
* The geometric points of `π₀(G)` are the geometric connected components of `G`: two geometric
  points of `G` lie in the same geometric component exactly when they agree on `O(G)^{G°}`, and
  every geometric point of `π₀(G)` is the restriction of a geometric point of `G`.

The number of connected components of `G` itself can be smaller: over `ℚ` the group `μ₃` has the
two components `t = 1` and `t² + t + 1 = 0`, and three geometric components, and `π₀(μ₃) = μ₃`
has degree three.

The computation rests on the compatibility of `π₀` with extension of the base field: for a field
extension `K / k`, inseparable or not, the functions on `G_K` invariant under `(G_K)°` are the
scalar extension of the functions on `G` invariant under `G°`
(`TauCeti.CommHopfAlgCat.coinvariants_identityComponentHopfIdeal_baseChange`), because both the
identity component and the invariant functions commute with field extension. Over an
algebraically closed field the invariant functions are the functions on the finite set of
connected components.

No normality of `G°` is used: the invariant functions of any closed subgroup form a subalgebra.

## Main declarations

* `TauCeti.CommHopfAlgCat.coinvariants_identityComponentHopfIdeal_baseChange`: the coordinate
  algebra of `π₀(G)` commutes with extension of the base field.
* `TauCeti.CommHopfAlgCat.finrank_coinvariants_identityComponentHopfIdeal_baseChange`: the degree
  of `π₀(G)` is invariant under extension of the base field.
* `TauCeti.FiniteTypeCommHopfAlgCat.finrank_coinvariants_identityComponentHopfIdeal`: the degree
  of `π₀(G)` is the number of geometric connected components of `G`.
* `TauCeti.FiniteTypeCommHopfAlgCat.
    coinvariants_identityComponentHopfIdeal_eq_bot_iff_geometricallyConnected`: `π₀(G)` is trivial
  exactly when `G` is geometrically connected.
* `TauCeti.FiniteTypeCommHopfAlgCat.geometricComponentMap_eq_iff_comp_val_coinvariants_eq` and
  `TauCeti.FiniteTypeCommHopfAlgCat.exists_geometricPoint_comp_val_coinvariants_eq`: the geometric
  points of `π₀(G)` are the geometric connected components of `G`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 1.34, Proposition 2.37 and
  Definition 2.38, and Proposition 5.58.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §§6.5–6.7.
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace CommHopfAlgCat

universe u u' v

variable {k : Type u} {K : Type u'} [Field k] [Field K] [Algebra k K]
variable {A : _root_.CommHopfAlgCat.{v} k} [Algebra.FiniteType k A]

/-- **The coordinate algebra of the component group commutes with extension of the base field.**
For an affine group `G` of finite type over a field `k` and a field extension `K / k`, the
functions on `G_K` invariant under the identity component of `G_K` are the scalar extension of
the functions on `G` invariant under the identity component of `G`, as subalgebras of
`K ⊗[k] O(G)`. The extension may be inseparable. -/
theorem coinvariants_identityComponentHopfIdeal_baseChange :
    (HopfAlgebra.identityComponentHopfIdeal (k := K) (H := baseChange (K := K) A)).coinvariants =
      (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := A)).coinvariants.baseChange K := by
  rw [← baseChangeHopfIdeal_identityComponentHopfIdeal, coinvariants_baseChangeHopfIdeal]

/-- **The degree of the component group is invariant under extension of the base field.** For an
affine group `G` of finite type over a field `k` and a field extension `K / k`, the algebra of
functions on `G_K` invariant under the identity component of `G_K` has the same dimension over
`K` as the algebra of functions on `G` invariant under the identity component of `G` has over
`k`. -/
theorem finrank_coinvariants_identityComponentHopfIdeal_baseChange :
    Module.finrank K (HopfAlgebra.identityComponentHopfIdeal (k := K)
        (H := baseChange (K := K) A)).coinvariants =
      Module.finrank k (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := A)).coinvariants := by
  rw [← baseChangeHopfIdeal_identityComponentHopfIdeal,
    ← (coinvariantsBaseChangeEquiv (S := K)
      (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := A))).toLinearEquiv.finrank_eq,
    Module.finrank_baseChange]

end CommHopfAlgCat

namespace FiniteTypeCommHopfAlgCat

universe u

variable {k : Type u} [Field k]

/-- Over an algebraically closed field, the algebra of functions invariant under the identity
component has dimension the number of connected components: the component group `π₀(G)` is the
constant group of the connected components of `G`. -/
theorem finrank_coinvariants_identityComponentHopfIdeal_of_isAlgClosed [IsAlgClosed k]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    Module.finrank k (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).coinvariants =
      Nat.card (ConnectedComponents (PrimeSpectrum H)) := by
  rw [coinvariants_identityComponentHopfIdeal_eq_range,
    ← (AlgEquiv.ofInjective _ (componentCoordinateMap_injective H)).toLinearEquiv.finrank_eq,
    ConstantGroup.finrank_coordinateRing]

/-- **The degree of the component group is the number of connected components over an
algebraically closed field.** For an affine group `G` of finite type over a field `k` and an
algebraically closed field `K` over `k`, the algebra `O(G)^{G°}` of functions invariant under the
identity component, the coordinate algebra of `π₀(G)`, has dimension the number of connected
components of `G_K`. -/
theorem finrank_coinvariants_identityComponentHopfIdeal_eq_natCard_connectedComponents
    (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K] (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    Module.finrank k (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).coinvariants =
      Nat.card (ConnectedComponents (PrimeSpectrum (K ⊗[k] H))) := by
  rw [← CommHopfAlgCat.finrank_coinvariants_identityComponentHopfIdeal_baseChange (K := K)]
  exact finrank_coinvariants_identityComponentHopfIdeal_of_isAlgClosed (baseChange (K := K) H)

/-- **The degree of the component group is the number of geometric connected components**
(Milne, Definition 2.38). For an affine group `G` of finite type over a field, the algebra
`O(G)^{G°}` of functions invariant under the identity component, the coordinate algebra of
`π₀(G)`, has dimension the order of the geometric component group. -/
theorem finrank_coinvariants_identityComponentHopfIdeal (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    Module.finrank k (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).coinvariants =
      Nat.card (geometricComponentGroup H) :=
  finrank_coinvariants_identityComponentHopfIdeal_eq_natCard_connectedComponents
    (AlgebraicClosure k) H

/-- **The component group is trivial exactly when the group is geometrically connected.** For an
affine group `G` of finite type over a field, the only functions invariant under the identity
component are the constants if and only if `G` is geometrically connected. -/
theorem coinvariants_identityComponentHopfIdeal_eq_bot_iff_geometricallyConnected
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).coinvariants = ⊥ ↔
      geometricallyConnectedCommHopfAlgProperty k H.obj := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have : Nontrivial H := Bialgebra.nontrivial k
    have hcard : Nat.card (geometricComponentGroup H) = 1 := by
      rw [← finrank_coinvariants_identityComponentHopfIdeal, h, Subalgebra.finrank_bot]
    obtain ⟨hsub, hne⟩ := Nat.card_eq_one_iff_unique.mp hcard
    have := preconnectedSpace_iff_subsingleton_connectedComponents.mpr hsub
    have := ConnectedComponents.nonempty_iff_nonempty.mp hne
    exact (geometricallyConnectedCommHopfAlgProperty_iff_connectedSpace_baseChange k
      (AlgebraicClosure k) H.obj).mpr ⟨‹_›⟩
  · have := h.connectedSpace
    rw [HopfAlgebra.identityComponentHopfIdeal_eq_bot_iff_connectedSpace.mpr this,
      HopfIdeal.coinvariants_bot]

/-- **A group with trivial identity component has as many geometric connected components as the
dimension of its coordinate algebra.** If the identity component of an affine group `G` of finite
type over a field is trivial, so that `G = π₀(G)` is finite étale, the dimension of `O(G)` is the
order of the geometric component group. -/
theorem finrank_eq_natCard_geometricComponentGroup_of_identityComponentHopfIdeal_eq_augmentation
    (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    (h : HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H) = HopfIdeal.augmentation k H) :
    Module.finrank k H = Nat.card (geometricComponentGroup H) := by
  rw [← finrank_coinvariants_identityComponentHopfIdeal, h, HopfIdeal.coinvariants_augmentation,
    ← Subalgebra.topEquiv.toLinearEquiv.finrank_eq]

section RationalPoints

variable [IsAlgClosed k] (H : FiniteTypeCommHopfAlgCat.{u, u} k)

/-- **Over an algebraically closed field, two rational points lie in the same connected component
exactly when they agree on the functions invariant under the identity component.** The value of a
rational point of `G` on `O(G)^{G°}` is its image in `π₀(G)`. -/
theorem rationalComponentMap_eq_iff_comp_val_coinvariants_eq
    (g g' : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k)) :
    rationalComponentMap H g = rationalComponentMap H g' ↔
      g.ofConv.comp (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).coinvariants.val =
        g'.ofConv.comp
          (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).coinvariants.val := by
  rw [coinvariants_identityComponentHopfIdeal_eq_range,
    ← AlgHom.cancel_right (componentCoordinateMap H).rangeRestrict_surjective,
    AlgHom.comp_assoc, AlgHom.comp_assoc, AlgHom.val_comp_rangeRestrict,
    eval_componentCoordinateMap, eval_componentCoordinateMap]
  refine ⟨fun h ↦ by rw [h], fun h ↦ (ConstantGroup.pointsMulEquiv k _).injective ?_⟩
  rw [ConstantGroup.pointsMulEquiv_apply, ConstantGroup.pointsMulEquiv_apply, h]

/-- **Over an algebraically closed field, every point of the component group comes from a
rational point of the group.** Every `k`-algebra homomorphism `O(G)^{G°} → k` is the restriction of
a rational point of `G`. -/
theorem exists_rationalPoint_comp_val_coinvariants_eq
    (φ : (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).coinvariants →ₐ[k] k) :
    ∃ g : HopfAlgebra.points (R := k) (H := H) (CommAlgCat.of k k),
      g.ofConv.comp (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).coinvariants.val =
        φ := by
  have hrange := coinvariants_identityComponentHopfIdeal_eq_range H
  have hmem (x) : componentCoordinateMap H x ∈
      (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).coinvariants :=
    hrange ▸ AlgHom.mem_range_self _ x
  obtain ⟨C, hC⟩ := (ConstantGroup.pointsMulEquiv k _).surjective
    (WithConv.toConv (φ.comp ((componentCoordinateMap H).codRestrict _ hmem)))
  obtain ⟨g, rfl⟩ := rationalComponentMap_surjective H C
  refine ⟨g, AlgHom.ext fun b ↦ ?_⟩
  have hb : (b : H) ∈ (componentCoordinateMap H).range := hrange ▸ b.property
  obtain ⟨x, hx⟩ := (AlgHom.mem_range _).mp hb
  rw [ConstantGroup.pointsMulEquiv_apply, ← eval_componentCoordinateMap] at hC
  have h := AlgHom.congr_fun (WithConv.toConv_injective hC) x
  rw [AlgHom.comp_apply, AlgHom.comp_apply] at h
  rw [AlgHom.comp_apply, Subalgebra.coe_val, ← hx, h]
  exact congrArg φ (Subtype.ext hx)

end RationalPoints

section GeometricPoints

variable (H : FiniteTypeCommHopfAlgCat.{u, u} k)

/-- **Two geometric points lie in the same geometric connected component exactly when they agree
on the functions invariant under the identity component.** For an affine group `G` of finite type
over a field `k`, the value of a geometric point of `G` on `O(G)^{G°}` is its image in `π₀(G)`:
the geometric points of `π₀(G)` are the geometric connected components of `G`. -/
theorem geometricComponentMap_eq_iff_comp_val_coinvariants_eq
    (g g' : WithConv (H →ₐ[k] AlgebraicClosure k)) :
    geometricComponentMap H g = geometricComponentMap H g' ↔
      g.ofConv.comp (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).coinvariants.val =
        g'.ofConv.comp
          (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).coinvariants.val := by
  have key (g : WithConv (H →ₐ[k] AlgebraicClosure k)) :
      (AlgHom.baseChangePointsMulEquiv (K := AlgebraicClosure k) g).ofConv.comp
          (Algebra.TensorProduct.map (AlgHom.id (AlgebraicClosure k) (AlgebraicClosure k))
            (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).coinvariants.val) =
        AlgHom.liftEquiv k (AlgebraicClosure k) _ (AlgebraicClosure k) (g.ofConv.comp
          (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).coinvariants.val) :=
    Algebra.TensorProduct.ext' fun a b ↦ by simp
  rw [geometricComponentMap_apply, geometricComponentMap_apply,
    rationalComponentMap_eq_iff_comp_val_coinvariants_eq,
    CommHopfAlgCat.coinvariants_identityComponentHopfIdeal_baseChange, Subalgebra.baseChange,
    ← AlgHom.cancel_right (AlgHom.rangeRestrict_surjective _), AlgHom.comp_assoc,
    AlgHom.comp_assoc, AlgHom.val_comp_rangeRestrict, key, key, Equiv.apply_eq_iff_eq]

/-- **Every geometric point of the component group comes from a geometric point of the group.**
For an affine group `G` of finite type over a field `k`, every `k`-algebra homomorphism from
`O(G)^{G°}` to an algebraic closure of `k` is the restriction of a geometric point of `G`. -/
theorem exists_geometricPoint_comp_val_coinvariants_eq
    (φ : (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).coinvariants →ₐ[k]
      AlgebraicClosure k) :
    ∃ g : WithConv (H →ₐ[k] AlgebraicClosure k),
      g.ofConv.comp (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).coinvariants.val =
        φ := by
  let K := AlgebraicClosure k
  let I := HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)
  have key := exists_rationalPoint_comp_val_coinvariants_eq (baseChange (K := K) H)
  rw [← CommHopfAlgCat.baseChangeHopfIdeal_identityComponentHopfIdeal] at key
  obtain ⟨g, hg⟩ := key ((AlgHom.liftEquiv k K _ K φ).comp
    (CommHopfAlgCat.coinvariantsBaseChangeEquiv (S := K) I).symm.toAlgHom)
  refine ⟨(AlgHom.baseChangePointsMulEquiv (K := K)).symm g, AlgHom.ext fun b ↦ ?_⟩
  have hb : (1 : K) ⊗ₜ[k] (b : H) ∈ (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I).coinvariants :=
    CommHopfAlgCat.tmul_mem_coinvariants_baseChangeHopfIdeal I 1 b.property
  have hsymm : (CommHopfAlgCat.coinvariantsBaseChangeEquiv (S := K) I).symm
      ⟨(1 : K) ⊗ₜ[k] (b : H), hb⟩ = (1 : K) ⊗ₜ[k] b :=
    (AlgEquiv.symm_apply_eq _).mpr (Subtype.ext (by
      rw [CommHopfAlgCat.coe_coinvariantsBaseChangeEquiv, Algebra.TensorProduct.map_tmul]
      rfl))
  have h := AlgHom.congr_fun hg ⟨(1 : K) ⊗ₜ[k] (b : H), hb⟩
  rw [AlgHom.comp_apply, Subalgebra.coe_val, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, hsymm,
    AlgHom.liftEquiv_tmul, one_smul] at h
  rw [AlgHom.comp_apply, AlgHom.baseChangePointsMulEquiv_symm_apply, Subalgebra.coe_val, h]

end GeometricPoints

end FiniteTypeCommHopfAlgCat

end TauCeti
