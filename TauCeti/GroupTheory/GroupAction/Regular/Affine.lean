/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import TauCeti.Algebra.GroupAction.TypeTags
public import TauCeti.GroupTheory.GroupAction.Regular.Basic
public import TauCeti.LinearAlgebra.AffineSpace.AffineGroup.Subgroups
import Mathlib.Algebra.Module.TransferInstance
import TauCeti.Algebra.Module.ZMod.SMulCommClass
import TauCeti.GroupTheory.GroupAction.Effective

/-!
# Groups with a commutative regular normal subgroup as groups of affine maps

Let a group `G` act on `Ω`, and let `N` be a commutative normal subgroup of `G` that acts
regularly on `Ω` (`MulAction.IsPretransitive N Ω` and `IsCancelSMul N Ω`). A base point `a : Ω`
gives the coordinates `x ↦ Additive.ofMul ((MulAction.regularEquiv N a).symm x)` on `Ω`, with
values in the additive group `Additive N`: the coordinate of `n • a` is `n`. In these coordinates
each `g : G` acts as an affine map: its linear part is conjugation by `g` on `N`, and it sends `0`
to the coordinate of `g • a`. The elements of `N` act as the translations.

The scalars are any ring `K` for which `Additive N` is a `K`-module and conjugation by the elements
of `G` is `K`-linear, the hypothesis `SMulCommClass (ConjAct G) K (Additive N)`. It holds for
`K = ℤ` with no condition on `N`, and for `K = ZMod p` when `n ^ p = 1` for all `n : N`, where the
module structure is `AddCommGroup.zmodModule`; `p` need not be prime. So a group with a regular
normal subgroup that is elementary abelian of exponent `p` is a group of affine maps of a vector
space over the field with `p` elements. The underlying function of the affine map of `g` does not
depend on `K`.

The image of `G` is the group of all affine maps whose linear part is the linear part of the image
of an element of the stabilizer of `a`. This is the group `H.comap AffineEquiv.linearHom`, written
`V ⋊ H`, for `H` the group of linear parts of the stabilizer of `a`, so the results on subgroups
of the affine group containing the translations
(`Subgroup.isPreprimitive_comap_linearHom_iff`,
`Subgroup.isMultiplyPretransitive_succ_comap_linearHom_iff`) apply to it. For a faithful action,
`G` is isomorphic to this group, compatibly with the two actions.

## Main definitions

* `Subgroup.regularAffineHom`: the homomorphism `G →* (Additive N ≃ᵃ[K] Additive N)` determined by
  a base point.
* `Subgroup.regularAffineMulEquiv`: for a faithful action, the isomorphism from `G` to the group
  of affine maps with linear part in the group of linear parts of the stabilizer of the base point.

## Main results

* `Subgroup.regularAffineHom_apply`, `Subgroup.regularAffineHom_apply_regularEquiv_symm`: the
  affine map of `g` is the action of `g` in coordinates.
* `Subgroup.linear_regularAffineHom_apply`: its linear part is conjugation by `g`.
* `Subgroup.regularAffineHom_coe`, `Subgroup.map_regularAffineHom`: the elements of `N` act as
  translations, and `N` maps onto the group of all translations.
* `Subgroup.comap_regularAffineHom_stabilizer_zero`: the elements whose affine map fixes `0` are
  those fixing the base point.
* `Subgroup.ker_regularAffineHom`, `Subgroup.regularAffineHom_injective`: the kernel is the kernel
  of the action, so the homomorphism is injective for a faithful action.
* `Subgroup.range_regularAffineHom`: the image of the homomorphism is the group of all affine maps
  of `Additive N` whose linear part is the linear part of the image of an element of the
  stabilizer of `a`.
* `Subgroup.regularAffineHom_smul_base`: moving the base point by `n : N` conjugates the
  homomorphism by a translation.
* `Subgroup.isPreprimitive_regularAffineHom_iff`,
  `Subgroup.isMultiplyPretransitive_regularAffineHom_iff`: the group of affine maps with linear
  part in the group of linear parts of the stabilizer of `a` is preprimitive, or `k`-pretransitive,
  on `Additive N` if and only if `G` is on `Ω`.
* `Subgroup.exists_affineEquiv_map_eq_range_constVAddHom`,
  `Subgroup.exists_affineEquiv_map_eq_range_constVAddHom_zmod`,
  `Subgroup.exists_affineEquiv_map_eq_range_constVAddHom_int`: a faithful action on a nonempty
  type with a commutative transitive normal subgroup `N` is, up to a bijection onto a module in
  the universe of the type, an action by affine maps in which `N` is the group of all
  translations; over a general ring `K`, over `ZMod p`, and over `ℤ`.

## References

* P. J. Cameron, *Permutation Groups*, London Mathematical Society Student Texts 45, Cambridge
  University Press, 1999, §1.7.
* J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics 163, Springer,
  1996, Exercise 1.6.16 and §7.2.
-/

public section

open AffineEquiv MulAction Additive
open scoped IsMulCommutative

namespace Subgroup

universe u

variable (K : Type*) {G : Type*} {Ω : Type u} [Ring K] [Group G] [MulAction G Ω] (N : Subgroup G)
  [N.Normal] [IsMulCommutative N] [Module K (Additive N)]
  [SMulCommClass (ConjAct G) K (Additive N)] [IsPretransitive N Ω] [IsCancelSMul N Ω] (a : Ω)

/-- For a commutative normal subgroup `N` of `G` acting regularly on `Ω`, a ring `K` over which
`Additive N` is a module and conjugation by the elements of `G` is linear, and a base point `a`,
the homomorphism sending `g : G` to its action on `Ω` read in the coordinates
`x ↦ Additive.ofMul ((MulAction.regularEquiv N a).symm x)`. It is the affine map of `Additive N`
whose linear part is conjugation by `g` and which sends `0` to the coordinate of `g • a`. -/
noncomputable def regularAffineHom : G →* (Additive N ≃ᵃ[K] Additive N) where
  toFun g :=
    { toEquiv := ((regularEquiv N a).symm.trans ofMul).permCongr (toPerm g)
      linear := (MulEquiv.toAdditive (MulAut.conjNormal g)).toLinearEquiv
        (smul_comm (ConjAct.toConjAct g))
      map_vadd' := fun p v ↦ by
        simp only [Equiv.permCongr_apply, Equiv.trans_apply, Equiv.symm_trans_apply,
          Equiv.symm_symm, toPerm_apply, regularEquiv_apply, vadd_eq_add, toMul_add, mul_smul,
          ofMul_symm_eq]
        -- By definition the linear part sends `v` to `ofMul (MulAut.conjNormal g v.toMul)`, and
        -- addition in `Additive N` is multiplication in `N`.
        exact congrArg ofMul (regularEquiv_symm_apply_smul_smul a (p.toMul • a) g v.toMul) }
  map_one' := toEquiv_injective <| map_one <|
    ((regularEquiv N a).symm.trans ofMul).permCongrHom.toMonoidHom.comp (toPermHom G Ω)
  map_mul' := fun g h ↦ toEquiv_injective <| map_mul
    (((regularEquiv N a).symm.trans ofMul).permCongrHom.toMonoidHom.comp (toPermHom G Ω)) g h

/-- The affine map `regularAffineHom K N a g` sends the coordinate `v` of the point
`v.toMul • a` to the coordinate of `g • v.toMul • a`. -/
@[simp]
theorem regularAffineHom_apply (g : G) (v : Additive N) :
    regularAffineHom K N a g v = ofMul ((regularEquiv N a).symm (g • v.toMul • a)) := by
  simp [regularAffineHom]

/-- The coordinates `x ↦ Additive.ofMul ((MulAction.regularEquiv N a).symm x)` carry the action
of `g` on `Ω` to the affine map `regularAffineHom K N a g`. -/
theorem regularAffineHom_apply_regularEquiv_symm (g : G) (x : Ω) :
    regularAffineHom K N a g (ofMul ((regularEquiv N a).symm x)) =
      ofMul ((regularEquiv N a).symm (g • x)) := by
  rw [regularAffineHom_apply, toMul_ofMul, regularEquiv_symm_smul]

/-- The linear part of `regularAffineHom K N a g` is conjugation by `g` on `N`. -/
@[simp]
theorem linear_regularAffineHom_apply (g : G) (v : Additive N) :
    (regularAffineHom K N a g).linear v = ofMul (MulAut.conjNormal g v.toMul) :=
  (rfl)

/-- An element `n` of `N` acts in coordinates as the translation by `n`. -/
@[simp]
theorem regularAffineHom_coe (n : N) :
    regularAffineHom K N a n = constVAdd K (Additive N) (ofMul n) :=
  AffineEquiv.ext fun v ↦ by
    rw [regularAffineHom_apply, ← Subgroup.smul_def, regularEquiv_symm_apply_smul_eq_mul,
      regularEquiv_symm_apply_smul, ofMul_mul, ofMul_toMul, constVAdd_apply, vadd_eq_add]

/-- The image of `N` under `regularAffineHom K N a` is the group of all translations of
`Additive N`. -/
theorem map_regularAffineHom :
    N.map (regularAffineHom K N a) = (constVAddHom K (Additive N)).range := by
  ext f
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hn, rfl⟩
    exact ⟨.ofAdd (ofMul ⟨n, hn⟩), (regularAffineHom_coe K N a ⟨n, hn⟩).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨v.toAdd.toMul, v.toAdd.toMul.property, regularAffineHom_coe K N a _⟩

/-- The affine map `regularAffineHom K N a g` fixes `0` if and only if `g` fixes the base point
`a`. -/
theorem comap_regularAffineHom_stabilizer_zero :
    (stabilizer (Additive N ≃ᵃ[K] Additive N) (0 : Additive N)).comap (regularAffineHom K N a) =
      stabilizer G a := by
  ext g
  simp [mem_stabilizer_iff, AffineEquiv.smul_def, regularEquiv_symm_apply_eq_iff,
    eq_comm (a := a)]

/-- The kernel of `regularAffineHom K N a` is the kernel of the action of `G` on `Ω`. -/
theorem ker_regularAffineHom :
    (regularAffineHom K N a).ker = (toPermHom G Ω).ker := by
  ext g
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, AffineEquiv.ext_iff, Equiv.ext_iff]
  refine (((regularEquiv N a).symm.trans ofMul).forall_congr fun x ↦ ?_).symm
  simp

/-- For a faithful action of `G` on `Ω`, the homomorphism `regularAffineHom K N a` is
injective. -/
theorem regularAffineHom_injective [FaithfulSMul G Ω] :
    Function.Injective (regularAffineHom K N a) := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_regularAffineHom, ker_toPermHom_eq_bot]

/-- The image of `regularAffineHom K N a` consists of the affine maps of `Additive N` whose linear
part is the linear part of the image of an element of the stabilizer of `a`. -/
theorem range_regularAffineHom :
    (regularAffineHom K N a).range =
      ((stabilizer G a).map (linearHom.comp (regularAffineHom K N a))).comap linearHom := by
  have h : (N.map (regularAffineHom K N a)).map linearHom = ⊥ :=
    (map_eq_bot_iff _).mpr (by rw [map_regularAffineHom, ker_linearHom])
  rw [← comap_map_linearHom_eq_self (G := (regularAffineHom K N a).range)
      (map_regularAffineHom K N a ▸ map_le_range _ _), MonoidHom.range_eq_map,
    ← (N.isComplement'_stabilizer_of_regular a).sup_eq_top, map_sup, map_sup, h, bot_sup_eq,
    map_map]

/-- Moving the base point from `a` to `n • a`, for `n : N`, conjugates `regularAffineHom K N a` by
the translation by `-n`. -/
theorem regularAffineHom_smul_base (n : N) (g : G) :
    regularAffineHom K N (n • a) g =
      MulAut.conj (constVAdd K (Additive N) (-ofMul n)) (regularAffineHom K N a g) := by
  rw [← ofMul_inv, ← regularAffineHom_coe K N a, MulAut.conj_apply, ← map_mul, ← map_inv,
    ← map_mul]
  refine AffineEquiv.ext fun v ↦ ?_
  rw [regularAffineHom_apply, regularAffineHom_apply, regularEquiv_smul_base_symm_apply,
    mul_smul, mul_smul, ← Subgroup.smul_def n⁻¹, regularEquiv_symm_apply_smul_eq_mul, mul_comm,
    ← InvMemClass.coe_inv, inv_inv, ← Subgroup.smul_def n, ← mul_smul, ← mul_smul,
    mul_comm n v.toMul]

section Faithful

variable [FaithfulSMul G Ω]

/-- For a faithful action of `G` on `Ω` with a commutative regular normal subgroup `N`, a ring `K`
over which conjugation on `Additive N` is linear, and a base point `a`, the isomorphism from `G` to
the group of affine maps of `Additive N` whose linear part is the linear part of the image of an
element of the stabilizer of `a`. It is `regularAffineHom K N a` with its codomain restricted to
its range, `range_regularAffineHom`. -/
noncomputable def regularAffineMulEquiv :
    G ≃* ((stabilizer G a).map (linearHom.comp (regularAffineHom K N a))).comap
      (linearHom : (Additive N ≃ᵃ[K] Additive N) →* Additive N ≃ₗ[K] Additive N) :=
  (MonoidHom.ofInjective (regularAffineHom_injective K N a)).trans
    (MulEquiv.subgroupCongr (range_regularAffineHom K N a))

/-- The isomorphism `regularAffineMulEquiv K N a` sends `g` to `regularAffineHom K N a g`. -/
@[simp]
theorem coe_regularAffineMulEquiv_apply (g : G) :
    (regularAffineMulEquiv K N a g : Additive N ≃ᵃ[K] Additive N) = regularAffineHom K N a g :=
  (rfl)

/-- The inverse of `regularAffineMulEquiv K N a` sends an affine map `f` to the element of `G`
whose image under `regularAffineHom K N a` is `f`. -/
@[simp]
theorem regularAffineHom_regularAffineMulEquiv_symm_apply
    (f : ((stabilizer G a).map (linearHom.comp (regularAffineHom K N a))).comap
      (linearHom : (Additive N ≃ᵃ[K] Additive N) →* Additive N ≃ₗ[K] Additive N)) :
    regularAffineHom K N a ((regularAffineMulEquiv K N a).symm f) = f := by
  rw [← coe_regularAffineMulEquiv_apply, MulEquiv.apply_symm_apply]

end Faithful

/-- The coordinates `x ↦ Additive.ofMul ((MulAction.regularEquiv N a).symm x)`, as an equivariant
map along `regularAffineHom K N a` with its codomain restricted to its range. -/
private noncomputable def regularCoordHom :
    Ω →ₑ[(regularAffineHom K N a).rangeRestrict] Additive N where
  toFun x := ofMul ((regularEquiv N a).symm x)
  map_smul' g x := by
    rw [Subgroup.smul_def, AffineEquiv.smul_def, MonoidHom.coe_rangeRestrict,
      regularAffineHom_apply_regularEquiv_symm]

variable {K N a} in
/-- Let `N` be a commutative normal subgroup of `G` acting regularly on `Ω`, `K` a ring over which
conjugation on `Additive N` is linear, and `a : Ω`. The group of affine maps of `Additive N` whose
linear part is the linear part of the image of an element of the stabilizer of `a` is preprimitive
on `Additive N` if and only if `G` is preprimitive on `Ω` (Mathlib's `MulAction.IsPreprimitive`,
which holds for an action on at most one point). No faithfulness is assumed. -/
theorem isPreprimitive_regularAffineHom_iff :
    IsPreprimitive (((stabilizer G a).map (linearHom.comp (regularAffineHom K N a))).comap
        (linearHom : (Additive N ≃ᵃ[K] Additive N) →* Additive N ≃ₗ[K] Additive N))
      (Additive N) ↔ IsPreprimitive G Ω := by
  rw [← range_regularAffineHom K N a]
  exact (isPreprimitive_congr (regularAffineHom K N a).rangeRestrict_surjective
    (f := regularCoordHom K N a) ((regularEquiv N a).symm.trans ofMul).bijective).symm

variable {K N a} in
/-- Let `N` be a commutative normal subgroup of `G` acting regularly on `Ω`, `K` a ring over which
conjugation on `Additive N` is linear, and `a : Ω`. The group of affine maps of `Additive N` whose
linear part is the linear part of the image of an element of the stabilizer of `a` is
`k`-pretransitive on `Additive N` if and only if `G` is `k`-pretransitive on `Ω` (Mathlib's
`MulAction.IsMultiplyPretransitive`, which asks for no minimum number of points). No faithfulness
is assumed. -/
theorem isMultiplyPretransitive_regularAffineHom_iff (k : ℕ) :
    IsMultiplyPretransitive
        (((stabilizer G a).map (linearHom.comp (regularAffineHom K N a))).comap
          (linearHom : (Additive N ≃ᵃ[K] Additive N) →* Additive N ≃ₗ[K] Additive N))
        (Additive N) k ↔ IsMultiplyPretransitive G Ω k := by
  rw [← range_regularAffineHom K N a]
  exact (IsPretransitive.of_embedding_congr (regularAffineHom K N a).rangeRestrict_surjective
    (f := regularCoordHom K N a) ((regularEquiv N a).symm.trans ofMul).bijective).symm

section Exists

variable [Nonempty Ω] [FaithfulSMul G Ω]

omit [IsCancelSMul N Ω] in
/-- Let `G` act faithfully on a nonempty type `Ω`, and let `N` be a commutative transitive normal
subgroup of `G` (it is then regular), with `Additive N` a module over a ring `K` for which
conjugation by the elements of `G` is `K`-linear. Then there are a `K`-module `V` in the universe
of `Ω`, a bijection `f : Ω ≃ V` and an injective homomorphism `φ` from `G` to the affine
automorphisms of `V` such that `f` carries the action of `g` to `φ g`, and `φ` maps `N` onto the
group of all translations. -/
theorem exists_affineEquiv_map_eq_range_constVAddHom :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V) (f : Ω ≃ V) (φ : G →* (V ≃ᵃ[K] V)),
      Function.Injective φ ∧ (∀ (g : G) (x : Ω), f (g • x) = φ g (f x)) ∧
        N.map φ = (constVAddHom K V).range := by
  obtain ⟨a⟩ := ‹Nonempty Ω›
  have : IsCancelSMul N Ω := isCancelSMul_of_isMulCommutative
  let c : Ω ≃ Additive N := (regularEquiv N a).symm.trans ofMul
  let : AddCommGroup Ω := c.addCommGroup
  let : Module K Ω := c.addEquiv.module K
  let L : Ω ≃ᵃ[K] Additive N := (c.addEquiv.linearEquiv K).toAffineEquiv
  let φ : G →* (Ω ≃ᵃ[K] Ω) :=
    { toFun g := (L.trans (regularAffineHom K N a g)).trans L.symm
      map_one' := by ext x; simp
      map_mul' g h := by ext x; simp }
  have hφ (g : G) (x : Ω) : φ g x = g • x :=
    c.symm_apply_eq.mpr (regularAffineHom_apply_regularEquiv_symm K N a g x)
  have hT (n : N) : φ n = constVAdd K Ω (c.symm (ofMul n)) :=
    AffineEquiv.ext fun x ↦
      (congrArg (fun f ↦ L.symm (f (L x))) (regularAffineHom_coe K N a n)).trans
        ((L.symm.map_vadd (L x) (ofMul n)).trans (congrArg _ (L.symm_apply_apply x)))
  refine ⟨Ω, inferInstance, inferInstance, Equiv.refl Ω, φ, fun g h hgh ↦ ?_,
    fun g x ↦ (hφ g x).symm, ?_⟩
  · exact FaithfulSMul.eq_of_smul_eq_smul fun x ↦ by rw [← hφ, ← hφ, hgh]
  · ext f
    exact ⟨fun ⟨n, hn, h⟩ ↦ ⟨.ofAdd (c.symm (ofMul ⟨n, hn⟩)), (hT ⟨n, hn⟩).symm.trans h⟩,
      fun ⟨v, h⟩ ↦ ⟨(c v.toAdd).toMul, (c v.toAdd).toMul.property, (hT _).trans (by simpa using h)⟩⟩

omit [IsCancelSMul N Ω] in
/-- **Recognition of affine groups.** Let `G` act faithfully on a nonempty type `Ω`, and let `N` be
a commutative transitive normal subgroup of `G` (it is then regular) with `n ^ p = 1` for all
`n : N`, for a natural number `p`, not assumed prime. Then there are a `ZMod p`-module `V` in the
universe of `Ω`, a bijection `f : Ω ≃ V` and an injective homomorphism `φ` from `G` to the affine
automorphisms of `V` such that `f` carries the action of `g` to `φ g`, and `φ` maps `N` onto the
group of all translations. -/
theorem exists_affineEquiv_map_eq_range_constVAddHom_zmod (p : ℕ) (hp : ∀ n : N, n ^ p = 1) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module (ZMod p) V) (f : Ω ≃ V)
      (φ : G →* (V ≃ᵃ[ZMod p] V)),
      Function.Injective φ ∧ (∀ (g : G) (x : Ω), f (g • x) = φ g (f x)) ∧
        N.map φ = (constVAddHom (ZMod p) V).range :=
  let : Module (ZMod p) (Additive N) := AddCommGroup.zmodModule fun v ↦ congrArg ofMul (hp v.toMul)
  exists_affineEquiv_map_eq_range_constVAddHom (ZMod p) N

omit [IsCancelSMul N Ω] in
/-- **Recognition of affine groups over `ℤ`.** Let `G` act faithfully on a nonempty type `Ω`, and
let `N` be a commutative transitive normal subgroup of `G` (it is then regular). Then there are an
additive commutative group `V` in the universe of `Ω`, a bijection `f : Ω ≃ V` and an injective
homomorphism `φ` from `G` to the automorphisms of `V` as an affine space over `ℤ` such that `f`
carries the action of `g` to `φ g`, and `φ` maps `N` onto the group of all translations. -/
theorem exists_affineEquiv_map_eq_range_constVAddHom_int :
    ∃ (V : Type u) (_ : AddCommGroup V) (f : Ω ≃ V) (φ : G →* (V ≃ᵃ[ℤ] V)),
      Function.Injective φ ∧ (∀ (g : G) (x : Ω), f (g • x) = φ g (f x)) ∧
        N.map φ = (constVAddHom ℤ V).range := by
  obtain ⟨V, _, m, f, φ, h⟩ := exists_affineEquiv_map_eq_range_constVAddHom (Ω := Ω) ℤ N
  obtain rfl : m = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  exact ⟨V, _, f, φ, h⟩

end Exists

end Subgroup
