/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Algebra.Module.Torsion.Map
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.Data.Nat.Factorization.DvdPow
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.RootsOfUnity.Congruence
import TauCeti.Topology.Compactness.InverseSystem

/-!
# Tate modules of abelian groups

For an abelian group `A` and a prime `p`, its `p`-adic Tate module is the inverse limit

`TateModule p A = lim_n A[p^n]`

along the transition maps `A[p^(n+1)] → A[p^n]`, `x ↦ p • x`.  This file gives the inverse
limit a concrete carrier, its universal property, the inverse-limit topology, and its canonical
`ℤ_p`-module structure.  The action at level `n` is through reduction
`ℤ_p → ZMod (p ^ n)`.

The construction applies in particular to the point group of an elliptic curve.  Finite-level
torsion calculations can therefore be assembled into the `ℓ`-adic representation without
introducing an elliptic-curve-specific copy of the inverse-limit machinery.

## Main definitions

* `TauCeti.tateModuleSubgroup`: the subgroup of compatible `p`-power torsion families.
* `TauCeti.TateModule`: the `p`-adic Tate module, with its `ℤ_p`-module and inverse-limit
  topology.
* `TauCeti.TateModule.proj`: projection to `A[p^n]`.
* `TauCeti.TateModule.lift`: the map into the Tate module induced by compatible finite-level
  maps.
* `TauCeti.TateModule.mapLinearMap`: the `ℤ_p`-linear map induced by an additive homomorphism.
* `TauCeti.TateModule.quotientEquivLevel`: `T_p A / p^n ≅ A[p^n]` when the transition maps are
  surjective.

## Main results

* `TauCeti.TateModule.proj_succ`: consecutive components satisfy `p • x_(n+1) = x_n`.
* `TauCeti.TateModule.proj_smul`: projection is semilinear for reduction
  `ℤ_p → ZMod (p ^ n)`.
* `TauCeti.TateModule.map_commSq`: commuting squares of homomorphisms induce commuting squares.
* `TauCeti.TateModule.exact_map`: Tate modules are left exact. An exact sequence
  `0 → A → B → C` induces an exact sequence `0 → T_p A → T_p B → T_p C`
  (`TauCeti.TateModule.mapLinearMap_injective`, `TauCeti.TateModule.range_mapLinearMap_eq_ker`).
  It is assembled from the exactness of each level `A[pⁿ] → B[pⁿ] → C[pⁿ]`
  (`TauCeti.TateModule.exact_levelMap`).
* `TauCeti.TateModule.mem_range_map_iff`: if each level map `A[pⁿ] → B[pⁿ]` has finite kernel, a
  point of `T_p B` comes from `T_p A` exactly when each of its components comes from `A[pⁿ]`.
* `TauCeti.TateModule.continuous_iff`: a map into the Tate module is continuous exactly when
  all its finite-level components are locally constant.
* `TauCeti.TateModule.continuous_map_apply`: a family of homomorphisms moving each torsion point
  locally constantly acts jointly continuously on Tate modules. In particular a continuous action
  of a topological group on a discrete group `A` gives a continuous `ℤ_p`-linear action on `T_p A`,
  whose instances are scoped in `TauCeti.TateModule`.
* `TauCeti.TateModule.exists_coe_proj_eq`: a compatible system of `p`-power divisions of `0` is a
  point of the Tate module; `TauCeti.exists_forall_smul_succ_eq` gives such systems when `p` acts
  surjectively.
* `TauCeti.TateModule.surjective_of_forall_surjective_proj`: a continuous map from a compact
  space into the Tate module is surjective when each of its components is.
* `TauCeti.TateModule.proj_surjective`: if the transition maps are surjective, so is every
  projection.
* `TauCeti.TateModule.nonempty_linearEquiv_of_natCard`: if `A[p^n]` has `(p^n)^r` elements for
  every `n`, then `T_p A ≃ ℤ_p^r`; hence `T_p A` is free of rank `r`
  (`TauCeti.TateModule.free_of_natCard`, `TauCeti.TateModule.finrank_eq_of_natCard`), and
  each level `A[p^n]` is free of rank `r` over `ℤ/p^n`
  (`TauCeti.TateModule.nonempty_tateModuleLevel_linearEquiv_of_natCard`).
* `TauCeti.TateModule.proj_eq_zero_iff`: the kernel of the projection to `A[p^n]` is
  `p^n T_p A`. So `T_p A` has no `p`-torsion (`TauCeti.TateModule.eq_zero_of_pow_nsmul_eq_zero`)
  and only `0` is divisible by every power of `p`
  (`TauCeti.TateModule.eq_zero_of_forall_exists_eq_pow_nsmul`). As a subgroup statement this is
  `TauCeti.TateModule.ker_proj`; when the transition maps are surjective, the projection induces
  `T_p A / p^n ≅ A[p^n]` (`TauCeti.TateModule.quotientEquivLevel`).
* `TauCeti.TateModule.mem_maximalIdeal_pow_smul_top_iff`: the same kernel as the `ℤ_p`-submodule
  `𝔪^n T_p A`, for `𝔪` the maximal ideal of `ℤ_p`. So, when the projection to `A[p^n]` is
  surjective, the endomorphism of `T_p A` induced by `f` is the identity modulo `𝔪^n` exactly when
  `f` fixes `A[p^n]`
  (`TauCeti.TateModule.range_mapLinearMap_sub_one_le_maximalIdeal_pow_smul_top_iff`).
* `TauCeti.TateModule.eq_one_of_isOfFinOrder_of_forall_proj_eq`: **Serre's lemma**. An
  endomorphism of finite order of `T_p A` that is the identity after projection to `A[p^k]`, that
  is modulo `p^k T_p A`, with `p^k ≥ 3`, is the identity.
* `TauCeti.TateModule.instIsTorsionFreePadicInt`: `T_p A` is torsion-free over `ℤ_p`.
* `TauCeti.TateModule.subsingleton_of_pow_nsmul_eq_zero`: if `p ^ N` kills the `p`-power torsion
  of `A`, then `T_p A = 0`. In particular the Tate module of a torsion-free group, such as `ℤ`,
  is zero, and so is the Tate module of any group at `p = 0`. It is enough that some positive
  integer kills the `p`-power torsion
  (`TauCeti.TateModule.subsingleton_of_exponentExists_primaryComponent`).
* `TauCeti.TateModule.map_injective_iff_subsingleton_tateModule_ker`: a homomorphism `g` induces an
  injective map on Tate modules exactly when `T_p (ker g) = 0`, for instance if its kernel is
  finite (`TauCeti.TateModule.map_injective_of_finite_ker`).

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, III.7.
* J.-P. Serre and J. Tate, *Good reduction of abelian varieties*, Ann. of Math. 88 (1968),
  492–517.
-/

public section

noncomputable section

namespace TauCeti

variable (p : ℕ) (A : Type*) [AddCommGroup A]

/-- The `n`-th level `A[p^n]` of the `p`-power torsion tower. -/
abbrev TateModuleLevel (n : ℕ) : Type _ :=
  AddSubgroup.torsionBy A ((p ^ n : ℕ) : ℤ)

/-- The transition map `A[p^(n+1)] → A[p^n]`, given by multiplication by `p`. -/
def tateModuleTransition (n : ℕ) :
    TateModuleLevel p A (n + 1) →+ TateModuleLevel p A n where
  toFun x := ⟨p • (x : A), by
    apply AddSubgroup.torsionBy.nsmul_iff.mpr
    rw [← mul_nsmul, ← pow_succ']
    simpa using congrArg Subtype.val (AddSubgroup.torsionBy.nsmul x)⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

/-- The transition map is multiplication by `p` on the underlying group. -/
@[simp]
theorem tateModuleTransition_apply (n : ℕ) (x : TateModuleLevel p A (n + 1)) :
    (tateModuleTransition p A n x : A) = p • (x : A) :=
  (rfl)

/-- The subgroup of the product of the groups `A[p^n]` consisting of families compatible under
multiplication by `p`. Its carrier is `TateModule p A`. -/
def tateModuleSubgroup : AddSubgroup (∀ n, TateModuleLevel p A n) where
  carrier := {x | ∀ n, tateModuleTransition p A n (x (n + 1)) = x n}
  zero_mem' n := by simp [tateModuleTransition]
  add_mem' {x y} hx hy n := by
    -- Membership in the subgroup unfolds to compatibility of the componentwise sum.
    change tateModuleTransition p A n (x (n + 1) + y (n + 1)) = x n + y n
    rw [map_add, hx n, hy n]
  neg_mem' {x} hx n := by
    -- Membership in the subgroup unfolds to compatibility of the componentwise negation.
    change tateModuleTransition p A n (-x (n + 1)) = -x n
    rw [map_neg, hx n]

variable {p A} in
/-- A family of `p`-power torsion points lies in the Tate module exactly when consecutive
components are compatible under multiplication by `p`. -/
theorem mem_tateModuleSubgroup_iff {x : ∀ n, TateModuleLevel p A n} :
    x ∈ tateModuleSubgroup p A ↔
      ∀ n, tateModuleTransition p A n (x (n + 1)) = x n :=
  Iff.rfl

/-- The `p`-adic Tate module of an abelian group: compatible families of `p^n`-torsion points. -/
def TateModule : Type _ :=
  tateModuleSubgroup p A

namespace TateModule

instance : AddCommGroup (TateModule p A) :=
  inferInstanceAs (AddCommGroup (tateModuleSubgroup p A))

variable {p A}

/-- Projection of the Tate module to its `p^n`-torsion level. -/
def proj (n : ℕ) : TateModule p A →+ TateModuleLevel p A n :=
  (Pi.evalAddMonoidHom (fun n ↦ TateModuleLevel p A n) n).comp
    (tateModuleSubgroup p A).subtype

/-- Consecutive components of a Tate-module point are compatible under multiplication by `p`. -/
@[simp]
theorem proj_succ (x : TateModule p A) (n : ℕ) :
    tateModuleTransition p A n (proj (n + 1) x) = proj n x :=
  -- Unfold `TateModule` to expose the compatible-family subtype carrying `x`.
  mem_tateModuleSubgroup_iff.1 (show tateModuleSubgroup p A from x).property n

/-- A Tate-module point is determined by all of its finite-level components. -/
@[ext]
theorem ext {x y : TateModule p A} (h : ∀ n, proj n x = proj n y) : x = y :=
  Subtype.ext (funext h)

/-- The level-`0` component of a Tate-module point is `0`, since `A[p ^ 0] = A[1]` is trivial. -/
@[simp]
theorem coe_proj_zero (x : TateModule p A) : (proj 0 x : A) = 0 := by
  simpa using AddSubgroup.torsionBy.nsmul_iff.mp (proj 0 x).property

/-- The Tate-module point with prescribed compatible components. -/
def mk (x : ∀ n, TateModuleLevel p A n)
    (hx : ∀ n, tateModuleTransition p A n (x (n + 1)) = x n) : TateModule p A :=
  ⟨x, hx⟩

/-- The projection of a point constructed by `mk` is its prescribed component. -/
@[simp]
theorem proj_mk (x : ∀ n, TateModuleLevel p A n)
    (hx : ∀ n, tateModuleTransition p A n (x (n + 1)) = x n) (n : ℕ) :
    proj n (mk x hx) = x n :=
  (rfl)

/-- The family of projections identifies the Tate module with the subgroup of compatible
families in the product of the torsion levels. -/
theorem range_proj :
    Set.range (fun x : TateModule p A ↦ fun n ↦ proj n x) =
      (tateModuleSubgroup p A : Set (∀ n, TateModuleLevel p A n)) := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨mk x (mem_tateModuleSubgroup_iff.1 hx), funext fun _ ↦ rfl⟩⟩
  rintro ⟨y, rfl⟩
  exact fun n ↦ proj_succ y n

section Lift

variable {B : Type*} [AddZeroClass B]
  (f : ∀ n, B →+ TateModuleLevel p A n)
  (hf : ∀ n, (tateModuleTransition p A n).comp (f (n + 1)) = f n)

/-- The additive homomorphism into a Tate module determined by compatible finite-level maps. -/
def lift : B →+ TateModule p A :=
  (AddMonoidHom.pi f).codRestrict (tateModuleSubgroup p A) fun b n ↦
    DFunLike.congr_fun (hf n) b

/-- Projection after `lift` recovers the corresponding finite-level homomorphism. -/
@[simp]
theorem proj_lift (n : ℕ) : (proj n).comp (lift f hf) = f n :=
  (rfl)

/-- The lift of a compatible family of finite-level maps is unique. -/
theorem lift_unique (g : B →+ TateModule p A) (hg : ∀ n, (proj n).comp g = f n) :
    g = lift f hf :=
  AddMonoidHom.ext fun b ↦ ext fun n ↦ by
    exact (DFunLike.congr_fun (hg n) b).trans (congrArg (fun h ↦ h b) (proj_lift f hf n)).symm

end Lift

section Map

variable {B : Type*} [AddCommGroup B]

/-- The map on the `p^n`-torsion levels induced by an additive homomorphism. -/
def levelMap (f : A →+ B) (n : ℕ) : TateModuleLevel p A n →+ TateModuleLevel p B n :=
  (f.comp (AddSubgroup.torsionBy A ((p ^ n : ℕ) : ℤ)).subtype).codRestrict
    (AddSubgroup.torsionBy B ((p ^ n : ℕ) : ℤ)) fun x ↦ by
      apply AddSubgroup.torsionBy.nsmul_iff.mpr
      rw [← map_nsmul, AddSubgroup.torsionBy.nsmul]
      exact map_zero f

/-- The map induced on a torsion level agrees with the original homomorphism on underlying
elements. -/
@[simp]
theorem levelMap_apply (f : A →+ B) (n : ℕ) (x : TateModuleLevel p A n) :
    (levelMap f n x : B) = f x :=
  (rfl)

/-- The map induced on a torsion level is `TauCeti.torsionByMap` for `pⁿ`. Mathlib defines
`AddSubgroup.torsionBy A r` as `(Submodule.torsionBy ℤ A r).toAddSubgroup`, so the level `A[pⁿ]`
and the `ℤ`-submodule `Submodule.torsionBy ℤ A pⁿ` have the same elements, and both maps apply `f`
to them. -/
theorem coe_levelMap_eq_torsionByMap (f : A →+ B) (n : ℕ) :
    ⇑(levelMap (p := p) f n) = ⇑(torsionByMap ((p ^ n : ℕ) : ℤ) f.toIntLinearMap) :=
  funext fun x ↦ Subtype.ext (coe_torsionByMap_apply ((p ^ n : ℕ) : ℤ) f.toIntLinearMap x).symm

/-- The maps induced on torsion levels commute with the transition maps. -/
theorem levelMap_tateModuleTransition (f : A →+ B) (n : ℕ) (x : TateModuleLevel p A (n + 1)) :
    levelMap f n (tateModuleTransition p A n x) =
      tateModuleTransition p B n (levelMap f (n + 1) x) :=
  Subtype.ext (map_nsmul f p (x : A))

/-- An additive homomorphism induces an additive homomorphism of Tate modules, componentwise. -/
def map (f : A →+ B) : TateModule p A →+ TateModule p B :=
  (AddMonoidHom.pi fun n ↦ (levelMap (p := p) f n).comp (proj (p := p) n)).codRestrict
    (tateModuleSubgroup p B) fun x ↦ mem_tateModuleSubgroup_iff.2 fun n ↦
      -- The `n`-th component of the family is `levelMap f n (proj n x)` by definition of
      -- `AddMonoidHom.pi` and `AddMonoidHom.comp`.
      (levelMap_tateModuleTransition f n _).symm.trans (congrArg _ (proj_succ x n))

/-- The map induced on Tate modules is computed componentwise. -/
@[simp]
theorem proj_map (f : A →+ B) (x : TateModule p A) (n : ℕ) :
    proj n (map (p := p) f x) = levelMap (p := p) f n (proj n x) :=
  (rfl)

/-- Tate modules send identity homomorphisms to identity homomorphisms. -/
@[simp]
theorem map_id : map (p := p) (AddMonoidHom.id A) = AddMonoidHom.id (TateModule p A) := by
  ext x n
  rfl

/-- Tate modules send compositions to compositions. -/
@[simp]
theorem map_comp {C : Type*} [AddCommGroup C] (g : B →+ C) (f : A →+ B) :
    map (p := p) (g.comp f) = (map (p := p) g).comp (map (p := p) f) := by
  ext x n
  rfl

/-- A commuting square of additive homomorphisms induces one on Tate modules. -/
theorem map_commSq {C D : Type*} [AddCommGroup C] [AddCommGroup D]
    {f : A →+ B} {g : B →+ D} {h : A →+ C} {k : C →+ D}
    (comm : ∀ a, g (f a) = k (h a)) (x : TateModule p A) :
    map g (map f x) = map k (map h x) := by
  have heq : g.comp f = k.comp h := AddMonoidHom.ext comm
  simpa only [map_comp, AddMonoidHom.comp_apply] using
    DFunLike.congr_fun (congrArg (map (p := p)) heq) x

/-- A map injective on every torsion level induces an injective map on Tate modules. -/
theorem map_injective (f : A →+ B)
    (hf : ∀ n, Function.Injective (levelMap (p := p) f n)) :
    Function.Injective (map (p := p) f) := by
  intro x y h
  exact ext fun n ↦ hf n (by simpa only [proj_map] using congrArg (proj n) h)

/-- An injective homomorphism induces an injective map on Tate modules. -/
theorem map_injective_of_injective {f : A →+ B} (hf : Function.Injective f) :
    Function.Injective (map (p := p) f) := by
  intro x y h
  refine ext fun n ↦ Subtype.ext (hf ?_)
  simpa only [proj_map, levelMap_apply] using congrArg (fun z ↦ (proj n z : B)) h

/-- If a homomorphism has finite kernel on each torsion level, for instance if it is injective
there, a Tate-module point lies in its image exactly when each component lies in the corresponding
finite-level image. The preimages of a component form a coset of the finite kernel, so compatible
preimages exist by Kőnig's lemma. -/
theorem mem_range_map_iff (f : A →+ B) [∀ n, Finite (levelMap (p := p) f n).ker]
    (x : TateModule p B) : x ∈ (map f).range ↔ ∀ n, proj n x ∈ (levelMap f n).range := by
  constructor
  · rintro ⟨y, rfl⟩ n
    exact ⟨proj n y, (proj_map f y n).symm⟩
  · intro hx
    obtain ⟨y, hcompat, hy⟩ :=
      exists_forall_map_succ_eq_and_forall_eq_of_forall_mem_range_of_finite_preimage
        (fun n ↦ tateModuleTransition p A n) (fun n ↦ tateModuleTransition p B n)
        (fun n ↦ levelMap f n) (levelMap_tateModuleTransition f) (fun n ↦ proj n x)
        (proj_succ x) hx fun n ↦ Set.finite_coe_iff.1 ((levelMap f n).finite_fiber (proj n x))
    exact ⟨mk y hcompat, ext fun n ↦ by simpa only [proj_map, proj_mk] using hy n⟩

variable {C : Type*} [AddCommGroup C] {f : A →+ B} {g : B →+ C}

/-- For an exact sequence `0 → A → B → C`, the sequence `A[pⁿ] → B[pⁿ] → C[pⁿ]` of torsion levels
is exact. -/
theorem exact_levelMap (hfg : Function.Exact f g) (hf : Function.Injective f) (n : ℕ) :
    Function.Exact (levelMap (p := p) f n) (levelMap (p := p) g n) := by
  rw [coe_levelMap_eq_torsionByMap, coe_levelMap_eq_torsionByMap]
  exact exact_torsionByMap (f := f.toIntLinearMap) (g := g.toIntLinearMap) hfg hf

/-- For an exact sequence `0 → A → B → C`, the sequence `T_p A → T_p B → T_p C` is exact.
Injectivity of the first map is `map_injective_of_injective`. -/
theorem exact_map (hfg : Function.Exact f g) (hf : Function.Injective f) :
    Function.Exact (map (p := p) f) (map (p := p) g) := by
  have (n : ℕ) : Finite (levelMap (p := p) f n).ker := by
    rw [(AddMonoidHom.ker_eq_bot_iff _).2 fun _ _ h ↦ Subtype.ext (hf (congrArg Subtype.val h))]
    infer_instance
  intro x
  rw [← AddMonoidHom.coe_range, SetLike.mem_coe, mem_range_map_iff f, TateModule.ext_iff]
  refine forall_congr' fun n ↦ ?_
  rw [proj_map, map_zero, AddMonoidHom.mem_range]
  exact exact_levelMap hfg hf n (proj n x)

end Map

section PadicModule

variable [Fact p.Prime]

/-- The canonical module structure on the `p^n`-torsion level over `ZMod (p^n)`. -/
instance levelZModModule (n : ℕ) :
    Module (ZMod (p ^ n)) (TateModuleLevel p A n) :=
  AddSubgroup.torsionBy.zmodModule

/-- The transition map `A[p^(n+1)] → A[p^n]` is semilinear for the reductions
`ℤ_p → ZMod (p ^ (n + 1))` and `ℤ_p → ZMod (p ^ n)`. -/
theorem tateModuleTransition_smul (n : ℕ) (a : ℤ_[p])
    (x : TateModuleLevel p A (n + 1)) :
    tateModuleTransition p A n (PadicInt.toZModPow (n + 1) a • x) =
      PadicInt.toZModPow n a • tateModuleTransition p A n x := by
  rw [← PadicInt.cast_toZModPow n (n + 1) n.le_succ a]
  let c := PadicInt.toZModPow (n + 1) a
  -- Replace the reduced p-adic scalar by `c` so its integer representative can be used below.
  rw [show PadicInt.toZModPow (n + 1) a = c from rfl]
  rw [← c.intCast_zmod_cast, Int.cast_smul_eq_zsmul, map_zsmul]
  rw [ZMod.cast_intCast (R := ZMod (p ^ n)) (pow_dvd_pow p n.le_succ),
    Int.cast_smul_eq_zsmul]

/-- Scalar multiplication by `ℤ_p`, obtained by reducing a scalar modulo `p^n` on the `n`-th
torsion level. -/
instance : SMul ℤ_[p] (TateModule p A) where
  smul a x := mk (fun n ↦ PadicInt.toZModPow n a • proj n x) fun n ↦ by
    rw [tateModuleTransition_smul, proj_succ]

/-- Scalar multiplication on the `n`-th projection is reduction modulo `p^n`. -/
@[simp]
theorem proj_smul (a : ℤ_[p]) (x : TateModule p A) (n : ℕ) :
    proj n (a • x) = PadicInt.toZModPow n a • proj n x :=
  (rfl)

/-- The Tate module is canonically a module over the `p`-adic integers. -/
instance : Module ℤ_[p] (TateModule p A) where
  one_smul x := ext fun n ↦ by simp
  mul_smul a b x := ext fun n ↦ by simp [mul_smul]
  smul_zero a := ext fun n ↦ by simp
  smul_add a x y := ext fun n ↦ by simp [smul_add]
  add_smul a b x := ext fun n ↦ by simp [add_smul]
  zero_smul x := ext fun n ↦ by simp

section Map

variable {B : Type*} [AddCommGroup B]

/-- An additive homomorphism induces a `ℤ_p`-linear map on Tate modules. -/
def mapLinearMap (f : A →+ B) : TateModule p A →ₗ[ℤ_[p]] TateModule p B where
  toAddHom := map (p := p) f
  map_smul' a x := by
    apply ext
    intro n
    exact ZMod.map_smul (levelMap (p := p) f n) (PadicInt.toZModPow n a) (proj n x)

/-- The linear map induced on Tate modules has the same underlying additive map as `map`. -/
@[simp]
theorem mapLinearMap_apply (f : A →+ B) (x : TateModule p A) : mapLinearMap f x = map f x :=
  (rfl)

/-- The identity homomorphism induces the identity linear map on the Tate module. -/
@[simp]
theorem mapLinearMap_id : mapLinearMap (p := p) (AddMonoidHom.id A) = LinearMap.id :=
  LinearMap.ext fun _ ↦ by simp

/-- Composition of additive homomorphisms induces composition of linear maps on Tate modules. -/
@[simp]
theorem _root_.AddMonoidHom.tateModuleMapLinearMap_comp {C : Type*} [AddCommGroup C]
    (g : B →+ C) (f : A →+ B) :
    mapLinearMap (p := p) (g.comp f) = (mapLinearMap g).comp (mapLinearMap f) :=
  LinearMap.ext fun _ ↦ by simp

/-- The linear map induced on Tate modules by an injective homomorphism is injective. -/
theorem mapLinearMap_injective {f : A →+ B} (hf : Function.Injective f) :
    Function.Injective (mapLinearMap (p := p) f) := by
  simpa only [Function.Injective, mapLinearMap_apply] using
    map_injective_of_injective (p := p) hf

variable {C : Type*} [AddCommGroup C] {f : A →+ B} {g : B →+ C}

/-- For an exact sequence `0 → A → B → C`, the image of `T_p A` in `T_p B` is the kernel of the
map `T_p B → T_p C`. -/
theorem range_mapLinearMap_eq_ker (hfg : Function.Exact f g) (hf : Function.Injective f) :
    LinearMap.range (mapLinearMap (p := p) f) = LinearMap.ker (mapLinearMap (p := p) g) :=
  ((LinearMap.exact_iff (f := mapLinearMap (p := p) f) (g := mapLinearMap (p := p) g)).mp
    (exact_map hfg hf)).symm

/-- An additive equivalence induces a `ℤ_p`-linear equivalence of Tate modules. -/
def mapLinearEquiv (e : A ≃+ B) : TateModule p A ≃ₗ[ℤ_[p]] TateModule p B :=
  LinearEquiv.ofLinearMap (mapLinearMap e.toAddMonoidHom)
    (mapLinearMap e.symm.toAddMonoidHom)
    (by ext x n; simp)
    (by ext x n; simp)

/-- The equivalence induced on Tate modules is the map induced by the additive equivalence. -/
@[simp]
theorem mapLinearEquiv_apply (e : A ≃+ B) (x : TateModule p A) :
    mapLinearEquiv e x = map e.toAddMonoidHom x :=
  (rfl)

/-- The inverse equivalence on Tate modules is induced by the inverse additive equivalence. -/
@[simp]
theorem mapLinearEquiv_symm (e : A ≃+ B) :
    (mapLinearEquiv (p := p) e).symm = mapLinearEquiv e.symm := by
  ext x n
  rfl

end Map

end PadicModule

/-! ### Systems of divisions -/

section Division

/-- A system of `p`-power divisions of `0` is a point of the Tate module. -/
theorem exists_coe_proj_eq {α : ℕ → A} (hα : ∀ n, p • α (n + 1) = α n) (h0 : α 0 = 0) :
    ∃ x : TateModule p A, ∀ n, (proj n x : A) = α n :=
  ⟨mk (fun n ↦ ⟨α n, AddSubgroup.torsionBy.nsmul_iff.2 <| by
    rw [pow_smul_eq_of_forall_smul_succ_eq hα, h0]⟩) fun n ↦ Subtype.ext <| by simp [hα],
    fun n ↦ by simp⟩

end Division

/-! ### The action of a group acting on `A` -/

section Action

variable {G : Type*} [Group G] [DistribMulAction G A]

/-- A group acting additively on `A` acts on the Tate module of `A` componentwise. For the
absolute Galois group of a field and `A` the multiplicative group of a separable closure, this is
the Galois action on the Tate twist `ℤ_p(1)`.

The instance is scoped in `TauCeti.TateModule`: as a global instance it would give `ℤˣ`, and `ℤ_pˣ`
when `A` is a `ℤ_p`-module, a second action on `T_p A` besides the one through scalars, equal to it
but not by definition. It is defined for groups only, not for monoids: otherwise `ℕ`, and `ℤ_p` when
`A` is a `ℤ_p`-module, would act in two ways wherever the scope is open. The components are written
out, rather than quoted from `map`, so that for a subgroup `U` of `G` the action of `U` defined here
and the restriction to `U` of the action of `G` agree by unfolding instances. -/
scoped instance : SMul G (TateModule p A) where
  smul g x := mk
    (fun n ↦ ⟨g • (proj n x : A), by
      simpa using (levelMap (DistribSMul.toAddMonoidHom A g) n (proj n x)).property⟩)
    fun n ↦ Subtype.ext <| by
      simpa using congrArg Subtype.val (proj_succ (map (DistribSMul.toAddMonoidHom A g) x) n)

/-- The action of `g` on the Tate module is the map induced by the action of `g` on `A`. -/
theorem smul_eq_map (g : G) (x : TateModule p A) :
    g • x = map (DistribSMul.toAddMonoidHom A g) x :=
  (rfl)

/-- The components of `g • x` are obtained by letting `g` act on the components of `x`. -/
@[simp]
theorem coe_proj_smul (g : G) (x : TateModule p A) (n : ℕ) :
    (proj n (g • x) : A) = g • (proj n x : A) :=
  (rfl)

/-- The map of Tate modules induced by an equivariant map `f` is equivariant: if
`f (g • a) = h • f a` for all `a`, then `f (g • x) = h • f x` on Tate modules. -/
theorem map_smul_of_equivariant {B H : Type*} [AddCommGroup B] [Group H] [DistribMulAction H B]
    {f : A →+ B} {g : G} {h : H} (hf : ∀ a, f (g • a) = h • f a) (x : TateModule p A) :
    map f (g • x) = h • map f x :=
  ext fun n ↦ Subtype.ext <| by simp [hf]

/-- The componentwise action on the Tate module is by additive maps. -/
scoped instance : DistribMulAction G (TateModule p A) where
  one_smul x := ext fun n ↦ Subtype.ext <| by simp
  mul_smul g h x := ext fun n ↦ Subtype.ext <| by simp [mul_smul]
  smul_zero g := ext fun n ↦ Subtype.ext <| by simp
  smul_add g x y := ext fun n ↦ Subtype.ext <| by simp [smul_add]

/-- The action on the Tate module is `ℤ_p`-linear. -/
scoped instance [Fact p.Prime] : SMulCommClass G ℤ_[p] (TateModule p A) where
  smul_comm g a x := by
    simpa only [smul_eq_map, mapLinearMap_apply] using
      (mapLinearMap (DistribSMul.toAddMonoidHom A g)).map_smul a x

end Action

/-! ### The inverse-limit topology -/

/-- The inverse-limit topology, induced from the product of the discrete torsion levels. -/
instance : TopologicalSpace (TateModule p A) :=
  .induced (fun x n ↦ proj n x) (@Pi.topologicalSpace _ _ fun _ ↦ ⊥)

private theorem isInducing_proj
    [t : ∀ n, TopologicalSpace (TateModuleLevel p A n)]
    [∀ n, DiscreteTopology (TateModuleLevel p A n)] :
    Topology.IsInducing (fun x : TateModule p A ↦ fun n ↦ proj n x) := by
  refine ⟨?_⟩
  -- Every supplied level topology is discrete, hence equal to the bottom topology used above.
  rw [show t = fun _ ↦ ⊥ from funext fun n ↦ DiscreteTopology.eq_bot]
  rfl

/-- A map into a Tate module is continuous exactly when all its finite-level components are
locally constant. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → TateModule p A} :
    Continuous f ↔ ∀ n, IsLocallyConstant fun x ↦ proj n (f x) := by
  let (n : ℕ) : TopologicalSpace (TateModuleLevel p A n) := ⊥
  have (n : ℕ) : DiscreteTopology (TateModuleLevel p A n) := ⟨rfl⟩
  simp_rw [isInducing_proj.continuous_iff, continuous_pi_iff, IsLocallyConstant.iff_continuous,
    Function.comp_def]

/-- Every finite-level projection is locally constant. -/
theorem isLocallyConstant_proj (n : ℕ) :
    IsLocallyConstant (proj n : TateModule p A → TateModuleLevel p A n) :=
  continuous_iff.1 continuous_id n

instance : IsTopologicalAddGroup (TateModule p A) :=
  letI (n : ℕ) : TopologicalSpace (TateModuleLevel p A n) := ⊥
  haveI (n : ℕ) : DiscreteTopology (TateModuleLevel p A n) := ⟨rfl⟩
  isInducing_proj.isTopologicalAddGroup (AddMonoidHom.pi proj)

/-- The canonical action of the `p`-adic integers on the Tate module is jointly continuous. -/
instance [Fact p.Prime] : ContinuousSMul ℤ_[p] (TateModule p A) where
  continuous_smul := continuous_iff.2 fun n ↦ by
    have ha : IsLocallyConstant (fun x : ℤ_[p] × TateModule p A ↦
        PadicInt.toZModPow n x.1) :=
      (IsLocallyConstant.iff_continuous _).2
        ((PadicInt.continuous_toZModPow n).comp continuous_fst)
    have hx : IsLocallyConstant (fun x : ℤ_[p] × TateModule p A ↦ proj n x.2) :=
      (isLocallyConstant_proj n).comp_continuous continuous_snd
    simpa only [proj_smul] using ha.comp₂ hx (fun a x ↦ a • x)

private theorem isEmbedding_proj
    [∀ n, TopologicalSpace (TateModuleLevel p A n)]
    [∀ n, DiscreteTopology (TateModuleLevel p A n)] :
    Topology.IsEmbedding (fun x : TateModule p A ↦ fun n ↦ proj n x) :=
  ⟨isInducing_proj, fun _ _ h ↦ ext (congrFun h)⟩

instance : T2Space (TateModule p A) :=
  letI (n : ℕ) : TopologicalSpace (TateModuleLevel p A n) := ⊥
  haveI (n : ℕ) : DiscreteTopology (TateModuleLevel p A n) := ⟨rfl⟩
  isEmbedding_proj.t2Space

instance : TotallyDisconnectedSpace (TateModule p A) :=
  letI (n : ℕ) : TopologicalSpace (TateModuleLevel p A n) := ⊥
  haveI (n : ℕ) : DiscreteTopology (TateModuleLevel p A n) := ⟨rfl⟩
  isEmbedding_proj.isTotallyDisconnected_range.1
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- If all `p`-power torsion levels are finite, then the Tate module is compact. -/
instance [∀ n, Finite (TateModuleLevel p A n)] : CompactSpace (TateModule p A) := by
  let (n : ℕ) : TopologicalSpace (TateModuleLevel p A n) := ⊥
  have (n : ℕ) : DiscreteTopology (TateModuleLevel p A n) := ⟨rfl⟩
  refine Topology.IsClosedEmbedding.compactSpace
    (f := fun x : TateModule p A ↦ fun n ↦ proj n x) ⟨isEmbedding_proj, ?_⟩
  rw [range_proj]
  simp only [tateModuleSubgroup, AddSubgroup.coe_set_mk, AddSubmonoid.coe_set_mk,
    Set.ofPred_forall]
  exact isClosed_iInter fun n ↦ isClosed_eq
    (continuous_of_discreteTopology.comp (continuous_apply (n + 1)))
    (continuous_apply n)

/-- The homomorphism on Tate modules induced by an additive homomorphism is continuous. -/
theorem continuous_map {B : Type*} [AddCommGroup B] (f : A →+ B) :
    Continuous (map (p := p) f : TateModule p A → TateModule p B) := by
  refine continuous_iff.2 fun n ↦ ?_
  -- Unfold the component formula `proj_map` as a composition with the source projection.
  change IsLocallyConstant
    ((levelMap (p := p) f n : TateModuleLevel p A n → TateModuleLevel p B n) ∘ proj n)
  exact (isLocallyConstant_proj (p := p) (A := A) n).comp (levelMap (p := p) f n)

/-- **Homomorphisms moving torsion locally constantly act continuously on Tate modules.** If
`f : G → (A →+ B)` is a family of homomorphisms parametrised by a topological space `G`, and
`g ↦ f g x` is locally constant for every `p`-power torsion point `x`, then
`(g, y) ↦ map (f g) y` is jointly continuous. This is how a profinite Galois group acting on the
torsion points of `A` acts continuously on `T_p A`. -/
theorem continuous_map_apply {G : Type*} [TopologicalSpace G] {B : Type*} [AddCommGroup B]
    {f : G → A →+ B} (hf : ∀ n (x : TateModuleLevel p A n), IsLocallyConstant fun g ↦ f g x) :
    Continuous fun q : G × TateModule p A ↦ map (p := p) (f q.1) q.2 := by
  refine continuous_iff.2 fun n ↦ (IsLocallyConstant.iff_eventually_eq _).2 fun q₀ ↦ ?_
  have hg := (continuous_fst.tendsto q₀).eventually
    ((IsLocallyConstant.iff_eventually_eq _).1 (hf n (proj n q₀.2)) q₀.1)
  have hy := (continuous_snd.tendsto q₀).eventually
    ((IsLocallyConstant.iff_eventually_eq _).1 (isLocallyConstant_proj (p := p) (A := A) n) q₀.2)
  filter_upwards [hg, hy] with q hgq hyq
  rw [proj_map, proj_map, hyq]
  exact Subtype.ext hgq

/-- **A continuous action on a discrete group `A` induces a continuous action on its Tate module.**
-/
scoped instance {G : Type*} [Group G] [TopologicalSpace G] [DistribMulAction G A]
    [TopologicalSpace A] [DiscreteTopology A] [ContinuousSMul G A] :
    ContinuousSMul G (TateModule p A) where
  continuous_smul := continuous_map_apply (f := DistribSMul.toAddMonoidHom A) fun _ _ ↦
    (IsLocallyConstant.iff_continuous _).2 (continuous_id.smul continuous_const)

/-! ### Freeness -/

section Free

/-- The components of a Tate-module point satisfy `x_m = p ^ k • x_(m + k)`. -/
theorem coe_proj_eq_pow_nsmul (x : TateModule p A) (m k : ℕ) :
    (proj m x : A) = p ^ k • (proj (m + k) x : A) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := congrArg Subtype.val (proj_succ x (m + k))
    rw [tateModuleTransition_apply] at h
    rw [ih, ← h, ← mul_nsmul', ← pow_succ, add_assoc]

/-- The components of a Tate-module point satisfy `x_m = p ^ (n - m) • x_n` for `m ≤ n`. -/
theorem coe_proj_eq_pow_sub_nsmul (x : TateModule p A) {m n : ℕ} (h : m ≤ n) :
    (proj m x : A) = p ^ (n - m) • (proj n x : A) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, coe_proj_eq_pow_nsmul]

/-- **Surjectivity from the finite levels.** A continuous map from a compact space into a Tate
module is surjective as soon as each of its components is surjective. -/
theorem surjective_of_forall_surjective_proj {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → TateModule p A} (hf : Continuous f)
    (h : ∀ n, Function.Surjective fun x ↦ proj n (f x)) : Function.Surjective f := by
  intro y
  -- The fibres over the components of `y` form a decreasing family of nonempty closed sets,
  -- whose intersection is the fibre over `y`.
  set t : ℕ → Set X := fun n ↦ {x | proj n (f x) = proj n y}
  -- The level-`n` component determines the level-`m` component for `m ≤ n`.
  have hsub {m n : ℕ} (hmn : m ≤ n) : t n ⊆ t m := fun x (hx : proj n (f x) = proj n y) ↦
    Subtype.ext <| by rw [coe_proj_eq_pow_sub_nsmul _ hmn, coe_proj_eq_pow_sub_nsmul y hmn, hx]
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t
    (fun m n ↦ ⟨max m n, hsub (le_max_left _ _), hsub (le_max_right _ _)⟩)
    (fun n ↦ h n (proj n y)) (fun n ↦ ((continuous_iff.1 hf n).isClosed_fiber _).isCompact)
    fun n ↦ (continuous_iff.1 hf n).isClosed_fiber _
  exact ⟨x, ext fun n ↦ Set.mem_iInter.1 hx n⟩

/-- If every transition map is surjective, then every point of every torsion level is a component
of a Tate-module point. -/
theorem proj_surjective (h : ∀ n, Function.Surjective (tateModuleTransition p A n)) (n : ℕ) :
    Function.Surjective (proj (p := p) (A := A) n) := by
  intro x
  choose g hg using h
  -- `t k` is a lift of `x` to the level `n + k`, so `p ^ n • t k` is a lift to level `k`.
  let t : ∀ k, TateModuleLevel p A (n + k) := fun k ↦
    Nat.rec (motive := fun k ↦ TateModuleLevel p A (n + k)) x (fun k y ↦ g (n + k) y) k
  have ht (k : ℕ) : p • (t (k + 1) : A) = t k := by
    simpa using congrArg Subtype.val (hg (n + k) (t k))
  have hx (k : ℕ) : p ^ k • (t k : A) = x := by
    induction k with
    | zero => simp [t]
    | succ k ih => rw [pow_succ, mul_nsmul', ht, ih]
  refine ⟨mk (fun m ↦ ⟨p ^ n • (t m : A), ?_⟩) fun m ↦ ?_, ?_⟩
  · rw [AddSubgroup.torsionBy.nsmul_iff, smul_smul, ← pow_add, add_comm]
    exact AddSubgroup.torsionBy.nsmul_iff.mp (t m).property
  · ext
    simp [smul_comm p (p ^ n), ht]
  · ext
    simpa using hx n

/-- If the `p ^ n`-torsion has `(p ^ n) ^ r` elements for every `n`, then multiplication by `p`
maps `A[p ^ (n + 1)]` onto `A[p ^ n]`. -/
theorem tateModuleTransition_surjective_of_natCard {r : ℕ} (hp : p ≠ 0)
    (hcard : ∀ n, Nat.card (TateModuleLevel p A n) = (p ^ n) ^ r) (n : ℕ) :
    Function.Surjective (tateModuleTransition p A n) := by
  have hfin (k : ℕ) : Finite (TateModuleLevel p A k) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  set f := tateModuleTransition p A n
  have hker : Nat.card f.ker ≤ p ^ r := by
    have hinj : Function.Injective (fun x : f.ker ↦
        (⟨((x : TateModuleLevel p A (n + 1)) : A), by
          rw [AddSubgroup.torsionBy.nsmul_iff, pow_one]
          simpa [f] using congrArg Subtype.val x.property⟩ : TateModuleLevel p A 1)) :=
      fun x y hxy ↦ Subtype.ext (Subtype.ext (congrArg Subtype.val hxy :))
    exact (Nat.card_le_card_of_injective _ hinj).trans_eq (by rw [hcard 1, pow_one])
  have hrange : Nat.card f.range = Nat.card (TateModuleLevel p A n) := by
    refine le_antisymm (Nat.card_le_card_of_injective _ Subtype.val_injective) ?_
    have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker
    rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv, hcard] at h
    rw [hcard]
    refine Nat.le_of_mul_le_mul_right (c := p ^ r) ?_ (by positivity)
    rw [← mul_pow, ← pow_succ, h]
    exact Nat.mul_le_mul_left _ hker
  exact AddMonoidHom.range_eq_top.mp (AddSubgroup.eq_top_of_card_eq _ hrange)

variable {ι : Type*} [Fintype ι] {e : ι → TateModule p A}

/-- If the level-one components of `e` admit no integer relation that is nontrivial modulo `p`,
then every integer relation among its level-`n` components is divisible by `p ^ n`. -/
private theorem pow_dvd_of_sum_zsmul_eq_zero
    (he : ∀ c : ι → ℤ, ∑ i, c i • (proj 1 (e i) : A) = 0 → ∀ i, (p : ℤ) ∣ c i) (n : ℕ) :
    ∀ c : ι → ℤ, ∑ i, c i • (proj n (e i) : A) = 0 → ∀ i, (p : ℤ) ^ n ∣ c i := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro c hc
    have h1 : ∑ i, c i • (proj 1 (e i) : A) = 0 := by
      have (i : ι) : (proj 1 (e i) : A) = p ^ n • (proj (n + 1) (e i) : A) := by
        rw [coe_proj_eq_pow_sub_nsmul (e i) (by omega : 1 ≤ n + 1), Nat.add_sub_cancel]
      simp_rw [this, smul_comm (c _) (p ^ n), ← Finset.smul_sum, hc, smul_zero]
    choose d hd using he c h1
    have h2 : ∑ i, d i • (proj n (e i) : A) = 0 := by
      have (i : ι) : (proj n (e i) : A) = p • (proj (n + 1) (e i) : A) := by
        rw [coe_proj_eq_pow_sub_nsmul (e i) (by omega : n ≤ n + 1), Nat.add_sub_cancel_left,
          pow_one]
      simp_rw [this, ← natCast_zsmul, smul_smul, mul_comm (d _), ← hd, hc]
    intro i
    rw [hd i, pow_succ']
    exact mul_dvd_mul_left _ (ih d h2 i)

/-- The `ZMod (p ^ n)`-action on the `n`-th torsion level is multiplication by a representative. -/
theorem coe_zmod_smul [NeZero p] {n : ℕ} (z : ZMod (p ^ n)) (y : TateModuleLevel p A n) :
    ((z • y : TateModuleLevel p A n) : A) = z.val • (y : A) := by
  conv_lhs => rw [← ZMod.natCast_zmod_val z, Nat.cast_smul_eq_nsmul]
  exact AddSubgroup.coe_nsmul _ _ _

variable [hp : Fact p.Prime]

/-- Under the hypothesis of `pow_dvd_of_sum_zsmul_eq_zero`, the level-`n` components of `e` are
linearly independent over `ZMod (p ^ n)`. -/
private theorem eq_zero_of_sum_smul_proj_eq_zero
    (he : ∀ c : ι → ℤ, ∑ i, c i • (proj 1 (e i) : A) = 0 → ∀ i, (p : ℤ) ∣ c i) {n : ℕ}
    {c : ι → ZMod (p ^ n)} (hc : ∑ i, c i • proj n (e i) = 0) : c = 0 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hc' : ∑ i, (c i).val • (proj n (e i) : A) = 0 := by
    simpa [coe_zmod_smul] using congrArg Subtype.val hc
  funext i
  rw [Pi.zero_apply, ← ZMod.natCast_zmod_val (c i), ZMod.natCast_eq_zero_iff,
    ← Int.natCast_dvd_natCast]
  exact_mod_cast pow_dvd_of_sum_zsmul_eq_zero he n (fun i ↦ ((c i).val : ℤ))
    (by simpa only [natCast_zsmul] using hc') i

variable {r : ℕ} (hcard : ∀ n, Nat.card (TateModuleLevel p A n) = (p ^ n) ^ r)
include hcard

/-- Lifting a `ZMod p`-basis of the first level gives `r` points of the Tate module whose
level-one components admit no integer relation that is nontrivial modulo `p`. -/
private theorem exists_independent_of_natCard :
    ∃ e : Fin r → TateModule p A,
      ∀ c : Fin r → ℤ, ∑ i, c i • (proj 1 (e i) : A) = 0 → ∀ i, (p : ℤ) ∣ c i := by
  -- The first level is a vector space of dimension `r` over `ZMod p`; take a basis `b` of it.
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp1 (x : TateModuleLevel p A 1) : p • x = 0 := by
    simpa using AddSubgroup.torsionBy.nsmul x
  have : Module (ZMod p) (TateModuleLevel p A 1) := AddCommMonoid.zmodModule hp1
  have : Finite (TateModuleLevel p A 1) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (NeZero.ne _))
  have : Module.Finite (ZMod p) (TateModuleLevel p A 1) := Module.Finite.of_finite
  have hrank : Module.finrank (ZMod p) (TateModuleLevel p A 1) = r := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := TateModuleLevel p A 1)
    rw [hcard, ← pow_mul, one_mul, Nat.card_zmod] at h
    exact (Nat.pow_right_injective hp.out.two_le h).symm
  let b := Module.finBasisOfFinrankEq (ZMod p) (TateModuleLevel p A 1) hrank
  have hb (c : Fin r → ℤ) (hc : ∑ i, c i • b i = 0) (i : Fin r) : (p : ℤ) ∣ c i := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_
    refine Fintype.linearIndependent_iff.mp b.linearIndependent (fun i ↦ (c i : ZMod p)) ?_ i
    simpa [Int.cast_smul_eq_zsmul] using hc
  -- Lift the basis to the Tate module.
  choose e he using fun i ↦
    proj_surjective (tateModuleTransition_surjective_of_natCard hp.out.ne_zero hcard) 1 (b i)
  exact ⟨e, fun c hc i ↦ hb c (Subtype.ext (by simpa [he] using hc)) i⟩

/-- At each level, the components of such points form a `ZMod (p ^ n)`-basis. -/
private theorem bijective_sum_smul_proj {e : Fin r → TateModule p A}
    (he : ∀ c : Fin r → ℤ, ∑ i, c i • (proj 1 (e i) : A) = 0 → ∀ i, (p : ℤ) ∣ c i) (n : ℕ) :
    Function.Bijective fun c : Fin r → ZMod (p ^ n) ↦ ∑ i, c i • proj n (e i) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : Finite (TateModuleLevel p A n) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (NeZero.ne _))
  refine Function.Injective.bijective_of_nat_card_le (fun c d hcd ↦ ?_) ?_
  · refine sub_eq_zero.mp (eq_zero_of_sum_smul_proj_eq_zero he ?_)
    simpa [sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using hcd
  · rw [hcard, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The points constructed by `exists_independent_of_natCard` generate the Tate module over
`ℤ_p`. -/
private theorem linearCombination_surjective {e : Fin r → TateModule p A}
    (he : ∀ c : Fin r → ℤ, ∑ i, c i • (proj 1 (e i) : A) = 0 → ∀ i, (p : ℤ) ∣ c i) :
    Function.Surjective (Fintype.linearCombination ℤ_[p] e) := by
  intro x
  choose c hc using fun n ↦ (bijective_sum_smul_proj hcard he n).2 (proj n x)
  have hA (n : ℕ) : ∑ i, (c n i).val • (proj n (e i) : A) = proj n x := by
    simpa [coe_zmod_smul] using congrArg Subtype.val (hc n)
  have hA' {m n : ℕ} (h : m ≤ n) : ∑ i, (c n i).val • (proj m (e i) : A) = proj m x := by
    simp_rw [coe_proj_eq_pow_sub_nsmul _ h, smul_comm _ (p ^ (n - m)), ← Finset.smul_sum, hA]
  have hI (k : ℕ) (y : ℤ_[p]) :
      y ∈ (IsLocalRing.maximalIdeal ℤ_[p] ^ k • ⊤ : Submodule ℤ_[p] ℤ_[p]) ↔
        (p : ℤ_[p]) ^ k ∣ y := by
    rw [smul_eq_mul, Ideal.mul_top, PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
  -- The integer coefficients at the successive levels form a `p`-adic Cauchy sequence.
  choose a ha using fun i ↦ IsPrecomplete.prec (I := IsLocalRing.maximalIdeal ℤ_[p])
    inferInstance (f := fun n ↦ (((c n i).val : ℤ) : ℤ_[p])) fun {m n} h ↦ by
      have hd : (p : ℤ) ^ m ∣ (c m i).val - (c n i).val := by
        rw [← dvd_neg, neg_sub]
        exact pow_dvd_of_sum_zsmul_eq_zero he m (fun j ↦ ((c n j).val : ℤ) - (c m j).val) (by
          simp_rw [sub_smul, Finset.sum_sub_distrib, natCast_zsmul, hA' h, hA m, sub_self]) i
      rw [SModEq.sub_mem, hI]
      simpa using (Int.castRingHom ℤ_[p]).map_dvd hd
  refine ⟨a, ext fun n ↦ ?_⟩
  rw [Fintype.linearCombination_apply, map_sum, ← hc n]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [proj_smul]
  congr 1
  have h := (hI n _).mp (SModEq.sub_mem.mp (ha i n))
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    sub_eq_zero] at h
  rw [← h, map_intCast, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- **A Tate module whose `p ^ n`-torsion levels have `(p ^ n) ^ r` elements is free of rank
`r`**: it is isomorphic to `ℤ_p ^ r`. The isomorphism is noncanonical, so the result asserts its
existence. -/
theorem nonempty_linearEquiv_of_natCard :
    Nonempty (TateModule p A ≃ₗ[ℤ_[p]] (Fin r → ℤ_[p])) := by
  obtain ⟨e, he⟩ := exists_independent_of_natCard hcard
  refine ⟨(LinearEquiv.ofBijective (Fintype.linearCombination ℤ_[p] e)
    ⟨fun a a' h ↦ funext fun i ↦ ?_, linearCombination_surjective hcard he⟩).symm⟩
  refine PadicInt.ext_of_toZModPow.mp fun n ↦ ?_
  have h' : (fun i ↦ PadicInt.toZModPow n (a i)) = fun i ↦ PadicInt.toZModPow n (a' i) :=
    (bijective_sum_smul_proj hcard he n).1 <| by
      simpa [Fintype.linearCombination_apply] using congrArg (proj n) h
  exact congrFun h' i

/-- A Tate module whose `p ^ n`-torsion levels have `(p ^ n) ^ r` elements is free over `ℤ_p`. -/
theorem free_of_natCard : Module.Free ℤ_[p] (TateModule p A) :=
  Module.Free.of_equiv (nonempty_linearEquiv_of_natCard hcard).some.symm

/-- A Tate module whose `p ^ n`-torsion levels have `(p ^ n) ^ r` elements is finitely generated
over `ℤ_p`. -/
theorem finite_of_natCard : Module.Finite ℤ_[p] (TateModule p A) :=
  Module.Finite.equiv (nonempty_linearEquiv_of_natCard hcard).some.symm

/-- A Tate module whose `p ^ n`-torsion levels have `(p ^ n) ^ r` elements has rank `r` over
`ℤ_p`. -/
theorem finrank_eq_of_natCard : Module.finrank ℤ_[p] (TateModule p A) = r := by
  rw [(nonempty_linearEquiv_of_natCard hcard).some.finrank_eq, Module.finrank_fin_fun]

/-- If the `p ^ n`-torsion levels have `(p ^ n) ^ r` elements, then every level `A[p ^ n]` is a
free `ZMod (p ^ n)`-module of rank `r`. The isomorphism is noncanonical, so the result asserts its
existence. -/
theorem nonempty_tateModuleLevel_linearEquiv_of_natCard (n : ℕ) :
    Nonempty (TateModuleLevel p A n ≃ₗ[ZMod (p ^ n)] (Fin r → ZMod (p ^ n))) := by
  obtain ⟨e, he⟩ := exists_independent_of_natCard hcard
  refine ⟨(LinearEquiv.ofBijective
    (Fintype.linearCombination (ZMod (p ^ n)) fun i ↦ proj n (e i)) ?_).symm⟩
  simpa only [← Fintype.linearCombination_apply] using bijective_sum_smul_proj hcard he n

end Free

/-! ### Divisibility by powers of `p`, and endomorphisms of finite order -/

section Divisibility

/-- **The kernel of the projection to `A[p ^ n]` is `p ^ n T_p A`.** -/
theorem proj_eq_zero_iff {x : TateModule p A} {n : ℕ} :
    proj n x = 0 ↔ ∃ y : TateModule p A, x = p ^ n • y := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · -- The component of `y` at level `m` is the component of `x` at level `n + m`.
    have hmem (m : ℕ) :
        (proj (n + m) x : A) ∈ AddSubgroup.torsionBy A ((p ^ m : ℕ) : ℤ) := by
      rw [AddSubgroup.torsionBy.nsmul_iff, ← coe_proj_eq_pow_nsmul, hx, ZeroMemClass.coe_zero]
    have hcompat (m : ℕ) : p • (proj (n + (m + 1)) x : A) = proj (n + m) x := by
      rw [← add_assoc]
      simpa only [tateModuleTransition_apply] using congrArg Subtype.val (proj_succ x (n + m))
    refine ⟨mk (fun m ↦ ⟨proj (n + m) x, hmem m⟩) fun m ↦
      Subtype.ext (by rw [tateModuleTransition_apply]; exact hcompat m),
      ext fun m ↦ Subtype.ext ?_⟩
    rw [coe_proj_eq_pow_nsmul x m n, add_comm m n, map_nsmul, AddSubgroup.coe_nsmul, proj_mk]
  · rintro ⟨y, rfl⟩
    rw [map_nsmul]
    exact AddSubgroup.torsionBy.nsmul _

/-- **The kernel of the projection to `A[p ^ n]` is the subgroup `p ^ n T_p A`.** -/
theorem ker_proj (n : ℕ) :
    (proj (p := p) (A := A) n).ker =
      (nsmulAddMonoidHom (p ^ n) : TateModule p A →+ TateModule p A).range := by
  ext x
  rw [AddMonoidHom.mem_ker, proj_eq_zero_iff, AddMonoidHom.mem_range]
  simp [eq_comm]

section MaximalIdeal

variable [Fact p.Prime]

/-- **The kernel of the projection to `A[p ^ n]` is `𝔪 ^ n T_p A`**, for `𝔪` the maximal ideal of
`ℤ_p`. -/
theorem mem_maximalIdeal_pow_smul_top_iff {x : TateModule p A} {n : ℕ} :
    x ∈ IsLocalRing.maximalIdeal ℤ_[p] ^ n • (⊤ : Submodule ℤ_[p] (TateModule p A)) ↔
      proj n x = 0 := by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists, proj_eq_zero_iff]
  simp [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, eq_comm]

/-- **Triviality modulo `𝔪 ^ n` is triviality on `A[p ^ n]`.** If every point of `A[p ^ n]` is a
component of a point of `T_p A`, then the endomorphism of `T_p A` induced by `f` is the identity
modulo `𝔪 ^ n T_p A` exactly when `f` fixes every point of `A` killed by `p ^ n`. -/
theorem range_mapLinearMap_sub_one_le_maximalIdeal_pow_smul_top_iff {f : A →+ A} {n : ℕ}
    (h : Function.Surjective (proj (p := p) (A := A) n)) :
    LinearMap.range (mapLinearMap (p := p) f - 1) ≤ IsLocalRing.maximalIdeal ℤ_[p] ^ n • ⊤ ↔
      ∀ a : A, p ^ n • a = 0 → f a = a := by
  have hproj (x : TateModule p A) :
      (mapLinearMap f - 1) x ∈
          IsLocalRing.maximalIdeal ℤ_[p] ^ n • (⊤ : Submodule ℤ_[p] (TateModule p A)) ↔
        f (proj n x) = proj n x := by
    rw [mem_maximalIdeal_pow_smul_top_iff, LinearMap.sub_apply, one_apply_eq_self, map_sub,
      sub_eq_zero, mapLinearMap_apply, proj_map, Subtype.ext_iff, levelMap_apply]
  refine ⟨fun hle a ha ↦ ?_, ?_⟩
  · obtain ⟨x, hx⟩ := h ⟨a, AddSubgroup.torsionBy.nsmul_iff.2 ha⟩
    simpa [hx] using (hproj x).1 (hle ⟨x, rfl⟩)
  · rintro hf _ ⟨x, rfl⟩
    exact (hproj x).2 (hf _ (AddSubgroup.torsionBy.nsmul_iff.mp (proj n x).property))

end MaximalIdeal

/-- **`T_p A / p ^ n ≅ A[p ^ n]`**: if every transition map is surjective, the projection to
`A[p ^ n]` induces an isomorphism from the quotient by `p ^ n T_p A`, which is its kernel
(`ker_proj`). -/
def quotientEquivLevel (h : ∀ n, Function.Surjective (tateModuleTransition p A n)) (n : ℕ) :
    TateModule p A ⧸ (nsmulAddMonoidHom (p ^ n) : TateModule p A →+ TateModule p A).range ≃+
      TateModuleLevel p A n :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_proj n).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (proj_surjective h n))

/-- The isomorphism `T_p A / p ^ n ≅ A[p ^ n]` sends a class to the projection of a
representative. -/
@[simp]
theorem quotientEquivLevel_mk (h : ∀ n, Function.Surjective (tateModuleTransition p A n))
    (n : ℕ) (x : TateModule p A) :
    quotientEquivLevel h n (x : TateModule p A ⧸
        (nsmulAddMonoidHom (p ^ n) : TateModule p A →+ TateModule p A).range) =
      proj n x :=
  (rfl)

/-- **The Tate module has no `p`-torsion.** -/
theorem eq_zero_of_pow_nsmul_eq_zero {x : TateModule p A} {k : ℕ} (h : p ^ k • x = 0) :
    x = 0 :=
  ext fun n ↦ Subtype.ext <| by
    rw [coe_proj_eq_pow_nsmul x n k, ← AddSubgroup.coe_nsmul, ← map_nsmul, h, map_zero, map_zero,
      ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]

/-- **Only `0` is divisible by every power of `p` in the Tate module.** -/
theorem eq_zero_of_forall_exists_eq_pow_nsmul {x : TateModule p A}
    (h : ∀ n, ∃ y : TateModule p A, x = p ^ n • y) : x = 0 :=
  ext fun n ↦ by rw [proj_eq_zero_iff.mpr (h n), map_zero]

/-- **The Tate module is torsion-free over `ℤ_p`**: a nonzero `p`-adic integer kills no nonzero
point of `T_p A`. -/
instance instIsTorsionFreePadicInt [Fact p.Prime] :
    Module.IsTorsionFree ℤ_[p] (TateModule p A) :=
  .of_smul_eq_zero fun a x h ↦ or_iff_not_imp_left.2 fun ha ↦ by
    -- Write `a = u * p ^ k` with `u` a unit, so that `p ^ k • (u • x) = 0`.
    rw [PadicInt.unitCoeff_spec ha, mul_comm, mul_smul, ← Nat.cast_pow,
      Nat.cast_smul_eq_nsmul] at h
    simpa using eq_zero_of_pow_nsmul_eq_zero h

/-- **The Tate module vanishes under bounded exponent.** If `p ^ N` kills the whole `p`-power
torsion subgroup of `A`, then `T_p A = 0`. This applies in particular when `A` itself is killed by
`p ^ N`, and needs no finiteness hypothesis on `A`. -/
theorem subsingleton_of_pow_nsmul_eq_zero {N : ℕ}
    (h : ∀ (n : ℕ) (a : A), p ^ n • a = 0 → p ^ N • a = 0) : Subsingleton (TateModule p A) :=
  subsingleton_of_forall_eq 0 fun x ↦ ext fun n ↦ Subtype.ext <| by
    -- The level-`n` component is `p ^ N` times the level-`(n + N)` component, which is
    -- `p`-power torsion.
    rw [coe_proj_eq_pow_nsmul x n N, map_zero, ZeroMemClass.coe_zero]
    exact h _ _ (AddSubgroup.torsionBy.nsmul_iff.mp (proj (n + N) x).property)

/-- The Tate module of a torsion-free abelian group is zero; for example `T_p ℤ = 0`. -/
instance [IsAddTorsionFree A] : Subsingleton (TateModule p A) :=
  subsingleton_of_pow_nsmul_eq_zero (N := 1) fun n a ha ↦ by
    simp only [nsmul_eq_zero_iff, Nat.pow_eq_zero, ne_eq, pow_one] at ha ⊢
    tauto

/-- The Tate module at `p = 0` is zero, because its transition maps are zero. -/
instance : Subsingleton (TateModule 0 A) :=
  subsingleton_of_pow_nsmul_eq_zero (N := 1) fun _ a _ ↦ by rw [pow_one, zero_nsmul]

/-- **The Tate module of a group whose `p`-primary component has bounded exponent is zero.** Here
`p` need not be prime. In contrast to `subsingleton_of_pow_nsmul_eq_zero`, the positive integer that
kills the `p`-primary component need not be a power of `p`. -/
theorem subsingleton_of_exponentExists_primaryComponent
    (h : AddMonoid.ExponentExists (AddCommGroup.primaryComponent A p)) :
    Subsingleton (TateModule p A) := by
  obtain ⟨m, hm, h⟩ := h
  refine subsingleton_of_pow_nsmul_eq_zero (N := m) fun n a ha ↦ ?_
  -- the order of `a` divides `m`, and its prime factors divide `p`
  have hma : addOrderOf a ∣ m := addOrderOf_dvd_iff_nsmul_eq_zero.mpr <| by
    simpa using congrArg Subtype.val (h ⟨a, AddCommGroup.mem_primaryComponent.mpr ⟨n, ha⟩⟩)
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mp <|
    Nat.dvd_pow_of_le_two_pow_of_forall_prime_dvd _ (ne_zero_of_dvd_ne_zero hm.ne' hma)
      ((Nat.le_of_dvd hm hma).trans Nat.lt_two_pow_self.le) fun q hq hqa ↦
        hq.dvd_of_dvd_pow (hqa.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ha))

/-- **The Tate module of a finite group is zero.** -/
instance subsingleton_of_finite [Finite A] : Subsingleton (TateModule p A) :=
  subsingleton_of_exponentExists_primaryComponent .of_finite

/-- **The map of Tate modules induced by a homomorphism `g` is injective exactly when the Tate
module of `ker g` is zero.** By `subsingleton_of_exponentExists_primaryComponent` this holds if the
`p`-primary component of `ker g` has bounded exponent. -/
theorem map_injective_iff_subsingleton_tateModule_ker {B : Type*} [AddCommGroup B] (g : A →+ B) :
    Function.Injective (map (p := p) g) ↔ Subsingleton (TateModule p g.ker) := by
  have hi : Function.Injective (map (p := p) g.ker.subtype) :=
    map_injective_of_injective g.ker.subtype_injective
  have hex : Function.Exact (map (p := p) g.ker.subtype) (map (p := p) g) :=
    exact_map (fun a ↦ by simp [AddMonoidHom.mem_ker]) g.ker.subtype_injective
  refine ⟨fun h ↦ subsingleton_of_forall_eq 0 fun y ↦ hi (h ?_), fun _ ↦
    (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_⟩
  · rw [hex.apply_apply_eq_zero, map_zero, map_zero]
  · obtain ⟨y, rfl⟩ := (hex x).mp hx
    rw [Subsingleton.elim y 0, map_zero]

/-- **A homomorphism with finite kernel induces an injective map on Tate modules.** -/
theorem map_injective_of_finite_ker {B : Type*} [AddCommGroup B] (g : A →+ B) [Finite g.ker] :
    Function.Injective (map (p := p) g) :=
  (map_injective_iff_subsingleton_tateModule_ker g).mpr inferInstance

/-- **Serre's lemma on the Tate module.** An endomorphism `φ` of finite order of `T_p A` such that
`φ t` and `t` have the same projection to `A[p ^ k]` for every `t`, with `p ^ k ≥ 3`, is the
identity. The hypothesis says that `φ` is the identity modulo `p ^ k T_p A`
(`TauCeti.TateModule.proj_eq_zero_iff`). It concerns the image of the projection, which is all of
`A[p ^ k]` when the transition maps are surjective (`TauCeti.TateModule.proj_surjective`). -/
theorem eq_one_of_isOfFinOrder_of_forall_proj_eq [hp : Fact p.Prime]
    {φ : Module.End ℤ_[p] (TateModule p A)} (hφ : IsOfFinOrder φ) {k : ℕ} (hk : 3 ≤ p ^ k)
    (hfix : ∀ t, proj k (φ t) = proj k t) : φ = 1 := by
  have hcast (n : ℕ) (ψ : Module.End ℤ_[p] (TateModule p A)) (t : TateModule p A) :
      ((n : Module.End ℤ_[p] (TateModule p A)) * ψ) t = n • ψ t := by
    rw [_root_.mul_apply_eq_comp, _root_.natCast_apply_eq_smul]
  refine eq_one_of_isOfFinOrder_of_pow_dvd_sub_one hp.out (fun ψ ψ' h ↦ ?_) (fun ψ hψ ↦ ?_) hk hφ
    ?_
  · -- `T_p A` has no `p`-torsion, so `p` is left regular in its endomorphism ring.
    refine LinearMap.ext fun t ↦ sub_eq_zero.mp (eq_zero_of_pow_nsmul_eq_zero (k := 1) ?_)
    have := LinearMap.congr_fun h t
    rw [hcast, hcast] at this
    rw [pow_one, smul_sub, this, sub_self]
  · -- An endomorphism divisible by every power of `p` has values divisible by every power of `p`.
    refine LinearMap.ext fun t ↦ eq_zero_of_forall_exists_eq_pow_nsmul fun n ↦ ?_
    obtain ⟨ψ', rfl⟩ := hψ n
    exact ⟨ψ' t, by rw [← Nat.cast_pow, hcast]⟩
  · -- `φ - 1` takes values in `p ^ k T_p A`, which is the image of the injective map `p ^ k`.
    set g : Module.End ℤ_[p] (TateModule p A) := ((p ^ k : ℕ) : Module.End ℤ_[p] (TateModule p A))
    have hg : Function.Injective g := fun s t hst ↦ sub_eq_zero.mp
      (eq_zero_of_pow_nsmul_eq_zero (k := k) (by
        rw [smul_sub, ← _root_.natCast_apply_eq_smul (F := Module.End ℤ_[p] (TateModule p A)),
          ← _root_.natCast_apply_eq_smul (F := Module.End ℤ_[p] (TateModule p A))]
        exact sub_eq_zero.mpr hst))
    have hrange (t : TateModule p A) : (φ - 1) t ∈ LinearMap.range g := by
      obtain ⟨y, hy⟩ := (proj_eq_zero_iff (n := k) (x := (φ - 1) t)).mp (by
        rw [LinearMap.sub_apply, _root_.one_apply_eq_self, map_sub, hfix, sub_self])
      exact ⟨y, by rw [hy, _root_.natCast_apply_eq_smul]⟩
    refine ⟨(LinearEquiv.ofInjective g hg).symm.toLinearMap ∘ₗ (φ - 1).codRestrict _ hrange,
      LinearMap.ext fun t ↦ ?_⟩
    rw [← Nat.cast_pow, _root_.mul_apply_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ← LinearEquiv.ofInjective_apply (f := g) (h := hg), LinearEquiv.apply_symm_apply,
      LinearMap.codRestrict_apply]

end Divisibility

end TateModule

end TauCeti

end
