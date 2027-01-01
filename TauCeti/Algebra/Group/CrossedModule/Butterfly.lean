/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.GroupTheory.NoncommCoprod
public import TauCeti.Algebra.Group.CrossedModule.Braiding
public import TauCeti.Algebra.Group.CrossedModule.Equivariant
import TauCeti.Algebra.Group.Subgroup.Normalizer

/-!
# Flippable butterflies of crossed modules

Let `1 → T → E → H' → 1` and `1 → T' → E → H → 1` be two extensions with the same middle group `E`,
such that the images of `T` and `T'` in `E` commute:

```
T       T'
 κ ↘ ↙ ι
    E
 π ↙ ↘ ρ
H       H'
```

Since `κ(T)` is normal in `E` and commutes with the kernel `ι(T')` of `π`, the conjugation action
of `E` on `T` factors through `H`, and the composite `π ∘ κ : T → H` is a crossed module. By
symmetry so is `ρ ∘ ι : T' → H'`. Following Noohi, such a diagram is a **flippable butterfly**
between these two crossed modules. It relates them through a third one, `T × T' → E`, which maps to
both, and both morphisms are quasi-isomorphisms: they are bijective on the kernels and on the
cokernels of the boundaries.

The example to have in mind is a central extension `1 → Z → Gt → G → 1` of a reductive group by a
torus such that the derived group of `Gt` is simply connected. With `E = Gt`, `T = Gt_der` and
`T' = Z`, the two crossed modules are `G_sc → G` and the complex of tori `Z → Gt / Gt_der`.

If moreover `T'` is central in `E` and `H'` is commutative, as in this example, then the crossed
module `T → H` has a symmetric braiding. It sends `(π x, π y)` to the element of `T` with image
the commutator of `x` and `y`. The two quasi-isomorphisms carry a braiding of `T × T' → E` to it and
to the trivial braiding of `T' → H'`.

## Main definitions

* `TauCeti.CrossedModule.IsFlippableButterfly κ ι π ρ`: the diagram above is a flippable butterfly.
* `TauCeti.CrossedModule.IsFlippableButterfly.crossedModule`: the crossed module `T → H`. The
  crossed module `T' → H'` is the one of the flipped butterfly `IsFlippableButterfly.symm`.
* `TauCeti.CrossedModule.IsFlippableButterfly.prodCrossedModule`: the crossed module `T × T' → E`.
* `TauCeti.CrossedModule.IsFlippableButterfly.fst`,
  `TauCeti.CrossedModule.IsFlippableButterfly.snd`: the morphisms from `T × T' → E` to `T → H` and
  to `T' → H'`.
* `TauCeti.CrossedModule.IsFlippableButterfly.IsEquivariant`: a group acts on the whole diagram.
* `TauCeti.CrossedModule.IsFlippableButterfly.braiding`: the commutator braiding of `T → H`, for
  `T'` central in `E` and `H'` commutative.
* `TauCeti.CrossedModule.IsFlippableButterfly.prodBraiding`: the braiding of `T × T' → E` under the
  same hypotheses.

## Main results

* `TauCeti.CrossedModule.IsFlippableButterfly.fst_kerMap_bijective`,
  `TauCeti.CrossedModule.IsFlippableButterfly.fst_cokerMap_bijective` and their analogues for `snd`:
  the two morphisms are quasi-isomorphisms.

## References

* B. Noohi, *On weak maps between 2-groups*, arXiv:math/0506313, for butterflies.
* E. Aldrovandi, B. Noohi, *Butterflies I: Morphisms of 2-group stacks*, Adv. Math. 221 (2009),
  687–773.
* M. Borovoi, *Abelian Galois cohomology of reductive groups*, Mem. Amer. Math. Soc. 626 (1998),
  §3, for the braiding of `G_sc → G`.
-/

public section

open Function

namespace TauCeti

namespace CrossedModule

variable {T T' E H H' : Type*} [Group T] [Group T'] [Group E] [Group H] [Group H']

/-- The homomorphisms `κ : T → E`, `ι : T' → E`, `π : E → H` and `ρ : E → H'` form a **flippable
butterfly**: `1 → T → E → H' → 1` and `1 → T' → E → H → 1` are exact, and the images of `T` and
`T'` in `E` commute. -/
structure IsFlippableButterfly (κ : T →* E) (ι : T' →* E) (π : E →* H) (ρ : E →* H') : Prop where
  /-- The map `T → E` is injective. -/
  injective_left : Injective κ
  /-- The map `T' → E` is injective. -/
  injective_right : Injective ι
  /-- The map `E → H` is surjective. -/
  surjective_left : Surjective π
  /-- The map `E → H'` is surjective. -/
  surjective_right : Surjective ρ
  /-- The sequence `T → E → H'` is exact. -/
  mulExact_left : MulExact κ ρ
  /-- The sequence `T' → E → H` is exact. -/
  mulExact_right : MulExact ι π
  /-- The images of `T` and of `T'` commute. -/
  commute (t : T) (t' : T') : Commute (κ t) (ι t')

namespace IsFlippableButterfly

variable {κ : T →* E} {ι : T' →* E} {π : E →* H} {ρ : E →* H'}

/-- Exchanging the two wings of a flippable butterfly gives a flippable butterfly. -/
theorem symm (h : IsFlippableButterfly κ ι π ρ) : IsFlippableButterfly ι κ ρ π where
  injective_left := h.injective_right
  injective_right := h.injective_left
  surjective_left := h.surjective_right
  surjective_right := h.surjective_left
  mulExact_left := h.mulExact_right
  mulExact_right := h.mulExact_left
  commute t' t := (h.commute t t').symm

variable (h : IsFlippableButterfly κ ι π ρ)

include h in
/-- The image of `T` in `E` is normal. -/
theorem normal_range_left : κ.range.Normal :=
  h.mulExact_left.monoidHom_ker_eq ▸ ρ.normal_ker

/-- The conjugation action of `E` on `T`. -/
private noncomputable def conj : E →* MulAut T :=
  haveI := h.normal_range_left
  κ.conjNormal h.injective_left

private theorem apply_conj (x : E) (t : T) : κ (h.conj x t) = x * κ t * x⁻¹ :=
  haveI := h.normal_range_left
  κ.apply_conjNormal h.injective_left x t

private theorem ker_le_ker_conj : π.ker ≤ h.conj.ker := by
  intro x hx
  obtain ⟨t', rfl⟩ := (h.mulExact_right x).1 hx
  refine MulEquiv.ext fun t ↦ h.injective_left ?_
  rw [apply_conj, MulAut.one_apply, ← (h.commute t t').eq, mul_inv_cancel_right]

/-- **The crossed module `π ∘ κ : T → H` of a flippable butterfly.** The element `π x` of `H` acts
on `T` as conjugation by `x` in `E`. -/
noncomputable def crossedModule : CrossedModule T H where
  boundary := π.comp κ
  act := π.liftOfSurjective h.surjective_left ⟨h.conj, h.ker_le_ker_conj⟩
  boundary_act y t := by
    obtain ⟨x, rfl⟩ := h.surjective_left y
    simp [apply_conj]
  act_boundary s t := h.injective_left <| by simp [apply_conj]

/-- The boundary of the crossed module `T → H` is `π ∘ κ`. -/
@[simp]
theorem crossedModule_boundary_apply (t : T) : h.crossedModule.boundary t = π (κ t) :=
  (rfl)

/-- The action of `π x` on `T` is conjugation by `x` in `E`. -/
@[simp]
theorem apply_crossedModule_act (x : E) (t : T) :
    κ (h.crossedModule.act (π x) t) = x * κ t * x⁻¹ := by
  simp [crossedModule, apply_conj]

include h in
/-- If `T'` is central in `E`, then the crossed module `T' → H'` has trivial action. -/
theorem symm_crossedModule_act_eq_one (hι : ι.range ≤ Subgroup.center E) :
    h.symm.crossedModule.act = 1 := by
  refine MonoidHom.ext fun y ↦ MulEquiv.ext fun t' ↦ h.injective_right ?_
  obtain ⟨x, rfl⟩ := h.surjective_right y
  simp [Subgroup.mem_center_iff.1 (hι ⟨t', rfl⟩) x]

/-- **The crossed module `T × T' → E` of a flippable butterfly**, `(t, t') ↦ κ t * ι t'`, on which
`E` acts by conjugation in both components. -/
noncomputable def prodCrossedModule : CrossedModule (T × T') E where
  boundary := κ.noncommCoprod ι h.commute
  act :=
    { toFun x := (h.crossedModule.act (π x)).prodCongr (h.symm.crossedModule.act (ρ x))
      map_one' := by ext <;> simp [MulEquiv.prodCongr]
      map_mul' x y := by ext <;> simp [MulEquiv.prodCongr] }
  boundary_act x t := by simp [MulEquiv.prodCongr, mul_assoc]
  act_boundary s t := by
    refine Prod.ext (h.injective_left ?_) (h.injective_right ?_)
    · simp [MulEquiv.prodCongr, h.mulExact_right.apply_apply_eq_one]
    · simp [MulEquiv.prodCongr, h.mulExact_left.apply_apply_eq_one]

/-- The boundary of the crossed module `T × T' → E` is the product of `κ` and `ι`. -/
@[simp]
theorem prodCrossedModule_boundary_apply (t : T × T') :
    h.prodCrossedModule.boundary t = κ t.1 * ι t.2 :=
  (rfl)

/-- The group `E` acts on `T × T'` through `H` on `T` and through `H'` on `T'`. -/
@[simp]
theorem prodCrossedModule_act_apply (x : E) (t : T × T') :
    h.prodCrossedModule.act x t =
      (h.crossedModule.act (π x) t.1, h.symm.crossedModule.act (ρ x) t.2) :=
  (rfl)

/-- The morphism from `T × T' → E` to `T → H` given by the first projection and by `π`. -/
noncomputable def fst : Hom h.prodCrossedModule h.crossedModule where
  left := MonoidHom.fst T T'
  right := π
  boundary_left t := by simp [h.mulExact_right.apply_apply_eq_one]
  left_act x t := by simp

@[simp]
theorem fst_left : h.fst.left = MonoidHom.fst T T' :=
  (rfl)

@[simp]
theorem fst_right : h.fst.right = π :=
  (rfl)

/-- The morphism from `T × T' → E` to `T' → H'` given by the second projection and by `ρ`. -/
noncomputable def snd : Hom h.prodCrossedModule h.symm.crossedModule where
  left := MonoidHom.snd T T'
  right := ρ
  boundary_left t := by simp [h.mulExact_left.apply_apply_eq_one]
  left_act x t := by simp

@[simp]
theorem snd_left : h.snd.left = MonoidHom.snd T T' :=
  (rfl)

@[simp]
theorem snd_right : h.snd.right = ρ :=
  (rfl)

/-- The isomorphism from `T × T' → E` to the crossed module `T' × T → E` of the flipped
butterfly. Its inverse is `h.symm.swap`. -/
noncomputable def swap : Hom h.prodCrossedModule h.symm.prodCrossedModule where
  left := (MulEquiv.prodComm : T × T' ≃* T' × T).toMonoidHom
  right := MonoidHom.id E
  boundary_left t := by simpa using (h.commute t.1 t.2).eq.symm
  left_act x t := by simp

@[simp]
theorem swap_left_apply (t : T × T') : h.swap.left t = t.swap :=
  (rfl)

@[simp]
theorem swap_right : h.swap.right = MonoidHom.id E :=
  (rfl)

/-- The morphism `swap` of the flipped butterfly is a left inverse of `swap`. Applied to the
flipped butterfly, this says that it is also a right inverse. -/
@[simp]
theorem symm_swap_comp_swap : h.symm.swap.comp h.swap = Hom.id h.prodCrossedModule := by
  ext <;> simp

/-- Exchanging the factors turns `fst` of the flipped butterfly into `snd`. -/
@[simp]
theorem symm_fst_comp_swap : h.symm.fst.comp h.swap = h.snd := by
  ext <;> simp

/-- Exchanging the factors turns `snd` of the flipped butterfly into `fst`. -/
@[simp]
theorem symm_snd_comp_swap : h.symm.snd.comp h.swap = h.fst := by
  ext <;> simp

/-- **The morphism from `T × T' → E` to `T → H` is bijective on the kernels of the boundaries.** -/
theorem fst_kerMap_bijective : Bijective h.fst.kerMap := by
  refine ⟨h.fst.kerMap_injective_iff.2 fun s t hst ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
  · simp only [MonoidHom.prod_apply, Prod.mk.injEq, prodCrossedModule_boundary_apply, fst_left,
      MonoidHom.coe_fst] at hst
    refine Prod.ext hst.2 (h.injective_right ?_)
    simpa [hst.2] using hst.1
  · obtain ⟨t', ht'⟩ := (h.mulExact_right (κ t)).1 ht
    exact ⟨⟨(t, t'⁻¹), by simp [MonoidHom.mem_ker, ht']⟩, Subtype.ext (by simp)⟩

/-- **The morphism from `T × T' → E` to `T → H` is bijective on the cokernels of the
boundaries.** -/
theorem fst_cokerMap_bijective : Bijective h.fst.cokerMap := by
  refine ⟨(injective_iff_map_eq_one _).2 fun q hq ↦ ?_, fun q ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [Hom.cokerMap_mk, QuotientGroup.eq_one_iff] at hq
    obtain ⟨t, ht⟩ := hq
    obtain ⟨t', ht'⟩ := (h.mulExact_right ((κ t)⁻¹ * x)).1 (by simpa [inv_mul_eq_one] using ht)
    exact (QuotientGroup.eq_one_iff x).2 ⟨(t, t'), by simp [ht']⟩
  · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x, rfl⟩ := h.surjective_left y
    exact ⟨x, Hom.cokerMap_mk _ _⟩

private theorem swap_kerMap_bijective : Bijective h.swap.kerMap := by
  refine bijective_iff_has_inverse.2 ⟨h.symm.swap.kerMap, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;>
    exact Subtype.ext (by simp)

private theorem swap_cokerMap_bijective : Bijective h.swap.cokerMap := by
  refine bijective_iff_has_inverse.2 ⟨h.symm.swap.cokerMap, fun q ↦ ?_, fun q ↦ ?_⟩ <;>
  · induction q using QuotientGroup.induction_on
    simp

/-- **The morphism from `T × T' → E` to `T' → H'` is bijective on the kernels of the
boundaries.** -/
theorem snd_kerMap_bijective : Bijective h.snd.kerMap := by
  rw [← symm_fst_comp_swap, Hom.kerMap_comp, MonoidHom.coe_comp]
  exact h.symm.fst_kerMap_bijective.comp h.swap_kerMap_bijective

/-- **The morphism from `T × T' → E` to `T' → H'` is bijective on the cokernels of the
boundaries.** -/
theorem snd_cokerMap_bijective : Bijective h.snd.cokerMap := by
  rw [← symm_fst_comp_swap, Hom.cokerMap_comp, MonoidHom.coe_comp]
  exact h.symm.fst_cokerMap_bijective.comp h.swap_cokerMap_bijective

section Equivariant

variable (G : Type*) [Monoid G] [MulDistribMulAction G T] [MulDistribMulAction G T']
  [MulDistribMulAction G E] [MulDistribMulAction G H] [MulDistribMulAction G H']

/-- Actions of `G` on the five groups of a flippable butterfly are **compatible** with it when its
four homomorphisms are `G`-equivariant. -/
class IsEquivariant (h : IsFlippableButterfly κ ι π ρ) : Prop where
  /-- The map `T → E` is equivariant. -/
  map_smul_left (g : G) (t : T) : κ (g • t) = g • κ t
  /-- The map `T' → E` is equivariant. -/
  map_smul_right (g : G) (t' : T') : ι (g • t') = g • ι t'
  /-- The map `E → H` is equivariant. -/
  proj_smul_left (g : G) (x : E) : π (g • x) = g • π x
  /-- The map `E → H'` is equivariant. -/
  proj_smul_right (g : G) (x : E) : ρ (g • x) = g • ρ x

variable [h.IsEquivariant G]

/-- Actions compatible with a butterfly are compatible with the flipped one. -/
instance isEquivariant_symm : h.symm.IsEquivariant G where
  map_smul_left := IsEquivariant.map_smul_right h
  map_smul_right := IsEquivariant.map_smul_left h
  proj_smul_left := IsEquivariant.proj_smul_right h
  proj_smul_right := IsEquivariant.proj_smul_left h

/-- Actions compatible with a flippable butterfly are compatible with its crossed module
`T → H`. -/
instance isEquivariant_crossedModule : h.crossedModule.IsEquivariant G where
  boundary_smul g t := by
    simp [IsEquivariant.map_smul_left h, IsEquivariant.proj_smul_left h]
  smul_act g y t := by
    obtain ⟨x, rfl⟩ := h.surjective_left y
    refine h.injective_left ?_
    simp [IsEquivariant.map_smul_left h, ← IsEquivariant.proj_smul_left h]

/-- Actions compatible with a flippable butterfly are compatible with its crossed module
`T × T' → E`. -/
instance isEquivariant_prodCrossedModule : h.prodCrossedModule.IsEquivariant G where
  boundary_smul g t := by
    simp [IsEquivariant.map_smul_left h, IsEquivariant.map_smul_right h]
  smul_act g x t := by
    simp [IsEquivariant.proj_smul_left h, IsEquivariant.proj_smul_right h]

end Equivariant

section Braiding

variable [IsMulCommutative H']

include h in
private theorem exists_eq_commutator (x y : E) : ∃ t, κ t = x * y * x⁻¹ * y⁻¹ :=
  (h.mulExact_left _).1 <| by simp [mul_comm' (ρ x) (ρ y)]

/-- The element of `T` whose image in `E` is the commutator of `x` and `y`. -/
private noncomputable def commutator (x y : E) : T :=
  (h.exists_eq_commutator x y).choose

private theorem apply_commutator (x y : E) : κ (h.commutator x y) = x * y * x⁻¹ * y⁻¹ :=
  (h.exists_eq_commutator x y).choose_spec

variable (hι : ι.range ≤ Subgroup.center E)

include hι in
/-- If `T'` is central, then the commutator of `x` and `y` depends only on `π x` and `π y`. -/
private theorem commutator_congr {x x' y y' : E} (hx : π x = π x') (hy : π y = π y') :
    h.commutator x y = h.commutator x' y' := by
  have key {x x' : E} (hx : π x = π x') : ∃ z ∈ Subgroup.center E, x' = x * z := by
    obtain ⟨t', ht'⟩ := (h.mulExact_right (x⁻¹ * x')).1 (by simp [hx])
    exact ⟨ι t', hι ⟨t', rfl⟩, by simp [ht']⟩
  obtain ⟨z, hz, rfl⟩ := key hx
  obtain ⟨w, hw, rfl⟩ := key hy
  refine h.injective_left ?_
  rw [apply_commutator, apply_commutator]
  have hz' : z * (y * w) = y * w * z := (Subgroup.mem_center_iff.1 hz _).symm
  have hw' : w * x⁻¹ = x⁻¹ * w := (Subgroup.mem_center_iff.1 hw _).symm
  calc x * y * x⁻¹ * y⁻¹ = x * y * (w * x⁻¹) * w⁻¹ * y⁻¹ := by rw [hw']; group
    _ = x * (z * (y * w)) * z⁻¹ * x⁻¹ * w⁻¹ * y⁻¹ := by rw [hz']; group
    _ = x * z * (y * w) * (x * z)⁻¹ * (y * w)⁻¹ := by group

/-- **The commutator braiding of the crossed module `T → H` of a flippable butterfly** such that
`T'` is central in `E` and `H'` is commutative: `{π x, π y}` is the element of `T` whose image in
`E` is the commutator `x * y * x⁻¹ * y⁻¹`. -/
noncomputable def braiding : h.crossedModule.Braiding :=
  have key (x y : E) : κ (h.commutator (surjInv h.surjective_left (π x))
      (surjInv h.surjective_left (π y))) = x * y * x⁻¹ * y⁻¹ := by
    rw [← apply_commutator h, h.commutator_congr hι (surjInv_eq _ _) (surjInv_eq _ _)]
  { toFun u v := h.commutator (surjInv h.surjective_left u) (surjInv h.surjective_left v)
    boundary_toFun u v := by
      obtain ⟨x, rfl⟩ := h.surjective_left u
      obtain ⟨y, rfl⟩ := h.surjective_left v
      simp [key]
    toFun_boundary_left a v := by
      obtain ⟨y, rfl⟩ := h.surjective_left v
      refine h.injective_left ?_
      simp [key, mul_assoc]
    toFun_boundary_right u b := by
      obtain ⟨x, rfl⟩ := h.surjective_left u
      refine h.injective_left ?_
      simp [key]
    toFun_mul_right u v w := by
      obtain ⟨x, rfl⟩ := h.surjective_left u
      obtain ⟨y, rfl⟩ := h.surjective_left v
      obtain ⟨z, rfl⟩ := h.surjective_left w
      refine h.injective_left ?_
      rw [← map_mul π, key]
      simp [key, mul_assoc]
    toFun_mul_left u v w := by
      obtain ⟨x, rfl⟩ := h.surjective_left u
      obtain ⟨y, rfl⟩ := h.surjective_left v
      obtain ⟨z, rfl⟩ := h.surjective_left w
      refine h.injective_left ?_
      rw [← map_mul π, key]
      simp [key, mul_assoc] }

/-- The image in `E` of the braiding of `π x` and `π y` is the commutator of `x` and `y`. -/
@[simp]
theorem apply_braiding (x y : E) : κ (h.braiding hι (π x) (π y)) = x * y * x⁻¹ * y⁻¹ := by
  rw [← apply_commutator h, ← h.commutator_congr hι (surjInv_eq h.surjective_left (π x))
    (surjInv_eq h.surjective_left (π y))]
  rfl

/-- The commutator braiding is symmetric. -/
instance isSymmetric_braiding : (h.braiding hι).IsSymmetric where
  apply_mul_apply_swap u v := by
    obtain ⟨x, rfl⟩ := h.surjective_left u
    obtain ⟨y, rfl⟩ := h.surjective_left v
    refine h.injective_left ?_
    simp [mul_assoc]

/-- **The commutator braiding of the crossed module `T × T' → E` of a flippable butterfly** such
that `T'` is central in `E` and `H'` is commutative: `{x, y}` is `(t, 1)` for the element `t` of `T`
whose image in `E` is the commutator `x * y * x⁻¹ * y⁻¹`. -/
noncomputable def prodBraiding : h.prodCrossedModule.Braiding where
  toFun x y := (h.braiding hι (π x) (π y), 1)
  boundary_toFun x y := by simp
  toFun_boundary_left := by
    rintro ⟨a, a'⟩ y
    simpa [h.mulExact_right.apply_apply_eq_one, h.symm_crossedModule_act_eq_one hι] using
      (h.braiding hι).apply_boundary_left a (π y)
  toFun_boundary_right := by
    rintro x ⟨b, b'⟩
    simpa [h.mulExact_right.apply_apply_eq_one, h.symm_crossedModule_act_eq_one hι] using
      (h.braiding hι).apply_boundary_right (π x) b
  toFun_mul_right x y z := by simp [Braiding.apply_mul_right]
  toFun_mul_left x y z := by simp [Braiding.apply_mul_left]

/-- The value of the braiding of `T × T' → E`. -/
@[simp]
theorem prodBraiding_apply (x y : E) :
    h.prodBraiding hι x y = (h.braiding hι (π x) (π y), 1) :=
  (rfl)

/-- The braiding of `T × T' → E` is symmetric. -/
instance isSymmetric_prodBraiding : (h.prodBraiding hι).IsSymmetric where
  apply_mul_apply_swap x y := by simp

variable {G : Type*} [Monoid G] [MulDistribMulAction G T] [MulDistribMulAction G T']
  [MulDistribMulAction G E] [MulDistribMulAction G H] [MulDistribMulAction G H']
  [h.IsEquivariant G]

/-- The commutator braiding is equivariant for actions compatible with the butterfly. -/
instance isEquivariant_braiding : (h.braiding hι).IsEquivariant G where
  smul_apply g u v := by
    obtain ⟨x, rfl⟩ := h.surjective_left u
    obtain ⟨y, rfl⟩ := h.surjective_left v
    refine h.injective_left ?_
    simp [IsEquivariant.map_smul_left h, ← IsEquivariant.proj_smul_left h]

/-- The braiding of `T × T' → E` is equivariant for actions compatible with the butterfly. -/
instance isEquivariant_prodBraiding : (h.prodBraiding hι).IsEquivariant G where
  smul_apply g x y := by simp [IsEquivariant.proj_smul_left h]

end Braiding

end IsFlippableButterfly

end CrossedModule

end TauCeti
