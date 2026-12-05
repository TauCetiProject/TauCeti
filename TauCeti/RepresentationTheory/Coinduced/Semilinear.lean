/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.MulAction
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Ring.Action.Subobjects
import TauCeti.Algebra.Group.Submonoid.MulAction

/-!
# Coinduction of semilinear actions

Let a monoid `G` act on a semiring `L` by ring endomorphisms, and let `H` be a submonoid of `G`.
A *semilinear* action of `H` on an `L`-module `D` is a distributive action with
`h • (a • x) = (h • a) • (h • x)` (Mathlib's `SMulDistribClass H L D`). This file constructs the
coinduced semilinear `G`-module `TauCeti.SemilinearCoind L H D`: the functions `ψ : G → D` with
`ψ (h * g) = h • ψ g` for `h ∈ H`, on which `G` acts by right translation,
`(k • ψ) g = ψ (g * k)`, and `L` acts by the twisted rule `(a • ψ) g = (g • a) • ψ g`.

As an additive `G`-module this is the coinduced module of Mathlib's `Representation.coind`; the
new feature is the `L`-module structure, which is not pointwise when `G` moves `L` and which makes
the action of `G` semilinear again. Elements of a subring fixed by `G`, such as `ℚ_p` inside
`ℚ_p^nr`, still act pointwise (`TauCeti.SemilinearCoind.smul_apply_of_tower`).

The construction is right adjoint to restriction from `G` to `H`, in the semilinear setting:
for a semilinear `G`-module `E`, an `H`-equivariant `L`-linear map `f : E → D` lifts to the
`G`-equivariant `L`-linear map `TauCeti.SemilinearCoind.lift f`, `x ↦ (g ↦ f (g • x))`, which is
the unique such map whose composite with evaluation at `1` is `f`.
A `σ`-semilinear `H`-equivariant map `u : D → D'` induces the `σ`-semilinear `G`-equivariant map
`TauCeti.SemilinearCoind.map u`, `ψ ↦ u ∘ ψ`, provided `σ` commutes with the action of `G` on
`L`; it is bijective when `u` is.

For `G` the absolute Galois group of a `p`-adic field `K_v`, `H` that of a finite extension
`L_w`, and `L = ℚ_p^nr`, this is the induction functor `Ind_{G_w}^{G_v} = Map_{G_w}(G_v, -)`
on discrete semilinear modules used by Betts and Stix; for finite index, induction and
coinduction agree.

## Main definitions

* `TauCeti.SemilinearCoind L H D`: the coinduced semilinear `G`-module.
* `TauCeti.SemilinearCoind.evalOne`: evaluation at `1`, an `H`-equivariant `L`-linear map to `D`.
* `TauCeti.SemilinearCoind.lift`: the `G`-equivariant lift of an `H`-equivariant map.
* `TauCeti.SemilinearCoind.map`: the functoriality in `σ`-semilinear `H`-equivariant maps.

## Main results

* `TauCeti.SemilinearCoind.evalOne_comp_lift`, `TauCeti.SemilinearCoind.lift_evalOne_comp`: the
  universal property of coinduction.
* `TauCeti.SemilinearCoind.map_id`, `TauCeti.SemilinearCoind.map_comp`: coinduction is a
  functor.
* `TauCeti.SemilinearCoind.map_bijective`: coinduction preserves bijective maps.

## References

* L. A. Betts and J. Stix, *Galois sections and p-adic period mappings*, §2.2.3 and Example 2.12.
* K. S. Brown, *Cohomology of Groups*, Chapter III, §5.
-/

public section

namespace TauCeti

variable {G : Type*} [Monoid G] {S : Type*} [SetLike S G]

/-- The **coinduced semilinear module**: the functions `ψ : G → D` with `ψ (h * g) = h • ψ g` for
every `h` in the submonoid `H` of `G`. The ring `L` only enters through the twisted `L`-module
structure `(a • ψ) g = (g • a) • ψ g`, for which `G`, acting by right translation, acts
semilinearly. -/
structure SemilinearCoind (L : Type*) (H : S) (D : Type*) [SMul H D] where
  /-- The underlying function `G → D`. -/
  toFun : G → D
  /-- The function is `H`-equivariant for left multiplication. -/
  map_mul_left' (h : H) (g : G) : toFun (h * g) = h • toFun g

namespace SemilinearCoind

variable {L : Type*} {H : S} {D : Type*}

section SMul

variable [SMul H D]

instance : FunLike (SemilinearCoind L H D) G D where
  coe := toFun
  coe_injective ψ ψ' h := by cases ψ; cases ψ'; congr

@[ext]
theorem ext {ψ ψ' : SemilinearCoind L H D} (h : ∀ g, ψ g = ψ' g) : ψ = ψ' :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_mk (f : G → D) (hf : ∀ (h : H) (g : G), f (h * g) = h • f g) :
    ⇑(⟨f, hf⟩ : SemilinearCoind L H D) = f :=
  rfl

theorem map_mul_left (ψ : SemilinearCoind L H D) (h : H) (g : G) : ψ (h * g) = h • ψ g :=
  ψ.map_mul_left' h g

end SMul

variable [SubmonoidClass S G]

section AddCommMonoid

variable [AddCommMonoid D] [DistribMulAction H D]

instance : Zero (SemilinearCoind L H D) :=
  ⟨⟨fun _ ↦ 0, fun h _ ↦ (smul_zero h).symm⟩⟩

instance : Add (SemilinearCoind L H D) :=
  ⟨fun ψ ψ' ↦ ⟨fun g ↦ ψ g + ψ' g, fun h g ↦ by rw [map_mul_left, map_mul_left, smul_add]⟩⟩

instance : SMul ℕ (SemilinearCoind L H D) :=
  ⟨fun n ψ ↦ ⟨fun g ↦ n • ψ g, fun h g ↦ by rw [map_mul_left, smul_comm]⟩⟩

@[simp]
theorem zero_apply (g : G) : (0 : SemilinearCoind L H D) g = 0 :=
  rfl

@[simp]
theorem add_apply (ψ ψ' : SemilinearCoind L H D) (g : G) : (ψ + ψ') g = ψ g + ψ' g :=
  rfl

instance : AddCommMonoid (SemilinearCoind L H D) :=
  DFunLike.coe_injective.addCommMonoid _ rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- The monoid `G` acts on the coinduced module by right translation. -/
instance : DistribMulAction G (SemilinearCoind L H D) where
  smul k ψ := ⟨fun g ↦ ψ (g * k), fun h g ↦ by rw [mul_assoc, map_mul_left]⟩
  one_smul ψ := ext fun g ↦ congrArg ψ (mul_one g)
  mul_smul k k' ψ := ext fun g ↦ congrArg ψ (mul_assoc g k k').symm
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

@[simp]
theorem monoid_smul_apply (k : G) (ψ : SemilinearCoind L H D) (g : G) :
    (k • ψ) g = ψ (g * k) :=
  rfl

/-- The submonoid `H` acts on the coinduced module through `G`, by right translation. -/
@[simp]
theorem submonoid_smul_apply (h : H) (ψ : SemilinearCoind L H D) (g : G) :
    (h • ψ) g = ψ (g * h) := by
  rw [setLike_smul_def H h ψ, monoid_smul_apply]

end AddCommMonoid

section AddCommGroup

variable [AddCommGroup D] [DistribMulAction H D]

instance : Neg (SemilinearCoind L H D) :=
  ⟨fun ψ ↦ ⟨fun g ↦ -ψ g, fun h g ↦ by rw [map_mul_left, smul_neg]⟩⟩

instance : Sub (SemilinearCoind L H D) :=
  ⟨fun ψ ψ' ↦ ⟨fun g ↦ ψ g - ψ' g, fun h g ↦ by rw [map_mul_left, map_mul_left, smul_sub]⟩⟩

instance : SMul ℤ (SemilinearCoind L H D) :=
  ⟨fun n ψ ↦ ⟨fun g ↦ n • ψ g, fun h g ↦ by rw [map_mul_left, smul_comm]⟩⟩

@[simp]
theorem neg_apply (ψ : SemilinearCoind L H D) (g : G) : (-ψ) g = -ψ g :=
  rfl

@[simp]
theorem sub_apply (ψ ψ' : SemilinearCoind L H D) (g : G) : (ψ - ψ') g = ψ g - ψ' g :=
  rfl

instance : AddCommGroup (SemilinearCoind L H D) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

end AddCommGroup

section Module

variable [Semiring L] [MulSemiringAction G L] [AddCommMonoid D] [Module L D]
  [DistribMulAction H D] [SMulDistribClass H L D]

/-- The twisted `L`-module structure `(a • ψ) g = (g • a) • ψ g`. -/
instance : SMul L (SemilinearCoind L H D) :=
  ⟨fun a ψ ↦ ⟨fun g ↦ (g • a) • ψ g, fun h g ↦ by
    rw [map_mul_left, mul_smul, smul_distrib_smul h (g • a) (ψ g), setLike_smul_def H h (g • a)]⟩⟩

@[simp]
theorem smul_apply (a : L) (ψ : SemilinearCoind L H D) (g : G) : (a • ψ) g = (g • a) • ψ g :=
  rfl

instance : Module L (SemilinearCoind L H D) where
  one_smul ψ := by ext; simp
  mul_smul a b ψ := by ext; simp [mul_smul]
  smul_zero a := by ext; simp
  smul_add a ψ ψ' := by ext; simp
  add_smul a b ψ := by ext; simp [add_smul]
  zero_smul ψ := by ext; simp

/-- The action of `G` on the coinduced module is semilinear. -/
instance : SMulDistribClass G L (SemilinearCoind L H D) where
  smul_distrib_smul k a ψ := by ext g; simp [mul_smul]

section Tower

variable {R : Type*} [SMul R L] [SMul R D] [IsScalarTower R L D] [SMulCommClass G R L]

variable (L) in
include L in
/-- The semilinear action of `H` on `D` commutes with scalars on which `G` acts trivially. -/
private theorem smul_comm_of_tower (h : H) (r : R) (x : D) : h • r • x = r • h • x := by
  rw [← smul_one_smul L r x, ← smul_one_smul L r (h • x), smul_distrib_smul h (r • (1 : L)) x,
    setLike_smul_def H h (r • (1 : L)), smul_comm (h : G) r (1 : L), smul_one]

/-- Scalars on which `G` acts trivially act pointwise on the coinduced module. -/
instance : SMul R (SemilinearCoind L H D) :=
  ⟨fun r ψ ↦ ⟨fun g ↦ r • ψ g, fun h g ↦ by rw [map_mul_left, smul_comm_of_tower L]⟩⟩

@[simp]
theorem smul_apply_of_tower (r : R) (ψ : SemilinearCoind L H D) (g : G) : (r • ψ) g = r • ψ g :=
  rfl

instance : IsScalarTower R L (SemilinearCoind L H D) where
  smul_assoc r a ψ := by ext g; simp [smul_apply_of_tower, smul_comm _ r a]

end Tower

instance {R : Type*} [Semiring R] [Module R L] [Module R D] [IsScalarTower R L D]
    [SMulCommClass G R L] : Module R (SemilinearCoind L H D) where
  one_smul ψ := by ext; simp [smul_apply_of_tower]
  mul_smul a b ψ := by ext; simp [smul_apply_of_tower, mul_smul]
  smul_zero a := by ext; simp [smul_apply_of_tower]
  smul_add a ψ ψ' := by ext; simp [smul_apply_of_tower]
  add_smul a b ψ := by ext; simp [smul_apply_of_tower, add_smul]
  zero_smul ψ := by ext; simp [smul_apply_of_tower]

variable (L H D) in
/-- **Evaluation at `1`**, an `H`-equivariant `L`-linear map from the coinduced module to `D`
(`TauCeti.SemilinearCoind.evalOne_smul`); it is the counit of coinduction. -/
def evalOne : SemilinearCoind L H D →ₗ[L] D where
  toFun ψ := ψ 1
  map_add' _ _ := rfl
  map_smul' a ψ := by simp

@[simp]
theorem evalOne_apply (ψ : SemilinearCoind L H D) : evalOne L H D ψ = ψ 1 :=
  (rfl)

theorem evalOne_smul (h : H) (ψ : SemilinearCoind L H D) :
    evalOne L H D (h • ψ) = h • evalOne L H D ψ := by
  rw [evalOne_apply, evalOne_apply, submonoid_smul_apply, one_mul, ← map_mul_left, mul_one]

section Lift

variable {E : Type*} [AddCommMonoid E] [Module L E] [DistribMulAction G E]
  [SMulDistribClass G L E]

/-- The **lift** of an `H`-equivariant `L`-linear map `f : E → D` from a semilinear `G`-module
`E` to the coinduced module: `x ↦ (g ↦ f (g • x))`. It is `G`-equivariant
(`TauCeti.SemilinearCoind.lift_smul`) and its composite with evaluation at `1` is `f`. -/
def lift (f : E →ₗ[L] D) (hf : ∀ (h : H) (x : E), f (h • x) = h • f x) :
    E →ₗ[L] SemilinearCoind L H D where
  toFun x := ⟨fun g ↦ f (g • x), fun h g ↦ by rw [mul_smul, ← hf, setLike_smul_def H h (g • x)]⟩
  map_add' x y := by ext; simp
  map_smul' a x := by ext; simp [smul_distrib_smul]

variable (f : E →ₗ[L] D) (hf : ∀ (h : H) (x : E), f (h • x) = h • f x)

@[simp]
theorem lift_apply_apply (x : E) (g : G) : lift f hf x g = f (g • x) :=
  (rfl)

/-- The lift of an `H`-equivariant map is `G`-equivariant. -/
theorem lift_smul (k : G) (x : E) : lift f hf (k • x) = k • lift f hf x := by
  ext g; simp [mul_smul]

/-- The lift of `f` followed by evaluation at `1` is `f`. -/
@[simp]
theorem evalOne_comp_lift : evalOne L H D ∘ₗ lift f hf = f := by
  ext x; simp

omit [SMulDistribClass G L E] in
/-- Evaluation at `1` after a `G`-equivariant map to the coinduced module is `H`-equivariant. -/
theorem evalOne_comp_map_smul {Φ : E →ₗ[L] SemilinearCoind L H D}
    (hΦ : ∀ (k : G) (x : E), Φ (k • x) = k • Φ x) (h : H) (x : E) :
    (evalOne L H D ∘ₗ Φ) (h • x) = h • (evalOne L H D ∘ₗ Φ) x := by
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← evalOne_smul]
  exact congrArg _ (hΦ h x)

/-- **Uniqueness of the lift**: a `G`-equivariant map to the coinduced module is the lift of its
composite with evaluation at `1`. -/
theorem lift_evalOne_comp {Φ : E →ₗ[L] SemilinearCoind L H D}
    (hΦ : ∀ (k : G) (x : E), Φ (k • x) = k • Φ x) :
    lift (evalOne L H D ∘ₗ Φ) (evalOne_comp_map_smul hΦ) = Φ := by
  ext x g; simp [hΦ]

end Lift

section Map

variable {D' : Type*} [AddCommMonoid D'] [Module L D'] [DistribMulAction H D']
  [SMulDistribClass H L D'] {σ : L →+* L} (hσ : ∀ (g : G) (a : L), g • σ a = σ (g • a))

/-- The `σ`-semilinear map of coinduced modules induced by an `H`-equivariant `σ`-semilinear map
`u : D → D'`, for a ring endomorphism `σ` of `L` commuting with the action of `G`:
`ψ ↦ u ∘ ψ`. -/
def map (u : D →ₛₗ[σ] D') (hu : ∀ (h : H) (x : D), u (h • x) = h • u x) :
    SemilinearCoind L H D →ₛₗ[σ] SemilinearCoind L H D' where
  toFun ψ := ⟨fun g ↦ u (ψ g), fun h g ↦ by rw [map_mul_left, hu]⟩
  map_add' ψ ψ' := by ext; simp
  map_smul' a ψ := by ext; simp [hσ]

variable (u : D →ₛₗ[σ] D') (hu : ∀ (h : H) (x : D), u (h • x) = h • u x)

@[simp]
theorem map_apply_apply (ψ : SemilinearCoind L H D) (g : G) : map hσ u hu ψ g = u (ψ g) :=
  (rfl)

/-- The induced map of coinduced modules is `G`-equivariant. -/
theorem map_monoid_smul (k : G) (ψ : SemilinearCoind L H D) :
    map hσ u hu (k • ψ) = k • map hσ u hu ψ := by
  ext; simp

/-- Coinduction preserves bijective maps. -/
theorem map_bijective (hb : Function.Bijective u) : Function.Bijective (map hσ u hu) := by
  let e := Equiv.ofBijective u hb
  have he (h : H) (y : D') : e.symm (h • y) = h • e.symm y :=
    e.symm_apply_eq.2 <| by
      rw [Equiv.ofBijective_apply, hu, Equiv.ofBijective_apply_symm_apply u hb]
  refine ⟨fun ψ ψ' hψ ↦ ext fun g ↦ hb.1 (congrArg (· g) hψ :), fun ψ' ↦ ?_⟩
  refine ⟨⟨fun g ↦ e.symm (ψ' g), fun h g ↦ by rw [map_mul_left, he]⟩, ext fun g ↦ ?_⟩
  exact e.apply_symm_apply (ψ' g)

/-- Coinduction sends the identity to the identity. -/
@[simp]
theorem map_id :
    map (H := H) (σ := RingHom.id L) (fun _ _ ↦ rfl) (LinearMap.id : D →ₗ[L] D)
      (fun _ _ ↦ rfl) = LinearMap.id := by
  ext; simp

/-- Coinduction is compatible with composition of semilinear maps. -/
theorem map_comp {D'' : Type*} [AddCommMonoid D''] [Module L D''] [DistribMulAction H D'']
    [SMulDistribClass H L D''] {σ' σ'' : L →+* L} [RingHomCompTriple σ σ' σ'']
    (hσ' : ∀ (g : G) (a : L), g • σ' a = σ' (g • a))
    (hσ'' : ∀ (g : G) (a : L), g • σ'' a = σ'' (g • a)) (u' : D' →ₛₗ[σ'] D'')
    (hu' : ∀ (h : H) (x : D'), u' (h • x) = h • u' x) :
    map hσ'' (u'.comp u) (fun h x ↦ by rw [LinearMap.comp_apply, hu, hu', LinearMap.comp_apply]) =
      (map hσ' u' hu').comp (map hσ u hu) := by
  ext; simp

end Map

end Module

end SemilinearCoind

end TauCeti
