/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.Convolution
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.GroupLike

/-!
# Functions of prescribed weight on both sides, and the big cell

Let `f : C →ₗc[R] D` and `g : C →ₗc[R] E` be morphisms of coalgebras over a commutative ring `R`,
with `C` flat, and let `χ` and `ψ` be group-like elements of `D` and `E`. For an affine group
scheme `G = Spec C` with closed subgroup schemes `B = Spec D` and `U = Spec E`, with `f` and `g`
the restrictions of functions, this file studies the functions `F` on `G` with

```text
F(b g) = χ(b) F(g),        F(g u) = F(g) ψ(u).
```

The first condition says that `F` lies in the comodule induced from `χ`
(`GroupLike.leftWeightSubcomodule`); the second that `F` is a vector of weight `ψ` for the
restriction to `U` of the action of `G` by right translation.

Such a function satisfies `F(b u) = χ(b) F(1) ψ(u)`, so its restriction to the image of
`B × U → G` is determined by its value `F(1)` at the identity, the counit of `C`. In terms of
coalgebras, `(f ⊗ g) (Δ F) = ε(F) • (χ ⊗ ψ)`. When the product map `B × U → G` is dominant, in the
sense that `(f ⊗ g) ∘ Δ` is injective, the function `F` itself is determined by `F(1)`: the counit
is injective on the functions of weights `χ` and `ψ`.

For a split reductive group `G` with opposite Borel subgroups `B⁻` and `B⁺` and `U⁺` the unipotent
radical of `B⁺`, the product `B⁻ × U⁺ → G` is an open immersion onto the big cell, which is dense.
The statements of this file then say that the `U⁺`-fixed vectors of the induced module
`Ind_{B⁻}^G χ` form at most a line, on which evaluation at the identity is injective: this is the
highest weight line of the induced module. It is the input to the simple socle of induced modules
in `TauCeti.Algebra.AlgebraicGroup.Representation.InducedSocle`.

Dominance can be checked on one pair of points: if `x` and `y` are linear maps out of `D` and `E`
into an algebra whose convolution product `(x ∘ f) * (y ∘ g)` is injective, then `(f ⊗ g) ∘ Δ` is
injective (`TauCeti.Coalgebra.injective_map_comp_comul_of_injective_convMul`). For the big cell
the points `x` and `y` are the two factors of the universal point of the big cell.

## Main declarations

* `GroupLike.map_comul_eq_counit_smul_tmul_of_mem_leftWeightSubcomodule`:
  `F(b u) = F(1) χ(b) ψ(u)`.
* `GroupLike.counit_smul_eq_counit_smul_of_mem_leftWeightSubcomodule` and
  `GroupLike.eq_zero_of_mem_leftWeightSubcomodule_of_counit_eq_zero`: when `(f ⊗ g) ∘ Δ` is
  injective, two functions of weights `χ` and `ψ` are proportional, and one vanishing at the
  identity is zero.
* `GroupLike.apply_eq_apply_of_mem_leftWeightSubcomodule_of_ne_zero`: over a field, when
  `(f ⊗ g) ∘ Δ` is injective and a nonzero function of weights `χ` and `ψ` exists, the two
  weights agree on a common subgroup. This is the highest weight of the induced module.
* `TauCeti.Coalgebra.injective_map_comp_comul_of_injective_convMul`: the criterion for dominance
  by a pair of points.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., II.1.9 and II.2.2.
-/

public section

open scoped TensorProduct
open WithConv

universe u v w x

namespace GroupLike

open TauCeti

section Ring

variable {R : Type u} {C : Type v} {D : Type w} {E : Type x}
variable [CommRing R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
variable [AddCommMonoid D] [Module R D] [Coalgebra R D]
variable [AddCommMonoid E] [Module R E] [Coalgebra R E]
variable {χ : GroupLike R D} {ψ : GroupLike R E} {f : C →ₗc[R] D} {g : C →ₗc[R] E}

/-- **The restriction to the big cell of a function of weights `χ` and `ψ`.** A function `F` on
`G` with `F(b g) = χ(b) F(g)` and `F(g u) = F(g) ψ(u)` satisfies `F(b u) = F(1) χ(b) ψ(u)`: in
terms of coalgebras, `(f ⊗ g) (Δ c) = ε(c) • (χ ⊗ ψ)`. -/
theorem map_comul_eq_counit_smul_tmul_of_mem_leftWeightSubcomodule {c : C}
    (hc : c ∈ χ.leftWeightSubcomodule f)
    (hcψ : (g : C →ₗ[R] E).lTensor C (Coalgebra.comul c) = c ⊗ₜ[R] (ψ : E)) :
    TensorProduct.map (f : C →ₗ[R] D) (g : C →ₗ[R] E) (Coalgebra.comul c) =
      Coalgebra.counit (R := R) c • ((χ : D) ⊗ₜ[R] (ψ : E)) := by
  rw [← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hcψ, LinearMap.rTensor_tmul,
    CoalgHom.coe_linearMapOfClass, apply_eq_counit_smul_of_mem_leftWeightSubcomodule hc,
    TensorProduct.smul_tmul']

/-- **Functions of weights `χ` and `ψ` are proportional when the big cell is dense.** If
`(f ⊗ g) ∘ Δ` is injective, two functions `c` and `c'` on `G` with `F(b g) = χ(b) F(g)` and
`F(g u) = F(g) ψ(u)` satisfy `c'(1) c = c(1) c'`. -/
theorem counit_smul_eq_counit_smul_of_mem_leftWeightSubcomodule
    (hfg : Function.Injective
      (TensorProduct.map (f : C →ₗ[R] D) (g : C →ₗ[R] E) ∘ₗ Coalgebra.comul))
    {c c' : C} (hc : c ∈ χ.leftWeightSubcomodule f)
    (hcψ : (g : C →ₗ[R] E).lTensor C (Coalgebra.comul c) = c ⊗ₜ[R] (ψ : E))
    (hc' : c' ∈ χ.leftWeightSubcomodule f)
    (hcψ' : (g : C →ₗ[R] E).lTensor C (Coalgebra.comul c') = c' ⊗ₜ[R] (ψ : E)) :
    Coalgebra.counit (R := R) c' • c = Coalgebra.counit (R := R) c • c' := by
  apply hfg
  rw [map_smul, map_smul, LinearMap.comp_apply, LinearMap.comp_apply,
    map_comul_eq_counit_smul_tmul_of_mem_leftWeightSubcomodule hc hcψ,
    map_comul_eq_counit_smul_tmul_of_mem_leftWeightSubcomodule hc' hcψ', smul_comm]

/-- **A function of weights `χ` and `ψ` vanishing at the identity is zero when the big cell is
dense.** If `(f ⊗ g) ∘ Δ` is injective, a function `c` on `G` with `F(b g) = χ(b) F(g)` and
`F(g u) = F(g) ψ(u)` and with `c(1) = 0` is zero. -/
theorem eq_zero_of_mem_leftWeightSubcomodule_of_counit_eq_zero
    (hfg : Function.Injective
      (TensorProduct.map (f : C →ₗ[R] D) (g : C →ₗ[R] E) ∘ₗ Coalgebra.comul))
    {c : C} (hc : c ∈ χ.leftWeightSubcomodule f)
    (hcψ : (g : C →ₗ[R] E).lTensor C (Coalgebra.comul c) = c ⊗ₜ[R] (ψ : E))
    (h : Coalgebra.counit (R := R) c = 0) : c = 0 := by
  apply hfg
  rw [LinearMap.comp_apply, map_comul_eq_counit_smul_tmul_of_mem_leftWeightSubcomodule hc hcψ, h,
    zero_smul, map_zero]

/-- **The two weights agree on a common subgroup, up to the value at the identity.** Let
`r : D →ₗc[R] K` and `s : E →ₗc[R] K` be coalgebra morphisms with `r ∘ f = s ∘ g`, the
restrictions of functions to a subgroup `T` of both `B` and `U`. A function `c` on `G` with
`F(b g) = χ(b) F(g)` and `F(g u) = F(g) ψ(u)` satisfies `c(1) χ(t) = c(1) ψ(t)` on `T`. -/
theorem counit_smul_apply_eq_counit_smul_apply_of_mem_leftWeightSubcomodule {K : Type*}
    [AddCommMonoid K] [Module R K] [Coalgebra R K] {r : D →ₗc[R] K} {s : E →ₗc[R] K}
    (hrs : r.comp f = s.comp g) {c : C} (hc : c ∈ χ.leftWeightSubcomodule f)
    (hcψ : (g : C →ₗ[R] E).lTensor C (Coalgebra.comul c) = c ⊗ₜ[R] (ψ : E)) :
    Coalgebra.counit (R := R) c • r (χ : D) = Coalgebra.counit (R := R) c • s (ψ : E) := by
  -- Both sides compute the restriction of `c` to `T`.
  have hg : g c = Coalgebra.counit (R := R) c • (ψ : E) := by
    have h := congrArg (fun t ↦ TensorProduct.lid R E
      ((Coalgebra.counit (R := R) (A := C)).rTensor E t)) hcψ
    rw [← LinearMap.comp_apply (LinearMap.rTensor E _), LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor, LinearMap.comp_apply, Coalgebra.rTensor_counit_comul,
      LinearMap.lTensor_tmul, LinearMap.rTensor_tmul] at h
    simpa using h
  rw [← map_smul, ← map_smul, ← apply_eq_counit_smul_of_mem_leftWeightSubcomodule hc, ← hg]
  exact DFunLike.congr_fun hrs c

end Ring

section Field

variable {k : Type u} {C : Type v} {D : Type w} {E : Type x} {K : Type*}
variable [Field k]
variable [AddCommGroup C] [Module k C] [Coalgebra k C]
variable [AddCommMonoid D] [Module k D] [Coalgebra k D]
variable [AddCommMonoid E] [Module k E] [Coalgebra k E]
variable [AddCommMonoid K] [Module k K] [Coalgebra k K]
variable {χ : GroupLike k D} {ψ : GroupLike k E} {f : C →ₗc[k] D} {g : C →ₗc[k] E}

/-- **The highest weight of an induced module.** Over a field, let `(f ⊗ g) ∘ Δ` be injective,
and let `r : D →ₗc[k] K` and `s : E →ₗc[k] K` be coalgebra morphisms with `r ∘ f = s ∘ g`, the
restrictions of functions to a subgroup `T` of both `B` and `U`. If a nonzero function on `G`
satisfies `F(b g) = χ(b) F(g)` and `F(g u) = F(g) ψ(u)`, then `χ` and `ψ` agree on `T`.

For opposite Borel subgroups `B = B⁻` and `U = B⁺` with common maximal torus `T`, a vector of the
induced module `Ind_{B⁻}^G χ` on which `B⁺` acts through a character `ψ` has weight `χ` for `T`:
the highest weight of the induced module is `χ`. -/
theorem apply_eq_apply_of_mem_leftWeightSubcomodule_of_ne_zero
    (hfg : Function.Injective
      (TensorProduct.map (f : C →ₗ[k] D) (g : C →ₗ[k] E) ∘ₗ Coalgebra.comul))
    {r : D →ₗc[k] K} {s : E →ₗc[k] K} (hrs : r.comp f = s.comp g) {c : C}
    (hc : c ∈ χ.leftWeightSubcomodule f)
    (hcψ : (g : C →ₗ[k] E).lTensor C (Coalgebra.comul c) = c ⊗ₜ[k] (ψ : E)) (hc₀ : c ≠ 0) :
    r (χ : D) = s (ψ : E) :=
  MulAction.injective₀
    (fun h ↦ hc₀ (eq_zero_of_mem_leftWeightSubcomodule_of_counit_eq_zero hfg hc hcψ h))
    (counit_smul_apply_eq_counit_smul_apply_of_mem_leftWeightSubcomodule hrs hc hcψ)

end Field

end GroupLike

namespace TauCeti.Coalgebra

variable {R : Type u} {C : Type v} {D : Type w} {E : Type x} {A : Type*}
variable [CommSemiring R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [AddCommMonoid D] [Module R D] [AddCommMonoid E] [Module R E]
variable [Semiring A] [Algebra R A]

/-- **Dominance of a product map, tested on a pair of points.** Let `f : C →ₗ[R] D` and
`g : C →ₗ[R] E` be linear maps out of a coalgebra, and `x : D →ₗ[R] A` and `y : E →ₗ[R] A` linear
maps into an algebra. If the convolution product `(x ∘ f) * (y ∘ g)` is injective, then so is
`(f ⊗ g) ∘ Δ`.

For the restrictions `f` and `g` of functions on an affine group scheme `G` to closed subgroup
schemes `B` and `U`, and points `x` of `B` and `y` of `U` with values in `A`, the convolution
product is the point `x y` of `G`; it is injective, for instance, when `x y` is the generic point
of a dense open subscheme of an integral `G`. -/
theorem injective_map_comp_comul_of_injective_convMul (f : C →ₗ[R] D) (g : C →ₗ[R] E)
    (x : D →ₗ[R] A) (y : E →ₗ[R] A)
    (h : Function.Injective (toConv (x ∘ₗ f) * toConv (y ∘ₗ g) : WithConv (C →ₗ[R] A))) :
    Function.Injective (TensorProduct.map f g ∘ₗ Coalgebra.comul (R := R) (A := C)) := by
  have hcomp : (toConv (x ∘ₗ f) * toConv (y ∘ₗ g) : WithConv (C →ₗ[R] A)).ofConv =
      (LinearMap.mul' R A ∘ₗ TensorProduct.map x y) ∘ₗ
        (TensorProduct.map f g ∘ₗ Coalgebra.comul) := by
    rw [LinearMap.convMul_def, ofConv_toConv, ofConv_toConv, ofConv_toConv,
      TensorProduct.map_comp, LinearMap.comp_assoc, LinearMap.comp_assoc]
  refine Function.Injective.of_comp (f := LinearMap.mul' R A ∘ₗ TensorProduct.map x y) ?_
  rw [← LinearMap.coe_comp, ← hcomp]
  exact h

end TauCeti.Coalgebra
