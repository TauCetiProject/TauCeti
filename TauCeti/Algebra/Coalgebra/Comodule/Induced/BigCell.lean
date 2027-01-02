/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.GroupLike
public import TauCeti.Algebra.Coalgebra.Subcomodule.Cyclic
import TauCeti.Algebra.Coalgebra.Basic
import TauCeti.Algebra.Coalgebra.Subcomodule.Corestrict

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
`Ind_{B⁻}^G χ` have dimension at most one, and that evaluation at the identity is injective on
them. When the induced module is nonzero they form a line, its highest weight line; this, and the
simple socle of a nonzero induced module, are in
`TauCeti.Algebra.AlgebraicGroup.Representation.InducedSocle`.

Dominance can be checked on one pair of points: if `x` and `y` are linear maps out of `D` and `E`
into an algebra whose convolution product `(x ∘ f) * (y ∘ g)` is injective, then `(f ⊗ g) ∘ Δ` is
injective (`LinearMap.injective_map_comp_comul_of_injective_convMul`, in
`TauCeti.Algebra.Coalgebra.Convolution`). For the big cell the points `x` and `y` are the two
factors of the universal point of the big cell.

## Main declarations

* `GroupLike.map_comul_eq_counit_smul_tmul_of_mem_leftWeightSubcomodule`:
  `F(b u) = F(1) χ(b) ψ(u)`.
* `GroupLike.mem_leftWeightSubcomodule_of_map_comul_eq_tmul`: when `(f ⊗ g) ∘ Δ` is injective, a
  function whose restriction to `B × U` is `χ(b) e(u)` lies in the induced comodule.
* `GroupLike.counit_smul_eq_counit_smul_of_mem_leftWeightSubcomodule` and
  `GroupLike.eq_zero_of_mem_leftWeightSubcomodule_of_counit_eq_zero`: when `(f ⊗ g) ∘ Δ` is
  injective, two functions of weights `χ` and `ψ` are proportional, and one vanishing at the
  identity is zero.
* `GroupLike.apply_eq_apply_of_mem_leftWeightSubcomodule_of_ne_zero`: over a field, when
  `(f ⊗ g) ∘ Δ` is injective and a nonzero function of weights `χ` and `ψ` exists, the two
  weights agree on a common subgroup. This is the highest weight of the induced module.
* `GroupLike.injective_counit_comp_subtype_fixedSubcomodule_leftWeightSubcomodule` and
  `GroupLike.finrank_fixedSubcomodule_leftWeightSubcomodule_le_one`: over a field, when
  `(f ⊗ g) ∘ Δ` is injective and `E` is a bialgebra, evaluation at the identity is injective on
  the `U`-fixed vectors of the induced module, which therefore have dimension at most one.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., II.1.9 and II.2.2.
-/

public section

open scoped TensorProduct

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

/-- **Extending a semi-invariant function from the big cell.** Let `(f ⊗ g) ∘ Δ` be injective and
`D` flat over `R`. If the restriction of a function `c` on `G` to the image of `B × U → G` is
`c(b u) = χ(b) e(u)` for some `e`, then `c(b g) = χ(b) c(g)` on all of `G`. In terms of coalgebras,
`(f ⊗ g) (Δ c) = χ ⊗ e` implies `∑ f c₁ ⊗ c₂ = χ ⊗ c`. -/
theorem mem_leftWeightSubcomodule_of_map_comul_eq_tmul [Module.Flat R D]
    (hfg : Function.Injective
      (TensorProduct.map (f : C →ₗ[R] D) (g : C →ₗ[R] E) ∘ₗ Coalgebra.comul))
    {c : C} {e : E}
    (hc : TensorProduct.map (f : C →ₗ[R] D) (g : C →ₗ[R] E) (Coalgebra.comul c) =
      (χ : D) ⊗ₜ[R] e) : c ∈ χ.leftWeightSubcomodule f := by
  -- Both sides agree on `B × B × U`, by coassociativity.
  have h := Comodule.lTensor_map_comp_comul_rTensor_coact (M := C) (f : C →ₗ[R] D)
    (f : C →ₗ[R] D) (g : C →ₗ[R] E) c
  rw [Comodule.instSelf_coact, CoalgHomClass.map_comp_comul, LinearMap.rTensor_comp_apply,
    ← LinearMap.comp_apply (g := (g : C →ₗ[R] E).lTensor C), LinearMap.rTensor_comp_lTensor,
    hc] at h
  rw [mem_leftWeightSubcomodule]
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := D) _ hfg
  rw [h]
  simp [χ.isGroupLikeElem_val.comul_eq_tmul_self, hc]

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
    simpa using Coalgebra.apply_eq_counit_smul_of_lTensor_comul_eq_tmul hcψ
  rw [← map_smul, ← map_smul, ← apply_eq_counit_smul_of_mem_leftWeightSubcomodule hc, ← hg]
  exact DFunLike.congr_fun hrs c

private theorem lTensor_comul_of_lTensor_coact {v : χ.leftWeightSubcomodule f}
    (hv : (g : C →ₗ[R] E).lTensor _ (Comodule.coact v) = v ⊗ₜ[R] (ψ : E)) :
    (g : C →ₗ[R] E).lTensor C (Coalgebra.comul (v : C)) = (v : C) ⊗ₜ[R] (ψ : E) := by
  simpa only [Subcomodule.subtype_apply, Comodule.instSelf_coact] using
    (χ.leftWeightSubcomodule f).subtype.lTensor_coact_apply_eq_tmul hv

variable {V : Type*} [AddCommMonoid V] [Module R V] [Comodule R C V] {v : V}

/-- The image of a vector of right weight `ψ` restricts to a scalar multiple of `χ ⊗ ψ`. -/
theorem map_comul_hom_apply_leftWeightSubcomodule
    (hv : (g : C →ₗ[R] E).lTensor V (Comodule.coact v) = v ⊗ₜ[R] (ψ : E))
    (F : Comodule.Hom R C V (χ.leftWeightSubcomodule f)) :
    TensorProduct.map (f : C →ₗ[R] D) (g : C →ₗ[R] E) (Coalgebra.comul (F v : C)) =
      Coalgebra.counit (R := R) (F v : C) • ((χ : D) ⊗ₜ[R] (ψ : E)) :=
  map_comul_eq_counit_smul_tmul_of_mem_leftWeightSubcomodule (F v).property
    (lTensor_comul_of_lTensor_coact (F.lTensor_coact_apply_eq_tmul hv))

/-- With dense big cell, the counit on the image of a weight generator determines a morphism
to the induced comodule. -/
theorem injective_counit_apply_leftWeightSubcomodule
    (hfg : Function.Injective
      (TensorProduct.map (f : C →ₗ[R] D) (g : C →ₗ[R] E) ∘ₗ Coalgebra.comul))
    (hv : (g : C →ₗ[R] E).lTensor V (Comodule.coact v) = v ⊗ₜ[R] (ψ : E))
    (hgen : ∀ N : Subcomodule R C V, v ∈ N → N = ⊤) :
    Function.Injective (fun F : Comodule.Hom R C V (χ.leftWeightSubcomodule f) ↦
      Coalgebra.counit (R := R) (F v : C)) := by
  intro F G h
  dsimp only at h
  apply Subcomodule.injective_apply_of_forall_eq_top hgen
  apply Subtype.ext
  apply hfg
  rw [LinearMap.comp_apply, LinearMap.comp_apply, map_comul_hom_apply_leftWeightSubcomodule hv F,
    map_comul_hom_apply_leftWeightSubcomodule hv G, h]

end Ring

section Field

variable {k : Type u} {C : Type v} {D : Type w} {E : Type x} {K : Type*}
variable [Field k]
variable [AddCommGroup C] [Module k C] [Coalgebra k C]
variable [AddCommMonoid D] [Module k D] [Coalgebra k D]
variable [AddCommMonoid E] [Module k E] [Coalgebra k E]
variable [AddCommMonoid K] [Module k K] [Coalgebra k K]
variable {χ : GroupLike k D} {ψ : GroupLike k E} {f : C →ₗc[k] D} {g : C →ₗc[k] E}

/-- When the big cell is dense, any nonzero function of weights `χ` and `ψ` spans all
functions of these weights. -/
theorem exists_smul_eq_of_mem_leftWeightSubcomodule_of_ne_zero
    (hfg : Function.Injective
      (TensorProduct.map (f : C →ₗ[k] D) (g : C →ₗ[k] E) ∘ₗ Coalgebra.comul))
    {v w : C} (hv : v ∈ χ.leftWeightSubcomodule f)
    (hvψ : (g : C →ₗ[k] E).lTensor C (Coalgebra.comul v) = v ⊗ₜ[k] (ψ : E))
    (hw : w ∈ χ.leftWeightSubcomodule f)
    (hwψ : (g : C →ₗ[k] E).lTensor C (Coalgebra.comul w) = w ⊗ₜ[k] (ψ : E))
    (hw₀ : w ≠ 0) : ∃ a : k, a • w = v := by
  have hε : Coalgebra.counit (R := k) w ≠ 0 := fun h ↦
    hw₀ (eq_zero_of_mem_leftWeightSubcomodule_of_counit_eq_zero hfg hw hwψ h)
  have h := counit_smul_eq_counit_smul_of_mem_leftWeightSubcomodule hfg hv hvψ hw hwψ
  refine ⟨(Coalgebra.counit (R := k) w)⁻¹ * Coalgebra.counit (R := k) v, ?_⟩
  rw [← smul_smul, ← h, inv_smul_smul₀ hε]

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

variable (hfg : Function.Injective
    (TensorProduct.map (f : C →ₗ[k] D) (g : C →ₗ[k] E) ∘ₗ Coalgebra.comul))
  (hex : ∀ W : Subcomodule k C (χ.leftWeightSubcomodule f), W ≠ ⊥ →
    ∃ w ∈ W, w ≠ 0 ∧ (g : C →ₗ[k] E).lTensor _ (Comodule.coact w) = w ⊗ₜ[k] (ψ : E))

include hfg hex

/-- If every nonzero subcomodule contains a nonzero vector of right weight `ψ`, any such
vector generates the simple socle. This abstracts the fixed-vector argument of
`TauCeti.Algebra.AlgebraicGroup.Representation.InducedSocle`. -/
theorem isLeast_cyclic_leftWeightSubcomodule {v : χ.leftWeightSubcomodule f}
    (hv : (g : C →ₗ[k] E).lTensor C (Coalgebra.comul (v : C)) = (v : C) ⊗ₜ[k] (ψ : E))
    (hv₀ : v ≠ 0) :
    IsLeast {W : Subcomodule k C (χ.leftWeightSubcomodule f) | W ≠ ⊥}
      (Subcomodule.cyclic k C v) := by
  refine ⟨Subcomodule.ne_bot_iff.mpr ⟨_, Subcomodule.self_mem_cyclic _, hv₀⟩,
    fun W hW ↦ Subcomodule.cyclic_le_iff.mpr ?_⟩
  obtain ⟨w, hwW, hw, hwψ⟩ := hex W hW
  obtain ⟨a, ha⟩ := exists_smul_eq_of_mem_leftWeightSubcomodule_of_ne_zero
    hfg v.property hv w.property
    (lTensor_comul_of_lTensor_coact hwψ)
    (fun h ↦ hw (Subtype.ext h))
  exact (show a • w = v from Subtype.ext ha) ▸ W.toSubmodule.smul_mem a hwW

/-- If every nonzero subcomodule contains a nonzero vector of right weight `ψ`, a nonzero
morphism from a comodule generated by such a vector has image the simple socle. -/
theorem isLeast_range_leftWeightSubcomodule {V : Type*} [AddCommGroup V] [Module k V]
    [Comodule k C V] {v : V}
    (hv : (g : C →ₗ[k] E).lTensor V (Comodule.coact v) = v ⊗ₜ[k] (ψ : E))
    (hgen : Subcomodule.cyclic k C v = ⊤)
    {F : Comodule.Hom k C V (χ.leftWeightSubcomodule f)} (hF : F ≠ 0) :
    IsLeast {W : Subcomodule k C (χ.leftWeightSubcomodule f) | W ≠ ⊥} F.range := by
  rw [Subcomodule.range_eq_cyclic_of_cyclic_eq_top F hgen]
  refine isLeast_cyclic_leftWeightSubcomodule hfg hex
    (lTensor_comul_of_lTensor_coact (F.lTensor_coact_apply_eq_tmul hv)) ?_
  exact fun h ↦ hF (Subcomodule.injective_apply_of_forall_eq_top
    (Subcomodule.cyclic_eq_top_iff.mp hgen) h)

end Field

section Fixed

variable {k : Type u} {C : Type v} {D : Type w} {E : Type x} [Field k]
variable [AddCommGroup C] [Module k C] [Coalgebra k C]
variable [AddCommMonoid D] [Module k D] [Coalgebra k D]
variable [Semiring E] [Bialgebra k E]
variable {χ : GroupLike k D} {f : C →ₗc[k] D} {g : C →ₗc[k] E}
variable (hfg : Function.Injective
  (TensorProduct.map (f : C →ₗ[k] D) (g : C →ₗ[k] E) ∘ₗ Coalgebra.comul))
include hfg

/-- **Evaluation at the identity is injective on the fixed vectors of the induced module.** Let
`B = Spec D` and `U = Spec E` be group schemes over a field mapping to `G = Spec C` through `f` and
`g`, with `B × U → G` dominant: `(f ⊗ g) ∘ Δ` is injective. A `U`-fixed vector of the module
`Ind_B^G χ` induced from a character `χ` of `B` is determined by its value at the identity, the
counit of `C`. -/
theorem injective_counit_comp_subtype_fixedSubcomodule_leftWeightSubcomodule :
    letI : Comodule k E (χ.leftWeightSubcomodule f) := Comodule.Corestrict g
    Function.Injective (Coalgebra.counit ∘ₗ SMulMemClass.subtype (χ.leftWeightSubcomodule f) ∘ₗ
      SMulMemClass.subtype (Comodule.fixedSubcomodule k E (χ.leftWeightSubcomodule f))) := by
  let _ : Comodule k E (χ.leftWeightSubcomodule f) := Comodule.Corestrict g
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro n hn
  have hfix : (g : C →ₗ[k] E).lTensor C (Coalgebra.comul ((n : χ.leftWeightSubcomodule f) : C)) =
      ((n : χ.leftWeightSubcomodule f) : C) ⊗ₜ[k] ((1 : GroupLike k E) : E) := by
    rw [val_one]
    exact (χ.leftWeightSubcomodule f).map_id_coact_coe_eq_tmul_one g
      (Comodule.mem_fixedSubcomodule.mp n.property)
  exact Subtype.ext (Subtype.ext
    (eq_zero_of_mem_leftWeightSubcomodule_of_counit_eq_zero hfg n.val.property hfix hn))

/-- **The fixed vectors of the induced module form at most a line.** Let `B = Spec D` and
`U = Spec E` be group schemes over a field mapping to `G = Spec C` through `f` and `g`, with
`B × U → G` dominant: `(f ⊗ g) ∘ Δ` is injective. The `U`-fixed vectors of the module
`Ind_B^G χ` induced from a character `χ` of `B` have dimension at most one. -/
theorem finrank_fixedSubcomodule_leftWeightSubcomodule_le_one :
    letI : Comodule k E (χ.leftWeightSubcomodule f) := Comodule.Corestrict g
    Module.finrank k (Comodule.fixedSubcomodule k E (χ.leftWeightSubcomodule f)) ≤ 1 := by
  simpa using LinearMap.finrank_le_finrank_of_injective
    (injective_counit_comp_subtype_fixedSubcomodule_leftWeightSubcomodule hfg)

end Fixed

end GroupLike
