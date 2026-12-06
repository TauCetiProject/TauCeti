/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Hypercube.Hom
public import TauCeti.LinearAlgebra.Pi.TensorProduct
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.Finset.Sum

/-!
# Tensor products of hypercubes of chain complexes

Let `(C, D)` be a hypercube of chain complexes in the directions `ι` and `(C', D')` one in the
directions `ι'`. Their tensor product is the hypercube in the directions `ι ⊕ ι'` whose module at
the vertex `U`, a finite subset of `ι ⊕ ι'`, is `C U_L ⊗ C' U_R`, where `U_L = U.toLeft` and
`U_R = U.toRight` are the parts of `U` in `ι` and in `ι'`. Its arrows are those of `D` tensored
with the identity, in the directions of `ι`, and those of `D'` tensored with a sign operator, in the
directions of `ι'`:

`D⊗_{U,V} = D_{U_L,V_L} ⊗ δ_{U_R,V_R} + (δ_{U_L,V_L} ∘ σ_{U_L}) ⊗ D'_{U_R,V_R}`,

where `δ` is the identity between equal vertices and zero otherwise
(`TauCeti.ChainHypercube.arrow_tensor`). So the tensor product has no arrow moving in both
factors at once (`TauCeti.ChainHypercube.arrow_tensor_eq_zero_of_ne_of_ne`). The *sign operator*
`σ` is a family of endomorphisms `σ_S` of the modules `C S` anticommuting with the arrows,
`σ_T ∘ D_{S,T} + D_{S,T} ∘ σ_S = 0`. For a hypercube of graded modules whose arrows have odd
degree, `σ` is the Koszul sign `(-1)^{deg}`; over a ring of characteristic two, where signs play no
role, `σ` is the identity (`TauCeti.ChainHypercube.id_comp_arrow_add_arrow_comp_id`). The relation
`∑_W D⊗_{W,V} ∘ D⊗_{U,W} = 0` needs only this anticommutation, not `σ² = 1`.

Through the identification of the product over the vertices `U` of the modules `C U_L ⊗ C' U_R`
with the tensor product `(Π S, C S) ⊗ (Π S', C' S')` of the total spaces
(`TauCeti.ChainHypercube.totalTensorEquiv`), the total differential of the tensor product is
`D ⊗ 1 + σ ⊗ D'` (`TauCeti.ChainHypercube.totalTensorEquiv_symm_comp_total_tensor`): the total
complex of the tensor product of two hypercubes is the tensor product of their total complexes.
Surgery hypercubes of link Floer theory are combined this way: the connected sum formula of Zemke
starts from the tensor product of the surgery hypercubes of two links and then applies a merge map
in the directions of the two components being joined.

Maps of hypercubes `F` and `G` whose components commute with the sign operators tensor to a map
of the tensor products with components `F_{U_L,V_L} ⊗ G_{U_R,V_R}` and total map `F ⊗ G`
(`TauCeti.ChainHypercube.Hom.tensor`); this is compatible with identities and composition. A
homotopy `K` from `F₁` to `F₂` whose components anticommute with the sign operators tensors with
`G` to a homotopy from `F₁ ⊗ G` to `F₂ ⊗ G` (`TauCeti.ChainHypercube.Hom.Homotopy.tensorHom`).

## Main definitions

* `TauCeti.ChainHypercube.totalTensorEquiv`: the identification of the product of the modules
  `C U_L ⊗ C' U_R` with the tensor product of the total spaces.
* `TauCeti.ChainHypercube.tensor`: the tensor product of two hypercubes, for a sign operator on the
  first one.
* `TauCeti.ChainHypercube.Hom.tensor`: the tensor product of two maps of hypercubes.
* `TauCeti.ChainHypercube.Hom.Homotopy.tensorHom`: the tensor product of a homotopy with a map.

## Main results

* `TauCeti.ChainHypercube.arrow_tensor`: the arrows of the tensor product.
* `TauCeti.ChainHypercube.totalTensorEquiv_symm_comp_total_tensor`: its total complex is the
  tensor product of the total complexes.
* `TauCeti.ChainHypercube.Hom.tensor_id`, `TauCeti.ChainHypercube.Hom.tensor_comp`: the tensor
  product of maps is functorial.

## References

* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  arXiv:1011.1317 (hypercubes of chain complexes).
* I. Zemke, *Bordered manifolds with torus boundary and the link surgery formula*,
  arXiv:2109.11520 (tensor products of link surgery hypercubes and the connected sum formula).
-/

public section

open Finset TensorProduct

namespace TauCeti.ChainHypercube

variable {R : Type*} [CommSemiring R] {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-! ### Sign operators -/

section Sign

variable {C : Finset ι → Type*} [∀ S, AddCommMonoid (C S)] [∀ S, Module R (C S)]
  (H : ChainHypercube R C) {σ : ∀ S, Module.End R (C S)}

/-- **The sign operator anticommutes with the total differential**: if `σ_T ∘ D_{S,T}` and
`D_{S,T} ∘ σ_S` cancel for all vertices, then `σ ∘ D + D ∘ σ = 0` on the total space. -/
theorem piMap_comp_total_add_total_comp_piMap
    (hσ : ∀ S T, σ T ∘ₗ H.arrow S T + H.arrow S T ∘ₗ σ S = 0) :
    LinearMap.piMap σ ∘ₗ H.total + H.total ∘ₗ LinearMap.piMap σ = 0 := by
  refine LinearMap.ext fun x ↦ funext fun T ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.coe_piMap, Pi.map_apply,
    total_apply, map_sum, Pi.add_apply, ← Finset.sum_add_distrib, LinearMap.zero_apply,
    Pi.zero_apply]
  exact Finset.sum_eq_zero fun S _ ↦ LinearMap.congr_fun (hσ S T) (x S)

/-- **Over a semiring of characteristic two the identity is a sign operator**: every arrow
anticommutes with the identity, since `D + D = 0`. -/
theorem id_comp_arrow_add_arrow_comp_id [CharP R 2] (S T : Finset ι) :
    LinearMap.id ∘ₗ H.arrow S T + H.arrow S T ∘ₗ LinearMap.id = 0 := by
  ext x
  simp [← two_smul R, CharTwo.two_eq_zero]

end Sign

/-! ### The tensor product of two hypercubes -/

variable [DecidableEq ι] [DecidableEq ι']

variable {C : Finset ι → Type*} [∀ S, AddCommMonoid (C S)] [∀ S, Module R (C S)]
  {C' : Finset ι' → Type*} [∀ S, AddCommMonoid (C' S)] [∀ S, Module R (C' S)]

variable (R C C') in
/-- The identification of the tensor product `(Π S, C S) ⊗ (Π S', C' S')` of the total spaces of
two hypercubes with the product over the vertices `U` of the cube of `ι ⊕ ι'` of the modules
`C U.toLeft ⊗ C' U.toRight`, sending `x ⊗ y` to `(x U.toLeft ⊗ y U.toRight)_U`. -/
noncomputable def totalTensorEquiv :
    ((S : Finset ι) → C S) ⊗[R] ((S : Finset ι') → C' S) ≃ₗ[R]
      (U : Finset (ι ⊕ ι')) → C U.toLeft ⊗[R] C' U.toRight :=
  piTensorPi R C C' (l := Finset.toLeft) (r := Finset.toRight) Finset.sumEquiv.bijective

@[simp]
theorem totalTensorEquiv_tmul (x : (S : Finset ι) → C S) (y : (S : Finset ι') → C' S)
    (U : Finset (ι ⊕ ι')) :
    totalTensorEquiv R C C' (x ⊗ₜ y) U = x U.toLeft ⊗ₜ y U.toRight :=
  piTensorPi_tmul ..

@[simp]
theorem totalTensorEquiv_symm_single_tmul (U : Finset (ι ⊕ ι')) (a : C U.toLeft)
    (b : C' U.toRight) :
    (totalTensorEquiv R C C').symm (Pi.single U (a ⊗ₜ b)) =
      Pi.single U.toLeft a ⊗ₜ Pi.single U.toRight b :=
  piTensorPi_symm_single_tmul ..

/-- **Components of a tensor product of maps of total spaces**: for linear maps `f` and `g` between
the total spaces, the component from `U` to `V` of `f ⊗ g`, read through
`TauCeti.ChainHypercube.totalTensorEquiv`, is the tensor product of the component of `f` from
`U.toLeft` to `V.toLeft` and that of `g` from `U.toRight` to `V.toRight`. -/
theorem proj_comp_arrowCongr_totalTensorEquiv_map_comp_single
    {D : Finset ι → Type*} [∀ S, AddCommMonoid (D S)] [∀ S, Module R (D S)]
    {D' : Finset ι' → Type*} [∀ S, AddCommMonoid (D' S)] [∀ S, Module R (D' S)]
    (f : ((S : Finset ι) → C S) →ₗ[R] (S : Finset ι) → D S)
    (g : ((S : Finset ι') → C' S) →ₗ[R] (S : Finset ι') → D' S) (U V : Finset (ι ⊕ ι')) :
    LinearMap.proj V ∘ₗ
        (totalTensorEquiv R C C').arrowCongr (totalTensorEquiv R D D') (map f g) ∘ₗ
          LinearMap.single R _ U =
      map (LinearMap.proj V.toLeft ∘ₗ f ∘ₗ LinearMap.single R C U.toLeft)
        (LinearMap.proj V.toRight ∘ₗ g ∘ₗ LinearMap.single R C' U.toRight) :=
  TensorProduct.ext' fun a b ↦ by simp

omit [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] in
/-- A tensor product `f_{U_L,V_L} ⊗ g_{U_R,V_R}` of two families of maps between the vertices
that vanish unless `S ⊆ T` vanishes unless `U ⊆ V`. -/
private theorem map_eq_zero_of_not_subset
    {D : Finset ι → Type*} [∀ S, AddCommMonoid (D S)] [∀ S, Module R (D S)]
    {D' : Finset ι' → Type*} [∀ S, AddCommMonoid (D' S)] [∀ S, Module R (D' S)]
    {f : ∀ S T, C S →ₗ[R] D T} {g : ∀ S T, C' S →ₗ[R] D' T} (hf : ∀ ⦃S T⦄, ¬S ⊆ T → f S T = 0)
    (hg : ∀ ⦃S T⦄, ¬S ⊆ T → g S T = 0) {U V : Finset (ι ⊕ ι')} (hUV : ¬U ⊆ V) :
    map (f U.toLeft V.toLeft) (g U.toRight V.toRight) = 0 := by
  rw [← Finset.sumEquiv.le_iff_le, Prod.le_def, Finset.sumEquiv_apply_fst,
    Finset.sumEquiv_apply_fst, Finset.sumEquiv_apply_snd, Finset.sumEquiv_apply_snd] at hUV
  by_cases hl : U.toLeft ⊆ V.toLeft
  · rw [hg fun h ↦ hUV ⟨hl, h⟩, map_zero_right]
  · rw [hf hl, map_zero_left]

omit [Fintype ι] [DecidableEq ι'] in
/-- The block `LinearMap.proj T ∘ₗ LinearMap.single S` vanishes unless `S ⊆ T`. -/
private theorem proj_comp_single_eq_zero_of_not_subset (C : Finset ι → Type*)
    [∀ S, AddCommMonoid (C S)] [∀ S, Module R (C S)] ⦃S T : Finset ι⦄ (h : ¬S ⊆ T) :
    LinearMap.proj T ∘ₗ LinearMap.single R C S = 0 :=
  LinearMap.proj_comp_single_ne _ _ _ _ fun h' ↦ h (h' ▸ subset_rfl)

variable (H : ChainHypercube R C) (H' : ChainHypercube R C') (σ : ∀ S, Module.End R (C S))

/-- The components of `D ⊗ 1 + σ ⊗ D'`, read through `TauCeti.ChainHypercube.totalTensorEquiv`,
are `D_{U_L,V_L} ⊗ δ_{U_R,V_R} + (δ_{U_L,V_L} ∘ σ_{U_L}) ⊗ D'_{U_R,V_R}`, where
`δ = LinearMap.proj ∘ₗ LinearMap.single` is the identity between equal vertices and zero
otherwise. -/
private theorem proj_comp_arrowCongr_totalTensorEquiv_comp_single (U V : Finset (ι ⊕ ι')) :
    LinearMap.proj V ∘ₗ (totalTensorEquiv R C C').arrowCongr (totalTensorEquiv R C C')
        (map H.total LinearMap.id + map (LinearMap.piMap σ) H'.total) ∘ₗ
          LinearMap.single R _ U =
      map (H.arrow U.toLeft V.toLeft)
          (LinearMap.proj V.toRight ∘ₗ LinearMap.single R C' U.toRight) +
        map ((LinearMap.proj V.toLeft ∘ₗ LinearMap.single R C U.toLeft) ∘ₗ σ U.toLeft)
          (H'.arrow U.toRight V.toRight) := by
  rw [map_add, LinearMap.add_comp, LinearMap.comp_add,
    proj_comp_arrowCongr_totalTensorEquiv_map_comp_single,
    proj_comp_arrowCongr_totalTensorEquiv_map_comp_single, H.proj_comp_total_comp_single,
    H'.proj_comp_total_comp_single, LinearMap.id_comp]
  congr 2
  refine LinearMap.ext fun a ↦ ?_
  simp

omit [DecidableEq ι] [DecidableEq ι'] in
variable {H' σ} in
/-- **The tensor differential squares to zero**: `(D ⊗ 1 + σ ⊗ D')² = 0` whenever `σ`
anticommutes with `D`. -/
private theorem map_total_id_add_map_piMap_total_comp_self
    (hσ : ∀ S T, σ T ∘ₗ H.arrow S T + H.arrow S T ∘ₗ σ S = 0) :
    (map H.total LinearMap.id + map (LinearMap.piMap σ) H'.total) ∘ₗ
        (map H.total LinearMap.id + map (LinearMap.piMap σ) H'.total) = 0 := by
  refine TensorProduct.ext' fun x y ↦ ?_
  have h := LinearMap.congr_fun (H.piMap_comp_total_add_total_comp_piMap hσ) x
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h
  simp only [LinearMap.comp_apply, LinearMap.add_apply, map_tmul, map_add, LinearMap.id_apply,
    total_comp_total_apply, tmul_zero, zero_tmul, zero_add, add_zero, LinearMap.zero_apply]
  rw [← add_tmul, h, zero_tmul]

/-- **The tensor product of two hypercubes of chain complexes**: for a sign operator `σ` on the
first one, anticommuting with its arrows, the hypercube in the directions `ι ⊕ ι'` with module
`C U.toLeft ⊗ C' U.toRight` at the vertex `U`, whose arrows are `D ⊗ δ + (δ ∘ σ) ⊗ D'`
(`TauCeti.ChainHypercube.arrow_tensor`) and whose total differential is `D ⊗ 1 + σ ⊗ D'`
(`TauCeti.ChainHypercube.totalTensorEquiv_symm_comp_total_tensor`). -/
noncomputable def tensor (hσ : ∀ S T, σ T ∘ₗ H.arrow S T + H.arrow S T ∘ₗ σ S = 0) :
    ChainHypercube R fun U : Finset (ι ⊕ ι') ↦ C U.toLeft ⊗[R] C' U.toRight :=
  ofTotal ((totalTensorEquiv R C C').arrowCongr (totalTensorEquiv R C C')
      (map H.total LinearMap.id + map (LinearMap.piMap σ) H'.total))
    (fun U V hUV ↦ by
      rw [proj_comp_arrowCongr_totalTensorEquiv_comp_single,
        map_eq_zero_of_not_subset H.arrow_eq_zero (proj_comp_single_eq_zero_of_not_subset C') hUV,
        zero_add]
      exact map_eq_zero_of_not_subset
        (f := fun S T ↦ (LinearMap.proj T ∘ₗ LinearMap.single R C S) ∘ₗ σ S)
        (fun S T h ↦ by rw [proj_comp_single_eq_zero_of_not_subset C h, LinearMap.zero_comp])
        H'.arrow_eq_zero hUV)
    (by rw [← LinearEquiv.arrowCongr_comp, map_total_id_add_map_piMap_total_comp_self H hσ,
      map_zero])

variable (hσ : ∀ S T, σ T ∘ₗ H.arrow S T + H.arrow S T ∘ₗ σ S = 0)

/-- **The arrows of the tensor product**: the arrow from `U` to `V` is
`D_{U_L,V_L} ⊗ δ_{U_R,V_R} + (δ_{U_L,V_L} ∘ σ_{U_L}) ⊗ D'_{U_R,V_R}`, where
`δ = LinearMap.proj ∘ₗ LinearMap.single` is the identity between equal vertices and zero
otherwise. -/
theorem arrow_tensor (U V : Finset (ι ⊕ ι')) :
    (H.tensor H' σ hσ).arrow U V =
      map (H.arrow U.toLeft V.toLeft)
          (LinearMap.proj V.toRight ∘ₗ LinearMap.single R C' U.toRight) +
        map ((LinearMap.proj V.toLeft ∘ₗ LinearMap.single R C U.toLeft) ∘ₗ σ U.toLeft)
          (H'.arrow U.toRight V.toRight) := by
  rw [tensor, arrow_ofTotal, proj_comp_arrowCongr_totalTensorEquiv_comp_single]

/-- **The vertex differentials of the tensor product** are
`D_{U_L,U_L} ⊗ 1 + σ_{U_L} ⊗ D'_{U_R,U_R}`, the differentials of the tensor products of the vertex
complexes. -/
@[simp]
theorem arrow_tensor_self (U : Finset (ι ⊕ ι')) :
    (H.tensor H' σ hσ).arrow U U =
      map (H.arrow U.toLeft U.toLeft) LinearMap.id +
        map (σ U.toLeft) (H'.arrow U.toRight U.toRight) := by
  rw [arrow_tensor, LinearMap.proj_comp_single_same, LinearMap.proj_comp_single_same,
    LinearMap.id_comp]

/-- **The tensor product has no arrow moving in both factors**: the arrow from `U` to `V`
vanishes when `U` and `V` differ both in `ι` and in `ι'`. -/
theorem arrow_tensor_eq_zero_of_ne_of_ne {U V : Finset (ι ⊕ ι')} (hl : U.toLeft ≠ V.toLeft)
    (hr : U.toRight ≠ V.toRight) : (H.tensor H' σ hσ).arrow U V = 0 := by
  rw [arrow_tensor, LinearMap.proj_comp_single_ne (R := R) (φ := C') _ _ hr.symm,
    LinearMap.proj_comp_single_ne (R := R) (φ := C) _ _ hl.symm, LinearMap.zero_comp,
    map_zero_left, map_zero_right, add_zero]

/-- The total differential of the tensor product is `D ⊗ 1 + σ ⊗ D'`, read through
`TauCeti.ChainHypercube.totalTensorEquiv`. -/
theorem total_tensor :
    (H.tensor H' σ hσ).total = (totalTensorEquiv R C C').arrowCongr (totalTensorEquiv R C C')
      (map H.total LinearMap.id + map (LinearMap.piMap σ) H'.total) :=
  total_ofTotal _ _ _

/-- **The total complex of a tensor product of hypercubes is the tensor product of their total
complexes**: through `TauCeti.ChainHypercube.totalTensorEquiv`, the total differential of the
tensor product is `D ⊗ 1 + σ ⊗ D'`, the Koszul-signed tensor product of the total differentials. -/
theorem totalTensorEquiv_symm_comp_total_tensor :
    (totalTensorEquiv R C C').symm.toLinearMap ∘ₗ (H.tensor H' σ hσ).total =
      (map H.total LinearMap.id + map (LinearMap.piMap σ) H'.total) ∘ₗ
        (totalTensorEquiv R C C').symm.toLinearMap := by
  refine LinearMap.ext fun x ↦ ?_
  simp [total_tensor]

/-! ### Tensor products of maps -/

namespace Hom

variable {C₁ C₂ C₃ : Finset ι → Type*} [∀ S, AddCommMonoid (C₁ S)] [∀ S, Module R (C₁ S)]
  [∀ S, AddCommMonoid (C₂ S)] [∀ S, Module R (C₂ S)]
  [∀ S, AddCommMonoid (C₃ S)] [∀ S, Module R (C₃ S)]
  {C₁' C₂' C₃' : Finset ι' → Type*} [∀ S, AddCommMonoid (C₁' S)] [∀ S, Module R (C₁' S)]
  [∀ S, AddCommMonoid (C₂' S)] [∀ S, Module R (C₂' S)]
  [∀ S, AddCommMonoid (C₃' S)] [∀ S, Module R (C₃' S)]
  {H₁ : ChainHypercube R C₁} {H₂ : ChainHypercube R C₂} {H₃ : ChainHypercube R C₃}
  {H₁' : ChainHypercube R C₁'} {H₂' : ChainHypercube R C₂'} {H₃' : ChainHypercube R C₃'}
  {σ₁ : ∀ S, Module.End R (C₁ S)} {σ₂ : ∀ S, Module.End R (C₂ S)} {σ₃ : ∀ S, Module.End R (C₃ S)}
  {hσ₁ : ∀ S T, σ₁ T ∘ₗ H₁.arrow S T + H₁.arrow S T ∘ₗ σ₁ S = 0}
  {hσ₂ : ∀ S T, σ₂ T ∘ₗ H₂.arrow S T + H₂.arrow S T ∘ₗ σ₂ S = 0}
  {hσ₃ : ∀ S T, σ₃ T ∘ₗ H₃.arrow S T + H₃.arrow S T ∘ₗ σ₃ S = 0}

omit [DecidableEq ι] [DecidableEq ι'] in
/-- A map of hypercubes whose components commute with the sign operators commutes with them on the
total spaces. -/
theorem piMap_comp_total_eq_total_comp_piMap (F : Hom H₁ H₂)
    (hF : ∀ S T, σ₂ T ∘ₗ F.arrow S T = F.arrow S T ∘ₗ σ₁ S) :
    LinearMap.piMap σ₂ ∘ₗ F.total = F.total ∘ₗ LinearMap.piMap σ₁ := by
  refine LinearMap.ext fun x ↦ funext fun T ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.coe_piMap, Pi.map_apply, total_apply, map_sum]
  exact Finset.sum_congr rfl fun S _ ↦ LinearMap.congr_fun (hF S T) (x S)

omit [DecidableEq ι'] in
/-- The components of the identity map commute with every family of endomorphisms of the
vertices. -/
theorem comp_arrow_id_eq_arrow_id_comp (σ : ∀ S, Module.End R (C₁ S)) (S T : Finset ι) :
    σ T ∘ₗ (id H₁).arrow S T = (id H₁).arrow S T ∘ₗ σ S := by
  by_cases h : S = T
  · subst h
    rw [arrow_id_self, LinearMap.id_comp, LinearMap.comp_id]
  · rw [arrow_id_of_ne h, LinearMap.comp_zero, LinearMap.zero_comp]

omit [DecidableEq ι'] in
/-- A composite of maps of hypercubes whose components commute with the sign operators has
components commuting with them. -/
theorem comp_arrow_comp_eq_arrow_comp_comp (F : Hom H₁ H₂) (F₂ : Hom H₂ H₃)
    (hF : ∀ S T, σ₂ T ∘ₗ F.arrow S T = F.arrow S T ∘ₗ σ₁ S)
    (hF₂ : ∀ S T, σ₃ T ∘ₗ F₂.arrow S T = F₂.arrow S T ∘ₗ σ₂ S) (S T : Finset ι) :
    σ₃ T ∘ₗ (F₂.comp F).arrow S T = (F₂.comp F).arrow S T ∘ₗ σ₁ S := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [arrow_comp, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  have h₂ := LinearMap.congr_fun (hF₂ U T) (F.arrow S U x)
  have h₁ := LinearMap.congr_fun (hF S U) x
  simp only [LinearMap.comp_apply] at h₁ h₂
  rw [h₂, h₁]

omit [DecidableEq ι] [DecidableEq ι'] in
/-- `F ⊗ G` intertwines the tensor differentials `D ⊗ 1 + σ ⊗ D'` when `F` commutes with the sign
operators. -/
private theorem map_comp_map_total_id_add_map_piMap_total (F : Hom H₁ H₂) (G : Hom H₁' H₂')
    (hF : ∀ S T, σ₂ T ∘ₗ F.arrow S T = F.arrow S T ∘ₗ σ₁ S) :
    (map H₂.total LinearMap.id + map (LinearMap.piMap σ₂) H₂'.total) ∘ₗ map F.total G.total =
      map F.total G.total ∘ₗ
        (map H₁.total LinearMap.id + map (LinearMap.piMap σ₁) H₁'.total) := by
  refine TensorProduct.ext' fun x y ↦ ?_
  have h := LinearMap.congr_fun (F.piMap_comp_total_eq_total_comp_piMap hF) x
  simp only [LinearMap.comp_apply] at h
  simp [F.total_comm_apply, G.total_comm_apply, h]

/-- **The tensor product of two maps of hypercubes**: for maps `F : H₁ → H₂` and
`G : H₁' → H₂'` such that `F` commutes with the sign operators, the map of the tensor products
with components `F_{U_L,V_L} ⊗ G_{U_R,V_R}` (`TauCeti.ChainHypercube.Hom.arrow_tensor`) and total
map `F ⊗ G` (`TauCeti.ChainHypercube.Hom.total_tensor`). -/
noncomputable def tensor (F : Hom H₁ H₂) (G : Hom H₁' H₂')
    (hF : ∀ S T, σ₂ T ∘ₗ F.arrow S T = F.arrow S T ∘ₗ σ₁ S) :
    Hom (H₁.tensor H₁' σ₁ hσ₁) (H₂.tensor H₂' σ₂ hσ₂) :=
  ofTotal ((totalTensorEquiv R C₁ C₁').arrowCongr (totalTensorEquiv R C₂ C₂')
      (map F.total G.total))
    (fun U V hUV ↦ by
      rw [proj_comp_arrowCongr_totalTensorEquiv_map_comp_single, F.proj_comp_total_comp_single,
        G.proj_comp_total_comp_single]
      exact map_eq_zero_of_not_subset F.arrow_eq_zero G.arrow_eq_zero hUV)
    (by rw [ChainHypercube.total_tensor, ChainHypercube.total_tensor,
      ← LinearEquiv.arrowCongr_comp, ← LinearEquiv.arrowCongr_comp,
      map_comp_map_total_id_add_map_piMap_total F G hF])

variable (F : Hom H₁ H₂) (G : Hom H₁' H₂')
  (hF : ∀ S T, σ₂ T ∘ₗ F.arrow S T = F.arrow S T ∘ₗ σ₁ S)

/-- The components of the tensor product of two maps of hypercubes are the tensor products
`F_{U_L,V_L} ⊗ G_{U_R,V_R}` of their components. -/
@[simp]
theorem arrow_tensor (U V : Finset (ι ⊕ ι')) :
    (F.tensor G hF (hσ₁ := hσ₁) (hσ₂ := hσ₂)).arrow U V =
      map (F.arrow U.toLeft V.toLeft) (G.arrow U.toRight V.toRight) := by
  rw [tensor, arrow_ofTotal, proj_comp_arrowCongr_totalTensorEquiv_map_comp_single,
    F.proj_comp_total_comp_single, G.proj_comp_total_comp_single]

/-- The total map of the tensor product of two maps of hypercubes is `F ⊗ G`, read through
`TauCeti.ChainHypercube.totalTensorEquiv`. -/
theorem total_tensor :
    (F.tensor G hF (hσ₁ := hσ₁) (hσ₂ := hσ₂)).total =
      (totalTensorEquiv R C₁ C₁').arrowCongr (totalTensorEquiv R C₂ C₂') (map F.total G.total) :=
  total_ofTotal _ _ _

/-- **The tensor product of identity maps is the identity map.** -/
@[simp]
theorem tensor_id (h : ∀ S T, σ₁ T ∘ₗ (id H₁).arrow S T = (id H₁).arrow S T ∘ₗ σ₁ S) :
    (id H₁).tensor (id H₁') h = id (H₁.tensor H₁' σ₁ hσ₁) :=
  total_injective <| LinearMap.ext fun x ↦ by simp [total_tensor]

/-- **The tensor product of maps is compatible with composition**:
`(F₂ ∘ F₁) ⊗ (G₂ ∘ G₁) = (F₂ ⊗ G₂) ∘ (F₁ ⊗ G₁)`. -/
theorem tensor_comp (F₂ : Hom H₂ H₃) (G₂ : Hom H₂' H₃')
    (hF₂ : ∀ S T, σ₃ T ∘ₗ F₂.arrow S T = F₂.arrow S T ∘ₗ σ₂ S)
    (h : ∀ S T, σ₃ T ∘ₗ (F₂.comp F).arrow S T = (F₂.comp F).arrow S T ∘ₗ σ₁ S) :
    (F₂.comp F).tensor (G₂.comp G) h (hσ₁ := hσ₁) (hσ₂ := hσ₃) =
      (F₂.tensor G₂ hF₂ (hσ₂ := hσ₃)).comp (F.tensor G hF (hσ₂ := hσ₂)) :=
  total_injective <| by
    rw [total_comp, total_tensor, total_tensor, total_tensor, total_comp, total_comp, map_comp,
      LinearEquiv.arrowCongr_comp _ (totalTensorEquiv R C₂ C₂')]

/-! ### Tensor products of homotopies with maps -/

section Homotopy

variable {R : Type*} [CommRing R]
  {C₁ C₂ : Finset ι → Type*} [∀ S, AddCommGroup (C₁ S)] [∀ S, Module R (C₁ S)]
  [∀ S, AddCommGroup (C₂ S)] [∀ S, Module R (C₂ S)]
  {C₁' C₂' : Finset ι' → Type*} [∀ S, AddCommGroup (C₁' S)] [∀ S, Module R (C₁' S)]
  [∀ S, AddCommGroup (C₂' S)] [∀ S, Module R (C₂' S)]
  {H₁ : ChainHypercube R C₁} {H₂ : ChainHypercube R C₂}
  {H₁' : ChainHypercube R C₁'} {H₂' : ChainHypercube R C₂'}
  {σ₁ : ∀ S, Module.End R (C₁ S)} {σ₂ : ∀ S, Module.End R (C₂ S)}
  {hσ₁ : ∀ S T, σ₁ T ∘ₗ H₁.arrow S T + H₁.arrow S T ∘ₗ σ₁ S = 0}
  {hσ₂ : ∀ S T, σ₂ T ∘ₗ H₂.arrow S T + H₂.arrow S T ∘ₗ σ₂ S = 0}
  {F₁ F₂ : Hom H₁ H₂} {hF₁ : ∀ S T, σ₂ T ∘ₗ F₁.arrow S T = F₁.arrow S T ∘ₗ σ₁ S}
  {hF₂ : ∀ S T, σ₂ T ∘ₗ F₂.arrow S T = F₂.arrow S T ∘ₗ σ₁ S}

omit [DecidableEq ι] [DecidableEq ι'] in
/-- A homotopy whose components anticommute with the sign operators anticommutes with them on the
total spaces. -/
theorem Homotopy.piMap_comp_total_add_total_comp_piMap (K : Homotopy F₁ F₂)
    (hK : ∀ S T, σ₂ T ∘ₗ K.arrow S T + K.arrow S T ∘ₗ σ₁ S = 0) :
    LinearMap.piMap σ₂ ∘ₗ K.total + K.total ∘ₗ LinearMap.piMap σ₁ = 0 := by
  refine LinearMap.ext fun x ↦ funext fun T ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.coe_piMap, Pi.map_apply,
    Homotopy.total_apply, map_sum, Pi.add_apply, ← Finset.sum_add_distrib, LinearMap.zero_apply,
    Pi.zero_apply]
  exact Finset.sum_eq_zero fun S _ ↦ LinearMap.congr_fun (hK S T) (x S)

omit [DecidableEq ι] [DecidableEq ι'] in
/-- `K ⊗ G` is a chain homotopy from `F₁ ⊗ G` to `F₂ ⊗ G` for the tensor differentials
`D ⊗ 1 + σ ⊗ D'` when `K` anticommutes with the sign operators. -/
private theorem map_sub_map_eq (K : Homotopy F₁ F₂) (G : Hom H₁' H₂')
    (hK : ∀ S T, σ₂ T ∘ₗ K.arrow S T + K.arrow S T ∘ₗ σ₁ S = 0) :
    map F₁.total G.total - map F₂.total G.total =
      (map H₂.total LinearMap.id + map (LinearMap.piMap σ₂) H₂'.total) ∘ₗ map K.total G.total +
        map K.total G.total ∘ₗ
          (map H₁.total LinearMap.id + map (LinearMap.piMap σ₁) H₁'.total) := by
  refine TensorProduct.ext' fun x y ↦ ?_
  have hσK := LinearMap.congr_fun (K.piMap_comp_total_add_total_comp_piMap hK) x
  have hKt := LinearMap.congr_fun K.total_sub_total x
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.zero_apply] at hσK hKt
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_tmul, map_add,
    LinearMap.id_apply, ← G.total_comm_apply]
  rw [← sub_tmul, hKt, add_add_add_comm, ← add_tmul (LinearMap.piMap σ₂ _), hσK, zero_tmul,
    add_zero, add_tmul]

/-- **The tensor product of a homotopy with a map**: a homotopy `K` from `F₁` to `F₂` whose
components anticommute with the sign operators gives, for every map `G`, a homotopy from
`F₁ ⊗ G` to `F₂ ⊗ G` with components `K_{U_L,V_L} ⊗ G_{U_R,V_R}`
(`TauCeti.ChainHypercube.Hom.Homotopy.arrow_tensorHom`). -/
noncomputable def Homotopy.tensorHom (K : Homotopy F₁ F₂) (G : Hom H₁' H₂')
    (hK : ∀ S T, σ₂ T ∘ₗ K.arrow S T + K.arrow S T ∘ₗ σ₁ S = 0) :
    Homotopy (F₁.tensor G hF₁ (hσ₁ := hσ₁) (hσ₂ := hσ₂))
      (F₂.tensor G hF₂ (hσ₁ := hσ₁) (hσ₂ := hσ₂)) :=
  Homotopy.ofTotal ((totalTensorEquiv R C₁ C₁').arrowCongr (totalTensorEquiv R C₂ C₂')
      (map K.total G.total))
    (fun U V hUV ↦ by
      rw [proj_comp_arrowCongr_totalTensorEquiv_map_comp_single, K.proj_comp_total_comp_single,
        G.proj_comp_total_comp_single]
      exact map_eq_zero_of_not_subset K.arrow_eq_zero G.arrow_eq_zero hUV)
    (by rw [total_tensor, total_tensor, ChainHypercube.total_tensor, ChainHypercube.total_tensor,
      ← map_sub, ← LinearEquiv.arrowCongr_comp, ← LinearEquiv.arrowCongr_comp, ← map_add,
      map_sub_map_eq K G hK])

/-- The components of the tensor product of a homotopy with a map are the tensor products
`K_{U_L,V_L} ⊗ G_{U_R,V_R}` of their components. -/
@[simp]
theorem Homotopy.arrow_tensorHom (K : Homotopy F₁ F₂) (G : Hom H₁' H₂')
    (hK : ∀ S T, σ₂ T ∘ₗ K.arrow S T + K.arrow S T ∘ₗ σ₁ S = 0) (U V : Finset (ι ⊕ ι')) :
    (K.tensorHom G hK (hσ₁ := hσ₁) (hσ₂ := hσ₂) (hF₁ := hF₁) (hF₂ := hF₂)).arrow U V =
      map (K.arrow U.toLeft V.toLeft) (G.arrow U.toRight V.toRight) := by
  rw [Homotopy.tensorHom, Homotopy.arrow_ofTotal,
    proj_comp_arrowCongr_totalTensorEquiv_map_comp_single, K.proj_comp_total_comp_single,
    G.proj_comp_total_comp_single]

/-- The total map of the tensor product of a homotopy with a map is `K ⊗ G`, read through
`TauCeti.ChainHypercube.totalTensorEquiv`. -/
theorem Homotopy.total_tensorHom (K : Homotopy F₁ F₂) (G : Hom H₁' H₂')
    (hK : ∀ S T, σ₂ T ∘ₗ K.arrow S T + K.arrow S T ∘ₗ σ₁ S = 0) :
    (K.tensorHom G hK (hσ₁ := hσ₁) (hσ₂ := hσ₂) (hF₁ := hF₁) (hF₂ := hF₂)).total =
      (totalTensorEquiv R C₁ C₁').arrowCongr (totalTensorEquiv R C₂ C₂') (map K.total G.total) :=
  Homotopy.total_ofTotal _ _ _

end Homotopy

end Hom

end TauCeti.ChainHypercube
