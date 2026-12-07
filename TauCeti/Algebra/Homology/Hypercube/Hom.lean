/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Hypercube.Basic

/-!
# Maps and homotopies of hypercubes of chain complexes

A map `F` from a hypercube of chain complexes `(C, D)` to another `(C', D')` of the same dimension
has, like the hypercubes themselves, a component `F_{S,T} : C S → C' T` for every pair of
vertices `S ⊆ T`, subject to the relation

`∑_{S ⊆ U ⊆ T} D'_{U,T} ∘ F_{S,U} = ∑_{S ⊆ U ⊆ T} F_{U,T} ∘ D_{S,U}` for all `S ⊆ T`,

which says that the sum `F` of all components is a chain map between the total complexes. So
`F_{S,S}` is a chain map at each vertex, the components along the edges are homotopies between
the two composites around each square of the induced cube of vertex maps, and so on. Over a ring
of characteristic two, where signs play no role, a map of `n`-dimensional hypercubes is the same
data as an `(n + 1)`-dimensional hypercube of Manolescu and Ozsváth whose arrows in the new
direction are the components of the map, and composing two maps corresponds to compressing a
hyperbox of length two in that direction (`TauCeti.ChainHyperbox.cube_compress_eq_ofFaceMap`, over
any ring, with the sign moved by `TauCeti.ChainHypercube.Hom.negSwap`). A
homotopy `K` between two maps `F` and `G` has components `K_{S,T}` with
`F_{S,T} - G_{S,T} = ∑_U D'_{U,T} ∘ K_{S,U} + ∑_U K_{U,T} ∘ D_{S,U}`, so that `K` is a chain
homotopy between the total maps; these are the comparison homotopies of surgery hypercubes.

## Main definitions

* `TauCeti.ChainHypercube.Hom H H'`: the maps of hypercubes from `H` to `H'`, with their total
  maps `TauCeti.ChainHypercube.Hom.total`.
* `TauCeti.ChainHypercube.Hom.ofTotal`: the map whose components are those of a chain map of
  total complexes that does not decrease the vertex, and `TauCeti.ChainHypercube.Hom.totalEquiv`,
  which identifies maps of hypercubes with such chain maps.
* `TauCeti.ChainHypercube.Hom.id`, `TauCeti.ChainHypercube.Hom.comp`: the identity and the
  composite, the composite `G ∘ F` having the components `∑_U G_{U,T} ∘ F_{S,U}`
  (`TauCeti.ChainHypercube.Hom.arrow_comp`).
* `TauCeti.ChainHypercube.Hom.negSwap`: the maps from `-H` to `H'` are the maps from `H` to `-H'`,
  with the same components.
* `TauCeti.ChainHypercube.Hom.Homotopy F G`: the homotopies between two maps of hypercubes, with
  `Homotopy.refl`, `Homotopy.symm` and `Homotopy.trans`.

## Main results

* `TauCeti.ChainHypercube.Hom.total_comm`: the total map is a chain map.
* `TauCeti.ChainHypercube.Hom.id_comp`, `TauCeti.ChainHypercube.Hom.comp_id`,
  `TauCeti.ChainHypercube.Hom.comp_assoc`: the category laws.
* `TauCeti.ChainHypercube.Hom.Homotopy.total_sub_total`: a homotopy of hypercube maps is a chain
  homotopy between their total maps.

## References

* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  arXiv:1011.1317 (hypercubes of chain complexes, chain maps between them and the compression of
  hyperboxes).
-/

public section

open Finset

namespace TauCeti.ChainHypercube

variable {R ι : Type*} [Semiring R] [Fintype ι]
  {C C' C'' C''' : Finset ι → Type*}
  [∀ S, AddCommMonoid (C S)] [∀ S, Module R (C S)]
  [∀ S, AddCommMonoid (C' S)] [∀ S, Module R (C' S)]
  [∀ S, AddCommMonoid (C'' S)] [∀ S, Module R (C'' S)]
  [∀ S, AddCommMonoid (C''' S)] [∀ S, Module R (C''' S)]

/-- A **map of hypercubes of chain complexes** from `H` to `H'`: components
`F_{S,T} : C S → C' T`, vanishing unless `S ⊆ T`, such that
`∑_U D'_{U,T} ∘ F_{S,U} = ∑_U F_{U,T} ∘ D_{S,U}` for all `S ⊆ T`. The components are recorded for
all pairs of vertices, so that a map is determined by its components. -/
@[ext]
structure Hom (H : ChainHypercube R C) (H' : ChainHypercube R C') where
  /-- The component from the vertex `S` to the vertex `T`; it vanishes unless `S ⊆ T`. -/
  arrow (S T : Finset ι) : C S →ₗ[R] C' T
  arrow_eq_zero ⦃S T : Finset ι⦄ : ¬S ⊆ T → arrow S T = 0
  sum_comp_arrow_eq_sum_arrow_comp_of_subset ⦃S T : Finset ι⦄ : S ⊆ T →
    ∑ U, H'.arrow U T ∘ₗ arrow S U = ∑ U, arrow U T ∘ₗ H.arrow S U

namespace Hom

variable {H : ChainHypercube R C} {H' : ChainHypercube R C'} {H'' : ChainHypercube R C''}
  {H''' : ChainHypercube R C'''}

/-- **The chain map relation**: `∑_U D'_{U,T} ∘ F_{S,U} = ∑_U F_{U,T} ∘ D_{S,U}` for all vertices
`S` and `T`. -/
theorem sum_comp_arrow_eq_sum_arrow_comp (F : Hom H H') (S T : Finset ι) :
    ∑ U, H'.arrow U T ∘ₗ F.arrow S U = ∑ U, F.arrow U T ∘ₗ H.arrow S U := by
  by_cases hST : S ⊆ T
  · exact F.sum_comp_arrow_eq_sum_arrow_comp_of_subset hST
  · rw [sum_comp_eq_zero_of_not_subset F.arrow_eq_zero H'.arrow_eq_zero hST,
      sum_comp_eq_zero_of_not_subset H.arrow_eq_zero F.arrow_eq_zero hST]

/-- **Vertex maps are chain maps**: the component `F_{S,S}` at a vertex commutes with the vertex
differentials, `D'_{S,S} ∘ F_{S,S} = F_{S,S} ∘ D_{S,S}`. -/
@[simp]
theorem arrow_comp_arrow_self (F : Hom H H') (S : Finset ι) :
    H'.arrow S S ∘ₗ F.arrow S S = F.arrow S S ∘ₗ H.arrow S S := by
  rw [← sum_comp_self F.arrow_eq_zero H'.arrow_eq_zero, F.sum_comp_arrow_eq_sum_arrow_comp,
    sum_comp_self H.arrow_eq_zero F.arrow_eq_zero]

/-- Elementwise form of `ChainHypercube.Hom.arrow_comp_arrow_self`:
`D'_{S,S} (F_{S,S} x) = F_{S,S} (D_{S,S} x)`. -/
@[simp]
theorem arrow_comp_arrow_self_apply (F : Hom H H') (S : Finset ι) (x : C S) :
    H'.arrow S S (F.arrow S S x) = F.arrow S S (H.arrow S S x) :=
  LinearMap.congr_fun (F.arrow_comp_arrow_self S) x

/-! ### The total map -/

/-- The **total map** of a map of hypercubes: the linear map `Π S, C S → Π S, C' S` whose
component from `S` to `T` is `F_{S,T}`, assembled from the components by `LinearMap.ofBlocks`. -/
def total (F : Hom H H') : ((S : Finset ι) → C S) →ₗ[R] ((S : Finset ι) → C' S) :=
  LinearMap.ofBlocks F.arrow

/-- The total map is the linear map assembled from the components by `LinearMap.ofBlocks`. -/
theorem total_def (F : Hom H H') : F.total = LinearMap.ofBlocks F.arrow :=
  (rfl)

@[simp]
theorem total_apply (F : Hom H H') (x : (S : Finset ι) → C S) (T : Finset ι) :
    F.total x T = ∑ S, F.arrow S T (x S) :=
  LinearMap.ofBlocks_apply _ _ _

/-- The component of the total map from `S` to `T` is `F_{S,T}`. -/
@[simp]
theorem proj_comp_total_comp_single [DecidableEq ι] (F : Hom H H') (S T : Finset ι) :
    LinearMap.proj T ∘ₗ F.total ∘ₗ LinearMap.single R C S = F.arrow S T :=
  LinearMap.proj_comp_ofBlocks_comp_single _ _ _

/-- A map of hypercubes is determined by its total map. -/
theorem total_injective : Function.Injective (total : Hom H H' → _) :=
  fun _ _ h ↦ Hom.ext (LinearMap.ofBlocks_injective h)

/-- **The total map is a chain map** between the total complexes: `D' ∘ F = F ∘ D`. -/
theorem total_comm (F : Hom H H') : H'.total ∘ₗ F.total = F.total ∘ₗ H.total := by
  rw [total_def, ChainHypercube.total_def, ChainHypercube.total_def,
    LinearMap.ofBlocks_comp_ofBlocks, LinearMap.ofBlocks_comp_ofBlocks]
  exact congrArg LinearMap.ofBlocks (funext₂ F.sum_comp_arrow_eq_sum_arrow_comp)

/-- Elementwise form of `ChainHypercube.Hom.total_comm`: `D' (F x) = F (D x)`. -/
theorem total_comm_apply (F : Hom H H') (x : (S : Finset ι) → C S) :
    H'.total (F.total x) = F.total (H.total x) :=
  LinearMap.congr_fun F.total_comm x

section OfTotal

variable [DecidableEq ι]

/-- The map of hypercubes whose components are those of a chain map `f` of total complexes whose
component from `S` to `T` vanishes unless `S ⊆ T`. -/
def ofTotal (f : ((S : Finset ι) → C S) →ₗ[R] ((S : Finset ι) → C' S))
    (hf : ∀ ⦃S T : Finset ι⦄, ¬S ⊆ T → LinearMap.proj T ∘ₗ f ∘ₗ LinearMap.single R C S = 0)
    (hcomm : H'.total ∘ₗ f = f ∘ₗ H.total) : Hom H H' where
  arrow S T := LinearMap.proj T ∘ₗ f ∘ₗ LinearMap.single R C S
  arrow_eq_zero := hf
  sum_comp_arrow_eq_sum_arrow_comp_of_subset S T _ := by
    have h := congr(LinearMap.proj (R := R) T ∘ₗ $hcomm ∘ₗ LinearMap.single R C S)
    simpa only [LinearMap.proj_comp_comp_comp_single_eq_sum,
      ChainHypercube.proj_comp_total_comp_single] using h

variable (f : ((S : Finset ι) → C S) →ₗ[R] ((S : Finset ι) → C' S))
  (hf : ∀ ⦃S T : Finset ι⦄, ¬S ⊆ T → LinearMap.proj T ∘ₗ f ∘ₗ LinearMap.single R C S = 0)
  (hcomm : H'.total ∘ₗ f = f ∘ₗ H.total)

@[simp]
theorem arrow_ofTotal (S T : Finset ι) :
    (ofTotal f hf hcomm).arrow S T = LinearMap.proj T ∘ₗ f ∘ₗ LinearMap.single R C S :=
  (rfl)

@[simp]
theorem total_ofTotal : (ofTotal f hf hcomm).total = f :=
  LinearMap.ofBlocks_proj_comp_comp_single f

end OfTotal

@[simp]
theorem ofTotal_total [DecidableEq ι] (F : Hom H H') :
    ofTotal F.total (fun S T h ↦ by simp [F.arrow_eq_zero h]) F.total_comm = F :=
  total_injective (total_ofTotal _ _ _)

/-- **Maps of hypercubes are chain maps of total complexes that do not decrease the vertex**,
through the total map. -/
def totalEquiv [DecidableEq ι] : Hom H H' ≃
    {f : ((S : Finset ι) → C S) →ₗ[R] ((S : Finset ι) → C' S) //
      (∀ ⦃S T : Finset ι⦄, ¬S ⊆ T → LinearMap.proj T ∘ₗ f ∘ₗ LinearMap.single R C S = 0) ∧
        H'.total ∘ₗ f = f ∘ₗ H.total} where
  toFun F := ⟨F.total, fun S T h ↦ by simp [F.arrow_eq_zero h], F.total_comm⟩
  invFun f := ofTotal f.val f.property.1 f.property.2
  left_inv F := F.ofTotal_total
  right_inv f := Subtype.ext (total_ofTotal _ _ _)

@[simp]
theorem totalEquiv_apply_coe [DecidableEq ι] (F : Hom H H') :
    (totalEquiv F : ((S : Finset ι) → C S) →ₗ[R] ((S : Finset ι) → C' S)) = F.total :=
  (rfl)

@[simp]
theorem totalEquiv_symm_apply [DecidableEq ι]
    (f : {f : ((S : Finset ι) → C S) →ₗ[R] ((S : Finset ι) → C' S) //
      (∀ ⦃S T : Finset ι⦄, ¬S ⊆ T → LinearMap.proj T ∘ₗ f ∘ₗ LinearMap.single R C S = 0) ∧
        H'.total ∘ₗ f = f ∘ₗ H.total}) :
    totalEquiv.symm f = ofTotal f.val f.property.1 f.property.2 :=
  (rfl)

/-! ### Identity and composition -/

section Category

variable [DecidableEq ι]

variable (H) in
/-- The identity map of a hypercube; its components are the identity maps of the vertices. -/
def id : Hom H H :=
  ofTotal LinearMap.id (fun S T h ↦ by
    simpa using LinearMap.proj_comp_single_ne (R := R) (φ := C) T S fun h' ↦ h (h' ▸ subset_rfl))
    (by simp)

@[simp]
theorem total_id : (id H).total = LinearMap.id :=
  total_ofTotal _ _ _

@[simp]
theorem arrow_id_self (S : Finset ι) : (id H).arrow S S = LinearMap.id := by
  simp [id, LinearMap.proj_comp_single_same]

theorem arrow_id_of_ne {S T : Finset ι} (h : S ≠ T) : (id H).arrow S T = 0 := by
  simpa [id] using LinearMap.proj_comp_single_ne (R := R) (φ := C) T S h.symm

/-- The composite of two maps of hypercubes, with components `∑_U G_{U,T} ∘ F_{S,U}`
(`TauCeti.ChainHypercube.Hom.arrow_comp`). -/
def comp (G : Hom H' H'') (F : Hom H H') : Hom H H'' :=
  ofTotal (G.total ∘ₗ F.total)
    (fun S T h ↦ by
      rw [total_def, total_def, LinearMap.ofBlocks_comp_ofBlocks,
        LinearMap.proj_comp_ofBlocks_comp_single]
      exact sum_comp_eq_zero_of_not_subset F.arrow_eq_zero G.arrow_eq_zero h)
    (by rw [← LinearMap.comp_assoc, G.total_comm, LinearMap.comp_assoc, F.total_comm,
      LinearMap.comp_assoc])

@[simp]
theorem total_comp (G : Hom H' H'') (F : Hom H H') : (G.comp F).total = G.total ∘ₗ F.total :=
  total_ofTotal _ _ _

/-- The components of a composite: `(G ∘ F)_{S,T} = ∑_U G_{U,T} ∘ F_{S,U}`. -/
@[simp]
theorem arrow_comp (G : Hom H' H'') (F : Hom H H') (S T : Finset ι) :
    (G.comp F).arrow S T = ∑ U, G.arrow U T ∘ₗ F.arrow S U := by
  simp [comp, LinearMap.proj_comp_comp_comp_single_eq_sum]

@[simp]
theorem id_comp (F : Hom H H') : (id H').comp F = F :=
  total_injective (by simp)

@[simp]
theorem comp_id (F : Hom H H') : F.comp (id H) = F :=
  total_injective (by simp)

theorem comp_assoc (K : Hom H'' H''') (G : Hom H' H'') (F : Hom H H') :
    (K.comp G).comp F = K.comp (G.comp F) :=
  total_injective (by simp [LinearMap.comp_assoc])

end Category

/-! ### Moving a negation across a map -/

section NegSwap

variable {R : Type*} [Semiring R] {C C' : Finset ι → Type*}
  [∀ S, AddCommGroup (C S)] [∀ S, Module R (C S)]
  [∀ S, AddCommGroup (C' S)] [∀ S, Module R (C' S)]
  {H : ChainHypercube R C} {H' : ChainHypercube R C'}

/-- **Moving a negation across a map of hypercubes**: the maps from `-H` to `H'` are the maps from
`H` to `-H'`, with the same components, since both relations say
`∑_U D'_{U,T} ∘ F_{S,U} + ∑_U F_{U,T} ∘ D_{S,U} = 0`. This moves the sign of a face map
(`TauCeti.ChainHypercube.faceMap`) from its source to its target, so that the maps between
consecutive layers of a hyperbox compose. -/
def negSwap : Hom (-H) H' ≃ Hom H (-H') where
  toFun F :=
    { arrow := F.arrow
      arrow_eq_zero := F.arrow_eq_zero
      sum_comp_arrow_eq_sum_arrow_comp_of_subset S T h := by
        simp only [arrow_neg, LinearMap.neg_comp, sum_neg_distrib]
        rw [F.sum_comp_arrow_eq_sum_arrow_comp_of_subset h]
        simp only [arrow_neg, LinearMap.comp_neg, sum_neg_distrib, neg_neg] }
  invFun F :=
    { arrow := F.arrow
      arrow_eq_zero := F.arrow_eq_zero
      sum_comp_arrow_eq_sum_arrow_comp_of_subset S T h := by
        simp only [arrow_neg, LinearMap.comp_neg, sum_neg_distrib]
        rw [← F.sum_comp_arrow_eq_sum_arrow_comp_of_subset h]
        simp only [arrow_neg, LinearMap.neg_comp, sum_neg_distrib, neg_neg] }
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem arrow_negSwap (F : Hom (-H) H') (S T : Finset ι) : (negSwap F).arrow S T = F.arrow S T :=
  (rfl)

@[simp]
theorem arrow_negSwap_symm (F : Hom H (-H')) (S T : Finset ι) :
    (negSwap.symm F).arrow S T = F.arrow S T :=
  (rfl)

end NegSwap

/-! ### Homotopies -/

section Homotopy

variable {R : Type*} [Semiring R] {C C' : Finset ι → Type*}
  [∀ S, AddCommGroup (C S)] [∀ S, Module R (C S)]
  [∀ S, AddCommGroup (C' S)] [∀ S, Module R (C' S)]
  {H : ChainHypercube R C} {H' : ChainHypercube R C'}

/-- A **homotopy** between two maps `F` and `G` of hypercubes: components `K_{S,T} : C S → C' T`,
vanishing unless `S ⊆ T`, such that
`F_{S,T} - G_{S,T} = ∑_U D'_{U,T} ∘ K_{S,U} + ∑_U K_{U,T} ∘ D_{S,U}` for all `S ⊆ T`. -/
@[ext]
structure Homotopy (F G : Hom H H') where
  /-- The component from the vertex `S` to the vertex `T`; it vanishes unless `S ⊆ T`. -/
  arrow (S T : Finset ι) : C S →ₗ[R] C' T
  arrow_eq_zero ⦃S T : Finset ι⦄ : ¬S ⊆ T → arrow S T = 0
  arrow_sub_arrow_of_subset ⦃S T : Finset ι⦄ : S ⊆ T →
    F.arrow S T - G.arrow S T = ∑ U, H'.arrow U T ∘ₗ arrow S U + ∑ U, arrow U T ∘ₗ H.arrow S U

namespace Homotopy

variable {F G E : Hom H H'}

/-- **The homotopy relation** for all vertices `S` and `T`. -/
theorem arrow_sub_arrow (K : Homotopy F G) (S T : Finset ι) :
    F.arrow S T - G.arrow S T =
      ∑ U, H'.arrow U T ∘ₗ K.arrow S U + ∑ U, K.arrow U T ∘ₗ H.arrow S U := by
  by_cases hST : S ⊆ T
  · exact K.arrow_sub_arrow_of_subset hST
  · rw [F.arrow_eq_zero hST, G.arrow_eq_zero hST, sub_zero,
      sum_comp_eq_zero_of_not_subset K.arrow_eq_zero H'.arrow_eq_zero hST,
      sum_comp_eq_zero_of_not_subset H.arrow_eq_zero K.arrow_eq_zero hST, add_zero]

/-- **The homotopy relation at a vertex**: `K_{S,S}` is a chain homotopy between the vertex maps
`F_{S,S}` and `G_{S,S}`, `F_{S,S} - G_{S,S} = D'_{S,S} ∘ K_{S,S} + K_{S,S} ∘ D_{S,S}`. -/
theorem arrow_sub_arrow_self (K : Homotopy F G) (S : Finset ι) :
    F.arrow S S - G.arrow S S = H'.arrow S S ∘ₗ K.arrow S S + K.arrow S S ∘ₗ H.arrow S S := by
  rw [K.arrow_sub_arrow, sum_comp_self K.arrow_eq_zero H'.arrow_eq_zero,
    sum_comp_self H.arrow_eq_zero K.arrow_eq_zero]

/-- The **total homotopy**: the linear map `Π S, C S → Π S, C' S` whose component from `S` to `T`
is `K_{S,T}`, assembled from the components by `LinearMap.ofBlocks`. -/
def total (K : Homotopy F G) : ((S : Finset ι) → C S) →ₗ[R] ((S : Finset ι) → C' S) :=
  LinearMap.ofBlocks K.arrow

/-- The total homotopy is the linear map assembled from the components by
`LinearMap.ofBlocks`. -/
theorem total_def (K : Homotopy F G) : K.total = LinearMap.ofBlocks K.arrow :=
  (rfl)

@[simp]
theorem total_apply (K : Homotopy F G) (x : (S : Finset ι) → C S) (T : Finset ι) :
    K.total x T = ∑ S, K.arrow S T (x S) :=
  LinearMap.ofBlocks_apply _ _ _

/-- The component of the total homotopy from `S` to `T` is `K_{S,T}`. -/
@[simp]
theorem proj_comp_total_comp_single [DecidableEq ι] (K : Homotopy F G) (S T : Finset ι) :
    LinearMap.proj T ∘ₗ K.total ∘ₗ LinearMap.single R C S = K.arrow S T :=
  LinearMap.proj_comp_ofBlocks_comp_single _ _ _

/-- A homotopy of hypercube maps is determined by its total homotopy. -/
theorem total_injective : Function.Injective (total : Homotopy F G → _) :=
  fun _ _ h ↦ Homotopy.ext (LinearMap.ofBlocks_injective h)

/-- **A homotopy of hypercube maps is a chain homotopy of total maps**:
`F - G = D' ∘ K + K ∘ D` on the total complexes. -/
theorem total_sub_total (K : Homotopy F G) :
    F.total - G.total = H'.total ∘ₗ K.total + K.total ∘ₗ H.total := by
  rw [Hom.total_def, Hom.total_def, total_def, ChainHypercube.total_def, ChainHypercube.total_def,
    LinearMap.ofBlocks_comp_ofBlocks, LinearMap.ofBlocks_comp_ofBlocks, ← LinearMap.ofBlocks_sub,
    ← LinearMap.ofBlocks_add]
  exact congrArg LinearMap.ofBlocks (funext₂ K.arrow_sub_arrow)

section OfTotal

variable [DecidableEq ι]

/-- The homotopy of hypercube maps whose components are those of a chain homotopy `k` between the
total maps, `F - G = D' ∘ k + k ∘ D`, whose component from `S` to `T` vanishes unless `S ⊆ T`. -/
def ofTotal (k : ((S : Finset ι) → C S) →ₗ[R] ((S : Finset ι) → C' S))
    (hk : ∀ ⦃S T : Finset ι⦄, ¬S ⊆ T → LinearMap.proj T ∘ₗ k ∘ₗ LinearMap.single R C S = 0)
    (hFG : F.total - G.total = H'.total ∘ₗ k + k ∘ₗ H.total) : Homotopy F G where
  arrow S T := LinearMap.proj T ∘ₗ k ∘ₗ LinearMap.single R C S
  arrow_eq_zero := hk
  arrow_sub_arrow_of_subset S T _ := by
    have h := congr(LinearMap.proj (R := R) T ∘ₗ $hFG ∘ₗ LinearMap.single R C S)
    simpa only [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.add_comp, LinearMap.comp_add,
      Hom.proj_comp_total_comp_single, LinearMap.proj_comp_comp_comp_single_eq_sum,
      ChainHypercube.proj_comp_total_comp_single] using h

variable (k : ((S : Finset ι) → C S) →ₗ[R] ((S : Finset ι) → C' S))
  (hk : ∀ ⦃S T : Finset ι⦄, ¬S ⊆ T → LinearMap.proj T ∘ₗ k ∘ₗ LinearMap.single R C S = 0)
  (hFG : F.total - G.total = H'.total ∘ₗ k + k ∘ₗ H.total)

@[simp]
theorem arrow_ofTotal (S T : Finset ι) :
    (ofTotal k hk hFG).arrow S T = LinearMap.proj T ∘ₗ k ∘ₗ LinearMap.single R C S :=
  (rfl)

@[simp]
theorem total_ofTotal : (ofTotal k hk hFG).total = k :=
  LinearMap.ofBlocks_proj_comp_comp_single k

end OfTotal

@[simp]
theorem ofTotal_total [DecidableEq ι] (K : Homotopy F G) :
    ofTotal K.total (fun S T h ↦ by simp [K.arrow_eq_zero h]) K.total_sub_total = K :=
  total_injective (total_ofTotal _ _ _)

/-- The zero homotopy from a map to itself. -/
def refl (F : Hom H H') : Homotopy F F where
  arrow _ _ := 0
  arrow_eq_zero _ _ _ := rfl
  arrow_sub_arrow_of_subset _ _ _ := by simp

@[simp]
theorem arrow_refl (F : Hom H H') (S T : Finset ι) : (refl F).arrow S T = 0 :=
  (rfl)

@[simp]
theorem total_refl (F : Hom H H') : (refl F).total = 0 :=
  LinearMap.ofBlocks_zero

/-- The negative of a homotopy from `F` to `G` is a homotopy from `G` to `F`. -/
def symm (K : Homotopy F G) : Homotopy G F where
  arrow S T := -K.arrow S T
  arrow_eq_zero S T h := by simp [K.arrow_eq_zero h]
  arrow_sub_arrow_of_subset S T _ := by
    rw [← neg_sub, K.arrow_sub_arrow S T, neg_add]
    simp [Finset.sum_neg_distrib]

@[simp]
theorem arrow_symm (K : Homotopy F G) (S T : Finset ι) : K.symm.arrow S T = -K.arrow S T :=
  (rfl)

@[simp]
theorem total_symm (K : Homotopy F G) : K.symm.total = -K.total :=
  LinearMap.ofBlocks_neg K.arrow

/-- The sum of a homotopy from `F` to `G` and one from `G` to `E` is a homotopy from `F` to `E`. -/
def trans (K : Homotopy F G) (L : Homotopy G E) : Homotopy F E where
  arrow S T := K.arrow S T + L.arrow S T
  arrow_eq_zero S T h := by simp [K.arrow_eq_zero h, L.arrow_eq_zero h]
  arrow_sub_arrow_of_subset S T _ := by
    rw [← sub_add_sub_cancel _ (G.arrow S T), K.arrow_sub_arrow S T, L.arrow_sub_arrow S T]
    simp only [LinearMap.comp_add, LinearMap.add_comp, Finset.sum_add_distrib]
    abel

@[simp]
theorem arrow_trans (K : Homotopy F G) (L : Homotopy G E) (S T : Finset ι) :
    (K.trans L).arrow S T = K.arrow S T + L.arrow S T :=
  (rfl)

@[simp]
theorem total_trans (K : Homotopy F G) (L : Homotopy G E) :
    (K.trans L).total = K.total + L.total :=
  LinearMap.ofBlocks_add K.arrow L.arrow

end Homotopy

end Homotopy

end Hom

end TauCeti.ChainHypercube
