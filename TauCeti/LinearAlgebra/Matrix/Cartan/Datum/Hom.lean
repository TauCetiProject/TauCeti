/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Basic
import TauCeti.LinearAlgebra.LinearIndependent.CosetCoordinates

/-!
# Morphisms of Cartan data

A compatible morphism of root data `(X, Y) → (X', Y')` consists of a map of weight lattices
`X' → X` and a map of coweight lattices `Y → Y'`, transpose to each other for the two pairings and
carrying roots to roots and coroots to coroots. These conditions say nothing about the central
directions: a central isogeny is such a morphism whose lattice maps are moreover injective with
finite cokernel, whereas a general morphism may, for instance, be zero between two rootless tori.
Because the pairings are perfect, the map of weights is determined by the map of coweights. This
file therefore defines a morphism of Cartan data `TauCeti.CartanDatum.Hom D D'` as a linear map
`Y → Y'` carrying `hᵢ` to `h'ᵢ`, under which each `α'ᵢ` pulls back to `αᵢ`, and which keeps the
symmetrizer; the map of weights is recovered as its transpose `TauCeti.CartanDatum.Hom.weightMap`.

The coweight lattice indexes the toral generators `K_y` of a quantized enveloping algebra, and a
morphism of data supplies what an assignment `K_y ↦ K_(f y)`, `Eᵢ ↦ Eᵢ`, `Fᵢ ↦ Fᵢ` of quantum
groups needs: it preserves the Cartan matrix (`TauCeti.CartanDatum.Hom.cartan_eq`), the pairing of
every root with every coweight (`TauCeti.CartanDatum.Hom.pairing_root_map`), the toral directions
(`TauCeti.CartanDatum.Hom.map_simpleTorus`) and the simple reflections
(`TauCeti.CartanDatum.Hom.map_coreflection`). Morphisms compose, functorially on weights and on
coweights.

## Main definitions

* `TauCeti.CartanDatum.Hom D D'`: morphisms of Cartan data with the same index type.
* `TauCeti.CartanDatum.Hom.weightMap`: the induced map `X' → X` of weight lattices.
* `TauCeti.CartanDatum.Hom.id` and `TauCeti.CartanDatum.Hom.comp`.
* `TauCeti.CartanDatum.Hom.inverse`: the inverse of a morphism that is bijective on coweights.

## Main results

* `TauCeti.CartanDatum.Hom.pairing_weightMap`: `⟨f^* λ', y⟩ = ⟨λ', f y⟩`, and
  `TauCeti.CartanDatum.Hom.eq_weightMap`: this characterizes `f^*`.
* `TauCeti.CartanDatum.Hom.isDominant_weightMap_iff`: `f^* λ` is dominant if and only if `λ` is.
* `TauCeti.CartanDatum.Hom.weightMap_root`: `f^* α'ᵢ = αᵢ`.
* `TauCeti.CartanDatum.Hom.weightMap_reflection`: `f^*` intertwines the reflections of weights.
* `TauCeti.CartanDatum.Hom.weightMap_comp`: `(g ∘ f)^* = f^* ∘ g^*`.
* `TauCeti.CartanDatum.Hom.weightMap_bijective`: `f^*` is bijective when `f` is.
* `TauCeti.CartanDatum.Hom.weightMap_injective_of_smul_mem_range`: `f^*` is injective when a nonzero
  integer kills the cokernel of `f`.
* `TauCeti.CartanDatum.Hom.exists_weightMap_section`: `f^*` has a section over its image that is
  compatible with adding integral combinations of simple roots.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §2.2 (root data).
-/

public section

namespace TauCeti

namespace CartanDatum

variable {ι X Y X' Y' X'' Y'' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] [AddCommGroup X''] [AddCommGroup Y'']

/-- A **morphism of Cartan data** `D → D'` with the same index type: a linear map of coweight
lattices `f : Y → Y'` with `f hᵢ = h'ᵢ` and `⟨α'ᵢ, f y⟩ = ⟨αᵢ, y⟩`, preserving the symmetrizer. Its
transpose `TauCeti.CartanDatum.Hom.weightMap : X' → X` carries `α'ᵢ` to `αᵢ`. -/
@[ext]
structure Hom (D : CartanDatum ι X Y) (D' : CartanDatum ι X' Y') where
  /-- The underlying map of coweight lattices. -/
  toLinearMap : Y →ₗ[ℤ] Y'
  map_coroot (i : ι) : toLinearMap (D.coroot i) = D'.coroot i
  pairing_root_map (i : ι) (y : Y) : D'.pairing (D'.root i) (toLinearMap y) = D.pairing (D.root i) y
  symmetrizer_eq : D'.symmetrizer = D.symmetrizer

namespace Hom

variable {D : CartanDatum ι X Y} {D' : CartanDatum ι X' Y'} {D'' : CartanDatum ι X'' Y''}

attribute [simp] map_coroot pairing_root_map

/-- The identity morphism of a Cartan datum. -/
def id (D : CartanDatum ι X Y) : Hom D D where
  toLinearMap := .id
  map_coroot _ := rfl
  pairing_root_map _ _ := rfl
  symmetrizer_eq := rfl

/-- The composite of two morphisms of Cartan data. -/
def comp (g : Hom D' D'') (f : Hom D D') : Hom D D'' where
  toLinearMap := g.toLinearMap ∘ₗ f.toLinearMap
  map_coroot i := by simp
  pairing_root_map i y := by simp
  symmetrizer_eq := g.symmetrizer_eq.trans f.symmetrizer_eq

-- `(rfl)`, not `rfl`: the bodies of `id` and `comp` are not exposed, and the parenthesised form
-- keeps these proofs out of the exported definitional-equality check.
@[simp]
lemma id_toLinearMap (D : CartanDatum ι X Y) : (Hom.id D).toLinearMap = .id := (rfl)

@[simp]
lemma comp_toLinearMap (g : Hom D' D'') (f : Hom D D') :
    (g.comp f).toLinearMap = g.toLinearMap ∘ₗ f.toLinearMap := (rfl)

@[simp]
lemma comp_id (f : Hom D D') : f.comp (Hom.id D) = f := by
  ext
  simp

@[simp]
lemma id_comp (f : Hom D D') : (Hom.id D').comp f = f := by
  ext
  simp

lemma comp_assoc {X''' Y''' : Type*} [AddCommGroup X'''] [AddCommGroup Y''']
    {D''' : CartanDatum ι X''' Y'''} (h : Hom D'' D''') (g : Hom D' D'') (f : Hom D D') :
    (h.comp g).comp f = h.comp (g.comp f) := by
  ext
  simp

variable (f : Hom D D')

include f in
/-- A morphism preserves the Cartan matrix. -/
lemma cartan_eq : D'.cartan = D.cartan := by
  ext i j
  rw [cartan_apply, ← f.map_coroot, f.pairing_root_map, pairing_root_coroot]

include f in
/-- A morphism preserves the Serre lengths. -/
lemma serreLength_eq (i j : ι) : D'.serreLength i j = D.serreLength i j := by
  rw [serreLength_def, serreLength_def, f.cartan_eq]

@[simp]
lemma map_simpleTorus (i : ι) : f.toLinearMap (D.simpleTorus i) = D'.simpleTorus i := by
  rw [simpleTorus_def, map_nsmul, f.map_coroot, simpleTorus_def, f.symmetrizer_eq]

/-- A morphism intertwines the simple reflections of the coweight lattices. -/
@[simp]
lemma map_coreflection (i : ι) (y : Y) :
    f.toLinearMap (D.coreflection i y) = D'.coreflection i (f.toLinearMap y) := by
  rw [coreflection_apply, coreflection_apply, map_sub, map_zsmul, f.map_coroot,
    f.pairing_root_map]

/-- The induced map of weight lattices `X' → X`: the transpose of `f` for the two perfect
pairings. -/
noncomputable def weightMap : X' →ₗ[ℤ] X :=
  D.pairing.toPerfPair.symm.toLinearMap ∘ₗ f.toLinearMap.dualMap ∘ₗ
    D'.pairing.toPerfPair.toLinearMap

/-- The defining property of the transpose: `⟨f^* λ', y⟩ = ⟨λ', f y⟩`. -/
@[simp]
lemma pairing_weightMap (x : X') (y : Y) :
    D.pairing (f.weightMap x) y = D'.pairing x (f.toLinearMap y) := by
  simp [weightMap]

/-- `f^* λ` and `λ` have the same values on the simple coroots. -/
@[simp]
lemma coweight_weightMap (lam : X') (i : ι) :
    D.coweight (f.weightMap lam) i = D'.coweight lam i := by
  rw [D.coweight_def, D'.coweight_def, f.pairing_weightMap, f.map_coroot]

/-- The weight `f^* λ` is dominant if and only if `λ` is. -/
@[simp]
lemma isDominant_weightMap_iff {lam : X'} :
    D.IsDominant (f.weightMap lam) ↔ D'.IsDominant lam := by
  simp only [isDominant_iff, coweight_weightMap]

/-- The transpose is the only map of weights adjoint to `f`. -/
lemma eq_weightMap {g : X' →ₗ[ℤ] X}
    (hg : ∀ x y, D.pairing (g x) y = D'.pairing x (f.toLinearMap y)) : g = f.weightMap := by
  ext x
  apply (LinearMap.IsPerfPair.bijective_left D.pairing).injective
  ext y
  rw [hg, pairing_weightMap]

@[simp]
lemma weightMap_root (i : ι) : f.weightMap (D'.root i) = D.root i := by
  apply (LinearMap.IsPerfPair.bijective_left D.pairing).injective
  ext y
  rw [pairing_weightMap, pairing_root_map]

/-- The transpose of a morphism carries an integral combination of simple roots to the same
combination. -/
@[simp]
lemma weightMap_linearCombination_root (c : ι →₀ ℤ) :
    f.weightMap (Finsupp.linearCombination ℤ D'.root c) = Finsupp.linearCombination ℤ D.root c := by
  simp only [LinearMap.map_finsupp_linearCombination, Function.comp_def, weightMap_root]

/-- The transpose of a morphism intertwines the simple reflections of the weight lattices. -/
@[simp]
lemma weightMap_reflection (i : ι) (x : X') :
    f.weightMap (D'.reflection i x) = D.reflection i (f.weightMap x) := by
  rw [reflection_apply, reflection_apply, map_sub, map_zsmul, weightMap_root, pairing_weightMap,
    f.map_coroot]

@[simp]
lemma weightMap_id : (Hom.id D).weightMap = .id :=
  ((Hom.id D).eq_weightMap (g := .id) fun _ _ ↦ rfl).symm

/-- Taking transposes is contravariant: `(g ∘ f)^* = f^* ∘ g^*`. -/
lemma weightMap_comp (g : Hom D' D'') : (g.comp f).weightMap = f.weightMap ∘ₗ g.weightMap :=
  ((g.comp f).eq_weightMap fun _ _ ↦ by simp).symm

/-- The transpose of a morphism with bijective map of coweights is bijective. -/
lemma weightMap_bijective (hf : Function.Bijective f.toLinearMap) :
    Function.Bijective f.weightMap :=
  (D'.pairing.toPerfPair.trans
    ((LinearEquiv.ofBijective f.toLinearMap hf).dualMap.trans D.pairing.toPerfPair.symm)).bijective

/-- The transpose of a morphism is injective if a nonzero integer kills the cokernel of the map of
coweights. -/
lemma weightMap_injective_of_smul_mem_range {m : ℤ} (hm : m ≠ 0)
    (h : ∀ y, m • y ∈ LinearMap.range f.toLinearMap) : Function.Injective f.weightMap := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  refine (LinearMap.IsPerfPair.bijective_left D'.pairing).injective (LinearMap.ext fun y ↦ ?_)
  obtain ⟨w, hw⟩ := h y
  have h0 := f.pairing_weightMap x w
  rw [hx, hw] at h0
  simpa [hm] using h0

/-- The transpose of a morphism `f : D → D'` of Cartan data has a section over its image that is
compatible with adding integral combinations of simple roots. -/
lemma exists_weightMap_section :
    ∃ s : X → X', ∀ x ∈ Set.range f.weightMap, f.weightMap (s x) = x ∧
      ∀ c : ι →₀ ℤ, s (x + Finsupp.linearCombination ℤ D.root c) =
        s x + Finsupp.linearCombination ℤ D'.root c := by
  obtain ⟨r, d, hrd, ht⟩ := D.linearIndependent_root.exists_coset_coordinates
  refine ⟨fun x ↦ Function.invFun f.weightMap (r x) + Finsupp.linearCombination ℤ D'.root (d x),
    fun x hx ↦ ⟨?_, fun c ↦ ?_⟩⟩
  · have hrx : r x ∈ Set.range f.weightMap := by
      obtain ⟨y, rfl⟩ := hx
      exact ⟨y - Finsupp.linearCombination ℤ D'.root (d (f.weightMap y)), by
        rw [map_sub, weightMap_linearCombination_root, sub_eq_iff_eq_add, hrd]⟩
    rw [map_add, weightMap_linearCombination_root, Function.invFun_eq hrx, hrd]
  · simp only [(ht x c).1, (ht x c).2, map_add, add_assoc]

/-- The **inverse of a morphism of Cartan data** whose map of coweight lattices is bijective. -/
noncomputable def inverse (hf : Function.Bijective f.toLinearMap) : Hom D' D where
  toLinearMap := (LinearEquiv.ofBijective f.toLinearMap hf).symm.toLinearMap
  map_coroot i := (LinearEquiv.ofBijective f.toLinearMap hf).symm_apply_eq.mpr (f.map_coroot i).symm
  pairing_root_map i y := by
    rw [← f.pairing_root_map, LinearEquiv.coe_toLinearMap]
    exact congrArg _ ((LinearEquiv.ofBijective f.toLinearMap hf).apply_symm_apply y)
  symmetrizer_eq := f.symmetrizer_eq.symm

-- `(rfl)`, not `rfl`, for the same reason as `id_toLinearMap`.
@[simp]
lemma inverse_toLinearMap (hf : Function.Bijective f.toLinearMap) :
    (f.inverse hf).toLinearMap = (LinearEquiv.ofBijective f.toLinearMap hf).symm.toLinearMap :=
  (rfl)

@[simp]
lemma inverse_comp (hf : Function.Bijective f.toLinearMap) : (f.inverse hf).comp f = .id D := by
  ext y
  simp

@[simp]
lemma comp_inverse (hf : Function.Bijective f.toLinearMap) : f.comp (f.inverse hf) = .id D' := by
  ext y
  simp

end Hom

end CartanDatum

end TauCeti
