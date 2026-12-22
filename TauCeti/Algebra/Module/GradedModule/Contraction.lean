/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import TauCeti.Algebra.Module.GradedModule.Internal

import TauCeti.Algebra.DirectSum.Supported

/-!
# The contraction of an internal grading

Let `M = ⨁ i, Mᵢ` be an internally graded module and let `f : κ → ι` be an injective map of index
types. The *contraction* of `M` along `f` is the submodule `⨁ j, M_(f j)`, graded by `κ`, with
`M_(f j)` in degree `j`. It is functorial in the linear maps that carry `Mᵢ` to `Nᵢ` for every `i`,
and it is exact on such maps. An operator that carries `M_(f j)` into `M_(f (g j))` for every `j`
acts on the contraction and there has the effect `j ↦ g j` on degrees.

The contraction of quantum group modules is of this kind: for a module graded by the weight lattice
`X` it is the sum of the weight spaces `M_(Lν)`, for `f ν = L ν`, and the divided powers `Eᵢ^(Lm)`,
which add `L m αᵢ` to the weight, act on it by adding `m αᵢ` to `ν`.

## Main definitions

* `TauCeti.InternalGrading.contractSubmodule`: the submodule `⨁ j, M_(f j)`.
* `TauCeti.InternalGrading.contract`: its grading by `κ`.
* `TauCeti.InternalGrading.contractMap`: the map of contractions induced by a linear map.

## Main results

* `TauCeti.InternalGrading.contractMap_mem_piece`: the effect on degrees.
* `TauCeti.InternalGrading.contractMap_id`, `TauCeti.InternalGrading.contractMap_comp`:
  contraction is functorial.
* `TauCeti.InternalGrading.exact_contractMap`: contraction is exact on maps that preserve degrees.
* `TauCeti.InternalGrading.contractMap_injective`: it preserves injective maps.
* `TauCeti.InternalGrading.contractMap_surjective`: it preserves surjective maps that preserve
  degrees.
-/

public section

open scoped DirectSum

namespace TauCeti.InternalGrading

variable {R M N P ι κ : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [AddCommMonoid P] [Module R P] [DecidableEq ι]

/-- The sum of the pieces `M_(f j)`, the underlying module of the contraction along `f`. -/
def contractSubmodule (G : InternalGrading R M ι) (f : κ → ι) : Submodule R M :=
  ⨆ j, G.piece (f j)

theorem contractSubmodule_eq_iSup (G : InternalGrading R M ι) (f : κ → ι) :
    G.contractSubmodule f = ⨆ j, G.piece (f j) :=
  (rfl)

theorem piece_le_contractSubmodule (G : InternalGrading R M ι) (f : κ → ι) (j : κ) :
    G.piece (f j) ≤ G.contractSubmodule f :=
  le_iSup (fun j => G.piece (f j)) j

/-- A vector lies in the contraction along `f` exactly when its components in the degrees outside
the range of `f` vanish. -/
theorem mem_contractSubmodule_iff (G : InternalGrading R M ι) (f : κ → ι) {x : M} :
    x ∈ G.contractSubmodule f ↔
      ∀ i, i ∉ Set.range f → (DirectSum.decompose G.piece x i : M) = 0 := by
  rw [← DirectSum.mem_iSup_iff_decompose_eq_zero G.piece (Set.range f), contractSubmodule,
    iSup_range' (fun i => G.piece i) f]

variable [DecidableEq κ]

private theorem decompose_coeAddMonoidHom (G : InternalGrading R M ι) {f : κ → ι}
    (hf : Function.Injective f)
    (φ : ⨁ j, (G.piece (f j)).comap (G.contractSubmodule f).subtype) (j : κ) :
    (DirectSum.decompose G.piece (DirectSum.coeAddMonoidHom
      (fun j => (G.piece (f j)).comap (G.contractSubmodule f).subtype) φ : M) (f j) : M) =
      φ j := by
  induction φ using DirectSum.induction_on with
  | zero => simp
  | of i x =>
    have hx : ((x : G.contractSubmodule f) : M) ∈ G.piece (f i) := x.property
    rw [DirectSum.coeAddMonoidHom_of]
    obtain rfl | hij := eq_or_ne i j
    · rw [DirectSum.decompose_of_mem_same _ hx, DirectSum.of_eq_same]
    · rw [DirectSum.decompose_of_mem_ne _ hx (hf.ne hij), DirectSum.of_eq_of_ne _ _ _ hij.symm]
      simp
  | add x y hx hy => simp [hx, hy]

/-- The contraction of an internal grading along an injective map `f`: the submodule
`⨁ j, M_(f j)`, with `M_(f j)` in degree `j`. -/
noncomputable def contract (G : InternalGrading R M ι) {f : κ → ι} (hf : Function.Injective f) :
    InternalGrading R (G.contractSubmodule f) κ where
  piece j := (G.piece (f j)).comap (G.contractSubmodule f).subtype
  isInternal := by
    refine ⟨fun φ ψ h => DFinsupp.ext fun j => Subtype.ext (Subtype.ext ?_), fun x => ?_⟩
    · rw [← decompose_coeAddMonoidHom G hf φ j, h, decompose_coeAddMonoidHom G hf ψ j]
    · obtain ⟨x, hx⟩ := x
      induction hx using Submodule.iSup_induction' with
      | mem j x hx =>
        exact ⟨DirectSum.of _ j ⟨⟨x, G.piece_le_contractSubmodule f j hx⟩, hx⟩,
          DirectSum.coeAddMonoidHom_of _ _ _⟩
      | zero => exact ⟨0, map_zero _⟩
      | add x y _ _ hx hy =>
        obtain ⟨φ, hφ⟩ := hx
        obtain ⟨ψ, hψ⟩ := hy
        exact ⟨φ + ψ, by rw [map_add, hφ, hψ]; rfl⟩

@[simp]
theorem mem_contract_piece (G : InternalGrading R M ι) {f : κ → ι} (hf : Function.Injective f)
    {j : κ} {x : G.contractSubmodule f} :
    x ∈ (G.contract hf).piece j ↔ (x : M) ∈ G.piece (f j) :=
  Iff.rfl

/-- The components of a vector of the contraction are its components in `M`. -/
@[simp]
theorem coe_decompose_contract (G : InternalGrading R M ι) {f : κ → ι}
    (hf : Function.Injective f) (x : G.contractSubmodule f) (j : κ) :
    ((DirectSum.decompose (G.contract hf).piece x j : G.contractSubmodule f) : M) =
      DirectSum.decompose G.piece (x : M) (f j) := by
  induction x using DirectSum.Decomposition.inductionOn (G.contract hf).piece with
  | zero => simp
  | @homogeneous i x =>
    have hx := (G.mem_contract_piece hf).1 x.property
    obtain rfl | hij := eq_or_ne i j
    · rw [DirectSum.decompose_of_mem_same _ x.property, DirectSum.decompose_of_mem_same _ hx]
    · rw [DirectSum.decompose_of_mem_ne _ x.property hij,
        DirectSum.decompose_of_mem_ne _ hx (hf.ne hij), Submodule.coe_zero]
  | add x y hx hy => simp [hx, hy]

/-! ### Maps -/

section Map

omit [DecidableEq κ]

variable {κ' ι' : Type*} [DecidableEq ι'] {G : InternalGrading R M ι} {H : InternalGrading R N ι'}
  {f : κ → ι} {f' : κ' → ι'}

/-- The map of contractions induced by a linear map `φ : M → N` that carries every piece `M_(f j)`
into the contraction of `N`. -/
def contractMap (φ : M →ₗ[R] N) (hφ : ∀ j, G.piece (f j) ≤ (H.contractSubmodule f').comap φ) :
    G.contractSubmodule f →ₗ[R] H.contractSubmodule f' :=
  φ.restrict fun _ hx => iSup_le hφ hx

@[simp]
theorem coe_contractMap (φ : M →ₗ[R] N)
    (hφ : ∀ j, G.piece (f j) ≤ (H.contractSubmodule f').comap φ) (x : G.contractSubmodule f) :
    (contractMap φ hφ x : N) = φ x :=
  (rfl)

/-- The identity of `M` induces the identity of the contraction. -/
@[simp]
theorem contractMap_id
    (h : ∀ j, G.piece (f j) ≤ (G.contractSubmodule f).comap (LinearMap.id : M →ₗ[R] M)) :
    contractMap LinearMap.id h = LinearMap.id :=
  (rfl)

/-- The map of contractions induced by a composite is the composite of the induced maps. -/
theorem contractMap_comp {κ'' ι'' : Type*} [DecidableEq ι''] {K : InternalGrading R P ι''}
    {f'' : κ'' → ι''} {φ : M →ₗ[R] N} {ψ : N →ₗ[R] P}
    (hφ : ∀ j, G.piece (f j) ≤ (H.contractSubmodule f').comap φ)
    (hψ : ∀ j, H.piece (f' j) ≤ (K.contractSubmodule f'').comap ψ)
    (h : ∀ j, G.piece (f j) ≤ (K.contractSubmodule f'').comap (ψ ∘ₗ φ)) :
    contractMap (ψ ∘ₗ φ) h = contractMap ψ hψ ∘ₗ contractMap φ hφ :=
  (rfl)

/-- If `φ` carries `M_(f j)` into `N_(f' j')`, the induced map of contractions carries degree `j`
into degree `j'`. -/
theorem contractMap_mem_piece [DecidableEq κ] [DecidableEq κ'] (hf : Function.Injective f)
    (hf' : Function.Injective f') {φ : M →ₗ[R] N}
    (hφ : ∀ j, G.piece (f j) ≤ (H.contractSubmodule f').comap φ) {j : κ} {j' : κ'}
    (h : G.piece (f j) ≤ (H.piece (f' j')).comap φ) {x : G.contractSubmodule f}
    (hx : x ∈ (G.contract hf).piece j) : contractMap φ hφ x ∈ (H.contract hf').piece j' :=
  h hx

/-- The contraction of an injective map is injective. -/
theorem contractMap_injective {φ : M →ₗ[R] N}
    (hφ : ∀ j, G.piece (f j) ≤ (H.contractSubmodule f').comap φ) (h : Function.Injective φ) :
    Function.Injective (contractMap φ hφ) := fun _ _ hxy =>
  Subtype.ext (h (congrArg Subtype.val hxy))

end Map

/-! ### Maps that preserve degrees -/

section Homogeneous

omit [DecidableEq κ]

variable {G : InternalGrading R M ι} {H : InternalGrading R N ι} {K : InternalGrading R P ι}

/-- A map that preserves degrees carries the contraction into the contraction. -/
theorem piece_le_comap_contractSubmodule {φ : M →ₗ[R] N} (hφ : ∀ i, G.piece i ≤ (H.piece i).comap φ)
    (f : κ → ι) (j : κ) : G.piece (f j) ≤ (H.contractSubmodule f).comap φ := fun _ hx =>
  H.piece_le_contractSubmodule f j (hφ _ hx)

/-- A vector of the contraction of `N` in the image of a degree-preserving map `φ` is the image of a
vector of the contraction of `M`. -/
private theorem exists_mem_contractSubmodule {φ : M →ₗ[R] N}
    (hφ : ∀ i, G.piece i ≤ (H.piece i).comap φ) (f : κ → ι) (x : M)
    (hx : φ x ∈ H.contractSubmodule f) : ∃ y ∈ G.contractSubmodule f, φ y = φ x := by
  have hG : G.contractSubmodule f = ⨆ i : Set.range f, G.piece i := (iSup_range' _ f).symm
  have hH : H.contractSubmodule f = ⨆ i : Set.range f, H.piece i := (iSup_range' _ f).symm
  refine ⟨DirectSum.supportedProj G.piece (Set.range f) x,
    hG ▸ DirectSum.supportedProj_mem_iSup _ _ _, ?_⟩
  rw [hH] at hx
  rw [DirectSum.map_supportedProj φ (e := id) (fun i x hx => hφ i hx) (fun _ => Iff.rfl) x]
  exact DirectSum.supportedProj_eq_self hx

/-- The contraction of a surjective degree-preserving map is surjective. -/
theorem contractMap_surjective {φ : M →ₗ[R] N} (hφ : ∀ i, G.piece i ≤ (H.piece i).comap φ)
    (h : Function.Surjective φ) (f : κ → ι) :
    Function.Surjective (contractMap φ (piece_le_comap_contractSubmodule hφ f)) := by
  rintro ⟨y, hy⟩
  obtain ⟨x, rfl⟩ := h y
  obtain ⟨z, hz, hzx⟩ := exists_mem_contractSubmodule hφ f x hy
  exact ⟨⟨z, hz⟩, Subtype.ext hzx⟩

/-- **Contraction is exact** on maps that preserve degrees. -/
theorem exact_contractMap {φ : M →ₗ[R] N} {ψ : N →ₗ[R] P}
    (hφ : ∀ i, G.piece i ≤ (H.piece i).comap φ) (hψ : ∀ i, H.piece i ≤ (K.piece i).comap ψ)
    (h : Function.Exact φ ψ) (f : κ → ι) :
    Function.Exact (contractMap φ (piece_le_comap_contractSubmodule hφ f))
      (contractMap ψ (piece_le_comap_contractSubmodule hψ f)) := by
  rintro ⟨y, hy⟩
  refine ⟨fun h0 => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := (h y).1 (congrArg Subtype.val h0)
    obtain ⟨z, hz, hzx⟩ := exists_mem_contractSubmodule hφ f x hy
    exact ⟨⟨z, hz⟩, Subtype.ext hzx⟩
  · rintro ⟨x, hx⟩
    exact Subtype.ext ((h y).2 ⟨x, congrArg Subtype.val hx⟩)

end Homogeneous

end TauCeti.InternalGrading
