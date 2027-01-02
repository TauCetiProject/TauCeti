/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Hom
public import TauCeti.Algebra.Coalgebra.Subcomodule.Basic

/-!
# Inverse images of subcomodules

This file adds inverse images of subcomodules under comodule morphisms. If
`f : M → N` is a morphism of right comodules and `B ≤ N` is a subcomodule, then
`B.comap f` has underlying submodule `B.toSubmodule.comap f`. Stability under the
coaction follows because tensoring with the flat `R`-module `C` preserves the kernel of
the composite `M → N → N / B`.

Subobjects of representations need both images and inverse images: kernels,
finite-subcomodule constructions and the dictionary between representations and comodules
are built from them.

## Main declarations

* `TauCeti.Subcomodule.comap`: inverse image of a subcomodule under a comodule morphism.
* `TauCeti.Subcomodule.mem_comap`, `comap_toSubmodule`: characteristic API.
* `TauCeti.Subcomodule.map_le_iff_le_comap`, `gc_map_comap`: the usual image/preimage
  Galois connection.
* `TauCeti.Subcomodule.map_comap_eq_of_surjective`: a surjective morphism maps the inverse image
  of a subcomodule onto it.
* `TauCeti.Subcomodule.comap_bot_toSubmodule`: the bottom inverse image as a kernel.
* `TauCeti.Comodule.Hom.map_ker_of_comp_eq`: a surjective morphism maps kernels onto kernels in a
  commutative square whose other side is injective.
* `TauCeti.Comodule.Hom.ker_finite`: kernels in noetherian modules are finite.
* `TauCeti.Comodule.Hom.eigenspace`: an eigenspace of a comodule endomorphism, as a
  subcomodule.

## References

The construction is the standard inverse image of a subcomodule; see Sweedler,
*Hopf Algebras*, Chapter 2. The exactness step reuses Mathlib's
`Module.Flat.rTensor_exact` and `LinearMap.exact_subtype_ker_map`.
-/

public section

open scoped TensorProduct

namespace TauCeti

universe u v w x y

variable {R : Type u} {C : Type v} {M : Type w} {N : Type x}
variable [CommRing R]
variable [AddCommMonoid C] [Module R C] [Coalgebra R C] [Module.Flat R C]
variable [AddCommMonoid M] [Module R M] [Comodule R C M]
variable [AddCommMonoid N] [Module R N] [Comodule R C N]

namespace Subcomodule

private theorem coact_mem_range_comap_toLinearMap (f : Comodule.Hom R C M N) (B : Subcomodule R C N)
    {m : M} (hm : m ∈ B.toSubmodule.comap f.toLinearMap) :
    Comodule.coact (R := R) (C := C) (M := M) m ∈
      LinearMap.range
        (TensorProduct.map (B.toSubmodule.comap f.toLinearMap).subtype
          (LinearMap.id : C →ₗ[R] C)) := by
  let : AddCommGroup C := Module.addCommMonoidToAddCommGroup R (M := C)
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup R (M := M)
  let : AddCommGroup N := Module.addCommMonoidToAddCommGroup R (M := N)
  -- Flatness identifies tensors of the inverse image with the kernel of the tensor map.
  have hexact := Module.Flat.rTensor_exact C
    (LinearMap.exact_subtype_ker_map (B.toSubmodule.mkQ.comp f.toLinearMap))
  have hker : LinearMap.ker (B.toSubmodule.mkQ.comp f.toLinearMap) =
      B.toSubmodule.comap f.toLinearMap := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  rw [← LinearMap.rTensor_def, ← hker, ← hexact.linearMap_ker_eq, LinearMap.mem_ker]
  rw [LinearMap.rTensor_comp_apply]
  simp only [LinearMap.rTensor_def, Comodule.Hom.map_coact_apply]
  rcases B.coact_mem hm with ⟨t, ht⟩
  simp only [Comodule.Hom.coe_toLinearMap] at ht
  rw [← ht]
  -- The quotient uses the derived additive-group instances, whereas `coact_mem` uses the
  -- original monoid instances; this converts their tensor-map wrappers to `rTensor`.
  change LinearMap.rTensor C B.carrier.mkQ
    (LinearMap.rTensor C B.carrier.subtype t) = 0
  rw [← LinearMap.mem_ker, rTensor_mkQ]
  exact LinearMap.mem_range_self (LinearMap.rTensor C B.carrier.subtype) t

/-- The inverse image of a subcomodule under a comodule morphism. -/
@[expose] def comap (B : Subcomodule R C N) (f : Comodule.Hom R C M N) : Subcomodule R C M where
  carrier := B.toSubmodule.comap f.toLinearMap
  coact_mem' := by
    intro m hm
    exact coact_mem_range_comap_toLinearMap f B hm

/-- The underlying submodule of an inverse-image subcomodule is the inverse image of the
underlying submodule. -/
@[simp]
theorem comap_toSubmodule (B : Subcomodule R C N) (f : Comodule.Hom R C M N) :
    (B.comap f).toSubmodule = B.toSubmodule.comap f.toLinearMap :=
  rfl

/-- Membership in an inverse-image subcomodule. -/
@[simp]
theorem mem_comap {B : Subcomodule R C N} {f : Comodule.Hom R C M N} {m : M} :
    m ∈ B.comap f ↔ f m ∈ B :=
  Iff.rfl

/-- The inverse-image construction is monotone in the target subcomodule. -/
theorem comap_mono (f : Comodule.Hom R C M N) {B D : Subcomodule R C N} (hBD : B ≤ D) :
    B.comap f ≤ D.comap f := by
  intro m hm
  exact hBD hm

/-- The inverse image of the top subcomodule is top. -/
@[simp]
theorem comap_top (f : Comodule.Hom R C M N) : (⊤ : Subcomodule R C N).comap f = ⊤ := by
  ext m
  simp

/-- The underlying submodule of the inverse image of the bottom subcomodule is the kernel. -/
@[simp]
theorem comap_bot_toSubmodule (f : Comodule.Hom R C M N) :
    ((⊥ : Subcomodule R C N).comap f).toSubmodule = LinearMap.ker f.toLinearMap := by
  ext m
  simp [LinearMap.mem_ker]

/-- Images are left adjoint to inverse images for subcomodules. -/
theorem map_le_iff_le_comap {A : Subcomodule R C M} {B : Subcomodule R C N}
    {f : Comodule.Hom R C M N} :
    A.map f ≤ B ↔ A ≤ B.comap f := by
  rw [map_le_iff]
  rfl

/-- The image construction is left adjoint to inverse image for subcomodules. -/
theorem gc_map_comap (f : Comodule.Hom R C M N) :
    GaloisConnection
      (fun A : Subcomodule R C M => A.map f)
      (fun B : Subcomodule R C N => B.comap f) := fun _ _ =>
  map_le_iff_le_comap

/-- A subcomodule is contained in the inverse image of its image. -/
theorem le_comap_map (A : Subcomodule R C M) (f : Comodule.Hom R C M N) :
    A ≤ (A.map f).comap f :=
  (gc_map_comap f).le_u_l A

/-- A subcomodule is contained in the inverse image of the image of a larger subcomodule. -/
theorem le_comap_map_of_le {A D : Subcomodule R C M} (hAD : A ≤ D) (f : Comodule.Hom R C M N) :
    A ≤ (D.map f).comap f := by
  rw [← map_le_iff_le_comap]
  exact map_mono f hAD

/-- The image of the inverse image of a subcomodule is contained in the subcomodule. -/
theorem map_comap_le (B : Subcomodule R C N) (f : Comodule.Hom R C M N) :
    (B.comap f).map f ≤ B := by
  exact (gc_map_comap f).l_u_le B

/-- The image of the inverse image of a subcomodule under a surjective comodule morphism is the
subcomodule itself. -/
theorem map_comap_eq_of_surjective {f : Comodule.Hom R C M N} (hf : Function.Surjective f)
    (B : Subcomodule R C N) : (B.comap f).map f = B := by
  refine le_antisymm (map_comap_le B f) fun n hn ↦ ?_
  obtain ⟨m, rfl⟩ := hf n
  exact mem_map_of_mem f (mem_comap.mpr hn)

/-- Inverse images compose contravariantly with comodule morphisms. -/
@[simp]
theorem comap_comap {P : Type y} [AddCommMonoid P] [Module R P] [Comodule R C P]
    (B : Subcomodule R C P) (f : Comodule.Hom R C M N) (g : Comodule.Hom R C N P) :
    (B.comap g).comap f = B.comap (g.comp f) := by
  ext m
  rfl

/-- The inverse image along the identity comodule morphism is the original subcomodule. -/
theorem comap_id (B : Subcomodule R C M) :
    B.comap (Comodule.Hom.id R C M) = B := by
  ext m
  rfl

end Subcomodule

namespace Comodule

namespace Hom

/-- The kernel of a comodule morphism as a subcomodule of the domain. -/
def ker (f : Hom R C M N) : Subcomodule R C M :=
  (⊥ : Subcomodule R C N).comap f

/-- The underlying submodule of the kernel subcomodule is the linear-map kernel. -/
@[simp]
theorem ker_toSubmodule (f : Hom R C M N) :
    (ker (R := R) (C := C) f).toSubmodule = LinearMap.ker f.toLinearMap :=
  Subcomodule.comap_bot_toSubmodule f

/-- The kernel of a comodule morphism out of a noetherian module is finitely generated as an
`R`-module. -/
theorem ker_finite (f : Hom R C M N) [IsNoetherian R M] :
    Module.Finite R (ker (R := R) (C := C) f).toSubmodule := by
  exact (ker (R := R) (C := C) f).finite

/-- Membership in the kernel subcomodule is vanishing under the morphism. -/
@[simp]
theorem mem_ker {f : Hom R C M N} {m : M} :
    m ∈ ker (R := R) (C := C) f ↔ f m = 0 := by
  rw [← Subcomodule.mem_toSubmodule, ker_toSubmodule, LinearMap.mem_ker]
  rfl

/-- If `p ∘ q = a ∘ f` with `f` surjective and `p` injective, then `f` maps the kernel of `q` onto
the kernel of `a`. -/
theorem map_ker_of_comp_eq {P Q : Type*} [AddCommMonoid P] [Module R P] [Comodule R C P]
    [AddCommMonoid Q] [Module R Q] [Comodule R C Q] {f : Hom R C M N} {a : Hom R C N Q}
    {q : Hom R C M P} {p : Hom R C P Q} (hf : Function.Surjective f) (hp : Function.Injective p)
    (h : p.comp q = a.comp f) : q.ker.map f = a.ker := by
  have hker : q.ker = a.ker.comap f := SetLike.ext fun m ↦ by
    rw [Subcomodule.mem_comap, mem_ker, mem_ker, ← comp_apply, ← h, comp_apply,
      map_eq_zero_iff p hp]
  rw [hker, Subcomodule.map_comap_eq_of_surjective hf]

/-- A subcomodule is contained in the kernel exactly when the morphism vanishes on it. -/
theorem le_ker_iff {f : Hom R C M N} {A : Subcomodule R C M} :
    A ≤ ker (R := R) (C := C) f ↔ ∀ ⦃m⦄, m ∈ A → f m = 0 := by
  constructor
  · intro h m hm
    exact mem_ker.mp (h hm)
  · intro h m hm
    exact mem_ker.mpr (h hm)

end Hom

section Eigenspace

variable {V : Type*} [AddCommGroup V] [Module R V] [Comodule R C V]

namespace Hom

/-- An eigenspace of a comodule endomorphism, over a flat coalgebra, is a subcomodule: the
kernel of the comodule endomorphism `f - μ`. -/
def eigenspace (f : Hom R C V V) (μ : R) : Subcomodule R C V :=
  ker (f + (-μ) • Hom.id R C V)

/-- The underlying submodule of an eigenspace subcomodule is the eigenspace of the underlying
linear map. -/
@[simp]
theorem eigenspace_toSubmodule (f : Hom R C V V) (μ : R) :
    (f.eigenspace μ).toSubmodule = Module.End.eigenspace f.toLinearMap μ := by
  rw [eigenspace, Module.End.eigenspace_def]
  simp [sub_eq_add_neg, Module.End.one_eq_id]

/-- Membership in an eigenspace subcomodule. -/
@[simp]
theorem mem_eigenspace_iff {f : Hom R C V V} {μ : R} {v : V} :
    v ∈ f.eigenspace μ ↔ f v = μ • v := by
  rw [← Subcomodule.mem_toSubmodule, eigenspace_toSubmodule, Module.End.mem_eigenspace_iff,
    coe_toLinearMap]

end Hom

end Eigenspace

end Comodule

/-- A comodule morphism is determined by its value on a vector contained in no proper
subcomodule. -/
theorem Subcomodule.injective_apply_of_forall_eq_top
    {m : M} (hm : ∀ P : Subcomodule R C M, m ∈ P → P = ⊤) :
    Function.Injective (fun f : Comodule.Hom R C M N ↦ f m) := by
  intro f g h
  let _ : AddCommGroup N := Module.addCommMonoidToAddCommGroup R
  change f m = g m at h
  have hk := hm (f + (-1 : R) • g).ker (Comodule.Hom.mem_ker.mpr (by simp [h]))
  refine Comodule.Hom.ext fun n ↦ ?_
  have hn := Comodule.Hom.mem_ker.mp (show n ∈ (f + (-1 : R) • g).ker from
    hk.symm ▸ Subcomodule.mem_top n)
  simpa [add_neg_eq_zero] using hn

end TauCeti
