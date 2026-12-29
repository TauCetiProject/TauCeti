/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Data.Set.Function
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# Composing local diffeomorphisms with diffeomorphisms

Precomposing or postcomposing a map with a `C^n` diffeomorphism preserves and reflects being a
`C^m` local diffeomorphism (`m ≤ n`), at a point, on a set, or globally. These equivalences mirror
Mathlib's `Diffeomorph.contMDiffAt_comp_diffeomorph_iff` family and require neither `IsManifold`
nor boundarylessness hypotheses.

## Main results

* `Diffeomorph.isLocalDiffeomorph_of_le`: a `C^n` diffeomorphism is a `C^m` local diffeomorphism
  for `m ≤ n`.
* `Diffeomorph.isLocalDiffeomorphAt_comp_diffeomorph_iff`,
  `Diffeomorph.isLocalDiffeomorphOn_comp_diffeomorph_iff`,
  `Diffeomorph.isLocalDiffeomorph_comp_diffeomorph_iff`: precomposing with a diffeomorphism.
* `Diffeomorph.isLocalDiffeomorphAt_diffeomorph_comp_iff`,
  `Diffeomorph.isLocalDiffeomorphOn_diffeomorph_comp_iff`,
  `Diffeomorph.isLocalDiffeomorph_diffeomorph_comp_iff`: postcomposing with a diffeomorphism.
* `IsLocalDiffeomorphAt.of_comp_diffeomorph_eq`: transporting `IsLocalDiffeomorphAt` along an
  intertwining equation `f ∘ e₁ = e₂ ∘ g` with diffeomorphisms `e₁`, `e₂`.
* `Diffeomorph.exists_isLocalDiffeomorph_injective_subset_image_of_image_subset`: pulling an
  injective local diffeomorphism with range in `U` back along a diffeomorphism which is the identity
  outside a subset of `U`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 2.
-/

public section

open Set
open scoped Manifold ContDiff

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {H'' : Type*} [TopologicalSpace H'']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F H'} {K : ModelWithCorners 𝕜 G H''}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  {n m : ℕ∞ω}

/-- A `C^n` diffeomorphism is a `C^m` local diffeomorphism for every `m ≤ n`. -/
theorem isLocalDiffeomorph_of_le (h : M ≃ₘ^n⟮I, J⟯ N) (hm : m ≤ n) :
    IsLocalDiffeomorph I J m h :=
  h.isLocalDiffeomorph.of_le hm

/-- Precomposing a map with a `C^n` diffeomorphism `h` is a `C^m` local diffeomorphism at `x`,
for `m ≤ n`, if and only if the map is a `C^m` local diffeomorphism at `h x`. -/
@[simp]
theorem isLocalDiffeomorphAt_comp_diffeomorph_iff (h : M ≃ₘ^n⟮I, J⟯ N) {f : N → P} {x : M}
    (hm : m ≤ n) :
    IsLocalDiffeomorphAt I K m (f ∘ h) x ↔ IsLocalDiffeomorphAt J K m f (h x) :=
  (h.isLocalDiffeomorph_of_le hm x).comp_iff_right

/-- Precomposing a map with a `C^n` diffeomorphism `h` is a `C^m` local diffeomorphism on `s`,
for `m ≤ n`, if and only if the map is a `C^m` local diffeomorphism on `h.symm ⁻¹' s`. -/
@[simp]
theorem isLocalDiffeomorphOn_comp_diffeomorph_iff (h : M ≃ₘ^n⟮I, J⟯ N) {f : N → P} {s : Set M}
    (hm : m ≤ n) :
    IsLocalDiffeomorphOn I K m (f ∘ h) s ↔ IsLocalDiffeomorphOn J K m f (h.symm ⁻¹' s) := by
  constructor
  · rintro hf ⟨y, hy⟩
    simpa only [h.apply_symm_apply] using
      (h.isLocalDiffeomorphAt_comp_diffeomorph_iff (f := f) (x := h.symm y) hm).1
        (hf ⟨h.symm y, hy⟩)
  · rintro hf ⟨x, hx⟩
    exact (h.isLocalDiffeomorphAt_comp_diffeomorph_iff (f := f) (x := x) hm).2
      (hf ⟨h x, by simpa only [mem_preimage, h.symm_apply_apply] using hx⟩)

/-- Precomposing a map with a `C^n` diffeomorphism `h` is a `C^m` local diffeomorphism, for
`m ≤ n`, if and only if the map is a `C^m` local diffeomorphism. -/
@[simp]
theorem isLocalDiffeomorph_comp_diffeomorph_iff (h : M ≃ₘ^n⟮I, J⟯ N) {f : N → P} (hm : m ≤ n) :
    IsLocalDiffeomorph I K m (f ∘ h) ↔ IsLocalDiffeomorph J K m f :=
  h.toEquiv.forall_congr fun _ ↦ h.isLocalDiffeomorphAt_comp_diffeomorph_iff hm

/-- Postcomposing a map with a `C^n` diffeomorphism `h` is a `C^m` local diffeomorphism at `x`,
for `m ≤ n`, if and only if the map is a `C^m` local diffeomorphism at `x`. -/
@[simp]
theorem isLocalDiffeomorphAt_diffeomorph_comp_iff (h : M ≃ₘ^n⟮I, J⟯ N) {f : P → M} (hm : m ≤ n)
    {x : P} :
    IsLocalDiffeomorphAt K J m (h ∘ f) x ↔ IsLocalDiffeomorphAt K I m f x := by
  refine ⟨fun hhf ↦ hhf.of_comp_left (h.isLocalDiffeomorph_of_le hm (f x)) ?_,
    fun hf ↦ hf.comp (hg := h.isLocalDiffeomorph_of_le hm (f x))⟩
  exact (h.toHomeomorph.comp_continuousAt_iff f x).1 hhf.contMDiffAt.continuousAt

/-- Postcomposing a map with a `C^n` diffeomorphism `h` is a `C^m` local diffeomorphism on `s`,
for `m ≤ n`, if and only if the map is a `C^m` local diffeomorphism on `s`. -/
@[simp]
theorem isLocalDiffeomorphOn_diffeomorph_comp_iff (h : M ≃ₘ^n⟮I, J⟯ N) {f : P → M} (hm : m ≤ n)
    {s : Set P} :
    IsLocalDiffeomorphOn K J m (h ∘ f) s ↔ IsLocalDiffeomorphOn K I m f s :=
  forall_congr' fun _ ↦ h.isLocalDiffeomorphAt_diffeomorph_comp_iff hm

/-- Postcomposing a map with a `C^n` diffeomorphism `h` is a `C^m` local diffeomorphism, for
`m ≤ n`, if and only if the map is a `C^m` local diffeomorphism. -/
@[simp]
theorem isLocalDiffeomorph_diffeomorph_comp_iff (h : M ≃ₘ^n⟮I, J⟯ N) {f : P → M} (hm : m ≤ n) :
    IsLocalDiffeomorph K J m (h ∘ f) ↔ IsLocalDiffeomorph K I m f :=
  forall_congr' fun _ ↦ h.isLocalDiffeomorphAt_diffeomorph_comp_iff hm

/-- Transporting `IsLocalDiffeomorphAt` along an intertwining equation `f ∘ e₁ = e₂ ∘ g` with `C^n`
diffeomorphisms `e₁`, `e₂` (`m ≤ n`). -/
theorem _root_.IsLocalDiffeomorphAt.of_comp_diffeomorph_eq
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
    {H''' : Type*} [TopologicalSpace H'''] {K' : ModelWithCorners 𝕜 E'' H'''}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H''' Q]
    {f : N → P} {g : M → Q} {x : M}
    (hg : IsLocalDiffeomorphAt I K' m g x)
    (e₁ : M ≃ₘ^n⟮I, J⟯ N) (e₂ : Q ≃ₘ^n⟮K', K⟯ P) (hm : m ≤ n)
    (hcomp : f ∘ e₁ = e₂ ∘ g) :
    IsLocalDiffeomorphAt J K m f (e₁ x) :=
  (e₁.isLocalDiffeomorphAt_comp_diffeomorph_iff hm).1
    (hcomp ▸ (e₂.isLocalDiffeomorphAt_diffeomorph_comp_iff hm).2 hg)

/-- **Pulling an embedded ball back along a diffeomorphism.** Let `h` be a `C^n` diffeomorphism of
`M` fixing every point outside a set `C ⊆ U`, and let `f` be an injective `C^m` local
diffeomorphism (`m ≤ n`) with range in `U`. If `h` maps `A` into `f '' S`, then some injective
`C^m` local diffeomorphism (for instance `h.symm ∘ f`) has range in `U` and image of `S`
containing `A`. -/
theorem exists_isLocalDiffeomorph_injective_subset_image_of_image_subset (h : M ≃ₘ^n⟮I, I⟯ M)
    {f : P → M} (hm : m ≤ n) (hf : IsLocalDiffeomorph K I m f) (hfi : Function.Injective f)
    {C U : Set M} (hCU : C ⊆ U) (hC : ∀ x ∉ C, h x = x) (hfU : range f ⊆ U) {A : Set M}
    {S : Set P} (hA : h '' A ⊆ f '' S) :
    ∃ g : P → M, IsLocalDiffeomorph K I m g ∧ Function.Injective g ∧ range g ⊆ U ∧
      A ⊆ g '' S := by
  refine ⟨h.symm ∘ f, (h.symm.isLocalDiffeomorph_diffeomorph_comp_iff hm).2 hf,
    h.symm.injective.comp hfi, ?_, fun x hx ↦ ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact (h.symm.injective.apply_mem_iff_of_eq_self
      (fun x hx ↦ h.toEquiv.symm_apply_eq.2 (hC x hx).symm) hCU _).2 (hfU (mem_range_self y))
  · obtain ⟨y, hy, hyx⟩ := hA (mem_image_of_mem h hx)
    exact ⟨y, hy, by rw [Function.comp_apply, hyx, h.symm_apply_apply]⟩

end Diffeomorph
