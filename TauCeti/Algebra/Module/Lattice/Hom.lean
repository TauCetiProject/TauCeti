/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice
import TauCeti.Algebra.Module.Lattice.Subspace
import TauCeti.RingTheory.Noetherian.LinearMap

/-!
# Lattices in spaces of linear maps

Let `O` be a Noetherian domain with fraction field `K`. If `P ⊆ V` and `Q ⊆ W` are full
`O`-lattices, the `K`-linear maps `W → V` taking `Q` into `P` form a full `O`-lattice in the space
of all `K`-linear maps (`Submodule.isFullLattice_comap_compatibleMaps`).

The second result bounds denominators. Let `φ i : E → F` be a family of linear maps between
finite-dimensional spaces, with common kernel `N`. If the `φ i x` all lie in one finitely generated
`O`-submodule of `F`, then `x` lies in `N + r⁻¹ S`, where `S` is a given `O`-submodule spanning `E`
and `r ≠ 0` does not depend on `x` (`Submodule.exists_ne_zero_forall_smul_sub_mem`). For the maps
`f ↦ g ∘ f - f ∘ g` on a space of homomorphisms between two representations, whose common kernel
consists of the equivariant maps, this says that a map which is equivariant modulo a lattice is,
up to a bounded denominator, equivariant plus integral. This bounds the extensions of one stable
lattice by another.
-/

public section

open Module

namespace Submodule

variable {O K : Type*} [CommRing O] [IsNoetherianRing O] [Field K] [Algebra O K]
  [IsFractionRing O K]

section Hom

variable {V W : Type*} [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]
  [AddCommGroup W] [Module K W] [Module O W] [IsScalarTower O K W]

/-- **The lattice of integral homomorphisms.** For full lattices `Q ⊆ W` and `P ⊆ V`, the
`K`-linear maps `W → V` taking `Q` into `P` form a full lattice in `W →ₗ[K] V`. -/
theorem isFullLattice_comap_compatibleMaps (Q : Submodule O W) (P : Submodule O V)
    [Q.IsFullLattice K] [P.IsFullLattice K] :
    ((Q.compatibleMaps P).comap (LinearMap.restrictScalarsₗ O K W V O)).IsFullLattice K := by
  obtain ⟨s, hs⟩ := IsLattice.fg K Q
  have hspan : span K (s : Set W) = ⊤ := by
    rw [← span_span_of_tower O, hs, IsFullLattice.span_eq_top]
  have : FiniteDimensional K V := IsFullLattice.finiteDimensional K P
  -- evaluation at the generators of `Q` pulls the lattice `P ^ s` back to the integral maps
  let ev : (W →ₗ[K] V) →ₗ[K] s → V := LinearMap.pi fun w ↦ LinearMap.applyₗ (w : W)
  have hev : Function.Injective ev := fun f g h ↦
    LinearMap.ext_on hspan fun w hw ↦ congrFun h ⟨w, hw⟩
  have h := isFullLattice_comap (Submodule.pi Set.univ fun _ : s ↦ P) ev hev
  convert h using 1
  ext f
  have hf : Q ≤ P.comap (f.restrictScalars O) ↔ ∀ w ∈ s, f w ∈ P := by
    rw [← hs, span_le]
    rfl
  simpa [ev] using hf

end Hom

section Denominators

variable {ι E F : Type*} [AddCommGroup E] [Module K E] [Module O E] [IsScalarTower O K E]
  [FiniteDimensional K E] [AddCommGroup F] [Module K F] [Module O F] [IsScalarTower O K F]
  [FiniteDimensional K F]

/-- **Bounded denominators modulo a common kernel.** Let `φ i : E → F` be linear maps between
finite-dimensional spaces over the fraction field of `O`, let `S` be an `O`-submodule spanning `E`
and `T` a finitely generated `O`-submodule of `F`. There is a single `r ≠ 0` in `O` such that
every `x` with `φ i x ∈ T` for all `i` satisfies `r • x ∈ u + S` for some `u` in the common kernel
of the `φ i`. -/
theorem exists_ne_zero_forall_smul_sub_mem (φ : ι → E →ₗ[K] F) {S : Submodule O E}
    (hS : span K (S : Set E) = ⊤) {T : Submodule O F} (hT : T.FG) :
    ∃ r : O, r ≠ 0 ∧ ∀ x, (∀ i, φ i x ∈ T) → ∃ u, (∀ i, φ i u = 0) ∧ r • x - u ∈ S := by
  -- finitely many of the maps already have the same common kernel
  obtain ⟨s, hs⟩ := TauCeti.exists_finset_iInf_ker_eq φ
  let Φ : E →ₗ[K] s → F := LinearMap.pi fun i ↦ φ i
  let S' := S.map (Φ.rangeRestrict.restrictScalars O)
  let T' := (Submodule.pi Set.univ fun _ : s ↦ T).comap
    ((LinearMap.range Φ).subtype.restrictScalars O)
  have hS' : span K (S' : Set (LinearMap.range Φ)) = ⊤ := by
    simp [S', map_coe, span_image, hS, LinearMap.range_rangeRestrict]
  have hT' : T'.FG := by
    have : (Submodule.pi Set.univ fun _ : s ↦ T).IsLattice K :=
      IsLattice.of_fg K (fg_pi fun _ ↦ hT)
    have := IsLattice.comap (Submodule.pi Set.univ fun _ : s ↦ T) (LinearMap.range Φ).subtype
      (injective_subtype _)
    exact IsLattice.fg K T'
  obtain ⟨r, hr, h⟩ := IsLattice.exists_ne_zero_forall_smul_mem K S' hS' hT'
  refine ⟨r, hr, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hyx⟩ := h (Φ.rangeRestrict x) fun i _ ↦ hx i
  refine ⟨r • x - y, fun i ↦ ?_, by simpa using hy⟩
  have hker : r • x - y ∈ ⨅ i ∈ s, LinearMap.ker (φ i) := by
    simp only [mem_iInf, LinearMap.mem_ker]
    intro i hi
    have := congrFun (congrArg Subtype.val hyx) ⟨i, hi⟩
    rw [map_sub, sub_eq_zero, LinearMap.map_smul_of_tower]
    exact this.symm
  rw [hs] at hker
  simpa using mem_iInf _ |>.1 hker i

end Denominators

end Submodule
