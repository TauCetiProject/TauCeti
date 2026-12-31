/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Lattice
import TauCeti.Order.Directed

/-!
# Lattices in spaces of linear maps

Let `O` be a domain with fraction field `K`. If `O` is Noetherian and `P ⊆ V` and `Q ⊆ W` are full
`O`-lattices, the `K`-linear maps `W → V` taking `Q` into `P` form a full `O`-lattice in the space
of all `K`-linear maps (`Submodule.isFullLattice_comap_compatibleMaps`).

The other results bound denominators, for arbitrary `O`. Let `φ i : E → F` be a family of linear
maps from a finite-dimensional space, with common kernel `N`. If the `φ i x` all lie in one finitely
generated `O`-submodule of `F`, then `x` lies in `N + r⁻¹ S`, where `S` is a given `O`-submodule
spanning `E` and `r ≠ 0` does not depend on `x` (`Submodule.exists_ne_zero_forall_smul_sub_mem`).
For the maps `f ↦ g ∘ f - f ∘ g` on a space of homomorphisms between two representations, whose
common kernel consists of the equivariant maps, this says that a map which is equivariant modulo a
lattice is, up to a bounded denominator, equivariant plus integral
(`Representation.exists_finite_forall_exists_intertwiningMap_sub_sub_mem`).

An `O`-submodule `L ⊆ V × W` which meets `V` in `P` and has image a full lattice `Q ⊆ W` is, up to
a denominator depending only on `P` and `Q`, the graph of a `K`-linear map `W → V` modulo `P`
(`Submodule.exists_linearMap_forall_smul_sub_mem`). Together these bound the extensions of one
stable lattice by another.
-/

public section

open Module

namespace Submodule

section Hom

variable {O K : Type*} [CommRing O] [IsNoetherianRing O] [Field K] [Algebra O K]
  [IsFractionRing O K]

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
    simp [← hs, span_le, Set.subset_def]
  simpa [ev] using hf

end Hom

section Denominators

variable {O K : Type*} [CommRing O] [Field K] [Algebra O K] [IsFractionRing O K]

/-- **Bounded denominators modulo a common kernel.** Let `φ i : E → F` be linear maps over the
fraction field of `O`, with `E` finite-dimensional, let `S` be an `O`-submodule spanning `E` and `T`
a finitely generated `O`-submodule of `F`. There is a single `r ≠ 0` in `O` such that every `x` with
`φ i x ∈ T` for all `i` satisfies `r • x ∈ u + S` for some `u` in the common kernel of the
`φ i`. -/
theorem exists_ne_zero_forall_smul_sub_mem {ι E F : Type*} [AddCommGroup E] [Module K E]
    [Module O E] [IsScalarTower O K E] [FiniteDimensional K E] [AddCommGroup F] [Module K F]
    [Module O F] [IsScalarTower O K F] (S : Submodule O E) (hS : span K (S : Set E) = ⊤)
    (φ : ι → E →ₗ[K] F) {T : Submodule O F} (hT : T.FG) :
    ∃ r : O, r ≠ 0 ∧ ∀ x, (∀ i, φ i x ∈ T) → ∃ u, (∀ i, φ i u = 0) ∧ r • x - u ∈ S := by
  classical
  -- finitely many of the maps already have the same common kernel
  obtain ⟨s, hs⟩ := Directed.exists_eq_iInf (f := fun s : Finset ι ↦ ⨅ i ∈ s, LinearMap.ker (φ i))
    (directed_of_isDirected_le fun _ _ h ↦ biInf_mono h)
  rw [← iInf_eq_iInf_finset] at hs
  let Φ : E →ₗ[K] s → F := LinearMap.pi fun i ↦ φ i
  -- a linear map `h` with `Φ ∘ h ∘ Φ = Φ`
  obtain ⟨σ, hσ⟩ := Φ.rangeRestrict.exists_rightInverse_of_surjective Φ.range_rangeRestrict
  obtain ⟨h, hh⟩ := LinearMap.exists_extend σ
  have hΦ (x : E) : Φ (h (Φ x)) = Φ x := by
    have h₁ : h (Φ x) = σ (Φ.rangeRestrict x) := LinearMap.congr_fun hh (Φ.rangeRestrict x)
    rw [h₁]
    exact congrArg Subtype.val (LinearMap.congr_fun hσ (Φ.rangeRestrict x))
  -- `h` takes the tuples with entries in `T` to a finitely generated submodule of `E`
  obtain ⟨r, hr, hrS⟩ := IsLattice.exists_ne_zero_forall_smul_mem K S hS
    ((fg_pi fun _ : s ↦ hT).map (h.restrictScalars O))
  refine ⟨r, hr, fun x hx ↦ ⟨r • (x - h (Φ x)), fun i ↦ ?_, ?_⟩⟩
  · have hker : x - h (Φ x) ∈ ⨅ i ∈ s, LinearMap.ker (φ i) := by
      simp only [mem_iInf, LinearMap.mem_ker]
      intro i hi
      rw [map_sub, sub_eq_zero]
      exact (congrFun (hΦ x) ⟨i, hi⟩).symm
    rw [hs] at hker
    rw [LinearMap.map_smul_of_tower, LinearMap.mem_ker.1 (mem_iInf _ |>.1 hker i), smul_zero]
  · rw [← smul_sub, sub_sub_cancel]
    exact hrS _ (mem_map_of_mem (f := h.restrictScalars O) fun i _ ↦ hx i)

/-- **Splitting an extension of lattices with a bounded denominator.** Let `P ⊆ V` be arbitrary and
let `Q ⊆ W` be a full lattice. There is one `c ≠ 0` such that every `O`-submodule `L` of `V × W`
with `L ∩ V = P` and image `Q` in `W` is, up to `c`, the graph of a `K`-linear map `f : W → V`
modulo `P`. -/
theorem exists_linearMap_forall_smul_sub_mem {V W : Type*} [AddCommGroup V] [Module K V]
    [Module O V] [IsScalarTower O K V] [AddCommGroup W] [Module K W] [Module O W]
    [IsScalarTower O K W] (P : Submodule O V) (Q : Submodule O W) [Q.IsFullLattice K] :
    ∃ c : O, c ≠ 0 ∧ ∀ L : Submodule O (V × W), (∀ v, (v, 0) ∈ L ↔ v ∈ P) →
      (∀ w, w ∈ Q ↔ ∃ v, (v, w) ∈ L) →
        ∃ f : W →ₗ[K] V, ∀ v w, (v, w) ∈ L → c • (v - f w) ∈ P := by
  have hspan : ⊤ ≤ span K (Q : Set W) := (IsFullLattice.span_eq_top (M := Q)).ge
  let b := Basis.ofSpan hspan
  have hb (i) : b i ∈ Q := Basis.ofSpan_subset hspan ⟨i, rfl⟩
  obtain ⟨c, hc, h⟩ := IsLattice.exists_ne_zero_forall_smul_mem K (span O (Set.range b))
    (by rw [span_span_of_tower, b.span_eq]) (IsLattice.fg K Q)
  refine ⟨c, hc, fun L hP hQ ↦ ?_⟩
  choose v hv using fun i ↦ (hQ (b i)).1 (hb i)
  refine ⟨b.constr K v, fun x w hxw ↦ ?_⟩
  -- on the span of the basis the graph of the chosen map is contained in `L`
  have hgraph : (span O (Set.range b)).map
      (((b.constr K v).prod LinearMap.id).restrictScalars O) ≤ L := by
    rw [map_span_le]
    rintro _ ⟨i, rfl⟩
    simpa using hv i
  have := L.sub_mem (L.smul_mem c hxw) (hgraph (mem_map_of_mem (h w ((hQ w).2 ⟨x, hxw⟩))))
  rw [← hP]
  simpa [LinearMap.map_smul_of_tower, smul_sub] using this

end Denominators

end Submodule
