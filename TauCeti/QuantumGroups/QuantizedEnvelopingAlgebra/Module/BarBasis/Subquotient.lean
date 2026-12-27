/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.AdaptedSubmodule
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.BarBasis
import TauCeti.LinearAlgebra.Basis.LeftInverse

/-!
# Submodules and quotients of modules with a bar-invariant integral basis

Let `M` be a module over a quantized enveloping algebra `U` with a bar-invariant integral basis `b`
(`TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis`), and let `N` be a `U`-submodule of `M` that is
spanned by the `b i` with `i ∈ s`, for a set `s` of indices. Then `ψ` preserves `N`, the `b i` with
`i ∈ s` are a bar-invariant integral basis of `N`, and the classes of the other `b i` are one of
`M ⧸ N`. The bases are `Module.Basis.adaptedSubmodule` and `Module.Basis.adaptedQuotient`.

Both statements are cases of the transfer of bar-invariant integral bases along `U`-linear maps
that send basis vectors to basis vectors or to `0`.

These are conditions (a), (b) and (c) of Lusztig's statement that `N` and `M ⧸ N` are based modules
if `M` is one. Condition (d), on the basis at `v = ∞`, is not considered here.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis.submoduleBar`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis.quotientBar`: the bar maps of `N` and of `M ⧸ N`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis.of_injective`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis.of_surjective`: transfer along injective and
  surjective maps.
* `TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis.adaptedSubmodule`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis.adaptedQuotient`: submodules and quotients.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  27.1.3, 27.1.4.
-/

public section

open Module Submodule

namespace TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {M P I J : Type*} [AddCommGroup M] [Module K M] [AddCommGroup P] [Module K P]
  {D : CartanDatum ι X Y} {q : K} [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] [Module (QuantizedEnvelopingAlgebra D q) P]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) P]
  {A : Type*} [CommSemiring A] [Algebra A K] [Module A M] [IsScalarTower A K M]
  {σ : K →+* K} {ψ : M →ₛₗ[σ] M} {b : Basis I K M}

/-! ### Transfer -/

section Transfer

variable [Module A P] [IsScalarTower A K P] {φ : P →ₛₗ[σ] P} {c : Basis J K P}

/-- **Transfer along an injective map.** Let `g : P → M` be an injective `U`-linear map that sends
the vectors of a basis `c` of `P` to vectors of a bar-invariant integral basis of `M`. Then `c` is a
bar-invariant integral basis of `P`, for the `σ`-semilinear map `φ` that fixes `c`. -/
theorem of_injective (h : IsBarBasis D q A ψ b) (g : P →ₗ[QuantizedEnvelopingAlgebra D q] M)
    (hg : Function.Injective g) (hc : ∀ j, g (c j) ∈ Set.range b) (hφ : ∀ j, φ (c j) = c j) :
    IsBarBasis D q A φ c := by
  choose e he using hc
  have hψ (x : P) : g (φ x) = ψ (g x) :=
    LinearMap.congr_fun (c.ext (f₁ := (g.restrictScalars K).comp φ)
      (f₂ := ψ.comp (g.restrictScalars K)) fun j => by simp [hφ, ← he, h.map_basis]) x
  have hinj : Function.Injective e := fun j l hjl => c.injective (hg (by rw [← he, ← he, hjl]))
  obtain ⟨r, hrg, hr, hr0⟩ :=
    b.exists_leftInverse_of_apply_eq c hinj (g := g.restrictScalars K) fun j => (he j).symm
  -- The `A`-span of `c` is the preimage of that of `b`: use `g` and its left inverse `r`.
  have hmem (x : P) : x ∈ span A (Set.range c) ↔ g x ∈ span A (Set.range b) := by
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · refine mapsTo_span (f := (g.restrictScalars K).restrictScalars A) ?_ hx
      rintro _ ⟨j, rfl⟩
      exact ⟨e j, he j⟩
    · have hrx : r (g x) = x := by simpa using LinearMap.congr_fun hrg x
      rw [← hrx]
      refine (image_span_subset (r.restrictScalars A) _ _).2 ?_ (Set.mem_image_of_mem _ hx)
      rintro _ ⟨i, rfl⟩
      rw [LinearMap.restrictScalars_apply]
      by_cases hi : i ∈ Set.range e
      · obtain ⟨j, rfl⟩ := hi
        exact subset_span ⟨j, (hr j).symm⟩
      · rw [hr0 i hi]
        exact zero_mem _
  exact
    { exists_mem_weightSpace := fun j => by
        obtain ⟨μ, hμ⟩ := h.exists_mem_weightSpace (e j)
        refine ⟨μ, mem_weightSpace.2 fun y => hg ?_⟩
        rw [map_smul, ← he, mem_weightSpace.1 hμ y, he]
        exact (g.map_smul_of_tower _ _).symm
      quantumDividedPower_e_smul_mem := fun i n x hx => (hmem _).2 <| by
        rw [map_smul]
        exact h.quantumDividedPower_e_smul_mem i n _ ((hmem x).1 hx)
      quantumDividedPower_f_smul_mem := fun i n x hx => (hmem _).2 <| by
        rw [map_smul]
        exact h.quantumDividedPower_f_smul_mem i n _ ((hmem x).1 hx)
      map_e_smul := fun i m => hg (by rw [hψ, map_smul, h.map_e_smul, map_smul, hψ])
      map_f_smul := fun i m => hg (by rw [hψ, map_smul, h.map_f_smul, map_smul, hψ])
      map_k_smul := fun y m => hg (by rw [hψ, map_smul, h.map_k_smul, map_smul, hψ])
      map_basis := hφ }

/-- **Transfer along a surjective map.** Let `g : M → P` be a `U`-linear map that sends each vector
of a bar-invariant integral basis of `M` to `0` or to a vector of a basis `c` of `P`, such that
every vector of `c` is obtained. Then `c` is a bar-invariant integral basis of `P`, for the
`σ`-semilinear map `φ` that fixes `c`. -/
theorem of_surjective (h : IsBarBasis D q A ψ b) (g : M →ₗ[QuantizedEnvelopingAlgebra D q] P)
    (hb : ∀ i, g (b i) = 0 ∨ g (b i) ∈ Set.range c) (hc : ∀ j, ∃ i, g (b i) = c j)
    (hφ : ∀ j, φ (c j) = c j) : IsBarBasis D q A φ c := by
  have hψ (x : M) : g (ψ x) = φ (g x) :=
    LinearMap.congr_fun (b.ext (f₁ := (g.restrictScalars K).comp ψ)
      (f₂ := φ.comp (g.restrictScalars K)) fun i => by
        rcases hb i with h0 | ⟨j, hj⟩
        · simp [h.map_basis, h0]
        · simp [h.map_basis, ← hj, hφ]) x
  have hsurj : Function.Surjective g := by
    have hle : span K (Set.range c) ≤ LinearMap.range (g.restrictScalars K) :=
      span_le.2 <| Set.range_subset_iff.2 fun j =>
        let ⟨i, hi⟩ := hc j
        ⟨b i, by rwa [LinearMap.restrictScalars_apply]⟩
    intro x
    obtain ⟨y, hy⟩ := hle (c.span_eq ▸ mem_top (x := x))
    exact ⟨y, by rwa [LinearMap.restrictScalars_apply] at hy⟩
  have hspan : (span A (Set.range b)).map ((g.restrictScalars K).restrictScalars A) =
      span A (Set.range c) := by
    refine le_antisymm ((map_span_le _ _ _).2 ?_) (span_le.2 ?_)
    · rintro _ ⟨i, rfl⟩
      rcases hb i with h0 | hj
      · simp [h0]
      · exact subset_span hj
    · rintro _ ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := hc j
      exact ⟨b i, subset_span ⟨i, rfl⟩, by simpa using hi⟩
  have hmem {u : QuantizedEnvelopingAlgebra D q}
      (hu : ∀ x ∈ span A (Set.range b), u • x ∈ span A (Set.range b)) :
      ∀ x ∈ span A (Set.range c), u • x ∈ span A (Set.range c) := by
    rw [← hspan]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨u • x, hu x hx, by simp⟩
  have hcomm {u u' : QuantizedEnvelopingAlgebra D q} (hu : ∀ x, ψ (u • x) = u' • ψ x) (m : P) :
      φ (u • m) = u' • φ m := by
    obtain ⟨x, rfl⟩ := hsurj m
    rw [← map_smul, ← hψ, hu, map_smul, hψ]
  exact
    { exists_mem_weightSpace := fun j => by
        obtain ⟨i, hi⟩ := hc j
        obtain ⟨μ, hμ⟩ := h.exists_mem_weightSpace i
        exact ⟨μ, hi ▸ QuantizedEnvelopingAlgebra.map_mem_weightSpace g hμ⟩
      quantumDividedPower_e_smul_mem := fun i n => hmem (h.quantumDividedPower_e_smul_mem i n)
      quantumDividedPower_f_smul_mem := fun i n => hmem (h.quantumDividedPower_f_smul_mem i n)
      map_e_smul := fun i => hcomm (h.map_e_smul i)
      map_f_smul := fun i => hcomm (h.map_f_smul i)
      map_k_smul := fun y => hcomm (h.map_k_smul y)
      map_basis := hφ }

end Transfer

/-! ### Submodules and quotients -/

variable {N : Submodule (QuantizedEnvelopingAlgebra D q) M} {s : Set I}
  (hN : N.restrictScalars K = span K (b '' s))

include hN in
/-- The map `ψ` of a bar-invariant integral basis preserves each `U`-submodule that is spanned by
part of the basis. -/
theorem map_mem_of_restrictScalars_eq_span (h : IsBarBasis D q A ψ b) {x : M} (hx : x ∈ N) :
    ψ x ∈ N := by
  rw [← restrictScalars_mem K, hN] at hx ⊢
  refine mapsTo_span ?_ hx
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, hi, (h.map_basis i).symm⟩

/-- The bar map of a `U`-submodule that is spanned by part of a bar-invariant integral basis: the
restriction of `ψ`. -/
noncomputable def submoduleBar (h : IsBarBasis D q A ψ b) : N →ₛₗ[σ] N where
  toFun x := ⟨ψ x, h.map_mem_of_restrictScalars_eq_span hN x.property⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' a x := Subtype.ext (by simp)

/-- The bar map of `N` is the restriction of `ψ`. -/
@[simp]
theorem coe_submoduleBar (h : IsBarBasis D q A ψ b) (x : N) : (h.submoduleBar hN x : M) = ψ x :=
  (rfl)

/-- The bar map of the quotient by a `U`-submodule that is spanned by part of a bar-invariant
integral basis: the map induced by `ψ`. -/
noncomputable def quotientBar (h : IsBarBasis D q A ψ b) : (M ⧸ N) →ₛₗ[σ] M ⧸ N :=
  ((Submodule.Quotient.restrictScalarsEquiv K N).toLinearMap.comp
    ((N.restrictScalars K).mapQ (N.restrictScalars K) ψ
      fun _ hx => h.map_mem_of_restrictScalars_eq_span hN hx)).comp
        (Submodule.Quotient.restrictScalarsEquiv K N).symm.toLinearMap

/-- The bar map of `M ⧸ N` sends the class of `x` to the class of `ψ x`. -/
@[simp]
theorem quotientBar_mk (h : IsBarBasis D q A ψ b) (x : M) :
    h.quotientBar hN (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ψ x) := (rfl)

/-- **Submodules.** If a `U`-submodule `N` is spanned by part of a bar-invariant integral basis,
then that part is a bar-invariant integral basis of `N`, for the restriction of `ψ`. -/
theorem adaptedSubmodule [Module A N] [IsScalarTower A K N] (h : IsBarBasis D q A ψ b) :
    IsBarBasis D q A (h.submoduleBar hN) (b.adaptedSubmodule hN) :=
  h.of_injective N.subtype N.subtype_injective (fun i => ⟨i, by simp⟩)
    fun i => Subtype.ext (by simp [h.map_basis])

/-- **Quotients.** If a `U`-submodule `N` is spanned by part of a bar-invariant integral basis, then
the classes of the other vectors are a bar-invariant integral basis of `M ⧸ N`, for the map induced
by `ψ`. -/
theorem adaptedQuotient [Module A (M ⧸ N)] [IsScalarTower A K (M ⧸ N)]
    (h : IsBarBasis D q A ψ b) :
    IsBarBasis D q A (h.quotientBar hN) (b.adaptedQuotient hN) :=
  h.of_surjective N.mkQ (b.mkQ_eq_zero_or_mem_range_adaptedQuotient hN) (fun i => ⟨i, by simp⟩)
    fun i => by simp [h.map_basis]

end TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis
