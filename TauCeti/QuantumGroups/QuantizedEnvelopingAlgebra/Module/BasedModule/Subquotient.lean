/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.BarBasis.Subquotient
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.BasedModule.Basic

/-!
# Submodules and quotients of based modules

Let `M` be a based module over a quantized enveloping algebra `U`, with basis `b`
(`TauCeti.QuantizedEnvelopingAlgebra.IsBasedModule`), and let `N` be a `U`-submodule of `M` that is
spanned by the `b i` with `i ∈ s`, for a set `s` of indices. Then `N`, with the `b i` for `i ∈ s`,
and `M ⧸ N`, with the classes of the other `b i`, are based modules. The bases are
`Module.Basis.adaptedSubmodule` and `Module.Basis.adaptedQuotient`, and the bar maps are the
restriction of `ψ` and the map induced by `ψ`.

Both statements are cases of the transfer of based modules along `U`-linear maps that send basis
vectors to basis vectors or to `0`. Lusztig's operators commute with such maps, so the crystal bases
are transferred by `TauCeti.IsCrystalBasis.of_map_basis_eq` and
`TauCeti.IsCrystalBasis.of_map_eq_zero_or_mem_range`, and the bar-invariant integral bases by
`TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis.of_injective` and
`TauCeti.QuantizedEnvelopingAlgebra.IsBarBasis.of_surjective`.

The kernel and the image of a based map (`Module.Basis.IsBasedMap`) between based modules are
examples of such submodules, by `Module.Basis.IsBasedMap.restrictScalars_ker_eq_span` and
`Module.Basis.restrictScalars_range_eq_span`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.IsBasedModule.of_injective`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsBasedModule.of_surjective`: transfer to a basis `c` of
  `P` along an injective map `P → M` that sends the vectors of `c` to basis vectors, and along a map
  `M → P` that sends each basis vector to `0` or to a vector of `c`, every vector of `c` being
  obtained. The module `P` is integrable along the same `J` as `M`, and its bar map is a
  `σ`-semilinear map that fixes `c`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsBasedModule.adaptedSubmodule`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsBasedModule.adaptedQuotient`: submodules and quotients.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  27.1.3, 27.1.4.
-/

public section

open Module Submodule

namespace TauCeti.QuantizedEnvelopingAlgebra.IsBasedModule

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {M P I I' : Type*} [AddCommGroup M] [Module K M] [AddCommGroup P] [Module K P]
  {D : CartanDatum ι X Y} {q : K} [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M] [Module (QuantizedEnvelopingAlgebra D q) P]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) P]
  {J : Set ι} {hM : IsIntegrableAlong D q M J}
  {hgen : ∀ i ∈ J, IsGenericQuantumParameter (q ^ D.symmetrizer i)}
  {A O : Type*} [CommSemiring A] [Algebra A K] [Module A M] [IsScalarTower A K M]
  [CommRing O] [IsLocalRing O] [Algebra O K] [Module O M] [IsScalarTower O K M]
  {σ : K →+* K} {ψ : M →ₛₗ[σ] M} {b : Basis I K M}

/-! ### Transfer -/

section Transfer

variable [Module A P] [IsScalarTower A K P] [Module O P] [IsScalarTower O K P]
  {hP : IsIntegrableAlong D q P J} {φ : P →ₛₗ[σ] P} {c : Basis I' K P}

/-- **Transfer along an injective map.** Let `g : P → M` be an injective `U`-linear map that sends
the vectors of a basis `c` of `P` to vectors of the basis of a based module `M`, where `P` is
integrable along the same `J` as `M`. Then `P` with `c` is a based module, for the `σ`-semilinear
map `φ` that fixes `c`. -/
theorem of_injective (h : IsBasedModule hM hgen A O ψ b)
    (g : P →ₗ[QuantizedEnvelopingAlgebra D q] M) (hg : Function.Injective g)
    (hc : ∀ j, g (c j) ∈ Set.range b) (hφ : ∀ j, φ (c j) = c j) :
    IsBasedModule hP hgen A O φ c := by
  have hbar : IsBarBasis D q A φ c := h.toIsBarBasis.of_injective g hg hc hφ
  choose e he using hc
  have hinj : Function.Injective e := fun j l hjl => c.injective (hg (by rw [← he, ← he, hjl]))
  exact
    { __ := hbar
      isCrystalBasis := h.isCrystalBasis.of_map_basis_eq (g.restrictScalars K) hinj
        (fun j => (he j).symm)
        (fun _ j => by rw [LinearMap.restrictScalars_apply, he]; exact map_lusztigF _ _ _ g _)
        (fun _ j => by rw [LinearMap.restrictScalars_apply, he]; exact map_lusztigE _ _ _ g _)
        hbar.exists_mem_weightSpace }

/-- **Transfer along a surjective map.** Let `g : M → P` be a `U`-linear map that sends each vector
of the basis of a based module `M` to `0` or to a vector of a basis `c` of `P`, such that every
vector of `c` is obtained, where `P` is integrable along the same `J` as `M`. Then `P` with `c` is a
based module, for the `σ`-semilinear map `φ` that fixes `c`. -/
theorem of_surjective (h : IsBasedModule hM hgen A O ψ b)
    (g : M →ₗ[QuantizedEnvelopingAlgebra D q] P) (hb : ∀ i, g (b i) = 0 ∨ g (b i) ∈ Set.range c)
    (hc : ∀ j, ∃ i, g (b i) = c j) (hφ : ∀ j, φ (c j) = c j) :
    IsBasedModule hP hgen A O φ c := by
  have hbar : IsBarBasis D q A φ c := h.toIsBarBasis.of_surjective g hb hc hφ
  exact
    { __ := hbar
      isCrystalBasis := h.isCrystalBasis.of_map_eq_zero_or_mem_range (g.restrictScalars K) hb hc
        (fun _ _ _ hj => by
          rw [← hj, LinearMap.restrictScalars_apply]; exact map_lusztigF _ _ _ g _)
        (fun _ _ _ hj => by
          rw [← hj, LinearMap.restrictScalars_apply]; exact map_lusztigE _ _ _ g _)
        hbar.exists_mem_weightSpace }

end Transfer

/-! ### Submodules and quotients -/

variable {N : Submodule (QuantizedEnvelopingAlgebra D q) M} {s : Set I}
  (hN : N.restrictScalars K = span K (b '' s))

/-- **Based submodules.** If a `U`-submodule `N` is spanned by part of the basis of a based module,
then `N` with that part is a based module, for the restriction of `ψ`. -/
theorem adaptedSubmodule [Module A N] [IsScalarTower A K N] [Module O N] [IsScalarTower O K N]
    (h : IsBasedModule hM hgen A O ψ b) :
    IsBasedModule (hM.submodule N) hgen A O
      (ψ.restrictOfTower (map_mem_of_restrictScalars_eq_span hN fun i _ => h.map_basis i))
      (b.adaptedSubmodule hN) :=
  h.of_injective N.subtype N.subtype_injective (fun i => ⟨i, by simp⟩)
    (h.toIsBarBasis.adaptedSubmodule hN).map_basis

/-- **Quotients.** If a `U`-submodule `N` is spanned by part of the basis of a based module `M`,
then `M ⧸ N` with the classes of the other vectors is a based module, for the map induced by `ψ`.
-/
theorem adaptedQuotient [Module A (M ⧸ N)] [IsScalarTower A K (M ⧸ N)] [Module O (M ⧸ N)]
    [IsScalarTower O K (M ⧸ N)] (h : IsBasedModule hM hgen A O ψ b) :
    IsBasedModule (hM.of_surjective N.mkQ N.mkQ_surjective) hgen A O
      (ψ.mapQOfTower (map_mem_of_restrictScalars_eq_span hN fun i _ => h.map_basis i))
      (b.adaptedQuotient hN) :=
  h.of_surjective N.mkQ (b.mkQ_eq_zero_or_mem_range_adaptedQuotient hN) (fun i => ⟨i, by simp⟩)
    (h.toIsBarBasis.adaptedQuotient hN).map_basis

end TauCeti.QuantizedEnvelopingAlgebra.IsBasedModule
