/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Representation.Nondegenerate
public import TauCeti.Analysis.InnerProductSpace.Compression
public import TauCeti.Analysis.InnerProductSpace.PartialIsometry
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Small
import TauCeti.Topology.Sequences.Small

/-!
# Compressions of ⋆-representations to invariant subspaces

Let `ρ` be a ⋆-representation of a ⋆-algebra `D` on a Hilbert space `H`, and let `V : K → H` be a
linear isometry from another Hilbert space whose range is invariant under every `ρ x`. Then the
compressions `V† ρ(x) V` form a ⋆-representation of `D` on `K`, `NonUnitalStarAlgHom.compression`
(unital when `ρ` is, `StarAlgHom.compression`), and `V` intertwines it with `ρ`. The compression
of a nondegenerate representation of a C⋆-algebra is nondegenerate, and its extension to the
multiplier algebra is the compression of the multiplier extension,
`NonUnitalStarAlgHom.multiplierExtension_compression`. Compressing a unitary which, together with
its adjoint, preserves the range of `V` gives a unitary,
`ContinuousLinearMap.compression_mem_unitary`.

Every vector `ξ ∈ H` lies in such an invariant range with `K` in the universe of `D`, whatever the
universe of `H`, `AlgHom.exists_isometry_mapsTo_mem_range`: the closure of the orbit `D ξ` is
invariant, and it is small in the universe of `D`, so it has a Hilbert basis indexed there. This is
the universe control for universal C⋆-norms defined as suprema over representations.
-/

public section

noncomputable section

variable {D H K : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

open scoped MultiplierAlgebra

namespace ContinuousLinearMap

variable (V : K →ₗᵢ[ℂ] H)

/-- Compression along a linear isometry `V` is multiplicative when the right factor preserves the
range of `V`. -/
theorem compression_mul_of_mapsTo (S : H →L[ℂ] H) {T : H →L[ℂ] H}
    (hT : Set.MapsTo T (Set.range V) (Set.range V)) :
    (S * T).compression V.toContinuousLinearMap =
      S.compression V.toContinuousLinearMap * T.compression V.toContinuousLinearMap := by
  simp only [mul_def, compression_def]
  exact V.isPartialIsometry_toContinuousLinearMap.adjoint_comp_comp_comp_of_mapsTo _ hT

/-- Compressing a unitary along a linear isometry `V` gives a unitary when both the unitary and its
adjoint preserve the range of `V`. -/
theorem compression_mem_unitary {T : H →L[ℂ] H} (hT : T ∈ unitary (H →L[ℂ] H))
    (hTV : Set.MapsTo T (Set.range V) (Set.range V))
    (hTV' : Set.MapsTo ⇑(star T) (Set.range V) (Set.range V)) :
    T.compression V.toContinuousLinearMap ∈ unitary (K →L[ℂ] K) := by
  have hstar : star (T.compression V.toContinuousLinearMap) =
      (star T).compression V.toContinuousLinearMap := by
    simp only [star_eq_adjoint, adjoint_compression]
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩
  · rw [hstar, ← compression_mul_of_mapsTo _ _ hTV, Unitary.star_mul_self_of_mem hT,
      compression_one]
  · rw [hstar, ← compression_mul_of_mapsTo _ _ hTV', Unitary.mul_star_self_of_mem hT,
      compression_one]

end ContinuousLinearMap

namespace NonUnitalStarAlgHom

variable [NonUnitalNonAssocSemiring D] [Module ℂ D] [Star D]
  (ρ : D →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (V : K →ₗᵢ[ℂ] H)
  (hV : ∀ x, Set.MapsTo (ρ x) (Set.range V) (Set.range V))

/-- The compression `x ↦ V† ρ(x) V` of a ⋆-representation `ρ` along a linear isometry `V` whose
range is invariant under `ρ`. -/
def compression : D →⋆ₙₐ[ℂ] (K →L[ℂ] K) where
  toFun x := (ρ x).compression V.toContinuousLinearMap
  map_smul' c x := by simp
  map_zero' := by simp
  map_add' x y := by simp
  map_mul' x y := by
    rw [map_mul]
    exact ContinuousLinearMap.compression_mul_of_mapsTo V _ (hV y)
  map_star' x := by
    simp only [map_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_compression]

theorem compression_apply (x : D) :
    ρ.compression V hV x = (ρ x).compression V.toContinuousLinearMap :=
  (rfl)

/-- The isometry intertwines the compression with the original representation. -/
@[simp]
theorem apply_compression_apply (x : D) (y : K) : V (ρ.compression V hV x y) = ρ x (V y) :=
  (congrArg V ((ρ x).compression_apply V.toContinuousLinearMap y)).trans
    (V.apply_adjoint_apply_of_mem_range (hV x ⟨y, rfl⟩))

end NonUnitalStarAlgHom

namespace StarAlgHom

variable [Semiring D] [Algebra ℂ D] [Star D]
  (ρ : D →⋆ₐ[ℂ] (H →L[ℂ] H)) (V : K →ₗᵢ[ℂ] H)
  (hV : ∀ x, Set.MapsTo (ρ x) (Set.range V) (Set.range V))

/-- The compression `x ↦ V† ρ(x) V` of a unital ⋆-representation `ρ` along a linear isometry `V`
whose range is invariant under `ρ`; it is unital since `V† V = 1`. -/
def compression : D →⋆ₐ[ℂ] (K →L[ℂ] K) where
  toFun x := (ρ x).compression V.toContinuousLinearMap
  map_one' := by
    rw [map_one, ContinuousLinearMap.compression_one]
  map_mul' := map_mul (ρ.toNonUnitalStarAlgHom.compression V hV)
  map_zero' := map_zero (ρ.toNonUnitalStarAlgHom.compression V hV)
  map_add' := map_add (ρ.toNonUnitalStarAlgHom.compression V hV)
  commutes' r := by
    simp [Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.compression_smul]
  map_star' := map_star (ρ.toNonUnitalStarAlgHom.compression V hV)

theorem compression_apply (x : D) :
    ρ.compression V hV x = (ρ x).compression V.toContinuousLinearMap :=
  (rfl)

/-- The isometry intertwines the compression with the original representation. -/
@[simp]
theorem apply_compression_apply (x : D) (y : K) : V (ρ.compression V hV x y) = ρ x (V y) :=
  ρ.toNonUnitalStarAlgHom.apply_compression_apply V hV x y

end StarAlgHom

namespace NonUnitalStarAlgHom

variable {A : Type*} [NonUnitalCStarAlgebra A] {π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} {V : K →ₗᵢ[ℂ] H}
  (hV : ∀ a, Set.MapsTo (π a) (Set.range V) (Set.range V)) (hπ : π.IsNondegenerate)

include hV hπ in
/-- The compression of a nondegenerate representation to an invariant range is nondegenerate. -/
theorem isNondegenerate_compression : (π.compression V hV).IsNondegenerate := by
  refine isNondegenerate_iff_forall_apply_eq_zero.2 fun x hx => V.injective ?_
  rw [map_zero]
  refine isNondegenerate_iff_forall_apply_eq_zero.1 hπ _ fun a => ?_
  rw [← apply_compression_apply π V hV, hx a, map_zero]

include hV in
/-- An invariant range of a linear isometry under a nondegenerate representation is invariant under
the multiplier extension. -/
theorem mapsTo_multiplierExtension_range (m : 𝓜(ℂ, A)) :
    Set.MapsTo (π.multiplierExtension hπ m) (Set.range V) (Set.range V) :=
  mapsTo_multiplierExtension hπ V.isometry.isClosedEmbedding.isClosed_range hV m

/-- The multiplier extension of the compression of a nondegenerate representation is the
compression of its multiplier extension. -/
theorem multiplierExtension_compression :
    (π.compression V hV).multiplierExtension (isNondegenerate_compression hV hπ) =
      (π.multiplierExtension hπ).compression V (mapsTo_multiplierExtension_range hV hπ) :=
  StarAlgHom.ext <| congrFun <| (eq_multiplierExtension_of_apply_coe _ _ fun a => by
    simp only [StarAlgHom.compression_apply, compression_apply, multiplierExtension_coe]).symm

end NonUnitalStarAlgHom

namespace AlgHom

universe u w

/-- Every vector of a representation `ρ` of an algebra `D : Type u` on a Hilbert space in any
universe lies in the range of a linear isometry from a Hilbert space in the universe `u` whose
range is invariant under `ρ`: the closure of the orbit `D ξ` of the vector. -/
theorem exists_isometry_mapsTo_mem_range {D : Type u} {H : Type w} [Semiring D] [Algebra ℂ D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : D →ₐ[ℂ] (H →L[ℂ] H)) (ξ : H) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (V : K →ₗᵢ[ℂ] H),
        (∀ x, Set.MapsTo (ρ x) (Set.range V) (Set.range V)) ∧ ξ ∈ Set.range V := by
  -- `S` is the orbit `D ξ`, a submodule, and `W` its closure.
  let S := LinearMap.range
    ((ContinuousLinearMap.apply ℂ H ξ : (H →L[ℂ] H) →ₗ[ℂ] H) ∘ₗ (ρ : D →ₗ[ℂ] (H →L[ℂ] H)))
  let W := S.topologicalClosure
  have hS (x) : Set.MapsTo (ρ x) S S := by
    rintro _ ⟨y, rfl⟩
    exact ⟨x * y, by simp⟩
  have : Small.{u} (W : Set H) := by
    rw [Submodule.topologicalClosure_coe, LinearMap.coe_range]
    exact Set.small_closure _
  obtain ⟨K, _, _, _, V, hV⟩ := W.exists_linearIsometry_range_eq
  refine ⟨K, inferInstance, inferInstance, inferInstance, V, fun x => ?_, ?_⟩
  all_goals rw [hV]
  · simpa [W, Submodule.topologicalClosure_coe] using (hS x).closure (ρ x).continuous
  · exact S.le_topologicalClosure ⟨1, by simp⟩

end AlgHom
