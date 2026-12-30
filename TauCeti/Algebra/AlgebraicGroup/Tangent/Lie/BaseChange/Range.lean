/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange
public import TauCeti.LinearAlgebra.Dual.BaseChange

/-!
# Base change of the image of the differential

Let `H` be a commutative bialgebra over `R` whose cotangent space at the identity is finite
projective, and let `S` be a commutative `R`-algebra. Then `Derivation.cotangentDualBaseChangeEquiv`
identifies the Lie algebra of `Spec (S ⊗[R] H)` with the scalar extension of that of `Spec H`. This
file expresses the identification through the canonical pairing
`TauCeti.Module.Dual.baseChangeEvaluation`, and compares the image of the differential of a
homomorphism to `Spec H` with that of its base change.

## Main results

* `Derivation.cotangentDualBaseChangeEquiv_apply_cotangentSpaceBaseChangeEquiv`: under the base
  change of cotangent spaces, the comparison of Lie algebras becomes
  `TauCeti.Module.Dual.baseChangeEvaluation`.
* `Derivation.map_baseChange_range_dualCotangentMap_le` and
  `Derivation.range_dualCotangentMap_baseChange`: for a bialgebra morphism `φ : H → L`, where the
  cotangent space of `H` is finite projective, the image of the differential of `id ⊗ φ` contains
  the scalar extension of the image of the differential of `φ`. Both agree if the cotangent space
  of `L` is projective.
* `BialgHom.range_dualCotangentMap_bialgEquiv_comp`: the image of the differential does not change
  if the source of the homomorphism is replaced by an isomorphic group.
* `Derivation.range_dualCotangentMap_baseChange_sup_iSup_eq_top`: if the images of the Lie
  algebras of a monoid scheme and of a family of monoid schemes generate `Lie G` as a module, and
  the cotangent space of `G` is finite projective, then this still holds after base change.
-/

public section

namespace Derivation

open TauCeti
open scoped TensorProduct

/-- Replacing the source `Spec L` of a homomorphism `Spec L → Spec H` by an isomorphic monoid scheme
`Spec L'` does not change the image of its differential. -/
theorem _root_.BialgHom.range_dualCotangentMap_bialgEquiv_comp {R H L L' : Type*} [CommRing R]
    [CommRing H] [Bialgebra R H] [CommRing L] [Bialgebra R L] [CommRing L'] [Bialgebra R L']
    (φ : H →ₐc[R] L) (e : L ≃ₐc[R] L') :
    LinearMap.range (dualCotangentMap (e.toBialgHom.comp φ)) =
      LinearMap.range (dualCotangentMap φ) := by
  rw [dualCotangentMap_comp]
  refine LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr fun y ↦ ?_)
  refine ⟨dualCotangentMap e.symm.toBialgHom y, ?_⟩
  rw [← LinearMap.comp_apply, ← dualCotangentMap_comp]
  have he : e.symm.toBialgHom.comp e.toBialgHom = BialgHom.id R L := by ext x; simp
  rw [he, dualCotangentMap_id, LinearMap.id_apply]

variable {R S H : Type*} [CommRing R] [CommRing S] [Algebra R S] [CommRing H] [Bialgebra R H]
variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
variable [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- **The comparison of Lie algebras is dual to that of cotangent spaces.** If the cotangent
space of `H` is finite projective, then the functional that `w` gives on the cotangent space of
`S ⊗[R] H`, evaluated at the image of `c`, is the canonical pairing
`TauCeti.Module.Dual.baseChangeEvaluation` of `w` with `c`. -/
theorem cotangentDualBaseChangeEquiv_apply_cotangentSpaceBaseChangeEquiv
    (w : S ⊗[R] Module.Dual R (Bialgebra.CotangentSpace R H))
    (c : S ⊗[R] Bialgebra.CotangentSpace R H) :
    cotangentDualBaseChangeEquiv R S H w (Bialgebra.cotangentSpaceBaseChangeEquiv R S H c) =
      Module.Dual.baseChangeEvaluation w c := by
  induction w with
  | tmul s x => simp [Module.Dual.baseChangeEvaluation_tmul_eq_smul]
  | add w w' hw hw' => simp only [map_add, LinearMap.add_apply, hw, hw']

variable (S) in
/-- For a bialgebra morphism `φ : H →ₐc[R] L`, where the cotangent space of `H` is finite
projective, the image of the differential of `φ`, extended to `S`, lies in the image of the
differential of the base change of `φ`. The cotangent space of `L` can be arbitrary. If it is
projective, then both images agree (`range_dualCotangentMap_baseChange`). -/
theorem map_baseChange_range_dualCotangentMap_le {L : Type*} [CommRing L] [Bialgebra R L]
    (φ : H →ₐc[R] L) :
    ((LinearMap.range (dualCotangentMap φ)).baseChange S).map
        (cotangentDualBaseChangeEquiv R S H).toLinearMap ≤
      LinearMap.range (dualCotangentMap (Bialgebra.TensorProduct.map (BialgHom.id S S) φ)) := by
  rw [Submodule.map_le_iff_le_comap, Submodule.baseChange_le_iff_le_comap]
  rintro _ ⟨x, rfl⟩
  -- the tangent vector `x` of `L`, extended `S`-linearly to `S ⊗ L`
  refine ⟨(cotangentLinearEquiv (R := S) (A := S ⊗[R] L) (B := S)).symm
    (tangentBaseChangeLieEquiv (mapValue (Algebra.ofId R S) (cotangentLinearEquiv x))), ?_⟩
  apply (cotangentLinearEquiv (R := S) (A := S ⊗[R] H) (B := S)).injective
  simp [← BialgHom.tangentBaseChangeLieEquiv_derivationComp]

variable (S) in
/-- **The image of the differential commutes with base change.** For a bialgebra morphism
`φ : H →ₐc[R] L`, where the cotangent space of `H` is finite projective and that of `L` is
projective, the image of the differential of `id ⊗ φ` is the scalar extension of the image of the
differential of `φ`. -/
theorem range_dualCotangentMap_baseChange {L : Type*} [CommRing L] [Bialgebra R L]
    [Module.Projective R (Bialgebra.CotangentSpace R L)] (φ : H →ₐc[R] L) :
    LinearMap.range (dualCotangentMap (Bialgebra.TensorProduct.map (BialgHom.id S S) φ)) =
      ((LinearMap.range (dualCotangentMap φ)).baseChange S).map
        (cotangentDualBaseChangeEquiv R S H).toLinearMap := by
  refine le_antisymm ?_ (map_baseChange_range_dualCotangentMap_le S φ)
  rintro _ ⟨g, rfl⟩
  -- the statement for linear maps, applied to the cotangent map of `φ` and to `g`
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ :=
    ((Bialgebra.cotangentSpaceMap φ).map_range_baseChange_dualMap_eq_of_range_le (A := S)
      .of_finite le_rfl).ge ⟨g ∘ₗ (Bialgebra.cotangentSpaceBaseChangeEquiv R S L).toLinearMap, rfl⟩
  rw [← LinearMap.range_baseChange]
  refine ⟨_, ⟨z, rfl⟩, LinearMap.ext fun v ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (Bialgebra.cotangentSpaceBaseChangeEquiv R S H).surjective v
  rw [LinearEquiv.coe_toLinearMap, cotangentDualBaseChangeEquiv_apply_cotangentSpaceBaseChangeEquiv,
    dualCotangentMap_eq_dualMap, hz, dualCotangentMap_eq_dualMap]
  simp only [LinearMap.dualMap_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Bialgebra.cotangentSpaceBaseChangeEquiv_baseChange_cotangentSpaceMap]

variable (S) in
/-- **Generation of the Lie algebra by a monoid scheme and a family of monoid schemes is
preserved by base change.** Let `G`, `T` and `Kᵢ` be the spectra of `H`, `L` and `K i`, and let
`T → G` and `Kᵢ → G` be the homomorphisms given by `π` and `x i`. Suppose that the cotangent space
of `G` is finite projective and that the images of `Lie T` and of all `Lie Kᵢ` generate the module
`Lie G`. Then the same holds for the base changes along `R → S`. There is no condition on `T` and
`Kᵢ`. For example, if a split maximal torus and the root groups generate the Lie algebra over `ℤ`,
then they generate it over every commutative ring. -/
theorem range_dualCotangentMap_baseChange_sup_iSup_eq_top {L : Type*} [CommRing L] [Bialgebra R L]
    {ι : Sort*} {K : ι → Type*} [∀ i, CommRing (K i)] [∀ i, Bialgebra R (K i)] {π : H →ₐc[R] L}
    {x : ∀ i, H →ₐc[R] K i} (h : LinearMap.range (dualCotangentMap π) ⊔
      ⨆ i, LinearMap.range (dualCotangentMap (x i)) = ⊤) :
    LinearMap.range (dualCotangentMap (Bialgebra.TensorProduct.map (BialgHom.id S S) π)) ⊔
      ⨆ i, LinearMap.range
        (dualCotangentMap (Bialgebra.TensorProduct.map (BialgHom.id S S) (x i))) = ⊤ := by
  rw [eq_top_iff]
  calc ⊤ = ((LinearMap.range (dualCotangentMap π) ⊔
          ⨆ i, LinearMap.range (dualCotangentMap (x i))).baseChange S).map
        (cotangentDualBaseChangeEquiv R S H).toLinearMap := by
        rw [h, Submodule.baseChange_top, Submodule.map_top, LinearEquiv.range]
    _ ≤ _ := by
        rw [Submodule.baseChange_sup, Submodule.baseChange_iSup, Submodule.map_sup,
          Submodule.map_iSup]
        exact sup_le_sup (map_baseChange_range_dualCotangentMap_le S π)
          (iSup_mono fun i ↦ map_baseChange_range_dualCotangentMap_le S (x i))

end Derivation
