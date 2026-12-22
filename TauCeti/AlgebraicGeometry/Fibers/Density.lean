/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import TauCeti.AlgebraicGeometry.Fibers.GenericPoint
import TauCeti.AlgebraicGeometry.Morphisms.Generalizing.Dimension

/-!
# Opens dense in the fibres of a morphism

An open `U` of `X` is dense in every fibre of `f : X ⟶ S` when `f.fiberι s ⁻¹' U` is dense for every
point `s` of `S`. This is a hypothesis on the domain of definition in Weil's theorem on the
extension of rational maps into group schemes
(`AlgebraicGeometry.Scheme.PartialMap.existsUnique_hom_of_grpObj`).

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_mem_of_diagonal_mem`: if `U` is dense in the fibre
  through a point `x` of `X`, then every neighbourhood of the diagonal of `X ×_S X` has a point over
  `x` whose second projection lies in `U`.
* `AlgebraicGeometry.Scheme.Hom.dense_fiberι_preimage_of_coheight_le`: an open containing the points
  of codimension at most `n` of a flat `S`-scheme is dense in the fibres over the points of `S` of
  codimension at most `n`.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

variable {X S : Scheme.{u}}

/-- Let `D` be an open neighbourhood of the diagonal in `X ×_S X`, and `U` an open of `X` which is
dense in the fibre through a point `x`. Then `x` is the first projection of a point of `D` whose
second projection lies in `U`. -/
theorem Hom.exists_mem_of_diagonal_mem (f : X ⟶ S) {U : X.Opens} {x : X}
    (hU : Dense (f.fiberι (f x) ⁻¹' (U : Set X))) {D : (pullback f f).Opens}
    (hD : pullback.diagonal f x ∈ D) :
    ∃ z ∈ D, pullback.fst f f z = x ∧ pullback.snd f f z ∈ U := by
  -- The fibre `T` of the first projection over `x`, as a base change of the fibre through `x`.
  let T := pullback (f.fiberToSpecResidueField (f x)) (Spec.map (f.residueFieldMap x))
  let i : T ⟶ pullback f f := pullback.lift (pullback.snd _ _ ≫ X.fromSpecResidueField x)
    (pullback.fst _ _ ≫ f.fiberι (f x)) (by
      simp [Scheme.Hom.fiber_fac, pullback.condition_assoc])
  let t : Spec (X.residueField x) ⟶ T := pullback.lift (f.asFiberHom x) (𝟙 _) (by simp)
  have ht : t ≫ i = X.fromSpecResidueField x ≫ pullback.diagonal f := by
    ext <;> simp [t, i]
  have hT : ((i ⁻¹ᵁ D : T.Opens) : Set T).Nonempty := by
    refine ⟨t default, Scheme.Hom.mem_preimage _ |>.mpr ?_⟩
    rwa [← Scheme.Hom.comp_apply, ht, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  obtain ⟨z, hz, hzU⟩ := hU.inter_open_nonempty _
    ((pullback.fst (f.fiberToSpecResidueField (f x))
      (Spec.map (f.residueFieldMap x))).isOpenMap _ (i ⁻¹ᵁ D).isOpen) (hT.image _)
  obtain ⟨z, hz, rfl⟩ := hz
  refine ⟨i z, hz, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply,
      Scheme.fromSpecResidueField_apply]
  · rw [← Scheme.Hom.comp_apply, pullback.lift_snd, Scheme.Hom.comp_apply]
    exact hzU

/-- If `f : X ⟶ S` lifts generizations (for instance is flat), then an open of `X` containing all
points of codimension at most `n` is dense in the fibre over every point `s` of codimension at most
`n`: by the dimension formula, a generic point of the fibre has the codimension of `s`. -/
theorem Hom.dense_fiberι_preimage_of_coheight_le [IsLocallyNoetherian X] (f : X ⟶ S)
    (hf : GeneralizingMap f) {n : ℕ∞} {s : S} (hs : Order.coheight s ≤ n) {U : X.Opens}
    (hU : ∀ x : X, Order.coheight x ≤ n → x ∈ U) :
    Dense (f.fiberι s ⁻¹' (U : Set X)) := by
  refine (dense_iff_closure_eq.mpr (genericPoints.closure (X := f.fiber s))).mono fun ξ hξ ↦ ?_
  obtain ⟨x, hx⟩ : ∃ x, f.fiberι s ξ = x := ⟨_, rfl⟩
  have hxs : f x = s := by
    have : f.fiberι s ξ ∈ f ⁻¹' {s} := f.range_fiberι s ▸ ⟨ξ, rfl⟩
    exact hx ▸ this
  subst hxs
  obtain rfl : ξ = f.asFiber x := (f.fiberι _).isEmbedding.injective (by simp [hx])
  have hgen := (f.isFiberGenericPoint_iff_asFiber_mem_genericPoints x).mpr hξ
  have hmax : IsMax (⟨x, rfl⟩ : f ⁻¹' {f x}) := fun z hz ↦
    (Subtype.ext (f.isFiberGenericPoint_iff_forall_specializes x |>.mp hgen z z.property hz)).le
  refine Set.mem_preimage.mpr (hx.symm ▸ hU x ?_)
  rw [f.coheight_eq_coheight_add_coheight_preimage hf x, Order.coheight_eq_zero.mpr hmax, add_zero]
  exact hs

end AlgebraicGeometry.Scheme
