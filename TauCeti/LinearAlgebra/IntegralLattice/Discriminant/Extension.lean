/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.OrthogonalGroup
public import TauCeti.LinearAlgebra.IntegralLattice.PrimitiveEmbedding
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Saturation
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.OrthogonalExtension

/-!
# Extending the discriminant kernel along an integral isometric embedding

Let `f : L → M` preserve the form and carry the lattice into the lattice, with `L`
nondegenerate. A self-isometry `g` of `L` acting trivially on the discriminant group
extends by the identity on the orthogonal complement. The extension homomorphism
`extendDiscriminantKernel` is injective and lands in the discriminant kernel of `M`.

Indeed the adjoint `p` takes the dual of `M` into the dual of `L`. Thus the displacement
`f (g (p y) - p y)` of any dual vector belongs to `M`. For a primitive embedding into
a unimodular lattice, `p` maps the carrier onto the full dual of `L`. This yields the
converse in `IsPrimitiveEmbedding.existsUnique_extension_iff`.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*,
  Math. USSR-Izv. **14** (1980), §1.5.
-/

public noncomputable section

namespace TauCeti.IntegralLattice

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  {L : IntegralLattice V} {M : IntegralLattice W} [L.IsNondegenerate] {f : V →ₗ[ℚ] W}

open TauCeti.IntegralLattice.Isometry

variable (L M f) in
/-- The rational left adjoint of a map between the ambient spaces of two lattices. -/
def adjointMap : W →ₗ[ℚ] V :=
  have := L.finiteDimensional
  M.form.leftAdjoint f L.form_nondegenerate

variable (L M f) in
/-- The lattice adjoint `adjointMap` agrees with the left adjoint of `f` for the
underlying bilinear forms. -/
theorem adjointMap_eq_leftAdjoint :
    letI := L.finiteDimensional
    L.adjointMap M f = M.form.leftAdjoint f L.form_nondegenerate := by
  -- Both sides use the same finite-dimensional instance supplied by the lattice.
  rfl

variable (L M f) in
/-- Characterize a candidate for the adjoint by its pairings with all vectors. -/
theorem eq_adjointMap_iff (y : W) (x : V) :
    x = L.adjointMap M f y ↔ ∀ z, L.form x z = M.form y (f z) := by
  have := L.finiteDimensional
  rw [adjointMap_eq_leftAdjoint, LinearMap.BilinForm.eq_leftAdjoint_iff]

variable (L M f) in
/-- The adjoint is characterized by the two ambient forms. -/
@[simp] theorem form_adjointMap (y : W) (x : V) :
    L.form (L.adjointMap M f y) x = M.form y (f x) := by
  have := L.finiteDimensional
  rw [adjointMap_eq_leftAdjoint, LinearMap.BilinForm.apply_leftAdjoint]

variable (hf : ∀ x y, M.form (f x) (f y) = L.form x y)
  (hi : L.carrier.map (f.restrictScalars ℤ) ≤ M.carrier)

include hf in
/-- The adjoint of an isometric embedding is a left inverse. -/
@[simp] theorem adjointMap_apply_self (x : V) : L.adjointMap M f (f x) = x := by
  exact ((L.eq_adjointMap_iff M f (f x) x).mpr fun z => (hf x z).symm).symm

include hi in
/-- The adjoint of an integral linear map takes dual vectors to dual vectors. -/
theorem adjointMap_mem_dualCarrier {y : W} (hy : y ∈ M.dualCarrier) :
    L.adjointMap M f y ∈ L.dualCarrier := by
  apply (LinearMap.BilinForm.mem_dualSubmodule _).mpr
  intro x hx
  rw [form_adjointMap]
  exact (LinearMap.BilinForm.mem_dualSubmodule _).mp hy _ (hi ⟨x, hx, rfl⟩)

/-- The rational action on the ambient space, extended by the identity on the orthogonal
complement. -/
def rationalExtension (hf : ∀ x y, M.form (f x) (f y) = L.form x y) :
    Isometry L L →* M.form.isometryGroup :=
  have := L.finiteDimensional
  let e : L.form.Isometry M.form := ⟨f, hf⟩
  (e.isometryGroupExtend M.isSymm L.form_nondegenerate).comp (toIsometryGroup L)

include hf in
/-- The extension adds the image of the displacement of the adjoint projection. -/
theorem rationalExtension_apply (g : Isometry L L) (y : W) :
    (rationalExtension hf g : W ≃ₗ[ℚ] W) y =
      y + f (g (L.adjointMap M f y) - L.adjointMap M f y) := by
  have := L.finiteDimensional
  let e : L.form.Isometry M.form := ⟨f, hf⟩
  exact (e.isometryGroupExtend_apply M.isSymm L.form_nondegenerate (toIsometryGroup L g) y).trans
    (by
      rw [toIsometryGroup_apply, adjointMap_eq_leftAdjoint]
      rw [← e.coe_toLinearMap])

include hf hi in
/-- An integral embedding makes the rational action of the discriminant kernel integral. -/
theorem rationalExtension_mem_carrier (g : discriminantKernel L) {y : W}
    (hy : y ∈ M.carrier) : (rationalExtension hf g.val : W ≃ₗ[ℚ] W) y ∈ M.carrier := by
  rw [rationalExtension_apply]
  exact M.carrier.add_mem hy (hi ⟨_, mem_discriminantKernel_iff.mp g.property _
    (adjointMap_mem_dualCarrier hi (M.le_dualCarrier hy)), rfl⟩)

/-- Extension of the discriminant kernel by the identity on the orthogonal complement. -/
def extendDiscriminantKernel (hf : ∀ x y, M.form (f x) (f y) = L.form x y)
    (hi : L.carrier.map (f.restrictScalars ℤ) ≤ M.carrier) :
    discriminantKernel L →* Isometry M M where
  toFun g := ofIsometryGroup (rationalExtension hf g.val)
    (fun _ hy ↦ rationalExtension_mem_carrier hf hi g hy)
    (fun y hy ↦ by
      have h := rationalExtension_mem_carrier hf hi g⁻¹ hy
      rw [Subgroup.coe_inv, map_inv] at h
      exact h)
  map_one' := toIsometryGroup_injective M (by simp)
  map_mul' g h := toIsometryGroup_injective M (by simp)

include hf hi in
/-- Forgetting the lattice recovers the rational orthogonal extension. -/
@[simp] theorem toIsometryGroup_extendDiscriminantKernel (g : discriminantKernel L) :
    toIsometryGroup M (extendDiscriminantKernel hf hi g) = rationalExtension hf g.val := by
  exact toIsometryGroup_ofIsometryGroup _ _ _

include hf hi in
/-- The underlying rational isometry is the orthogonal extension. -/
theorem extendDiscriminantKernel_apply (g : discriminantKernel L) (y : W) :
    extendDiscriminantKernel hf hi g y = (rationalExtension hf g.val : W ≃ₗ[ℚ] W) y := by
  simp [extendDiscriminantKernel]

include hf in
/-- The rational extension intertwines the embedding with the given isometry. -/
@[simp] theorem rationalExtension_apply_image (g : Isometry L L) (x : V) :
    (rationalExtension hf g : W ≃ₗ[ℚ] W) (f x) = f (g x) := by
  have := L.finiteDimensional
  let e : L.form.Isometry M.form := ⟨f, hf⟩
  exact (e.isometryGroupExtend_apply_left M.isSymm L.form_nondegenerate
    (toIsometryGroup L g) x).trans (congrArg f (toIsometryGroup_apply g x))

include hf in
/-- The rational extension fixes the orthogonal complement pointwise. -/
theorem rationalExtension_apply_of_mem_orthogonal (g : Isometry L L) {y : W}
    (hy : y ∈ M.form.orthogonal (LinearMap.range f)) :
    (rationalExtension hf g : W ≃ₗ[ℚ] W) y = y := by
  have := L.finiteDimensional
  let e : L.form.Isometry M.form := ⟨f, hf⟩
  exact e.isometryGroupExtend_apply_of_forall_eq_zero M.isSymm L.form_nondegenerate
    (toIsometryGroup L g) fun x ↦ (M.isSymm.eq _ _).trans
      (LinearMap.BilinForm.mem_orthogonal_iff.mp hy _ ⟨x, rfl⟩)

include hf hi in
/-- The integral extension agrees with the given action on the embedded space. -/
@[simp] theorem extendDiscriminantKernel_apply_image (g : discriminantKernel L) (x : V) :
    extendDiscriminantKernel hf hi g (f x) = f (g.val x) := by
  rw [extendDiscriminantKernel_apply, rationalExtension_apply_image hf]

include hf hi in
/-- The integral extension fixes the orthogonal complement pointwise. -/
theorem extendDiscriminantKernel_apply_of_mem_orthogonal (g : discriminantKernel L) {y : W}
    (hy : y ∈ M.form.orthogonal (LinearMap.range f)) :
    extendDiscriminantKernel hf hi g y = y := by
  rw [extendDiscriminantKernel_apply, rationalExtension_apply_of_mem_orthogonal _ _ hy]

include hf in
/-- An extension fixing the orthogonal complement agrees with the rational extension
everywhere. -/
theorem eq_rationalExtension (g : Isometry L L) (u : Isometry M M)
    (hu : ∀ x, u (f x) = f (g x))
    (ho : ∀ y ∈ M.form.orthogonal (LinearMap.range f), u y = y) (y : W) :
    u y = (rationalExtension hf g : W ≃ₗ[ℚ] W) y := by
  have := L.finiteDimensional
  have he := (LinearMap.BilinForm.eq_adjointExtension_iff L.form_nondegenerate hf
    g.toLinearEquiv.toLinearMap u.toLinearEquiv.toLinearMap).mpr ⟨hu, fun v hv ↦ ho v (by
      refine LinearMap.BilinForm.mem_orthogonal_iff.mpr ?_
      rintro _ ⟨x, rfl⟩
      rw [M.isSymm.eq]
      exact (LinearMap.BilinForm.leftAdjoint_eq_zero_iff L.form_nondegenerate v).mp hv x)⟩
  rw [rationalExtension_apply, adjointMap_eq_leftAdjoint]
  exact (LinearMap.congr_fun he y).trans
    (LinearMap.BilinForm.adjointExtension_apply L.form_nondegenerate _ y)

/-- For a primitive embedding into a unimodular lattice, the adjoint maps onto the dual
lattice. -/
theorem IsPrimitiveEmbedding.adjointMap_surjOn (hf : IsPrimitiveEmbedding L M f)
    (hM : M.IsUnimodular) :
    Set.SurjOn (L.adjointMap M f) M.carrier L.dualCarrier := by
  let S := (L.carrier.map (f.restrictScalars ℤ)).comap M.carrier.subtype
  let e : L ≃ₗ[ℤ] S :=
    (L.carrier.equivMapOfInjective (f.restrictScalars ℤ) hf.injective).trans
      (Submodule.comapSubtypeEquivOfLe hf.map_carrier).symm
  intro x hx
  obtain ⟨y, hy⟩ := hM.integralForm_compl₂_surjective S hf.isTorsionFree_quotient
    ((L.dualPairing ⟨x, hx⟩).comp e.symm.toLinearMap)
  refine ⟨y, y.property, ?_⟩
  have hy' := adjointMap_mem_dualCarrier hf.map_carrier (M.le_dualCarrier y.property)
  suffices hh : L.dualPairingEquiv ⟨_, hy'⟩ = L.dualPairingEquiv ⟨x, hx⟩ from
    congrArg Subtype.val (L.dualPairingEquiv.injective hh)
  ext z
  apply Int.cast_injective (α := ℚ)
  have he := congrArg (Int.cast : ℤ → ℚ) (LinearMap.congr_fun hy (e z))
  simpa [M.integralForm_cast, L.dualPairing_cast, L.dualPairingEquiv_cast] using! he

/-- An extension fixing the orthogonal complement in a unimodular lattice forces trivial action
on the discriminant group of the primitively embedded lattice. -/
theorem IsPrimitiveEmbedding.mem_discriminantKernel_of_extension
    (hf : IsPrimitiveEmbedding L M f) (hM : M.IsUnimodular) (g : Isometry L L) (u : Isometry M M)
    (hu : ∀ x, u (f x) = f (g x))
    (ho : ∀ y ∈ M.form.orthogonal (LinearMap.range f), u y = y) :
    g ∈ discriminantKernel L := by
  refine mem_discriminantKernel_iff.mpr fun x hx ↦ ?_
  obtain ⟨y, hy, rfl⟩ := hf.adjointMap_surjOn hM hx
  apply (hf.apply_mem_carrier_iff _).mp
  have he := eq_rationalExtension hf.map_form g u hu ho y
  rw [rationalExtension_apply] at he
  rw [← sub_eq_iff_eq_add.mpr (he.trans (add_comm _ _))]
  exact M.carrier.sub_mem ((u.apply_mem_carrier_iff _).mpr hy) hy

/-- For a primitive embedding into a unimodular lattice, a unique extension fixing the
orthogonal complement exists exactly for the discriminant kernel. -/
theorem IsPrimitiveEmbedding.existsUnique_extension_iff (hf : IsPrimitiveEmbedding L M f)
    (hM : M.IsUnimodular) (g : Isometry L L) :
    (∃! u : Isometry M M, (∀ x, u (f x) = f (g x)) ∧
        ∀ y ∈ M.form.orthogonal (LinearMap.range f), u y = y) ↔
      g ∈ discriminantKernel L := by
  constructor
  · rintro ⟨u, ⟨hu, ho⟩, _⟩
    exact hf.mem_discriminantKernel_of_extension hM g u hu ho
  intro hg
  refine ⟨extendDiscriminantKernel hf.map_form hf.map_carrier ⟨g, hg⟩, ⟨?_, ?_⟩, ?_⟩
  · intro x
    exact extendDiscriminantKernel_apply_image hf.map_form hf.map_carrier ⟨g, hg⟩ x
  · intro y hy
    exact extendDiscriminantKernel_apply_of_mem_orthogonal hf.map_form hf.map_carrier ⟨g, hg⟩ hy
  · rintro u ⟨hu, ho⟩
    apply Isometry.ext
    intro y
    rw [extendDiscriminantKernel_apply]
    exact eq_rationalExtension hf.map_form g u hu ho y

include hf hi in
/-- Extension along an integral isometric embedding is faithful. -/
theorem extendDiscriminantKernel_injective :
    Function.Injective (extendDiscriminantKernel hf hi) := by
  intro g h he
  have := L.finiteDimensional
  let e : L.form.Isometry M.form := ⟨f, hf⟩
  apply Subtype.ext
  apply toIsometryGroup_injective L
  apply e.isometryGroupExtend_injective M.isSymm L.form_nondegenerate
  have h' := congrArg (toIsometryGroup M) he
  simp only [toIsometryGroup_extendDiscriminantKernel] at h'
  exact h'

include hf hi in
/-- The extended isometry also acts trivially on the target discriminant group. -/
theorem extendDiscriminantKernel_mem_discriminantKernel (g : discriminantKernel L) :
    extendDiscriminantKernel hf hi g ∈ discriminantKernel M := by
  apply mem_discriminantKernel_iff.mpr
  intro y hy
  rw [extendDiscriminantKernel_apply, rationalExtension_apply, add_sub_cancel_left]
  exact hi ⟨_, mem_discriminantKernel_iff.mp g.property _ (adjointMap_mem_dualCarrier hi hy), rfl⟩

omit [L.IsNondegenerate] in
/-- Let `S` be a primitive sublattice of a unimodular lattice `L` with nondegenerate
restricted form. An isometry of `S` has a unique extension to `L` fixing the integral
orthogonal complement pointwise if and only if it belongs to the discriminant kernel of `S`. -/
theorem IsPrimitiveEmbedding.existsUnique_extension_restrictMap_iff {S : Submodule ℤ L}
    [(L.restrict S).IsNondegenerate]
    (hs : IsPrimitiveEmbedding (L.restrict S) L (L.restrictMap S)) (hL : L.IsUnimodular)
    (g : Isometry (L.restrict S) (L.restrict S)) :
    (∃! u : Isometry L L, (∀ x, u (L.restrictMap S x) = L.restrictMap S (g x)) ∧
        ∀ y ∈ L.integralForm.orthogonal S, u.carrierEquiv y = y) ↔
      g ∈ discriminantKernel (L.restrict S) := by
  rw [← hs.existsUnique_extension_iff hL]
  apply existsUnique_congr
  intro u
  rw [← L.range_restrictMap_orthogonal, L.range_restrictMap]
  apply and_congr_right
  intro _
  constructor
  · intro h y hy
    refine LinearMap.eqOn_span' (f := (u : V ≃ₗ[ℚ] V).toLinearMap)
      (g := LinearMap.id) ?_ hy
    rintro _ ⟨x, hx, rfl⟩
    simpa only [Isometry.coe_carrierEquiv_apply, Submodule.coe_subtype,
      LinearEquiv.coe_toLinearMap, Isometry.coe_toLinearEquiv, LinearMap.id_apply] using
      congrArg Subtype.val (h x hx)
  · intro h y hy
    apply Subtype.ext
    rw [Isometry.coe_carrierEquiv_apply]
    exact h _ (Submodule.subset_span ⟨y, hy, rfl⟩)

end TauCeti.IntegralLattice
