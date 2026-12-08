/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Primitive.Basic
public import TauCeti.LinearAlgebra.BilinearForm.BaseChange
public import TauCeti.LinearAlgebra.BilinearForm.PeriodDomain
public import TauCeti.LinearAlgebra.IntegralLattice.Divisibility

/-!
# The free and nodal period loci of an integral lattice

An integral lattice `L` on a rational vector space `V` has the real form `B_ℝ` on `ℝ ⊗[ℚ] V`, and
so a period domain `Ω_L` of lines in `ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)`
(`LinearMap.BilinForm.periodDomain`). Each lattice vector `δ` cuts out its period hyperplane `H_δ`,
the periods orthogonal to `δ`. This file defines the two loci

```text
Ω_free  = Ω_L ∖ ⋃ { H_δ : δ ∈ L, δ² = -2 },
Ω_nodal = Ω_free ∩ ⋃ { H_δ : δ ∈ L primitive, δ² = -4, div_L (δ) = 2 },
```

(`TauCeti.IntegralLattice.freePeriodLocus` and `TauCeti.IntegralLattice.nodalPeriodLocus`), where
`div_L` is the divisibility of `TauCeti.IntegralLattice.divisibility`, and shows that every
isometry of lattices `L → M` carries them onto those of `M`
(`TauCeti.IntegralLattice.Isometry.mapProjectivization_mem_freePeriodLocus_iff` and
`TauCeti.IntegralLattice.Isometry.mapProjectivization_mem_nodalPeriodLocus_iff`).

For the anti-invariant lattice `T = U ⊕ U(2) ⊕ E₈(-2)` of the Enriques involution on the K3
lattice (`TauCeti.IntegralLattice.k3EnriquesAntiInvariantMap`), of signature `(2, 10)`, `Ω_free`
is the locus of periods of K3 surfaces with a fixed-point-free involution: a vector of square `-2`
of `T` orthogonal to such a period would be, up to sign, the class of an effective divisor that the
involution sends to minus an effective one. The sublocus `Ω_nodal` consists of the periods whose
Enriques quotient contains a smooth rational curve, whose two preimages `C`, `j C` give the vector
`C - j C` of square `-4` and divisibility `2`. The two components of the type IV domain `Ω_T` are
not separated here; intersecting both loci with one component gives the loci of that component.

## Main definitions

* `TauCeti.IntegralLattice.freePeriodLocus`: the periods orthogonal to no vector of square `-2`.
* `TauCeti.IntegralLattice.nodalPeriodLocus`: the free periods orthogonal to a primitive vector of
  square `-4` and divisibility `2`.
* `TauCeti.IntegralLattice.Isometry.mapProjectivization`: the action of an isometry of lattices on
  lines of the complexification.

## Main results

* `TauCeti.IntegralLattice.mem_freePeriodLocus_iff` and
  `TauCeti.IntegralLattice.mem_nodalPeriodLocus_iff`: membership in the two loci.
* `TauCeti.IntegralLattice.Isometry.mapProjectivization_refl`,
  `TauCeti.IntegralLattice.Isometry.mapProjectivization_mapProjectivization` and
  `TauCeti.IntegralLattice.Isometry.mapProjectivization_symm`: isometries act functorially.
* `TauCeti.IntegralLattice.Isometry.mapProjectivization_mem_periodHyperplane_iff`: isometries carry
  `H_δ` to `H_{e δ}`.
* `TauCeti.IntegralLattice.Isometry.mapProjectivization_mem_freePeriodLocus_iff` and
  `TauCeti.IntegralLattice.Isometry.mapProjectivization_mem_nodalPeriodLocus_iff`: isometries
  preserve both loci.

## References

* V. Gritsenko and K. Hulek, *Moduli of polarized Enriques surfaces*, §2, Theorem 2.1, and §3.
* I. Dolgachev, *A brief introduction to Enriques surfaces*, §5.
-/

public section

open scoped TensorProduct LinearAlgebra.Projectivization
open LinearMap (BilinForm)

namespace TauCeti.IntegralLattice

variable {V W U : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
  [AddCommGroup U] [Module ℚ U]
variable (L : IntegralLattice V) {M : IntegralLattice W} {N : IntegralLattice U}

/-! ### The two loci -/

/-- **The free period locus** of an integral lattice: the periods of its real form orthogonal to
no lattice vector of square `-2`. -/
noncomputable def freePeriodLocus : Set (ℙ ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V))) :=
  (L.form.baseChange ℝ).periodDomain \
    ⋃ (δ : L) (_ : L.form δ δ = -2), (L.form.baseChange ℝ).periodHyperplane (1 ⊗ₜ[ℚ] (δ : V))

/-- **The nodal period locus** of an integral lattice: the free periods orthogonal to some primitive
lattice vector of square `-4` and divisibility `2`. -/
noncomputable def nodalPeriodLocus : Set (ℙ ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V))) :=
  L.freePeriodLocus ∩
    ⋃ (δ : L) (_ : IsPrimitive δ ∧ L.form δ δ = -4 ∧ L.divisibility δ = 2),
      (L.form.baseChange ℝ).periodHyperplane (1 ⊗ₜ[ℚ] (δ : V))

/-- A period is free exactly when it is orthogonal to no lattice vector of square `-2`. -/
theorem mem_freePeriodLocus_iff (p : ℙ ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V))) :
    p ∈ L.freePeriodLocus ↔ p ∈ (L.form.baseChange ℝ).periodDomain ∧
      ∀ δ : L, L.form δ δ = -2 → p ∉ (L.form.baseChange ℝ).periodHyperplane (1 ⊗ₜ[ℚ] (δ : V)) := by
  simp only [freePeriodLocus, Set.mem_sdiff, Set.mem_iUnion, exists_prop, not_exists, not_and]

/-- A period is nodal exactly when it is free and orthogonal to a primitive lattice vector of square
`-4` and divisibility `2`. -/
theorem mem_nodalPeriodLocus_iff (p : ℙ ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V))) :
    p ∈ L.nodalPeriodLocus ↔ p ∈ L.freePeriodLocus ∧
      ∃ δ : L, IsPrimitive δ ∧ L.form δ δ = -4 ∧ L.divisibility δ = 2 ∧
        p ∈ (L.form.baseChange ℝ).periodHyperplane (1 ⊗ₜ[ℚ] (δ : V)) := by
  simp only [nodalPeriodLocus, Set.mem_inter_iff, Set.mem_iUnion, exists_prop, and_assoc]

/-- The free period locus lies in the period domain. -/
theorem freePeriodLocus_subset_periodDomain :
    L.freePeriodLocus ⊆ (L.form.baseChange ℝ).periodDomain :=
  Set.sdiff_subset

/-- The nodal period locus lies in the free period locus. -/
theorem nodalPeriodLocus_subset_freePeriodLocus : L.nodalPeriodLocus ⊆ L.freePeriodLocus :=
  Set.inter_subset_left

/-! ### The action of isometries -/

namespace Isometry

variable {L}

/-- **The action of an isometry of lattices on lines of the complexification**: the projective map
induced by the complexification of its real scalar extension. -/
noncomputable def mapProjectivization (e : Isometry L M) :
    ℙ ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) ≃ ℙ ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] W)) :=
  (((e.toIsometryEquiv.baseChange ℝ : ℝ ⊗[ℚ] V ≃ₗ[ℝ] ℝ ⊗[ℚ] W)).baseChange ℝ ℂ _ _
    ).mapProjectivization

/-- The action of an isometry is induced by the complexification of its real scalar extension. -/
theorem mapProjectivization_def (e : Isometry L M) :
    e.mapProjectivization =
      ((e.toIsometryEquiv.baseChange ℝ : ℝ ⊗[ℚ] V ≃ₗ[ℝ] ℝ ⊗[ℚ] W).baseChange ℝ ℂ _ _
        ).mapProjectivization :=
  (rfl)

/-- The identity isometry acts trivially. -/
@[simp]
theorem mapProjectivization_refl :
    (Isometry.refl L).mapProjectivization = Equiv.refl (ℙ ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V))) := by
  have key (z : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) :
      ((Isometry.refl L).toIsometryEquiv.baseChange ℝ : ℝ ⊗[ℚ] V ≃ₗ[ℝ] ℝ ⊗[ℚ] V).baseChange
        ℝ ℂ _ _ z = z := by
    induction z using TensorProduct.inductionOn with
    | tmul c w =>
      induction w using TensorProduct.inductionOn with
      | tmul r v => simp
      | add w₁ w₂ h₁ h₂ => simp_all [TensorProduct.tmul_add]
    | add z₁ z₂ h₁ h₂ => simp_all
  ext p
  induction p using Projectivization.ind with
  | h z hz =>
    rw [mapProjectivization_def, LinearEquiv.mapProjectivization_mk, Equiv.refl_apply]
    congr 1
    exact key z

/-- **The action is compatible with composition**: acting by `e` and then by `f` is acting by
`e.trans f`. -/
@[simp]
theorem mapProjectivization_mapProjectivization (e : Isometry L M) (f : Isometry M N)
    (p : ℙ ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V))) :
    f.mapProjectivization (e.mapProjectivization p) = (e.trans f).mapProjectivization p := by
  have key (z : ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V)) :
      (f.toIsometryEquiv.baseChange ℝ : ℝ ⊗[ℚ] W ≃ₗ[ℝ] ℝ ⊗[ℚ] U).baseChange ℝ ℂ _ _
        ((e.toIsometryEquiv.baseChange ℝ : ℝ ⊗[ℚ] V ≃ₗ[ℝ] ℝ ⊗[ℚ] W).baseChange ℝ ℂ _ _ z) =
      ((e.trans f).toIsometryEquiv.baseChange ℝ : ℝ ⊗[ℚ] V ≃ₗ[ℝ] ℝ ⊗[ℚ] U).baseChange
        ℝ ℂ _ _ z := by
    induction z using TensorProduct.inductionOn with
    | tmul c w =>
      induction w using TensorProduct.inductionOn with
      | tmul r v => simp
      | add w₁ w₂ h₁ h₂ => simp_all [TensorProduct.tmul_add]
    | add z₁ z₂ h₁ h₂ => simp_all
  induction p using Projectivization.ind with
  | h z hz =>
    rw [mapProjectivization_def, mapProjectivization_def, mapProjectivization_def,
      LinearEquiv.mapProjectivization_mk, LinearEquiv.mapProjectivization_mk,
      LinearEquiv.mapProjectivization_mk]
    congr 1
    exact key z

/-- The action of the inverse isometry is the inverse action. -/
@[simp]
theorem mapProjectivization_symm (e : Isometry L M) :
    e.symm.mapProjectivization = e.mapProjectivization.symm := by
  ext p
  rw [Equiv.eq_symm_apply, mapProjectivization_mapProjectivization, Isometry.symm_trans_self,
    mapProjectivization_refl, Equiv.refl_apply]

/-- **Isometries act on period domains.** -/
@[simp]
theorem mapProjectivization_mem_periodDomain_iff (e : Isometry L M)
    (p : ℙ ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V))) :
    e.mapProjectivization p ∈ (M.form.baseChange ℝ).periodDomain ↔
      p ∈ (L.form.baseChange ℝ).periodDomain :=
  LinearMap.BilinForm.mapProjectivization_baseChange_mem_periodDomain_iff
    (e.toIsometryEquiv.baseChange ℝ) p

/-- **Isometries carry period hyperplanes to period hyperplanes**: `e` carries `H_δ` onto
`H_{e δ}`. -/
@[simp]
theorem mapProjectivization_mem_periodHyperplane_iff (e : Isometry L M)
    (p : ℙ ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V))) (δ : V) :
    e.mapProjectivization p ∈ (M.form.baseChange ℝ).periodHyperplane (1 ⊗ₜ[ℚ] e δ) ↔
      p ∈ (L.form.baseChange ℝ).periodHyperplane (1 ⊗ₜ[ℚ] δ) := by
  have h := LinearMap.BilinForm.mapProjectivization_baseChange_mem_periodHyperplane_iff
    (e.toIsometryEquiv.baseChange ℝ) p (1 ⊗ₜ[ℚ] δ)
  rwa [LinearMap.BilinForm.IsometryEquiv.baseChange_tmul] at h

/-- **Isometries preserve the free period locus.** -/
@[simp]
theorem mapProjectivization_mem_freePeriodLocus_iff (e : Isometry L M)
    (p : ℙ ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V))) :
    e.mapProjectivization p ∈ M.freePeriodLocus ↔ p ∈ L.freePeriodLocus := by
  rw [mem_freePeriodLocus_iff, mem_freePeriodLocus_iff, mapProjectivization_mem_periodDomain_iff,
    e.carrierEquiv.surjective.forall]
  refine and_congr_right fun _ ↦ forall_congr' fun δ ↦ ?_
  rw [Isometry.coe_carrierEquiv_apply, Isometry.map_app,
    mapProjectivization_mem_periodHyperplane_iff]

/-- **Isometries preserve the nodal period locus.** -/
@[simp]
theorem mapProjectivization_mem_nodalPeriodLocus_iff (e : Isometry L M)
    (p : ℙ ℂ (ℂ ⊗[ℝ] (ℝ ⊗[ℚ] V))) :
    e.mapProjectivization p ∈ M.nodalPeriodLocus ↔ p ∈ L.nodalPeriodLocus := by
  rw [mem_nodalPeriodLocus_iff, mem_nodalPeriodLocus_iff,
    mapProjectivization_mem_freePeriodLocus_iff, e.carrierEquiv.surjective.exists]
  refine and_congr_right fun _ ↦ exists_congr fun δ ↦ ?_
  rw [Isometry.coe_carrierEquiv_apply, Isometry.map_app, Isometry.divisibility_carrierEquiv,
    mapProjectivization_mem_periodHyperplane_iff, e.carrierEquiv.isPrimitive_iff]

end Isometry

end TauCeti.IntegralLattice
