/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import TauCeti.Algebra.Homology.Contraction.Linear.Basic
public import TauCeti.Algebra.Module.GradedModule.Homology
public import TauCeti.LinearAlgebra.Graded.Splitting

/-!
# Contracting a graded complex onto its homology when its image and homology are projective

Let `d` be a square-zero endomorphism of a module `M` over a ring, homogeneous of degree `r` for an
internal grading of `M` by a commutative additive group.  Suppose that the image of `d` and the
homology `H = ker d ⧸ im d` (`LinearMap.homology`) are projective.  Then `(M, d)` contracts onto
`H`, with zero differential and the induced grading `TauCeti.InternalGrading.homology`: there is a
special contraction whose inclusion and projection have degree zero and whose homotopy has degree
`-r` (`TauCeti.InternalGrading.homologyContraction`).  Over a division ring, for instance a field,
every module is projective, so every such `(M, d)` contracts onto its homology.

Neither projectivity hypothesis can be dropped.  Let `d (x, y) = (0, 2 * x)` on `ℤ × ℤ`, the
complex `ℤ ⟶ ℤ` given by multiplication by `2`.  Its image is free and its homology is `ℤ ⧸ 2`,
which admits no nonzero map to `ℤ × ℤ` and so is not a retract.  Let `d` be multiplication by `2`
on `ℤ ⧸ 4`.  Its homology is zero and its image is not projective.  Every endomorphism `h`
satisfies `d h + h d = 4 h = 0`, so the identity is not null-homotopic.

The construction chooses two homogeneous splittings, which exist because their targets are
projective (`LinearMap.IsHomogeneous.exists_rightInverse`): a section `s` of degree `-r` of the
corestriction `M ⟶ im d` of `d`, and a section of degree zero of the quotient map `ker d ⟶ H`,
choosing cycle representatives.  The endomorphism `q = 1 - s d` projects onto the cycles.  The
inclusion `i` sends a class to its chosen representative, the projection `p` sends `x` to the class
of the cycle `q x`, and the homotopy is `h x = s (q x - i (p x))`, which makes sense because the
cycle `q x - i (p x)` has zero class and is therefore a boundary.

For degrees in `ℤ` and `r = 1` this is the input of homological transfer over a field: an `A∞`
structure, or an `A∞` module structure, whose unary operation is `d` transfers along this
contraction to a minimal one on the homology, which is Kadeishvili's theorem.

The vertical differential of a double complex graded by `ℤ × ℤ` has degree `(0, 1)`, and the
homotopy then has degree `(0, -1)`.  A theorem of Eisenbud and Schreyer (Weyman, Theorem (5.5.1))
uses such a bigraded splitting to replace the total complex by a homotopy equivalent one on the
homology of the vertical differential.

## Main definitions

* `TauCeti.InternalGrading.homologyContraction`: the special contraction of `(M, d)` onto its
  homology with zero differential.

## Main results

* `TauCeti.InternalGrading.homologyContraction_incl_mem_ker`,
  `TauCeti.InternalGrading.homologyπ_homologyContraction_incl` and
  `TauCeti.InternalGrading.mk_homologyContraction_incl`: the inclusion chooses a cycle
  representing the given homology class.
* `TauCeti.InternalGrading.homologyContraction_proj_of_mem_ker`: the projection sends a cycle to
  its homology class.
* `TauCeti.InternalGrading.isHomogeneous_homologyContraction_incl`,
  `TauCeti.InternalGrading.isHomogeneous_homologyContraction_proj` and
  `TauCeti.InternalGrading.isHomogeneous_homologyContraction_homotopy`: the inclusion and
  projection have degree zero and the homotopy has degree `-r`.

## References

* T. Kadeishvili, *The algebraic structure in the homology of an `A(∞)`-algebra*.
* B. Keller, *Introduction to A-infinity algebras and modules*, Section 3.3.
* J. Weyman, *Cohomology of Vector Bundles and Syzygies*, Cambridge University Press, 2003,
  Theorem (5.5.1).
-/

public section

open DirectSum LinearMap

namespace TauCeti.InternalGrading

universe uι uR uM

variable {ι : Type uι} [AddCommGroup ι] [DecidableEq ι] {R : Type uR} {M : Type uM} [Ring R]
  [AddCommGroup M] [Module R M] (G : InternalGrading R M ι) {r : ι} {d : Module.End R M}
  (hhom : LinearMap.IsHomogeneous d G.piece G.piece r) (hd : d ∘ₗ d = 0)

/-! ### Homogeneous cycle representatives -/

section Representative

variable [Module.Projective R (d.homology hd)]

/-- The quotient map from the cycles onto the homology has a section of degree zero. -/
private theorem exists_representative :
    ∃ z : d.homology hd →ₗ[R] LinearMap.ker d, d.homologyπ hd ∘ₗ z = LinearMap.id ∧
      LinearMap.IsHomogeneous z (G.homology hhom hd).piece (G.ker hhom).piece 0 := by
  simpa only [neg_zero] using
    (G.isHomogeneous_homologyπ hhom hd).exists_rightInverse (d.homologyπ_surjective hd)

/-- A homogeneous choice of cycle representatives of homology classes. -/
private noncomputable def representative : d.homology hd →ₗ[R] LinearMap.ker d :=
  Classical.choose (G.exists_representative hhom hd)

private theorem homologyπ_representative (y : d.homology hd) :
    d.homologyπ hd (G.representative hhom hd y) = y :=
  LinearMap.congr_fun (Classical.choose_spec (G.exists_representative hhom hd)).1 y

private theorem isHomogeneous_representative :
    LinearMap.IsHomogeneous (G.representative hhom hd) (G.homology hhom hd).piece
      (G.ker hhom).piece 0 :=
  (Classical.choose_spec (G.exists_representative hhom hd)).2

/-- The inclusion: a homology class goes to its chosen representative. -/
private noncomputable def incl : d.homology hd →ₗ[R] M :=
  (LinearMap.ker d).subtype ∘ₗ G.representative hhom hd

private theorem incl_apply (y : d.homology hd) :
    G.incl hhom hd y = G.representative hhom hd y :=
  rfl

private theorem isHomogeneous_incl :
    LinearMap.IsHomogeneous (G.incl hhom hd) (G.homology hhom hd).piece G.piece 0 :=
  LinearMap.isHomogeneous_def.2 fun _ y hy ↦ by
    rw [incl_apply]
    exact (G.mem_ker_piece hhom).1 ((G.isHomogeneous_representative hhom hd).map_mem hy)

end Representative

/-! ### A homogeneous section of the differential onto its image -/

variable [Module.Projective R (range d)]

/-- A homogeneous section of degree `-r` of the corestriction of `d` to its image. -/
private noncomputable def rangeSection : range d →ₗ[R] M :=
  Classical.choose ((G.isHomogeneous_rangeRestrict hhom).exists_rightInverse
    d.surjective_rangeRestrict)

private theorem rangeRestrict_comp_rangeSection :
    d.rangeRestrict ∘ₗ G.rangeSection hhom = LinearMap.id :=
  (Classical.choose_spec ((G.isHomogeneous_rangeRestrict hhom).exists_rightInverse
    d.surjective_rangeRestrict)).1

private theorem isHomogeneous_rangeSection :
    LinearMap.IsHomogeneous (G.rangeSection hhom)
      (G.submodule (range d) hhom.isHomogeneous_range).piece G.piece (-r) :=
  (Classical.choose_spec ((G.isHomogeneous_rangeRestrict hhom).exists_rightInverse
    d.surjective_rangeRestrict)).2

private theorem rangeRestrict_rangeSection (b : range d) :
    d.rangeRestrict (G.rangeSection hhom b) = b :=
  LinearMap.congr_fun (G.rangeRestrict_comp_rangeSection hhom) b

/-- The section is a preimage under `d`. -/
private theorem apply_rangeSection (b : range d) : d (G.rangeSection hhom b) = b :=
  congrArg Subtype.val (G.rangeRestrict_rangeSection hhom b)

/-! ### The projection onto the homology -/

private theorem cycleProjection_mem_ker (x : M) :
    x - G.rangeSection hhom (d.rangeRestrict x) ∈ LinearMap.ker d := by
  rw [LinearMap.mem_ker, map_sub, apply_rangeSection, codRestrict_apply, sub_self]

/-- The projection `q = 1 - s d` onto the cycles. -/
private noncomputable def cycleProjection : M →ₗ[R] LinearMap.ker d :=
  (LinearMap.id - G.rangeSection hhom ∘ₗ d.rangeRestrict).codRestrict (LinearMap.ker d)
    (G.cycleProjection_mem_ker hhom)

private theorem coe_cycleProjection (x : M) :
    (G.cycleProjection hhom x : M) = x - G.rangeSection hhom (d.rangeRestrict x) :=
  rfl

private theorem cycleProjection_of_mem_ker {x : M} (hx : x ∈ LinearMap.ker d) :
    G.cycleProjection hhom x = ⟨x, hx⟩ := by
  apply Subtype.ext
  rw [coe_cycleProjection, LinearMap.mem_ker.1 (d.ker_rangeRestrict.ge hx), map_zero, sub_zero]

private theorem cycleProjection_rangeSection (b : range d) :
    G.cycleProjection hhom (G.rangeSection hhom b) = 0 := by
  apply Subtype.ext
  rw [coe_cycleProjection, rangeRestrict_rangeSection, sub_self, ZeroMemClass.coe_zero]

private theorem isHomogeneous_cycleProjection :
    LinearMap.IsHomogeneous (G.cycleProjection hhom) G.piece (G.ker hhom).piece 0 :=
  LinearMap.isHomogeneous_def.2 fun p x hx ↦ by
    rw [add_zero, mem_ker_piece, coe_cycleProjection]
    exact Submodule.sub_mem _ hx <| by
      simpa only [add_neg_cancel_right] using (G.isHomogeneous_rangeSection hhom).map_mem
        ((G.isHomogeneous_rangeRestrict hhom).map_mem hx)

/-- The projection: the class of the cycle `q x`. -/
private noncomputable def proj : M →ₗ[R] d.homology hd :=
  d.homologyπ hd ∘ₗ G.cycleProjection hhom

private theorem proj_apply (x : M) :
    G.proj hhom hd x = d.homologyπ hd (G.cycleProjection hhom x) :=
  rfl

private theorem proj_apply_apply (x : M) : G.proj hhom hd (d x) = 0 := by
  rw [proj_apply, G.cycleProjection_of_mem_ker hhom (range_le_ker_iff.2 hd (mem_range_self d x)),
    homologyπ_eq_zero_iff]
  exact mem_range_self d x

private theorem proj_rangeSection (b : range d) : G.proj hhom hd (G.rangeSection hhom b) = 0 := by
  rw [proj_apply, cycleProjection_rangeSection, map_zero]

private theorem isHomogeneous_proj :
    LinearMap.IsHomogeneous (G.proj hhom hd) G.piece (G.homology hhom hd).piece 0 :=
  LinearMap.isHomogeneous_def.2 fun _ x hx ↦ by
    rw [proj_apply]
    simpa only [add_zero] using (G.isHomogeneous_homologyπ hhom hd).map_mem
      ((G.isHomogeneous_cycleProjection hhom).map_mem hx)

/-! ### The homotopy -/

variable [Module.Projective R (d.homology hd)]

private theorem cycleProjection_incl (y : d.homology hd) :
    G.cycleProjection hhom (G.incl hhom hd y) = G.representative hhom hd y :=
  G.cycleProjection_of_mem_ker hhom (G.representative hhom hd y).property

private theorem proj_incl (y : d.homology hd) : G.proj hhom hd (G.incl hhom hd y) = y := by
  rw [proj_apply, cycleProjection_incl, homologyπ_representative]

/-- The cycle `q x - i (p x)` is a boundary, since its class vanishes. -/
private theorem cycleProjection_sub_incl_proj_mem_range (x : M) :
    (G.cycleProjection hhom x : M) - G.incl hhom hd (G.proj hhom hd x) ∈ range d := by
  have h := (d.homologyπ_eq_zero_iff hd
    (G.cycleProjection hhom x - G.representative hhom hd (G.proj hhom hd x))).1 (by
      rw [map_sub, homologyπ_representative, proj_apply, sub_self])
  rw [incl_apply]
  simpa only [Submodule.coe_sub] using h

/-- The boundary `q x - i (p x)`. -/
private noncomputable def residual : M →ₗ[R] range d :=
  ((LinearMap.ker d).subtype ∘ₗ G.cycleProjection hhom -
      G.incl hhom hd ∘ₗ G.proj hhom hd).codRestrict (range d)
    (G.cycleProjection_sub_incl_proj_mem_range hhom hd)

private theorem coe_residual (x : M) :
    (G.residual hhom hd x : M) =
      G.cycleProjection hhom x - G.incl hhom hd (G.proj hhom hd x) :=
  rfl

private theorem residual_apply (x : M) : G.residual hhom hd (d x) = d.rangeRestrict x := by
  apply Subtype.ext
  rw [coe_residual, proj_apply_apply, map_zero, sub_zero,
    G.cycleProjection_of_mem_ker hhom (range_le_ker_iff.2 hd (mem_range_self d x)),
    codRestrict_apply]

private theorem residual_incl (y : d.homology hd) : G.residual hhom hd (G.incl hhom hd y) = 0 := by
  apply Subtype.ext
  rw [coe_residual, proj_incl, cycleProjection_incl, incl_apply, sub_self,
    ZeroMemClass.coe_zero]

private theorem residual_rangeSection (b : range d) :
    G.residual hhom hd (G.rangeSection hhom b) = 0 := by
  apply Subtype.ext
  rw [coe_residual, cycleProjection_rangeSection, proj_rangeSection, map_zero, sub_zero,
    ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]

/-- The homotopy `h x = s (q x - i (p x))`. -/
private noncomputable def homotopy : Module.End R M :=
  G.rangeSection hhom ∘ₗ G.residual hhom hd

private theorem homotopy_apply (x : M) :
    G.homotopy hhom hd x = G.rangeSection hhom (G.residual hhom hd x) :=
  rfl

private theorem homotopy_rangeSection (b : range d) :
    G.homotopy hhom hd (G.rangeSection hhom b) = 0 := by
  rw [homotopy_apply, residual_rangeSection, map_zero]

/-! ### The contraction -/

/-- A graded module with a square-zero differential `d` of degree `r` **contracts onto its
homology** `ker d ⧸ im d` with zero differential when the image and the homology of `d` are
projective, in particular over a division ring.  The inclusion chooses
homogeneous cycle representatives, the projection takes the class of the cycle `x - s (d x)` for
a homogeneous section `s` of `d` onto its image, and the homotopy is `s` applied to the boundary
`x - s (d x) - i (p x)`.  The inclusion and projection have degree zero and the homotopy has
degree `-r` (`isHomogeneous_homologyContraction_incl`, `isHomogeneous_homologyContraction_proj`,
`isHomogeneous_homologyContraction_homotopy`). -/
noncomputable def homologyContraction :
    LinearSpecialContraction d (0 : Module.End R (d.homology hd)) where
  incl := G.incl hhom hd
  proj := G.proj hhom hd
  homotopy := G.homotopy hhom hd
  dM_comp_incl := LinearMap.ext fun y ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply, map_zero, incl_apply]
    exact (G.representative hhom hd y).property
  proj_comp_dM := LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, proj_apply_apply, LinearMap.zero_comp, LinearMap.zero_apply]
  proj_comp_incl := LinearMap.ext (G.proj_incl hhom hd)
  dM_comp_homotopy_add_homotopy_comp_dM := LinearMap.ext fun x ↦ by
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, homotopy_apply,
      apply_rangeSection, coe_residual, homotopy_apply, residual_apply, LinearMap.sub_apply,
      LinearMap.id_apply, LinearMap.comp_apply, coe_cycleProjection]
    abel
  homotopy_comp_incl := LinearMap.ext fun y ↦ by
    rw [LinearMap.comp_apply, homotopy_apply, residual_incl, map_zero, LinearMap.zero_apply]
  proj_comp_homotopy := LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, homotopy_apply, proj_rangeSection, LinearMap.zero_apply]
  homotopy_comp_homotopy := LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, G.homotopy_apply hhom hd x, homotopy_rangeSection,
      LinearMap.zero_apply]

private theorem homologyContraction_incl : (G.homologyContraction hhom hd).incl = G.incl hhom hd :=
  rfl

private theorem homologyContraction_proj : (G.homologyContraction hhom hd).proj = G.proj hhom hd :=
  rfl

private theorem homologyContraction_homotopy :
    (G.homologyContraction hhom hd).homotopy = G.homotopy hhom hd :=
  rfl

/-- The inclusion of the homology contraction takes values in the cycles. -/
theorem homologyContraction_incl_mem_ker (y : d.homology hd) :
    (G.homologyContraction hhom hd).incl y ∈ LinearMap.ker d := by
  rw [homologyContraction_incl, incl_apply]
  exact (G.representative hhom hd y).property

/-- The inclusion of the homology contraction chooses a cycle representing the given class. -/
theorem homologyπ_homologyContraction_incl (y : d.homology hd) :
    d.homologyπ hd ⟨_, G.homologyContraction_incl_mem_ker hhom hd y⟩ = y := by
  simp only [homologyContraction_incl, incl_apply, Subtype.coe_eta]
  exact G.homologyπ_representative hhom hd y

/-- The inclusion of the homology contraction chooses a cycle representing the given class.
This is `homologyπ_homologyContraction_incl` in simp-normal form, since `simp` rewrites
`LinearMap.homologyπ` to `Submodule.Quotient.mk`. -/
@[simp]
theorem mk_homologyContraction_incl (y : d.homology hd) :
    (Submodule.Quotient.mk ⟨_, G.homologyContraction_incl_mem_ker hhom hd y⟩ : d.homology hd) =
      y := by
  rw [← d.homologyπ_apply hd, homologyπ_homologyContraction_incl]

/-- The projection of the homology contraction sends a cycle to its homology class. -/
@[simp]
theorem homologyContraction_proj_of_mem_ker {x : M} (hx : x ∈ LinearMap.ker d) :
    (G.homologyContraction hhom hd).proj x = d.homologyπ hd ⟨x, hx⟩ := by
  rw [homologyContraction_proj, proj_apply, G.cycleProjection_of_mem_ker hhom hx]

/-- The inclusion of the homology contraction has degree zero. -/
theorem isHomogeneous_homologyContraction_incl :
    LinearMap.IsHomogeneous (G.homologyContraction hhom hd).incl
      (G.homology hhom hd).piece G.piece 0 := by
  rw [homologyContraction_incl]
  exact G.isHomogeneous_incl hhom hd

/-- The projection of the homology contraction has degree zero. -/
theorem isHomogeneous_homologyContraction_proj :
    LinearMap.IsHomogeneous (G.homologyContraction hhom hd).proj G.piece
      (G.homology hhom hd).piece 0 := by
  rw [homologyContraction_proj]
  exact G.isHomogeneous_proj hhom hd

/-- The homotopy of the homology contraction has degree `-r`. -/
theorem isHomogeneous_homologyContraction_homotopy :
    LinearMap.IsHomogeneous (G.homologyContraction hhom hd).homotopy G.piece G.piece
      (-r) :=
  LinearMap.isHomogeneous_def.2 fun p x hx ↦ by
    rw [homologyContraction_homotopy, homotopy_apply]
    refine (G.isHomogeneous_rangeSection hhom).map_mem ?_
    rw [mem_submodule_piece, coe_residual]
    refine Submodule.sub_mem _ ?_ ?_
    · simpa only [add_zero, mem_ker_piece] using
        (G.isHomogeneous_cycleProjection hhom).map_mem hx
    · simpa only [add_zero] using
        (G.isHomogeneous_incl hhom hd).map_mem ((G.isHomogeneous_proj hhom hd).map_mem hx)

end TauCeti.InternalGrading
