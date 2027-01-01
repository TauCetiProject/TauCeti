/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.PiDegree
public import TauCeti.Algebra.Homology.DG.Twisted.Complex

/-!
# Twisted complexes with coefficients in degree zero

Let `m` be a twisting cocycle over a differential graded algebra `𝒜`, on a finite set `P` of
generators graded by `ind`, and let `V` be a right module over `𝒜` concentrated in degree zero. The
twisted complex `V ⊗ ⟨P⟩` is the module of functions `P → V`, in which a function supported at `x`
has degree `-ind x`. Classical complexes with local coefficients, such as those of Morse and Floer
theory, are modules of families `∀ x, W x` whose modules `W x` vary with the generator, each
identified with `V`. This file compares the two: if the identifications `e x : V ≃ W x` carry the
twisted differential to an endomorphism `D` of `∀ x, W x`, then `D` squares to zero
(`TauCeti.TwistingCocycle.apply_apply_eq_zero_of_piCongrRight_twistedDifferential`) and the twisted
complex is isomorphic to the complex of `D`, graded by `-ind`
(`TauCeti.map_piCongrRight_twistedTotalGrading_trivialGrading`,
`TauCeti.TwistingCocycle.twistedCochainComplexIsoOfPiCongrRight`).

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §1.4.
-/

public section

open CategoryTheory

namespace TauCeti

universe uR uA uM uP

variable {R : Type uR} {A : Type uA} {V : Type uM} [CommRing R] [AddCommGroup V] [Module R V]
  {P : Type uP} {ind : P → ℤ} {W : P → Type uM} [∀ x, AddCommGroup (W x)] [∀ x, Module R (W x)]
  (e : ∀ x, V ≃ₗ[R] W x)

/-- **The gradings agree.** Identifications `e x : V ≃ W x` carry the functions `P → V` of total
degree `n`, for `V` concentrated in degree zero, onto the families supported on the generators of
index `-n`. -/
theorem map_piCongrRight_twistedTotalGrading_trivialGrading (n : ℤ) :
    (twistedTotalGrading (trivialGrading R V) ind n).map
        (LinearEquiv.piCongrRight e : (P → V) →ₗ[R] ∀ x, W x) =
      piDegreePiece R W (fun x ↦ -ind x) n := by
  ext c
  rw [Submodule.mem_map_equiv, mem_twistedTotalGrading_iff, mem_piDegreePiece_iff]
  refine forall_congr' fun x ↦ ?_
  rw [mem_trivialGrading_iff, LinearEquiv.piCongrRight_symm, LinearEquiv.piCongrRight_apply,
    LinearEquiv.map_eq_zero_iff, or_iff_not_imp_left]
  exact imp_congr_left (not_congr (by omega))

namespace TwistingCocycle

variable [Ring A] [Algebra R A] [Fintype P] {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]
  {d : A →ₗ[R] A} {h : IsDGAlgebra 𝒜 d} [Module Aᵐᵒᵖ V] [IsScalarTower R Aᵐᵒᵖ V]
  [SMulCommClass R Aᵐᵒᵖ V]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece (trivialGrading R V)]
  {m : TwistingCocycle 𝒜 d P ind} {dV : V →ₗ[R] V} (hV : IsDGRightModule h (trivialGrading R V) dV)
  {D : (∀ x, W x) →ₗ[R] ∀ x, W x}
  (he : ∀ g, LinearEquiv.piCongrRight e (twistedDifferential m.m (trivialGrading R V) dV g) =
    D (LinearEquiv.piCongrRight e g))

include hV he in
/-- An endomorphism identified with the differential of a twisted complex squares to zero. -/
theorem apply_apply_eq_zero_of_piCongrRight_twistedDifferential (c : ∀ x, W x) : D (D c) = 0 := by
  obtain ⟨g, rfl⟩ := (LinearEquiv.piCongrRight e).surjective c
  rw [← he, ← he, m.twistedDifferential_sq_zero dV hV, map_zero]

variable {G : ℤ → Submodule R (∀ x, W x)}
  (hG : ∀ n, (twistedTotalGrading (trivialGrading R V) ind n).map
    (LinearEquiv.piCongrRight e : (P → V) →ₗ[R] ∀ x, W x) = G n)
  {hdeg : LinearMap.IsHomogeneous D G G 1} {hsq : ∀ n (c : G n), D (D c) = 0}

/-- The identifications `e x : V ≃ W x`, on the chains of degree `n`. -/
private noncomputable def twistedCochainComplexXEquivOfPiCongrRight (n : ℤ) :
    (m.twistedCochainComplex dV hV).X n ≃ₗ[R] (gradedCochainComplex G D hdeg hsq).X n :=
  (twistedCochainComplexXEquiv m.mem_graded m.twisting hV n).trans
    (((LinearEquiv.piCongrRight e).ofSubmodules _ _ (hG n)).trans
      (gradedCochainComplexXEquiv n).symm)

private theorem gradedCochainComplexXEquiv_twistedCochainComplexXEquivOfPiCongrRight (n : ℤ)
    (g : (m.twistedCochainComplex dV hV).X n) :
    (gradedCochainComplexXEquiv n
        (twistedCochainComplexXEquivOfPiCongrRight (hdeg := hdeg) (hsq := hsq) e hV hG n g) :
          ∀ x, W x) =
      LinearEquiv.piCongrRight e (twistedCochainComplexXEquiv m.mem_graded m.twisting hV n g) :=
  -- The composite of linear equivalences unfolds to `piCongrRight e`, read back through the inverse
  -- of `gradedCochainComplexXEquiv`.
  congrArg Subtype.val (LinearEquiv.apply_symm_apply (gradedCochainComplexXEquiv n) _)

/-- **Twisted complexes with coefficients in degree zero.** If the identifications `e x : V ≃ W x`
carry the twisted differential of a twisting cocycle `m`, with coefficients in a module `V`
concentrated in degree zero, to the endomorphism `D` of the families `∀ x, W x`, then they give an
isomorphism from the twisted complex to the complex of `D` graded by `G`. The grading `G` is any
grading onto which `e` carries the chains of each total degree, such as the families supported on
the generators of index `-n` (`TauCeti.map_piCongrRight_twistedTotalGrading_trivialGrading`). -/
noncomputable def twistedCochainComplexIsoOfPiCongrRight :
    m.twistedCochainComplex dV hV ≅ gradedCochainComplex G D hdeg hsq :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (twistedCochainComplexXEquivOfPiCongrRight e hV hG n).toModuleIso) fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      refine ModuleCat.hom_ext (LinearMap.ext fun g ↦
        (gradedCochainComplexXEquiv (i + 1)).injective (Subtype.ext ?_))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.toModuleIso_hom,
        ModuleCat.hom_ofHom, LinearEquiv.coe_toLinearMap]
      -- Both composites send `g` to the image of its twisted differential.
      rw [gradedCochainComplexXEquiv_d,
        gradedCochainComplexXEquiv_twistedCochainComplexXEquivOfPiCongrRight,
        gradedCochainComplexXEquiv_twistedCochainComplexXEquivOfPiCongrRight, ← he,
        twistedCochainComplexXEquiv_d]

/-- On the chains of degree `n`, the isomorphism `twistedCochainComplexIsoOfPiCongrRight` is the
identification `e x` at each generator `x`. -/
@[simp]
theorem gradedCochainComplexXEquiv_twistedCochainComplexIsoOfPiCongrRight_hom_f (n : ℤ)
    (g : (m.twistedCochainComplex dV hV).X n) :
    (gradedCochainComplexXEquiv n
        (((twistedCochainComplexIsoOfPiCongrRight (hdeg := hdeg) (hsq := hsq) e hV he hG).hom.f
          n).hom g) : ∀ x, W x) =
      LinearEquiv.piCongrRight e (twistedCochainComplexXEquiv m.mem_graded m.twisting hV n g) :=
  gradedCochainComplexXEquiv_twistedCochainComplexXEquivOfPiCongrRight e hV hG n g

/-- On the chains of degree `n`, the inverse of the isomorphism
`twistedCochainComplexIsoOfPiCongrRight` is the inverse of the identification `e x` at each
generator `x`. -/
@[simp]
theorem twistedCochainComplexXEquiv_twistedCochainComplexIsoOfPiCongrRight_inv_f (n : ℤ)
    (c : (gradedCochainComplex G D hdeg hsq).X n) :
    (twistedCochainComplexXEquiv m.mem_graded m.twisting hV n
        (((twistedCochainComplexIsoOfPiCongrRight e hV he hG).inv.f n).hom c) : P → V) =
      (LinearEquiv.piCongrRight e).symm (gradedCochainComplexXEquiv n c : ∀ x, W x) := by
  rw [LinearEquiv.eq_symm_apply,
    ← gradedCochainComplexXEquiv_twistedCochainComplexIsoOfPiCongrRight_hom_f e hV he hG n]
  -- The component of the isomorphism undoes that of its inverse.
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, Iso.inv_hom_id,
    HomologicalComplex.id_f, ModuleCat.id_apply]

end TwistingCocycle

end TauCeti
