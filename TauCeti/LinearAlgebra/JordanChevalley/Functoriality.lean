/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.JordanChevalley.Multiplicative
public import TauCeti.LinearAlgebra.GeneralLinearGroup.Intertwining

import TauCeti.LinearAlgebra.End.LocallyNilpotent
import TauCeti.LinearAlgebra.GeneralLinearGroup.Basic
import TauCeti.LinearAlgebra.JordanChevalley.Additive

/-!
# Functoriality of the multiplicative Jordan decomposition

The multiplicative Jordan--Chevalley decomposition of a linear automorphism does not depend on
the coordinates used to describe it.  A linear equivalence `e : V ≃ₗ[K] W` transports an
automorphism by conjugation.  This file proves that semisimplicity is invariant under this
transport and that both canonical Jordan factors commute with it.  More generally,
every linear map between finite-dimensional modules over a perfect field that intertwines two
automorphisms also intertwines their canonical semisimple and unipotent factors; no injectivity or
surjectivity assumption is needed.

In particular, the general-linear decomposition is invariant under a change of basis, as is
needed before it can be transported through a faithful representation of an affine algebraic
group.

## Main declarations

* `LinearMap.GeneralLinearGroup.isSemisimple_congrLinearEquiv_iff`: semisimplicity is invariant
  under linear conjugation.
* `LinearMap.GeneralLinearGroup.isSemisimple_conj_iff`: semisimplicity is invariant under
  conjugation within the general linear group.
* `LinearMap.GeneralLinearGroup.jordanDecomposition_congrLinearEquiv`: the canonical pair is
  equivariant under linear conjugation.
* `LinearMap.GeneralLinearGroup.semisimplePart_congrLinearEquiv` and
  `LinearMap.GeneralLinearGroup.unipotentPart_congrLinearEquiv`: the two factor formulas.
* `LinearMap.GeneralLinearGroup.comp_semisimplePart_eq_of_comp_eq`: intertwiners commute with
  semisimple factors.
* `LinearMap.GeneralLinearGroup.comp_unipotentPart_eq_of_comp_eq`: intertwiners commute with
  unipotent factors.

## References

* T. A. Springer, *Linear Algebraic Groups*, §2.4.
-/

public section

open Polynomial

namespace LinearMap.GeneralLinearGroup

open _root_.Module

universe u v w

variable {K : Type u} {V : Type v} {W : Type w}

section Predicates

variable [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Semisimplicity of a linear automorphism is invariant under transport by a linear
equivalence. -/
@[simp]
theorem isSemisimple_congrLinearEquiv_iff
    (e : V ≃ₗ[K] W) (g : GeneralLinearGroup K V) :
    IsSemisimple (LinearMap.GeneralLinearGroup.ofLinearEquiv
      (e.symm.trans (g.toLinearEquiv.trans e))) ↔ IsSemisimple g := by
  rw [isSemisimple_def, isSemisimple_def]
  symm
  apply LinearEquiv.isSemisimple_iff (e := e)
  ext x
  simp

/-- Semisimplicity is invariant under conjugation by a linear automorphism. -/
@[simp]
theorem isSemisimple_conj_iff (g h : GeneralLinearGroup K V) :
    IsSemisimple (h * g * h⁻¹) ↔ IsSemisimple g := by
  rw [← LinearMap.GeneralLinearGroup.congrLinearEquiv_toLinearEquiv,
    LinearMap.GeneralLinearGroup.congrLinearEquiv_apply]
  exact isSemisimple_congrLinearEquiv_iff h.toLinearEquiv g

end Predicates

section PerfectField

variable [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable [PerfectField K] [FiniteDimensional K V]

/-- The multiplicative Jordan--Chevalley decomposition commutes with transport by a linear
equivalence. -/
theorem jordanDecomposition_congrLinearEquiv
    (e : V ≃ₗ[K] W) (g : GeneralLinearGroup K V) :
    letI := FiniteDimensional.of_surjective e.toLinearMap e.surjective
    jordanDecomposition (LinearMap.GeneralLinearGroup.congrLinearEquiv e g) =
      (LinearMap.GeneralLinearGroup.congrLinearEquiv e (semisimplePart g),
        LinearMap.GeneralLinearGroup.congrLinearEquiv e (unipotentPart g)) := by
  let _ := FiniteDimensional.of_surjective e.toLinearMap e.surjective
  exact jordanDecomposition_map (LinearMap.GeneralLinearGroup.congrLinearEquiv e).toMonoidHom
    (fun h ↦ (isSemisimple_congrLinearEquiv_iff e _).2 h)
    (fun h ↦ (isUnipotent_congrLinearEquiv_iff e _).2 h) g

/-- The semisimple factor of the multiplicative Jordan decomposition commutes with transport by
a linear equivalence. -/
@[simp]
theorem semisimplePart_congrLinearEquiv
    (e : V ≃ₗ[K] W) (g : GeneralLinearGroup K V) :
    letI := FiniteDimensional.of_surjective e.toLinearMap e.surjective
    semisimplePart (LinearMap.GeneralLinearGroup.ofLinearEquiv
      (e.symm.trans (g.toLinearEquiv.trans e))) =
      LinearMap.GeneralLinearGroup.congrLinearEquiv e (semisimplePart g) := by
  let _ := FiniteDimensional.of_surjective e.toLinearMap e.surjective
  rw [← LinearMap.GeneralLinearGroup.congrLinearEquiv_apply e g]
  exact semisimplePart_map (LinearMap.GeneralLinearGroup.congrLinearEquiv e).toMonoidHom
    (fun h ↦ (isSemisimple_congrLinearEquiv_iff e _).2 h)
    (fun h ↦ (isUnipotent_congrLinearEquiv_iff e _).2 h) g

/-- The unipotent factor of the multiplicative Jordan decomposition commutes with transport by a
linear equivalence. -/
@[simp]
theorem unipotentPart_congrLinearEquiv
    (e : V ≃ₗ[K] W) (g : GeneralLinearGroup K V) :
    letI := FiniteDimensional.of_surjective e.toLinearMap e.surjective
    unipotentPart (LinearMap.GeneralLinearGroup.ofLinearEquiv
      (e.symm.trans (g.toLinearEquiv.trans e))) =
      LinearMap.GeneralLinearGroup.congrLinearEquiv e (unipotentPart g) := by
  let _ := FiniteDimensional.of_surjective e.toLinearMap e.surjective
  rw [← LinearMap.GeneralLinearGroup.congrLinearEquiv_apply e g]
  exact unipotentPart_map (LinearMap.GeneralLinearGroup.congrLinearEquiv e).toMonoidHom
    (fun h ↦ (isSemisimple_congrLinearEquiv_iff e _).2 h)
    (fun h ↦ (isUnipotent_congrLinearEquiv_iff e _).2 h) g

section Intertwining

variable [FiniteDimensional K W]

/-- A linear map intertwining two automorphisms also intertwines their semisimple factors. -/
theorem comp_semisimplePart_eq_of_comp_eq
    (f : V →ₗ[K] W) (g : GeneralLinearGroup K V) (h : GeneralLinearGroup K W)
    (hfg : f.comp (g : Module.End K V) = (h : Module.End K W).comp f) :
    f.comp (semisimplePart g : Module.End K V) =
      (semisimplePart h : Module.End K W).comp f := by
  have hg := isSemisimple_semisimplePart g
  have hh := isSemisimple_semisimplePart h
  rw [isSemisimple_def] at hg hh
  exact (Module.End.comp_eq_comp_of_locallyNilpotent_of_isSemisimple
    (isNilpotent_sub_semisimplePart g).exists_pow_apply_eq_zero hg
    (commute_sub_semisimplePart g) (isNilpotent_sub_semisimplePart h).exists_pow_apply_eq_zero
    hh (commute_sub_semisimplePart h)
    (by rw [sub_add_cancel, sub_add_cancel, hfg])).2

/-- A linear map intertwining two automorphisms also intertwines their unipotent factors. -/
theorem comp_unipotentPart_eq_of_comp_eq
    (f : V →ₗ[K] W) (g : GeneralLinearGroup K V) (h : GeneralLinearGroup K W)
    (hfg : f.comp (g : Module.End K V) = (h : Module.End K W).comp f) :
    f.comp (unipotentPart g : Module.End K V) =
      (unipotentPart h : Module.End K W).comp f := by
  have hs := comp_semisimplePart_eq_of_comp_eq f g h hfg
  have hs_inv := comp_inv_eq_inv_comp_iff.2 hs
  rw [unipotentPart_eq_semisimplePart_inv_mul,
    unipotentPart_eq_semisimplePart_inv_mul]
  apply LinearMap.ext
  intro x
  -- Expose multiplication of automorphisms as composition of their underlying endomorphisms.
  change f ((↑((semisimplePart g)⁻¹) : Module.End K V) ((g : Module.End K V) x)) =
    (↑((semisimplePart h)⁻¹) : Module.End K W) ((h : Module.End K W) (f x))
  calc
    _ = (↑((semisimplePart h)⁻¹) : Module.End K W)
        (f ((g : Module.End K V) x)) :=
      LinearMap.congr_fun hs_inv ((g : Module.End K V) x)
    _ = _ := congrArg (↑((semisimplePart h)⁻¹) : Module.End K W)
      (LinearMap.congr_fun hfg x)

end Intertwining

end PerfectField

end LinearMap.GeneralLinearGroup
