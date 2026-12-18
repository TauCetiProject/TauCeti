/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Symplectic.Generation
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Subdirect
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Unbalanced unipotent pairs in symplectic spaces

Passing to symplectic coordinates preserves unipotence and the dimension of
the fixed space. In dimension two this gives a simultaneous lifting criterion
for any finite family of homomorphisms to the isometry group.
-/

public section

open Function Matrix Module TauCeti

namespace LinearMap.BilinForm

section Coordinates

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {ω : LinearMap.BilinForm R V} {m : ℕ} {e : V ≃ₗ[R] (Fin (m + m) → R)}
  (he : ∀ x y, ω x y = e x ⬝ᵥ (JFin m R *ᵥ e y))

/-- The standard representation in symplectic coordinates is conjugate to the
original action on the underlying module. -/
theorem toLin_isometryGroupEquivGLSymplecticFin (g : ω.isometryGroup) :
    Matrix.GeneralLinearGroup.toLin (isometryGroupEquivGLSymplecticFin he g).val =
      GeneralLinearGroup.congrLinearEquiv e (GeneralLinearGroup.ofLinearEquiv g.val) := by
  apply Units.ext
  apply LinearMap.ext
  intro u
  rw [Matrix.GeneralLinearGroup.coe_toLin, Matrix.mulVecLin_apply,
    GeneralLinearGroup.congrLinearEquiv_apply]
  simp only [GeneralLinearGroup.coe_ofLinearEquiv, LinearEquiv.trans_apply,
    GeneralLinearGroup.coe_toLinearEquiv]
  exact isometryGroupEquivGLSymplecticFin_apply_mulVec he g u

/-- Unipotence of an isometry can be tested in any symplectic coordinates. -/
theorem isUnipotent_isometryGroupEquivGLSymplecticFin_iff (g : ω.isometryGroup) :
    (Matrix.GeneralLinearGroup.toLin (isometryGroupEquivGLSymplecticFin he g).val).IsUnipotent ↔
      (GeneralLinearGroup.ofLinearEquiv g.val).IsUnipotent := by
  rw [toLin_isometryGroupEquivGLSymplecticFin, GeneralLinearGroup.isUnipotent_congrLinearEquiv_iff]

/-- Symplectic coordinates preserve the dimension of the fixed submodule. -/
theorem finrank_fixedSubmodule_isometryGroupEquivGLSymplecticFin (g : ω.isometryGroup) :
    finrank R (Matrix.GeneralLinearGroup.toLin
      (isometryGroupEquivGLSymplecticFin he g).val).toLinearEquiv.toLinearMap.fixedSubmodule =
    finrank R g.val.toLinearMap.fixedSubmodule := by
  have hconj :
      (GeneralLinearGroup.congrLinearEquiv e
        (GeneralLinearGroup.ofLinearEquiv g.val)).toLinearEquiv.toLinearMap =
        e.conj g.val.toLinearMap := by
    apply LinearMap.ext
    intro x
    simp only [GeneralLinearGroup.congrLinearEquiv_apply, LinearEquiv.coe_toLinearMap,
      GeneralLinearGroup.coe_toLinearEquiv, GeneralLinearGroup.coe_ofLinearEquiv,
      LinearEquiv.trans_apply, LinearEquiv.conj_apply_apply]
  rw [toLin_isometryGroupEquivGLSymplecticFin, hconj, LinearMap.fixedSubmodule_eq_ker,
    LinearMap.fixedSubmodule_eq_ker]
  have h := e.finrank_ker_conj (g.val.toLinearMap - LinearMap.id)
  rw [map_sub, LinearEquiv.conj_id] at h
  exact h

end Coordinates

/-- For a symplectic plane over a field with a nonzero element of square different
from one, surjective homomorphisms to its isometry group are jointly surjective if
each pair admits unipotent images with unequal fixed-space dimensions. -/
theorem IsAlt.surjective_pi_of_unbalanced_unipotents_finrank_two
    {K V G ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G] [Finite ι]
    {ω : LinearMap.BilinForm K V} (hω : ω.IsAlt) (hnd : ω.Nondegenerate)
    (hd : finrank K V = 2) {a : K} (ha : a ≠ 0) (ha' : a ^ 2 ≠ 1)
    {f : ι → G →* ω.isometryGroup} (hf : ∀ i, Surjective (f i))
    (hpair : Pairwise fun i j ↦ ∃ x : G,
      (GeneralLinearGroup.ofLinearEquiv (f i x).val).IsUnipotent ∧
      (GeneralLinearGroup.ofLinearEquiv (f j x).val).IsUnipotent ∧
      finrank K (f i x).val.toLinearMap.fixedSubmodule ≠
        finrank K (f j x).val.toLinearMap.fixedSubmodule) :
    Surjective (MonoidHom.pi f) := by
  have : FiniteDimensional K V := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨m, e, he⟩ := hω.exists_linearEquiv_eq_dotProduct_JFin_mulVec hnd
  have hm := e.finrank_eq
  rw [hd, finrank_pi, Fintype.card_fin] at hm
  have hm' : m = 1 := by omega
  subst m
  let E := isometryGroupEquivGLSymplecticFin he
  let F : ι → G →* GLSymplecticFin 1 K := fun i ↦ E.toMonoidHom.comp (f i)
  have hF : Surjective (MonoidHom.pi F) := by
    refine GLSymplecticFin.surjective_pi_of_unbalanced_unipotents ha ha'
      (f := F) (fun i ↦ E.surjective.comp (hf i)) ?_
    intro i j hij
    obtain ⟨x, hi, hj, hne⟩ := hpair hij
    refine ⟨x, (isUnipotent_isometryGroupEquivGLSymplecticFin_iff he _).mpr hi,
      (isUnipotent_isometryGroupEquivGLSymplecticFin_iff he _).mpr hj, ?_⟩
    have d := finrank_fixedSubmodule_isometryGroupEquivGLSymplecticFin he
    exact fun h ↦ hne ((d (f i x)).symm.trans (h.trans (d (f j x))))
  intro g
  obtain ⟨x, hx⟩ := hF (fun i ↦ E (g i))
  exact ⟨x, funext fun i ↦ E.injective (congrFun hx i)⟩

end LinearMap.BilinForm
