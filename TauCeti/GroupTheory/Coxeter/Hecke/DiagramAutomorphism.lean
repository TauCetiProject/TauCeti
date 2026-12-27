/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.DiagramAutomorphism
public import TauCeti.GroupTheory.Coxeter.Hecke.Basic
import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# Homomorphisms of Iwahori–Hecke algebras induced by maps of index types

Let `f : B → B'` be a map of index types along which two Coxeter matrices agree,
`M i j = M' (f i) (f j)`. The assignment `T i ↦ T (f i)` respects the quadratic and the braid
relations, so it defines a homomorphism of Iwahori–Hecke algebras. It is the counterpart of the
homomorphism `CoxeterSystem.parabolicHom` of Coxeter groups, and sends `T_w` to `T_(w')`, where `w'`
is the image of `w`.

For a diagram automorphism `e` of `M`, this gives an automorphism of the Hecke algebra of `M`. It
is the counterpart of `CoxeterSystem.diagramAut`.

## Main definitions

* `CoxeterMatrix.HeckeAlgebra.parabolicHom`: the homomorphism with `T i ↦ T (f i)`.
* `CoxeterMatrix.HeckeAlgebra.diagramAut`: the automorphism induced by a diagram automorphism.

## Main results

* `CoxeterMatrix.HeckeAlgebra.parabolicHom_Tw`, `CoxeterMatrix.HeckeAlgebra.diagramAut_Tw`: the
  images of the elements `T_w`.
* `CoxeterMatrix.HeckeAlgebra.diagramAut_refl`, `CoxeterMatrix.HeckeAlgebra.diagramAut_symm`,
  `CoxeterMatrix.HeckeAlgebra.diagramAut_trans`: functoriality in the diagram automorphism.

## References

* M. Geck and G. Pfeiffer, *Characters of Finite Coxeter Groups and Iwahori–Hecke Algebras*,
  OUP (2000).
-/

public section

open CoxeterSystem

namespace CoxeterMatrix.HeckeAlgebra

variable {B B' B'' : Type*} {M : CoxeterMatrix B} {M' : CoxeterMatrix B'} {M'' : CoxeterMatrix B''}
  {R : Type*} [CommSemiring R] (c : R)

section ParabolicHom

variable {f : B → B'} (hf : ∀ i j, M i j = M' (f i) (f j))

/-- The homomorphism of Iwahori–Hecke algebras induced by a map `f` of index types along which the
Coxeter matrices agree: it sends `T i` to `T (f i)`. -/
def parabolicHom : M.HeckeAlgebra c →ₐ[R] M'.HeckeAlgebra c :=
  lift (fun i ↦ T M' c (f i)) (fun i ↦ T_mul_self M' c (f i)) fun i j ↦ by
    have h := prod_map_T_braidWord M' c (f i) (f j)
    simp only [braidWord, ← hf, ← TauCeti.map_alternatingWord, List.map_map] at h
    exact h

/-- The homomorphism `CoxeterMatrix.HeckeAlgebra.parabolicHom` sends `T i` to `T (f i)`. -/
@[simp]
theorem parabolicHom_T (i : B) : parabolicHom c hf (T M c i) = T M' c (f i) :=
  lift_T ..

/-- The identity of index types induces the identity. -/
@[simp]
theorem parabolicHom_id (hid : ∀ i j, M i j = M (id i) (id j)) :
    parabolicHom c hid = AlgHom.id R (M.HeckeAlgebra c) :=
  hom_ext fun i ↦ by simp

/-- The homomorphisms `CoxeterMatrix.HeckeAlgebra.parabolicHom` compose along composites of maps of
index types. -/
theorem parabolicHom_comp {g : B' → B''} (hg : ∀ i j, M' i j = M'' (g i) (g j))
    (hgf : ∀ i j, M i j = M'' ((g ∘ f) i) ((g ∘ f) j)) :
    (parabolicHom c hg).comp (parabolicHom c hf) = parabolicHom c hgf :=
  hom_ext fun i ↦ by simp

variable {W W' : Type*} [Group W] [Group W'] (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W')

/-- The homomorphism `CoxeterMatrix.HeckeAlgebra.parabolicHom` sends `T_w` to the basis element of
the image of `w` under `CoxeterSystem.parabolicHom`. -/
theorem parabolicHom_Tw (w : W) :
    parabolicHom c hf (Tw c cs w) = Tw c cs' (cs.parabolicHom cs' hf w) := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [parabolicHom_wordProd, Tw_wordProd hω, Tw_wordProd ((cs.isReduced_map_iff hf).mpr hω),
    map_list_prod, List.map_map, List.map_map]
  simp [Function.comp_def]

end ParabolicHom

section DiagramAut

variable (e : B ≃ B) (he : ∀ i j, M (e i) (e j) = M i j)

/-- The automorphism of the Iwahori–Hecke algebra induced by a diagram automorphism `e`: it sends
`T i` to `T (e i)`. -/
def diagramAut : M.HeckeAlgebra c ≃ₐ[R] M.HeckeAlgebra c :=
  AlgEquiv.ofAlgHom (parabolicHom c fun i j ↦ (he i j).symm)
    (parabolicHom c (f := e.symm) fun i j ↦ by simpa using he (e.symm i) (e.symm j))
    (hom_ext fun i ↦ by simp) (hom_ext fun i ↦ by simp)

/-- The automorphism induced by a diagram automorphism `e` is
`CoxeterMatrix.HeckeAlgebra.parabolicHom` along `e`. -/
theorem diagramAut_apply (x : M.HeckeAlgebra c) :
    diagramAut c e he x = parabolicHom c (fun i j ↦ (he i j).symm) x :=
  (rfl)

/-- The automorphism induced by a diagram automorphism `e` sends `T i` to `T (e i)`. -/
@[simp]
theorem diagramAut_T (i : B) : diagramAut c e he (T M c i) = T M c (e i) :=
  (diagramAut_apply c e he _).trans (parabolicHom_T c _ i)

/-- The inverse of the automorphism induced by a diagram automorphism `e` sends `T i` to
`T (e⁻¹ i)`. -/
@[simp]
theorem diagramAut_symm_T (i : B) : (diagramAut c e he).symm (T M c i) = T M c (e.symm i) := by
  rw [AlgEquiv.symm_apply_eq, diagramAut_T, Equiv.apply_symm_apply]

/-- The identity permutation induces the identity automorphism. -/
@[simp]
theorem diagramAut_refl (hrefl : ∀ i j, M (Equiv.refl B i) (Equiv.refl B j) = M i j) :
    diagramAut c (Equiv.refl B) hrefl = AlgEquiv.refl :=
  AlgEquiv.coe_toAlgHom_injective (hom_ext fun i ↦ by simp)

/-- The inverse of the automorphism induced by `e` is the automorphism induced by `e.symm`. -/
theorem diagramAut_symm (he' : ∀ i j, M (e.symm i) (e.symm j) = M i j) :
    (diagramAut c e he).symm = diagramAut c e.symm he' :=
  AlgEquiv.coe_toAlgHom_injective (hom_ext fun i ↦ by simp)

/-- **Diagram automorphisms compose**: applying the automorphism induced by `e` and then the one
induced by `e'` is the automorphism induced by `e.trans e'`. -/
theorem diagramAut_trans (e' : B ≃ B) (he' : ∀ i j, M (e' i) (e' j) = M i j)
    (hee' : ∀ i j, M ((e.trans e') i) ((e.trans e') j) = M i j) :
    (diagramAut c e he).trans (diagramAut c e' he') = diagramAut c (e.trans e') hee' :=
  AlgEquiv.coe_toAlgHom_injective (hom_ext fun i ↦ by simp)

/-- Applying the automorphisms induced by `e` and then by `e'` is applying the automorphism induced
by `e.trans e'`. -/
theorem diagramAut_apply_diagramAut (e' : B ≃ B) (he' : ∀ i j, M (e' i) (e' j) = M i j)
    (hee' : ∀ i j, M ((e.trans e') i) ((e.trans e') j) = M i j) (x : M.HeckeAlgebra c) :
    diagramAut c e' he' (diagramAut c e he x) = diagramAut c (e.trans e') hee' x := by
  rw [← diagramAut_trans c e he e' he' hee', AlgEquiv.trans_apply]

/-- The automorphism of the Hecke algebra induced by a diagram automorphism sends `T_w` to the basis
element of the image of `w` under the automorphism of the Coxeter group. -/
@[simp]
theorem diagramAut_Tw {W : Type*} [Group W] (cs : CoxeterSystem M W) (w : W) :
    diagramAut c e he (Tw c cs w) = Tw c cs (cs.diagramAut e he w) := by
  rw [diagramAut_apply, parabolicHom_Tw c _ cs cs, CoxeterSystem.diagramAut_apply]

/-- The inverse of the automorphism of the Hecke algebra induced by a diagram automorphism sends
`T_w` to the basis element of the image of `w` under the inverse of the automorphism of the Coxeter
group. -/
@[simp]
theorem diagramAut_symm_Tw {W : Type*} [Group W] (cs : CoxeterSystem M W) (w : W) :
    (diagramAut c e he).symm (Tw c cs w) = Tw c cs ((cs.diagramAut e he).symm w) := by
  rw [AlgEquiv.symm_apply_eq, diagramAut_Tw, MulEquiv.apply_symm_apply]

end DiagramAut

end CoxeterMatrix.HeckeAlgebra
