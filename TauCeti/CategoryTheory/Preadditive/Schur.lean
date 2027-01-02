/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Schur
public import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# Endomorphisms of a simple object are scalars

Let `k` be an algebraically closed field and `X` a simple object of a `k`-linear preadditive
category with kernels, whose endomorphisms form a finite-dimensional `k`-vector space. Schur's
lemma (`CategoryTheory.endomorphism_simple_eq_smul_id`) says that every endomorphism of `X` is a
scalar multiple `c • 𝟙 X` of the identity. We package this as a `k`-algebra isomorphism
`TauCeti.endAlgEquivOfSimple k X : End X ≃ₐ[k] k`, the inverse of the structure map
`algebraMap k (End X)`, which sends `c` to `c • 𝟙 X`.

Applied to a simple monoidal unit, this identifies the scalars `𝟙_ C ⟶ 𝟙_ C` of a fusion
category with elements of `k`, which is how traces and dimensions are read as numbers.

The finite-dimensionality assumption cannot be dropped: finite-dimensional vector spaces over
the rational function field `k(t)`, viewed as a `k`-linear category, have a simple unit whose
endomorphism algebra is `k(t)`.

## Main declarations

* `CategoryTheory.End.bijective_algebraMap_of_simple`: over any field `k`, if every endomorphism of
  a simple object is a scalar, the structure map `k → End X` is bijective;
* `TauCeti.endAlgEquivOfSimple`: the isomorphism `End X ≃ₐ[k] k`, whose inverse is
  `algebraMap k (End X)` by `TauCeti.endAlgEquivOfSimple_symm_apply` and
  `TauCeti.algebraMap_endAlgEquivOfSimple`;
* `TauCeti.endAlgEquivOfSimple_smul_id`: every endomorphism `f` is `endAlgEquivOfSimple k X f`
  times the identity, and `TauCeti.endAlgEquivOfSimple_apply_eq_iff` characterizes the scalar;
* `CategoryTheory.End.of_id`, `CategoryTheory.End.of_comp`, … of
  `TauCeti.CategoryTheory.Linear.Endomorphism` are `simp` lemmas pushing `End.of` inside
  expressions built from morphisms `f : X ⟶ X`, after which `map_mul`, `map_add`, … let `simp`
  compute scalars of composites, sums and multiples;
* `TauCeti.homPairing`: the composition pairing `(S ⟶ X) × (X ⟶ S) → k` of a simple object `S`,
  with `f ≫ g = homPairing k S X f g • 𝟙 S` by `TauCeti.homPairing_smul_id`.
* `TauCeti.exists_eq_smul_hom_of_simple` and `TauCeti.exists_eq_smul_inv_of_simple`: morphisms
  between isomorphic simple objects are scalar multiples of the forward map or inverse map.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], for Schur's lemma
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w v u

/-- If every endomorphism of a simple object `X` is a scalar from a field `k`, then the structure
map `k → End X` is bijective. No kernels are needed. -/
theorem CategoryTheory.End.bijective_algebraMap_of_simple {k : Type w} [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] {X : C} [Simple X]
    (h : Function.Surjective (algebraMap k (End X))) : Function.Bijective (algebraMap k (End X)) :=
  End.bijective_algebraMap_iff.2 ⟨h, Simple.not_isZero X⟩

namespace TauCeti

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [HasKernels C]

/-- The structure map `k → End X` of a simple object `X` with finite-dimensional endomorphisms
over an algebraically closed field is bijective: this is Schur's lemma. -/
theorem bijective_algebraMap_end_of_simple (X : C) [Simple X] [FiniteDimensional k (X ⟶ X)] :
    Function.Bijective (algebraMap k (End X)) := by
  refine End.bijective_algebraMap_of_simple fun f ↦ ?_
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f.asHom
  exact ⟨c, End.ext (by simpa [Algebra.algebraMap_eq_smul_one] using hc)⟩

/-- **Schur's lemma** as an identification of algebras: the endomorphisms of a simple object `X`
with finite-dimensional endomorphisms over an algebraically closed field `k` are the scalars
`k`. This is the inverse of the structure map `algebraMap k (End X)`, `c ↦ c • 𝟙 X`. -/
noncomputable def endAlgEquivOfSimple (X : C) [Simple X] [FiniteDimensional k (X ⟶ X)] :
    End X ≃ₐ[k] k :=
  (AlgEquiv.ofBijective (Algebra.ofId k (End X)) <| by
    rw [show ⇑(Algebra.ofId k (End X)) = algebraMap k (End X) from funext (Algebra.ofId_apply _)]
    exact bijective_algebraMap_end_of_simple k X).symm

section Scalar

variable {k}
variable {X : C} [Simple X] [FiniteDimensional k (X ⟶ X)]

/-- The inverse of `endAlgEquivOfSimple` is the structure map `algebraMap k (End X)`. -/
@[simp]
theorem endAlgEquivOfSimple_symm_apply (c : k) :
    (endAlgEquivOfSimple k X).symm c = algebraMap k (End X) c := by
  rw [endAlgEquivOfSimple, AlgEquiv.symm_symm, AlgEquiv.ofBijective_apply, Algebra.ofId_apply]

/-- The structure map `algebraMap k (End X)` sends the scalar of an endomorphism `f` back to
`f`. -/
theorem algebraMap_endAlgEquivOfSimple (f : End X) :
    algebraMap k (End X) (endAlgEquivOfSimple k X f) = f := by
  rw [← endAlgEquivOfSimple_symm_apply, AlgEquiv.symm_apply_apply]

/-- Every endomorphism of a simple object is its scalar times the identity. -/
@[simp]
theorem endAlgEquivOfSimple_smul_id (f : End X) : endAlgEquivOfSimple k X f • 𝟙 X = f.asHom := by
  rw [← End.algebraMap_asHom, algebraMap_endAlgEquivOfSimple]

/-- The scalar of an endomorphism `f` is the unique `c` with `f = c • 𝟙 X`. -/
theorem endAlgEquivOfSimple_apply_eq_iff (f : End X) (c : k) :
    endAlgEquivOfSimple k X f = c ↔ f.asHom = c • 𝟙 X := by
  rw [← AlgEquiv.eq_symm_apply, End.ext_iff, endAlgEquivOfSimple_symm_apply, End.algebraMap_asHom]

end Scalar

variable {k} in
/-- Conjugating an endomorphism of a simple object by an isomorphism preserves its Schur scalar. -/
theorem _root_.CategoryTheory.Iso.endAlgEquivOfSimple_conj {X Y : C} [Simple X] [Simple Y]
    [FiniteDimensional k (X ⟶ X)] [FiniteDimensional k (Y ⟶ Y)] (e : X ≅ Y) (f : X ⟶ X) :
    endAlgEquivOfSimple k Y (End.of (e.inv ≫ f ≫ e.hom)) =
      endAlgEquivOfSimple k X (End.of f) := by
  have hf : endAlgEquivOfSimple k X (End.of f) • 𝟙 X = f :=
    endAlgEquivOfSimple_smul_id (End.of f)
  rw [endAlgEquivOfSimple_apply_eq_iff]
  dsimp only
  conv_lhs => rw [← hf]
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, e.inv_hom_id]

section Pairing

/-- The composition pairing between morphisms out of and into a simple object `S`: the scalar
`homPairing k S X f g` is the one with `f ≫ g = homPairing k S X f g • 𝟙 S`, which exists by
Schur's lemma. -/
noncomputable def homPairing (S X : C) [Simple S] [FiniteDimensional k (S ⟶ S)] :
    (S ⟶ X) →ₗ[k] (X ⟶ S) →ₗ[k] k :=
  LinearMap.mk₂ k (fun f g ↦ endAlgEquivOfSimple k S (End.of (f ≫ g)))
    (fun f f' g ↦ by simp) (fun c f g ↦ by simp) (fun f g g' ↦ by simp) (fun c f g ↦ by simp)

variable {k} {S X : C} [Simple S] [FiniteDimensional k (S ⟶ S)]

/-- The composition pairing is the scalar of the composite given by Schur's lemma. -/
theorem homPairing_apply (f : S ⟶ X) (g : X ⟶ S) :
    homPairing k S X f g = endAlgEquivOfSimple k S (End.of (f ≫ g)) := (rfl)

/-- The composite of a morphism out of a simple object with a morphism back is the scalar given
by the composition pairing. -/
@[simp]
theorem homPairing_smul_id (f : S ⟶ X) (g : X ⟶ S) : homPairing k S X f g • 𝟙 S = f ≫ g :=
  endAlgEquivOfSimple_smul_id (End.of (f ≫ g))

/-- The composition pairing takes the value `c` exactly when the composite is `c • 𝟙 S`. -/
theorem homPairing_eq_iff (f : S ⟶ X) (g : X ⟶ S) (c : k) :
    homPairing k S X f g = c ↔ f ≫ g = c • 𝟙 S :=
  endAlgEquivOfSimple_apply_eq_iff (End.of (f ≫ g)) c

/-- A morphism between the two objects can be moved across the composition pairing. -/
theorem homPairing_comp (f : S ⟶ X) {Y : C} (h : X ⟶ Y) (g : Y ⟶ S) :
    homPairing k S Y (f ≫ h) g = homPairing k S X f (h ≫ g) := by
  rw [homPairing_apply, homPairing_apply, Category.assoc]

end Pairing

/-- A morphism out of a simple object is a scalar multiple of a fixed isomorphism. -/
theorem exists_eq_smul_hom_of_simple
    {C : Type u} [Category.{v} C] [Preadditive C] [HasKernels C]
    (k : Type w) [Field k] [IsAlgClosed k] [Linear k C]
    {X Y : C} [Simple X] [FiniteDimensional k (X ⟶ X)]
    (b : X ≅ Y) (f : X ⟶ Y) : ∃ r : k, f = r • b.hom := by
  obtain ⟨r, hr⟩ := b.exists_smul_hom_eq_of_surjective
    (bijective_algebraMap_end_of_simple k X).2 f
  exact ⟨r, hr.symm⟩

/-- A morphism into a simple object is a scalar multiple of a fixed inverse isomorphism. -/
theorem exists_eq_smul_inv_of_simple
    {C : Type u} [Category.{v} C] [Preadditive C] [HasKernels C]
    (k : Type w) [Field k] [IsAlgClosed k] [Linear k C]
    {X Y : C} [Simple X] [FiniteDimensional k (X ⟶ X)]
    (b : X ≅ Y) (f : Y ⟶ X) : ∃ r : k, f = r • b.inv := by
  let _ : Simple Y := Simple.of_iso b.symm
  let _ : FiniteDimensional k (Y ⟶ Y) := (Linear.homCongr k b b).finiteDimensional
  exact exists_eq_smul_hom_of_simple k b.symm f


end TauCeti
