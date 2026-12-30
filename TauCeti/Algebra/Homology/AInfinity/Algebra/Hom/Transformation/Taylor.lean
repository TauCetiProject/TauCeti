/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.AInfinity.Algebra.Hom.Transformation
public import TauCeti.LinearAlgebra.TensorCoalgebra.Coderivation.Along

/-!
# Transformations and homotopies of A-infinity morphisms from their Taylor components

Let `f g : A ⟶ B` be morphisms of `A∞` algebras, with bar maps `F` and `G`.  A reduced
transformation of degree `p` from `f` to `g` is a coderivation `D : Tᶜ(sA) ⟶ Tᶜ(sB)` along `F` and
`G` of degree `p`, and a homotopy from `f` to `g` is such a coderivation of degree `-1` whose bar
commutator is `F - G`.  Both are determined by their suspended Taylor components `π ∘ D`, the
components `Dₙ : A^{⊗ n} ⟶ B` (`TauCeti.AInfinityHom.reducedTransformationCochains.ext`,
`TauCeti.AInfinityHom.Homotopy.ext`).  This file proves the converse, so that both are the same
as their families of components, as in Lyubashenko's description of `A∞` transformations:

* every linear map `h : Tᶜ(sA) ⟶ sB` of degree `p` is the family of Taylor components of a unique
  reduced transformation of degree `p` from `f` to `g`, its Taylor expansion along `F` and `G`
  (`TauCeti.AInfinityHom.reducedTransformationCochains.ofTaylor`);
* every linear map `h` of degree `-1` satisfying the suspended component equation of a homotopy is
  the family of Taylor components of a unique homotopy from `f` to `g`
  (`TauCeti.AInfinityHom.Homotopy.ofTaylor`).

The suspended component equation is
`π ∘ (F - G) = π ∘ b_B ∘ H + h ∘ b_A`, where `H` is the expansion of `h` along `F` and `G`.  On
words of length `n` it is the arity-`n` relation between the components `fᵢ`, `gᵢ`, `hᵢ` and the
operations `mⱼ`, so a homotopy can be constructed one arity at a time.

## Main definitions

* `TauCeti.AInfinityHom.reducedTransformationCochains.ofTaylor`: the reduced transformation with
  prescribed Taylor components.
* `TauCeti.AInfinityHom.Homotopy.ofTaylor`: the homotopy with prescribed Taylor components
  satisfying the component equation.

## Main results

* `TauCeti.AInfinityHom.reducedTransformationCochains.taylor_ofTaylor` and
  `TauCeti.AInfinityHom.reducedTransformationCochains.ofTaylor_taylor`: reduced transformations
  of degree `p` correspond bijectively to their Taylor components of degree `p`.
* `TauCeti.AInfinityHom.Homotopy.barHomotopy_eq_gradedCoderivAlong`: a homotopy is the expansion
  of its Taylor components along the bar maps.
* `TauCeti.AInfinityHom.Homotopy.taylor_ofTaylor` and
  `TauCeti.AInfinityHom.Homotopy.ofTaylor_taylor`: homotopies correspond bijectively to their
  Taylor components.

## References

* V. Lyubashenko, *Category of A-infinity-categories*, Homology, Homotopy and Applications 5
  (2003), Sections 1--2, for `A∞` transformations as coderivations along a pair of `A∞` functors
  and their components.
* B. Keller, *Introduction to A-infinity algebras and modules*, Section 3.7, for homotopies.
-/

public section

namespace TauCeti

universe uR uA uB

variable {R : Type uR} {A : Type uA} {B : Type uB}
  [CommRing R]
  [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]
  {AA : AInfinityAlgebra R A} {BB : AInfinityAlgebra R B}

namespace AInfinityHom

variable {f g : AInfinityHom AA BB}

namespace reducedTransformationCochains

variable {p : ℤ}

/-- The reduced transformation of degree `p` from `f` to `g` with prescribed suspended Taylor
components `h`, which have degree `p`: the Taylor expansion of `h` along the bar maps of `f` and
`g`. -/
noncomputable def ofTaylor (h : ReducedTensorWords R A →ₗ[R] B)
    (hh : LinearMap.IsHomogeneous h (ReducedTensorWords.gradedPiece (AA.grading.shift 1))
      (BB.grading.shift 1).piece p) :
    reducedTransformationCochains f g p :=
  ⟨ReducedTensorWords.gradedCoderivAlong (AA.grading.shift 1) p f.barMap g.barMap h,
    mem_reducedTransformationCochains_iff.2
      ⟨ReducedTensorWords.isGradedCoderivationAlong_gradedCoderivAlong f.isCoalgHom_barMap
        g.isCoalgHom_barMap h,
      ReducedTensorWords.isHomogeneous_gradedCoderivAlong f.isHomogeneous_barMap
        g.isHomogeneous_barMap hh⟩⟩

/-- The transformation with prescribed Taylor components is their expansion along the bar maps. -/
@[simp]
theorem coe_ofTaylor (h : ReducedTensorWords R A →ₗ[R] B)
    (hh : LinearMap.IsHomogeneous h (ReducedTensorWords.gradedPiece (AA.grading.shift 1))
      (BB.grading.shift 1).piece p) :
    ((ofTaylor h hh : reducedTransformationCochains f g p) :
        ReducedTensorWords R A →ₗ[R] ReducedTensorWords R B) =
      ReducedTensorWords.gradedCoderivAlong (AA.grading.shift 1) p f.barMap g.barMap h :=
  (rfl)

/-- The transformation with prescribed Taylor components has these Taylor components. -/
@[simp]
theorem taylor_ofTaylor (h : ReducedTensorWords R A →ₗ[R] B)
    (hh : LinearMap.IsHomogeneous h (ReducedTensorWords.gradedPiece (AA.grading.shift 1))
      (BB.grading.shift 1).piece p) :
    taylor (ofTaylor h hh : reducedTransformationCochains f g p) = h := by
  rw [taylor_def, coe_ofTaylor, ReducedTensorWords.letter_comp_gradedCoderivAlong]

/-- A transformation is the transformation with its own Taylor components. -/
@[simp]
theorem ofTaylor_taylor (D : reducedTransformationCochains f g p) :
    ofTaylor (taylor D) (isHomogeneous_taylor D) = D :=
  ext (taylor_ofTaylor _ _)

/-- A transformation is the expansion of its Taylor components along the bar maps. -/
theorem coe_eq_gradedCoderivAlong (D : reducedTransformationCochains f g p) :
    (D : ReducedTensorWords R A →ₗ[R] ReducedTensorWords R B) =
      ReducedTensorWords.gradedCoderivAlong (AA.grading.shift 1) p f.barMap g.barMap
        (taylor D) := by
  rw [← coe_ofTaylor (taylor D) (isHomogeneous_taylor D), ofTaylor_taylor]

end reducedTransformationCochains

namespace Homotopy

/-- A homotopy is the expansion of its Taylor components along the bar maps. -/
theorem barHomotopy_eq_gradedCoderivAlong (h : Homotopy f g) :
    h.barHomotopy =
      ReducedTensorWords.gradedCoderivAlong (AA.grading.shift 1) 1 f.barMap g.barMap h.taylor := by
  rw [taylor_def]
  exact h.isGradedCoderivationAlong_barHomotopy.eq_gradedCoderivAlong f.isCoalgHom_barMap
    g.isCoalgHom_barMap

/-- The homotopy from `f` to `g` with prescribed suspended Taylor components `h`, which have
degree `-1` and satisfy the suspended component equation: the difference of the Taylor components
of `f` and `g` is the Taylor map of the target after the expansion `H` of `h` along the bar maps,
plus `h` after the bar differential of the source. -/
noncomputable def ofTaylor (h : ReducedTensorWords R A →ₗ[R] B)
    (hh : LinearMap.IsHomogeneous h (ReducedTensorWords.gradedPiece (AA.grading.shift 1))
      (BB.grading.shift 1).piece (-1))
    (e : f.taylor - g.taylor = BB.taylor ∘ₗ
        ReducedTensorWords.gradedCoderivAlong (AA.grading.shift 1) 1 f.barMap g.barMap h +
      h ∘ₗ AA.barDifferential) :
    Homotopy f g :=
  ofCoderivation (ReducedTensorWords.gradedCoderivAlong (AA.grading.shift 1) 1 f.barMap g.barMap h)
    (ReducedTensorWords.isGradedCoderivationAlong_gradedCoderivAlong f.isCoalgHom_barMap
      g.isCoalgHom_barMap h)
    (ReducedTensorWords.isHomogeneous_gradedCoderivAlong f.isHomogeneous_barMap
      g.isHomogeneous_barMap hh)
    (by rw [ReducedTensorWords.letter_comp_gradedCoderivAlong]; exact e)

/-- The homotopy with prescribed Taylor components is their expansion along the bar maps. -/
@[simp]
theorem barHomotopy_ofTaylor (h : ReducedTensorWords R A →ₗ[R] B)
    (hh : LinearMap.IsHomogeneous h (ReducedTensorWords.gradedPiece (AA.grading.shift 1))
      (BB.grading.shift 1).piece (-1))
    (e : f.taylor - g.taylor = BB.taylor ∘ₗ
        ReducedTensorWords.gradedCoderivAlong (AA.grading.shift 1) 1 f.barMap g.barMap h +
      h ∘ₗ AA.barDifferential) :
    (ofTaylor h hh e).barHomotopy =
      ReducedTensorWords.gradedCoderivAlong (AA.grading.shift 1) 1 f.barMap g.barMap h := by
  rw [ofTaylor, barHomotopy_ofCoderivation]

/-- The homotopy with prescribed Taylor components has these Taylor components. -/
@[simp]
theorem taylor_ofTaylor (h : ReducedTensorWords R A →ₗ[R] B)
    (hh : LinearMap.IsHomogeneous h (ReducedTensorWords.gradedPiece (AA.grading.shift 1))
      (BB.grading.shift 1).piece (-1))
    (e : f.taylor - g.taylor = BB.taylor ∘ₗ
        ReducedTensorWords.gradedCoderivAlong (AA.grading.shift 1) 1 f.barMap g.barMap h +
      h ∘ₗ AA.barDifferential) :
    (ofTaylor h hh e).taylor = h := by
  rw [taylor_def, barHomotopy_ofTaylor, ReducedTensorWords.letter_comp_gradedCoderivAlong]

/-- The Taylor components of a homotopy satisfy the suspended component equation written with
their expansion along the bar maps. -/
theorem taylor_sub_taylor_eq_gradedCoderivAlong (h : Homotopy f g) :
    f.taylor - g.taylor = BB.taylor ∘ₗ
        ReducedTensorWords.gradedCoderivAlong (AA.grading.shift 1) 1 f.barMap g.barMap h.taylor +
      h.taylor ∘ₗ AA.barDifferential := by
  rw [← barHomotopy_eq_gradedCoderivAlong]
  exact h.taylor_sub_taylor

/-- A homotopy is the homotopy with its own Taylor components. -/
@[simp]
theorem ofTaylor_taylor (h : Homotopy f g) :
    ofTaylor h.taylor h.isHomogeneous_taylor h.taylor_sub_taylor_eq_gradedCoderivAlong = h :=
  ext (taylor_ofTaylor _ _ _)

end Homotopy

end AInfinityHom

end TauCeti
