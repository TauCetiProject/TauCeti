/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PlanarMatching.Generator
public import TauCeti.Combinatorics.PlanarMatching.Pivotal
import all TauCeti.Combinatorics.Enumerative.PerfectMatching
import all TauCeti.Combinatorics.PlanarMatching.Basic
import all TauCeti.Combinatorics.PlanarMatching.TLDiagram
import all TauCeti.Combinatorics.PlanarMatching.Compose
import all TauCeti.Combinatorics.PlanarMatching.Tensor
import all TauCeti.Combinatorics.PlanarMatching.Category
import all TauCeti.Combinatorics.PlanarMatching.Monoidal
import all TauCeti.Combinatorics.PlanarMatching.Generator

/-!
# Horizontal reflection of composites and tensor products

Mirroring a Temperley–Lieb diagram left to right (`TauCeti.TLDiagram.reflect`) is covariant for
stacking, `reflect (f ≫ g) = reflect f ≫ reflect g`, and reverses juxtaposition,
`reflect (f ⊗ g) = reflect g ⊗ reflect f`, up to the transports along `n' + n = n + n'`. On `n`
strands it sends the generator joining the points `i` and `i + 1` to the one joining their mirror
images: with generators numbered from `0`, it sends `e i` to `e (n - 2 - i)`.

## Main results

* `TauCeti.TLDiagram.reflect_comp`: horizontal reflection preserves composition.
* `TauCeti.TLDiagram.reflect_tensor`: horizontal reflection reverses the tensor product.
* `TauCeti.TLDiagCat.reflect_diagram_e`: horizontal reflection sends `e i` to `e i.rev`.

## Implementation notes

The right dual of a diagram is the diagram mirrored left to right and turned upside down
(`TauCeti.TLDiagCat.diagram_rightAdjointMate`). Taking right duals reverses composition and tensor
products in any rigid category; turning diagrams upside down reverses composition and preserves
tensor products (`TauCeti.TLDiagram.verticalReflect_comp`,
`TauCeti.TLDiagram.verticalReflect_tensor`). Comparing the two gives both laws, without a
computation of glued matchings.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, Definition 2.1.5
  for the reflection turning diagrams upside down, Definition 2.1.6 for the half-turn, and
  Remark 2.3.5 for the lateral reflection.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

namespace TLDiagram

variable {n m n' m' p : ℕ}

/-- **Horizontal reflection is covariant on composition**: mirroring a stack left to right mirrors
each layer. -/
@[simp]
theorem reflect_comp (f : TLDiagram n m) (g : TLDiagram m p) :
    reflect n p (f.comp g) = (reflect n m f).comp (reflect m p g) := by
  -- Taking right duals reverses composition, and right duals are mirrored upside-down diagrams.
  let F : TLDiagCat.of n ⟶ .of m := .mk f
  let G : TLDiagCat.of m ⟶ .of p := .mk g
  have h : ((F ≫ G)ᘁ).diagram = (Gᘁ ≫ Fᘁ).diagram := by rw [comp_rightAdjointMate]
  simp only [TLDiagCat.diagram_rightAdjointMate, TLDiagCat.diagram_comp] at h
  apply (verticalReflect n p).injective
  rw [verticalReflect_comp]
  exact h

/-- **Horizontal reflection reverses juxtaposition**: mirroring `f ⊗ g` left to right gives the
mirror image of `g` followed by the mirror image of `f`, transported along `n' + n = n + n'` and
`m' + m = m + m'`. -/
theorem reflect_tensor (f : TLDiagram n m) (g : TLDiagram n' m') :
    reflect (n + n') (m + m') (f.tensor g) =
      cast (Nat.add_comm n' n) (Nat.add_comm m' m) ((reflect n' m' g).tensor (reflect n m f)) := by
  let F : TLDiagCat.of n ⟶ .of m := .mk f
  let G : TLDiagCat.of n' ⟶ .of m' := .mk g
  -- The comparisons `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ` are transports, as all isomorphisms of `TLDiagCat` are.
  have h := rightDualTensorIso_hom_naturality F G
  rw [TLDiagCat.eq_eqToHom_of_isIso (TLDiagCat.ext (Nat.add_comm n n'))
      (rightDualTensorIso (TLDiagCat.of n) (.of n')).hom,
    TLDiagCat.eq_eqToHom_of_isIso (TLDiagCat.ext (Nat.add_comm m m'))
      (rightDualTensorIso (TLDiagCat.of m) (.of m')).hom] at h
  have h' := congrArg TLDiagCat.Hom.diagram h
  simp only [TLDiagCat.diagram_comp, TLDiagCat.diagram_eqToHom, TLDiagCat.diagram_tensorHom,
    TLDiagCat.diagram_rightAdjointMate] at h'
  apply (verticalReflect (n + n') (m + m')).injective
  rw [verticalReflect_cast, verticalReflect_tensor]
  apply (cast rfl (Nat.add_comm n n')).injective
  refine (comp_cast_id _ _).symm.trans (h'.trans ((cast_id_comp _ _).trans ?_))
  simp [F, G]

end TLDiagram

namespace TLDiagCat

/-- Horizontal reflection sends the generator `e n i` to `e n i.rev`, that is `e n (n - 2 - i)`:
the points `i` and `i + 1` are mirrored to `n - 1 - i` and `n - 2 - i`. -/
@[simp]
theorem reflect_diagram_e (n : ℕ) (i : Fin (n - 1)) :
    TLDiagram.reflect n n (e n i).diagram = (e n i.rev).diagram := by
  have hU : TLDiagram.reflect 2 2 (TLDiagram.cap.comp TLDiagram.cup) =
      TLDiagram.cap.comp TLDiagram.cup := by simp
  -- Only the numbers of straight strands and the bracketing of the tensor products differ.
  have key : ∀ a b a' b' (_ : a = a') (_ : b = b') (h : a + (2 + b) = n),
      TLDiagram.cast h h ((TLDiagram.id a).tensor
        ((TLDiagram.cap.comp TLDiagram.cup).tensor (TLDiagram.id b))) =
      TLDiagram.cast (by omega) (by omega) (((TLDiagram.id a').tensor
        (TLDiagram.cap.comp TLDiagram.cup)).tensor (TLDiagram.id b')) := by
    rintro a b _ _ rfl rfl h
    rw [TLDiagram.tensor_assoc, TLDiagram.cast_cast]
  rw [diagram_e, diagram_e, TLDiagram.reflect_cast, TLDiagram.reflect_tensor,
    TLDiagram.reflect_tensor, hU, TLDiagram.reflect_id, TLDiagram.reflect_id,
    TLDiagram.tensor_cast, TLDiagram.cast_cast, TLDiagram.cast_cast]
  exact key _ _ _ _ (by rw [Fin.val_rev]; omega) (by rw [Fin.val_rev]; omega) (by omega)

/-- On three points, horizontal reflection exchanges the cap on the two left points and the cap on
the two right points. These diagrams are distinct, so a reflection that kept the order of the
tensor factors would be wrong. -/
example : TLDiagram.reflect 3 1 (cap ▷ of 1).diagram = (of 1 ◁ cap).diagram := by
  refine (TLDiagram.reflect_tensor TLDiagram.cap (TLDiagram.id 1)).trans ?_
  simp

/-- On three points, horizontal reflection exchanges the two generators. -/
example : TLDiagram.reflect 3 3 (e 3 0).diagram = (e 3 1).diagram := reflect_diagram_e 3 0

/-- The two generators on three points are distinct, so horizontal reflection does not fix them. -/
example : e 3 0 ≠ e 3 1 := by decide +kernel

end TLDiagCat

end TauCeti
