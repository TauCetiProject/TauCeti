/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Product
public import TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup

/-!
# The addition shear on an abelian variety

The isomorphism `convolutionShear` sends `(x, y)` to `(x, x + y)`, with inverse
`(x, z) ↦ (x, z - x)`. This is the change of coordinates from the addition map to
the second projection used in the difference-kernel description of convolution.
The construction uses `prod.lift` and the pointwise group law on homomorphisms.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

variable {K : Type u} [Field K]

/-- The automorphism of `prod A A` that fixes the first coordinate and adds it to the second. -/
noncomputable def convolutionShear (A : AbelianVariety K) : prod A A ≅ prod A A :=
  { hom := prod.lift (prod.fst A A) (prod.fst A A * prod.snd A A)
    inv := prod.lift (prod.fst A A) (prod.snd A A / prod.fst A A)
    hom_inv_id := prod.hom_ext
      (by simp only [prod.comp_lift, prod.lift_fst, Category.id_comp])
      (by simp only [prod.comp_lift, prod.lift_snd, prod.lift_fst, Hom.comp_div,
        mul_div_cancel_left, Category.id_comp])
    inv_hom_id := prod.hom_ext
      (by simp only [prod.comp_lift, prod.lift_fst, Category.id_comp])
      (by simp only [prod.comp_lift, prod.lift_snd, prod.lift_fst, Hom.comp_mul,
        mul_div_cancel, Category.id_comp]) }

/-- The addition shear preserves the first projection `prod.fst`. -/
@[reassoc (attr := simp)]
lemma convolutionShear_fst (A : AbelianVariety K) :
    (convolutionShear A).hom ≫ prod.fst A A = prod.fst A A :=
  by simpa only [convolutionShear] using
    (prod.lift_fst (prod.fst A A) (prod.fst A A * prod.snd A A))

/-- The second projection of the addition shear is the pointwise sum of `prod.fst` and
`prod.snd`, written multiplicatively. -/
@[reassoc (attr := simp)]
lemma convolutionShear_snd (A : AbelianVariety K) :
    (convolutionShear A).hom ≫ prod.snd A A = prod.fst A A * prod.snd A A :=
  by simpa only [convolutionShear] using
    (prod.lift_snd (prod.fst A A) (prod.fst A A * prod.snd A A))

/-- The inverse shear also preserves the first projection `prod.fst`. -/
@[reassoc (attr := simp)]
lemma convolutionShear_inv_fst (A : AbelianVariety K) :
    (convolutionShear A).inv ≫ prod.fst A A = prod.fst A A :=
  by simpa only [convolutionShear] using
    (prod.lift_fst (prod.fst A A) (prod.snd A A / prod.fst A A))

/-- The second projection of the inverse shear is the difference `z - x`, written as the
pointwise quotient of `prod.snd` by `prod.fst`. -/
@[reassoc (attr := simp)]
lemma convolutionShear_inv_snd (A : AbelianVariety K) :
    (convolutionShear A).inv ≫ prod.snd A A = prod.snd A A / prod.fst A A :=
  by simpa only [convolutionShear] using
    (prod.lift_snd (prod.fst A A) (prod.snd A A / prod.fst A A))

/-- The inverse shear takes a pair of homomorphisms `(x, z)` to `(x, z - x)`,
with subtraction written as pointwise division. -/
@[simp]
lemma convolutionShear_symm_apply {A X : AbelianVariety K} (x z : X ⟶ A) :
    prod.lift x z ≫ (convolutionShear A).inv = prod.lift x (z / x) := by
  apply prod.hom_ext
  · simp only [Category.assoc, convolutionShear_inv_fst, prod.lift_fst]
  · simp only [Category.assoc, convolutionShear_inv_snd, Hom.comp_div,
      prod.lift_snd, prod.lift_fst]


/-- The addition shear takes a pair of homomorphisms `(x, y)` to `(x, x + y)`, with addition
written multiplicatively. -/
@[simp]
lemma convolutionShear_apply {A X : AbelianVariety K} (x y : X ⟶ A) :
    prod.lift x y ≫ (convolutionShear A).hom = prod.lift x (x * y) := by
  apply prod.hom_ext
  · simp only [Category.assoc, convolutionShear_fst, prod.lift_fst]
  · simp only [Category.assoc, convolutionShear_snd, Hom.comp_mul, prod.lift_snd, prod.lift_fst]

end AbelianVariety

end AlgebraicGeometry

end TauCeti
