/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.EquivariantModuleCat.Abelian
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.EvenDescent

/-!
# The real linear structure on pure actions of the real Weil group

The equivariant complex-linear maps between two actions of weight `n` form a real vector space,
because the Weil group acts on the complex scalars through real-linear automorphisms.
With these spaces `WeightRep n` is an `ℝ`-linear category, for either parity of `n`.
The structure is induced along `WeightRep.toEquivariant` from `EquivariantModuleCat`.
-/

public noncomputable section

open CategoryTheory

universe u

namespace TauCeti.ClassFieldTheory.WeilGroupReal.WeightRep

variable {n : ℤ}

/-- The equivariant maps between actions of weight `n` form additive groups, and composition is
additive in both arguments. -/
instance : Preadditive (WeightRep.{u} n) :=
  inferInstanceAs (Preadditive (InducedCategory _ (toEquivariant (n := n))))

/-- The equivariant maps between actions of weight `n` form real vector spaces, and composition
is real-linear in both arguments. -/
instance : Linear ℝ (WeightRep.{u} n) :=
  inferInstanceAs (Linear ℝ (InducedCategory _ (toEquivariant (n := n))))

variable {X Y : WeightRep.{u} n}

/-- The underlying linear map of the zero morphism is zero. -/
@[simp] theorem zero_hom_hom : (0 : X ⟶ Y).hom.hom = 0 :=
  EquivariantModuleCat.zero_hom (X := X.toEquivariant) (Y := Y.toEquivariant)

/-- The underlying linear map of a sum is the sum of the underlying maps. -/
@[simp] theorem add_hom_hom (f g : X ⟶ Y) : (f + g).hom.hom = f.hom.hom + g.hom.hom :=
  EquivariantModuleCat.add_hom f.hom g.hom

/-- The underlying linear map of a negative is the negative of the underlying map. -/
@[simp] theorem neg_hom_hom (f : X ⟶ Y) : (-f).hom.hom = -f.hom.hom :=
  EquivariantModuleCat.neg_hom f.hom

/-- The underlying linear map of a difference is the difference of the underlying maps. -/
@[simp] theorem sub_hom_hom (f g : X ⟶ Y) : (f - g).hom.hom = f.hom.hom - g.hom.hom :=
  EquivariantModuleCat.sub_hom f.hom g.hom

/-- The underlying linear map of a natural multiple is that multiple of the underlying map. -/
@[simp] theorem nsmul_hom_hom (m : ℕ) (f : X ⟶ Y) : (m • f).hom.hom = m • f.hom.hom :=
  EquivariantModuleCat.nsmul_hom m f.hom

/-- The underlying linear map of an integer multiple is that multiple of the underlying map. -/
@[simp] theorem zsmul_hom_hom (m : ℤ) (f : X ⟶ Y) : (m • f).hom.hom = m • f.hom.hom :=
  EquivariantModuleCat.zsmul_hom m f.hom

/-- The underlying linear map of a real multiple is that multiple of the underlying map. -/
@[simp] theorem smul_hom_hom (c : ℝ) (f : X ⟶ Y) : (c • f).hom.hom = c • f.hom.hom :=
  LinearMap.ext fun x ↦
    (EquivariantModuleCat.smul_hom_apply c f.hom x).trans (algebraMap_smul ℂ c (f.hom.hom x))

end TauCeti.ClassFieldTheory.WeilGroupReal.WeightRep
