/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GradedAlgebra.Prod
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Basic
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.LinearAlgebra.Prod

/-!
# Coordinatewise products of differential graded algebras

The product pieces and coordinatewise differential give a DG algebra on `A × B`.
Its projections and the pairing of two DG algebra maps are DG algebra maps, with the
usual projection formulas.
-/

public section

namespace TauCeti

variable {R A B C : Type*} [CommRing R] [Ring A] [Ring B] [Ring C]
  [Algebra R A] [Algebra R B] [Algebra R C]
  {𝒜 : ℤ → Submodule R A} {ℬ : ℤ → Submodule R B} {𝒞 : ℤ → Submodule R C}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
  {dA : A →ₗ[R] A} {dB : B →ₗ[R] B} {dC : C →ₗ[R] C}

/-- The coordinatewise differential gives the product a DG algebra structure. -/
theorem IsDGAlgebra.prod (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) :
    IsDGAlgebra (fun p ↦ (𝒜 p).prod (ℬ p)) (dA.prodMap dB) where
  map_mem ha := ⟨hA.map_mem ha.1, hB.map_mem ha.2⟩
  sq_zero a := Prod.ext (hA.sq_zero a.1) (hB.sq_zero a.2)
  leibniz ha b := Prod.ext (hA.leibniz ha.1 b.1) (hB.leibniz ha.2 b.2)

namespace DGAlgHom

/-- The first projection of a product of DG algebras. -/
@[expose]
def fst (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) : DGAlgHom (hA.prod hB) hA where
  toAlgHom := AlgHom.fst R A B
  map_mem ha := ha.1
  map_d' _ := rfl

/-- The second projection of a product of DG algebras. -/
@[expose]
def snd (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) : DGAlgHom (hA.prod hB) hB where
  toAlgHom := AlgHom.snd R A B
  map_mem ha := ha.2
  map_d' _ := rfl

@[simp]
theorem fst_apply (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) (a : A × B) :
    fst hA hB a = a.1 := rfl

@[simp]
theorem snd_apply (hA : IsDGAlgebra 𝒜 dA) (hB : IsDGAlgebra ℬ dB) (a : A × B) :
    snd hA hB a = a.2 := rfl

variable {hA : IsDGAlgebra 𝒜 dA} {hB : IsDGAlgebra ℬ dB} {hC : IsDGAlgebra 𝒞 dC}

/-- Pair two DG algebra maps with a common source. -/
@[expose]
def prod (f : DGAlgHom hA hB) (g : DGAlgHom hA hC) : DGAlgHom hA (hB.prod hC) where
  toAlgHom := f.toGradedAlgHom.toAlgHom.prod g.toGradedAlgHom.toAlgHom
  map_mem ha := ⟨f.map_mem ha, g.map_mem ha⟩
  map_d' a := Prod.ext (f.map_d a) (g.map_d a)

@[simp]
theorem prod_apply (f : DGAlgHom hA hB) (g : DGAlgHom hA hC) (a : A) :
    f.prod g a = (f a, g a) := rfl

@[simp]
theorem fst_comp_prod (f : DGAlgHom hA hB) (g : DGAlgHom hA hC) :
    (fst hB hC).comp (f.prod g) = f := by
  apply DGAlgHom.ext
  intro a
  simp

@[simp]
theorem snd_comp_prod (f : DGAlgHom hA hB) (g : DGAlgHom hA hC) :
    (snd hB hC).comp (f.prod g) = g := by
  apply DGAlgHom.ext
  intro a
  simp

/-- A map into a product is recovered from its two projection composites. -/
@[simp]
theorem prod_fst_comp_snd_comp (f : DGAlgHom hA (hB.prod hC)) :
    ((fst hB hC).comp f).prod ((snd hB hC).comp f) = f := by
  apply DGAlgHom.ext
  intro a
  simp

/-- Two maps into a product are equal when both projection composites are equal. -/
@[ext]
theorem prod_ext {f g : DGAlgHom hA (hB.prod hC)}
    (hfst : (fst hB hC).comp f = (fst hB hC).comp g)
    (hsnd : (snd hB hC).comp f = (snd hB hC).comp g) : f = g := by
  rw [← prod_fst_comp_snd_comp f, ← prod_fst_comp_snd_comp g, hfst, hsnd]

end DGAlgHom
end TauCeti
