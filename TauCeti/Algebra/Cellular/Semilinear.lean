/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cellular.Basic
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Semilinear maps preserving cellular bases

A semilinear ring homomorphism carrying one cellular basis to another acts on the cell
representations and Gram matrices by applying the scalar homomorphism entrywise.
-/

public section

namespace TauCeti.CellularBasis

variable {R S A B Λ : Type*} [CommRing R] [CommRing S] [Ring A] [Ring B]
  [Algebra R A] [Algebra S B] [Preorder Λ] {M : Λ → Type*}
  [∀ μ, Fintype (M μ)] [∀ μ, DecidableEq (M μ)]
  (c : CellularBasis R A M) (c' : CellularBasis S B M) (φ : R →+* S) (F : A →+* B)
  (hs : ∀ r a, F (r • a) = φ r • F a) (hb : ∀ i, F (c.basis i) = c'.basis i)

include hs hb

/-- A semilinear ring homomorphism preserving the cellular bases changes the coefficients
of each cell representation by `φ`. -/
theorem cellRep_mapRingHom (μ : Λ) (a : A) :
    c'.cellRep μ (F a) = (c.cellRep μ a).map φ := by
  let f : A →ₛₗ[φ] B := { F.toAddMonoidHom with map_smul' := hs }
  have hf (x) : f x = F x := (rfl)
  have h : ∀ i, f (c.basis i) = (1 : S) • c'.basis i := by
    intro i
    rw [hf, hb, one_smul]
  ext u s
  rw [Matrix.map_apply, cellRep_apply, cellRep_apply]
  simpa only [hf, map_mul, hb, mul_one] using
    LinearMap.repr_apply_of_forall_apply_eq_smul h (a * c.basis ⟨μ, s, s⟩) ⟨μ, u, s⟩

/-- For cellular bases related by a semilinear ring homomorphism, the Gram matrices
are related by entrywise application of `φ`. -/
theorem gramMatrix_eq_map (μ : Λ) :
    c'.gramMatrix μ = (c.gramMatrix μ).map φ := by
  ext s t
  have h := c.cellRep_mapRingHom c' φ F hs hb μ (c.basis ⟨μ, s, s⟩)
  simpa only [hb, Matrix.map_apply, cellRep_basis, ↓reduceIte] using
    congrArg (fun G ↦ G s t) h

end TauCeti.CellularBasis
